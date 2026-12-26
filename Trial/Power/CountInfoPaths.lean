import Trial.Power.CountInfoObs

/-!
# Trial: step G4: sequences of goals as paths of the graph (wave 12)

Tools for `Trial/Power/CountInfoC1.lean`, which shows that (C1) and N2 with full information force
the count of the observed sequences.

* `RoundModel.seqGoals_eq_depthProbs`: with full information the goals reached as sequences are
  the paths of `RoundModel.depthProbs`.
* `RoundModel.seqProb_append_le`: a longer sequence is not more probable.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the pairs with a probability other than 0, as a sum of singletons.

* `m`: the multiset of pairs

The result is `Σ_{kp ∈ m} (if kp.2 ≠ 0 then {kp} else 0) = m.filter (·.2 ≠ 0)`. -/
theorem sum_ite_singleton (m : Multiset (ℕ × ℝ)) :
    (m.map fun kp => if kp.2 ≠ 0 then ({kp} : Multiset (ℕ × ℝ)) else 0).sum =
      m.filter fun kp => kp.2 ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons kp m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    by_cases h : kp.2 ≠ 0
    · rw [ite_eq_left h, Multiset.filter_cons_of_pos (p := fun kp : ℕ × ℝ => kp.2 ≠ 0) m h,
        Multiset.singleton_add]
    · rw [ite_eq_right h, Multiset.filter_cons_of_neg (p := fun kp : ℕ × ℝ => kp.2 ≠ 0) m h,
        zero_add]

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **With singleton goals the sequences are the paths**: for a function `F` of a length and a
probability that is 0 at the probability 0, the sum over the sequences of at most `k` goals is the
sum over the paths of the graph, for each `k` that is at least the rank of the state.

* `k`: a natural number
* `s`: the state
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `A`: the values of `F` (implicit)
* `[AddCommMonoid A]`: they are added
* `M`: the model (implicit)
* `hM`: `M.WF`
* `hS`: `M.SingletonGoals`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human
* the bound `k`, the state `s`, the hypothesis `M.rank s ≤ k`, the function `F` and the hypothesis
  `F(j, 0) = 0`

The result is `Σ_{|gs| ≤ k} F(|gs|, P(gs)) = Σ_{kp ∈ M.depthProbs πr h s} F(kp)`. -/
theorem sum_seqProb_eq_depthProbs {A : Type} [AddCommMonoid A] {M : RoundModel n St Ar Ah Γ ℝ}
    (hM : M.WF) (hS : M.SingletonGoals) {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr)
    (h : Fin n) : ∀ (k : ℕ) (s : St), M.rank s ≤ k → ∀ F : ℕ × ℝ → A, (∀ j, F (j, 0) = 0) →
      ((listsUpTo (M.goals h) k).map fun gs => F (gs.length, M.seqProb πr h gs s)).sum =
        ((M.depthProbs πr h s).map F).sum
  | 0, s, hs, F, _ => by
    rw [depthProbs_eq hM.form, children_eq_empty_of_rank hM.form (Nat.le_zero.1 hs)]
    simp [listsUpTo, seqProb_nil]
  | k + 1, s, hs, F, hF => by
    classical
    -- the term of one goal
    have hterm : ∀ g ∈ M.goals h, ∀ c, M.IsSingletonOf g c →
        ((listsUpTo (M.goals h) k).map fun gs =>
          F (gs.length + 1, M.seqProb πr h (g :: gs) s)).sum =
        if M.IsChild s c then ((M.depthProbs πr h c).map fun kp =>
          F (kp.1 + 1, M.aimProb πr h s c * kp.2)).sum else 0 := by
      intro g hg c hc
      by_cases hterminal : M.terminal s = true
      · rw [ite_eq_right fun hch => by rw [hch.1] at hterminal; exact Bool.false_ne_true hterminal]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨gs, -, rfl⟩ := List.mem_map.1 hx
        rw [seqProb, ite_eq_left hterminal, hF]
      · have hs' : M.terminal s = false := Bool.eq_false_iff.2 hterminal
        simp only [seqProb_cons_singleton hS πr h hg hc _ hs']
        by_cases hch : M.IsChild s c
        · have := rank_lt_of_isChild hM.form hch
          rw [ite_eq_left hch]
          exact sum_seqProb_eq_depthProbs hM hS hπ h k c (by omega)
            (fun kp => F (kp.1 + 1, M.aimProb πr h s c * kp.2)) fun j => by rw [mul_zero, hF]
        · have hz : M.aimProb πr h s c = 0 := by
            rw [aimProb_eq hS hg hc, FinDist.toFinsupp_apply]
            exact FinDist.weight_eq_zero_of_not_charges _ _ fun hcc =>
              hch (isChild_of_stepLaw hπ (hM.cond_joint h g hg) hs' hcc)
          rw [ite_eq_right hch]
          refine List.sum_eq_zero fun x hx => ?_
          obtain ⟨gs, -, rfl⟩ := List.mem_map.1 hx
          rw [hz, zero_mul, hF]
    have hflat : ∀ L : List Γ, ((L.flatMap fun g => (listsUpTo (M.goals h) k).map (g :: ·)).map
        fun gs => F (gs.length, M.seqProb πr h gs s)).sum =
        (L.map fun g => ((listsUpTo (M.goals h) k).map fun gs =>
          F (gs.length + 1, M.seqProb πr h (g :: gs) s)).sum).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons g L ihL =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ihL, List.map_cons, List.sum_cons,
          List.map_map]
        rfl
    show (([] :: (M.goals h).flatMap fun g => (listsUpTo (M.goals h) k).map (g :: ·)).map
      fun gs => F (gs.length, M.seqProb πr h gs s)).sum = _
    rw [List.map_cons, List.sum_cons, hflat, depthProbs_eq hM.form, Multiset.map_cons,
      Multiset.sum_cons, Multiset.map_bind, Multiset.sum_bind]
    refine congrArg₂ (· + ·) (by rw [seqProb_nil]; rfl) ?_
    simp only [Multiset.map_map]
    show _ = ∑ c ∈ M.children s, ((M.depthProbs πr h c).map fun kp =>
      F (kp.1 + 1, M.aimProb πr h s c * kp.2)).sum
    rw [← List.sum_toFinset _ (hM.goals_nodup h)]
    have hlab : ∀ c, ∃ g, g ∈ M.goals h ∧ M.IsSingletonOf g c := fun c => ((hS h).2 c).exists
    choose lab hlab1 hlab2 using hlab
    refine (Finset.sum_of_injOn lab ?_ ?_ ?_ ?_).symm
    · intro c _ c' _ e
      have := (hlab2 c c).2 rfl
      rw [show lab c = lab c' from e] at this
      exact (hlab2 c' c).1 this
    · exact fun c _ => Finset.mem_coe.2 (List.mem_toFinset.2 (hlab1 c))
    · intro g hg hno
      have hg' := List.mem_toFinset.1 hg
      obtain ⟨c, hc⟩ := (hS h).1 g hg'
      rw [hterm g hg' c hc, ite_eq_right]
      intro hch
      exact hno ⟨c, Finset.mem_coe.2 (mem_children.2 hch),
        ((hS h).2 c).unique ⟨hlab1 c, hlab2 c⟩ ⟨hg', hc⟩⟩
    · intro c hc
      rw [hterm _ (hlab1 c) c (hlab2 c), ite_eq_left (mem_children.1 hc)]

/-- **With singleton goals the goals reached as sequences are the paths**, those with a probability
other than 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `hS`: `M.SingletonGoals`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human
* `s`: the state

The result is `M.seqGoals πr h s = (M.depthProbs πr h s).filter (·.2 ≠ 0)`. -/
theorem seqGoals_eq_depthProbs {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF)
    (hS : M.SingletonGoals) {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) (h : Fin n)
    (s : St) : M.seqGoals πr h s = (M.depthProbs πr h s).filter fun kp => kp.2 ≠ 0 := by
  rw [← sum_ite_singleton, ← sum_seqProb_eq_depthProbs hM hS hπ h (M.rank s) s le_rfl
    (fun kp => if kp.2 ≠ 0 then ({kp} : Multiset (ℕ × ℝ)) else 0) fun j => by simp,
    seqGoals, ← sum_ite_singleton, Multiset.map_coe, Multiset.sum_coe, List.map_map]
  rfl

/-- **a longer sequence is not more probable**.

* `gs`: a list of goals
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human
* `g`: the last goal (implicit)
* `hg`: it is listed
* the sequence, the hypothesis that its goals are listed, and the state

The result is `P_s(gs ++ [g]) ≤ P_s(gs)`. -/
theorem seqProb_append_le {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (h : Fin n) {g : Γ} (hg : g ∈ M.goals h) :
    ∀ gs : List Γ, (∀ g' ∈ gs, g' ∈ M.goals h) → ∀ s,
      M.seqProb πr h (gs ++ [g]) s ≤ M.seqProb πr h gs s
  | [], _, s => by
    rw [List.nil_append, seqProb_nil, seqProb]
    split_ifs with hs
    · exact zero_le_one
    · have hP := stepLaw_isProb hM hπ (hM.cond_joint h g hg) (Bool.eq_false_iff.2 hs)
      refine le_of_le_of_eq ?_ hP.2
      rw [FinDist.mass_eq_expect]
      refine List.sum_le_sum fun p hp => ?_
      refine smul_le_smul_of_nonneg_left ?_ (hP.1 p hp)
      show (if M.target g p.1 = true then M.seqProb πr h [] p.1 else 0) ≤ 1
      split_ifs
      · rw [seqProb_nil]
      · exact zero_le_one
  | g' :: gs, hgs, s => by
    rw [List.cons_append, seqProb, seqProb]
    split_ifs with hs
    · exact le_rfl
    · have hP := stepLaw_isProb hM hπ (hM.cond_joint h g' (hgs g' List.mem_cons_self))
        (Bool.eq_false_iff.2 hs)
      refine List.sum_le_sum fun p hp => ?_
      refine smul_le_smul_of_nonneg_left ?_ (hP.1 p hp)
      show (if M.target g' p.1 = true then M.seqProb πr h (gs ++ [g]) p.1 else 0) ≤
        if M.target g' p.1 = true then M.seqProb πr h gs p.1 else 0
      split_ifs
      · exact seqProb_append_le hM hπ h hg gs (fun x hx => hgs x (List.mem_cons_of_mem _ hx)) p.1
      · exact le_rfl

end RoundModel

end SafeAgents

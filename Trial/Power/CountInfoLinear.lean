import Trial.Power.CountInfoRec

/-!
# Trial: Observed states as events: for exponent 1 the count meets the recursion axiom

The converse of `Trial/Power/CountInfoRec.lean`. For `ζ = 1` the count of the observed sequences is
linear in the probabilities, so the hidden states add up:
`V(s) = 1 + Σ_g a Σ_{c ∈ g} P(s → c | aim at g) V(c)` (`seqSum_eq`), over the observations `g` and
the world successors `c` that show `g`. This is a function of the grouped pairs, so REC holds
(`seqCount_rec_one`), and with it all three axioms of `obsReadingExponentOne`. Together: for
`a > 0`, `ζ > 0` the count of the observed sequences meets REC on the world successors if and only
if `ζ = 1` (`seqCount_rec_iff`).

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- the expectation under the step law, while the human aims at a listed goal, as a sum over the
successors.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is listed
* `s`: the state (implicit)
* `hs`: `s` is not terminal
* `f`: the integrand

The result is `E[f] = Σ_{c ∈ children s} P(s → c | g) f(c)`. -/
theorem stepLaw_expect_children {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF)
    {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) {h : Fin n} {g : Γ}
    (hg : g ∈ M.goals h) {s : St} (hs : M.terminal s = false) (f : St → ℝ) :
    (M.stepLaw πr (M.cond h g) s).expect f =
      ∑ c ∈ M.children s, (M.stepLaw πr (M.cond h g) s).toFinsupp c * f c := by
  rw [← FinDist.expect_toFinsupp]
  refine Finsupp.sum_of_support_subset _ (fun c hc => ?_) _ fun c _ => zero_smul ℝ _
  exact mem_children.2 (isChild_of_stepLaw hπ (hM.cond_joint h g hg) hs
    (FinDist.charges_of_mem_support hc))

/-- **The discounted probabilities of the sequences of goals, summed** up to a length: the sum
`Σ a^|gs| P(gs)` over the sequences of at most `k` goals.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `a`: the discount per step
* `k`: the bound on the length
* `s`: the state

The result is a real. -/
noncomputable def seqSum (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (a : ℝ) (k : ℕ) (s : St) : ℝ :=
  ((listsUpTo (M.goals h) k).map fun gs => a ^ gs.length * M.seqProb πr h gs s).sum

/-- **one step of the sum over the sequences**.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human
* `a`: the discount per step
* `k`: the bound on the length
* `s`: the state

The result is `W_{k+1}(s) = 1 + Σ_g a Σ_{c ∈ g} P(s → c | g) W_k(c)`. -/
theorem seqSum_succ {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (h : Fin n) (a : ℝ) (k : ℕ) (s : St) :
    M.seqSum πr h a (k + 1) s = 1 + ((M.goals h).map fun g =>
      a * ∑ c ∈ (M.children s).filter fun c => M.target g c = true,
        (M.stepLaw πr (M.cond h g) s).toFinsupp c * M.seqSum πr h a k c).sum := by
  -- a sum over a list of sums over a finite set
  have hswap : ∀ (S : Finset St) (l : List (List Γ)) (f : List Γ → St → ℝ),
      (l.map fun gs => ∑ c ∈ S, f gs c).sum = ∑ c ∈ S, (l.map fun gs => f gs c).sum := by
    intro S l f
    induction l with
    | nil => simp
    | cons gs l ih => simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
  have hterm : ∀ g ∈ M.goals h, ((listsUpTo (M.goals h) k).map fun gs =>
      a ^ (gs.length + 1) * M.seqProb πr h (g :: gs) s).sum =
      a * ∑ c ∈ (M.children s).filter fun c => M.target g c = true,
        (M.stepLaw πr (M.cond h g) s).toFinsupp c * M.seqSum πr h a k c := by
    intro g hg
    have hP : ∀ gs, M.seqProb πr h (g :: gs) s =
        ∑ c ∈ (M.children s).filter fun c => M.target g c = true,
          (M.stepLaw πr (M.cond h g) s).toFinsupp c * M.seqProb πr h gs c := by
      intro gs
      rw [seqProb]
      split_ifs with hs
      · have hch : M.children s = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
          have := (mem_children.1 hc).1
          rw [hs] at this
          exact Bool.false_ne_true this.symm
        rw [hch]
        simp
      · rw [stepLaw_expect_children hM hπ hg (Bool.eq_false_iff.2 hs), Finset.sum_filter]
        exact Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    have h1 : ∀ gs, a ^ (gs.length + 1) * M.seqProb πr h (g :: gs) s =
        ∑ c ∈ (M.children s).filter fun c => M.target g c = true,
          a * ((M.stepLaw πr (M.cond h g) s).toFinsupp c *
            (a ^ gs.length * M.seqProb πr h gs c)) := by
      intro gs
      rw [hP, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    simp only [h1]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [List.sum_map_mul_left, List.sum_map_mul_left]
    rfl
  have hflat : ∀ L : List Γ, ((L.flatMap fun g => (listsUpTo (M.goals h) k).map (g :: ·)).map
      fun gs => a ^ gs.length * M.seqProb πr h gs s).sum =
      (L.map fun g => ((listsUpTo (M.goals h) k).map fun gs =>
        a ^ (gs.length + 1) * M.seqProb πr h (g :: gs) s).sum).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons g L ihL =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ihL, List.map_cons, List.sum_cons,
        List.map_map]
      rfl
  show (([] :: (M.goals h).flatMap fun g => (listsUpTo (M.goals h) k).map (g :: ·)).map
    fun gs => a ^ gs.length * M.seqProb πr h gs s).sum = _
  rw [List.map_cons, List.sum_cons, hflat]
  congr 1
  · rw [seqProb_nil]
    simp
  · exact congrArg List.sum (List.map_congr_left hterm)

/-- the sum over the sequences does not change once the bound is the rank of the state: longer
sequences are met with the probability 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human
* `a`: the discount per step
* `k`: the bound on the length (implicit)
* `s`: the state (implicit)
* `hs`: `M.rank s ≤ k`

The result is `W_k(s) = W_{rank s}(s)`. -/
theorem seqSum_of_rank_le {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (h : Fin n) (a : ℝ) {k : ℕ} {s : St} (hs : M.rank s ≤ k) :
    M.seqSum πr h a k s = M.seqSum πr h a (M.rank s) s := by
  have step : ∀ k s, M.rank s ≤ k → M.seqSum πr h a (k + 1) s = M.seqSum πr h a k s := by
    intro k
    induction k with
    | zero =>
      intro s hs
      rw [seqSum_succ hM hπ, children_eq_empty_of_rank hM.form (Nat.le_zero.1 hs)]
      simp [seqSum, listsUpTo, seqProb_nil]
    | succ k ih =>
      intro s hs
      rw [seqSum_succ hM hπ, seqSum_succ hM hπ h a k]
      refine congrArg (1 + ·) (congrArg List.sum (List.map_congr_left fun g _ => ?_))
      refine congrArg (a * ·) (Finset.sum_congr rfl fun c hc => ?_)
      have := rank_lt_of_isChild hM.form (mem_children.1 (Finset.mem_filter.1 hc).1)
      rw [ih c (by omega)]
  induction k, hs using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [step k s hk, ih]

/-- **the recursion of the sum over the sequences**, on the world states:
`V(s) = 1 + Σ_g a Σ_{c ∈ g} P(s → c | g) V(c)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human
* `a`: the discount per step
* `s`: the state

The result is that equation for `V(s) = W_{rank s}(s)`. -/
theorem seqSum_eq {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (h : Fin n) (a : ℝ) (s : St) :
    M.seqSum πr h a (M.rank s) s = 1 + ((M.goals h).map fun g =>
      a * ∑ c ∈ (M.children s).filter fun c => M.target g c = true,
        (M.stepLaw πr (M.cond h g) s).toFinsupp c * M.seqSum πr h a (M.rank c) c).sum := by
  rw [← seqSum_of_rank_le hM hπ h a (Nat.le_succ (M.rank s)), seqSum_succ hM hπ]
  refine congrArg (1 + ·) (congrArg List.sum (List.map_congr_left fun g _ => ?_))
  refine congrArg (a * ·) (Finset.sum_congr rfl fun c hc => ?_)
  have := rank_lt_of_isChild hM.form (mem_children.1 (Finset.mem_filter.1 hc).1)
  rw [seqSum_of_rank_le hM hπ h a this.le]

end RoundModel

/-- for `ζ = 1` the count of the observed sequences is the sum over the sequences.

* `a`: the discount per step
* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`: as in `InfoModel` (implicit)
* `M`: the model of the Round domain
* `b`, `bR`: the information maps
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is that equation. -/
theorem seqCount_one (a : ℝ) {n : ℕ} {St Ar Ah Γ O : Type} (M : RoundModel n St Ar Ah Γ ℝ)
    (b : Fin n → St → O) (bR : St → O) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (seqCount a 1).val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s =
      M.seqSum πr h a (M.rank s) s := by
  show ((M.seqGoals πr h s).map fun kp => (a ^ kp.1 * kp.2) ^ (1 : ℝ)).sum = _
  rw [RoundModel.seqGoals, sum_filter_depthProbs one_ne_zero, Multiset.map_coe,
    Multiset.sum_coe, List.map_map]
  unfold RoundModel.seqSum
  refine congrArg List.sum (List.map_congr_left fun gs _ => ?_)
  exact Real.rpow_one _

/-- **For `ζ = 1` the count of the observed sequences meets REC** on the world successors grouped by
the observation: `V(s) = 1 + Σ a q v` over the pairs `(q, v)` of all groups.

* `a`: the discount per step

The result is `AxiomRecObs (seqCount a 1)`. -/
theorem seqCount_rec_one (a : ℝ) : AxiomRecObs (seqCount a 1) := by
  classical
  have key : ∀ (m : Multiset (Multiset (ℝ × ℝ))) (v : ℝ), ObsRecAt (seqCount a 1) m v →
      v = 1 + (m.map fun p => a * (p.map fun x => x.1 * x.2).sum).sum := by
    rintro m v ⟨n, St, Ar, Ah, Γ, O, M, b, bR, πr, h, s, hA, hm, rfl⟩
    rw [seqCount_one, RoundModel.seqSum_eq hA.wf hA.policy, ← hm]
    refine congrArg (1 + ·) ?_
    unfold cellPairs
    -- the empty groups add nothing
    have hdrop : ∀ q : Multiset (Multiset (ℝ × ℝ)),
        ((q.filter fun p => p ≠ 0).map fun p => a * (p.map fun x => x.1 * x.2).sum).sum =
          (q.map fun p => a * (p.map fun x => x.1 * x.2).sum).sum := by
      intro q
      induction q using Multiset.induction_on with
      | empty => rfl
      | cons p q ih =>
        by_cases hp : p = 0
        · rw [Multiset.filter_cons_of_neg (p := fun p => p ≠ 0) q (not_not.2 hp), ih,
            Multiset.map_cons, Multiset.sum_cons, hp]
          simp
        · rw [Multiset.filter_cons_of_pos (p := fun p => p ≠ 0) q hp, Multiset.map_cons,
            Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons]
    rw [hdrop, Multiset.map_map, Multiset.map_coe, Multiset.sum_coe]
    refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
    refine congrArg (a * ·) ?_
    rw [Multiset.map_map, Finset.sum_eq_multiset_sum]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun c _ => ?_)
    show _ * _ = _ * (seqCount a 1).val _ πr h c
    rw [seqCount_one]
  intro m v v' r r'
  rw [key m v r, key m v' r']

/-- **The count of the observed sequences meets REC on the world successors if and only if
`ζ = 1`**, for `a > 0` and `ζ > 0`.

* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`

The result is `AxiomRecObs (seqCount a ζ) ↔ ζ = 1`. -/
theorem seqCount_rec_iff {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) :
    AxiomRecObs (seqCount a ζ) ↔ ζ = 1 :=
  ⟨fun hR => obsReadingExponentOne _ a ζ ha (seqCount_full ha.le hζ.ne') (seqCount_c1 a ζ) hR,
    fun e => e ▸ seqCount_rec_one a⟩

end SafeAgents

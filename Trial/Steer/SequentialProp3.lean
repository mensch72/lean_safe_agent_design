import Trial.Steer.SequentialBounds

/-!
# Trial: Proposition 3 on the layered model, parts (a) and (e), and R_0 = |G| (task 4.5 (B))

`notes/steerability.md`, Section 3; the objects are those of `Trial/Steer/Sequential.lean`.
Proved as stated there: `prop3a` (Ĉ ≤ C), `prevRec_zero_eq_card` (R_0 = |G|) and `prop3e`
(M ≤ min Ĉ ≤ min C).  On the way: `worstPath_bounds` (M lies in [0, 1]) and
`worstPath_le_capGreedy` (M(s) ≤ Ĉ^g(s) for every goal g of G(s)).
-/

namespace SafeAgents

namespace Steerability

namespace LayeredModel

variable {K C St Ah Ar : Type}

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq C]

/-! ### Proposition 3(a) -/

/-- **Prop. 3(a).**  Ĉ^g(s) ≤ C^g(s).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `g`: the goal
* `hg`: the hypothesis that every cell of `g` is listed
* `s`: the state
* `hlen`: the hypothesis that `g` has at most `T s` cells

The result is `Ĉ^g(s) ≤ C^g(s)`. -/
theorem prop3a (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c)
    (g : List C) (hg : ∀ c ∈ g, c ∈ M.cells) (s : St) (hlen : g.length ≤ M.T s) :
    M.capGreedy greedy g s ≤ M.capNote g s := by
  induction g generalizing s with
  | nil => exact le_rfl
  | cons c g ih =>
    rw [List.length_cons] at hlen
    have hs : 0 < M.T s := by omega
    have hmem := (hgr s hs c).1
    rw [capGreedy_cons M greedy c g s (hq s hs c (hg c List.mem_cons_self)).ne', capNote]
    refine le_trans ?_ (le_maxD_of_mem 0 _ (List.mem_map_of_mem hmem))
    refine expect_mono_of_charges _ (succ_isProb M hM hs hmem).1 _ _ fun s' hs' => ?_
    have hT := succ_T M hM hs hmem hs'
    exact mul_le_mul_of_nonneg_left
      (ih (fun d hd => hg d (List.mem_cons_of_mem _ hd)) s' (by omega)) (avoid_bounds M hM s' c).1

/-! ### The recursion at exponent 0 counts the goals -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the expectation under the kernel of (13), written out.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions
* `e`: the integer exponent
* `s`: the state
* `f`: the integrand

The result is `E_{K_e(s)} f = Σ_c q(s, c)^e E_{σ̃(s, c)} f`, and 0 where `T s = 0`. -/
theorem expect_prevKernel [LinearOrder K] (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah)
    (e : ℤ) (s : St) (f : St → K) :
    (M.prevKernel greedy e s).expect f = if M.T s = 0 then 0 else
      (M.cells.map fun c => M.prevCap s c ^ e * (M.sigTilde greedy s c).expect f).sum := by
  unfold prevKernel
  split_ifs
  · rfl
  · rw [FinDist.expect_bind, expect_ofFn]

/-- **R_0(s) = |G(s)|** (plan Section 5.4, "to be proved"), under the laws of the type and q > 0.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `s`: the state

The result is `R_0(s) = |G(s)|`. -/
theorem prevRec_zero_eq_card (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c)
    (s : St) : M.prevRec greedy 0 s = (goalsUpTo M.cells (M.T s)).length := by
  have h := prevRec_unique M hM greedy hgr 0
    (fun s => ((goalsUpTo M.cells (M.T s)).length : K)) fun s => ?_
  · exact (congrFun h s).symm
  rw [expect_prevKernel]
  by_cases hT : M.T s = 0
  · simp [hT, goalsUpTo, goalsOfLength]
  have hs := Nat.pos_of_ne_zero hT
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hT
  have h1 : ∀ c ∈ M.cells, M.prevCap s c ^ (0 : ℤ) * (M.sigTilde greedy s c).expect
      (fun s' => ((goalsUpTo M.cells (M.T s')).length : K))
        = ((goalsUpTo M.cells n).length : K) := by
    intro c hc
    rw [zpow_zero, one_mul, expect_congr_of_charges _ _
      (fun _ => ((goalsUpTo M.cells n).length : K)) fun s' hs' => ?_,
      expect_const_of_mass _ (sigTilde_isProb M hM greedy hgr hs (hq s hs c hc)).2]
    have hT' := sigTilde_T M hM greedy hgr hs hs'
    rw [show M.T s' = n by omega]
  rw [ite_eq_right hT, List.map_congr_left h1, hn]
  have h2 := sum_goalsUpTo_succ M.cells (fun _ => (1 : K)) n
  simpa [List.map_const', List.sum_replicate] using h2

/-! ### Proposition 3(e) -/

omit [DecidableEq C] in
/-- the minimum of values in [0, 1], with 1 for the empty list, lies in [0, 1].

* `K`: the values
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `l`: the list
* `h`: the hypothesis that every member lies in [0, 1]

The result is `0 ≤ minD 1 l ≤ 1`. -/
theorem minD_one_bounds (l : List K) (h : ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ minD 1 l ∧ minD 1 l ≤ 1 := by
  refine ⟨le_minD_of_forall _ _ _ (fun _ => zero_le_one) fun x hx => (h x hx).1, ?_⟩
  by_cases hl : l = []
  · subst hl
    exact le_rfl
  · exact (h _ (minD_mem 1 l hl)).2

/-- the worst-path product `M(s)` lies in [0, 1].

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `s`: the state

The result is `0 ≤ M(s) ≤ 1`. -/
theorem worstPath_bounds (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (s : St) :
    0 ≤ M.worstPath greedy s ∧ M.worstPath greedy s ≤ 1 := by
  induction hn : M.T s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rw [worstPath_eq M hM greedy hgr s, worstStep]
    split_ifs with hT
    · exact ⟨zero_le_one, le_rfl⟩
    have hs := Nat.pos_of_ne_zero hT
    refine minD_one_bounds _ fun x hx => ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    have hq := prevCap_bounds M hM hs c
    have hm := minD_one_bounds ((M.sigTilde greedy s c).support.map (M.worstPath greedy))
      fun y hy => by
        obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hy
        have hT' := sigTilde_T M hM greedy hgr hs ((FinDist.mem_support_iff _ _).1 hs')
        exact ih (M.T s') (by omega) s' rfl
    exact ⟨mul_nonneg hq.1 hm.1, (mul_le_of_le_one_left hm.1 hq.2).trans hm.2⟩

/-- the worst-path product is at most the greedy capability of every goal in `G(s)`.

* `g`: the goal
* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left

The leading ∀ binds the goal `g` and the state `s`; the unnamed hypotheses are that the cells of
`g` are listed and `g.length ≤ T s`.  The result is `M(s) ≤ Ĉ^g(s)`. -/
theorem worstPath_le_capGreedy (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (greedy : St → C → Ah) (hgr : M.IsGreedy greedy)
    (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c) :
    ∀ g : List C, (∀ c ∈ g, c ∈ M.cells) → ∀ s : St, g.length ≤ M.T s →
      M.worstPath greedy s ≤ M.capGreedy greedy g s
  | [], _, s, _ => (worstPath_bounds M hM greedy hgr s).2
  | c :: g, hg, s, h => by
      rw [List.length_cons] at h
      have hs : 0 < M.T s := by omega
      have hcm := hg c List.mem_cons_self
      have hc := hq s hs c hcm
      rw [worstPath_eq M hM greedy hgr s, worstStep, ite_eq_right hs.ne', capGreedy]
      refine (minD_le_of_mem 1 _ (List.mem_map_of_mem hcm)).trans
        (mul_le_mul_of_nonneg_left ?_ hc.le)
      refine le_expect_of_isProb _ (sigTilde_isProb M hM greedy hgr hs hc) _ _ fun s' hs' => ?_
      have hT := sigTilde_T M hM greedy hgr hs hs'
      exact (minD_le_of_mem 1 _ (List.mem_map_of_mem
        ((FinDist.mem_support_iff _ _).2 hs'))).trans
        (worstPath_le_capGreedy M hM greedy hgr hq g
          (fun d hd => hg d (List.mem_cons_of_mem _ hd)) s' (by omega))

/-- **Prop. 3(e).**  M(s) ≤ min_{g ∈ G(s)} Ĉ^g(s) ≤ min_{g ∈ G(s)} C^g(s).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `s`: the state

The result is the two displayed inequalities. -/
theorem prop3e (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c)
    (s : St) :
    M.worstPath greedy s ≤ minD 1 ((goalsUpTo M.cells (M.T s)).map fun g => M.capGreedy greedy g s)
      ∧ minD 1 ((goalsUpTo M.cells (M.T s)).map fun g => M.capGreedy greedy g s)
        ≤ minD 1 ((goalsUpTo M.cells (M.T s)).map fun g => M.capNote g s) := by
  refine ⟨le_minD_of_forall _ _ _ (fun _ => (worstPath_bounds M hM greedy hgr s).2)
    fun x hx => ?_, minD_map_mono _ _ _ _ fun g hg => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hl, hc⟩ := (mem_goalsUpTo _ _ _).1 hg
    exact worstPath_le_capGreedy M hM greedy hgr hq g hc s hl
  · obtain ⟨hl, hc⟩ := (mem_goalsUpTo _ _ _).1 hg
    exact prop3a M hM greedy hgr hq g hc s hl

end LayeredModel

end Steerability

end SafeAgents

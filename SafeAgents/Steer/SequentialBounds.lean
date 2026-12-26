import SafeAgents.Steer.SequentialAux

/-!
# Laws and bounds of the note's sequential model (task 4.5 (B))

Technical lemmas on the objects of `SafeAgents/Steer/Sequential.lean` (`notes/steerability.md`,
Section 3): `succ` and `sigTilde` are probability laws on the next layer; `avoid`, `prevCap` and
`capNote` lie in [0, 1] and `capGreedy` in (0, 1] (for goals of listed cells that fit the
horizon, with q > 0); `capGreedy_cons` is the recursion (12) without the division,
`Ĉ^{c::g}(s) = E_{σ(s, c)} avoid(·, c) Ĉ^g`.
-/

namespace SafeAgents

namespace Steerability

namespace LayeredModel

variable {K C St Ah Ar : Type}

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq C]

/-- `avoid s c` is a probability.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `s`: the state
* `c`: the cell

The result is `0 ≤ avoid s c ≤ 1`. -/
theorem avoid_bounds (M : LayeredModel K St Ah Ar C) (hM : M.WF) (s : St) (c : C) :
    0 ≤ M.avoid s c ∧ M.avoid s c ≤ 1 := by
  unfold avoid
  rw [mass_filter_eq_expect]
  constructor
  · refine sub_nonneg.2 (expect_le_of_isProb _ (hM.pol_prob s) _ 1 fun a _ => ?_)
    split_ifs
    · exact le_rfl
    · exact zero_le_one
  · refine sub_le_self _ (le_expect_of_isProb _ (hM.pol_prob s) _ 0 fun a _ => ?_)
    split_ifs
    · exact zero_le_one
    · exact le_rfl

omit [DecidableEq C] in
/-- the successor law is a probability law where a step is left and the action is on the menu.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `M`: the model
* `hM`: the laws of the model
* `s`: the state
* `hs`: the hypothesis that a step is left
* `ah`: the overseer's action
* `ha`: the hypothesis that `ah` is on the menu

The result is `(M.succ s ah).IsProb`. -/
theorem succ_isProb (M : LayeredModel K St Ah Ar C) (hM : M.WF) {s : St} (hs : 0 < M.T s)
    {ah : Ah} (ha : ah ∈ M.menuH s) : (M.succ s ah).IsProb :=
  (hM.pol_prob s).bind fun p _ _ => hM.joint_prob s hs ah ha p.1

omit [IsStrictOrderedRing K] [DecidableEq C] in
/-- a charged successor has one step fewer.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `M`: the model
* `hM`: the laws of the model
* `s`: the state
* `hs`: the hypothesis that a step is left
* `ah`: the overseer's action
* `ha`: the hypothesis that `ah` is on the menu
* `s'`: the successor
* `h`: the hypothesis that the successor law charges `s'`

The result is `T s' + 1 = T s`. -/
theorem succ_T (M : LayeredModel K St Ah Ar C) (hM : M.WF) {s : St} (hs : 0 < M.T s) {ah : Ah}
    (ha : ah ∈ M.menuH s) {s' : St} (h : (M.succ s ah).Charges s') : M.T s' + 1 = M.T s := by
  obtain ⟨ar, -, har⟩ := FinDist.Charges.of_bind h
  exact hM.joint_T s hs ah ha ar s' har

/-- the prevention capability `q(s, c)` lies in [0, 1] where a step is left.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `s`: the state
* `hs`: the hypothesis that a step is left
* `c`: the cell

The result is `0 ≤ q(s, c) ≤ 1`. -/
theorem prevCap_bounds (M : LayeredModel K St Ah Ar C) (hM : M.WF) {s : St} (hs : 0 < M.T s)
    (c : C) : 0 ≤ M.prevCap s c ∧ M.prevCap s c ≤ 1 := by
  obtain ⟨ah, ha, h⟩ := List.mem_map.1 (maxD_mem 0 ((M.menuH s).map fun ah =>
    (M.succ s ah).expect fun s' => M.avoid s' c) (by simpa using hM.menu_ne s hs))
  unfold prevCap
  rw [← h]
  have hp := succ_isProb M hM hs ha
  exact ⟨le_expect_of_isProb _ hp _ 0 fun s' _ => (avoid_bounds M hM s' c).1,
    expect_le_of_isProb _ hp _ 1 fun s' _ => (avoid_bounds M hM s' c).2⟩

omit [IsStrictOrderedRing K] in
/-- a state charged by σ̃(s, c) has one step fewer.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `s`: the state
* `hs`: the hypothesis that a step is left
* `c`: the cell
* `s'`: the successor
* `h`: the hypothesis that σ̃(s, c) charges `s'`

The result is `T s' + 1 = T s`. -/
theorem sigTilde_T (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) {s : St} (hs : 0 < M.T s) {c : C} {s' : St}
    (h : (M.sigTilde greedy s c).Charges s') : M.T s' + 1 = M.T s :=
  succ_T M hM hs (hgr s hs c).1 (FinDist.charges_reweight h)

omit [IsStrictOrderedRing K] in
/-- **the division of (10) cancels**: `q(s, c) · E_{σ̃(s, c)} f = E_{σ(s, c)} avoid(·, c) f`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions
* `s`: the state
* `c`: the cell
* `hq`: the hypothesis `q(s, c) ≠ 0`
* `f`: the integrand

The result is the displayed equation. -/
theorem prevCap_mul_expect_sigTilde (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah)
    (s : St) (c : C) (hq : M.prevCap s c ≠ 0) (f : St → K) :
    M.prevCap s c * (M.sigTilde greedy s c).expect f
      = (M.succ s (greedy s c)).expect fun s' => M.avoid s' c * f s' := by
  unfold sigTilde sig
  rw [FinDist.expect_reweight, ← FinDist.expect_const_mul]
  congr 1
  funext s'
  rw [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hq]

/-- σ̃(s, c) is a probability law where a step is left and `q(s, c) > 0`.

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
* `hs`: the hypothesis that a step is left
* `c`: the cell
* `hq`: the hypothesis `q(s, c) > 0`

The result is `(M.sigTilde greedy s c).IsProb`. -/
theorem sigTilde_isProb (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) {s : St} (hs : 0 < M.T s) {c : C} (hq : 0 < M.prevCap s c) :
    (M.sigTilde greedy s c).IsProb := by
  constructor
  · intro p hp
    obtain ⟨p', hp', rfl⟩ := FinDist.mem_entries_reweight.1 hp
    exact mul_nonneg ((succ_isProb M hM hs (hgr s hs c).1).1 p' hp')
      (div_nonneg (avoid_bounds M hM _ c).1 hq.le)
  · have h := prevCap_mul_expect_sigTilde M greedy s c hq.ne' fun _ => 1
    rw [← FinDist.mass_eq_expect] at h
    simp only [mul_one] at h
    rw [(hgr s hs c).2] at h
    exact mul_left_cancel₀ hq.ne' (h.trans (mul_one _).symm)

/-- the note's capability `C^g(s)` lies in [0, 1] for a goal that fits the horizon.

* `g`: the rest of the goal
* `s`: the state
* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model

The leading ∀ binds the goal `g` and the state `s`; the unnamed hypothesis is
`g.length ≤ T s`.  The result is `0 ≤ C^g(s) ≤ 1`. -/
theorem capNote_bounds (M : LayeredModel K St Ah Ar C) (hM : M.WF) : ∀ (g : List C) (s : St),
    g.length ≤ M.T s → 0 ≤ M.capNote g s ∧ M.capNote g s ≤ 1
  | [], _, _ => ⟨zero_le_one, le_rfl⟩
  | c :: g, s, h => by
      rw [List.length_cons] at h
      have hs : 0 < M.T s := by omega
      obtain ⟨ah, ha, hv⟩ := List.mem_map.1 (maxD_mem 0 ((M.menuH s).map fun ah =>
        (M.succ s ah).expect fun s' => M.avoid s' c * M.capNote g s')
        (by simpa using hM.menu_ne s hs))
      rw [capNote, ← hv]
      have hp := succ_isProb M hM hs ha
      have hb : ∀ s', (M.succ s ah).Charges s' →
          0 ≤ M.avoid s' c * M.capNote g s' ∧ M.avoid s' c * M.capNote g s' ≤ 1 := by
        intro s' hs'
        have hT := succ_T M hM hs ha hs'
        have h1 := capNote_bounds M hM g s' (by omega)
        have h2 := avoid_bounds M hM s' c
        exact ⟨mul_nonneg h2.1 h1.1, (mul_le_of_le_one_left h1.1 h2.2).trans h1.2⟩
      exact ⟨le_expect_of_isProb _ hp _ 0 fun s' hs' => (hb s' hs').1,
        expect_le_of_isProb _ hp _ 1 fun s' hs' => (hb s' hs').2⟩

omit [IsStrictOrderedRing K] in
/-- **the recursion (12) without the division**: `Ĉ^{c::g}(s) = E_{σ(s, c)} avoid(·, c) Ĉ^g`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions
* `c`: the first cell of the goal
* `g`: the rest of the goal
* `s`: the state
* `hq`: the hypothesis `q(s, c) ≠ 0`

The result is the displayed equation. -/
theorem capGreedy_cons (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) (c : C)
    (g : List C) (s : St) (hq : M.prevCap s c ≠ 0) :
    M.capGreedy greedy (c :: g) s
      = (M.succ s (greedy s c)).expect fun s' => M.avoid s' c * M.capGreedy greedy g s' :=
  prevCap_mul_expect_sigTilde M greedy s c hq _

/-- the greedy capability `Ĉ^g(s)` lies in (0, 1] for a goal of listed cells that fits the
horizon.

* `g`: the rest of the goal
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
`g` are listed and `g.length ≤ T s`.  The result is `0 < Ĉ^g(s) ≤ 1`. -/
theorem capGreedy_bounds (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c) :
    ∀ g : List C, (∀ c ∈ g, c ∈ M.cells) → ∀ s : St, g.length ≤ M.T s →
      0 < M.capGreedy greedy g s ∧ M.capGreedy greedy g s ≤ 1
  | [], _, _, _ => ⟨zero_lt_one, le_rfl⟩
  | c :: g, hg, s, h => by
      rw [List.length_cons] at h
      have hs : 0 < M.T s := by omega
      have hc := hq s hs c (hg c List.mem_cons_self)
      have hp := sigTilde_isProb M hM greedy hgr hs hc
      have ih : ∀ s', (M.sigTilde greedy s c).Charges s' →
          0 < M.capGreedy greedy g s' ∧ M.capGreedy greedy g s' ≤ 1 := by
        intro s' hs'
        have hT := sigTilde_T M hM greedy hgr hs hs'
        exact capGreedy_bounds M hM greedy hgr hq g
          (fun d hd => hg d (List.mem_cons_of_mem _ hd)) s' (by omega)
      have h0 := expect_pos_of_isProb _ hp _ fun s' hs' => (ih s' hs').1
      have h1 := expect_le_of_isProb _ hp _ 1 fun s' hs' => (ih s' hs').2
      rw [capGreedy]
      exact ⟨mul_pos hc h0, (mul_le_of_le_one_left h0.le (prevCap_bounds M hM hs c).2).trans h1⟩

end LayeredModel

end Steerability

end SafeAgents

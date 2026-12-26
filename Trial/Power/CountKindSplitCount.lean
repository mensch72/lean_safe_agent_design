import Trial.Power.CountKindSplit

/-!
# Trial: events of different kinds, 1: the counts of a round played in two sub-rounds (wave 12)

The counts of step G3 (`Trial/Power/CountSMCounts.lean`) on a model `M` and on a model `M'` that
plays some rounds of `M` in two sub-rounds (`RoundModel.SubRounds`,
`Trial/Power/CountKindSplit.lean`). `d` is the wait of the whole round, `u` the part of it at the
second sub-round.

* **The count of a split round** (`durShapeCount_subRound`): a count with the shape
  `c(d) + δ(d) Σ q^ζ V` gives the split round
  `c(d − u) + δ(d − u) (c(u) Σ_y q₁(y)^ζ + δ(u) Σ_x q(x)^ζ V(x))`, with `q₁(y)` the aim probability
  at the outcome `y` of the first sub-round and `x` the successors of the whole round.
* **The wait at the first sub-round** (`durShapeCount_subRounds`; for D-t `dtCount_subRounds` and
  `dtCountOne_subRounds`): with `c(0) = 0` and `δ(0) = 1` the two models have the same count at
  every state of `M`. So under D-t a sub-round without a wait adds no goal.
* **The wait elsewhere** (`dtCount_subRound_defect`, `dtCount_subRound_iff`): D-t gives the split
  round `δ(d − u) c(u) (1 − Σ_y q₁(y)^ζ)` less than the whole round; the two agree exactly if
  `u = 0` or `Σ_y q₁(y)^ζ = 1`. With the whole wait at the last sub-round the immediate term
  `c(d)` is multiplied by `Σ_y q₁(y)^ζ` (`dtCount_subRound_last`).
* **Every round counts 1** (`n2Count_subRound`): N2 counts the outcomes `y` as goals, with the term
  `a^ζ Σ_y q₁(y)^ζ`, and discounts the successors once more. So the unit-wait count depends on how
  finely the model resolves its rounds.

**Status**: every claim is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set RoundModel

variable {n : ℕ} {St Ar Ah Γ St' Ar' Ah' Γ' : Type}

/-! ### The count of a split round -/

/-- the recursion of a count with a shape, as a sum over the successors.

* `c`, `δ`, `ζ`: the shape, as in `durShapeCount`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model of the Round domain (implicit)
* `hM`: the laws of `M`
* `d`: the durations
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is `V(s) = c (d s) + δ (d s) Σ_x q(s, x)^ζ V(x)` for `V = durShapeCount c δ ζ`. -/
theorem durShapeCount_sum (c δ : ℝ → ℝ) (ζ : ℝ) {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF)
    (d : St → ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (durShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) πr h s =
      c (d s) + δ (d s) * ∑ x ∈ M.children s, M.aimProb πr h s x ^ ζ *
        (durShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) πr h x := by
  rw [durShapeCount_rec c δ ζ hM.form d πr h s, durRule, durPairs, Multiset.map_map]
  rfl

/-- **The count of a round played in two sub-rounds**, for a count with the shape
`c(d) + δ(d) Σ q^ζ V`: with the part `u` of the wait `d` at the second sub-round it is
`c(d − u) + δ(d − u) (c(u) Σ_y q₁(y)^ζ + δ(u) Σ_x q(x)^ζ V(x))`. The outcomes `y` of the first
sub-round enter as goals of their own, with the weight `c(u)`.

* `c`, `δ`, `ζ`: the shape (`c`, `δ` explicit)
* `n`, `St`, `Ar`, `Ah`, `Γ`, `St'`, `Ar'`, `Ah'`, `Γ'`: as in `RoundModel.SubRounds` (implicit)
* `M`, `M'`, `e`, `S`: the two models, the map of the states and the split states (implicit)
* `hR`: `M.SubRounds M' e S`
* `hM'`: `M'.WF`
* `πr`, `πr'`, `h`: the robots' policies and the human (implicit)
* `hπ'`: `πr'` is a policy on the robot's menus
* `hA`: the aims agree
* `hrec`: the successors record the outcome of the first sub-round
* `d`, `d'`, `u`: the durations in both models and the part at the second sub-round (implicit)
* `hw`: `M'.SubRoundWaits d d' e S u`
* `s`: the state (implicit)
* `hs`: its round is split

The result is that equality at `e s`, with the values of `M'` at the successors `e x`. -/
theorem durShapeCount_subRound (c δ : ℝ → ℝ) (ζ : ℝ) {M : RoundModel n St Ar Ah Γ ℝ}
    {M' : RoundModel n St' Ar' Ah' Γ' ℝ} {e : St → St'} {S : Set St} (hR : M.SubRounds M' e S)
    (hM' : M'.WF) {πr : St → FinDist ℝ Ar} {πr' : St' → FinDist ℝ Ar'}
    (hπ' : IsPolicy M'.robotMenu πr') {h : Fin n} (hA : M.SubRoundAims πr M' πr' h e S)
    (hrec : M'.SubRoundRecorded e S) {d : St → ℝ} {d' : St' → ℝ} {u : St → ℝ}
    (hw : M'.SubRoundWaits d d' e S u) {s : St} (hs : s ∈ S) :
    (durShapeCount c δ ζ).val (SemiMarkovModel.ofDur M' d') πr' h (e s) =
      c (d s - u s) + δ (d s - u s) *
        (c (u s) * ∑ y ∈ M'.children (e s), M'.aimProb πr' h (e s) y ^ ζ +
          δ (u s) * ∑ x ∈ M.children s, M.aimProb πr h s x ^ ζ *
            (durShapeCount c δ ζ).val (SemiMarkovModel.ofDur M' d') πr' h (e x)) := by
  rw [durShapeCount_sum c δ ζ hM' d' πr' h (e s), hw.first s hs]
  congr 2
  rw [← hR.sum_eq hM' hπ' hA hrec ζ hs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [durShapeCount_sum c δ ζ hM' d' πr' h y, hw.second s hs y (mem_children.1 hy)]
  ring

/-- **With the wait at the first sub-round the split changes no count**: a count with a shape in
which `c(0) = 0` and `δ(0) = 1` (a state with the wait 0 counts nothing itself and does not
discount) has the same value at every state of `M` in both models, if the aims agree and the
successors record the outcome of the first sub-round.

* `c`, `δ`, `ζ`: the shape (implicit)
* `hc`: `c 0 = 0`
* `hδ`: `δ 0 = 1`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `St'`, `Ar'`, `Ah'`, `Γ'`: as in `RoundModel.SubRounds` (implicit)
* `M`, `M'`, `e`, `S`: the two models, the map of the states and the split states (implicit)
* `hR`: `M.SubRounds M' e S`
* `hM`, `hM'`: the laws of the two models
* `πr`, `πr'`, `h`: the robots' policies and the human (implicit)
* `hπ'`: `πr'` is a policy on the robot's menus
* `hA`: the aims agree
* `hrec`: the successors record the outcome of the first sub-round
* `d`, `d'`: the durations in both models (implicit)
* `hw`: the whole wait is at the first sub-round
* `s`: the state

The result is the equality of the two counts at `s` and `e s`. -/
theorem durShapeCount_subRounds {c δ : ℝ → ℝ} {ζ : ℝ} (hc : c 0 = 0) (hδ : δ 0 = 1)
    {M : RoundModel n St Ar Ah Γ ℝ} {M' : RoundModel n St' Ar' Ah' Γ' ℝ} {e : St → St'}
    {S : Set St} (hR : M.SubRounds M' e S) (hM : M.WF) (hM' : M'.WF) {πr : St → FinDist ℝ Ar}
    {πr' : St' → FinDist ℝ Ar'} (hπ' : IsPolicy M'.robotMenu πr') {h : Fin n}
    (hA : M.SubRoundAims πr M' πr' h e S) (hrec : M'.SubRoundRecorded e S) {d : St → ℝ}
    {d' : St' → ℝ} (hw : M'.SubRoundWaits d d' e S fun _ => 0) (s : St) :
    (durShapeCount c δ ζ).val (SemiMarkovModel.ofDur M' d') πr' h (e s) =
      (durShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) πr h s := by
  suffices ∀ k s, M.rank s < k →
      (durShapeCount c δ ζ).val (SemiMarkovModel.ofDur M' d') πr' h (e s) =
        (durShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hk
    have hsum : ∑ x ∈ M.children s, M.aimProb πr h s x ^ ζ *
          (durShapeCount c δ ζ).val (SemiMarkovModel.ofDur M' d') πr' h (e x) =
        ∑ x ∈ M.children s, M.aimProb πr h s x ^ ζ *
          (durShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) πr h x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have := rank_lt_of_isChild hM.form (mem_children.1 hx)
      rw [ih x (by omega)]
    rw [durShapeCount_sum c δ ζ hM d πr h s, ← hsum]
    by_cases hs : s ∈ S
    · rw [durShapeCount_subRound c δ ζ hR hM' hπ' hA hrec hw hs]
      simp only [hc, hδ, sub_zero, zero_mul, zero_add, one_mul]
    · rw [durShapeCount_sum c δ ζ hM' d' πr' h (e s), hw.kept s hs, hR.sum_eq_kept hA ζ hs]

/-! ### D-t -/

/-- **D-t does not see that a round is played in two sub-rounds**, if the wait is at the first
sub-round, the aims agree and the successors record the outcome of the first sub-round (target 1 of
gap (ii); question B4 for sub-rounds). The outcomes of the first sub-round are states with the wait
0 and count nothing.

* `a`, `ζ`: the discount per unit of time and the exponent
* `n`, `St`, `Ar`, `Ah`, `Γ`, `St'`, `Ar'`, `Ah'`, `Γ'`: as in `RoundModel.SubRounds` (implicit)
* `M`, `M'`, `e`, `S`: the two models, the map of the states and the split states (implicit)
* `hR`: `M.SubRounds M' e S`
* `hM`, `hM'`: the laws of the two models
* `πr`, `πr'`, `h`: the robots' policies and the human (implicit)
* `hπ'`: `πr'` is a policy on the robot's menus
* `hA`: the aims agree
* `hrec`: the successors record the outcome of the first sub-round
* `d`, `d'`: the durations in both models (implicit)
* `hw`: the whole wait is at the first sub-round
* `s`: the state

The result is the equality of the two counts `dtCount a ζ` at `s` and `e s`. -/
theorem dtCount_subRounds (a ζ : ℝ) {M : RoundModel n St Ar Ah Γ ℝ}
    {M' : RoundModel n St' Ar' Ah' Γ' ℝ} {e : St → St'} {S : Set St} (hR : M.SubRounds M' e S)
    (hM : M.WF) (hM' : M'.WF) {πr : St → FinDist ℝ Ar} {πr' : St' → FinDist ℝ Ar'}
    (hπ' : IsPolicy M'.robotMenu πr') {h : Fin n} (hA : M.SubRoundAims πr M' πr' h e S)
    (hrec : M'.SubRoundRecorded e S) {d : St → ℝ} {d' : St' → ℝ}
    (hw : M'.SubRoundWaits d d' e S fun _ => 0) (s : St) :
    (dtCount a ζ).val (SemiMarkovModel.ofDur M' d') πr' h (e s) =
      (dtCount a ζ).val (SemiMarkovModel.ofDur M d) πr h s :=
  durShapeCount_subRounds (by simp) (by simp) hR hM hM' hπ' hA hrec hw s

/-- **D-t without discounting does not see it either** (`dtCount_subRounds` for `a = 1`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `St'`, `Ar'`, `Ah'`, `Γ'`: the number of humans, the states, the
  robot's actions, the humans' actions, the goals of the humans, the states, the robot's actions,
  the humans' actions, the goals of the humans (implicit)
* `M`: the model of the Round domain (implicit)
* `M'`: the second model (implicit)
* `e`: the map of the states (implicit)
* `S`: a set of states (implicit)
* `πr`: the robot's policy (implicit)
* `πr'`: the robot's policy in the second model (implicit)
* `h`: the human (implicit)
* `hA`: the aims agree
* `hrec`: the successors record the outcome of the first sub-round
* `d`: the durations (implicit)
* `d'`: a number for each state of the second model (implicit)
* `hw`: the whole wait is at the first sub-round
* `s`: the state
* `hR`, `hM`, `hM'`, `hπ'`: `M.SubRounds M' e S`; `M.WF`; `M'.WF`; `IsPolicy M'.robotMenu πr'`
* `ζ`: the exponent
* the other arguments are those of `dtCount_subRounds`

The result is the equality of the two counts `dtCountOne ζ` at `s` and `e s`. -/
theorem dtCountOne_subRounds (ζ : ℝ) {M : RoundModel n St Ar Ah Γ ℝ}
    {M' : RoundModel n St' Ar' Ah' Γ' ℝ} {e : St → St'} {S : Set St} (hR : M.SubRounds M' e S)
    (hM : M.WF) (hM' : M'.WF) {πr : St → FinDist ℝ Ar} {πr' : St' → FinDist ℝ Ar'}
    (hπ' : IsPolicy M'.robotMenu πr') {h : Fin n} (hA : M.SubRoundAims πr M' πr' h e S)
    (hrec : M'.SubRoundRecorded e S) {d : St → ℝ} {d' : St' → ℝ}
    (hw : M'.SubRoundWaits d d' e S fun _ => 0) (s : St) :
    (dtCountOne ζ).val (SemiMarkovModel.ofDur M' d') πr' h (e s) =
      (dtCountOne ζ).val (SemiMarkovModel.ofDur M d) πr h s :=
  durShapeCount_subRounds rfl rfl hR hM hM' hπ' hA hrec hw s

/-- **What D-t loses when a part of the wait is not at the first sub-round**: with the part `u` of
the wait `d` at the second sub-round, D-t at the split round is the rule of the whole round (at the
values of the successors in `M'`) less `a^(ζ(d − u)) c(u) (1 − Σ_y q₁(y)^ζ)`, with
`c(u) = (1 − a^(ζu))/(1 − a^ζ)`: the time `u` is spent in one of the outcomes `y`, not in the state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `St'`, `Ar'`, `Ah'`, `Γ'`: the number of humans, the states, the
  robot's actions, the humans' actions, the goals of the humans, the states, the robot's actions,
  the humans' actions, the goals of the humans (implicit)
* `M`: the model of the Round domain (implicit)
* `M'`: the second model (implicit)
* `e`: the map of the states (implicit)
* `S`: a set of states (implicit)
* `πr`: the robot's policy (implicit)
* `πr'`: the robot's policy in the second model (implicit)
* `h`: the human (implicit)
* `hA`: the aims agree
* `hrec`: the successors record the outcome of the first sub-round
* `d`: the durations (implicit)
* `d'`: a number for each state of the second model (implicit)
* `hR`, `hM'`, `hπ'`: `M.SubRounds M' e S`; `M'.WF`; `IsPolicy M'.robotMenu πr'`
* `a`, `ζ`: the discount per unit of time and the exponent (implicit)
* `ha`: `0 < a`
* `u`: the part of the wait at the second sub-round (implicit)
* `hw`: `M'.SubRoundWaits d d' e S u`
* `s`: the state (implicit)
* `hs`: its round is split
* the other arguments are those of `dtCount_subRounds`

The result is that equality. -/
theorem dtCount_subRound_defect {a ζ : ℝ} (ha : 0 < a) {M : RoundModel n St Ar Ah Γ ℝ}
    {M' : RoundModel n St' Ar' Ah' Γ' ℝ} {e : St → St'} {S : Set St} (hR : M.SubRounds M' e S)
    (hM' : M'.WF) {πr : St → FinDist ℝ Ar} {πr' : St' → FinDist ℝ Ar'}
    (hπ' : IsPolicy M'.robotMenu πr') {h : Fin n} (hA : M.SubRoundAims πr M' πr' h e S)
    (hrec : M'.SubRoundRecorded e S) {d : St → ℝ} {d' : St' → ℝ} {u : St → ℝ}
    (hw : M'.SubRoundWaits d d' e S u) {s : St} (hs : s ∈ S) :
    (dtCount a ζ).val (SemiMarkovModel.ofDur M' d') πr' h (e s) =
      (1 - a ^ (ζ * d s)) / (1 - a ^ ζ) + a ^ (ζ * d s) *
          ∑ x ∈ M.children s, M.aimProb πr h s x ^ ζ *
            (dtCount a ζ).val (SemiMarkovModel.ofDur M' d') πr' h (e x) -
        a ^ (ζ * (d s - u s)) * ((1 - a ^ (ζ * u s)) / (1 - a ^ ζ)) *
          (1 - ∑ y ∈ M'.children (e s), M'.aimProb πr' h (e s) y ^ ζ) := by
  have hexp : a ^ (ζ * d s) = a ^ (ζ * (d s - u s)) * a ^ (ζ * u s) := by
    rw [← Real.rpow_add ha]
    congr 1
    ring
  unfold dtCount
  rw [durShapeCount_subRound _ _ ζ hR hM' hπ' hA hrec hw hs, hexp]
  ring

/-- **With the whole wait at the last sub-round the immediate term is multiplied by
`Σ_y q₁(y)^ζ`**: D-t at the split round is `c(d) Σ_y q₁(y)^ζ + a^(ζd) Σ_x q(x)^ζ V(x)`. The time of
the round is spent in one of the outcomes `y` of the first sub-round, each a goal of its own.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `St'`, `Ar'`, `Ah'`, `Γ'`: the number of humans, the states, the
  robot's actions, the humans' actions, the goals of the humans, the states, the robot's actions,
  the humans' actions, the goals of the humans (implicit)
* `M`: the model of the Round domain (implicit)
* `M'`: the second model (implicit)
* `e`: the map of the states (implicit)
* `S`: a set of states (implicit)
* `πr`: the robot's policy (implicit)
* `πr'`: the robot's policy in the second model (implicit)
* `h`: the human (implicit)
* `hA`: the aims agree
* `hrec`: the successors record the outcome of the first sub-round
* `d`: the durations (implicit)
* `d'`: a number for each state of the second model (implicit)
* `hR`, `hM'`, `hπ'`: `M.SubRounds M' e S`; `M'.WF`; `IsPolicy M'.robotMenu πr'`
* `a`, `ζ`: the discount per unit of time and the exponent
* `hw`: `M'.SubRoundWaits d d' e S d`
* `s`: the state (implicit)
* `hs`: its round is split
* the other arguments are those of `dtCount_subRounds`

The result is that equality. -/
theorem dtCount_subRound_last (a ζ : ℝ) {M : RoundModel n St Ar Ah Γ ℝ}
    {M' : RoundModel n St' Ar' Ah' Γ' ℝ} {e : St → St'} {S : Set St} (hR : M.SubRounds M' e S)
    (hM' : M'.WF) {πr : St → FinDist ℝ Ar} {πr' : St' → FinDist ℝ Ar'}
    (hπ' : IsPolicy M'.robotMenu πr') {h : Fin n} (hA : M.SubRoundAims πr M' πr' h e S)
    (hrec : M'.SubRoundRecorded e S) {d : St → ℝ} {d' : St' → ℝ}
    (hw : M'.SubRoundWaits d d' e S d) {s : St} (hs : s ∈ S) :
    (dtCount a ζ).val (SemiMarkovModel.ofDur M' d') πr' h (e s) =
      (1 - a ^ (ζ * d s)) / (1 - a ^ ζ) *
          ∑ y ∈ M'.children (e s), M'.aimProb πr' h (e s) y ^ ζ +
        a ^ (ζ * d s) * ∑ x ∈ M.children s, M.aimProb πr h s x ^ ζ *
          (dtCount a ζ).val (SemiMarkovModel.ofDur M' d') πr' h (e x) := by
  unfold dtCount
  rw [durShapeCount_subRound _ _ ζ hR hM' hπ' hA hrec hw hs]
  simp only [sub_self, mul_zero, Real.rpow_zero, zero_div, zero_add, one_mul]

/-- **When a split keeps the count of D-t**: for `0 < a ≠ 1` and `ζ ≠ 0` the split round has the
value of the rule of the whole round (at the values of the successors in `M'`) exactly if no part of
the wait is at the second sub-round or the first sub-round has `Σ_y q₁(y)^ζ = 1`. The sum is 1 for a
sure outcome; for `ζ = 1` it is 1 for an event that no mover influences.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `St'`, `Ar'`, `Ah'`, `Γ'`: the number of humans, the states, the
  robot's actions, the humans' actions, the goals of the humans, the states, the robot's actions,
  the humans' actions, the goals of the humans (implicit)
* `M`: the model of the Round domain (implicit)
* `M'`: the second model (implicit)
* `e`: the map of the states (implicit)
* `S`: a set of states (implicit)
* `πr`: the robot's policy (implicit)
* `πr'`: the robot's policy in the second model (implicit)
* `h`: the human (implicit)
* `hA`: the aims agree
* `hrec`: the successors record the outcome of the first sub-round
* `d`: the durations (implicit)
* `d'`: a number for each state of the second model (implicit)
* `hR`, `hM'`, `hπ'`: `M.SubRounds M' e S`; `M'.WF`; `IsPolicy M'.robotMenu πr'`
* `a`, `ζ`: the discount per unit of time and the exponent (implicit)
* `ha`, `ha1`: `0 < a` and `a ≠ 1`
* `hζ`: `ζ ≠ 0`
* `u`: the part of the wait at the second sub-round (implicit)
* `hw`: `M'.SubRoundWaits d d' e S u`
* `s`: the state (implicit)
* `hs`: its round is split
* the other arguments are those of `dtCount_subRounds`

The result is that equivalence. -/
theorem dtCount_subRound_iff {a ζ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hζ : ζ ≠ 0)
    {M : RoundModel n St Ar Ah Γ ℝ} {M' : RoundModel n St' Ar' Ah' Γ' ℝ} {e : St → St'}
    {S : Set St} (hR : M.SubRounds M' e S) (hM' : M'.WF) {πr : St → FinDist ℝ Ar}
    {πr' : St' → FinDist ℝ Ar'} (hπ' : IsPolicy M'.robotMenu πr') {h : Fin n}
    (hA : M.SubRoundAims πr M' πr' h e S) (hrec : M'.SubRoundRecorded e S) {d : St → ℝ}
    {d' : St' → ℝ} {u : St → ℝ} (hw : M'.SubRoundWaits d d' e S u) {s : St} (hs : s ∈ S) :
    (dtCount a ζ).val (SemiMarkovModel.ofDur M' d') πr' h (e s) =
        (1 - a ^ (ζ * d s)) / (1 - a ^ ζ) + a ^ (ζ * d s) *
          ∑ x ∈ M.children s, M.aimProb πr h s x ^ ζ *
            (dtCount a ζ).val (SemiMarkovModel.ofDur M' d') πr' h (e x) ↔
      u s = 0 ∨ ∑ y ∈ M'.children (e s), M'.aimProb πr' h (e s) y ^ ζ = 1 := by
  have h1 : a ^ (ζ * (d s - u s)) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have h2 : (1 : ℝ) - a ^ ζ ≠ 0 := sub_ne_zero.2 (rpow_ne_one_of ha ha1 hζ).symm
  rw [dtCount_subRound_defect ha hR hM' hπ' hA hrec hw hs, sub_eq_self, mul_eq_zero, mul_eq_zero,
    or_iff_right h1, div_eq_zero_iff, or_iff_left h2, sub_eq_zero, sub_eq_zero]
  refine or_congr ⟨fun hu => ?_, fun hu => ?_⟩ eq_comm
  · by_contra hne
    exact rpow_ne_one_of ha ha1 (mul_ne_zero hζ hne) hu.symm
  · rw [hu, mul_zero, Real.rpow_zero]

/-! ### N2: every round counts 1 -/

/-- **N2 counts the outcomes of a first sub-round**: at unit waits every round of `M'`, a sub-round
too, counts 1, so a split round has the count
`1 + a^ζ Σ_y q₁(y)^ζ + a^ζ (a^ζ Σ_x q(x)^ζ V(x))`, against `1 + a^ζ Σ_x q(x)^ζ V(x)` for the whole
round: the outcomes `y` are additional goals, and the successors are discounted once more.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `St'`, `Ar'`, `Ah'`, `Γ'`: the number of humans, the states, the
  robot's actions, the humans' actions, the goals of the humans, the states, the robot's actions,
  the humans' actions, the goals of the humans (implicit)
* `M`: the model of the Round domain (implicit)
* `M'`: the second model (implicit)
* `e`: the map of the states (implicit)
* `S`: a set of states (implicit)
* `πr`: the robot's policy (implicit)
* `πr'`: the robot's policy in the second model (implicit)
* `h`: the human (implicit)
* `hA`: the aims agree
* `hrec`: the successors record the outcome of the first sub-round
* `hR`, `hM'`, `hπ'`: `M.SubRounds M' e S`; `M'.WF`; `IsPolicy M'.robotMenu πr'`
* `a`, `ζ`: the discount per round and the exponent (implicit, explicit)
* `ha`: `0 ≤ a`
* `s`: the state (implicit)
* `hs`: its round is split
* the other arguments are those of `dtCount_subRounds`

The result is that equality at `e s`, with the values of `M'` at the successors `e x`. -/
theorem n2Count_subRound {a : ℝ} (ha : 0 ≤ a) (ζ : ℝ) {M : RoundModel n St Ar Ah Γ ℝ}
    {M' : RoundModel n St' Ar' Ah' Γ' ℝ} {e : St → St'} {S : Set St} (hR : M.SubRounds M' e S)
    (hM' : M'.WF) {πr : St → FinDist ℝ Ar} {πr' : St' → FinDist ℝ Ar'}
    (hπ' : IsPolicy M'.robotMenu πr') {h : Fin n} (hA : M.SubRoundAims πr M' πr' h e S)
    (hrec : M'.SubRoundRecorded e S) {s : St} (hs : s ∈ S) :
    (n2Count a ζ).val M' πr' h (e s) =
      1 + a ^ ζ * ∑ y ∈ M'.children (e s), M'.aimProb πr' h (e s) y ^ ζ +
        a ^ ζ * (a ^ ζ * ∑ x ∈ M.children s, M.aimProb πr h s x ^ ζ *
          (n2Count a ζ).val M' πr' h (e x)) := by
  have key : ∀ y, (n2Count a ζ).val M' πr' h y =
      1 + a ^ ζ * ∑ x ∈ M'.children y, M'.aimProb πr' h y x ^ ζ *
        (n2Count a ζ).val M' πr' h x := by
    intro y
    rw [n2Count_val a ζ hM'.form πr' h y, n2Rule, childPairs, Multiset.map_map, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    show (a * M'.aimProb πr' h y x) ^ ζ * _ = _
    rw [Real.mul_rpow ha (aimProb_nonneg hM' hπ' (mem_children.1 hx)), mul_assoc]
  rw [key (e s), add_assoc, ← mul_add]
  congr 2
  rw [← hR.sum_eq hM' hπ' hA hrec ζ hs, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [key y]
  ring

end SafeAgents

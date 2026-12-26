import Trial.Levels.FamilyCount
import SafeAgents.Power.CompoundGoals

/-!
# Which goals the two ways of counting at a hand-over count (plan task 6.1)

The count of a model is a sum over goals, which are sequences of waypoints
(`SafeAgents/Power/CompoundGoals.lean`). So are the two counts of `FamilyCount.lean` at a hand-over
with the entry law `ε`, and they differ in what a goal is there:

* `inside`: a goal is one sequence `g` for all entry states, with its volume `μ(g)`, and its
  capability is the mean of its capabilities `C_y(g)` from the entry states `y`
  (`inside_eq_sum_goals`). It is fixed *before* the entry state is known.
* `mean`: a goal names the entry state `y` and the sequence `g` from there on, with the volume
  `μ(g) ε(y)` and the capability `C_y(g) ε(y)` (`mean_eq_sum_goals`). It is fixed *after* the entry
  state is known; or, which gives the same number, the entry state is a waypoint of its own whose
  volume is split in proportion to the entry law. For the counts of one model it is the mean
  `∑_y ε(y) V_h(y)` (`mean_eq_expect_count`).

Whether the human sees the entry state before acting is another question (`FamilyCountRead.lean`).
-/

namespace SafeAgents.EntryCount

variable {D H A Ar X : Type}

open Classical in
/-- the discounted probability of a first waypoint from an entry state of a model.

* `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `M`: the model that is entered
* `disc`: the discount of a duration
* `h`: the human
* `y`, `w`: the entry state and the waypoint

The result is `q_h(w | y)`, and 0 if no move from `y` ends at `w`. -/
noncomputable def _root_.SafeAgents.WayModel.entryQ (M : WayModel ℝ D H A Ar X) (disc : D → ℝ)
    (h : H) (y : X) (w : Option A × X) : ℝ :=
  if w ∈ M.ways h y then M.aimQ disc h y w else 0

open Classical in
/-- the first waypoints that can follow a hand-over: those of all entry states that the law charges.

* `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `M`, `h`: the model that is entered and the human
* `ε`: the entry law

The result is a finite set of waypoints. -/
noncomputable def _root_.SafeAgents.WayModel.entryWays (M : WayModel ℝ D H A Ar X) (h : H)
    (ε : Meas ℝ X) : Finset (Option A × X) :=
  ε.support.biUnion (M.ways h)

/-- the waypoints of an entry state that the law charges are among the first waypoints.

* `D`, `H`, `A`, `Ar`, `X`, `M`, `h`: as in `WayModel.entryWays`
* `ε`: the entry law (implicit)
* `y`, `hy`: an entry state that it charges

The result is `M.ways h y ⊆ M.entryWays h ε`. -/
theorem _root_.SafeAgents.WayModel.ways_subset_entryWays (M : WayModel ℝ D H A Ar X) (h : H)
    {ε : Meas ℝ X} {y : X} (hy : y ∈ ε.support) : M.ways h y ⊆ M.entryWays h ε := by
  classical
  exact fun w hw => Finset.mem_biUnion.2 ⟨y, hy, hw⟩

/-- the count of the row of a state is the right side of the equation of the count there; waypoints
of other states change nothing.

* `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `M`: the model that is entered
* `ζ`, `hζ`: the exponent, not 0
* `p₀`, `disc`, `h`: the yardstick, the discount and the human
* `y`: the state (implicit)
* `t`, `ht`: a finite set of waypoints with those of `y` among them
* `V`: the count from each waypoint on

The result is `row … = 1 + ∑_{w ∈ M.ways h y} term_w V(w)`. -/
theorem row_entryQ (M : WayModel ℝ D H A Ar X) {ζ : ℝ} (hζ : ζ ≠ 0) (p₀ : ℝ) (disc : D → ℝ)
    (h : H) {y : X} {t : Finset (Option A × X)} (ht : M.ways h y ⊆ t) (V : Option A × X → ℝ) :
    row ζ t (fun w => M.wayW h w / p₀) (M.entryQ disc h y) V =
      1 + ∑ w ∈ M.ways h y, M.wayTerm (termReal ζ) p₀ disc h y w * V w := by
  refine congrArg (1 + ·) (Eq.symm ?_)
  rw [← Finset.sum_subset ht fun w _ hw => by
    simp [WayModel.entryQ, hw, termReal, Real.zero_rpow hζ]]
  exact Finset.sum_congr rfl fun w hw => by simp [WayModel.entryQ, hw, WayModel.wayTerm]

/-- **The second way is the mean of the counts of the entry states**, for the counts of a model and
entry states that are not terminal.

* `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `M`, `hM`: the model that is entered, with the rank law
* `ζ`, `hζ`: the exponent, not 0
* `p₀`, `disc`, `Vbar`, `h`: the yardstick, the discount, the continuation counts and the human
* `ε`, `hε`: the entry law, on states that are not terminal

The result is `mean … = ∑_y ε(y) V_h(y)`. -/
theorem mean_eq_expect_count {M : WayModel ℝ D H A Ar X} (hM : M.RankLaw) {ζ : ℝ} (hζ : ζ ≠ 0)
    (p₀ : ℝ) (disc : D → ℝ) (Vbar : H → X → ℝ) (h : H) {ε : Meas ℝ X}
    (hε : ∀ y ∈ ε.support, M.terminal y = false) :
    mean ζ ε (M.entryWays h ε) (fun w => M.wayW h w / p₀) (M.entryQ disc h)
        (fun w => M.count (termReal ζ) p₀ disc Vbar h w.2) =
      Meas.expect ε (M.count (termReal ζ) p₀ disc Vbar h) :=
  Meas.expect_congr fun y hy => by
    rw [WayModel.count_move hM _ p₀ disc Vbar h (hε y hy)]
    exact row_entryQ M hζ p₀ disc h (M.ways_subset_entryWays h hy) _

/-- the count of a row of a model as a sum over goals: one goal is a first waypoint `w` and a goal
`g` from its landing.

* `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `M`, `hM`, `hs`: the model that is entered, with the rank law and sound data
* `ζ`: the exponent
* `p₀`, `hp`, `disc`, `hd`: the yardstick and the discount, not negative
* `Vbar`, `h`: the continuation counts and the human
* `t`: the first waypoints
* `q`, `hq`: the probability of each first waypoint, not negative

The result is `1 + ∑_w ∑_g term(μ(w :: g), q(w) C(g)) end(g)`. -/
theorem row_eq_sum_goals {M : WayModel ℝ D H A Ar X} (hM : M.RankLaw) (hs : M.Sound) (ζ : ℝ)
    {p₀ : ℝ} (hp : 0 ≤ p₀) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d) (Vbar : H → X → ℝ) (h : H)
    (t : Finset (Option A × X)) {q : Option A × X → ℝ} (hq : ∀ w, 0 ≤ q w) :
    row ζ t (fun w => M.wayW h w / p₀) q (fun w => M.count (termReal ζ) p₀ disc Vbar h w.2) =
      1 + ∑ w ∈ t, ∑ g ∈ M.goals h w.2,
        termReal ζ (M.goalVol p₀ h (w :: g)) (q w * M.goalCap disc h w.2 g) *
          M.endVal (Vbar h) 1 (WayModel.goalEnd w.2 g) := by
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun w _ => ?_)
  beta_reduce
  rw [WayModel.count_eq_sum_goals_term hM hs (termReal_termMul ζ) hp hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨-, hv, hc⟩ := WayModel.goalTerm_eq hs (termReal_termMul ζ) hp hd h g w.2
  have hw : 0 ≤ M.wayW h w / p₀ := by
    refine div_nonneg (mul_nonneg ?_ (hs.stateW_pos w.2).le) hp
    cases w.1 with
    | none => exact zero_le_one
    | some a => exact (hs.actW_pos h a).le
  rw [WayModel.goalVol, (termReal_termMul ζ).2 _ _ _ _ hw hv (hq w) hc, mul_assoc]

/-- the probability of a first waypoint is not negative, for sound data.

* `D`, `H`, `A`, `Ar`, `X`, `M`, `hs`, `disc`, `hd`, `h`: as in `row_eq_sum_goals`
* `y`, `w`: the entry state and the waypoint

The result is `0 ≤ M.entryQ disc h y w`. -/
theorem entryQ_nonneg {M : WayModel ℝ D H A Ar X} (hs : M.Sound) {disc : D → ℝ}
    (hd : ∀ d, 0 ≤ disc d) (h : H) (y : X) (w : Option A × X) : 0 ≤ M.entryQ disc h y w := by
  unfold WayModel.entryQ
  split_ifs
  · exact Meas.expect_nonneg (hs.aim_sub h y w).1 fun d _ => hd d
  · exact le_rfl

/-- **What the first way counts**: goals `w :: g` that do not name the entry state, each with the
mean of its capabilities from the entry states.

* `D`, `H`, `A`, `Ar`, `X`, `M`, `hM`, `hs`, `ζ`, `p₀`, `hp`, `disc`, `hd`, `Vbar`, `h`, `t`: as in
  `row_eq_sum_goals`
* `ε`, `hε`: the entry law, with weights that are not negative

The result is `1 + ∑_w ∑_g term(μ(w :: g), E_ε[C_y(w :: g)]) end(g)`, with
`C_y(w :: g) = q_h(w | y) C(g)`. -/
theorem inside_eq_sum_goals {M : WayModel ℝ D H A Ar X} (hM : M.RankLaw) (hs : M.Sound) (ζ : ℝ)
    {p₀ : ℝ} (hp : 0 ≤ p₀) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d) (Vbar : H → X → ℝ) (h : H)
    (t : Finset (Option A × X)) {ε : Meas ℝ X} (hε : Meas.NonNeg ε) :
    inside ζ ε t (fun w => M.wayW h w / p₀) (M.entryQ disc h)
        (fun w => M.count (termReal ζ) p₀ disc Vbar h w.2) =
      1 + ∑ w ∈ t, ∑ g ∈ M.goals h w.2, termReal ζ (M.goalVol p₀ h (w :: g))
        (Meas.expect ε fun y => M.entryQ disc h y w * M.goalCap disc h w.2 g) *
          M.endVal (Vbar h) 1 (WayModel.goalEnd w.2 g) := by
  rw [inside, row_eq_sum_goals hM hs ζ hp hd Vbar h t fun w =>
    Meas.expect_nonneg hε fun y _ => entryQ_nonneg hs hd h y w]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun g _ => ?_)
  congr 2
  simp only [mul_comm _ (M.goalCap disc h w.2 g), expect_mul_left]

/-- **What the second way counts**: goals that name the entry state `y` and the sequence `w :: g`
from there on; the volume and the capability of the sequence are split in proportion to the entry
law. The summand `ε y` belongs to the goal to enter at `y` and no more.

* `D`, `H`, `A`, `Ar`, `X`, `M`, `hM`, `hs`, `ζ`, `p₀`, `hp`, `disc`, `hd`, `Vbar`, `h`, `t`, `ε`,
  `hε`: as in `inside_eq_sum_goals`

The result is `∑_y (ε(y) + ∑_w ∑_g term(μ(w :: g) ε(y), C_y(w :: g) ε(y)) end(g))`. -/
theorem mean_eq_sum_goals {M : WayModel ℝ D H A Ar X} (hM : M.RankLaw) (hs : M.Sound) (ζ : ℝ)
    {p₀ : ℝ} (hp : 0 ≤ p₀) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d) (Vbar : H → X → ℝ) (h : H)
    (t : Finset (Option A × X)) {ε : Meas ℝ X} (hε : Meas.NonNeg ε) :
    mean ζ ε t (fun w => M.wayW h w / p₀) (M.entryQ disc h)
        (fun w => M.count (termReal ζ) p₀ disc Vbar h w.2) =
      ∑ y ∈ ε.support, (ε y + ∑ w ∈ t, ∑ g ∈ M.goals h w.2,
        termReal ζ (M.goalVol p₀ h (w :: g) * ε y)
          (M.entryQ disc h y w * M.goalCap disc h w.2 g * ε y) *
            M.endVal (Vbar h) 1 (WayModel.goalEnd w.2 g)) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  show ε y • row ζ t _ (M.entryQ disc h y) _ = _
  rw [row_eq_sum_goals hM hs ζ hp hd Vbar h t (entryQ_nonneg hs hd h y), smul_eq_mul, mul_add,
    mul_one, Finset.mul_sum]
  refine congrArg (ε y + ·) (Finset.sum_congr rfl fun w _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨-, hv, -⟩ := WayModel.goalTerm_eq hs (termReal_termMul ζ) hp hd h (w :: g) w.2
  obtain ⟨-, -, hc⟩ := WayModel.goalTerm_eq hs (termReal_termMul ζ) hp hd h g w.2
  rw [termReal_split ζ hv (mul_nonneg (entryQ_nonneg hs hd h y w) hc) (hε y)]
  ring

end SafeAgents.EntryCount

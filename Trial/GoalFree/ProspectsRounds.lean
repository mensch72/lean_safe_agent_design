import Trial.AxiomPool.Trees
import Trial.GoalFree.ProspectsPeople

/-!
# Trial: several rounds with random times

A play over several rounds in which the wait until each waypoint is random with any law, and in
which a plan may come to nothing. It is the counterpart of `Rounds.lean` (fixed times).

* `Prospect.goOn`: a prospect, and after each of its outcomes a further one.
* `Journey`: a play over finitely many rounds: in each round a prospect, and after each of its
  outcomes the rest of the play.
* `Journey.count`: the recursion of the published note, `V = 1 + ∑_y v_y^(1−ζ) q_y^ζ V_y`, where
  `q_y = sup_a E_a[e^(−r D); y]` is the best mean discounted chance that `y` is the next waypoint.
* `Journey.prospect`: the prospect of the play. An outcome is the course of the play up to a state
  where the person stops: "stop at once", or a waypoint and what follows it.
* `prospectValue_journey`: on this prospect the count is that recursion.
* **`prospect_journeys`**: so a metric that meets the five axioms on prospects is on all plays the
  individual power metric of the published note, with its random waits.
* `Journey.ofTree`, `Journey.count_ofTree`: a play with fixed times is a special case.

A plan names for each waypoint the plan of what comes after it; it does not name one for each moment
at which the waypoint may be reached. This is no loss for the count: what is best afterwards for a
given course does not depend on the moment.

**Status**: definitions, for review; theorems proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace GoalFree

namespace Prospect

/-- **A prospect, and after each of its outcomes a further one.**

* `S`: the first prospect
* `T`: the prospect after each outcome of `S`

The result is a prospect: an outcome is a pair of an outcome `y` of `S` and one of `T y`; volumes
multiply and the two waits add up; a plan consists of a plan of `S` and a plan of `T y` for each
`y`. -/
noncomputable def goOn (S : Prospect) (T : S.Out → Prospect) : Prospect where
  Out := Σ y, (T y).Out
  Opt := S.Opt × ∀ y, (T y).Opt
  law := fun a z => S.law a.1 z.1 ∗ (T z.1).law (a.2 z.1) z.2
  vol := fun z => S.vol z.1 * (T z.1).vol z.2

/-- **The best discounted chances multiply along a course.**

* `hT`: `∀ (y : S.Out), (T y).Ok`
* `S`: the first prospect
* `T`: the prospects after it (implicit), with `hT`: their laws
* `r`: the rate
* `y`: the first outcome
* `z`: the outcome after it

The result is the equation. -/
theorem best_goOn (S : Prospect) {T : S.Out → Prospect} (hT : ∀ y, (T y).Ok) (r : ℝ) (y : S.Out)
    (z : (T y).Out) : (S.goOn T).best r ⟨y, z⟩ = S.best r y * (T y).best r z := by
  have e : ⨆ a : S.Opt × ∀ y, (T y).Opt, meanDisc r (S.law a.1 y ∗ (T y).law (a.2 y) z) =
      (⨆ a, meanDisc r (S.law a y)) * ⨆ b, meanDisc r ((T y).law b z) := by
    have h : ∀ (a : S.Opt) (c : (T y).Opt), meanDisc r (S.law a y ∗ (T y).law c z) =
        meanDisc r (S.law a y) * meanDisc r ((T y).law c z) := fun a c => by
      have := (hT y).finite c z
      exact meanDisc_conv r _ _
    rw [iSup_prod, ENNReal.iSup_mul]
    refine iSup_congr fun a => ?_
    refine (iSup_eval (π := fun y => (T y).Opt) y
      fun c => meanDisc r (S.law a y ∗ (T y).law c z)).trans ?_
    simp only [h]
    rw [ENNReal.mul_iSup]
  exact (congrArg ENNReal.toReal e).trans ENNReal.toReal_mul

/-- a prospect that goes on meets the laws.

* `hS`, `hT`: `S.Ok`; `∀ (y : S.Out), (T y).Ok`
* `S`: the first prospect (implicit), with `hS`: its laws
* `T`: the prospects after it (implicit), with `hT`: their laws

The result is the property. -/
theorem Ok.goOn {S : Prospect} {T : S.Out → Prospect} (hS : S.Ok) (hT : ∀ y, (T y).Ok) :
    (S.goOn T).Ok where
  mass := fun a => by
    change ∑ z : Σ y, (T y).Out, (S.law a.1 z.1 ∗ (T z.1).law (a.2 z.1) z.2) univ ≤ 1
    have e : ∀ y z, (S.law a.1 y ∗ (T y).law (a.2 y) z) univ =
        S.law a.1 y univ * (T y).law (a.2 y) z univ := fun y z => by
      have := hS.finite a.1 y
      have := (hT y).finite (a.2 y) z
      rw [Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
        ← univ_prod_univ, Measure.prod_prod]
    rw [Fintype.sum_sigma]
    simp only [e, ← Finset.mul_sum]
    refine (Finset.sum_le_sum fun y _ => ?_).trans (hS.mass a.1)
    calc S.law a.1 y univ * ∑ z, (T y).law (a.2 y) z univ ≤ S.law a.1 y univ * 1 := by
          gcongr
          exact (hT y).mass _
      _ = S.law a.1 y univ := mul_one _
  later := fun a z => by
    have := hS.finite a.1 z.1
    have := (hT z.1).finite (a.2 z.1) z.2
    change (S.law a.1 z.1 ∗ (T z.1).law (a.2 z.1) z.2) (Iio 0) = 0
    rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iio]
    refine measure_mono_null (t := (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0)) (fun x hx => ?_) ?_
    · have hx' : x.1 + x.2 < 0 := hx
      rcases lt_or_ge x.1 0 with h | h
      · exact Or.inl ⟨h, trivial⟩
      · exact Or.inr ⟨trivial, mem_Iio.2 (by linarith)⟩
    · refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hS.later, zero_mul]
      · rw [Measure.prod_prod, (hT z.1).later, mul_zero]
  vol := fun z => mul_pos (hS.vol z.1) ((hT z.1).vol z.2)
  some := by
    classical
    obtain ⟨a, y, h⟩ := hS.some
    obtain ⟨b, z, h'⟩ := (hT y).some
    refine ⟨(a, Function.update (fun y => Classical.arbitrary (T y).Opt) y b), ⟨y, z⟩,
      fun h0 => ?_⟩
    have := (hT y).finite b z
    have h1 := meanDisc_conv 0 (S.law a y) ((T y).law b z)
    have h2 : S.law a y ∗ (T y).law b z = 0 := by
      have e : S.law a y ∗ (T y).law
          (Function.update (fun y => Classical.arbitrary (T y).Opt) y b y) z = 0 := h0
      rwa [Function.update_self] at e
    rw [h2, (meanDisc_eq_zero_iff 0 0).2 rfl] at h1
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · exact h ((meanDisc_eq_zero_iff 0 _).1 h3)
    · exact h' ((meanDisc_eq_zero_iff 0 _).1 h3)

end Prospect

/-- **The count of a prospect that goes on**: each term of the first prospect times the count of
what comes after it.

* `hS`, `hT`: `S.Ok`; `∀ (y : S.Out), (T y).Ok`
* `ζ`, `r`: the exponent and the rate
* `S`: the first prospect (implicit), with `hS`: its laws
* `T`: the prospects after it (implicit), with `hT`: their laws

The result is the equation. -/
theorem prospectValue_goOn (ζ r : ℝ) {S : Prospect} {T : S.Out → Prospect} (hS : S.Ok)
    (hT : ∀ y, (T y).Ok) : prospectValue ζ r (S.goOn T) =
      ∑ y, S.vol y ^ (1 - ζ) * S.best r y ^ ζ * prospectValue ζ r (T y) := by
  change ∑ z : Σ y, (T y).Out, (S.vol z.1 * (T z.1).vol z.2) ^ (1 - ζ) *
    (S.goOn T).best r z ^ ζ = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [prospectValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [S.best_goOn hT, Real.mul_rpow (hS.vol y).le ((hT y).vol z).le,
    Real.mul_rpow (S.best_nonneg r y) ((T y).best_nonneg r z)]
  ring

/-! ### Plays over several rounds -/

/-- **A play over finitely many rounds, with random waits.** -/
inductive Journey : Type 1
  /-- the end: nothing comes any more -/
  | stop : Journey
  /-- one round.

  * `S`: the prospect of the round: its outcomes are the waypoints that can come next
  * `next`: how it goes on after each waypoint -/
  | round (S : Prospect) (next : S.Out → Journey) : Journey

namespace Journey

/-- **A sound play**: the prospect of every round meets its laws.

* the argument: the play

The result is a proposition. -/
def Ok : Journey → Prop
  | stop => True
  | round S next => S.Ok ∧ ∀ y, (next y).Ok

/-- **The count of the published note, with random waits**: `V = 1 + ∑_y v_y^(1−ζ) q_y^ζ V_y`, with
`q_y` the best mean discounted chance that `y` is the next waypoint, and `V = 1` at the end.

* `ζ`, `r`: the exponent and the rate
* the last argument: the play

The result is a real number. -/
noncomputable def count (ζ r : ℝ) : Journey → ℝ
  | stop => 1
  | round S next => 1 + ∑ y, S.vol y ^ (1 - ζ) * S.best r y ^ ζ * (next y).count ζ r

/-- **The prospect of a play.** At the end of the play it is one sure outcome of volume 1 that comes
at once; before, the choice between this outcome ("stop here") and the first round with all that
follows.

* the argument: the play

The result is a prospect. -/
noncomputable def prospect : Journey → Prospect
  | stop => Prospect.point 1 1 0
  | round S next => (Prospect.point 1 1 0).choice (S.goOn fun y => (next y).prospect)

end Journey

/-- the sure outcome that comes at once meets the laws -/
theorem ok_point_one : (Prospect.point 1 1 0).Ok :=
  Prospect.ok_point one_pos le_rfl one_pos le_rfl

/-- the sure outcome that comes at once has the count 1.

* `ζ`, `r`: the exponent and the rate

The result is the equation. -/
theorem prospectValue_point_one (ζ r : ℝ) : prospectValue ζ r (Prospect.point 1 1 0) = 1 := by
  have h := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  have e : prospectValue ζ r (sure 1 0).toProspect = value ζ r (sure 1 0) :=
    Finset.sum_congr rfl fun y _ =>
      congrArg (fun b => (sure 1 0).vol y ^ (1 - ζ) * b ^ ζ) (best_toProspect h r y)
  rw [← toProspect_sure, e, value_sure, mul_zero, neg_zero, Real.exp_zero, Real.one_rpow,
    Real.one_rpow, mul_one]

/-- the prospect of a play meets the laws.

* `T`: the play (implicit); the argument says that it is sound

The result is the property. -/
theorem Journey.ok_prospect : ∀ {T : Journey}, T.Ok → T.prospect.Ok
  | stop, _ => ok_point_one
  | round _ _, h => ok_point_one.choice (h.1.goOn fun y => ok_prospect (h.2 y))

/-- **The count of the prospect of a play is the recursion of the published note.**

* `ζ`, `r`: the exponent and the rate
* `T`: the play (implicit); the argument says that it is sound

The result is the equation. -/
theorem prospectValue_journey (ζ r : ℝ) :
    ∀ {T : Journey}, T.Ok → prospectValue ζ r T.prospect = T.count ζ r
  | .stop, _ => prospectValue_point_one ζ r
  | .round S next, h => by
    have hT : ∀ y, (next y).prospect.Ok := fun y => Journey.ok_prospect (h.2 y)
    change prospectValue ζ r ((Prospect.point 1 1 0).choice
      (S.goOn fun y => (next y).prospect)) = 1 + ∑ y, _
    rw [prospectValue_choice, prospectValue_goOn ζ r h.1 hT, prospectValue_point_one]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_)
    rw [prospectValue_journey ζ r (h.2 y)]

/-- **A metric that meets the five axioms on prospects is, on all plays over several rounds with
random waits, the individual power metric of the published note**: `(1/ζ) log₂ V` with the recursion
`V = 1 + ∑_y v_y^(1−ζ) q_y^ζ V_y`.

* `hX`: `GoalFree.ProspectAxioms X`
* `X`: the metric (implicit), with `hX`: the five axioms

The result is the existence of the exponent `ζ ≥ 1` and the rate `r ≥ 0`. -/
theorem prospect_journeys {X : Prospect → ℝ} (hX : ProspectAxioms X) :
    ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧
      ∀ T : Journey, T.Ok → X T.prospect = 1 / ζ * Real.logb 2 (T.count ζ r) := by
  obtain ⟨ζ, r, hζ, hr, h⟩ := (prospectAxioms_iff X).1 hX
  refine ⟨ζ, r, hζ, hr, fun T hT => (h _ (Journey.ok_prospect hT)).trans ?_⟩
  rw [prospectPower, prospectValue_journey ζ r hT]

/-! ### Fixed times -/

/-- **A play with fixed times as a play with random ones.**

* the argument: the tree of the play (`Trial/AxiomPool/Trees.lean`)

The result is a play: in each round the prospect of the situation of the round. -/
noncomputable def Journey.ofTree : Pool.Tree → Journey
  | .stop => .stop
  | @Pool.Tree.round Y _ M w d next =>
    .round (⟨Y, M, w, d⟩ : Situation).toProspect fun y => ofTree (next y)

/-- **For fixed times the count is that of `Tree.count`.**

* `ζ`, `r`: the exponent and the rate
* `T`: the tree (implicit); the argument says that it has its laws

The result is the equation. -/
theorem Journey.count_ofTree (ζ r : ℝ) :
    ∀ {T : Pool.Tree}, T.Ok → (Journey.ofTree T).count ζ r = T.count ζ r
  | .stop, _ => rfl
  | @Pool.Tree.round Y _ M w d next, h => by
    have hS : (⟨Y, M, w, d⟩ : Situation).Ok := ⟨h.1, h.2.1, h.2.2.1⟩
    change 1 + ∑ y, w y ^ (1 - ζ) * (⟨Y, M, w, d⟩ : Situation).toProspect.best r y ^ ζ *
      (Journey.ofTree (next y)).count ζ r = 1 + ∑ y, _
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_)
    rw [best_toProspect hS r y, count_ofTree ζ r (h.2.2.2 y)]
    rfl

end GoalFree

end SafeAgents

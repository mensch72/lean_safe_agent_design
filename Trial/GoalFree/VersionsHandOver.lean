import SafeAgents.GoalFree.ProspectsUnique

/-!
# What comes later counts less by a fixed factor

The axiom "one after the other" says that the powers of two unrelated prospects add up. Another
version lets what comes later count by a factor `γ`: `X(S, then T) = X(S) + γ X(T)`
(`Prospect.AxiomLaterFactor`). This file shows what is left of it.

* Suppose that names do not count (`Prospect.AxiomNames`), which follows from "what nobody steers
  adds no power" and "more plans, no less power" (`Prospect.axiomNames_of`). Then for `γ ≠ 1` the
  version holds for constants only: `X = c` with `γ c = 0` (`laterFactor_iff`). So `γ` other than 0
  and 1 leaves `X = 0` (`laterFactor_zero`), and `γ = 0` leaves every constant, for example `X = 1`
  (`factorAxioms_one`), and nothing else.
* The other axioms of the list change nothing: the four shared axioms with a factor `γ ≠ 1` hold
  exactly for these constants (`factorAxioms_iff`), and none of them has the unit of one bit
  (`FactorAxioms.not_lotForChoice`).
* The reason: a sure outcome that comes at once may be put before every prospect, and then all of
  the prospect counts by `γ`.
* A factor that depends on the first prospect is possible. If powers `I` add up, then
  `Y = 1 − 2^(−I)` grows with `I`, and what comes later counts in it by the factor `1 − Y(S)`: the
  less, the more power came first (`flatPower_later`). It orders all prospects as `I` does.
-/

namespace SafeAgents

open Pool MeasureTheory Set

open scoped ENNReal

namespace GoalFree

variable {X : Prospect → ℝ} {γ : ℝ}

namespace Prospect

/-! ### The axioms -/

/-- **Names do not count**: two prospects that differ only in the names of their outcomes and plans
have the same power.

* `X`: the metric

The axiom quantifies over the two prospects `S` and `T` and the correspondence `e` of their
outcomes; volumes agree, and each plan of the one has the laws of a plan of the other. The result is
a proposition. -/
def AxiomNames (X : Prospect → ℝ) : Prop := ∀ (S T : Prospect) (e : S.Out ≃ T.Out), S.Ok → T.Ok →
  (∀ y, T.vol (e y) = S.vol y) → (∀ a, ∃ b, ∀ y, S.law a y = T.law b (e y)) →
    (∀ b, ∃ a, ∀ y, S.law a y = T.law b (e y)) → X S = X T

/-- **What comes later counts by the factor `γ`**: the power of two unrelated prospects, one after
the other, is that of the first plus `γ` times that of the second. With `γ = 1` this is
`AxiomOneAfterOther`.

* `γ`: the factor
* `X`: the metric

The axiom quantifies over the two prospects. The result is a proposition. -/
def AxiomLaterFactor (γ : ℝ) (X : Prospect → ℝ) : Prop :=
  ∀ S T : Prospect, S.Ok → T.Ok → X (S.andThen T) = X S + γ * X T

/-- other names do not raise power, from the first two axioms.

* `X`: the metric (implicit)
* `hU`: what nobody steers adds no power
* `hP`: more plans, no less power
* `S`, `T`: the two prospects (implicit), with `hS`, `hT`: their laws
* `e`: the correspondence of the outcomes, with `hv`: volumes agree
* `h`: each plan of the first has the laws of a plan of the second

The result is `X S ≤ X T`. -/
theorem le_of_names (hU : AxiomUnsteered X) (hP : AxiomMorePlans X) {S T : Prospect} (hS : S.Ok)
    (hT : T.Ok) (e : S.Out ≃ T.Out) (hv : ∀ y, T.vol (e y) = S.vol y)
    (h : ∀ a, ∃ b, ∀ y, S.law a y = T.law b (e y)) : X S ≤ X T := by
  have hz : ∀ y, ∃ z, mergeBy e.symm z y ≠ 0 := fun y => ⟨e y, by simp [mergeBy]⟩
  have ev : through (mergeBy e.symm) T.vol = S.vol := funext fun y =>
    (sum_mergeBy e.symm T.vol y).trans (hv y)
  have el : ∀ (b : T.Opt) (y : S.Out), (T.noise (mergeBy e.symm)).law b y = T.law b (e y) := by
    intro b y
    change (∑ z, ENNReal.ofReal (mergeBy e.symm z y) • T.law b z) = _
    rw [Finset.sum_eq_single (e y) (fun z _ hne => ?_) fun h' => absurd (Finset.mem_univ _) h']
    · simp [mergeBy]
    · have : e.symm z ≠ y := fun h' => hne (by rw [← h', e.apply_symm_apply])
      simp [mergeBy, this]
  refine le_trans ?_ (hU T S.Out _ hT (mergeBy_channel _) hz)
  have key : ∀ v, v = S.vol → (⟨S.Out, T.Opt, (T.noise (mergeBy e.symm)).law, v⟩ : Prospect).Ok →
      X S ≤ X ⟨S.Out, T.Opt, (T.noise (mergeBy e.symm)).law, v⟩ := by
    rintro v rfl hO
    refine hP.pure hS hO fun a => ?_
    obtain ⟨b, hb⟩ := h a
    exact ⟨b, fun y t => by rw [show (T.noise (mergeBy e.symm)).law b y = _ from el b y, hb]⟩
  exact key _ ev (hT.noise (mergeBy_channel _) hz)

/-- **Names do not count, from the first two axioms.**

* `X`: the metric (implicit)
* `hU`: what nobody steers adds no power
* `hP`: more plans, no less power

The result is `AxiomNames X`. -/
theorem axiomNames_of (hU : AxiomUnsteered X) (hP : AxiomMorePlans X) : AxiomNames X :=
  fun S T e hS hT hv h h' => by
    refine le_antisymm (le_of_names hU hP hS hT e hv h) (le_of_names hU hP hT hS e.symm
      (fun z => by rw [← hv, e.apply_symm_apply]) fun b => ?_)
    obtain ⟨a, ha⟩ := h' b
    exact ⟨a, fun z => by rw [ha, e.apply_symm_apply]⟩

/-- **A sure outcome of volume 1 that comes at once may be put before every prospect.**

* `X`: the metric (implicit)
* `hN`: names do not count
* `T`: the prospect (implicit), with `hT`: its laws

The result is the equation. -/
theorem AxiomNames.now_andThen (hN : AxiomNames X) {T : Prospect} (hT : T.Ok) :
    X ((point 1 1 0).andThen T) = X T := by
  have el : ∀ (a : ((point 1 1 0).andThen T).Opt) (z : ((point 1 1 0).andThen T).Out),
      ((point 1 1 0).andThen T).law a z = T.law (a.2 ()) z.2 := fun a z => by
    change (ENNReal.ofReal 1 • Measure.dirac 0) ∗ T.law (a.2 ()) z.2 = _
    have := hT.finite (a.2 ()) z.2
    rw [ENNReal.ofReal_one, one_smul, Measure.dirac_zero_conv]
  exact hN _ _ (Equiv.punitProd T.Out) ((ok_point one_pos le_rfl one_pos le_rfl).andThen hT) hT
    (fun y => (one_mul (T.vol y.2)).symm) (fun a => ⟨a.2 (), el a⟩)
    fun b => ⟨((), fun _ => b), el ((), fun _ => b)⟩

end Prospect

open Prospect

/-! ### Only constants are left -/

/-- **With a factor other than 1 only constants are left.**

* `X`: the metric (implicit)
* `γ`: the factor (implicit)
* `hN`: names do not count
* `h1`: the factor is not 1

The result is: what comes later counts by the factor `γ` exactly if `X` is a constant `c` with
`γ c = 0`. -/
theorem laterFactor_iff (hN : Prospect.AxiomNames X) (h1 : γ ≠ 1) :
    Prospect.AxiomLaterFactor γ X ↔ ∃ c : ℝ, γ * c = 0 ∧ ∀ S : Prospect, S.Ok → X S = c := by
  have h0 : (point 1 1 0).Ok := ok_point one_pos le_rfl one_pos le_rfl
  constructor
  · intro h
    have h2 : ∀ T : Prospect, T.Ok → (1 - γ) * X T = X (point 1 1 0) := fun T hT => by
      have := h _ T h0 hT
      rw [hN.now_andThen hT] at this
      linear_combination this
    refine ⟨X (point 1 1 0), by linear_combination -h2 _ h0, fun T hT => ?_⟩
    exact mul_left_cancel₀ (sub_ne_zero.2 h1.symm) ((h2 T hT).trans (h2 _ h0).symm)
  · rintro ⟨c, hc, h⟩ S T hS hT
    rw [h _ (hS.andThen hT), h _ hS, h _ hT, hc, add_zero]

/-- **A fixed factor other than 0 and 1 leaves only `X = 0`.**

* `X`: the metric (implicit)
* `γ`: the factor (implicit), with `h0`, `h1`: it is neither 0 nor 1
* `hU`: what nobody steers adds no power
* `hP`: more plans, no less power
* `h`: what comes later counts by the factor `γ`
* `S`: the prospect (implicit), with `hS`: its laws

The result is `X S = 0`. -/
theorem laterFactor_zero (hU : Prospect.AxiomUnsteered X) (hP : Prospect.AxiomMorePlans X)
    (h0 : γ ≠ 0) (h1 : γ ≠ 1) (h : Prospect.AxiomLaterFactor γ X) {S : Prospect} (hS : S.Ok) :
    X S = 0 := by
  obtain ⟨c, hc, h2⟩ := (laterFactor_iff (axiomNames_of hU hP) h1).1 h
  rw [h2 S hS, (mul_eq_zero.1 hc).resolve_left h0]

/-- **The four shared axioms with a factor for what comes later.**

* `γ`: the factor
* `X`: the metric

The result is a proposition, the conjunction of the fields; with `γ = 1` it is `ProspectShared`. -/
structure FactorAxioms (γ : ℝ) (X : Prospect → ℝ) : Prop where
  /-- what nobody steers does not raise power -/
  unsteered : Prospect.AxiomUnsteered X
  /-- further plans do not lower power, and what is no sooner and no surer adds nothing -/
  morePlans : Prospect.AxiomMorePlans X
  /-- what comes later counts by the factor `γ` -/
  laterFactor : Prospect.AxiomLaterFactor γ X
  /-- after a seen lot power is a mean of the powers, on one scale -/
  seenLot : Prospect.AxiomSeenLot X

/-- **The whole list with a factor other than 1 holds exactly for constants**: any constant for
`γ = 0`, and only 0 for every other `γ`.

* `X`: the metric (implicit)
* `γ`: the factor (implicit), with `h1`: it is not 1

The result is that equivalence. -/
theorem factorAxioms_iff (h1 : γ ≠ 1) :
    FactorAxioms γ X ↔ ∃ c : ℝ, γ * c = 0 ∧ ∀ S : Prospect, S.Ok → X S = c := by
  refine ⟨fun h => (laterFactor_iff (axiomNames_of h.unsteered h.morePlans) h1).1 h.laterFactor, ?_⟩
  rintro ⟨c, hc, h⟩
  refine ⟨fun S Ω _ κ hS hκ hz => ?_, fun Ω _ v A B _ _ P Q hP hQ _ => ?_, fun S T hS hT => ?_,
    id, strictMono_id, fun C _ γ S h0 hs hS => ?_⟩
  · rw [h _ (hS.noise hκ hz), h _ hS]
  · rw [h _ hP, h _ hQ]
  · rw [h _ (hS.andThen hT), h _ hS, h _ hT, hc, add_zero]
  · rw [h _ (Prospect.ok_lot h0 hs hS), Finset.sum_congr rfl fun c' _ => by rw [h _ (hS c')],
      ← Finset.sum_mul, hs, one_mul]

/-- **With the factor 0 there are such metrics**: the constant 1.

The result is the list for this metric. -/
theorem factorAxioms_one : FactorAxioms 0 fun _ => 1 :=
  (factorAxioms_iff zero_ne_one).2 ⟨1, zero_mul 1, fun _ _ => rfl⟩

/-- **With a factor other than 1 a coin never costs one bit.**

* `X`: the metric (implicit)
* `γ`: the factor (implicit), with `h1`: it is not 1
* `h`: the four axioms with the factor `γ`

The result is that `AxiomLotForChoice` fails. -/
theorem FactorAxioms.not_lotForChoice (h1 : γ ≠ 1) (h : FactorAxioms γ X) :
    ¬ Prospect.AxiomLotForChoice X := fun hl => by
  obtain ⟨c, -, h2⟩ := (factorAxioms_iff h1).1 h
  have h0 : (point 1 1 0).Ok := ok_point one_pos le_rfl one_pos le_rfl
  have := hl _ _ h0 h0
  rw [h2 _ (h0.coin h0), h2 _ (h0.choice h0)] at this
  linarith

/-! ### A factor that depends on what came first -/

/-- **A power on a scale that flattens out**: `1 − 2^(−I)`.

* `I`: the power
* `S`: the prospect

The result is a real below 1. -/
noncomputable def flatPower (I : Prospect → ℝ) (S : Prospect) : ℝ := 1 - (2 : ℝ) ^ (-I S)

/-- the flat scale keeps the order.

* `I`: the power
* `S`, `T`: the two prospects

The result is `flatPower I S ≤ flatPower I T ↔ I S ≤ I T`. -/
theorem flatPower_le_iff (I : Prospect → ℝ) (S T : Prospect) :
    flatPower I S ≤ flatPower I T ↔ I S ≤ I T := by
  rw [flatPower, flatPower, sub_le_sub_iff_left, Real.rpow_le_rpow_left_iff one_lt_two,
    neg_le_neg_iff]

/-- **On the flat scale, what comes later counts less, the more power came first**: the factor is
`1 − Y(S)`.

* `I`: a power (implicit)
* `h`: the powers of two prospects, one after the other, add up
* `S`, `T`: the two prospects (implicit), with `hS`, `hT`: their laws

The result is `Y(S, then T) = Y(S) + (1 − Y(S)) Y(T)` for `Y = 1 − 2^(−I)`. -/
theorem flatPower_later {I : Prospect → ℝ} (h : Prospect.AxiomOneAfterOther I) {S T : Prospect}
    (hS : S.Ok) (hT : T.Ok) : flatPower I (S.andThen T) =
      flatPower I S + (1 - flatPower I S) * flatPower I T := by
  rw [flatPower, flatPower, flatPower, h S T hS hT, neg_add, Real.rpow_add two_pos]
  ring

/-- the flat scale keeps the two axioms that compare prospects.

* `I`: a power (implicit)
* `hU`, `hP`: it meets the two axioms

The result is that `1 − 2^(−I)` meets them, too. -/
theorem flatPower_compare {I : Prospect → ℝ} (hU : Prospect.AxiomUnsteered I)
    (hP : Prospect.AxiomMorePlans I) :
    Prospect.AxiomUnsteered (flatPower I) ∧ Prospect.AxiomMorePlans (flatPower I) :=
  ⟨fun S Ω _ κ hS hκ hz => (flatPower_le_iff I _ _).2 (hU S Ω κ hS hκ hz),
    fun Ω _ v A B _ _ P Q h1 h2 h3 => (flatPower_le_iff I _ _).2 (hP Ω v A B P Q h1 h2 h3)⟩

end GoalFree

end SafeAgents

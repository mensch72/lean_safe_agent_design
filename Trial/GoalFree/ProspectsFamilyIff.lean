import Trial.GoalFree.ProspectsFamilyLimits

/-!
# The characterisation of the family of metrics for random times (trial, for review)

`Family.lean` has a list of axioms that holds on situations exactly for a family of metrics with
three numbers: the order `β` of the mean after a lot that is seen, the exponent `ζ` of the chances,
and the rate `r` of time. There each outcome comes after a fixed delay, and each plan brings an
outcome. This file asks the same axioms of prospects (`Prospects.lean`), where the times are random,
nothing may come of a plan, and there may be any number of plans.

**Main results.**

* **`prospectOptionAxioms_iff`**: the list `ProspectOptionAxioms` holds exactly for the metrics
  `prospectFamily β ζ r` with `0 < β ≤ 1`, `ζ ≥ 1` and `r ≥ 0`. In each of them a random delay `D`
  counts through the mean of `e^(−s D)`, with the rate `s = β ζ r / (1 + (ζ − 1) β)`.
* **`prospectOptionAxioms_existsUnique`**: the three numbers are determined by the metric.
* `ProspectOptionAxioms.exists_iff`: a metric on situations has an extension to prospects that meets
  the list if and only if it is `familyPower β ζ r` with `0 < β ≤ 1`; `prospectFamily β ζ r` is the
  only one. So for `β = 0`, the regularised version of Klyubin's empowerment, there is none.

The list on situations has one more axiom, that a lot that is drawn does not raise the metric on
average (`AxiomLotNoGain`). On prospects it follows (`ProspectOptionAxioms.lotNoGain`).

**Status**: proved with the standard axioms only; no `sorry`. No new definition.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

open Prospect

variable {X : Prospect → ℝ} {β ζ r : ℝ}

/-! ### From prospects to situations -/

/-- **A metric that meets the list on prospects meets the option axioms on situations.**

* `hX`: `GoalFree.ProspectOptionAxioms X`
* `X`: the metric (implicit), with `hX`: the list on prospects

The result is the list on situations, for the metric read on them. -/
theorem ProspectOptionAxioms.fixed (hX : ProspectOptionAxioms X) :
    OptionAxioms fun S => X S.toProspect := by
  have h := hX.toProspectShared.fixed
  refine ⟨h.unsteered, h.morePlans, fun S Ω _ v d hS hv _ => ?_, h.oneAfterOther,
    fun S T hS hT => ?_⟩
  · have e : (S.idle v d).toProspect = S.toProspect.idle v := by
      unfold Situation.toProspect Situation.idle Prospect.idle
      congr 1
      funext a y
      rcases y with y | y <;> simp
    show X (S.idle v d).toProspect = X S.toProspect
    rw [e]
    exact hX.outOfReach _ Ω v hS.toProspect hv
  · show (2 : ℝ) ^ X (S.choice T).toProspect = 2 ^ X S.toProspect + 2 ^ X T.toProspect
    rw [toProspect_choice]
    exact hX.optionsAdd _ _ hS.toProspect hT.toProspect

/-- **The choice between two doors is worth more than one door of the same total volume.** A door of
volume 1 can be merged with an outcome of volume 1 that is out of reach.

* `hX`: `GoalFree.ProspectOptionAxioms X`
* `X`: the metric (implicit), with `hX`: the list on prospects

The result is the inequality. -/
theorem ProspectOptionAxioms.door_lt (hX : ProspectOptionAxioms X) :
    X (point 1 2 0) < X twoDoors := by
  classical
  have o1 : (point 1 1 0).Ok := ok_point one_pos le_rfl one_pos le_rfl
  have u1 : ∀ _ : Unit, (0 : ℝ) < 1 := fun _ => one_pos
  have one : ∀ {M : Type} [AddCommMonoid M] (y : Unit) (d : Decidable (() = y)) (F : Unit → M),
      (∑ z : Unit, @ite M (() = y) d (F z) 0) = F () := fun y d F => by
    rw [Fintype.sum_unique]
    exact ite_eq_left (Subsingleton.elim _ _)
  have h : X (point 1 2 0) ≤ X ((point 1 1 0).idle fun _ : Unit => 1) := by
    refine hX.le_of_map (ok_point one_pos le_rfl two_pos le_rfl) (o1.idle u1)
      (fun _ : Unit ⊕ Unit => ()) (fun y => ⟨Sum.inl (), rfl⟩) (fun (y : Unit) => ?_)
      fun a => ⟨a, fun (y : Unit) t => ?_⟩
    · refine (Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·) (one y _ fun _ => (1 : ℝ))
        (one y _ fun _ => (1 : ℝ))).trans ?_)
      show (1 : ℝ) + 1 = 2
      norm_num
    · refine le_trans ?_ (Fintype.sum_sum_type _).ge
      refine le_trans (le_of_eq ?_) le_self_add
      exact (one y _ fun _ => (ENNReal.ofReal 1 • Measure.dirac 0 : Measure ℝ) (Iic t)).symm
  rw [hX.outOfReach _ Unit _ o1 u1, hX.point_one] at h
  rw [hX.twoDoors_eq]
  exact h.trans_lt one_pos

/-- **A lot that is drawn does not raise a metric with the list on average.** On situations this is
a further axiom (`AxiomLotNoGain`).

* `[Fintype C]`: `C` is finite
* `hX`, `hγ`, `hγ1`, `hS`: `GoalFree.ProspectOptionAxioms X`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`;
  `∀ (c : C), (S c).Ok`
* `X`: the metric (implicit), with `hX`: the list on prospects
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `hγ`: positive, `hγ1`: of sum 1
* `S`: the prospect after each result (implicit), with `hS`: their laws

The result is the inequality. -/
theorem ProspectOptionAxioms.lotNoGain (hX : ProspectOptionAxioms X) {C : Type} [Fintype C]
    {γ : C → ℝ} {S : C → Prospect} (hγ : ∀ c, 0 < γ c) (hγ1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) :
    ∑ c, γ c * X (S c) ≤ X (Prospect.lot γ S) := by
  obtain ⟨β, h0, hm⟩ := hX.mean_order hX.door_lt
  have h := (convexOn_rpow_left (b := 2) two_pos).map_sum_le (t := Finset.univ) (w := γ)
    (p := fun c => β * X (S c)) (fun c _ => (hγ c).le) hγ1 fun c _ => Set.mem_univ _
  simp only [smul_eq_mul] at h
  rw [← hm C γ S hγ hγ1 hS, Real.rpow_le_rpow_left_iff one_lt_two] at h
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h) h0
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _

/-- **On situations a metric that meets the list on prospects is a member of the family**, and its
order is positive.

* `hX`: `GoalFree.ProspectOptionAxioms X`
* `X`: the metric (implicit), with `hX`: the list on prospects

The result is the existence of the three numbers. -/
theorem ProspectOptionAxioms.exists_numbers (hX : ProspectOptionAxioms X) :
    ∃ β ζ r : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
      ∀ T : Situation, T.Ok → X T.toProspect = familyPower β ζ r T := by
  obtain ⟨β, h0, hm⟩ := hX.mean_order hX.door_lt
  have hF := hX.fixed
  have hs := hX.toProspectShared.fixed
  have hm' : AxiomSeenLotMean β fun S => X S.toProspect := fun C _ γ S hγ hγ1 hS => by
    show (2 : ℝ) ^ (β * X (GoalFree.lot γ S).toProspect) = _
    rw [toProspect_lot fun c => (hγ c).le]
    exact hm C γ _ hγ hγ1 fun c => (hS c).toProspect
  obtain ⟨β', ζ, r, b0, b1, hζ, hr, e⟩ := (family_iff _).1
    ⟨hF, hs.seenLot, lotNoGain_of_mean h0 hm'⟩
  rcases b0.eq_or_lt with rfl | b0
  · rw [familyPower_zero] at e
    exact (not_mean_of_bits hs hF.optionsAdd h0.ne' hm'
      ((regAxioms_iff _).2 ⟨ζ, r, hζ, hr, e⟩).seenLotBits).elim
  · exact ⟨β', ζ, r, b0, b1, hζ, hr, e⟩

/-! ### The characterisation -/

/-- the axioms speak of prospects with their laws only.

* `hY`: `GoalFree.ProspectOptionAxioms Y`
* `X`, `Y`: the two metrics (implicit), with `hY`: the list for the second one
* `h`: they agree on all prospects with their laws

The result is the list for the first one. -/
theorem ProspectOptionAxioms.congr {Y : Prospect → ℝ} (hY : ProspectOptionAxioms Y)
    (h : ∀ S : Prospect, S.Ok → X S = Y S) : ProspectOptionAxioms X := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro S Ω _ κ hS hκ hz
    rw [h _ hS, h _ (hS.noise hκ hz)]
    exact hY.unsteered S Ω κ hS hκ hz
  · intro Ω _ v A B _ _ P Q hP hQ hd
    rw [h _ hP, h _ hQ]
    exact hY.morePlans Ω v A B P Q hP hQ hd
  · intro S T hS hT
    rw [h _ hS, h _ hT, h _ (hS.andThen hT)]
    exact hY.oneAfterOther S T hS hT
  · obtain ⟨φ, hφ, e⟩ := hY.seenLot
    refine ⟨φ, hφ, fun C _ γ S h0 h1 hS => ?_⟩
    rw [h _ (Prospect.ok_lot h0 h1 hS), e C γ S h0 h1 hS]
    exact Finset.sum_congr rfl fun c _ => by rw [h _ (hS c)]
  · intro S Ω _ v hS hv
    rw [h _ (hS.idle hv), h _ hS]
    exact hY.outOfReach S Ω v hS hv
  · intro S T hS hT
    rw [h _ (hS.choice hT), h _ hS, h _ hT]
    exact hY.optionsAdd S T hS hT

/-- **The characterisation of the family on prospects.** The four shared axioms, that outcomes out
of reach do not matter, and that over a choice the numbers of options add up hold together exactly
for the metrics `prospectFamily β ζ r` with `0 < β ≤ 1`, `ζ ≥ 1` and `r ≥ 0`.

* `X`: the metric

The result is the equivalence. -/
theorem prospectOptionAxioms_iff (X : Prospect → ℝ) : ProspectOptionAxioms X ↔
    ∃ β ζ r : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
      ∀ S : Prospect, S.Ok → X S = prospectFamily β ζ r S := by
  constructor
  · intro hX
    obtain ⟨β, ζ, r, h0, h1, hζ, hr, e⟩ := hX.exists_numbers
    exact ⟨β, ζ, r, h0, h1, hζ, hr, fun S hS => hX.eq_family h0 h1 hζ hr e hS⟩
  · rintro ⟨β, ζ, r, h0, h1, hζ, hr, e⟩
    exact (prospectFamily_axioms h0 h1 hζ hr).1.congr e

/-- **The metric fixes the three numbers.**

* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `h0'`, `h1'`, `hζ'`, `hr'`: `0 < β'`; `β' ≤ 1`; `1 ≤ ζ'`; `0 ≤ r'`
* `β`, `ζ`, `r` and `β'`, `ζ'`, `r'`: two triples (implicit), with `h0` to `hr'`: in their ranges
* `h`: the two metrics agree on all prospects with their laws

The result is the conjunction of the three equations. -/
theorem prospectFamily_numbers {β' ζ' r' : ℝ} (h0 : 0 < β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r)
    (h0' : 0 < β') (h1' : β' ≤ 1) (hζ' : 1 ≤ ζ') (hr' : 0 ≤ r')
    (h : ∀ S : Prospect, S.Ok → prospectFamily β ζ r S = prospectFamily β' ζ' r' S) :
    β = β' ∧ ζ = ζ' ∧ r = r' :=
  family_numbers h0.le h1 hζ hr h0'.le h1' hζ' hr' fun S hS => by
    rw [← prospectFamily_toProspect h0 h1 hζ hr hS, ← prospectFamily_toProspect h0' h1' hζ' hr' hS]
    exact h _ hS.toProspect

/-- **The characterisation, for exactly one triple of numbers.**

* `X`: the metric

The result is the equivalence. -/
theorem prospectOptionAxioms_existsUnique (X : Prospect → ℝ) : ProspectOptionAxioms X ↔
    ∃! p : ℝ × ℝ × ℝ, (0 < p.1 ∧ p.1 ≤ 1 ∧ 1 ≤ p.2.1 ∧ 0 ≤ p.2.2) ∧
      ∀ S : Prospect, S.Ok → X S = prospectFamily p.1 p.2.1 p.2.2 S := by
  rw [prospectOptionAxioms_iff]
  constructor
  · rintro ⟨β, ζ, r, h0, h1, hζ, hr, e⟩
    refine ⟨(β, ζ, r), ⟨⟨h0, h1, hζ, hr⟩, e⟩, ?_⟩
    rintro ⟨β', ζ', r'⟩ ⟨⟨h0', h1', hζ', hr'⟩, e'⟩
    obtain ⟨rfl, rfl, rfl⟩ := prospectFamily_numbers h0' h1' hζ' hr' h0 h1 hζ hr
      fun S hS => (e' S hS).symm.trans (e S hS)
    rfl
  · rintro ⟨⟨β, ζ, r⟩, ⟨⟨h0, h1, hζ, hr⟩, e⟩, -⟩
    exact ⟨β, ζ, r, h0, h1, hζ, hr, e⟩

/-- **Which metrics on situations extend to prospects**, such that the list holds: exactly those of
the family with a positive order. The case `β = 0` is left out: the regularised version of
Klyubin's empowerment has no such extension.

* `Z`: the metric on situations

The result is the equivalence. -/
theorem ProspectOptionAxioms.exists_iff (Z : Situation → ℝ) :
    (∃ X : Prospect → ℝ, ProspectOptionAxioms X ∧
      ∀ T : Situation, T.Ok → X T.toProspect = Z T) ↔
    ∃ β ζ r : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
      ∀ T : Situation, T.Ok → Z T = familyPower β ζ r T := by
  constructor
  · rintro ⟨X, hX, h⟩
    obtain ⟨β, ζ, r, h0, h1, hζ, hr, e⟩ := hX.exists_numbers
    exact ⟨β, ζ, r, h0, h1, hζ, hr, fun T hT => (h T hT).symm.trans (e T hT)⟩
  · rintro ⟨β, ζ, r, h0, h1, hζ, hr, e⟩
    exact ⟨prospectFamily β ζ r, (prospectFamily_axioms h0 h1 hζ hr).1, fun T hT =>
      (prospectFamily_toProspect h0 h1 hζ hr hT).trans (e T hT).symm⟩

end GoalFree

end SafeAgents

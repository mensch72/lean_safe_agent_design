import Trial.Measurable.ProofsLaplace
import Trial.Power.Axioms.FirstIPVerdictZFaithful
import Trial.Power.RandMetricSure
import Trial.Power.SemiMarkovWay
import Trial.Power.WholeMetricRound

/-!
# Trial: the complete weighted metric on the SemiMarkov domain

A model of the SemiMarkov domain (`SemiMarkovModel`) has a law of the wait for every round. Such a
law is a finite mixture of sequences of pieces: fixed durations, exponential clocks, and exponential
clocks that are cut off.

* `RandTime.ofWait ps`: the random duration of a sequence of pieces, the sum of independent times
  with the laws of the pieces. Its discount is the product of the discounts of the pieces
  (`RandTime.disc_ofWait`), the number `WaitPiece.discount` of the library, if every survival
  probability of a cut clock is the true one (`WaitPiece.Exact`).
* `SemiMarkovModel.hier`: the model as a hierarchy with one node and with random durations.
* `timeMetricAxioms_semiMarkov`: **what the axioms say on this domain**: the values `V`, `I`, `P`
  and `L` in closed recursive form, for six numbers.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory WholeCount WholeLow WholeAgg WholeMetric
open scoped ENNReal NNReal

/-! ### The random duration of a sequence of pieces -/

namespace RandTime

/-- **The random duration of a sequence of pieces**: the sum of independent times with the laws of
the pieces; the sure duration 0 if a piece is not well-formed.

* `ps`: the pieces

The result is a random duration. -/
noncomputable def ofWait (ps : List (WaitPiece ℝ)) : RandTime :=
  open Classical in
  if h : ∀ p ∈ ps, p.WF then
    { law := (WaitPiece.seqMeasure ps).map ((↑) : ℝ≥0 → ℝ)
      nonneg := by
        rw [Measure.map_apply measurable_coe_nnreal_real measurableSet_Iio]
        have e : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Iio 0 = ∅ :=
          Set.eq_empty_iff_forall_notMem.2 fun t ht => absurd ht (not_lt.2 t.2)
        rw [e, measure_empty]
      mass := by
        have := WaitPiece.isProbabilityMeasure_seqMeasure h
        rw [Measure.map_apply measurable_coe_nnreal_real MeasurableSet.univ, Set.preimage_univ,
          measure_univ] }
  else sure 0

/-- **The discount of a sequence of pieces is the product of the discounts of the pieces.**

* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `ps`: the pieces (implicit)
* `h`: they are well-formed
* `hx`: their survival probabilities are the true ones

The result is `E[e^(−ω D)] = ∏ discount of the piece`. -/
theorem disc_ofWait {ω : ℝ} (hω : 0 ≤ ω) {ps : List (WaitPiece ℝ)} (h : ∀ p ∈ ps, p.WF)
    (hx : ∀ p ∈ ps, p.Exact) :
    disc ω (ofWait ps) = (ps.map (WaitPiece.discount ω (expFactor ω))).prod := by
  have e : (ofWait ps).law = (WaitPiece.seqMeasure ps).map ((↑) : ℝ≥0 → ℝ) := by
    rw [ofWait, dite_eq_left h]
  rw [disc, laplace, e, integral_map measurable_coe_nnreal_real.aemeasurable
    (continuous_expFactor ω).aestronglyMeasurable]
  exact WaitPiece.integral_seqMeasure hω h fun Λ d s hm => hx _ hm

end RandTime

namespace SemiMarkovModel

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **The waits of a model are exact**: every cut clock that occurs has its true survival
probability `e^(−Λ d)` (`WaitPiece.Exact`).

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `M`: the model

The result is a proposition. -/
def ExactWaits (M : SemiMarkovModel n St Ar Ah Γ ℝ) : Prop :=
  ∀ y s', ∀ ps, (M.wait y s').Charges ps → ∀ p ∈ ps, p.Exact

/-- the discount of the wait of a round.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `hx`: its waits are exact
* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `y`, `c`: the state before the landing, and the landing

The result is `E[e^(−ω D)] = WaitLaw.discount ω (e^(−ω ·))` of the law of the wait. -/
theorem expect_disc {M : SemiMarkovModel n St Ar Ah Γ ℝ} (hM : M.WF) (hx : M.ExactWaits) {ω : ℝ}
    (hω : 0 ≤ ω) (y : RoundState St Ar Ah) (c : St) :
    ((M.wait y c).expect fun ps => RandTime.disc ω (RandTime.ofWait ps)) =
      (M.wait y c).discount ω (expFactor ω) := by
  show _ = (M.wait y c).expect fun ps => (ps.map (WaitPiece.discount ω (expFactor ω))).prod
  exact FinDist.expect_congr _ _ _ fun p hp h0 => RandTime.disc_ofWait hω
    ((hM.wait_wf y c).2 p.1 ⟨p.2, hp, h0⟩) (hx y c p.1 ⟨p.2, hp, h0⟩)

/-- **A SemiMarkov model as a hierarchy with random durations**: one node, with the waypoints and
moves of `wayModel`, and with `RandTime.ofWait` as the duration of a sequence of pieces.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `w`: the number of humans for whom each player stands

The result is a hierarchy on the tree with one node. -/
noncomputable def hier (M : SemiMarkovModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (w : Fin n → ℝ) : Hierarchy ℝ RandTime (Fin n) Ah Ar Unit fun _ => St :=
  Hierarchy.single (M.wayModel RandTime.ofWait πr) w

/-- **The reading belongs to the class of the axioms.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `hmass`: the masses of the states are positive
* `w`: the numbers of humans (implicit)
* `hw`: they are positive

The result is `TimeClass` for the reading. -/
theorem hier_class {M : SemiMarkovModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (hmass : ∀ s, 0 < M.mass s) {w : Fin n → ℝ}
    (hw : ∀ h, 0 < w h) : TimeClass Unit _ (M.hier πr w) (RoundModel.hierBar n St) where
  lawful := Hierarchy.single_lawful (wayModel_rankLaw hM.form _ πr) w
  sound := Hierarchy.single_sound (wayModel_sound hM _ hπ hmass) hw
  flow := Hierarchy.single_flowLaw (fun s hs m hm => wayModel_flow hM _ hπ s hs m hm) w
  one_le h s := by
    unfold RoundModel.hierBar Hierarchy.singleBar
    split <;> exact le_rfl

/-- **The discounted probability of the next state, with the discounts of the library.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `hx`: its waits are exact
* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `πr`: the robot's policy
* `h`: the human
* `s`, `c`: the state and the next state

The result is that `aimCap` is the same for the two ways to write the discount of a wait. -/
theorem aimCap_disc {M : SemiMarkovModel n St Ar Ah Γ ℝ} (hM : M.WF) (hx : M.ExactWaits) {ω : ℝ}
    (hω : 0 ≤ ω) (πr : St → FinDist ℝ Ar) (h : Fin n) (s c : St) :
    M.aimCap (fun l => l.expect fun ps => RandTime.disc ω (RandTime.ofWait ps)) πr h s c =
      M.aimCap (WaitLaw.discount ω (expFactor ω)) πr h s c := by
  classical
  unfold aimCap
  split
  · refine FinDist.expect_congr _ _ _ fun _ _ _ => FinDist.expect_congr _ _ _ fun _ _ _ =>
      FinDist.expect_congr _ _ _ fun _ _ _ => ?_
    simp only [expect_disc hM hx hω]
  · rfl

/-- **The count of a state that is not terminal.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `hx`: its waits are exact
* `πr`: the robot's policy
* `w`: the numbers of humans
* `ζ`, `p₀`: the exponent and the yardstick
* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `h`: the human
* `s`: the state (implicit)
* `hs`: it is not terminal

The result is `V_h(s) = 1 + ∑_c term(Ψ(c)/p₀, C_h(c)) V_h(c)` over the next states `c`. -/
theorem hier_count_move {M : SemiMarkovModel n St Ar Ah Γ ℝ} (hM : M.WF) (hx : M.ExactWaits)
    (πr : St → FinDist ℝ Ar) (w : Fin n → ℝ) (ζ p₀ : ℝ) {ω : ℝ} (hω : 0 ≤ ω) (h : Fin n) {s : St}
    (hs : M.terminal s = false) :
    (M.hier πr w).count (termReal ζ) p₀ (RandTime.disc ω) (RoundModel.hierBar n St) h [⟨(), s⟩] =
      1 + ∑ c ∈ M.toRoundModel.children s,
        termReal ζ (M.mass c / p₀) (M.aimCap (WaitLaw.discount ω (expFactor ω)) πr h s c) *
          (M.hier πr w).count (termReal ζ) p₀ (RandTime.disc ω) (RoundModel.hierBar n St) h
            [⟨(), c⟩] := by
  have e : ∀ x, (M.hier πr w).count (termReal ζ) p₀ (RandTime.disc ω) (RoundModel.hierBar n St) h
      [⟨(), x⟩] = (M.wayModel RandTime.ofWait πr).count (termReal ζ) p₀ (RandTime.disc ω)
        (fun _ _ => 1) h x := fun x =>
    Hierarchy.single_count (wayModel_rankLaw hM.form _ πr) w (termReal ζ) p₀ (RandTime.disc ω)
      (fun _ _ => 1) h x
  rw [e, wayModel_count_move hM.form RandTime.ofWait (RandTime.disc ω)
    (fun l => l.expect fun ps => RandTime.disc ω (RandTime.ofWait ps))
      (fun _ => rfl) πr ζ p₀ _ h hs]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun c _ => ?_)
  rw [aimCap_disc hM hx hω, e c]

/-- **The recursion of long-term power on a SemiMarkov model**, for every rule `lowRuleUnit`: with
`V_L = 2^(−η L)` and the discount `β = E[e^(−ω D)]` of the wait `D` of the round,
`V_L(s) = E[κ (1 − β) 2^(−η p) + β V_L(c)]`, where the mean is over the robot's action, the humans'
actions while nobody aims at a goal, and the next state `c`, on all of which the law of `D` may
depend.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `hx`: its waits are exact
* `πr`: the robot's policy (implicit)
* `hC`: the reading belongs to the class
* `w`: the numbers of humans (implicit)
* `η`, `κ`, `ω`: the exponent, the unit and the discount rate (implicit)
* `hη`, `hκ`, `hω`: they are positive
* `p`: the present power (implicit)
* `L`: the long-term power (implicit)
* `s`: the state (implicit)
* `hs`: it is not terminal
* `hL`: at `s` the long-term power is `lowRuleUnit` of `p` and of the data of the next step

The result is that equation. -/
theorem lowOf_rule_move {M : SemiMarkovModel n St Ar Ah Γ ℝ} (hM : M.WF) (hx : M.ExactWaits)
    {πr : St → FinDist ℝ Ar} {w : Fin n → ℝ}
    (hC : TimeClass Unit _ (M.hier πr w) (RoundModel.hierBar n St)) {η κ ω : ℝ} (hη : 0 < η)
    (hκ : 0 < κ) (hω : 0 < ω) {p : ℝ} {L : Sit Unit (fun _ => St) → ℝ} {s : St}
    (hs : M.terminal s = false)
    (hL : L [⟨(), s⟩] = lowRuleUnit η κ (RandTime.disc ω) p ((M.hier πr w).nextData L [⟨(), s⟩])) :
    lowOf η (L [⟨(), s⟩]) = (πr s).expect fun ar => (M.joint s).expect fun as =>
      (M.trans s ar as).expect fun c =>
        κ * (1 - (M.wait (.mid s ar as) c).discount ω (expFactor ω)) * lowOf η p +
          (M.wait (.mid s ar as) c).discount ω (expFactor ω) * lowOf η (L [⟨(), c⟩]) := by
  have hhand : (M.hier πr w).hand [⟨(), s⟩] = none :=
    Hierarchy.single_hand_one (M.wayModel RandTime.ofWait πr) w ⟨(), s⟩
  have hedge : ¬ (M.hier πr w).IsEdge [⟨(), s⟩] := fun h => by
    have h' : M.terminal s = true := h.2
    rw [hs] at h'
    exact Bool.false_ne_true h'
  have hdata : (M.hier πr w).nextData L [⟨(), s⟩] =
      Meas.map (fun m : RandTime × St => (m.1, L [⟨(), m.2⟩]))
        (M.timedStep RandTime.ofWait πr M.joint s).toFinsupp := by
    rw [Hierarchy.nextData, Hierarchy.nextLaw_move _ hhand, Meas.map_map]
    rfl
  have hlam := hC.timed.isMoveLaw_nextData le_rfl L hedge
  have hd : IsDisc (RandTime.disc ω) := RandTime.isDisc_disc hω
  have hpos := lowMean_pos hd η (p + levelL η κ) hlam
  have e : lowMean η (RandTime.disc ω) (p + levelL η κ) ((M.hier πr w).nextData L [⟨(), s⟩]) =
      Meas.expect ((M.hier πr w).nextData L [⟨(), s⟩]) fun m =>
        κ * (1 - RandTime.disc ω m.1) * lowOf η p + RandTime.disc ω m.1 * lowOf η m.2 := by
    refine Meas.expect_congr fun m _ => ?_
    rw [lowOf_add, lowOf_levelL hη.ne' hκ]
    ring
  rw [hL, lowRuleUnit_eq hη.ne' hκ, lowRule, lowOf_levelL hη.ne' hpos, e, hdata, Meas.expect_map,
    expect_timedStep]
  refine FinDist.expect_congr _ _ _ fun a _ _ => FinDist.expect_congr _ _ _ fun b _ _ =>
    FinDist.expect_congr _ _ _ fun c _ _ => ?_
  rw [← expect_disc hM hx hω.le]
  have h1 : (M.wait (.mid s a.1 b.1) c.1).mass = 1 := (hM.wait_wf _ _).1.2
  rw [FinDist.mass_eq_expect] at h1
  set l := M.wait (.mid s a.1 b.1) c.1
  set f : List (WaitPiece ℝ) → ℝ := fun ps => RandTime.disc ω (RandTime.ofWait ps)
  have h2 : (l.expect fun ps => κ * (1 - f ps) * lowOf η p + f ps * lowOf η (L [⟨(), c.1⟩])) =
      Meas.expect l.toFinsupp fun ps => (κ * lowOf η p) • (1 : ℝ) +
        (lowOf η (L [⟨(), c.1⟩]) - κ * lowOf η p) • f ps := by
    rw [FinDist.expect_toFinsupp]
    exact FinDist.expect_congr _ _ _ fun q _ _ => by
      simp only [smul_eq_mul]
      ring
  refine h2.trans ?_
  rw [Meas.expect_add_fun, Meas.expect_smul_fun, Meas.expect_smul_fun, FinDist.expect_toFinsupp,
    FinDist.expect_toFinsupp, h1]
  simp only [smul_eq_mul]
  ring

end SemiMarkovModel

/-- **What the axioms say on the SemiMarkov domain**: if a power metric on hierarchies with random
durations meets the axioms, there are six numbers such that on every model of the domain with
positive masses and exact waits, for every policy on the robot's menus, all positive numbers `w_h`
of humans and all given powers `L̄` at the edge, at every state `s`

* the count is 1 at a terminal state, and elsewhere
  `V_h(s) = 1 + ∑_c (Ψ(c)/p₀)^(1−ζ) C_h(c)^ζ V_h(c)` over the next states `c`, with
  `C_h(c) = E[1(the round ends at c) e^(−ω_H D)]` while `h` aims at `c`;
* `I_h = (1/ζ) log₂ V_h`, and `P = −(1/ξ) log₂ ∑_h w_h 2^(−ξ I_h)`;
* long-term power is `L̄(s)` at a terminal state, and elsewhere
  `2^(−η L(s)) = E[κ (1 − β) 2^(−η P(s)) + β 2^(−η L(c))]` with `β = E[e^(−ω_r D)]`.

Here `D` is the wait of the round, a mixture of sums of fixed durations, exponential clocks and cut
clocks, whose law may depend on the state, on all actions and on the next state.

* `Ah`, `Ar`: the actions (implicit)
* `p₀`: the yardstick (implicit)
* `hp`: it is positive
* `M`: the power metric (implicit)
* `h`: it meets the axioms

The result is those numbers with the equations. -/
theorem timeMetricAxioms_semiMarkov {Ah Ar : Type} {p₀ : ℝ} (hp : 0 < p₀) {M : TimeMetric Ah Ar}
    (h : TimeMetricAxioms M p₀) : ∃ q : Numbers, q.Ok ∧
      ∀ (n : ℕ) [NeZero n] (St Γ : Type) (Mo : SemiMarkovModel n St Ar Ah Γ ℝ)
        (πr : St → FinDist ℝ Ar) (w : Fin n → ℝ), Mo.WF → Mo.ExactWaits →
        IsPolicy Mo.robotMenu πr → (∀ s, 0 < Mo.mass s) → (∀ h, 0 < w h) →
        ∀ (Lbar : Sit Unit (fun _ => St) → ℝ) (s : St),
          (∀ h, Mo.terminal s = true →
            M.V (Fin n) Unit _ (Mo.hier πr w) (RoundModel.hierBar n St) h [⟨(), s⟩] = 1) ∧
          (∀ h, Mo.terminal s = false →
            M.V (Fin n) Unit _ (Mo.hier πr w) (RoundModel.hierBar n St) h [⟨(), s⟩] =
              1 + ∑ c ∈ Mo.toRoundModel.children s,
                termReal q.ζ (Mo.mass c / p₀)
                    (Mo.aimCap (WaitLaw.discount q.ωH (expFactor q.ωH)) πr h s c) *
                  M.V (Fin n) Unit _ (Mo.hier πr w) (RoundModel.hierBar n St) h [⟨(), c⟩]) ∧
          (∀ h, M.I (Fin n) Unit _ (Mo.hier πr w) (RoundModel.hierBar n St) h [⟨(), s⟩] =
            levelI q.ζ
              (M.V (Fin n) Unit _ (Mo.hier πr w) (RoundModel.hierBar n St) h [⟨(), s⟩])) ∧
          M.P (Fin n) Unit _ (Mo.hier πr w) (RoundModel.hierBar n St) [⟨(), s⟩] =
            levelP q.ξ w (fun h =>
              M.I (Fin n) Unit _ (Mo.hier πr w) (RoundModel.hierBar n St) h [⟨(), s⟩]) ∧
          (Mo.terminal s = true →
            M.L (Fin n) Unit _ (Mo.hier πr w) (RoundModel.hierBar n St) Lbar [⟨(), s⟩] =
              Lbar [⟨(), s⟩]) ∧
          (Mo.terminal s = false →
            lowOf q.η (M.L (Fin n) Unit _ (Mo.hier πr w) (RoundModel.hierBar n St) Lbar
                [⟨(), s⟩]) =
              (πr s).expect fun ar => (Mo.joint s).expect fun as =>
                (Mo.trans s ar as).expect fun c =>
                  q.κ * (1 - (Mo.wait (.mid s ar as) c).discount q.ωr (expFactor q.ωr)) *
                      lowOf q.η (M.P (Fin n) Unit _ (Mo.hier πr w) (RoundModel.hierBar n St)
                        [⟨(), s⟩]) +
                    (Mo.wait (.mid s ar as) c).discount q.ωr (expFactor q.ωr) *
                      lowOf q.η (M.L (Fin n) Unit _ (Mo.hier πr w) (RoundModel.hierBar n St) Lbar
                        [⟨(), c⟩])) := by
  obtain ⟨q, ho, hq⟩ := (timeMetricAxioms_iff hp M).1 h
  refine ⟨q, ho, fun n _ St Γ Mo πr w hM hx hπ hmass hw Lbar s => ?_⟩
  have hC := SemiMarkovModel.hier_class hM hπ hmass hw
  obtain ⟨eV, eI, eP, eL⟩ := hq (Fin n) Unit _ (Mo.hier πr w) (RoundModel.hierBar n St) hC
  have hhand : ∀ s, (Mo.hier πr w).hand [⟨(), s⟩] = none := fun s =>
    Hierarchy.single_hand_one (Mo.wayModel RandTime.ofWait πr) w ⟨(), s⟩
  rw [eV, eI, eP, eL Lbar]
  refine ⟨fun h hs => ?_, fun h hs => ?_, fun _ => rfl, rfl, fun hs => ?_, fun hs => ?_⟩
  · exact (Mo.hier πr w).count_edge (termReal q.ζ) p₀ (RandTime.disc q.ωH) (RoundModel.hierBar n St)
      h (hhand s) hs
  · exact SemiMarkovModel.hier_count_move hM hx πr w q.ζ p₀ ho.ωH_nonneg h hs
  · exact (longUnit_rule hC.timed ho.η_pos ho.κ_pos (RandTime.isDisc_disc ho.ωr_pos) _ Lbar).1 _
      ⟨hhand s, hs⟩
  · refine SemiMarkovModel.lowOf_rule_move hM hx hC ho.η_pos ho.κ_pos ho.ωr_pos hs ?_
    exact (longUnit_rule hC.timed ho.η_pos ho.κ_pos (RandTime.isDisc_disc ho.ωr_pos) _ Lbar).2 _
      fun h' => by
        have h2 : Mo.terminal s = true := h'.2
        rw [hs] at h2
        exact Bool.false_ne_true h2

end SafeAgents

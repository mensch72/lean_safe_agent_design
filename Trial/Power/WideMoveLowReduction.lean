import Trial.Power.WideLoopLimit
import Trial.Power.WideMoveSound

/-!
# Reduction of present-lack continuity to the one-step player counts

The aggregate `lowFor` is continuous on every positive lower-bounded count
domain.  Consequently, for an arbitrary behaviour, continuity of the present
lack after a one-state law update follows from continuity of the finitely many
scalar `countAt` maps with the old `numbers` continuation.  The lower bound
needed by the aggregate is proved from `O.Fits`; no measurability of the
behaviour or of its continuation is assumed.
-/

namespace SafeAgents.WideOpen.MoveLowReduction

open MeasureTheory Constrained Set
open scoped Topology

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} [Fintype Ar] [Fintype H] [Fintype A]

omit [Fintype Ar] [Fintype A] in
/-- `lowFor` carries continuity of all scalar counts to continuity of the
present lack, on any domain where the counts have a positive lower bound. -/
theorem continuousOn_lowFor_of_continuousOn_counts [Nonempty H]
    {X : Type} [TopologicalSpace X] {s : Set X} {v : X → H → ℝ}
    (m : MetricPar) (hw : ∀ h, 0 < O.humans h) {c : ℝ} (hc : 0 < c)
    (hv : ∀ h, ContinuousOn (fun x => v x h) s)
    (hpos : ∀ x ∈ s, ∀ h, c ≤ v x h) :
    ContinuousOn (fun x => O.lowFor m (v x)) s := by
  simpa only [WideOpen.lowFor] using
    (WideOpen.continuousOn_low m hw hc).comp'
      (continuousOn_pi.2 hv) (fun x hx => hpos x hx)

section Update

variable [DecidableEq S] [Nonempty H] {m : MetricPar}
  {Vbar : H → S → ℝ} {VLbar : S → ℝ}

/-- For an arbitrary behaviour `p`, the present lack after updating at `x` is
continuous on the full law simplex whenever each one-step scalar player count
is continuous there.  The continuation is the fixed, possibly nonmeasurable
`O.numbers m Vbar VLbar p`; its lower bound follows from `O.Fits`. -/
theorem continuousOn_presentLack_of_countAt
    (hO : O.Fits) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (h1 : ∀ h x, 1 ≤ Vbar h x) {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S}
    (hcont : ∀ h, ContinuousOn
      (fun q => O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p))
      (lawsOn (Finset.univ.toList : List Ar))) :
    ContinuousOn
      (fun q => O.lowFor m (fun h =>
        O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p)))
      (lawsOn (Finset.univ.toList : List Ar)) := by
  classical
  apply continuousOn_lowFor_of_continuousOn_counts m (hO _ hp).humans_pos one_pos hcont
  intro q hq h
  have hp' : IsBehaviour (Function.update p x q) := isBehaviour_update_of_lawsOn hp hq
  have hle := WideModel.one_le_wideV (hO _ hp') hζ hp₀ h1 h x
  rwa [wideV_update_eq_countAt hO hζ hp hq h] at hle

/-- The same one-rank scalar continuity hypothesis gives continuity of the
updated model's present lack itself, by `wideLow_update_eq_lowFor`. -/
theorem continuousOn_wideLow_update_of_countAt
    (hO : O.Fits) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (h1 : ∀ h x, 1 ≤ Vbar h x) {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S}
    (hcont : ∀ h, ContinuousOn
      (fun q => O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p))
      (lawsOn (Finset.univ.toList : List Ar))) :
    ContinuousOn
      (fun q => (O.under (Function.update p x q)).wideLow m Vbar x)
      (lawsOn (Finset.univ.toList : List Ar)) := by
  classical
  refine (continuousOn_presentLack_of_countAt hO hζ hp₀ h1 hp hcont).congr ?_
  intro q hq
  exact SafeAgents.WideOpen.MoveSound.wideLow_update_eq_lowFor hO hζ hp hq

end Update

section RankZero

variable {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}

omit [Fintype H] in
open Classical in
/-- At rank zero every nonterminal landing density vanishes.  Thus a one-step
count is constant in the law, even when its continuation is nonmeasurable. -/
theorem countAt_eq_of_rank_eq_zero
    (hO : O.Fits) (hζ : 0 < m.ζ) {u : Option H × S → ℝ} {q : Ar → ℝ}
    (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) (h : H) {x : S}
    (hxrank : O.rank x = 0) :
    O.countAt (O.densAt m) id Vbar q h x u =
      if x ∈ O.terminal then Vbar h x else 1 := by
  classical
  have hq' : q ∈ probs Ar := by rwa [← lawsOn_univ_eq_probs]
  by_cases hx : x ∈ O.terminal
  · simp [WideOpen.countAt, hx]
  · have hdens : ∀ z, O.densAt m q h x z = 0 := fun z =>
      (lowers hO hζ).dens_zero q hq'.1 hq'.2 h x hx z (by omega)
    simp [WideOpen.countAt, hx, hdens]

open Classical in
/-- The present-lack expression at rank zero is independent of the law and of
the arbitrary behaviour supplying the continuation. -/
theorem presentLack_eq_of_rank_eq_zero
    (hO : O.Fits) (hζ : 0 < m.ζ) {p : S → Ar → ℝ} {q : Ar → ℝ}
    (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) {x : S}
    (hxrank : O.rank x = 0) :
    O.lowFor m (fun h => O.countAt (O.densAt m) id Vbar q h x
      (O.numbers m Vbar VLbar p)) =
    O.lowFor m (fun h => if x ∈ O.terminal then Vbar h x else 1) := by
  apply congrArg (O.lowFor m)
  funext h
  exact countAt_eq_of_rank_eq_zero hO hζ hq h hxrank

/-- At rank zero the present lack is continuous for an arbitrary behaviour,
without measurability, positivity of `p₀`, or a lower bound on `Vbar`. -/
theorem continuousOn_presentLack_of_rank_eq_zero
    (hO : O.Fits) (hζ : 0 < m.ζ) {p : S → Ar → ℝ} {x : S}
    (hxrank : O.rank x = 0) :
    ContinuousOn
      (fun q => O.lowFor m (fun h =>
        O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p)))
      (lawsOn (Finset.univ.toList : List Ar)) := by
  classical
  have hconst : ContinuousOn
      (fun _ : Ar → ℝ => O.lowFor m (fun h => if x ∈ O.terminal then Vbar h x else 1))
      (lawsOn (Finset.univ.toList : List Ar)) := continuousOn_const
  refine hconst.congr ?_
  intro q hq
  exact presentLack_eq_of_rank_eq_zero hO hζ hq hxrank

/-- Consequently the updated model's present lack is continuous at rank zero
for every arbitrary behaviour. -/
theorem continuousOn_wideLow_update_of_rank_eq_zero [DecidableEq S]
    (hO : O.Fits) (hζ : 0 < m.ζ) {VLbar : S → ℝ} {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S}
    (hxrank : O.rank x = 0) :
    ContinuousOn
      (fun q => (O.under (Function.update p x q)).wideLow m Vbar x)
      (lawsOn (Finset.univ.toList : List Ar)) := by
  classical
  have hconst : ContinuousOn
      (fun _ : Ar → ℝ => O.lowFor m (fun h => if x ∈ O.terminal then Vbar h x else 1))
      (lawsOn (Finset.univ.toList : List Ar)) := continuousOn_const
  refine hconst.congr ?_
  intro q hq
  dsimp only
  rw [SafeAgents.WideOpen.MoveSound.wideLow_update_eq_lowFor (VLbar := VLbar) hO hζ hp hq]
  exact presentLack_eq_of_rank_eq_zero hO hζ hq hxrank

end RankZero

end SafeAgents.WideOpen.MoveLowReduction

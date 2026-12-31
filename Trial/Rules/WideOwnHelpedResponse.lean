import Trial.Rules.WideOwnHelped
import Trial.Rules.WideProposalExample

/-!
# The helped reading with own present levels

A helped response turns the finite minimum in the helped harm reading into an actual landing law.
The first theorem applies the general one-step harm estimate to that law.  The second specializes
it to a behaviour that obeys the rule with its own present levels.
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained Set Filter
open Responsibility (lmin lmax)

namespace WideProposal

variable {H A Ar J S Y Θ Γ B C K : Type} [MeasurableSpace Y]
  [Fintype Ar] [Fintype Θ] [Fintype Γ] [Fintype B] [Fintype C] [Fintype K] [Fintype A]
  [Fintype H] {D : WideProposal H A Ar J S Y Θ Γ B C K} {l : Limits Ar} {m : MetricPar}
  {Vbar : H → S → ℝ} {VLbar : S → ℝ} {φ : S → Ar → ℝ} {w : Column Θ Γ C × S → ℝ}
  [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [TopologicalSpace.PseudoMetrizableSpace S]
  [MeasurableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [Nonempty H] [Nonempty Ar]

omit [Fintype Γ] [CompactSpace J] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [Nonempty H] in
open Classical in
/-- **The whole-play harm bound for a helped response.**

If `k` attains the helped one-step minimum, the play using `D.may (k x b) b` has chance of harm at
most the backward harm number plus `rank x · (α · U + log (card Ar)) / b_R`.  All constants in the
bound are therefore explicit. -/
theorem harm_helped_response_of (hO : D.model.Ok) (hl' : l.Nonneg) (hharm : 0 < l.weights.harm)
    (hread : l.harm = .helped) (hmay : ∀ k b x y, 0 ≤ D.may k b x y)
    (hrank : ∀ k b, ∀ x ∉ D.model.terminal, ∀ y,
      D.model.rank x ≤ D.model.rank (D.model.next x y) → D.may k b x y = 0)
    (hcont : ∀ k b, Continuous fun q : S × Y => D.may k b q.1 q.2)
    (hmay1 : ∀ k b, ∀ x ∉ D.model.terminal, ∫ y, D.may k b x y ∂D.model.vol x ≤ 1)
    (hφ : WideOpen.IsBehaviour φ) (hw : D.IsNumbers l id φ w)
    (h : ∀ x ∉ D.model.terminal,
      φ x = expLaw Finset.univ (D.score l id w x ((D.model.under φ).wideQ m Vbar VLbar x)))
    {N : Set S} (hwt : Tame N fun x => w (.harm, x)) {U : ℝ} (hU : 0 ≤ U)
    (hk : D.KeptBy l w m Vbar VLbar φ U) (k : S → Ar → K) (hresponse : D.HelpedResponse w k)
    (x : S) :
    D.model.along (fun x b z => D.may (k x b) b x z) φ
        (fun x => if x ∈ D.harmful then 1 else 0) (fun _ _ => 0) x ≤
      w (.harm, x) + D.model.rank x *
        ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.harm) := by
  have h6 : ∀ j b y, Integrable (D.may j b y) (D.model.vol y) := fun j b y => by
    have := hO.lands.steady.finite y
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont j b).continuousOn
    exact Integrable.of_bound ((hcont j b).comp
      (Continuous.prodMk_right y)).measurable.aestronglyMeasurable M
      (Eventually.of_forall fun z => hM (y, z) (mem_univ _))
  have hlaw : D.model.Law (fun x b z => D.may (k x b) b x z) :=
    ⟨fun x b z => hmay (k x b) b x z, fun x b => h6 (k x b) b x,
      fun x hx b => hmay1 (k x b) b x hx,
      fun x hx b z hz => hrank (k x b) b x hx z hz⟩
  refine harm_le hO.fits hl' hharm (by rw [hread]; exact fun h => by cases h) hφ hw h hU hk
    hlaw (hw.harm_nonneg hO.fits hφ.nonneg hmay hrank)
    (fun x b => integrable_next hO (h6 (k x b) b x) hwt) (fun x _ b => ?_) x
  rw [hread]
  exact (hresponse x b).le

variable {r c : S → ℝ → ℝ}

open Classical in
/-- **The helped whole-play bound with own present levels.**

For a behaviour obeying the own-level rule, a response attaining the helped minimum gives the
explicit bound `rank x · (α · U + log (card Ar)) / b_R` above the backward harm number. -/
theorem ObeysOwn.play_helped_response (hD : D.Ok) (hl : l.Ok) (hl' : l.Nonneg)
    (hharm : 0 < l.weights.harm) (hread : l.harm = .helped) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hmay : ∀ k b x y, 0 ≤ D.may k b x y)
    (hmay1 : ∀ k b, ∀ x ∉ D.model.terminal, ∫ y, D.may k b x y ∂D.model.vol x ≤ 1)
    (hφ : D.ObeysOwn l r c m Vbar VLbar φ) (hφm : ∀ b, Measurable fun x => φ x b) {U : ℝ}
    (hU : 0 ≤ U) (hk : (D.ownHolding l r c m Vbar VLbar φ).KeptBy l
      ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) m Vbar VLbar φ U)
    (k : S → Ar → K) (hresponse : (D.ownHolding l r c m Vbar VLbar φ).HelpedResponse
      ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) k) (x : S) :
    D.model.along (fun x b z => D.may (k x b) b x z) φ
        (fun x => if x ∈ D.harmful then 1 else 0) (fun _ _ => 0) x ≤
      (D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ (.harm, x) + D.model.rank x *
        ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.harm) := by
  have h2 := (hφ.sound hD hl hζ hp hωr hV h1 hVL h0 hφm).tame (.inr .harm)
  exact harm_helped_response_of (D := D.ownHolding l r c m Vbar VLbar φ) hD.model hl' hharm
    hread hmay hD.may_rank hD.may_cont hmay1 hφ.1 (isNumbers_ownHolding hD hζ) hφ.2 h2 hU hk k
    hresponse x

/-- The unique human response in the crate example. -/
def crateHelp : (unitInterval × Fin 2) → Bool → Unit := fun _ _ => ()

/-- **The crate's helped response is explicit.**  Since there is only one thing the person may do,
the constant unit response attains the helped minimum at every state and robot action. -/
theorem crate_helpedResponse {ρ : ℝ} (wC : Column Unit Unit Empty × (unitInterval × Fin 2) → ℝ) :
    (crate ρ).HelpedResponse wC crateHelp := by
  intro x b
  simp only [crateHelp, harmAfter]
  rw [Finset.univ_unique, Finset.toList_singleton]
  rfl

/-- The same explicit response works after replacing the fixed references by own present levels. -/
theorem crate_ownHelpedResponse {ρ : ℝ} {lC : Limits Bool}
    {rC cC : (unitInterval × Fin 2) → ℝ → ℝ} {mC : MetricPar}
    {VbarC : Unit → (unitInterval × Fin 2) → ℝ} {VLbarC : (unitInterval × Fin 2) → ℝ}
    {φC : (unitInterval × Fin 2) → Bool → ℝ}
    (wC : Column Unit Unit Empty × (unitInterval × Fin 2) → ℝ) :
    ((crate ρ).ownHolding lC rC cC mC VbarC VLbarC φC).HelpedResponse wC crateHelp := by
  intro x b
  exact crate_helpedResponse (ρ := ρ) wC x b

/-- **The helped one-step harm integral in the crate example.**  At starting point `x`, pushing
has helped harm `1/2 + (1 - 2x)/4`; not pushing has helped harm `1/2`. -/
theorem crate_helped_integral {ρ : ℝ} {lC : Limits Bool}
    {φC : (unitInterval × Fin 2) → Bool → ℝ}
    {wC : Column Unit Unit Empty × (unitInterval × Fin 2) → ℝ}
    (hw : (crate ρ).IsNumbers lC id φC wC) (x : unitInterval) (b : Bool) :
    (∫ z, (crate ρ).may (crateHelp (x, 1) b) b (x, 1) z *
      wC (.harm, (crate ρ).model.next (x, 1) z) ∂(crate ρ).model.vol (x, 1)) =
        1 / 2 + if b then (1 - 2 * (x : ℝ)) / 4 else 0 :=
  (crate_helpedResponse wC (x, 1) b).trans (crate_harmAfter hw x b .helped)

end WideProposal

end SafeAgents

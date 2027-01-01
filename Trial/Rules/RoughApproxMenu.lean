import Trial.Rules.RoughMatchedMenus
import Trial.Rules.RoughRelabel
import Trial.Rules.RoughMenuMismatch
import Trial.Rules.RoughBoth

/-!
# Approximate action correspondence with an explicit mismatch

`ApproxMenuCorrespondence N N' e ε ε₀ δ` compares `N` with the model `N'`
after transporting the latter along `e.symm`.  Menus must agree exactly after
this transport.  Hand-over data have error `ε`, edge data have error `ε₀`, and
all matched aim, move and landing expectations have the additional explicit
error `δ`.

The one-step theorem uses soundness to weaken the two error parameters to the
single parameter `ε + δ` required by `Near`.  The rule bounds are then direct
applications of the existing `policies_upto`, `near_rule` and `near_both`
theorems.  No relabelling invariance or rough-model induction is reproved here.
-/

namespace SafeAgents
namespace Rough

open Hierarchy Constrained Finset

variable {H A Ar Ar' ι : Type} {St : ι → Type}

/-- An approximate bijective correspondence of robot actions.  The first
hierarchy `N` has action type `Ar`; `N'` has action type `Ar'` and is transported
by `e.symm` before all comparisons.  In particular, `menu` is exact equality of
the transported menus, not merely a one-sided inclusion. -/
structure ApproxMenuCorrespondence (N : OpenHier H A Ar ι St)
    (N' : OpenHier H A Ar' ι St) (e : Ar ≃ Ar') (ε ε₀ δ : ℝ) : Prop where
  par : N.par = N'.par
  humans : N.base.humans = N'.base.humans
  hand_none : ∀ s, N'.base.hand s = none ↔ N.base.hand s = none
  hand_law : ∀ s μ μ', N'.base.hand s = some μ → N.base.hand s = some μ' →
    LawUpto (min N'.par.ζ 1 * ε) μ μ'
  terminal : ∀ i x, (N.base.model i).terminal x = (N'.base.model i).terminal x
  menu : ∀ i x, ((N'.base.model i).robotMenu x).map e.symm.toEmbedding =
    (N.base.model i).robotMenu x
  ways : ∀ i h x, (N.base.model i).ways h x = (N'.base.model i).ways h x
  volume : ∀ i h y, (N.base.model i).wayW h y = (N'.base.model i).wayW h y
  /-- Every matched aim expectation has the explicit mismatch `δ` after transport. -/
  aim : ∀ i h x y a, Upto δ
    (Meas.expect ((N'.relabelActions e.symm).aimOf i h x y a) (expFactor N'.par.ωH))
    (Meas.expect (N.aimOf i h x y a) (expFactor N'.par.ωH))
  /-- Every matched move expectation has the explicit mismatch `δ` after transport. -/
  move : ∀ i x, ((N'.relabelActions e.symm).base.model i).terminal x = false →
    ∀ a ∈ ((N'.relabelActions e.symm).base.model i).robotMenu x,
    ∀ (u : ℝ) (v : St i → ℝ), 0 ≤ u → (∀ x', 0 ≤ v x') → Upto δ
      (Meas.expect (((N'.relabelActions e.symm).base.model i).moveLawOf x a) fun m =>
        u * stayExp N'.par.ωr m.1 + expFactor N'.par.ωr m.1 * v m.2)
      (Meas.expect ((N.base.model i).moveLawOf x a) fun m =>
        u * stayExp N'.par.ωr m.1 + expFactor N'.par.ωr m.1 * v m.2)
  /-- Every matched landing expectation has the explicit mismatch `δ` after transport. -/
  land : ∀ i x, ((N'.relabelActions e.symm).base.model i).terminal x = false →
    ∀ a ∈ ((N'.relabelActions e.symm).base.model i).robotMenu x,
    ∀ v : St i → ℝ, (∀ x', 0 ≤ v x') → Upto δ
      (Meas.expect (((N'.relabelActions e.symm).base.model i).moveLawOf x a) fun m => v m.2)
      (Meas.expect ((N.base.model i).moveLawOf x a) fun m => v m.2)
  edgeV : ∀ h s, Upto (N'.par.ζ * ε₀) (N'.edgeV h s) (N.edgeV h s)
  edgeVL : ∀ s, Upto ((1 + N'.par.η) * ε₀) (N'.edgeVL s) (N.edgeVL s)

namespace ApproxMenuCorrespondence

variable {N : OpenHier H A Ar ι St} {N' : OpenHier H A Ar' ι St}
  {e : Ar ≃ Ar'} {ε ε₀ δ : ℝ} {p' : Sit ι St → Ar' → ℝ}

/-- The aim clause written using the matched action `e a` in the untransported
model. -/
theorem aim_match (h : ApproxMenuCorrespondence N N' e ε ε₀ δ)
    (i : ι) (j : H) (x : St i) (y : Option A × St i) (a : Ar) :
    Upto δ (Meas.expect (N'.aimOf i j x y (e a)) (expFactor N'.par.ωH))
      (Meas.expect (N.aimOf i j x y a) (expFactor N'.par.ωH)) := by
  simpa [OpenHier.relabelActions] using h.aim i j x y a

/-- The move clause written using the matched action `e a` in the untransported
model. -/
theorem move_match (h : ApproxMenuCorrespondence N N' e ε ε₀ δ)
    (i : ι) (x : St i) (ht : (N.base.model i).terminal x = false)
    (a : Ar) (ha : a ∈ (N.base.model i).robotMenu x)
    (u : ℝ) (v : St i → ℝ) (hu : 0 ≤ u) (hv : ∀ x', 0 ≤ v x') :
    Upto δ
      (Meas.expect ((N'.base.model i).moveLawOf x (e a)) fun m =>
        u * stayExp N'.par.ωr m.1 + expFactor N'.par.ωr m.1 * v m.2)
      (Meas.expect ((N.base.model i).moveLawOf x a) fun m =>
        u * stayExp N'.par.ωr m.1 + expFactor N'.par.ωr m.1 * v m.2) := by
  have ht' : ((N'.relabelActions e.symm).base.model i).terminal x = false :=
    (h.terminal i x).symm.trans ht
  have ha' : a ∈ ((N'.relabelActions e.symm).base.model i).robotMenu x := by
    change a ∈ ((N'.base.model i).robotMenu x).map e.symm.toEmbedding
    exact (h.menu i x).symm ▸ ha
  simpa [OpenHier.relabelActions, WayModel.relabelActions] using
    h.move i x ht' a ha' u v hu hv

/-- The landing clause written using the matched action `e a` in the untransported
model. -/
theorem land_match (h : ApproxMenuCorrespondence N N' e ε ε₀ δ)
    (i : ι) (x : St i) (ht : (N.base.model i).terminal x = false)
    (a : Ar) (ha : a ∈ (N.base.model i).robotMenu x)
    (v : St i → ℝ) (hv : ∀ x', 0 ≤ v x') :
    Upto δ (Meas.expect ((N'.base.model i).moveLawOf x (e a)) fun m => v m.2)
      (Meas.expect ((N.base.model i).moveLawOf x a) fun m => v m.2) := by
  have ht' : ((N'.relabelActions e.symm).base.model i).terminal x = false :=
    (h.terminal i x).symm.trans ht
  have ha' : a ∈ ((N'.relabelActions e.symm).base.model i).robotMenu x := by
    change a ∈ ((N'.base.model i).robotMenu x).map e.symm.toEmbedding
    exact (h.menu i x).symm ▸ ha
  simpa [OpenHier.relabelActions, WayModel.relabelActions] using
    h.land i x ht' a ha' v hv

/-- Exact transported menus and the separate `ε`/`δ` comparisons give `Near`
with one-step error `ε + δ`.  Soundness supplies the nonnegativity needed to
weaken an `Upto` error; no nonnegativity of arbitrary hierarchies is assumed. -/
theorem near (h : ApproxMenuCorrespondence N N' e ε ε₀ δ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hS : N.Sound) (hS' : N'.Sound) :
    Near (N'.relabelActions e.symm) N (ε + δ) ε₀ := by
  have hSM : (N'.relabelActions e.symm).Sound := hS'.relabelActions e.symm
  refine
    { par := h.par
      humans := h.humans
      hand_none := h.hand_none
      hand_law := ?_
      terminal := h.terminal
      menu := fun i x => (h.menu i x).symm
      ways := h.ways
      volume := h.volume
      aim := ?_
      move := ?_
      land := ?_
      edgeV := h.edgeV
      edgeVL := h.edgeVL }
  · intro s μ μ' hμ hμ' a
    have hμ0 : N'.base.hand s = some μ := by simpa using hμ
    have hμprob : Meas.IsProb μ := hSM.handed s μ hμ
    have hμ'prob : Meas.IsProb μ' := hS.handed s μ' hμ'
    refine ((h.hand_law s μ μ' hμ0 hμ' a).mono (hμprob.1 a) (hμ'prob.1 a) ?_)
    have hmin : 0 ≤ min N'.par.ζ 1 := le_min hS'.zeta.le zero_le_one
    exact mul_le_mul_of_nonneg_left (by linarith) hmin
  · intro i j x y a
    refine (h.aim i j x y a).mono ?_ ?_ (by linarith)
    · exact Meas.expect_nonneg (hSM.aim i j x y a) fun d _ => (Real.exp_pos _).le
    · exact Meas.expect_nonneg (hS.aim i j x y a) fun d _ => (Real.exp_pos _).le
  · intro i x ht a ha u v hu hv
    have htN : (N.base.model i).terminal x = false := (h.terminal i x).trans ht
    have haN : a ∈ (N.base.model i).robotMenu x := (h.menu i x) ▸ ha
    refine (h.move i x ht a ha u v hu hv).mono ?_ ?_ (by linarith)
    · refine Meas.expect_nonneg (hSM.move i x ht a ha).1 fun m hm =>
        add_nonneg (mul_nonneg hu (OpenHier.stayExp_nonneg hSM.rate
          (hSM.dur i x ht a ha m hm))) (mul_nonneg (Real.exp_pos _).le (hv m.2))
    · refine Meas.expect_nonneg (hS.move i x htN a haN).1 fun m hm =>
        add_nonneg (mul_nonneg hu (OpenHier.stayExp_nonneg hSM.rate
          (hS.dur i x htN a haN m hm))) (mul_nonneg (Real.exp_pos _).le (hv m.2))
  · intro i x ht a ha v hv
    have htN : (N.base.model i).terminal x = false := (h.terminal i x).trans ht
    have haN : a ∈ (N.base.model i).robotMenu x := (h.menu i x) ▸ ha
    refine (h.land i x ht a ha v hv).mono ?_ ?_ (by linarith)
    · exact Meas.expect_nonneg (hSM.move i x ht a ha).1 fun m _ => hv m.2
    · exact Meas.expect_nonneg (hS.move i x htN a haN).1 fun m _ => hv m.2

/-- Consistency of the original model policy transports to the hierarchy used
in the `Near` pair.  This is the existing `RoughRelabel` theorem; the two
transport implementations are definitionally equal. -/
theorem consistent_transport [Fintype H] (hN' : N'.Consistent p') :
    (N'.relabelActions e.symm).Consistent
      (OpenHier.relabelActionsPolicy p' e.symm) := by
  change (N'.relabel e.symm).Consistent (OpenHier.relabelPolicy p' e.symm)
  exact (OpenHier.relabel.consistent N' e.symm p').2 hN'

/-- Lawfulness of the original model policy transports to the hierarchy used in
the `Near` pair, again by the existing relabelling theorem. -/
theorem laws_transport (hp' : N'.Laws p') :
    (N'.relabelActions e.symm).Laws (OpenHier.relabelActionsPolicy p' e.symm) := by
  change (N'.relabel e.symm).Laws (OpenHier.relabelPolicy p' e.symm)
  exact OpenHier.relabel.laws_relabel N' e.symm p' hp'

end ApproxMenuCorrespondence

end Rough
end SafeAgents

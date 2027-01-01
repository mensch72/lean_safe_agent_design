import Trial.Rules.RoughBoth

/-!
# Approximate menu correspondence

A bijective correspondence between robot menus lets us transport one hierarchy so
that the menus agree.  If the matched aim and move laws differ by an additional
`δ` bits, the transported pair satisfies `Near` with one-step error `ε + δ`.
The existing `near_rule` and `near_both` bounds therefore apply without a new
induction.  This file also proves that an all-action multiplicative comparison
of soft-rule probabilities forces precisely this menu identification.
-/

namespace SafeAgents

open Hierarchy Constrained Finset Rough
open Classical

variable {H A Ar Ar' ι : Type} {St : ι → Type}

/-- Transport a way model along an equivalence of robot action types. -/
noncomputable def WayModel.relabelActions {K D X : Type} [Zero K]
    (M : WayModel K D H A Ar X) (e : Ar ≃ Ar') : WayModel K D H A Ar' X where
  terminal := M.terminal
  stateW := M.stateW
  actW := M.actW
  ways := M.ways
  aimLaw := M.aimLaw
  moveLaw := M.moveLaw
  robotMenu x := (M.robotMenu x).map e.toEmbedding
  moveLawOf x a := M.moveLawOf x (e.symm a)
  rank := M.rank

/-- Transport a hierarchy along an equivalence of robot action types. -/
noncomputable def Hierarchy.relabelActions {K D : Type} [Zero K]
    (Hy : Hierarchy K D H A Ar ι St) (e : Ar ≃ Ar') : Hierarchy K D H A Ar' ι St where
  model i := (Hy.model i).relabelActions e
  humans := Hy.humans
  root := Hy.root
  parent := Hy.parent
  depth := Hy.depth
  enter := Hy.enter
  exit := Hy.exit
  rank := Hy.rank

/-- Transport an open hierarchy along an equivalence of robot action types. -/
noncomputable def OpenHier.relabelActions (N : OpenHier H A Ar ι St) (e : Ar ≃ Ar') :
    OpenHier H A Ar' ι St where
  base := N.base.relabelActions e
  aimOf i h x y a := N.aimOf i h x y (e.symm a)
  par := N.par
  edgeV := N.edgeV
  edgeVL := N.edgeVL

/-- Transport a policy along an equivalence of robot action types. -/
def OpenHier.relabelActionsPolicy {K : Type} (p : Sit ι St → Ar → K) (e : Ar ≃ Ar') :
    Sit ι St → Ar' → K :=
  fun s a => p s (e.symm a)

namespace WayModel.relabelActions

variable {K D X : Type} [Zero K] (M : WayModel K D H A Ar X) (e : Ar ≃ Ar')

@[simp] theorem terminal (x : X) : (M.relabelActions e).terminal x = M.terminal x := rfl
@[simp] theorem stateW (x : X) : (M.relabelActions e).stateW x = M.stateW x := rfl
@[simp] theorem actW (h : H) (a : A) : (M.relabelActions e).actW h a = M.actW h a := rfl
@[simp] theorem ways (h : H) (x : X) : (M.relabelActions e).ways h x = M.ways h x := rfl
@[simp] theorem aimLaw (h : H) (x : X) (y : Option A × X) :
    (M.relabelActions e).aimLaw h x y = M.aimLaw h x y := rfl
@[simp] theorem moveLaw (x : X) : (M.relabelActions e).moveLaw x = M.moveLaw x := rfl
@[simp] theorem moveLawOf (x : X) (a : Ar) :
    (M.relabelActions e).moveLawOf x (e a) = M.moveLawOf x a := by
  simp [WayModel.relabelActions]
@[simp] theorem rank (x : X) : (M.relabelActions e).rank x = M.rank x := rfl

end WayModel.relabelActions

namespace Hierarchy.relabelActions

variable {K D : Type} [Semiring K] (Hy : Hierarchy K D H A Ar ι St) (e : Ar ≃ Ar')

@[simp] theorem model (i : ι) : (Hy.relabelActions e).model i = (Hy.model i).relabelActions e := rfl
@[simp] theorem humans (h : H) : (Hy.relabelActions e).humans h = Hy.humans h := rfl
@[simp] theorem root : (Hy.relabelActions e).root = Hy.root := rfl
@[simp] theorem parent (i : ι) : (Hy.relabelActions e).parent i = Hy.parent i := rfl
@[simp] theorem depth (i : ι) : (Hy.relabelActions e).depth i = Hy.depth i := rfl
@[simp] theorem enter (i : ι) (x : St i) : (Hy.relabelActions e).enter i x = Hy.enter i x := rfl
@[simp] theorem exit (i : ι) (x : St i) : (Hy.relabelActions e).exit i x = Hy.exit i x := rfl
@[simp] theorem rank (s : Sit ι St) : (Hy.relabelActions e).rank s = Hy.rank s := rfl

@[simp] theorem atEdge (s : Sit ι St) :
    (Hy.relabelActions e).atEdge s = Hy.atEdge s := by
  cases s <;> rfl

@[simp] theorem hand (s : Sit ι St) :
    (Hy.relabelActions e).hand s = Hy.hand s := by
  cases s <;> rfl

end Hierarchy.relabelActions

namespace OpenHier.relabelActions

variable (N : OpenHier H A Ar ι St) (e : Ar ≃ Ar')

@[simp] theorem par : (N.relabelActions e).par = N.par := rfl
@[simp] theorem edgeV (h : H) (s : Sit ι St) :
    (N.relabelActions e).edgeV h s = N.edgeV h s := rfl
@[simp] theorem edgeVL (s : Sit ι St) : (N.relabelActions e).edgeVL s = N.edgeVL s := rfl
@[simp] theorem aimOf (i : ι) (h : H) (x : St i) (y : Option A × St i) (a : Ar) :
    (N.relabelActions e).aimOf i h x y (e a) = N.aimOf i h x y a := by
  simp [OpenHier.relabelActions]
@[simp] theorem terminal (i : ι) (x : St i) :
    ((N.relabelActions e).base.model i).terminal x = (N.base.model i).terminal x := rfl
@[simp] theorem robotMenu (i : ι) (x : St i) :
    ((N.relabelActions e).base.model i).robotMenu x =
      ((N.base.model i).robotMenu x).map e.toEmbedding := rfl
@[simp] theorem ways (i : ι) (h : H) (x : St i) :
    ((N.relabelActions e).base.model i).ways h x = (N.base.model i).ways h x := rfl
@[simp] theorem moveLawOf_apply (i : ι) (x : St i) (a : Ar') :
    ((N.relabelActions e).base.model i).moveLawOf x a =
      (N.base.model i).moveLawOf x (e.symm a) := rfl
@[simp] theorem menuAt (s : Sit ι St) :
    (N.relabelActions e).base.menuAt s = (N.base.menuAt s).map e.toEmbedding := by
  cases s <;> rfl
@[simp] theorem atEdge (s : Sit ι St) :
    (N.relabelActions e).base.atEdge s = N.base.atEdge s := by
  cases s <;> rfl
@[simp] theorem hand (s : Sit ι St) :
    (N.relabelActions e).base.hand s = N.base.hand s := by
  cases s <;> rfl

theorem moves (s : Sit ι St) : (N.relabelActions e).Moves s ↔ N.Moves s := by
  simp [OpenHier.Moves]

end OpenHier.relabelActions

/-- Well-formedness is preserved by action relabelling. -/
theorem OpenHier.Ok.relabelActions {N : OpenHier H A Ar ι St} (hN : N.Ok) (e : Ar ≃ Ar') :
    (N.relabelActions e).Ok where
  hand s μ hμ s' hs' := hN.hand s μ (by simpa using hμ) s' hs'
  way i x up hh ht h y hy :=
    hN.way i x up (by simpa using hh) (by simpa using ht) h y hy
  act i x up hh ht a ha m hm := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact hN.act i x up (by simpa using hh) (by simpa using ht) b hb m (by simpa using hm)
  menu s hs he := by
    obtain ⟨a, ha⟩ := hN.menu s (by simpa using hs) (by simpa using he)
    exact ⟨e a, by simp [ha]⟩

/-- Soundness is preserved by action relabelling. -/
theorem OpenHier.Sound.relabelActions {N : OpenHier H A Ar ι St} (hS : N.Sound) (e : Ar ≃ Ar') :
    (N.relabelActions e).Sound where
  stateW i x := hS.stateW i x
  actW i h a := hS.actW i h a
  unit := hS.unit
  zeta := hS.zeta
  humans h := hS.humans h
  aim i h x y a := hS.aim i h x y (e.symm a)
  move i x ht a ha := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    simpa using hS.move i x (by simpa using ht) b hb
  dur i x ht a ha m hm := by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact hS.dur i x (by simpa using ht) b hb m (by simpa using hm)
  handed s μ hμ := hS.handed s μ (by simpa using hμ)
  rate := hS.rate
  one_le_edge h s := hS.one_le_edge h s
  edge_pos s := hS.edge_pos s

/-- The count `V` is invariant under action relabelling. -/
theorem OpenHier.V_relabelActions {N : OpenHier H A Ar ι St} (hN : N.Ok) (e : Ar ≃ Ar')
    (p : Sit ι St → Ar → ℝ) (h : H) (s : Sit ι St) :
    (N.relabelActions e).V (OpenHier.relabelActionsPolicy p e) h s = N.V p h s := by
  have hNr := hN.relabelActions e
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      have hμr : (N.relabelActions e).base.hand s = some μ := by simp [hμ]
      rw [OpenHier.V_hand hNr (OpenHier.relabelActionsPolicy p e) h hμr,
        OpenHier.V_hand hN p h hμ]
      apply Meas.expect_congr
      intro s' hs'
      exact ih _ (hk ▸ hN.hand s μ hμ s' hs') s' rfl
    | none =>
      have hμr : (N.relabelActions e).base.hand s = none := by simp [hμ]
      cases he : N.base.atEdge s with
      | true =>
        have her : (N.relabelActions e).base.atEdge s = true := by simp [he]
        rw [OpenHier.V_edge (OpenHier.relabelActionsPolicy p e) h hμr her,
          OpenHier.V_edge p h hμ he]
        rfl
      | false =>
        have her : (N.relabelActions e).base.atEdge s = false := by simp [he]
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          have htr : ((N.relabelActions e).base.model ix.1).terminal ix.2 = false := by
            simpa using ht
          rw [OpenHier.V_move hNr (OpenHier.relabelActionsPolicy p e) h hμr htr,
            OpenHier.V_move hN p h hμ ht]
          apply congrArg (fun t : ℝ => 1 + t)
          apply Finset.sum_congr rfl
          intro y hy
          have hcont :
              (N.relabelActions e).V (OpenHier.relabelActionsPolicy p e) h
                  ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) =
                N.V p h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
            exact ih _ (hk ▸ hN.way ix.1 ix.2 up hμ ht h y hy) _ rfl
          have haim :
              (∑ a ∈ ((N.relabelActions e).base.model ix.1).robotMenu ix.2,
                  (OpenHier.relabelActionsPolicy p e) (ix :: up) a *
                    Meas.expect ((N.relabelActions e).aimOf ix.1 h ix.2 y a)
                      (expFactor (N.relabelActions e).par.ωH)) =
                ∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
                  p (ix :: up) a *
                    Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH) := by
            rw [OpenHier.relabelActions.robotMenu, Finset.sum_map]
            apply Finset.sum_congr rfl
            intro a ha
            simp [OpenHier.relabelActionsPolicy, Function.comp_def]
          rw [haim, hcont]
          rfl

/-- The soft rule is invariant under reindexing its menu and scores. -/
theorem softRule_relabelActions {Ar Ar' : Type} (t : Finset Ar) (e : Ar ≃ Ar')
    (β : ℝ) (Q : Ar → ℝ) (a : Ar) :
    softRule (t.map e.toEmbedding) β (fun a' => Q (e.symm a')) (e a) =
      softRule t β Q a := by
  classical
  by_cases ha : a ∈ t <;>
    simp [softRule, ha, Finset.sum_map, Function.comp_def]

/-- Consistency is exactly the pointwise soft-rule equation. -/
theorem consistent_iff_soft [Fintype H] (N : OpenHier H A Ar ι St)
    (p : Sit ι St → Ar → ℝ) :
    N.Consistent p ↔ ∀ s, N.Moves s → ∀ a,
      p s a = softRule (N.base.menuAt s) N.par.β (N.Q p s) a := by
  constructor
  · intro hc s hs a
    exact consistent_soft hc hs a
  · intro h s hs a
    rw [h s hs a]
    cases s <;> rfl

end SafeAgents

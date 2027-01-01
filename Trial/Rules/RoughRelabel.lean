import Trial.Rules.RoughRule

/-!
# Relabelling the robot's action type

This file develops the exact, cross-type notion of menu agreement.  A hierarchy can be
transported along an equivalence of robot action types; all metric quantities and the hypotheses
of `Rough.Near` are invariant.  Thus a difference of action names alone is not a model error.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

variable {H A Ar Ar' ι : Type} {St : ι → Type}

open Classical in
/-- Transport a way model along an equivalence of robot action types. -/
noncomputable def WayModel.relabel {K D X : Type} [Zero K]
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

open Classical in
/-- Transport a hierarchy along an equivalence of robot action types. -/
noncomputable def Hierarchy.relabel {K D : Type} [Zero K]
    (Hy : Hierarchy K D H A Ar ι St) (e : Ar ≃ Ar') : Hierarchy K D H A Ar' ι St where
  model i := (Hy.model i).relabel e
  humans := Hy.humans
  root := Hy.root
  parent := Hy.parent
  depth := Hy.depth
  enter := Hy.enter
  exit := Hy.exit
  rank := Hy.rank

/-- Transport an open hierarchy along an equivalence of robot action types. -/
noncomputable def OpenHier.relabel (N : OpenHier H A Ar ι St) (e : Ar ≃ Ar') :
    OpenHier H A Ar' ι St where
  base := N.base.relabel e
  aimOf i h x y a := N.aimOf i h x y (e.symm a)
  par := N.par
  edgeV := N.edgeV
  edgeVL := N.edgeVL

/-- Transport a policy along an equivalence of robot action types. -/
def OpenHier.relabelPolicy {K : Type} (p : Sit ι St → Ar → K) (e : Ar ≃ Ar') :
    Sit ι St → Ar' → K :=
  fun s a => p s (e.symm a)

namespace WayModel.relabel

variable {K D X : Type} [Zero K] (M : WayModel K D H A Ar X) (e : Ar ≃ Ar')

@[simp] theorem terminal (x : X) : (M.relabel e).terminal x = M.terminal x := rfl
@[simp] theorem stateW (x : X) : (M.relabel e).stateW x = M.stateW x := rfl
@[simp] theorem actW (h : H) (a : A) : (M.relabel e).actW h a = M.actW h a := rfl
@[simp] theorem ways (h : H) (x : X) : (M.relabel e).ways h x = M.ways h x := rfl
@[simp] theorem aimLaw (h : H) (x : X) (y : Option A × X) :
    (M.relabel e).aimLaw h x y = M.aimLaw h x y := rfl
@[simp] theorem moveLaw (x : X) : (M.relabel e).moveLaw x = M.moveLaw x := rfl
@[simp] theorem moveLawOf (x : X) (a : Ar) :
    (M.relabel e).moveLawOf x (e a) = M.moveLawOf x a := by simp [WayModel.relabel]
@[simp] theorem rank (x : X) : (M.relabel e).rank x = M.rank x := rfl

end WayModel.relabel

namespace Hierarchy.relabel

variable {K D : Type} [Semiring K] (Hy : Hierarchy K D H A Ar ι St) (e : Ar ≃ Ar')

@[simp] theorem model (i : ι) : (Hy.relabel e).model i = (Hy.model i).relabel e := rfl
@[simp] theorem humans (h : H) : (Hy.relabel e).humans h = Hy.humans h := rfl
@[simp] theorem root : (Hy.relabel e).root = Hy.root := rfl
@[simp] theorem parent (i : ι) : (Hy.relabel e).parent i = Hy.parent i := rfl
@[simp] theorem depth (i : ι) : (Hy.relabel e).depth i = Hy.depth i := rfl
@[simp] theorem enter (i : ι) (x : St i) : (Hy.relabel e).enter i x = Hy.enter i x := rfl
@[simp] theorem exit (i : ι) (x : St i) : (Hy.relabel e).exit i x = Hy.exit i x := rfl
@[simp] theorem rank (s : Sit ι St) : (Hy.relabel e).rank s = Hy.rank s := rfl

@[simp] theorem atEdge (s : Sit ι St) : (Hy.relabel e).atEdge s = Hy.atEdge s := by
  cases s <;> rfl

@[simp] theorem hand (s : Sit ι St) : (Hy.relabel e).hand s = Hy.hand s := by
  cases s <;> rfl

end Hierarchy.relabel

namespace OpenHier.relabel

variable (N : OpenHier H A Ar ι St) (e : Ar ≃ Ar')

@[simp] theorem par : (N.relabel e).par = N.par := rfl
@[simp] theorem edgeV (h : H) (s : Sit ι St) : (N.relabel e).edgeV h s = N.edgeV h s := rfl
@[simp] theorem edgeVL (s : Sit ι St) : (N.relabel e).edgeVL s = N.edgeVL s := rfl
@[simp] theorem aimOf (i : ι) (h : H) (x : St i) (y : Option A × St i) (a : Ar) :
    (N.relabel e).aimOf i h x y (e a) = N.aimOf i h x y a := by
  simp [OpenHier.relabel]

@[simp] theorem menuAt (s : Sit ι St) :
    (N.relabel e).base.menuAt s = (N.base.menuAt s).map e.toEmbedding := by
  cases s <;> rfl

@[simp] theorem atEdge (s : Sit ι St) : (N.relabel e).base.atEdge s = N.base.atEdge s :=
  Hierarchy.relabel.atEdge N.base e s

@[simp] theorem hand (s : Sit ι St) : (N.relabel e).base.hand s = N.base.hand s :=
  Hierarchy.relabel.hand N.base e s

theorem moves (s : Sit ι St) : (N.relabel e).Moves s ↔ N.Moves s := by
  simp [OpenHier.Moves]

end OpenHier.relabel

end SafeAgents

namespace SafeAgents

namespace Hierarchy.relabel

variable {K D H A Ar Ar' ι : Type} {St : ι → Type} [Semiring K]
  (Hy : Hierarchy K D H A Ar ι St) (e : Ar ≃ Ar')

@[simp] theorem settle (s : Sit ι St) : (Hy.relabel e).settle s = Hy.settle s := by
  rfl

end Hierarchy.relabel

namespace Hierarchy.relabel

variable {K D H A Ar Ar' ι : Type} {St : ι → Type} [Field K]
  (Hy : Hierarchy K D H A Ar ι St) (e : Ar ≃ Ar')

@[simp] theorem count (term : K → K → K) (p₀ : K) (disc : D → K)
    (Vbar : H → Sit ι St → K) (h : H) (s : Sit ι St) :
    (Hy.relabel e).count term p₀ disc Vbar h s = Hy.count term p₀ disc Vbar h s := by
  rfl

@[simp] theorem lowCount (low : Sit ι St → K) (tw discR : D → K)
    (VLbar : Sit ι St → K) (s : Sit ι St) :
    (Hy.relabel e).lowCount low tw discR VLbar s = Hy.lowCount low tw discR VLbar s := by
  rfl

@[simp] theorem afterLow (v : Sit ι St → K) (a : Ar) (s : Sit ι St) :
    (Hy.relabel e).afterLow v (e a) s = Hy.afterLow v a s := by
  cases s <;> simp [Hierarchy.afterLow]

end Hierarchy.relabel

end SafeAgents

namespace SafeAgents

namespace Hierarchy.relabel

variable {H A Ar Ar' ι : Type} {St : ι → Type}
  (Hy : Hierarchy ℝ ℝ H A Ar ι St) (e : Ar ≃ Ar') (m : MetricPar)

@[simp] theorem metricV (Vbar : H → Sit ι St → ℝ) (h : H) (s : Sit ι St) :
    (Hy.relabel e).metricV m Vbar h s = Hy.metricV m Vbar h s := by
  rfl

@[simp] theorem metricP [Fintype H] (Vbar : H → Sit ι St → ℝ) (s : Sit ι St) :
    (Hy.relabel e).metricP m Vbar s = Hy.metricP m Vbar s := by
  rfl

@[simp] theorem metricVL [Fintype H] (Vbar : H → Sit ι St → ℝ)
    (VLbar : Sit ι St → ℝ) (s : Sit ι St) :
    (Hy.relabel e).metricVL m Vbar VLbar s = Hy.metricVL m Vbar VLbar s := by
  rfl

@[simp] theorem metricL [Fintype H] (Vbar : H → Sit ι St → ℝ)
    (VLbar : Sit ι St → ℝ) (s : Sit ι St) :
    (Hy.relabel e).metricL m Vbar VLbar s = Hy.metricL m Vbar VLbar s := by
  rfl

@[simp] theorem metricQ [Fintype H] (Vbar : H → Sit ι St → ℝ)
    (VLbar : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) :
    (Hy.relabel e).metricQ m Vbar VLbar s (e a) = Hy.metricQ m Vbar VLbar s a := by
  have hVL : (Hy.relabel e).metricVL m Vbar VLbar = Hy.metricVL m Vbar VLbar :=
    funext fun s => by simp
  simp [Hierarchy.metricQ, hVL]

end Hierarchy.relabel

end SafeAgents

namespace SafeAgents

open Classical in
/-- The soft rule is invariant under an equivalence of action types. -/
theorem softRule_relabel {Ar Ar' : Type} (t : Finset Ar) (e : Ar ≃ Ar')
    (β : ℝ) (Q : Ar → ℝ) (a : Ar) :
    softRule (t.map e.toEmbedding) β (fun a' => Q (e.symm a')) (e a) =
      softRule t β Q a := by
  classical
  simp [softRule, Finset.sum_map]

namespace Hierarchy.relabel

variable {H A Ar Ar' ι : Type} {St : ι → Type}
  (Hy : Hierarchy ℝ ℝ H A Ar ι St) (e : Ar ≃ Ar') (m : MetricPar)

@[simp] theorem menuAt (s : Sit ι St) :
    (Hy.relabel e).menuAt s = (Hy.menuAt s).map e.toEmbedding := by
  cases s <;> rfl

@[simp] theorem metricPi [Fintype H] (Vbar : H → Sit ι St → ℝ)
    (VLbar : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) :
    (Hy.relabel e).metricPi m Vbar VLbar s (e a) = Hy.metricPi m Vbar VLbar s a := by
  have hQ : ∀ a' : Ar', (Hy.relabel e).metricQ m Vbar VLbar s a' =
      Hy.metricQ m Vbar VLbar s (e.symm a') := by
    intro a'
    have h := metricQ Hy e m Vbar VLbar s (e.symm a')
    simpa using h
  simp only [Hierarchy.metricPi, menuAt, hQ]
  exact softRule_relabel (Hy.menuAt s) e m.β (Hy.metricQ m Vbar VLbar s) a

@[simp] theorem metricPi_symm [Fintype H] (Vbar : H → Sit ι St → ℝ)
    (VLbar : Sit ι St → ℝ) (s : Sit ι St) (a' : Ar') :
    (Hy.relabel e).metricPi m Vbar VLbar s a' = Hy.metricPi m Vbar VLbar s (e.symm a') := by
  have h := metricPi Hy e m Vbar VLbar s (e.symm a')
  simpa using h

end Hierarchy.relabel

end SafeAgents

namespace SafeAgents

namespace OpenHier.relabel

variable {H A Ar Ar' ι : Type} {St : ι → Type}
  (N : OpenHier H A Ar ι St) (e : Ar ≃ Ar') (p : Sit ι St → Ar → ℝ)

/-- Putting a policy into a hierarchy commutes with relabelling its actions. -/
theorem under_relabelPolicy :
    (N.relabel e).base.under (N.relabel e).aimOf (OpenHier.relabelPolicy p e) =
      (N.base.under N.aimOf p).relabel e := by
  classical
  simp [Hierarchy.under, OpenHier.relabel, Hierarchy.relabel, WayModel.relabel,
    OpenHier.relabelPolicy, Finset.sum_map]

end OpenHier.relabel

end SafeAgents

namespace SafeAgents

namespace OpenHier.relabel

variable {H A Ar Ar' ι : Type} {St : ι → Type}
  (N : OpenHier H A Ar ι St) (e : Ar ≃ Ar') (p : Sit ι St → Ar → ℝ)

@[simp] theorem V (h : H) (s : Sit ι St) :
    (N.relabel e).V (OpenHier.relabelPolicy p e) h s = N.V p h s := by
  simp [OpenHier.V, OpenHier.under, under_relabelPolicy]

@[simp] theorem P [Fintype H] (s : Sit ι St) :
    (N.relabel e).P (OpenHier.relabelPolicy p e) s = N.P p s := by
  simp [OpenHier.P, OpenHier.under, under_relabelPolicy]

@[simp] theorem VL [Fintype H] (s : Sit ι St) :
    (N.relabel e).VL (OpenHier.relabelPolicy p e) s = N.VL p s := by
  simp [OpenHier.VL, OpenHier.under, under_relabelPolicy]

@[simp] theorem L [Fintype H] (s : Sit ι St) :
    (N.relabel e).L (OpenHier.relabelPolicy p e) s = N.L p s := by
  simp [OpenHier.L, OpenHier.under, under_relabelPolicy]

@[simp] theorem Q [Fintype H] (s : Sit ι St) (a : Ar) :
    (N.relabel e).Q (OpenHier.relabelPolicy p e) s (e a) = N.Q p s a := by
  simp [OpenHier.Q, OpenHier.under, under_relabelPolicy]

end OpenHier.relabel

end SafeAgents

namespace SafeAgents

namespace OpenHier.relabel

variable {H A Ar Ar' ι : Type} {St : ι → Type}
  (N : OpenHier H A Ar ι St) (e : Ar ≃ Ar') (p : Sit ι St → Ar → ℝ)

@[simp] theorem relabel_symm : (N.relabel e).relabel e.symm = N := by
  classical
  simp [OpenHier.relabel, Hierarchy.relabel, WayModel.relabel, Finset.map_map]

@[simp] theorem relabelPolicy_symm :
    OpenHier.relabelPolicy (OpenHier.relabelPolicy p e) e.symm = p := by
  funext s a
  simp [OpenHier.relabelPolicy]

@[simp] theorem consistent [Fintype H] :
    (N.relabel e).Consistent (OpenHier.relabelPolicy p e) ↔ N.Consistent p := by
  unfold OpenHier.Consistent
  constructor
  · intro hc s hs a
    have h := hc s ((moves N e s).2 hs) (e a)
    simpa [OpenHier.relabelPolicy, OpenHier.under, under_relabelPolicy] using h
  · intro hc s hs a'
    have h := hc s ((moves N e s).1 hs) (e.symm a')
    change p s (e.symm a') = _
    rw [show (N.relabel e).under (OpenHier.relabelPolicy p e) =
      (N.under p).relabel e from under_relabelPolicy N e p]
    rw [Hierarchy.relabel.metricPi_symm]
    exact h

/-- A law on the original menus transports to a law on the relabelled menus. -/
theorem laws_relabel (hp : N.Laws p) : (N.relabel e).Laws (OpenHier.relabelPolicy p e) := by
  classical
  intro s hs
  have h := hp s ((moves N e s).1 hs)
  rw [menuAt]
  refine ⟨fun a => h.1 _, ?_, ?_⟩
  · intro a ha
    apply h.2.1 (e.symm a)
    intro ha'
    apply ha
    rw [Finset.mem_toList] at ha' ⊢
    exact Finset.mem_map.mpr ⟨e.symm a, ha', by simp⟩
  · have hsum : ∑ a ∈ N.base.menuAt s, p s a = 1 := by
      rw [← Finset.sum_map_toList]
      exact h.2.2
    rw [Finset.sum_map_toList]
    simpa [Finset.sum_map, OpenHier.relabelPolicy] using hsum

end OpenHier.relabel

end SafeAgents


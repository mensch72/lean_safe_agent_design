import Trial.Rules.RoughMenuMismatch

/-!
# Scaling edge values when the robot menus differ

`Scale N f` multiplies only the edge values `edgeVL` by the nonnegative function `f`.
It leaves the hierarchy, the menus, the metric parameters, and `edgeV` unchanged.  Common
scaling preserves `NearOtherActions` with exactly the same error parameters.  At an edge,
`VL` scales by the same factor and `L` changes by the corresponding logarithmic term.

The explicit hierarchies in `RoughMenuMismatch` show why this does not give a bound on
the difference of levels away from the edge: their start menus are disjoint, so the same
scaled edge value is reached in one hierarchy but not in the other.
-/

namespace SafeAgents
namespace Rough

open Hierarchy Constrained Finset

variable {H A Ar ι : Type} {St : ι → Type}

/-- Multiply only the long-term edge values of a hierarchy pointwise by `f`. -/
noncomputable def Scale (N : OpenHier H A Ar ι St) (f : Sit ι St → ℝ) :
    OpenHier H A Ar ι St where
  base := N.base
  aimOf := N.aimOf
  par := N.par
  edgeV := N.edgeV
  edgeVL := fun s => f s * N.edgeVL s

@[simp] theorem Scale_base (N : OpenHier H A Ar ι St) (f : Sit ι St → ℝ) :
    (Scale N f).base = N.base := rfl

@[simp] theorem Scale_par (N : OpenHier H A Ar ι St) (f : Sit ι St → ℝ) :
    (Scale N f).par = N.par := rfl

@[simp] theorem Scale_edgeV (N : OpenHier H A Ar ι St) (f : Sit ι St → ℝ) :
    (Scale N f).edgeV = N.edgeV := rfl

@[simp] theorem Scale_edgeVL (N : OpenHier H A Ar ι St) (f : Sit ι St → ℝ) (s : Sit ι St) :
    (Scale N f).edgeVL s = f s * N.edgeVL s := rfl

/-- Scaling edge values does not change the lawfulness conditions. -/
theorem Scale_ok {N : OpenHier H A Ar ι St} (hN : N.Ok) (f : Sit ι St → ℝ) :
    (Scale N f).Ok where
  hand := hN.hand
  way := hN.way
  act := hN.act
  menu := hN.menu

/-- Positive scaling preserves soundness; positivity of the factor is exactly what is
needed for the `edge_pos` clause. -/
theorem Scale_sound {N : OpenHier H A Ar ι St} (hS : N.Sound) {f : Sit ι St → ℝ}
    (hf : ∀ s, 0 < f s) : (Scale N f).Sound where
  stateW := hS.stateW
  actW := hS.actW
  unit := hS.unit
  zeta := hS.zeta
  humans := hS.humans
  aim := hS.aim
  move := hS.move
  dur := hS.dur
  handed := hS.handed
  rate := hS.rate
  one_le_edge := hS.one_le_edge
  edge_pos s := mul_pos (hf s) (hS.edge_pos s)

variable {N N' : OpenHier H A Ar ι St} {ε ε₀ : ℝ}

/-- A common pointwise factor leaves every `Upto` comparison of edge values unchanged. -/
theorem NearOtherActions.scale (h : NearOtherActions N N' ε ε₀) {f : Sit ι St → ℝ}
    (hf : ∀ s, 0 ≤ f s) : NearOtherActions (Scale N f) (Scale N' f) ε ε₀ where
  par := h.par
  humans := h.humans
  hand_none := h.hand_none
  hand_law := h.hand_law
  terminal := h.terminal
  ways := h.ways
  volume := h.volume
  aim := h.aim
  move := h.move
  land := h.land
  edgeV := h.edgeV
  edgeVL s := (h.edgeVL s).const_mul (hf s)

/-- At an edge, scaling `edgeVL` scales `VL` by exactly the same factor. -/
theorem VL_scale_edge [Fintype H] {N : OpenHier H A Ar ι St} (f : Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) {s : Sit ι St} (hs : N.base.hand s = none)
    (he : N.base.atEdge s = true) :
    (Scale N f).VL p s = f s * N.VL p s := by
  rw [OpenHier.VL_edge (N := Scale N f) p (by simpa using hs) (by simpa using he),
    OpenHier.VL_edge (N := N) p hs he]
  rfl

/-- The logarithmic change in `L` caused by multiplying a positive edge value by `c`. -/
theorem L_scale_edge [Fintype H] {N : OpenHier H A Ar ι St} {c : ℝ} (hc : 0 < c)
    (p : Sit ι St → Ar → ℝ) {s : Sit ι St} (hs : N.base.hand s = none)
    (he : N.base.atEdge s = true) (hN : 0 < N.edgeVL s) :
    (Scale N (fun _ => c)).L p s = N.L p s - 1 / N.par.η * Real.logb 2 c := by
  rw [L_eq, L_eq, VL_scale_edge (fun _ => c) p hs he, OpenHier.VL_edge p hs he]
  simp only [Scale_par]
  unfold levelL
  rw [Real.logb_mul hc.ne' hN.ne']
  ring

end Rough
end SafeAgents


/-! ## The explicit disjoint-menu family -/

namespace SafeAgents.RoughMenu

open Hierarchy Constrained Finset
open SafeAgents.Rough

/-- The two explicit hierarchies have all non-menu comparison data equal, with zero error.
At the start their menus are disjoint, so the shared-action move and land clauses are vacuous;
at the other states the terminal clause makes those conditions vacuous as well. -/
theorem nearOtherActions_model_world (c : ℝ) :
    NearOtherActions (model c) (world c) 0 0 where
  par := rfl
  humans := rfl
  hand_none _ := Iff.rfl
  hand_law s μ μ' hμ hμ' := by
    have h : μ = μ' := Option.some.inj (hμ.symm.trans hμ')
    subst μ'
    simp [LawUpto, Upto]
  terminal _ _ := rfl
  ways _ _ _ := rfl
  volume _ _ _ := rfl
  aim _ _ _ _ _ := by simp [Upto, model, world, menuHier]
  move i x ht a ha ha' := by
    cases i
    cases x with
    | start => cases a <;> simp [model, world, menuHier, modelMenu, worldMenu] at ha ha'
    | bad => simp [model, menuHier, terminal] at ht
    | good => simp [model, menuHier, terminal] at ht
  land i x ht a ha ha' := by
    cases i
    cases x with
    | start => cases a <;> simp [model, world, menuHier, modelMenu, worldMenu] at ha ha'
    | bad => simp [model, menuHier, terminal] at ht
    | good => simp [model, menuHier, terminal] at ht
  edgeV _ _ := by simp [Upto, model, world, menuHier]
  edgeVL _ := by simp [Upto, model, world, menuHier]

/-- The start menus are genuinely different. -/
theorem menuMismatch_model_world (c : ℝ) : MenuMismatch (model c) (world c) := by
  refine ⟨(), .start, ?_⟩
  simp [model, world, menuHier, modelMenu, worldMenu]

/-- Thus the explicit pair is not `Near`, for any error parameters. -/
theorem not_near_model_world (c : ℝ) {ε ε₀ : ℝ} : ¬ Near (model c) (world c) ε ε₀ :=
  not_near_of_menuMismatch (menuMismatch_model_world c)

/-- The deterministic policy that always chooses `a`. -/
def purePolicy (a : Bool) : Situation → Bool → ℝ :=
  fun _ b => if b = a then 1 else 0

/-- A deterministic choice is a law on every menu containing that choice. -/
theorem purePolicy_mem_lawsOn {t : Finset Bool} {a : Bool} (ha : a ∈ t) :
    (fun b => if b = a then 1 else 0) ∈ lawsOn t.toList := by
  refine ⟨fun b => ?_, fun b hb => ite_eq_right ?_, ?_⟩
  · show (0 : ℝ) ≤ if b = a then 1 else 0
    split_ifs <;> norm_num
  · rintro rfl
    exact hb (Finset.mem_toList.2 ha)
  · rw [Finset.sum_map_toList, Finset.sum_ite_eq' t a, ite_eq_left ha]

/-- A deterministic choice available at `start` is lawful throughout `menuHier`:
only `start` is nonterminal. -/
theorem menuHier_laws_pure (c : ℝ) (menu : State → Finset Bool) {a : Bool}
    (ha : a ∈ menu .start) : (menuHier c menu).Laws (purePolicy a) := by
  intro s hs
  cases s with
  | nil => simp [OpenHier.Moves, Hierarchy.atEdge] at hs
  | cons ix up =>
    rcases ix with ⟨i, x⟩
    cases i
    cases x with
    | start =>
      change (fun b => if b = a then 1 else 0) ∈ lawsOn (menu .start).toList
      exact purePolicy_mem_lawsOn ha
    | bad => simp [OpenHier.Moves, Hierarchy.atEdge, menuHier, terminal] at hs
    | good => simp [OpenHier.Moves, Hierarchy.atEdge, menuHier, terminal] at hs

/-- The harmful deterministic policy is lawful for the model. -/
theorem model_laws_pure (c : ℝ) : (model c).Laws (purePolicy false) := by
  apply menuHier_laws_pure
  simp [modelMenu]

/-- The good deterministic policy is lawful for the world. -/
theorem world_laws_pure (c : ℝ) : (world c).Laws (purePolicy true) := by
  apply menuHier_laws_pure
  simp [worldMenu]

/-- There are no waypoint contributions, so the count at `start` is one. -/
theorem V_start (c : ℝ) (menu : State → Finset Bool) (p : Situation → Bool → ℝ)
    (hN : (menuHier c menu).Ok) (h : Unit) :
    (menuHier c menu).V p h (sit .start) = 1 := by
  change (menuHier c menu).V p h ((⟨(), State.start⟩ : Σ _ : Unit, State) :: []) = 1
  rw [OpenHier.V_move hN p h (sit_hand c menu .start)
    (by simp [menuHier, sit, terminal])]
  simp [menuHier]

/-- With one human of weight one and unit metric exponents, `P` at `start` is zero. -/
theorem P_start (c : ℝ) (menu : State → Finset Bool) (p : Situation → Bool → ℝ)
    (hN : (menuHier c menu).Ok) :
    (menuHier c menu).P p (sit .start) = 0 := by
  rw [OpenHier.P_eq]
  have hV : ∀ h : Unit, (menuHier c menu).V p h (sit .start) = 1 := fun h =>
    V_start c menu p hN h
  have hζ : (menuHier c menu).par.ζ = 1 := rfl
  have hξ : (menuHier c menu).par.ξ = 1 := rfl
  have hhum : (menuHier c menu).base.humans = fun _ : Unit => (1 : ℝ) := rfl
  rw [hζ, hξ, hhum]
  simp [levelP, levelI, hV]

/-- At a terminal singleton situation, `VL` is the supplied edge value. -/
theorem VL_terminal (c : ℝ) (menu : State → Finset Bool) (p : Situation → Bool → ℝ)
    (x : State) (hx : x ≠ .start) :
    (menuHier c menu).VL p (sit x) = edgeValue c (sit x) := by
  apply OpenHier.VL_edge p (sit_hand c menu x)
  cases x with
  | start => exact absurd rfl hx
  | bad => simp [Hierarchy.atEdge, menuHier, sit, terminal]
  | good => simp [Hierarchy.atEdge, menuHier, sit, terminal]

@[simp] theorem VL_bad (c : ℝ) (menu : State → Finset Bool) (p : Situation → Bool → ℝ) :
    (menuHier c menu).VL p (sit .bad) = c := by
  rw [VL_terminal c menu p .bad (by decide)]
  simp [edgeValue, sit]

@[simp] theorem VL_good (c : ℝ) (menu : State → Finset Bool) (p : Situation → Bool → ℝ) :
    (menuHier c menu).VL p (sit .good) = 1 := by
  rw [VL_terminal c menu p .good (by decide)]
  simp [edgeValue, sit]

end RoughMenu
end SafeAgents

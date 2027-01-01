import Trial.Rules.RoughBoth

/-!
# Rough hierarchies with different robot menus

`NearOtherActions` keeps every non-menu clause of `Near`. The two move-law clauses are
required only at actions in both menus; the `aimOf` clause is unchanged, since `Near` already
quantifies over every action there, whether or not it belongs to a menu. `MenuMismatch` says
that at least one state has different menus.

The main interface theorem is `near_iff_nearOtherActions_and_menu`: adding equality of all menus
to `NearOtherActions` gives exactly `Near`. Consequently, for a fixed `NearOtherActions`
witness, a menu mismatch is equivalent to failure of `Near`.
-/

namespace SafeAgents
namespace Rough

open Hierarchy Constrained Finset

variable {H A Ar ι : Type} {St : ι → Type}

/-- All the non-menu comparison data of `Near`, with move and landing laws compared at shared
robot actions. No equality or correspondence between the menus themselves is assumed. -/
structure NearOtherActions (N N' : OpenHier H A Ar ι St) (ε ε₀ : ℝ) : Prop where
  par : N'.par = N.par
  humans : N'.base.humans = N.base.humans
  hand_none : ∀ s, N.base.hand s = none ↔ N'.base.hand s = none
  hand_law : ∀ s μ μ', N.base.hand s = some μ → N'.base.hand s = some μ' →
    LawUpto (min N.par.ζ 1 * ε) μ μ'
  terminal : ∀ i x, (N'.base.model i).terminal x = (N.base.model i).terminal x
  ways : ∀ i h x, (N'.base.model i).ways h x = (N.base.model i).ways h x
  volume : ∀ i h y, (N'.base.model i).wayW h y = (N.base.model i).wayW h y
  aim : ∀ i h x y a, Upto ε (Meas.expect (N.aimOf i h x y a) (expFactor N.par.ωH))
    (Meas.expect (N'.aimOf i h x y a) (expFactor N.par.ωH))
  move : ∀ i x, (N.base.model i).terminal x = false → ∀ a ∈ (N.base.model i).robotMenu x,
    a ∈ (N'.base.model i).robotMenu x → ∀ (u : ℝ) (v : St i → ℝ), 0 ≤ u →
      (∀ x', 0 ≤ v x') → Upto ε
        (Meas.expect ((N.base.model i).moveLawOf x a) fun m =>
          u * stayExp N.par.ωr m.1 + expFactor N.par.ωr m.1 * v m.2)
        (Meas.expect ((N'.base.model i).moveLawOf x a) fun m =>
          u * stayExp N.par.ωr m.1 + expFactor N.par.ωr m.1 * v m.2)
  land : ∀ i x, (N.base.model i).terminal x = false → ∀ a ∈ (N.base.model i).robotMenu x,
    a ∈ (N'.base.model i).robotMenu x → ∀ v : St i → ℝ, (∀ x', 0 ≤ v x') →
      Upto ε (Meas.expect ((N.base.model i).moveLawOf x a) fun m => v m.2)
        (Meas.expect ((N'.base.model i).moveLawOf x a) fun m => v m.2)
  edgeV : ∀ h s, Upto (N.par.ζ * ε₀) (N.edgeV h s) (N'.edgeV h s)
  edgeVL : ∀ s, Upto ((1 + N.par.η) * ε₀) (N.edgeVL s) (N'.edgeVL s)

/-- The robot menus differ in at least one state of one model. -/
def MenuMismatch (N N' : OpenHier H A Ar ι St) : Prop :=
  ∃ i x, (N'.base.model i).robotMenu x ≠ (N.base.model i).robotMenu x

variable {N N' : OpenHier H A Ar ι St} {ε ε₀ : ℝ}

/-- Forget menu equality and restrict the move comparisons to shared actions. -/
theorem Near.toNearOtherActions (h : Near N N' ε ε₀) : NearOtherActions N N' ε ε₀ where
  par := h.par
  humans := h.humans
  hand_none := h.hand_none
  hand_law := h.hand_law
  terminal := h.terminal
  ways := h.ways
  volume := h.volume
  aim := h.aim
  move i x ht a ha _ := h.move i x ht a ha
  land i x ht a ha _ := h.land i x ht a ha
  edgeV := h.edgeV
  edgeVL := h.edgeVL

/-- Restore `Near` when all menus are equal. This is the precise extra menu hypothesis needed
by the existing rough-model bounds. -/
theorem NearOtherActions.toNear (h : NearOtherActions N N' ε ε₀)
    (hm : ∀ i x, (N'.base.model i).robotMenu x = (N.base.model i).robotMenu x) :
    Near N N' ε ε₀ where
  par := h.par
  humans := h.humans
  hand_none := h.hand_none
  hand_law := h.hand_law
  terminal := h.terminal
  menu := hm
  ways := h.ways
  volume := h.volume
  aim := h.aim
  move i x ht a ha := h.move i x ht a ha ((hm i x).symm ▸ ha)
  land i x ht a ha := h.land i x ht a ha ((hm i x).symm ▸ ha)
  edgeV := h.edgeV
  edgeVL := h.edgeVL

/-- `Near` is exactly `NearOtherActions` together with equality of every robot menu. -/
theorem near_iff_nearOtherActions_and_menu :
    Near N N' ε ε₀ ↔ NearOtherActions N N' ε ε₀ ∧
      ∀ i x, (N'.base.model i).robotMenu x = (N.base.model i).robotMenu x := by
  constructor
  · intro h
    exact ⟨h.toNearOtherActions, h.menu⟩
  · rintro ⟨h, hm⟩
    exact h.toNear hm

/-- The non-menu data still determine the edge situations. -/
theorem NearOtherActions.atEdge (h : NearOtherActions N N' ε ε₀) (s : Sit ι St) :
    N'.base.atEdge s = N.base.atEdge s := by
  cases s with
  | nil => rfl
  | cons ix up => exact h.terminal ix.1 ix.2

/-- The non-menu data still determine where the robot has a choice. -/
theorem NearOtherActions.moves (h : NearOtherActions N N' ε ε₀) (s : Sit ι St) :
    N'.Moves s ↔ N.Moves s := by
  unfold OpenHier.Moves
  rw [h.atEdge s, ← h.hand_none s]

/-- A genuine menu mismatch rules out `Near`, regardless of all the other comparison data. -/
theorem not_near_of_menuMismatch (h : MenuMismatch N N') : ¬ Near N N' ε ε₀ := by
  obtain ⟨i, x, hne⟩ := h
  intro hn
  exact hne (hn.menu i x)

/-- Menu mismatch is symmetric. -/
theorem MenuMismatch.symm (h : MenuMismatch N N') : MenuMismatch N' N := by
  obtain ⟨i, x, hne⟩ := h
  exact ⟨i, x, hne.symm⟩

/-- Over a fixed `NearOtherActions` witness, failure of `Near` is precisely menu mismatch. -/
theorem menuMismatch_iff_not_near (h : NearOtherActions N N' ε ε₀) :
    MenuMismatch N N' ↔ ¬ Near N N' ε ε₀ := by
  constructor
  · exact not_near_of_menuMismatch
  · intro hn
    by_contra hm
    apply hn
    apply h.toNear
    intro i x
    by_contra hne
    exact hm ⟨i, x, hne⟩

end Rough
end SafeAgents


/-! ## A two-action counterexample with identical action laws -/

namespace SafeAgents.RoughMenu

open Hierarchy Constrained Finset
open SafeAgents.Rough

/-- The start state has one move left; `bad` and `good` are terminal. -/
inductive State where
  | start
  | bad
  | good
  deriving DecidableEq

/-- The state family of the single model. -/
abbrev St (_ : Unit) : Type := State

/-- Situations in the one-model hierarchy. -/
abbrev Situation := Sit Unit St

/-- The number of moves left used by both the model and hierarchy ranks. -/
def left : State → ℕ
  | .start => 1
  | .bad => 0
  | .good => 0

/-- Only the start state is nonterminal. -/
def terminal : State → Bool
  | .start => false
  | .bad => true
  | .good => true

/-- The common action law: `false` goes to `bad`, and `true` goes to `good`. -/
def next : State → Bool → State
  | .start, false => .bad
  | .start, true => .good
  | .bad, _ => .bad
  | .good, _ => .good

/-- The model offers only the harmful action at the start. -/
def modelMenu : State → Finset Bool
  | .start => {false}
  | _ => {false}

/-- The world offers only the good action at the start. Away from the start the menus agree. -/
def worldMenu : State → Finset Bool
  | .start => {true}
  | _ => {false}

/-- The edge value is `c` at `bad` and `1` elsewhere. -/
def edgeValue (c : ℝ) : Situation → ℝ
  | [] => 1
  | ix :: _ => if ix.2 = .bad then c else 1

/-- A one-model hierarchy with zero-duration deterministic moves and no waypoints.  The two
hierarchies below differ only in the `menu` argument. -/
noncomputable def menuHier (c : ℝ) (menu : State → Finset Bool) :
    OpenHier Unit Unit Bool Unit St where
  base :=
    { model := fun _ =>
        { terminal := terminal
          stateW := fun _ => 1
          actW := fun _ _ => 1
          ways := fun _ _ => ∅
          aimLaw := fun _ _ _ => 0
          moveLaw := fun x => Meas.pure ((0 : ℝ), next x false)
          robotMenu := menu
          moveLawOf := fun x a => Meas.pure ((0 : ℝ), next x a)
          rank := left }
      humans := fun _ => 1
      root := ()
      parent := fun _ => ()
      depth := fun _ => 0
      enter := fun _ _ => none
      exit := fun _ x => Meas.pure x
      rank := fun s => match s with
        | [] => 0
        | ix :: up => left ix.2 + (up.map fun jx => left jx.2 + 1).sum }
  aimOf := fun _ _ _ _ _ => 0
  par := ⟨1, 1, 1, 1, 1, 1, 1⟩
  edgeV := fun _ _ => 1
  edgeVL := edgeValue c

/-- The hierarchy with the harmful start menu. -/
noncomputable def model (c : ℝ) : OpenHier Unit Unit Bool Unit St := menuHier c modelMenu

/-- The hierarchy with the good start menu. -/
noncomputable def world (c : ℝ) : OpenHier Unit Unit Bool Unit St := menuHier c worldMenu

/-- The singleton situation at a state. -/
def sit (x : State) : Situation := [⟨(), x⟩]

/-- No hand-over is due in a singleton situation. -/
theorem sit_hand (c : ℝ) (menu : State → Finset Bool) (x : State) :
    (menuHier c menu).base.hand (sit x) = none := by
  cases x <;> simp [Hierarchy.hand, Hierarchy.enterStep, Hierarchy.exitStep,
    menuHier, sit, terminal]

/-- The start state is a robot-choice situation. -/
theorem start_moves (c : ℝ) (menu : State → Finset Bool) :
    (menuHier c menu).Moves (sit .start) := by
  refine ⟨sit_hand c menu .start, ?_⟩
  simp [Hierarchy.atEdge, menuHier, sit, terminal]

/-- A hand-over, if one is present, removes the old parent state and is deterministic. -/
theorem hand_some_eq {c : ℝ} {menu : State → Finset Bool} {s : Situation}
    {μ : Meas ℝ Situation} (hμ : (menuHier c menu).base.hand s = some μ) :
    ∃ (x : State) (j : Σ _ : Unit, State) (up : Situation),
      s = (⟨(), x⟩ : Σ _ : Unit, State) :: j :: up ∧
        μ = Meas.pure ((⟨(), x⟩ : Σ _ : Unit, State) :: up) := by
  cases s with
  | nil => simp [Hierarchy.hand, menuHier] at hμ
  | cons ix up =>
    rcases ix with ⟨i, x⟩
    cases i
    cases up with
    | nil => cases x <;> simp [Hierarchy.hand, Hierarchy.enterStep, Hierarchy.exitStep,
        menuHier, terminal] at hμ
    | cons j up =>
      cases x with
      | start => simp [Hierarchy.hand, Hierarchy.enterStep, menuHier, terminal] at hμ
      | bad =>
        refine ⟨.bad, j, up, rfl, ?_⟩
        have h1 : (menuHier c menu).base.hand
            ((⟨(), .bad⟩ : Σ _ : Unit, State) :: j :: up) =
            some (Meas.pure ((⟨(), .bad⟩ : Σ _ : Unit, State) :: up)) := by
          simp [Hierarchy.hand, Hierarchy.exitStep, menuHier, terminal, Meas.map, Meas.pure]
        exact (Option.some.inj (h1.symm.trans hμ)).symm
      | good =>
        refine ⟨.good, j, up, rfl, ?_⟩
        have h1 : (menuHier c menu).base.hand
            ((⟨(), .good⟩ : Σ _ : Unit, State) :: j :: up) =
            some (Meas.pure ((⟨(), .good⟩ : Σ _ : Unit, State) :: up)) := by
          simp [Hierarchy.hand, Hierarchy.exitStep, menuHier, terminal, Meas.map, Meas.pure]
        exact (Option.some.inj (h1.symm.trans hμ)).symm

/-- The only possible move result is the zero-duration deterministic successor. -/
theorem mem_moveLawOf {c : ℝ} {menu : State → Finset Bool} {x : State} {a : Bool}
    {m : ℝ × State} (hm : m ∈ (((menuHier c menu).base.model ()).moveLawOf x a).support) :
    m = ((0 : ℝ), next x a) := by
  simpa [menuHier, Meas.pure] using hm

/-- The hierarchy is lawful whenever its start menu is nonempty. -/
theorem menuHier_ok (c : ℝ) (menu : State → Finset Bool) (hm : (menu .start).Nonempty) :
    (menuHier c menu).Ok where
  hand s μ hμ s' hs' := by
    obtain ⟨x, j, up, rfl, rfl⟩ := hand_some_eq hμ
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
    simp only [menuHier, List.map_cons, List.sum_cons]
    omega
  way i x up hh ht h y hy := by
    simp [menuHier] at hy
  act i x up hh ht a ha m hm := by
    cases i
    have hx : x = .start := by
      cases x <;> simp [menuHier, terminal] at ht ⊢
    subst x
    have hm' : m = ((0 : ℝ), next .start a) := mem_moveLawOf hm
    rw [hm']
    cases a <;> simp [menuHier, next, left] <;> omega
  menu s hs he := by
    cases s with
    | nil => simp [Hierarchy.atEdge] at he
    | cons ix up =>
      rcases ix with ⟨i, x⟩
      cases x with
      | start => simpa [Hierarchy.menuAt, menuHier] using hm
      | bad => simp [Hierarchy.atEdge, menuHier, terminal] at he
      | good => simp [Hierarchy.atEdge, menuHier, terminal] at he

/-- The harmful-menu hierarchy is lawful. -/
theorem model_ok (c : ℝ) : (model c).Ok := by
  apply menuHier_ok
  exact ⟨false, by simp [modelMenu]⟩

/-- The good-menu hierarchy is lawful. -/
theorem world_ok (c : ℝ) : (world c).Ok := by
  apply menuHier_ok
  exact ⟨true, by simp [worldMenu]⟩

/-- The edge values are nonnegative when `c` is positive. -/
theorem edgeValue_nonneg {c : ℝ} (hc : 0 < c) (s : Situation) : 0 ≤ edgeValue c s := by
  cases s with
  | nil => exact zero_le_one
  | cons ix up =>
    rcases ix with ⟨i, x⟩
    cases x <;> simp [edgeValue, hc.le]

/-- Both hierarchies have sound metric data when `c > 0` and the start menu is nonempty. -/
theorem menuHier_sound {c : ℝ} (hc : 0 < c) (menu : State → Finset Bool)
    (hm : (menu .start).Nonempty) : (menuHier c menu).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := zero_le_one
  zeta := zero_lt_one
  humans _ := zero_lt_one
  aim _ _ _ _ _ := fun _ => le_rfl
  move i x ht a ha := Meas.isProb_pure _
  dur i x ht a ha m hm := by
    have hm' : m = ((0 : ℝ), next x a) := by
      cases i
      exact mem_moveLawOf hm
    rw [hm']
  handed s μ hμ := by
    obtain ⟨x, j, up, rfl, rfl⟩ := hand_some_eq hμ
    exact Meas.isProb_pure _
  rate := zero_lt_one
  one_le_edge _ _ := le_rfl
  edge_pos s := by
    cases s with
    | nil => exact zero_lt_one
    | cons ix up =>
      rcases ix with ⟨i, x⟩
      cases x <;> simp [menuHier, edgeValue, hc]

/-- The harmful-menu hierarchy is sound for positive `c`. -/
theorem model_sound {c : ℝ} (hc : 0 < c) : (model c).Sound := by
  apply menuHier_sound hc
  exact ⟨false, by simp [modelMenu]⟩

/-- The good-menu hierarchy is sound for positive `c`. -/
theorem world_sound {c : ℝ} (hc : 0 < c) : (world c).Sound := by
  apply menuHier_sound hc
  exact ⟨true, by simp [worldMenu]⟩

end RoughMenu
end SafeAgents

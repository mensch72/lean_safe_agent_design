import Trial.Rules.RoughTeam

/-!
# Robots with different models need common tables of risks: an example

Two robots stack crates, one after the other. While `j` crates are on the pile, it falls in each
round with the chance `1 − e^(−ε j)`. The arrangement is to add no crate, and an additional crate is
worth `u` to the robot at turn. Each model is wrong by at most one crate: the robot at turn sees the
pile one crate higher than it is, and as high as it would be with another crate.

* `own_tables_fail`: Let each robot respect only the table of risks that it computes by its own
  model. By this table a further crate costs nothing, so for every strength of the limits the robot
  at turn adds one with the chance `e^u/(e^u + 1)`. The pile grows, and over `n` rounds the risks
  add up to something like `ε n²`. So the pile falls almost surely, although no model misplaces more
  than the chance `ε` in a round, or `n ε = D` in all rounds, and no robot sees a risk of more than
  `D`.
* `common_tables_help`: If both robots respect the tables of both, the pile falls at most with the
  chance `6 n ε`, plus the budgets divided by the strengths of the limits.
* `error_attained`: One robot without any choice, and a model in which nothing happens. In the world
  the harm happens with the chance `δ` in each step, and `1 − (1 − δ)^n` in `n` steps. So the error
  term in `Trial/Rules/RoughLimits.lean` cannot be improved.

`plain` makes a hierarchy with one model and without goals from the laws of its steps.
-/

namespace SafeAgents.Pile

open Hierarchy Constrained Finset OpenHier
open Constrained.TeamRule (together)
open HierProposal (meanAct)
open Team

/-! ### One model without goals -/

section Plain

variable {X Ar : Type}

/-- The states of the only model.

* `X`: the states

The result is a type. -/
abbrev One (X : Type) (_ : Unit) : Type := X

/-- **A hierarchy that is one model without goals**: at most `left x` steps follow the state `x`,
the actions `menu x` can be taken there, and `law x a` is the law of the next state. The only
waypoint is the state `dead`; nobody can reach it by aiming.

* `X`: the states (implicit)
* `Ar`: the robot's actions (implicit)
* `dead`: the state of the only waypoint
* `left`: how many steps can follow a state at most
* `menu`: what the robot can do in each state
* `law`: the law of the next state after each state and action

The result is the hierarchy. -/
noncomputable def plain (dead : X) (left : X → ℕ) (menu : X → Finset Ar) (law : X → Ar → Meas ℝ X) :
    OpenHier Unit Unit Ar Unit (One X) where
  base :=
    { model := fun _ =>
        { terminal := fun x => decide (left x = 0)
          stateW := fun _ => 1
          actW := fun _ _ => 1
          ways := fun _ _ => {(none, dead)}
          aimLaw := fun _ _ _ => 0
          moveLaw := fun _ => 0
          robotMenu := menu
          moveLawOf := fun x a => (law x a).map fun y => ((1 : ℝ), y)
          rank := left }
      humans := fun _ => 1
      root := ()
      parent := fun _ => ()
      depth := fun _ => 0
      enter := fun _ _ => none
      exit := fun _ x => Meas.pure x
      rank := fun s => match s with
        | [] => 0
        | ix :: up => left ix.2 + (up.map fun ix => left ix.2 + 1).sum }
  aimOf _ _ _ _ _ := 0
  par := ⟨1, 1, 1, 1, 1, 1, 1⟩
  edgeV _ _ := 1
  edgeVL _ := 1

/-- The situation with only the state `x`.

* `X`: the states (implicit)
* `x`: the state

The result is the situation. -/
def sit (x : X) : Sit Unit (One X) := [⟨(), x⟩]

variable {dead : X} {left : X → ℕ} {menu : X → Finset Ar} {law law' : X → Ar → Meas ℝ X}

/-- A model is left only at a state from which no step follows.

* `X`, `Ar`, `dead`, `left`, `menu`, `law`: as in `plain`
* `s`: the situation (implicit)
* `μ`, `h`: the law of the next situation, as a model is left here

The result is the state, the rest of the situation and what is known about them. -/
theorem plain_hand {s : Sit Unit (One X)} {μ : Meas ℝ (Sit Unit (One X))}
    (h : (plain dead left menu law).base.hand s = some μ) :
    ∃ (x : X) (j : Σ i, One X i) (up : Sit Unit (One X)), left x = 0 ∧
      s = (⟨(), x⟩ : Σ i, One X i) :: j :: up ∧
        μ = Meas.pure ((⟨(), x⟩ : Σ i, One X i) :: up) := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨_, x⟩ :: [] =>
    by_cases hx : left x = 0 <;>
      exact absurd h (by simp [hand, enterStep, exitStep, plain, hx])
  | ⟨_, x⟩ :: j :: up =>
    by_cases hx : left x = 0
    · refine ⟨x, j, up, hx, rfl, ?_⟩
      have h1 : (plain dead left menu law).base.hand ((⟨(), x⟩ : Σ i, One X i) :: j :: up) =
          some (Meas.pure ((⟨(), x⟩ : Σ i, One X i) :: up)) := by
        simp [hand, exitStep, plain, hx, Meas.map, Meas.pure]
      exact (Option.some.inj (h1.symm.trans h)).symm
    · exact absurd h (by simp [hand, enterStep, plain, hx])

/-- A choice is due only at a state from which a step follows.

* `X`, `Ar`, `dead`, `left`, `menu`, `law`: as in `plain`
* `s`: the situation (implicit)
* `h`: a choice is due

The result is the state, the rest of the situation and what is known about them. -/
theorem plain_moves {s : Sit Unit (One X)} (h : (plain dead left menu law).Moves s) :
    ∃ (x : X) (up : Sit Unit (One X)), left x ≠ 0 ∧ s = (⟨(), x⟩ : Σ i, One X i) :: up := by
  match s with
  | [] => exact absurd h.2 (by simp [atEdge])
  | ⟨_, x⟩ :: up =>
    refine ⟨x, up, fun hx => ?_, rfl⟩
    exact absurd h.2 (by simp [atEdge, plain, hx])

/-- With one state no model is entered or left.

* `X`, `Ar`, `dead`, `left`, `menu`, `law`: as in `plain`
* `x`: the state

The result is an equation. -/
theorem sit_hand (x : X) : (plain dead left menu law).base.hand (sit x) = none := by
  by_cases hx : left x = 0 <;> simp [hand, enterStep, exitStep, plain, sit, hx]

/-- With one state from which a step follows a choice is due.

* `X`, `Ar`, `dead`, `left`, `menu`, `law`: as in `plain`
* `x`: the state (implicit)
* `hx`: a step follows it

The result says that a choice is due. -/
theorem sit_moves {x : X} (hx : left x ≠ 0) : (plain dead left menu law).Moves (sit x) :=
  ⟨sit_hand x, by simp [atEdge, plain, sit, hx]⟩

/-- With one state from which no step follows the play is over.

* `X`, `Ar`, `dead`, `left`, `menu`, `law`: as in `plain`
* `x`: the state (implicit)
* `hx`: no step follows it

The result is an equation. -/
theorem sit_ended {x : X} (hx : left x = 0) : (plain dead left menu law).ended (sit x) = true :=
  ended_iff.2 ⟨sit_hand x, by simp [atEdge, plain, sit, hx]⟩

/-- The mean after an action, with one state.

* `X`, `Ar`, `dead`, `left`, `menu`, `law`: as in `plain`
* `f`: the number for each situation
* `x`: the state
* `a`: the action

The result is an equation. -/
theorem after_sit (f : Sit Unit (One X) → ℝ) (x : X) (a : Ar) :
    (plain dead left menu law).after f (sit x) a = Meas.expect (law x a) fun y => f (sit y) :=
  Meas.expect_map (fun y => ((1 : ℝ), y)) (law x a) fun m : ℝ × X => f (sit m.2)

/-- The hierarchy is lawful if each step leaves fewer steps and some action is always at hand.

* `X`, `Ar`, `dead`, `left`, `menu`, `law`: as in `plain`
* `hd`: no step follows it
* `hm`: where a step follows, some action is at hand
* `hl`: each step leaves fewer steps

The result says that the hierarchy is lawful. -/
theorem plain_ok (hd : left dead = 0) (hm : ∀ x, left x ≠ 0 → (menu x).Nonempty)
    (hl : ∀ x, left x ≠ 0 → ∀ a ∈ menu x, ∀ y ∈ (law x a).support, left y < left x) :
    (plain dead left menu law).Ok where
  hand s μ hμ s' hs' := by
    obtain ⟨x, j, up, hx, rfl, rfl⟩ := plain_hand hμ
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
    simp only [plain, List.map_cons, List.sum_cons]
    omega
  way i x up hh ht _ y hy := by
    obtain rfl := Finset.mem_singleton.1 hy
    have hx : left x ≠ 0 := by simpa [plain] using ht
    simp only [plain, hd]
    omega
  act i x up hh ht a ha m hm := by
    have hx : left x ≠ 0 := by simpa [plain] using ht
    classical
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
    have := hl x hx a ha y hy
    simp only [plain]
    omega
  menu s hs he := by
    obtain ⟨x, up, hx, rfl⟩ := plain_moves ⟨hs, he⟩
    exact hm x hx

/-- Its laws are laws of chances if those of the steps are.

* `X`, `Ar`, `dead`, `left`, `menu`, `law`: as in `plain`
* `hp`: the laws are laws of chances

The result says that its laws are laws of chances. -/
theorem plain_sound (hp : ∀ x, left x ≠ 0 → ∀ a ∈ menu x, Meas.IsProb (law x a)) :
    (plain dead left menu law).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := zero_le_one
  zeta := zero_lt_one
  humans _ := zero_lt_one
  aim _ _ _ _ _ := fun _ => le_rfl
  move i x ht a ha := (hp x (by simpa [plain] using ht) a ha).map _
  dur i x ht a ha m hm := by
    classical
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
    exact zero_le_one
  handed s μ hμ := by
    obtain ⟨x, j, up, hx, rfl, rfl⟩ := plain_hand hμ
    exact Meas.isProb_pure _
  rate := zero_lt_one
  one_le_edge _ _ := le_rfl
  edge_pos _ := zero_lt_one

/-- Two such hierarchies that differ in the laws only have the same frame.

* `X`, `Ar`, `dead`, `left`, `menu`, `law`: as in `plain`
* `law'`: two laws of the next state after each state and action (implicit)

The result says that the two have the same frame. -/
theorem plain_frame : SameFrame (plain dead left menu law) (plain dead left menu law') :=
  ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl⟩

/-- If one of two such hierarchies is right, the other one misplaces at most as much as its laws do.

* `X`: the states (implicit)
* `Ar`: the robot's actions (implicit)
* `dead`: the state of the only waypoint (implicit)
* `left`: how many steps can follow a state at most (implicit)
* `menu`: what the robot can do in each state (implicit)
* `law`, `law'`: two laws of the next state after each state and action (implicit)
* `δ`, `hδ`: the chance that is misplaced at most; not negative
* `h`: for each function with values between 0 and 1 the means under both laws differ by at most `δ`

The result says that the world is this near. -/
theorem plain_near {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ x, left x ≠ 0 → ∀ a ∈ menu x, ∀ f : X → ℝ,
      (∀ y, 0 ≤ f y ∧ f y ≤ 1) → |Meas.expect (law x a) f - Meas.expect (law' x a) f| ≤ δ) :
    (plain dead left menu law).asWorld.Near (plain dead left menu law') δ where
  hand past s μ hμ f _ := by
    have h1 : (plain dead left menu law).base.hand s = some μ := hμ
    rw [asWorld_hand past h1, sub_self, abs_zero]
    exact hδ
  move past s hs a ha f hf := by
    obtain ⟨x, up, hx, rfl⟩ := plain_moves hs
    rw [expect_asWorld]
    have h1 := h x hx a ha (fun y => f ((⟨(), y⟩ : Σ i, One X i) :: up)) fun y => hf _
    have h2 : ∀ l : X → Ar → Meas ℝ X, (plain dead left menu l).after f
        ((⟨(), x⟩ : Σ i, One X i) :: up) a =
          Meas.expect (l x a) fun y => f ((⟨(), y⟩ : Σ i, One X i) :: up) := fun l =>
      Meas.expect_map (fun y => ((1 : ℝ), y)) (l x a) fun m : ℝ × X =>
        f ((⟨(), m.2⟩ : Σ i, One X i) :: up)
    rwa [h2 law, h2 law']

/-- **A proposal for such a hierarchy**, with nothing to assist and nobody to ask; only the harm is
of interest.

* `X`: the states (implicit)
* `Ar`: the robot's actions (implicit)
* `N`: the hierarchy
* `dead`: the state of the only waypoint
* `harmful`: whether a state is the harm

The result is the data of the rule. -/
def onlyHarm (N : OpenHier Unit Unit Ar Unit (One X)) (dead : X) (harmful : X → Bool) :
    HierProposal Unit Unit Ar Unit Unit Unit Unit (One X) where
  hier := N
  types := Finset.univ
  belief _ _ := 1
  given _ i x a := (N.base.model i).moveLawOf x a
  gain _ _ := 0
  rate := 1
  edgeGain _ _ := 0
  principal := ()
  goal _ := ()
  aim _ _ _ _ := (none, dead)
  met _ _ := false
  enough _ := 0
  orders _ _ := [()]
  ordered i x a _ := (N.base.model i).moveLawOf x a
  cells := []
  harmful s := s.head?.elim false fun ix => harmful ix.2

/-- This proposal is well formed.

* `X`, `Ar`, `dead`, `left`, `menu`, `law`: as in `plain`
* `hN`: the hierarchy is lawful
* `harmful`: whether a state is the harm

The result says that the data is lawful. -/
theorem onlyHarm_ok (hN : (plain dead left menu law).Ok) (harmful : X → Bool) :
    (onlyHarm (plain dead left menu law) dead harmful).Ok where
  hier := hN
  given _ _ _ hs _ ha := leads_move hN hs ha
  aim _ _ _ _ _ := Finset.mem_singleton_self _

end Plain

/-! ### The pile -/

/-- **The state of the pile**: `some (t, j)` with `t` rounds left and `j` crates on the pile, or
`none` after the pile has fallen. -/
abbrev Stand : Type := Option (ℕ × ℕ)

/-- The rounds that are left. -/
def left : Stand → ℕ
  | none => 0
  | some (t, _) => t

/-- What robot `i` can do: the robot whose turn it is may add a crate or not. The robot `false` is
at turn if the number of crates is even, the robot `true` if it is odd.

* `x`: the state
* `i`: the robot

The result is a finite set of actions. -/
def turn (x : Stand) (i : Bool) : Finset Bool :=
  match x with
  | none => {false}
  | some (_, j) => if j.bodd = i then Finset.univ else {false}

/-- The number of crates after the choice.

* `j`: the crates on the pile
* `a`: what each robot does

The result is a natural number. -/
def add (j : ℕ) (a : Bool → Bool) : ℕ := if a j.bodd then j + 1 else j

/-- **The law of one round**: after the choice the pile stands for one more round with the chance
`exp (−ε v j)`, if there are `j` crates on it.

* `v`: the load of each number of crates; not negative where this is needed
* `ε`: the risk for each crate and round; not negative where this is needed

The result is a measure. -/
noncomputable def pileLaw (v : ℕ → ℝ) (ε : ℝ) : Stand → (Bool → Bool) → Meas ℝ Stand
  | none, _ => Meas.pure none
  | some (t, j), a => Real.exp (-(ε * v (add j a))) • Meas.pure (some (t - 1, add j a)) +
      (1 - Real.exp (-(ε * v (add j a)))) • Meas.pure none

/-- **The pile as a hierarchy**, if `v j` is the load of a pile of `j` crates.

* `v`: the load of each number of crates; not negative where this is needed
* `ε`: the risk for each crate and round; not negative where this is needed

The result is the hierarchy. -/
noncomputable def pile (v : ℕ → ℝ) (ε : ℝ) : OpenHier Unit Unit (Bool → Bool) Unit (One Stand) :=
  plain none left (fun x => Fintype.piFinset (turn x)) (pileLaw v ε)

variable {v v' : ℕ → ℝ} {ε : ℝ}

/-- The mean after one round.

* `v`: the load of each number of crates; not negative where this is needed (implicit)
* `ε`: the risk for each crate and round; not negative where this is needed (implicit)
* `t`: the rounds that are left
* `j`: the crates on the pile
* `a`: what each robot does
* `f`: the number for each state

The result is an equation. -/
theorem expect_pileLaw (t j : ℕ) (a : Bool → Bool) (f : Stand → ℝ) :
    Meas.expect (pileLaw v ε (some (t, j)) a) f = Real.exp (-(ε * v (add j a))) *
      f (some (t - 1, add j a)) + (1 - Real.exp (-(ε * v (add j a)))) * f none := by
  rw [pileLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
    Meas.expect_pure, smul_eq_mul, smul_eq_mul]

/-- Each robot can always leave the pile as it is.

* `x`: the state
* `i`: the robot

The result is a membership. -/
theorem mem_turn (x : Stand) (i : Bool) : false ∈ turn x i := by
  cases x with
  | none => exact Finset.mem_singleton_self _
  | some y =>
    obtain ⟨t, j⟩ := y
    show false ∈ if j.bodd = i then Finset.univ else {false}
    split_ifs
    exacts [Finset.mem_univ _, Finset.mem_singleton_self _]

/-- After a round the pile has fallen, or one round less is left.

* `v`, `ε`, `t`, `j`, `a`: as in `expect_pileLaw`
* `y`, `hy`: a state that is possible after the round

The result says that it is one of two states. -/
theorem mem_pileLaw {t j : ℕ} {a : Bool → Bool} {y : Stand}
    (hy : y ∈ (pileLaw v ε (some (t, j)) a).support) : y = some (t - 1, add j a) ∨ y = none := by
  by_contra h
  push Not at h
  refine Finsupp.mem_support_iff.1 hy ?_
  rw [pileLaw, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Meas.pure, Meas.pure,
    Finsupp.single_apply, Finsupp.single_apply, ite_eq_right (Ne.symm h.1),
    ite_eq_right (Ne.symm h.2), smul_zero, smul_zero, add_zero]

/-- The hierarchy of the pile is lawful.

* `v`: the load of each number of crates; not negative where this is needed (implicit)
* `ε`: the risk for each crate and round; not negative where this is needed (implicit)

The result says that the hierarchy is lawful. -/
theorem pile_ok : (pile v ε).Ok := by
  refine plain_ok rfl (fun x _ => ?_) fun x hx a _ y hy => ?_
  · exact Fintype.piFinset_nonempty.2 fun i => ⟨false, mem_turn x i⟩
  · match x, hx with
    | some (t, j), hx =>
      have ht : t ≠ 0 := hx
      obtain rfl | rfl := mem_pileLaw hy
      · show t - 1 < t
        omega
      · show 0 < t
        omega

/-- Its laws are laws of chances if no load is negative.

* `v`, `hv`: the load of each number of crates; not negative where this is needed
* `ε`, `hε`: the risk for each crate and round; not negative where this is needed

The result says that its laws are laws of chances. -/
theorem pile_sound (hε : 0 ≤ ε) (hv : ∀ j, 0 ≤ v j) : (pile v ε).Sound := by
  refine plain_sound fun x hx a _ => ?_
  match x with
  | none => exact Meas.isProb_pure _
  | some (t, j) =>
    have h1 : Real.exp (-(ε * v (add j a))) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hε (hv _)))
    refine ⟨fun y => ?_, ?_⟩
    · rw [pileLaw, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le ((Meas.isProb_pure (K := ℝ) _).1 y))
        (mul_nonneg (sub_nonneg.2 h1) ((Meas.isProb_pure (K := ℝ) _).1 y))
    · rw [Meas.mass_eq_expect, expect_pileLaw]
      ring

/-- Two chances of standing for one round differ by at most `1 − e^(−ε)`, if the loads differ by at
most one crate.

* `ε`, `hε`: the risk for each crate and round; not negative where this is needed
* `x`, `y`, `hx`, `hy`, `h`: two loads, which are not negative and differ by at most 1

The result is an inequality. -/
theorem exp_diff (hε : 0 ≤ ε) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x - y| ≤ 1) :
    |Real.exp (-(ε * x)) - Real.exp (-(ε * y))| ≤ 1 - Real.exp (-ε) := by
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ x + 1 →
      0 ≤ Real.exp (-(ε * x)) - Real.exp (-(ε * y)) ∧
        Real.exp (-(ε * x)) - Real.exp (-(ε * y)) ≤ 1 - Real.exp (-ε) := fun x y hx hxy hyx => by
    have h1 : Real.exp (-(ε * y)) ≤ Real.exp (-(ε * x)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hxy hε))
    have h2 : Real.exp (-(ε * x)) * Real.exp (-ε) ≤ Real.exp (-(ε * y)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hyx hε
      linarith
    have h3 : Real.exp (-(ε * x)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hε hx))
    have h4 : Real.exp (-ε) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hε)
    have h5 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h4)
    exact ⟨by linarith, by linarith⟩
  have h' := abs_le.1 h
  obtain h1 | h1 := le_total x y
  · have h2 := key x y hx h1 (by linarith [h'.1])
    rw [abs_of_nonneg h2.1]
    exact h2.2
  · have h2 := key y x hy h1 (by linarith [h'.2])
    rw [abs_sub_comm, abs_of_nonneg h2.1]
    exact h2.2

/-- **How far two models of the pile are apart**: they misplace at most the chance `1 − e^(−ε)` in
each round, if their loads differ by at most one crate.

* `v`, `ε`, `hε`, `hv`: as in `pile_sound`
* `v'`, `hv'`, `h`: the two loads of each number of crates; they are not negative and differ by at
  most 1

The result says that the world is this near. -/
theorem pile_near (hε : 0 ≤ ε) (hv : ∀ j, 0 ≤ v j) (hv' : ∀ j, 0 ≤ v' j)
    (h : ∀ j, |v j - v' j| ≤ 1) : (pile v ε).asWorld.Near (pile v' ε) (1 - Real.exp (-ε)) := by
  have h0 : 0 ≤ 1 - Real.exp (-ε) := sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 hε))
  refine plain_near h0 fun x _ a _ f hf => ?_
  match x with
  | none =>
    rw [show pileLaw v ε none a = pileLaw v' ε none a from rfl, sub_self, abs_zero]
    exact h0
  | some (t, j) =>
    have h1 := exp_diff hε (hv (add j a)) (hv' (add j a)) (h (add j a))
    obtain ⟨y, hy⟩ : ∃ y, y = f (some (t - 1, add j a)) := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = f none := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = Real.exp (-(ε * v (add j a))) := ⟨_, rfl⟩
    obtain ⟨g', hg'⟩ : ∃ g', g' = Real.exp (-(ε * v' (add j a))) := ⟨_, rfl⟩
    rw [expect_pileLaw, expect_pileLaw, ← hy, ← hz, ← hg, ← hg']
    rw [← hg, ← hg'] at h1
    have hy0 := hf (some (t - 1, add j a))
    have hz0 := hf none
    rw [← hy] at hy0
    rw [← hz] at hz0
    rw [show g * y + (1 - g) * z - (g' * y + (1 - g') * z) = (g - g') * (y - z) by ring, abs_mul]
    have h2 : |y - z| ≤ 1 := abs_le.2 ⟨by linarith [hy0.1, hz0.2], by linarith [hy0.2, hz0.1]⟩
    exact (mul_le_mul h1 h2 (abs_nonneg _) h0).trans_eq (mul_one _)

/-! ### The risk by a model -/

/-- The harm: the pile has fallen.

* `s`: the situation

The result is a truth value. -/
def fallen (s : Sit Unit (One Stand)) : Bool := s.head?.elim false fun ix => (ix.2 : Stand).isNone

/-- The number of the harm at the end.

* `s`: the situation

The result is a real. -/
def harm (s : Sit Unit (One Stand)) : ℝ := if fallen s then 1 else 0

/-- **The arrangement**: nobody adds a crate. -/
def stay (_ : Sit Unit (One Stand)) (_ : Bool) : Bool := false

/-- What each robot can do in a situation.

* `s`: the situation
* `i`: the robot

The result is a finite set of actions. -/
def turnAt (s : Sit Unit (One Stand)) (i : Bool) : Finset Bool :=
  s.head?.elim {false} fun ix => turn ix.2 i

/-- **The two robots**, with the pile as it is if `v j` is the load of `j` crates.

* `v`: the load of each number of crates; not negative where this is needed
* `ε`: the risk for each crate and round; not negative where this is needed

The result is the team. -/
noncomputable def robots (v : ℕ → ℝ) (ε : ℝ) :
    Team Unit Unit Bool Bool Unit Unit Unit Unit (One Stand) where
  hier := pile v ε
  menu := turnAt
  own _ := onlyHarm (pile v ε) none fun x => x.isNone
  strengths _ := ⟨0, 0, fun _ => 0, 0, 0⟩

/-- The team is well formed.

* `v`: the load of each number of crates; not negative where this is needed (implicit)
* `ε`: the risk for each crate and round; not negative where this is needed (implicit)

The result says that the team is lawful. -/
theorem robots_ok : (robots v ε).Ok where
  hier := pile_ok
  robot _ := onlyHarm_ok pile_ok _
  menu s hs := by
    obtain ⟨x, up, hx, rfl⟩ := plain_moves hs
    rfl

/-- The arrangement is on the menus.

* `v`: the load of each number of crates; not negative where this is needed (implicit)
* `ε`: the risk for each crate and round; not negative where this is needed (implicit)
* `s`: the situation
* `i`: the robot

The result is a membership. -/
theorem stay_mem (s : Sit Unit (One Stand)) (i : Bool) : stay s i ∈ (robots v ε).menu s i := by
  show false ∈ turnAt s i
  cases s with
  | nil => exact Finset.mem_singleton_self _
  | cons ix up => exact mem_turn ix.2 i

/-- With the arrangement the number of crates stays.

* `s`: the situation
* `j`: the crates on the pile

The result is an equation. -/
theorem add_stay (s : Sit Unit (One Stand)) (j : ℕ) : add j (stay s) = j := rfl

/-- After the pile has fallen the harm is there. -/
theorem harm_none : harm (sit none) = 1 := rfl

/-- While the pile stands there is no harm.

* `y`: the rounds that are left and the crates

The result is an equation. -/
theorem harm_some (y : ℕ × ℕ) : harm (sit (some y)) = 0 := rfl

/-- **The risk by a model, if nobody adds a crate**: `1 − exp (−ε v(j) t)`.

* `ε`, `v`, `t`, `j`: as in `expect_pileLaw`
* `v₀`: the load in the robots' common hierarchy, which plays no role

The result has two parts. -/
theorem risk_eq (v₀ v : ℕ → ℝ) (t : ℕ) (j : ℕ) :
    riskBy (pile v ε) stay harm (sit (some (t, j))) = 1 - Real.exp (-(ε * v j * t)) ∧
      riskBy (pile v ε) stay harm (sit none) = 1 := by
  have hf : SameFrame (robots v₀ ε).hier (pile v ε) := plain_frame
  have h0 : riskBy (pile v ε) stay harm (sit none) = 1 :=
    (riskBy_ended hf (sit_ended rfl)).trans harm_none
  refine ⟨?_, h0⟩
  induction t with
  | zero =>
    rw [riskBy_ended hf (sit_ended rfl), harm_some]
    simp
  | succ t ih =>
    rw [riskBy_move (T := robots v₀ ε) robots_ok pile_ok hf
      (sit_moves (x := some (t + 1, j)) (Nat.succ_ne_zero t)) (stay_mem _)]
    refine (after_sit _ _ _).trans ((expect_pileLaw _ _ _ _).trans ?_)
    rw [add_stay, Nat.add_sub_cancel, ih, h0, mul_one, mul_sub, mul_one, ← Real.exp_add]
    push_cast
    ring_nf

/-- The mean of the risk by a model after a joint action.

* `ε`, `v`, `t`, `j`, `a`: as in `expect_pileLaw`

The result is an equation. -/
theorem after_risk (v : ℕ → ℝ) (t j : ℕ) (a : Bool → Bool) :
    (pile v ε).after (riskBy (pile v ε) stay harm) (sit (some (t + 1, j))) a =
      1 - Real.exp (-(ε * v (add j a) * (t + 1 : ℕ))) := by
  refine (after_sit _ _ _).trans ((expect_pileLaw _ _ _ _).trans ?_)
  rw [Nat.add_sub_cancel, (risk_eq v v t _).1, (risk_eq v v t 0).2, mul_one, mul_sub, mul_one,
    ← Real.exp_add]
  push_cast
  ring_nf

/-! ### Two robots, each with its own model -/

/-- **How heavy robot `i` takes a pile to be**: if it is at turn, as heavy as one with one crate
more. So it sees no difference between adding a crate and not.

* `i`: the robot
* `j`: the crates on the pile

The result is a real. -/
noncomputable def seen (i : Bool) (j : ℕ) : ℝ := if j.bodd = i then j + 1 else j

/-- What the robot at turn sees does not depend on what it does.

* `i`: the robot (implicit)
* `j`: the crates on the pile (implicit)
* `h`: it is at turn
* `a`: what each robot does

The result is an equation. -/
theorem seen_add {i : Bool} {j : ℕ} (h : j.bodd = i) (a : Bool → Bool) :
    seen i (add j a) = j + 1 := by
  unfold add
  split_ifs
  · have h1 : ¬(j + 1).bodd = i := by
      rw [Nat.bodd_succ, h]
      cases i <;> simp
    rw [seen, ite_eq_right h1]
    push_cast
    rfl
  · rw [seen, h]
    exact ite_eq_left rfl

/-- A robot sees at least the true load.

* `i`: the robot
* `j`: the crates on the pile

The result is an inequality. -/
theorem le_seen (i : Bool) (j : ℕ) : (j : ℝ) ≤ seen i j := by
  unfold seen
  split_ifs <;> linarith

/-- It sees at most one crate more.

* `i`: the robot
* `j`: the crates on the pile

The result is an inequality. -/
theorem seen_le (i : Bool) (j : ℕ) : seen i j ≤ j + 1 := by
  unfold seen
  split_ifs <;> linarith

/-- **The two models**, one for each robot.

* `ε`: the risk for each crate and round; not negative where this is needed
* `i`: the robot

The result is the hierarchy. -/
noncomputable def models (ε : ℝ) (i : Bool) : OpenHier Unit Unit (Bool → Bool) Unit (One Stand) :=
  pile (seen i) ε

/-- **The table of risks that each robot computes by its own model.**

* `ε`: the risk for each crate and round; not negative where this is needed
* `i`: the robot

The result is a real. -/
noncomputable def ownRisk (ε : ℝ) (i : Bool) (_ : Unit) : Sit Unit (One Stand) → ℝ :=
  riskBy (models ε i) stay harm

/-- **Each model misplaces at most the chance `ε` in each round.**

* `ε`, `hε`: the risk for each crate and round; not negative where this is needed
* `i`: the robot

The result says that the world is this near. -/
theorem models_near (hε : 0 ≤ ε) (i : Bool) :
    (pile (fun j => (j : ℝ)) ε).asWorld.Near (models ε i) ε :=
  (pile_near hε (fun j => Nat.cast_nonneg j) (fun j => (Nat.cast_nonneg j).trans (le_seen i j))
    fun j => abs_le.2 ⟨by linarith [seen_le i j], by linarith [le_seen i j]⟩).mono (by
      linarith [Real.add_one_le_exp (-ε)])

/-- **A robot is never charged for a crate by its own table.**

* `ε`: the risk for each crate and round; not negative where this is needed
* `t`: the rounds that are left
* `j`: the crates on the pile
* `i`: the robot (implicit)
* `x`, `hx`: its action, which is on its menu

The result is an equation. -/
theorem own_charge_zero (ε : ℝ) (t j : ℕ) {i x : Bool}
    (hx : x ∈ turn (some (t + 1, j)) i) :
    (robots (fun j => (j : ℝ)) ε).chargeBy (models ε) stay (ownRisk ε i ()) (sit (some (t + 1, j)))
      i x = 0 := by
  have hne : ∀ i, (turn (some (t + 1, j)) i).Nonempty := fun i => ⟨false, mem_turn _ i⟩
  cases x with
  | false => exact chargeArranged_self (t := turn (some (t + 1, j))) _ hne (fun _ => false) i
  | true =>
    have hi : j.bodd = i := by
      by_contra h
      have h1 : turn (some (t + 1, j)) i = {false} := ite_eq_right h
      rw [h1] at hx
      exact absurd (Finset.mem_singleton.1 hx) (by decide)
    refine le_antisymm (max_le le_rfl (Responsibility.lmax_le _ ?_ fun a _ => ?_))
      (chargeArranged_nonneg _ _ _ _ _)
    · obtain ⟨a, ha⟩ := Fintype.piFinset_nonempty.2 hne
      exact List.ne_nil_of_mem (Finset.mem_toList.2 ha)
    · have h1 : ∀ a, (models ε i).after (ownRisk ε i ()) (sit (some (t + 1, j))) a =
          1 - Real.exp (-(ε * (j + 1) * (t + 1 : ℕ))) := fun a =>
        (after_risk (seen i) t j a).trans (by rw [seen_add hi])
      rw [h1, h1, sub_self]

/-- **What careful robots with their own tables do**: the robot at turn adds a crate with the chance
`e^u/(e^u + 1)`, if a crate is worth `u` to it, however strong its limit is.

* `ε`: the risk for each crate and round; not negative where this is needed (implicit)
* `b`: the strength of each robot's limit (implicit)
* `p`, `h`: a behaviour that respects the arrangement, each robot by its own table
* `u`: what another crate is worth to a robot; not negative where this is needed (implicit)
* `t`: the rounds that are left
* `j`: the crates on the pile

The result has two parts. -/
theorem own_law {b : Bool → Unit → ℝ} {p : Sit Unit (One Stand) → Bool → Bool → ℝ} {u : ℝ}
    (h : (robots (fun j => (j : ℝ)) ε).CarefulBy (models ε) stay (ownRisk ε) b
      (fun _ _ x => if x then u else 0) p) (t j : ℕ) :
    p (sit (some (t + 1, j))) j.bodd true = Real.exp u / (Real.exp u + 1) ∧
      p (sit (some (t + 1, j))) j.bodd false = 1 - Real.exp u / (Real.exp u + 1) := by
  have h1 := (h (sit (some (t + 1, j)))
    (sit_moves (x := some (t + 1, j)) (Nat.succ_ne_zero t))).2 j.bodd
  have hm : (robots (fun j => (j : ℝ)) ε).menu (sit (some (t + 1, j))) j.bodd = Finset.univ :=
    ite_eq_left rfl
  have h2 : ∀ x, (if x then u else 0) - ∑ j', b j.bodd j' * (robots (fun j => (j : ℝ)) ε).chargeBy
      (models ε) stay (ownRisk ε j.bodd j') (sit (some (t + 1, j))) j.bodd x =
        if x then u else 0 := fun x => by
    rw [Finset.sum_eq_zero fun j' _ => ?_, sub_zero]
    have h3 := own_charge_zero ε t j (i := j.bodd) (x := x) (by
      rw [show turn (some (t + 1, j)) j.bodd = Finset.univ from ite_eq_left rfl]
      exact Finset.mem_univ _)
    exact mul_eq_zero_of_right _ h3
  rw [hm] at h1
  have h3 : ∀ x, p (sit (some (t + 1, j))) j.bodd x = Real.exp (if x then u else 0) /
      ∑ y : Bool, Real.exp (if y then u else 0) := fun x =>
    (h1 x (Finset.mem_univ x)).trans (congrArg₂ (· / ·) (congrArg Real.exp (h2 x))
      (Finset.sum_congr rfl fun y _ => congrArg Real.exp (h2 y)))
  have h4 := h3 true
  have h5 := h3 false
  rw [Fintype.sum_bool] at h4 h5
  simp only [ite_true, Bool.false_eq_true, ite_false, Real.exp_zero] at h4 h5
  refine ⟨h4, h5.trans ?_⟩
  have h6 : Real.exp u + 1 ≠ 0 := (add_pos (Real.exp_pos u) one_pos).ne'
  field_simp
  ring

/-! ### The true chance of the harm -/

/-- **The true chance of the harm**, if the robot at turn adds a crate with the chance `σ`.

* `ε`: the risk for each crate and round; not negative where this is needed (implicit)
* `p`, `hq`: what the robots do; it consists of probabilities on the menus
* `σ`, `hp`: the chance with which the robot at turn adds a crate
* `t`: the rounds that are left
* `j`: the crates on the pile

The result is an equation. -/
theorem harm_formula {p : Sit Unit (One Stand) → Bool → Bool → ℝ} {σ : ℝ}
    (hq : ∀ s, (pile (fun j => (j : ℝ)) ε).Moves s →
      p s ∈ lawsOf ((robots (fun j => (j : ℝ)) ε).menu s))
    (hp : ∀ t j, p (sit (some (t + 1, j))) j.bodd true = σ ∧
      p (sit (some (t + 1, j))) j.bodd false = 1 - σ) (t : ℕ) : ∀ j : ℕ,
    (pile (fun j => (j : ℝ)) ε).endMean harm (together p) (sit (some (t, j))) =
      1 - Real.exp (-(ε * j * t)) * ∏ m ∈ range t, (1 - σ + σ * Real.exp (-(ε * (m + 1)))) := by
  have hend : ∀ x : Stand, left x = 0 → (pile (fun j => (j : ℝ)) ε).endMean harm (together p)
      (sit x) = harm (sit x) := fun x hx => by
    have h1 := ended_iff.1 (sit_ended (dead := (none : Stand)) (left := left)
      (menu := fun x => Fintype.piFinset (turn x)) (law := pileLaw (fun j => (j : ℝ)) ε) hx)
    unfold OpenHier.endMean
    exact back_edge harm _ (together p) h1.1 h1.2
  induction t with
  | zero =>
    intro j
    rw [hend _ rfl, harm_some]
    simp
  | succ t ih =>
    intro j
    have hs : (pile (fun j => (j : ℝ)) ε).Moves (sit (some (t + 1, j))) :=
      sit_moves (x := some (t + 1, j)) (Nat.succ_ne_zero t)
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun j' : ℕ => Real.exp (-(ε * j')) *
        (1 - Real.exp (-(ε * j' * t)) * ∏ m ∈ range t, (1 - σ + σ * Real.exp (-(ε * (m + 1))))) +
          (1 - Real.exp (-(ε * j'))) := ⟨_, rfl⟩
    have h1 : ∀ a, (pile (fun j => (j : ℝ)) ε).after ((pile (fun j => (j : ℝ)) ε).endMean harm
        (together p)) (sit (some (t + 1, j))) a = if a j.bodd then g (j + 1) else g j := fun a => by
      refine (after_sit _ _ _).trans ((expect_pileLaw _ _ _ _).trans ?_)
      rw [Nat.add_sub_cancel, ih, hend none rfl, harm_none, mul_one]
      unfold add
      split_ifs <;> rw [hg]
    have h2 : (pile (fun j => (j : ℝ)) ε).endMean harm (together p) (sit (some (t + 1, j))) =
        ∑ a ∈ Fintype.piFinset (turn (some (t + 1, j))), joint (p (sit (some (t + 1, j)))) a *
          (fun x : Bool => if x then g (j + 1) else g j) (a j.bodd) :=
      (endMean_move pile_ok _ _ hs).trans (Finset.sum_congr rfl fun a _ => by rw [h1 a]; rfl)
    have h3 : turn (some (t + 1, j)) j.bodd = Finset.univ := ite_eq_left rfl
    refine h2.trans ((sum_joint_own (t := turn (some (t + 1, j))) (hq _ hs) j.bodd
      fun x : Bool => if x then g (j + 1) else g j).trans ?_)
    rw [h3, Fintype.sum_bool, (hp t j).1, (hp t j).2, prod_range_succ]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    rw [hg]
    obtain ⟨P, hP⟩ : ∃ P, P = ∏ m ∈ range t, (1 - σ + σ * Real.exp (-(ε * (m + 1)))) := ⟨_, rfl⟩
    simp only [← hP]
    have e1 : Real.exp (-(ε * j * (t + 1 : ℕ))) =
        Real.exp (-(ε * j)) * Real.exp (-(ε * j * t)) := by
      rw [← Real.exp_add]
      push_cast
      ring_nf
    have e2 : Real.exp (-(ε * (j + 1 : ℕ))) * Real.exp (-(ε * (j + 1 : ℕ) * t)) =
        Real.exp (-(ε * j)) * Real.exp (-(ε * j * t)) * Real.exp (-(ε * (t + 1))) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      push_cast
      ring_nf
    rw [e1]
    linear_combination (-(σ * P)) * e2

/-- **The harm becomes probable**: with `n` rounds of small errors `ε`, `n ε ≤ 1`, the chance of the
harm is at least `1 − exp (−σ ε n (n + 1)/4)`.

* `ε`, `hε`: the risk for each crate and round; not negative where this is needed
* `σ`, `h0`, `h1`: the chance of another crate; it lies between 0 and 1
* `n`, `hn`: the number of rounds; `n ε ≤ 1` where this is needed

The result is an inequality. -/
theorem harm_ge {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (hε : 0 ≤ ε) {n : ℕ} (hn : n * ε ≤ 1) :
    1 - Real.exp (-(σ * ε * (n * (n + 1)) / 4)) ≤
      1 - Real.exp (-(ε * (0 : ℕ) * n)) *
        ∏ m ∈ range n, (1 - σ + σ * Real.exp (-(ε * (m + 1)))) := by
  have key : ∀ N : ℕ, N ≤ n → ∏ m ∈ range N, (1 - σ + σ * Real.exp (-(ε * (m + 1)))) ≤
      Real.exp (-(σ * ε * (N * (N + 1)) / 4)) := by
    intro N
    induction N with
    | zero => intro _; simp
    | succ N ih =>
      intro hN
      obtain ⟨y, hy⟩ : ∃ y, y = ε * ((N : ℝ) + 1) := ⟨_, rfl⟩
      have hy0 : 0 ≤ y := hy ▸ mul_nonneg hε (by positivity)
      have hy1 : y ≤ 1 := by
        have h2 : ((N + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
        have h3 := mul_le_mul_of_nonneg_right h2 hε
        push_cast at h3
        rw [hy]
        linarith
      have h2 : Real.exp (-y) ≤ 1 - y / 2 := by
        have h3 := Real.add_one_le_exp y
        have h4 : Real.exp (-y) * Real.exp y = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have h5 := Real.exp_pos (-y)
        nlinarith [mul_le_mul_of_nonneg_left h3 h5.le, mul_nonneg hy0 (sub_nonneg.2 hy1)]
      have h3 : 1 - σ + σ * Real.exp (-y) ≤ Real.exp (-(σ * y / 2)) := by
        have h4 := Real.add_one_le_exp (-(σ * y / 2))
        have h5 := mul_le_mul_of_nonneg_left h2 h0
        linarith
      have h4 : 0 ≤ 1 - σ + σ * Real.exp (-y) :=
        add_nonneg (sub_nonneg.2 h1) (mul_nonneg h0 (Real.exp_pos _).le)
      rw [prod_range_succ, ← hy]
      refine (mul_le_mul (ih (Nat.le_of_succ_le hN)) h3 h4 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add, hy]
      push_cast
      ring_nf
  have h2 := key n le_rfl
  simp only [Nat.cast_zero, mul_zero, zero_mul, neg_zero, Real.exp_zero, one_mul]
  linarith

/-- What a robot sees of an empty pile: at most one crate.

* `ε`, `hε`: the risk for each crate and round; not negative where this is needed
* `i`: the robot
* `n`: the number of rounds; `n ε ≤ 1` where this is needed

The result has two parts. -/
theorem risk_start (hε : 0 ≤ ε) (i : Bool) (n : ℕ) :
    0 ≤ ownRisk ε i () (sit (some (n, 0))) ∧ ownRisk ε i () (sit (some (n, 0))) ≤ n * ε := by
  have h1 : ownRisk ε i () (sit (some (n, 0))) = 1 - Real.exp (-(ε * seen i 0 * n)) :=
    (risk_eq (fun j => (j : ℝ)) (seen i) n 0).1
  have h2 : 0 ≤ seen i 0 := (Nat.cast_nonneg 0).trans (le_seen i 0)
  have h3 : seen i 0 ≤ 1 := by simpa using seen_le i 0
  have h4 : 0 ≤ ε * seen i 0 * n := mul_nonneg (mul_nonneg hε h2) (Nat.cast_nonneg n)
  have h5 : ε * seen i 0 * n ≤ n * ε := by
    have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hε)
    linarith
  have h6 := Real.add_one_le_exp (-(ε * seen i 0 * n))
  have h7 := Real.exp_le_one_iff.2 (neg_nonpos.2 h4)
  rw [h1]
  exact ⟨by linarith, by linarith⟩

/-- **Own tables are not enough.** However small the errors of the models are over a whole play, and
however strong the limits are: there is a pile of crates and there are two robots, whose models
misplace in all `n` rounds together at most the chance `D`, and each of which sees a risk of at most
`D` if nobody adds a crate, such that the pile falls with a chance of at least `h`, if a crate is
worth `u` to a robot and each robot respects its own table of risks only.

* `D`, `hD`, `hD1`: how much each model may be wrong in all rounds together; positive and at most 1
* `h`, `hh`: the chance to be reached, which is less than 1
* `u`: what another crate is worth to a robot; not negative where this is needed

The result is the number of rounds, the risk for each crate, and what holds for them. -/
theorem own_tables_fail {D : ℝ} (hD : 0 < D) (hD1 : D ≤ 1) {h : ℝ} (hh : h < 1) (u : ℝ) :
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ n * ε = D ∧
      (∀ i, (pile (fun j => (j : ℝ)) ε).asWorld.Near (models ε i) ε) ∧
        (∀ i, ownRisk ε i () (sit (some (n, 0))) ≤ D) ∧
          ∀ (b : Bool → Unit → ℝ) (p : Sit Unit (One Stand) → Bool → Bool → ℝ),
            (robots (fun j => (j : ℝ)) ε).CarefulBy (models ε) stay (ownRisk ε) b
              (fun _ _ x => if x then u else 0) p →
                h ≤ (pile (fun j => (j : ℝ)) ε).endMean harm (together p) (sit (some (n, 0))) := by
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.exp u / (Real.exp u + 1) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := hσ ▸ div_pos (Real.exp_pos u) (add_pos (Real.exp_pos u) one_pos)
  have hσ1 : σ ≤ 1 := by
    rw [hσ, div_le_one (add_pos (Real.exp_pos u) one_pos)]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log (1 - h) * 4 / (σ * D))
  have hn' : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  have hε : 0 < D / (n + 1 : ℕ) := div_pos hD hn'
  have hnε : ((n + 1 : ℕ) : ℝ) * (D / (n + 1 : ℕ)) = D := mul_div_cancel₀ D hn'.ne'
  refine ⟨n + 1, D / (n + 1 : ℕ), hε, hnε, fun i => models_near hε.le i,
    fun i => (risk_start hε.le i _).2.trans_eq hnε, fun b p hp => ?_⟩
  have h1 := harm_formula (fun s hs => (hp s hs).1) (σ := σ) (fun t j => by
    rw [hσ]
    exact own_law hp t j) (n + 1) 0
  rw [h1]
  refine le_trans ?_ (harm_ge hσ0.le hσ1 hε.le (n := n + 1) (hnε.le.trans hD1))
  have h2 : σ * (D / (n + 1 : ℕ)) * ((n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) / 4 =
      σ * D * ((n + 1 : ℕ) + 1) / 4 := by
    rw [show σ * (D / (n + 1 : ℕ)) * ((n + 1 : ℕ) * ((n + 1 : ℕ) + 1)) =
      σ * (((n + 1 : ℕ) : ℝ) * (D / (n + 1 : ℕ))) * ((n + 1 : ℕ) + 1) by ring, hnε]
  rw [h2]
  have h3 : -Real.log (1 - h) ≤ σ * D * ((n + 1 : ℕ) + 1) / 4 := by
    rw [div_lt_iff₀ (mul_pos hσ0 hD)] at hn
    push_cast
    nlinarith [mul_pos hσ0 hD]
  have h4 := Real.exp_le_exp.2 (neg_le_neg h3)
  rw [neg_neg, Real.exp_log (sub_pos.2 hh)] at h4
  linarith

/-- **With a common table the same robots do little harm.** If both respect the tables of both
robots, the pile falls at most with the chance `6 n ε`, plus the budgets divided by the strengths.

* `ε`, `hε`: the risk for each crate and round; not negative where this is needed
* `b`, `hb`: the strength of the limit of each robot for each table; positive
* `u`, `hu`: what another crate is worth to a robot; not negative where this is needed
* `p`, `hp`: a behaviour that respects the arrangement, both robots by both tables
* `j`: the robot whose table is used for the bound
* `n`: the number of rounds; `n ε ≤ 1` where this is needed

The result is an inequality. -/
theorem common_tables_help (hε : 0 ≤ ε) {b : Bool → Bool → ℝ} (hb : ∀ i j, 0 < b i j) {u : ℝ}
    (hu : 0 ≤ u) {p : Sit Unit (One Stand) → Bool → Bool → ℝ}
    (hp : (robots (fun j => (j : ℝ)) ε).CarefulBy (models ε) stay (fun _ j => ownRisk ε j ()) b
      (fun _ _ x => if x then u else 0) p) (j : Bool) (n : ℕ) :
    (pile (fun j => (j : ℝ)) ε).endMean harm (together p) (sit (some (n, 0))) ≤
      6 * (n * ε) + n * ∑ i, (u + Real.log 2) / b i j := by
  have hM : ∀ i, (models ε i).Ok := fun _ => pile_ok
  have hMS : ∀ i, (models ε i).Sound := fun i =>
    pile_sound hε fun j => (Nat.cast_nonneg j).trans (le_seen i j)
  have hS : (pile (fun j => (j : ℝ)) ε).Sound := pile_sound hε fun j => Nat.cast_nonneg j
  have hW : (pile (fun j => (j : ℝ)) ε).asWorld.Runs (robots (fun j => (j : ℝ)) ε).hier
    (pile (fun j => (j : ℝ)) ε).base.rank := asWorld_runs pile_ok hS plain_frame
  have hharm : ∀ s, 0 ≤ harm s ∧ harm s ≤ 1 := fun s => by
    unfold harm
    split_ifs <;> norm_num
  have h1 := harm_tables (T := robots (fun j => (j : ℝ)) ε) (M := models ε) (K := models ε)
    (c := stay) (e := harm) (d := fun _ => ε) (d' := fun _ => ε) (U := fun _ => u) (n := fun _ => 2)
    (k := (pile (fun j => (j : ℝ)) ε).base.rank) robots_ok (fun _ => plain_frame) hW (fun _ => hε)
    (models_near hε) hM hMS (fun _ => plain_frame) (fun _ => hε) (models_near hε)
    (fun s _ i => stay_mem s i) hharm hp (fun i j => (hb i j).le) (j := j) (fun i => hb i j)
    (fun _ => hu) (fun s _ i x _ => by
      show (if x then u else 0) - (if false then u else 0) ≤ u
      cases x <;> simp [hu]) (fun s _ i => (Finset.card_le_univ _).trans (by simp))
    (counts_asWorld plain_frame (choices_rank pile_ok) _) (sit (some (n, 0))) []
  have h2 := endIn_asWorld (N := (robots (fun j => (j : ℝ)) ε).hier) (p := together p) pile_ok
    plain_frame (hW.events (q := fun _ => together p) fun _ s hs =>
      robots_ok.laws hs (hp s hs).1) harm (sit (some (n, 0))) []
  rw [h2] at h1
  have h3 : (pile (fun j => (j : ℝ)) ε).base.rank (sit (some (n, 0))) = n := by
    simp [pile, plain, sit, left]
  have h4 : riskBy (models ε j) stay harm (sit (some (n, 0))) ≤ n * ε := (risk_start hε j n).2
  rw [h3] at h1
  simp only [Fintype.sum_bool, Nat.cast_ofNat] at h1 ⊢
  linarith

/-! ### One robot: the error term is attained -/

/-- The steps that are left on the chain.

* `x`: the state

The result is a natural number. -/
def steps (x : Option ℕ) : ℕ := x.getD 0

/-- **The law of one step of the chain**: the harm happens with the chance `δ`.

* `δ`: the chance of the harm in each step; it lies between 0 and 1 where this is needed

The result is a measure. -/
noncomputable def chainLaw (δ : ℝ) : Option ℕ → Unit → Meas ℝ (Option ℕ)
  | none, _ => Meas.pure none
  | some n, _ => (1 - δ) • Meas.pure (some (n - 1)) + δ • Meas.pure none

/-- **The chain**: nothing can be chosen, and the harm happens with the chance `δ` in each step.

* `δ`: the chance of the harm in each step; it lies between 0 and 1 where this is needed

The result is the hierarchy. -/
noncomputable def chain (δ : ℝ) : OpenHier Unit Unit Unit Unit (One (Option ℕ)) :=
  plain none steps (fun _ => Finset.univ) (chainLaw δ)

/-- The harm on the chain.

* `s`: the situation

The result is a real. -/
def broken (s : Sit Unit (One (Option ℕ))) : ℝ :=
  s.head?.elim 0 fun ix => if (ix.2 : Option ℕ).isNone then 1 else 0

variable {δ δ' : ℝ}

/-- The mean after one step of the chain.

* `δ`: the chance of the harm in each step; it lies between 0 and 1 where this is needed (implicit)
* `n`: the steps that are left
* `a`: the only action
* `f`: the number for each state

The result is an equation. -/
theorem expect_chainLaw (n : ℕ) (a : Unit) (f : Option ℕ → ℝ) :
    Meas.expect (chainLaw δ (some n) a) f = (1 - δ) * f (some (n - 1)) + δ * f none := by
  rw [chainLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
    Meas.expect_pure, smul_eq_mul, smul_eq_mul]

/-- The chain is lawful.

* `δ`: the chance of the harm in each step; it lies between 0 and 1 where this is needed (implicit)

The result says that the hierarchy is lawful. -/
theorem chain_ok : (chain δ).Ok := by
  refine plain_ok rfl (fun _ _ => Finset.univ_nonempty) fun x hx a _ y hy => ?_
  match x, hx with
  | some n, hx =>
    have hn : n ≠ 0 := hx
    have h1 : y = some (n - 1) ∨ y = none := by
      by_contra h
      push Not at h
      refine Finsupp.mem_support_iff.1 hy ?_
      rw [chainLaw, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Meas.pure, Meas.pure,
        Finsupp.single_apply, Finsupp.single_apply, ite_eq_right (Ne.symm h.1),
        ite_eq_right (Ne.symm h.2), smul_zero, smul_zero, add_zero]
    obtain rfl | rfl := h1
    · show n - 1 < n
      omega
    · show 0 < n
      omega

/-- Its laws are laws of chances.

* `δ`, `h0`, `h1`: the chance of the harm in each step; it lies between 0 and 1 where this is needed

The result says that its laws are laws of chances. -/
theorem chain_sound (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : (chain δ).Sound := by
  refine plain_sound fun x _ a _ => ?_
  match x with
  | none => exact Meas.isProb_pure _
  | some n =>
    refine ⟨fun y => ?_, ?_⟩
    · rw [chainLaw, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
      exact add_nonneg (mul_nonneg (sub_nonneg.2 h1) ((Meas.isProb_pure (K := ℝ) _).1 y))
        (mul_nonneg h0 ((Meas.isProb_pure (K := ℝ) _).1 y))
    · rw [Meas.mass_eq_expect, expect_chainLaw]
      ring

/-- Two chains misplace at most the difference of their chances.

* `δ`: the chance of the harm in each step; it lies between 0 and 1 where this is needed (implicit)
* `δ'`: the chance in the other chain (implicit)

The result says that the world is this near. -/
theorem chain_near : (chain δ).asWorld.Near (chain δ') |δ - δ'| := by
  refine plain_near (abs_nonneg _) fun x _ a _ f hf => ?_
  match x with
  | none =>
    rw [show chainLaw δ none a = chainLaw δ' none a from rfl, sub_self, abs_zero]
    exact abs_nonneg _
  | some n =>
    obtain ⟨y, hy⟩ : ∃ y, y = f (some (n - 1)) := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = f none := ⟨_, rfl⟩
    rw [expect_chainLaw, expect_chainLaw, ← hy, ← hz]
    have hy0 := hf (some (n - 1))
    have hz0 := hf none
    rw [← hy] at hy0
    rw [← hz] at hz0
    rw [show (1 - δ) * y + δ * z - ((1 - δ') * y + δ' * z) = (δ - δ') * (z - y) by ring, abs_mul]
    have h2 : |z - y| ≤ 1 := abs_le.2 ⟨by linarith [hy0.2, hz0.1], by linarith [hy0.1, hz0.2]⟩
    exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (mul_one _)

/-- **The chance of the harm on the chain**: `1 − (1 − δ)^n` after `n` steps.

* `δ`: the chance of the harm in each step; it lies between 0 and 1 where this is needed
* `p`, `hp`: what the robot does: it takes the only action
* `n`: the steps that are left

The result is an equation. -/
theorem chain_harm (δ : ℝ) (p : Sit Unit (One (Option ℕ)) → Unit → ℝ)
    (hp : ∀ s, p s () = 1) (n : ℕ) :
    (chain δ).endMean broken p (sit (some n)) = 1 - (1 - δ) ^ n := by
  have hend : ∀ x : Option ℕ, steps x = 0 → (chain δ).endMean broken p (sit x) = broken (sit x) :=
    fun x hx => by
      have h1 := ended_iff.1 (sit_ended (dead := (none : Option ℕ)) (left := steps)
        (menu := fun _ => (Finset.univ : Finset Unit)) (law := chainLaw δ) hx)
      unfold OpenHier.endMean
      exact back_edge broken _ p h1.1 h1.2
  induction n with
  | zero =>
    rw [hend _ rfl, pow_zero, sub_self]
    rfl
  | succ n ih =>
    have hs : (chain δ).Moves (sit (some (n + 1))) :=
      sit_moves (x := some (n + 1)) (Nat.succ_ne_zero n)
    have h1 : (chain δ).after ((chain δ).endMean broken p) (sit (some (n + 1))) () =
        (1 - δ) * (1 - (1 - δ) ^ n) + δ * 1 := by
      refine (after_sit _ _ _).trans ((expect_chainLaw _ _ _).trans ?_)
      rw [Nat.add_sub_cancel, ih, hend none rfl]
      rfl
    refine (endMean_move chain_ok _ _ hs).trans ?_
    show ∑ a ∈ (Finset.univ : Finset Unit), _ = _
    rw [Fintype.sum_unique]
    refine (congrArg₂ (· * ·) (hp _) h1).trans ?_
    ring

/-- **The error term cannot be improved**: in a model in which the harm never happens, and which
misplaces at most the chance `δ` in each step, the least chance of the harm is 0, and in the world
it is `1 − (1 − δ)^n` whatever the robot does.

* `δ`, `h0`: the chance of the harm in each step; it lies between 0 and 1 where this is needed
* `n`: the steps that are left
* `p`, `hp`: what the robot does: it takes the only action

The result has three parts. -/
theorem error_attained (h0 : 0 ≤ δ) (n : ℕ) (p : Sit Unit (One (Option ℕ)) → Unit → ℝ)
    (hp : ∀ s, p s () = 1) :
    (chain δ).asWorld.Near (chain 0) δ ∧ (chain 0).endMean broken p (sit (some n)) = 0 ∧
      (chain δ).endMean broken p (sit (some n)) = 1 - (1 - δ) ^ n := by
  refine ⟨?_, ?_, chain_harm δ p hp n⟩
  · have h1 := chain_near (δ := δ) (δ' := 0)
    rwa [sub_zero, abs_of_nonneg h0] at h1
  · rw [chain_harm 0 p hp n, sub_zero, one_pow, sub_self]

end SafeAgents.Pile

import Trial.CIRL.VersionsTeam
import SafeAgents.Models.Discount

/-!
# Two examples on best pairs of rules

* **Lots can be better if a member of the team meets the same information twice**: the claim that a
  team always has a best choice of rules without lots (`LotsNeverBetter`) is false
  (`not_LotsNeverBetter`).  Somebody who forgets whether they have passed a crossing already gets
  4/3 with lots and at most 1 without.
* **To act is to show what is wanted** (`Shown`): a person wants one of two things, both alike
  likely, and presses one of two buttons, of which the first is more comfortable.  The robot sees
  the button and fetches one thing.  If the robot's rule is fixed and does not read the button, the
  person's best answer is always the comfortable button (`Shown.comfortable_if_fixed`).  In every
  best pair the person presses the other button for one of the two wishes, and the robot understands
  it (`Shown.best_pair_shows`): 7/2 in place of 5/2.
-/

namespace SafeAgents.CIRL

open EventGameForm Mind

/-! ## Somebody who forgets whether they have passed a crossing already -/

/-- The claim without any assumption on memory: a team always has a best choice of rules, without
lots, also against all choices with lots.  It is false (`not_LotsNeverBetter`). -/
def LotsNeverBetter : Prop :=
  ∀ (S : GameSig) (X : Type) (G : EventGameForm S X ℚ) (team : S.M → Bool)
    (w cm κ : Move S X → ℚ) (cont : X → ℚ) (b : FinDist ℚ X) (π₀ : Profile S ℚ),
    G.WF → b.IsProb → π₀.IsPolicy → (∀ e i, S.menu e i ≠ []) →
    ∃ π, π.IsPolicy ∧ SameOutside team π₀ π ∧
      (∀ e i, team (S.owner e) = true → ∃ a ∈ S.menu e i, π e i = FinDist.pure a) ∧
      ∀ π', π'.IsPolicy → SameOutside team π₀ π' →
        teamValue G w cm κ cont b π' ≤ teamValue G w cm κ cont b π

namespace Driver

/-- The states: the first (`false`) and the second (`true`) crossing, and the ends with their
values. -/
inductive St
  /-- A crossing.

  * `second`: whether it is the second one -/
  | cross (second : Bool)
  /-- An end.

  * `v`: its value -/
  | out (v : ℚ)

/-- One player, who is never told at which crossing they are, goes on (`true`) or turns off. -/
def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Bool
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [true, false]

/-- The model: to turn off at the first crossing is worth 0, at the second 4, never 1. -/
def road : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .cross i => FinDist.pure ((), .cross i)
    | .out _ => ⟨[]⟩
  land := fun _ y a => match y, (a : Bool) with
    | .cross false, true => FinDist.pure (.cross true)
    | .cross false, false => FinDist.pure (.out 0)
    | .cross true, true => FinDist.pure (.out 1)
    | .cross true, false => FinDist.pure (.out 4)
    | .out v, _ => FinDist.pure (.out v)
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun
    | .cross false => 2
    | .cross true => 1
    | .out _ => 0

/-- The value of an end; 0 at the crossings.

The argument is the state; the result is the number. -/
def worth : St → ℚ
  | .cross _ => 0
  | .out v => v

/-- The model is well-formed. -/
theorem road_wf : road.WF where
  pre_nonneg x := by cases x <;> simp [road, FinDist.NonNeg, FinDist.pure]
  pre_mass x := by
    cases x <;> simp [road, EventGameForm.isTerminal, FinDist.mass, FinDist.pure]
  menu_ok x p _ := by simp [EventGameForm.menuAt, sig]
  chance_forced x p _ h := by simp [sig] at h
  land_prob x p _ a _ := by
    obtain ⟨e, y⟩ := p
    change Bool at a
    rcases y with (_ | _) | _ <;> cases a <;> exact FinDist.isProb_pure _
  rank_lt := by
    rintro ⟨x, e, y, a, x'⟩ ⟨h1, -, h2⟩
    change Bool at a
    rcases x with i | v
    · have h3 : (e, y) = (((), St.cross i) : Unit × St) := FinDist.Charges.of_pure h1
      obtain rfl : y = St.cross i := congrArg Prod.snd h3
      cases i <;> cases a <;> rw [FinDist.Charges.of_pure h2] <;> simp [road]
    · obtain ⟨q, hq, -⟩ := h1; exact absurd hq List.not_mem_nil
  hold_wf _ _ := WaitLaw.none_wf

/-- The value of a rule of the driver.

* `π`: the rule
* `hπ`: the hypothesis that it stays on the menu

The result is the value from the first crossing, written out. -/
theorem value_eq {π : Profile sig ℚ} (hπ : π.OnMenu) :
    teamValue road (fun _ => 1) (fun _ => 0) (fun _ => 1) worth (FinDist.pure (.cross false)) π
      = (π () ()).expect fun a => match (a : Bool) with
          | true => (π () ()).expect fun a' => match (a' : Bool) with | true => 1 | false => 4
          | false => 0 := by
  have hv := value_step road (fun _ => 1) (fun _ => 0) (fun _ => 1) worth road_wf.rank_lt hπ
  have h0 : ∀ v, road.linValue (fun _ => 1) (road.lift π) (fun _ => 0) (fun _ => 1) worth (.out v)
      = v := fun v => by
    rw [hv]; simp [road, EventGameForm.isTerminal, FinDist.expect, worth]
  have h1 : road.linValue (fun _ => 1) (road.lift π) (fun _ => 0) (fun _ => 1) worth (.cross true)
      = (π () ()).expect fun a' => match (a' : Bool) with | true => 1 | false => 4 := by
    rw [hv]
    refine (congrArg₂ (· + ·) (ite_eq_right Bool.false_ne_true) (FinDist.expect_pure _ _)).trans ?_
    simp only [zero_add, one_mul]
    refine congrArg _ (funext fun a => ?_)
    change Bool at a
    cases a
    · exact (FinDist.expect_pure _ _).trans (h0 4)
    · exact (FinDist.expect_pure _ _).trans (h0 1)
  rw [teamValue, FinDist.expect_pure, hv]
  refine (congrArg₂ (· + ·) (ite_eq_right Bool.false_ne_true) (FinDist.expect_pure _ _)).trans ?_
  simp only [zero_add, one_mul]
  refine congrArg _ (funext fun a => ?_)
  change Bool at a
  cases a
  · exact (FinDist.expect_pure _ _).trans (h0 0)
  · exact (FinDist.expect_pure _ _).trans h1

/-- The driver goes on with chance 2/3. -/
def lot : Profile sig ℚ := fun _ _ => ⟨[(true, 2 / 3), (false, 1 / 3)]⟩

/-- The rule with lots is a policy. -/
theorem lot_isPolicy : lot.IsPolicy := by
  constructor
  · rintro _ _ a -
    change Bool at a
    cases a
    exacts [.tail _ (.head _), .head _]
  · intro _ _ _
    norm_num [lot, FinDist.IsProb, FinDist.NonNeg, FinDist.mass]

end Driver

/-- **Lots can be better if a member of the team meets the same information twice**: the driver gets
4/3 with lots, and 1 or 0 without. -/
theorem not_LotsNeverBetter : ¬ LotsNeverBetter := fun h => by
  obtain ⟨π, hπ, -, hpure, hbest⟩ := h Driver.sig Driver.St Driver.road (fun _ => true)
    (fun _ => 1) (fun _ => 0) (fun _ => 1) Driver.worth (FinDist.pure (.cross false)) Driver.lot
    Driver.road_wf (FinDist.isProb_pure _) Driver.lot_isPolicy fun _ _ => List.cons_ne_nil _ _
  have h1 := hbest Driver.lot Driver.lot_isPolicy fun _ h => Bool.noConfusion h
  obtain ⟨a, -, ha⟩ := hpure () () rfl
  rw [Driver.value_eq hπ.onMenu, Driver.value_eq Driver.lot_isPolicy.onMenu, ha] at h1
  change Bool at a
  cases a <;> norm_num [Driver.lot, FinDist.expect, FinDist.pure] at h1

/-! ## To act is to show what is wanted -/

namespace Shown

/-- The states: the wish, which only the person sees; the button that was pressed; and what the
robot got.  The things are `true` and `false`, and `true` is the comfortable button. -/
inductive St
  /-- The start, when only the person knows the wish.

  * `θ`: the wish -/
  | wish (θ : Bool)
  /-- The person has pressed a button.

  * `θ`, `button`: the wish and the button -/
  | pressed (θ button : Bool)
  /-- The end.

  * `θ`, `button`, `got`: the wish, the button and what the robot got -/
  | done (θ button got : Bool)

/-- Two players: the person (`false`) and the robot (`true`), one kind of event each, and two
actions each. -/
def sig : GameSig where
  M := Bool
  E := Bool
  B := Bool
  A := Bool
  kind := fun _ => .player
  owner := fun e => e
  menu := fun _ _ => [true, false]

/-- The model: the person is shown the wish and presses a button, the robot is shown the button and
gets one thing. -/
def room : EventGameForm sig St ℚ where
  info := fun
    | false, .wish θ => θ
    | true, .pressed _ button => button
    | _, _ => false
  pre := fun
    | .wish θ => FinDist.pure (false, .wish θ)
    | .pressed θ button => FinDist.pure (true, .pressed θ button)
    | .done _ _ _ => ⟨[]⟩
  land := fun _ y a => match y with
    | .wish θ => FinDist.pure (.pressed θ a)
    | .pressed θ button => FinDist.pure (.done θ button a)
    | .done θ button got => FinDist.pure (.done θ button got)
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun
    | .wish _ => 2
    | .pressed _ _ => 1
    | .done _ _ _ => 0

/-- What both want: 3 if the right thing was got, and 1 for the comfortable button.

The argument is the state; the result is the number, 0 before the end. -/
def score : St → ℚ
  | .done θ button got => (if button then 1 else 0) + if got = θ then 3 else 0
  | _ => 0

/-- Both wishes are alike likely. -/
def start : FinDist ℚ St := ⟨[(.wish true, 1 / 2), (.wish false, 1 / 2)]⟩

/-- A pair of rules without lots.

* `p`: the button that the person presses for each wish
* `r`: the thing that the robot gets for each button

The result is the profile. -/
def rules (p r : Bool → Bool) : Profile sig ℚ := fun e i =>
  FinDist.pure (match (e : Bool) with | true => r i | false => p i)

/-- The mean of what both get from a pair of rules.

* `p`: the button that the person presses for each wish
* `r`: the thing that the robot gets for each button

The result is a number. -/
def pairValue (p r : Bool → Bool) : ℚ :=
  1 / 2 * score (.done true (p true) (r (p true)))
    + 1 / 2 * score (.done false (p false) (r (p false)))

/-- The rank falls with each move. -/
theorem room_rankLaw : room.RankLaw := by
  rintro ⟨x, e, y, a, x'⟩ ⟨h1, -, h2⟩
  rcases x with θ | ⟨θ, i⟩ | ⟨θ, i, g⟩
  · obtain rfl : y = St.wish θ := congrArg Prod.snd (FinDist.Charges.of_pure h1)
    rw [FinDist.Charges.of_pure h2]; simp [room]
  · obtain rfl : y = St.pressed θ i := congrArg Prod.snd (FinDist.Charges.of_pure h1)
    rw [FinDist.Charges.of_pure h2]; simp [room]
  · obtain ⟨q, hq, -⟩ := h1; exact absurd hq List.not_mem_nil

/-- **The value of a pair in the model** is `pairValue`.

* `p`: the button that the person presses for each wish
* `r`: the thing that the robot gets for each button

The result is the equality. -/
theorem teamValue_rules (p r : Bool → Bool) :
    teamValue room (fun _ => 1) (fun _ => 0) (fun _ => 1) score start (rules p r)
      = pairValue p r := by
  have hπ : (rules p r).OnMenu := fun e i a _ => by
    change Bool at a
    cases a
    exacts [.tail _ (.head _), .head _]
  have hv := value_step room (fun _ => 1) (fun _ => 0) (fun _ => 1) score room_rankLaw hπ
  have h0 : ∀ θ i g, room.linValue (fun _ => 1) (room.lift (rules p r)) (fun _ => 0) (fun _ => 1)
      score (.done θ i g) = score (.done θ i g) := fun θ i g => by
    rw [hv]; simp [room, EventGameForm.isTerminal, FinDist.expect]
  have h1 : ∀ θ i, room.linValue (fun _ => 1) (room.lift (rules p r)) (fun _ => 0) (fun _ => 1)
      score (.pressed θ i) = score (.done θ i (r i)) := fun θ i => by
    rw [hv]
    refine (congrArg₂ (· + ·) (ite_eq_right Bool.false_ne_true) (FinDist.expect_pure _ _)).trans ?_
    refine (zero_add _).trans ((FinDist.expect_pure _ _).trans ((FinDist.expect_pure _ _).trans ?_))
    rw [one_mul, zero_add, one_mul]; exact h0 _ _ _
  have h2 : ∀ θ, room.linValue (fun _ => 1) (room.lift (rules p r)) (fun _ => 0) (fun _ => 1)
      score (.wish θ) = score (.done θ (p θ) (r (p θ))) := fun θ => by
    rw [hv]
    refine (congrArg₂ (· + ·) (ite_eq_right Bool.false_ne_true) (FinDist.expect_pure _ _)).trans ?_
    refine (zero_add _).trans ((FinDist.expect_pure _ _).trans ((FinDist.expect_pure _ _).trans ?_))
    rw [one_mul, zero_add, one_mul]; exact h1 _ _
  simp [teamValue, start, FinDist.expect, h2, pairValue]

/-- **If the robot's rule does not read the button**, the person's best answer is the comfortable
button for both wishes.

* `g`: the thing that the robot gets in any case
* `p`: the rule of the person
* `hp`: the hypothesis that it is a best answer
* `θ`: the wish

The result is that the person always presses the comfortable button. -/
theorem comfortable_if_fixed (g : Bool) (p : Bool → Bool)
    (hp : ∀ p', pairValue p' (fun _ => g) ≤ pairValue p fun _ => g) : ∀ θ, p θ = true := by
  revert g p; decide +kernel

/-- **In every best pair** the person presses the other button for one wish and only one, the robot
always gets the right thing, and the value is 7/2.

* `p`: the rule of the person
* `r`: the rule of the robot
* `h`: the hypothesis that no pair is better

The result is these three facts. -/
theorem best_pair_shows (p r : Bool → Bool) (h : ∀ p' r', pairValue p' r' ≤ pairValue p r) :
    p true ≠ p false ∧ (∀ θ, r (p θ) = θ) ∧ pairValue p r = 7 / 2 := by
  revert p r; decide +kernel

/-- **With a rule of the robot that does not read the button the best value is 5/2.**

* `g`: the thing that the robot gets in any case
* `p`: the rule of the person

The result is that no rule of the person gives more, and that the comfortable button gives it. -/
theorem fixed_value : ∀ g p, pairValue p (fun _ => g) ≤ 5 / 2 ∧
    pairValue (fun _ => true) (fun _ => g) = 5 / 2 := by
  decide +kernel

end Shown

end SafeAgents.CIRL

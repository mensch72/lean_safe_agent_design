import SafeAgents.Models.Discount
import Trial.CIRL.VersionsBeliefOnly

/-!
# Two buttons: a small assistance game in which the plain belief errs twice

Somebody else presses one of two buttons, each with chance 1/2, whatever the label.  The utility of
the label `true` counts on only after the button `true`, that of the label `false` only after the
button `false`.  The buttons lead to one end or to two (`game`).

* `wf`, `press_policy`, `closed`: the hypotheses of `alike_of_right`, but for `LandingTells`.
* `beliefValue_start`, `labelMean_start`: the value at the start that is read from the plain belief,
  and the right one, for all rewards, all values of the ends and all beliefs.

What follows from the two formulas is in `VersionsBeliefEx.lean`.
-/

namespace SafeAgents.CIRL.TwoButtons

open EventGameForm

/-- The signature: one person with two buttons.

The result is a signature. -/
def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Bool
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [true, false]

/-- **The event game form**: `none` is the start, `some i` an end.

* `tell`: whether the end tells which button was pressed

The result is an event game form with one move. -/
def game (tell : Bool) : EventGameForm sig (Option Bool) ℚ (WaitLaw ℚ) where
  info := fun _ _ => ()
  pre := fun
    | none => ⟨[(((), none), 1)]⟩
    | some _ => ⟨[]⟩
  land := fun _ _ a => FinDist.pure (some (tell && a))
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun
    | none => 1
    | some _ => 0

/-- The AI player owns no move.

* `_m`: the mover (not used)

The result is `false`. -/
def own (_m : sig.M) : Bool := false

/-- What the person does, whatever the label: each button with chance 1/2.

* `_θ`: the label (not used)

The result is a behaviour at each state. -/
def press (_θ : Bool) : StatePolicy sig (Option Bool) ℚ := fun _ _ =>
  (⟨[(true, 1 / 2), (false, 1 / 2)]⟩ : FinDist ℚ Bool)

/-- A rule of the AI player.  It is never used, as the AI player owns no move.

The result is the rule that takes the first action. -/
def rule : FinDist ℚ Bool → sig.E → sig.B → FinDist ℚ sig.A := fun _ _ _ =>
  (FinDist.pure true : FinDist ℚ Bool)

/-- The button that a move presses.

* `m`: the move

The result is `true` or `false`. -/
def pressed (m : Move sig (Option Bool)) : Bool := m.a

/-- The utilities: discount 1, no rewards, and the utility of a label counts on only after the
button with its name.

The result is the family of the two utilities. -/
def goals : UtilFamily sig (Option Bool) ℚ (WaitLaw ℚ) Bool :=
  UtilFamily.ofMeanings (fun _ => True) fun θ =>
    ⟨fun _ => 0, fun m => if pressed m = θ then 1 else 0, fun _ => 0, fun _ => 1⟩

/-- The two labels held equally possible.

The result is a weighted list. -/
def even : FinDist ℚ Bool := ⟨[(true, 1 / 2), (false, 1 / 2)]⟩

/-! ### The hypotheses of the claim -/

/-- The event game form is well formed.

* `tell`: whether the end tells which button was pressed

The result is `(game tell).WF`. -/
theorem wf (tell : Bool) : (game tell).WF where
  pre_nonneg := by
    rintro (_ | _) p hp
    · obtain rfl := List.mem_singleton.1 hp
      exact zero_le_one
    · exact absurd hp List.not_mem_nil
  pre_mass := by
    rintro (_ | _)
    · right; simp [FinDist.mass, game]
    · left; rfl
  menu_ok := fun _ _ _ => ⟨by simp [menuAt, game, sig], by simp [menuAt, game, sig]⟩
  chance_forced := fun _ _ _ h => by cases h
  land_prob := fun _ _ _ _ _ => FinDist.isProb_pure _
  rank_lt := by
    rintro ⟨_ | _, e, y, a, x'⟩ ⟨hp, _, hx⟩
    · obtain ⟨w, hw, -⟩ := hx
      have h1 := List.mem_singleton.1 hw
      have h2 : x' = some (tell && a) := congrArg Prod.fst h1
      subst h2
      exact Nat.zero_lt_one
    · obtain ⟨w, hw, -⟩ := hp
      exact absurd hw List.not_mem_nil
  hold_wf := fun _ _ => WaitLaw.none_wf

/-- Each button is on the menu.

* `a`: the button

The result is that it is in the list of the two buttons. -/
theorem mem_buttons (a : Bool) : a ∈ [true, false] := by cases a <;> simp

/-- The person's behaviour is a policy at the draws, for each label.

* `tell`: whether the end tells which button was pressed
* `θ`: the label

The result is `(press θ).IsPolicyAtDraws (game tell)`. -/
theorem press_policy (tell : Bool) (θ : Bool) : (press θ).IsPolicyAtDraws (game tell) where
  onMenu := fun _ _ a _ => mem_buttons a
  prob := fun _ _ _ _ => ⟨by
      intro p hp
      have h1 : p ∈ ([(true, 1 / 2), (false, 1 / 2)] : List (Bool × ℚ)) := hp
      rcases List.mem_pair.1 h1 with rfl | rfl <;> norm_num, by
      change (1 / 2 + (1 / 2 + 0) : ℚ) = 1
      norm_num⟩

/-- No behaviour has a negative weight.

* `θ`: the label
* `e`: the kind of the event
* `y`: the state in which it happens

The result is `(press θ e y).NonNeg`. -/
theorem press_nonNeg (θ : Bool) (e : sig.E) (y : Option Bool) : (press θ e y).NonNeg := by
  intro p hp
  have h1 : p ∈ ([(true, 1 / 2), (false, 1 / 2)] : List (Bool × ℚ)) := hp
  rcases List.mem_pair.1 h1 with rfl | rfl <;> norm_num

/-- The mean over what the person does.

* `θ`: the label
* `e`: the kind of the event
* `y`: the state in which it happens
* `f`: a function of the button

The result is half of the one value plus half of the other. -/
theorem expect_press (θ : Bool) (e : sig.E) (y : Option Bool) (f : Bool → ℚ) :
    (press θ e y).expect f = 1 / 2 * f true + 1 / 2 * f false := by
  change (1 / 2 * f true + (1 / 2 * f false + 0) : ℚ) = _
  rw [add_zero]

/-- What the person does is no evidence: each button has the same chance under each label.

* `m`: the move
* `θ`: the label

The result is that the likelihood of the move is 1/2. -/
theorem lik_eq (m : Move sig (Option Bool)) (θ : Bool) : lik own press m θ = 1 / 2 := by
  have h1 : lik own press m θ = (press θ m.e m.y).weight m.a := ite_eq_right (by simp [own])
  rw [h1, FinDist.weight_eq_expect]
  have h2 := expect_press θ m.e m.y fun a => if a = pressed m then 1 else 0
  have h3 : ((press θ m.e m.y).expect fun a => if a = m.a then (1 : ℚ) else 0)
      = (press θ m.e m.y).expect fun a : Bool => if a = pressed m then (1 : ℚ) else 0 := rfl
  rw [h3, h2]
  cases pressed m <;> norm_num

/-- The rule chooses from the menus.

The result is `RuleOnMenu rule`. -/
theorem rule_onMenu : RuleOnMenu rule := fun _ _ _ a _ => mem_buttons a

/-- The beliefs without negative weights are closed under the moves that can come next.

* `tell`: whether the end tells which button was pressed

The result is that the set of the situations with such a belief is closed. -/
theorem closed (tell : Bool) :
    Closed (game tell) own (postFilter own press) press rule fun _ b => b.toFinsupp.NonNeg :=
  ⟨fun _ _ h => h, fun _ m h _ => nonNeg_normalise (nonNeg_reweight h fun θ => by
    rw [lik_eq m θ]; norm_num)⟩

/-! ### The two values -/

variable (tell : Bool) (r : Bool → Move sig (Option Bool) → ℚ) (f : Bool → Option Bool → ℚ)

/-- The mean of a function of the label under a belief, normalised.

* `b`: the belief
* `g`: the function

The result is a rational number. -/
def mean (b : FinDist ℚ Bool) (g : Bool → ℚ) : ℚ := (Mind.normalise b).expect g

/-- The belief after a move is the belief before it.

* `b`: the belief before the move
* `hb`: the hypothesis that it is a measure without negative weights
* `m`: the move
* `g`: a function of the label

The result is the equation for the mean of the function; the mean of 1 is 1, but for the empty
belief, where it is 0. -/
theorem mean_after {b : FinDist ℚ Bool} (hb : b.toFinsupp.NonNeg) (m : Move sig (Option Bool))
    (g : Bool → ℚ) : mean ((postFilter own press).upd b m) g = mean b g / mean b fun _ => 1 := by
  have h1 := plain_after (postFilter_isPlain own press) (μ := b) hb m g
  have h2 : lik own press m = fun _ => (1 / 2 : ℚ) := funext (lik_eq m)
  have h3 : ((Mind.normalise b).expect fun θ => (1 / 2 : ℚ) * g θ) = 1 / 2 * mean b g :=
    FinDist.expect_const_mul _ _ _
  have h4 : ((Mind.normalise b).expect fun _ => (1 / 2 : ℚ)) = 1 / 2 * mean b fun _ => 1 := by
    rw [mean, ← FinDist.expect_const_mul]
    simp only [mul_one]
  refine h1.trans ?_
  rw [h2]
  refine (congrArg₂ (· / ·) h3 h4).trans ?_
  exact mul_div_mul_left _ _ (by norm_num)

/-- The mean over the move that comes next at the start.

* `tell`: whether the end tells which button was pressed
* `b`: the belief
* `Φ`: a function of the move

The result is half of the one value plus half of the other, times the mean of 1. -/
theorem expect_start (b : FinDist ℚ Bool) (Φ : Move sig (Option Bool) → ℚ) :
    (((game tell).pre none).expect fun p =>
        (beliefPolicy (game tell) own (postFilter own press) press rule p.1
          (p.2, (b, none))).expect fun a =>
            ((game tell).land p.1 p.2 a).expect fun x' => Φ ⟨none, p.1, p.2, a, x'⟩)
      = (mean b fun _ => 1) * (1 / 2 * Φ ⟨none, (), none, true, some tell⟩
          + 1 / 2 * Φ ⟨none, (), none, false, some false⟩) := by
  have h0 : ∀ g : sig.E × Option Bool → ℚ, ((game tell).pre none).expect g = g ((), none) :=
    fun g => by
      change (1 * g ((), none) + 0 : ℚ) = _
      ring
  have h1 : beliefPolicy (game tell) own (postFilter own press) press rule () (none, (b, none))
      = (Mind.normalise b).bind fun θ => press θ () none := ite_eq_right (by simp [own])
  have h2 : ∀ a : Bool, ((game tell).land () none a).expect
      (fun x' => Φ ⟨none, (), none, a, x'⟩) = Φ ⟨none, (), none, a, some (tell && a)⟩ := fun a =>
    FinDist.expect_pure _ _
  have h3 : ∀ θ : Bool, ((press θ () none).expect fun a =>
      ((game tell).land () none a).expect fun x' => Φ ⟨none, (), none, a, x'⟩)
      = 1 / 2 * Φ ⟨none, (), none, true, some tell⟩
          + 1 / 2 * Φ ⟨none, (), none, false, some false⟩ := fun θ => by
    refine (expect_press θ () none _).trans ?_
    rw [h2, h2, Bool.and_true, Bool.and_false]
  rw [h0]
  simp only [h1]
  rw [FinDist.expect_bind]
  simp only [h3]
  rw [mean, ← FinDist.expect_mul_const]
  simp only [one_mul]

/-- The value of an end that is read from the belief.

* `tell`: whether the end tells which button was pressed
* `r`, `f`: the rewards and the values of the ends, for each label
* `b`: the belief
* `hb`: the hypothesis that it is a measure without negative weights
* `i`: the end
* `s`: the source of the last move, which is not read

The result is the mean over the labels of the value of the end. -/
theorem beliefValue_end {b : FinDist ℚ Bool} (hb : b.toFinsupp.NonNeg) (i : Bool)
    (s : Option Bool) :
    beliefValue (game tell) (withRewards goals r f) own (postFilter own press) press rule
        (some i, (b, s)) = mean b fun θ => f θ (some i) := by
  refine (beliefValue_step_plain (game tell) (withRewards goals r f) (wf tell).rank_lt
    (fun θ => (press_policy tell θ).onMenu) rule_onMenu (postFilter_isPlain own press) (some i) s
    hb).trans ?_
  refine (congrArg₂ (· + ·) (ite_eq_left rfl) ?_).trans (add_zero _)
  rfl

/-- The value of an end for a label.

* `tell`: whether the end tells which button was pressed
* `r`, `f`: the rewards and the values of the ends, for each label
* `θ`: the label
* `b`: the belief, which is not read
* `i`: the end
* `s`: the source of the last move, which is not read

The result is the value that `f` gives. -/
theorem memValue_end (θ : Bool) (b : FinDist ℚ Bool) (i : Bool) (s : Option Bool) :
    memValue (game tell) (withRewards goals r f) own (postFilter own press) press rule θ
        (some i, (b, s)) = f θ (some i) := by
  refine (memValue_step (game tell) (wf tell).rank_lt (withRewards goals r f) own
    (postFilter own press) (fun θ => (press_policy tell θ).onMenu) rule_onMenu θ (some i) b
    s).trans ?_
  refine (congrArg₂ (· + ·) (ite_eq_left rfl) ?_).trans (add_zero _)
  rfl

/-- What the move that presses `a` leaves for the later utility of a label: 1 after the button
with its name, else 0.

* `a`: the button
* `θ`: the label

The result is a rational number. -/
def left (a θ : Bool) : ℚ := if a = θ then 1 else 0

/-- **The value at the start that is read from the belief**: after each button the mean of what is
left is multiplied by the mean of the later values.

* `tell`: whether the end tells which button was pressed
* `r`, `f`: the rewards and the values of the ends, for each label
* `b`: the belief
* `hb`: the hypothesis that it is a measure without negative weights
* `s`: the source of the last move, which is not read

The result is the formula, with `N` for the mean of 1. -/
theorem beliefValue_start {b : FinDist ℚ Bool} (hb : b.toFinsupp.NonNeg) (s : Option Bool) :
    beliefValue (game tell) (withRewards goals r f) own (postFilter own press) press rule
        (none, (b, s)) = (mean b fun _ => 1) *
      (1 / 2 * ((mean b fun θ => r θ ⟨none, (), none, true, some tell⟩) / (mean b fun _ => 1)
          + mean b (left true) / (mean b fun _ => 1)
            * ((mean b fun θ => f θ (some tell)) / mean b fun _ => 1))
        + 1 / 2 * ((mean b fun θ => r θ ⟨none, (), none, false, some false⟩) / (mean b fun _ => 1)
          + mean b (left false) / (mean b fun _ => 1)
            * ((mean b fun θ => f θ (some false)) / mean b fun _ => 1))) := by
  have hc : ∀ m : Move sig (Option Bool),
      (((postFilter own press).upd b m) : FinDist ℚ Bool).toFinsupp.NonNeg := fun m =>
    nonNeg_normalise (nonNeg_reweight hb fun θ => by rw [lik_eq m θ]; norm_num)
  refine (beliefValue_step_plain (game tell) (withRewards goals r f) (wf tell).rank_lt
    (fun θ => (press_policy tell θ).onMenu) rule_onMenu (postFilter_isPlain own press) none s
    hb).trans ?_
  refine (congrArg₂ (· + ·) (ite_eq_right (by simp [isTerminal, game])) ((expect_start tell b
    fun m => (mean ((postFilter own press).upd b m) fun θ => 1 * r θ m)
      + mean ((postFilter own press).upd b m) (onWeight (game tell) (withRewards goals r f) m)
        * beliefValue (game tell) (withRewards goals r f) own (postFilter own press) press rule
          (m.dst, ((postFilter own press).upd b m, none))))).trans ?_
  rw [zero_add]
  have h1 : ∀ m, onWeight (game tell) (withRewards goals r f) m = left (pressed m) := fun m =>
    funext fun θ => one_mul _
  simp only [h1, beliefValue_end tell r f (hc _), mean_after hb, one_mul]
  rfl

/-- **The right value at the start**: after each button the mean, over the labels, of the products.

* `tell`: whether the end tells which button was pressed
* `r`, `f`: the rewards and the values of the ends, for each label
* `b`: the belief
* `hb`: the hypothesis that it is a measure without negative weights
* `s`: the source of the last move, which is not read

The result is the formula, with `N` for the mean of 1. -/
theorem labelMean_start {b : FinDist ℚ Bool} (hb : b.toFinsupp.NonNeg) (s : Option Bool) :
    labelMean (game tell) (withRewards goals r f) own (postFilter own press) press rule
        (none, (b, s)) = (mean b fun _ => 1) *
      (1 / 2 * ((mean b fun θ => r θ ⟨none, (), none, true, some tell⟩
          + left true θ * f θ (some tell)) / mean b fun _ => 1)
        + 1 / 2 * ((mean b fun θ => r θ ⟨none, (), none, false, some false⟩
          + left false θ * f θ (some false)) / mean b fun _ => 1)) := by
  refine (labelMean_step (game tell) (withRewards goals r f) (wf tell).rank_lt
    (fun θ => (press_policy tell θ).onMenu) press_nonNeg rule_onMenu (postFilter_isPlain own press)
    none s hb).trans ?_
  refine (congrArg₂ (· + ·) (ite_eq_right (by simp [isTerminal, game])) ((expect_start tell b
    fun m => mean ((postFilter own press).upd b m) fun θ => 1 * r θ m
      + onWeight (game tell) (withRewards goals r f) m θ
        * memValue (game tell) (withRewards goals r f) own (postFilter own press) press rule θ
          (m.dst, ((postFilter own press).upd b m, none))))).trans ?_
  rw [zero_add]
  have h1 : ∀ m, onWeight (game tell) (withRewards goals r f) m = left (pressed m) := fun m =>
    funext fun θ => one_mul _
  simp only [h1, memValue_end tell r f, mean_after hb, one_mul]
  rfl

end SafeAgents.CIRL.TwoButtons

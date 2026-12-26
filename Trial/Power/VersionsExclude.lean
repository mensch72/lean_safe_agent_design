import SafeAgents.AxiomPool.OthersGames
import SafeAgents.AxiomPool.Channels
import SafeAgents.Power.WholeAggRule

/-!
# Two people whose goals exclude each other, or do not

The power of all reads two numbers for each player: how many humans the player stands for, and the
power that this player has alone while the others behave as expected. Whether two people can attain
their goals at the same time is not among these numbers. This file gives an example with two people
and lamps. Each of them wants a lamp to be on or to be off, and expects the other to do nothing.

* `twoLamps`: each of the two has a lamp of their own.
* `either`: there is only one lamp. Each of them can set it if the other does nothing.

In both rounds, and for both people, the situation of one person alone is the same menu
(`ownMenu_twoLamps`, `ownMenu_either`). So each metric of one person's menu gives the same two
numbers, and each rule that reads only these numbers gives the same power of all
(`same_group_power`). With two lamps all pairs of goals can be attained together; with one lamp two
different goals never can (`both_twoLamps`, `both_either`).

What differs is the menu of the two as one agent who decides for both. Its power is `log₂ 5 / ζ`
with two lamps and `log₂ 3 / ζ` with one lamp, and each person alone has `log₂ 3 / ζ`
(`group_twoLamps`, `group_either`, `own_lampMenu`).
-/

namespace SafeAgents

namespace Pool

open WholeAgg

variable {Ω Γ : Type} [Fintype Ω]

/-! ### What one person sees, and what two people attain together -/

/-- **the menu of one person**: the person knows how the other is expected to act, and sees only
one feature of the outcome.

* `Ω`, `Γ`: the outcomes; the values of the feature (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `D`: the round of two people
* `see`: the feature of each outcome that this person's goals are about
* `b`: the expected chance of each act of the other

The result is the menu on the values of the feature whose options are the person's acts. -/
noncomputable def Duel.ownMenu (D : Duel Ω) (see : Ω → Γ) (b : D.Other → ℝ) : Menu Γ :=
  (D.against b).garble (mergeBy see)

open Classical in
/-- **the chance that two people both attain their goals.**

* `Ω`, `Γ`: the outcomes; the values of the two features (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `D`: the round of two people
* `see`, `see'`: the feature that the first person's goals are about, and that of the second
* `g`, `g'`: the goal of the first person and the goal of the second, each a value of the feature
* `i`, `j`: the act of the first person and the act of the second

The result is the chance that both features have the wanted values. -/
noncomputable def Duel.bothChance (D : Duel Ω) (see see' : Ω → Γ) (g g' : Γ) (i : D.Own)
    (j : D.Other) : ℝ :=
  ∑ ω, D.law i j ω * if see ω = g ∧ see' ω = g' then 1 else 0

/-- the menu of one person in a round in which the acts fix the outcome, if the other is sure to
do a certain act.

* `Ω`, `Γ`, `A`, `B`: the outcomes; the values of the feature; the acts of the person; the acts of
  the other (implicit)
* `[Fintype Ω]`, `[Fintype A]`, `[Nonempty A]`, `[Fintype B]`, `[Nonempty B]`: these sets are
  finite; there is an act for each of the two
* `[DecidableEq Γ]`: equality of values of the feature can be decided
* `f`: the outcome of each pair of acts
* `see`: the feature that the person's goals are about
* `b`: the expected chance of each act of the other
* `j`: the act that the other is sure to do
* `hj`, `h0`: it has the chance 1; every other act has the chance 0
* `i`: an act of the person
* `y`: a value of the feature

The result is the equation for the chance of `y`. -/
theorem Duel.ownMenu_fixed [DecidableEq Γ] {A B : Type} [Fintype A] [Nonempty A] [Fintype B]
    [Nonempty B] (f : A → B → Ω) (see : Ω → Γ) {b : B → ℝ} {j : B} (hj : b j = 1)
    (h0 : ∀ j', j' ≠ j → b j' = 0) (i : A) (y : Γ) :
    ((Duel.fixed A B f).ownMenu see b).law i y = if y = see (f i j) then 1 else 0 := by
  classical
  have e1 : ∀ ω, ((Duel.fixed A B f).against b).law i ω = if ω = f i j then 1 else 0 := by
    intro ω
    rw [Duel.against_fixed, Finset.sum_eq_single j (fun j' _ h => by rw [h0 j' h, zero_mul])
      (fun h => absurd (Finset.mem_univ j) h), hj, one_mul]
  show ∑ ω, ((Duel.fixed A B f).against b).law i ω * mergeBy see ω y = _
  rw [Finset.sum_congr rfl fun ω _ => congrArg (· * mergeBy see ω y) (e1 ω),
    Finset.sum_eq_single (f i j) (fun ω _ h => by rw [ite_eq_right h, zero_mul])
      fun h => absurd (Finset.mem_univ _) h, ite_eq_left rfl, one_mul]
  by_cases h : y = see (f i j)
  · simp [mergeBy, h]
  · simp [mergeBy, h, Ne.symm h]

/-- the chance that both attain their goals, in a round in which the acts fix the outcome.

* `Ω`, `Γ`, `A`, `B`: the outcomes; the values of the features; the acts of the first person; the
  acts of the second (implicit)
* `[Fintype Ω]`, `[Fintype A]`, `[Nonempty A]`, `[Fintype B]`, `[Nonempty B]`: these sets are
  finite; there is an act for each of the two
* `[DecidableEq Γ]`: equality of values of the features can be decided
* `f`: the outcome of each pair of acts
* `see`, `see'`: the feature that the first person's goals are about, and that of the second
* `g`, `g'`: the two goals
* `i`, `j`: the two acts

The result is the equation: 1 if the outcome shows both values, else 0. -/
theorem Duel.bothChance_fixed [DecidableEq Γ] {A B : Type} [Fintype A] [Nonempty A] [Fintype B]
    [Nonempty B] (f : A → B → Ω) (see see' : Ω → Γ) (g g' : Γ) (i : A) (j : B) :
    (Duel.fixed A B f).bothChance see see' g g' i j
      = if see (f i j) = g ∧ see' (f i j) = g' then 1 else 0 := by
  have e1 : ∀ ω, ω ≠ f i j → (Duel.fixed A B f).law i j ω = 0 := fun ω h => ite_eq_right h
  have e2 : (Duel.fixed A B f).law i j (f i j) = 1 := ite_eq_left rfl
  unfold Duel.bothChance
  rw [Finset.sum_eq_single (f i j) (fun ω _ h => by rw [e1 ω h, zero_mul])
    fun h => absurd (Finset.mem_univ _) h, e2, one_mul]
  split_ifs <;> rfl

/-! ### The two rounds -/

/-- **the round in which each of the two has a lamp of their own.** An act sets the own lamp on or
off, or it does nothing; a lamp that nobody touches is on.

The result is the round; an end state says for each of the two lamps whether it is on. -/
noncomputable def twoLamps : Duel (Bool × Bool) :=
  Duel.fixed (Option Bool) (Option Bool) fun i j => (i.elim true id, j.elim true id)

/-- **what one person has before them who can set one lamp**: the options are to set it on, to set
it off, or to do nothing, and then it is on.

The result is a menu whose ends say whether the lamp is on. -/
noncomputable def lampMenu : Menu Bool where
  Opt := Option Bool
  law := fun i y => if y = i.elim true id then 1 else 0

/-- the menu of one lamp is sound.

The result says that its laws are probability laws. -/
theorem ok_lampMenu : lampMenu.Ok := fun i =>
  ⟨fun y => ite_nonneg zero_le_one le_rfl, by
    show ∑ y : Bool, (if y = i.elim true id then (1 : ℝ) else 0) = 1
    simp⟩

/-- the person can bring about both states of the lamp.

* `y`: the state

The result is the equation: the greatest chance of `y` is 1. -/
theorem reach_lampMenu (y : Bool) : lampMenu.reach y = 1 :=
  reach_eq_one ok_lampMenu ⟨(some y : Option Bool), ite_eq_left rfl⟩

/-- **with two lamps each person has the menu of one lamp** if the other is expected to do nothing.

The result is the conjunction of the equations for the first person and for the second. -/
theorem ownMenu_twoLamps : twoLamps.ownMenu Prod.fst passes = lampMenu ∧
    twoLamps.swap.ownMenu Prod.snd passes = lampMenu := by
  have h0 : ∀ j' : Option Bool, j' ≠ none → passes j' = 0 := by
    rintro (_ | _) h
    · exact absurd rfl h
    · rfl
  constructor
  · exact congrArg (fun l => (⟨Option Bool, l⟩ : Menu Bool)) (funext fun i => funext fun y =>
      Duel.ownMenu_fixed (fun i j : Option Bool => (i.elim true id, j.elim true id)) Prod.fst
        (b := passes) (j := none) rfl h0 i y)
  · exact congrArg (fun l => (⟨Option Bool, l⟩ : Menu Bool)) (funext fun j => funext fun y =>
      Duel.ownMenu_fixed (fun j i : Option Bool => (i.elim true id, j.elim true id)) Prod.snd
        (b := passes) (j := none) rfl h0 j y)

/-- **with one lamp each person has the same menu** if the other is expected to do nothing.

The result is the conjunction of the equations for the first person and for the second. -/
theorem ownMenu_either : either.ownMenu id passes = lampMenu ∧
    either.swap.ownMenu id passes = lampMenu := by
  have h0 : ∀ j' : Option Bool, j' ≠ none → passes j' = 0 := by
    rintro (_ | _) h
    · exact absurd rfl h
    · rfl
  constructor
  · refine congrArg (fun l => (⟨Option Bool, l⟩ : Menu Bool)) (funext fun i => funext fun y =>
      (Duel.ownMenu_fixed (fun i j : Option Bool => i.elim (j.elim true id) id) id
        (b := passes) (j := none) rfl h0 i y).trans ?_)
    cases i <;> rfl
  · refine congrArg (fun l => (⟨Option Bool, l⟩ : Menu Bool)) (funext fun j => funext fun y =>
      (Duel.ownMenu_fixed (fun j i : Option Bool => i.elim (j.elim true id) id) id
        (b := passes) (j := none) rfl h0 j y).trans ?_)
    cases j <;> rfl

/-- **the power of all is the same in the two rounds**, for every metric of one person's menu and
every rule that reads two numbers for each player.

* `X`: the metric of one person's menu
* `Φ`: the rule: a number for each list of pairs (number of humans, power)
* `n₁`, `n₂`: how many humans the first player and the second stand for

The result is the equation of the powers of all. -/
theorem same_group_power (X : Menu Bool → ℝ) (Φ : Multiset (ℝ × ℝ) → ℝ) (n₁ n₂ : ℝ) :
    Φ {(n₁, X (twoLamps.ownMenu Prod.fst passes)), (n₂, X (twoLamps.swap.ownMenu Prod.snd passes))}
      = Φ {(n₁, X (either.ownMenu id passes)), (n₂, X (either.swap.ownMenu id passes))} := by
  rw [ownMenu_twoLamps.1, ownMenu_twoLamps.2, ownMenu_either.1, ownMenu_either.2]

/-! ### Which goals can be attained together -/

/-- **with two lamps every pair of goals can be attained together.**

* `g`, `g'`: what the first person wants of the first lamp, and the second of the second lamp

The result says: some pair of acts attains both for sure. -/
theorem both_twoLamps (g g' : Bool) :
    ∃ i j, twoLamps.bothChance Prod.fst Prod.snd g g' i j = 1 :=
  ⟨(some g : Option Bool), (some g' : Option Bool),
    (Duel.bothChance_fixed (fun i j : Option Bool => (i.elim true id, j.elim true id)) Prod.fst
      Prod.snd g g' (some g) (some g')).trans (ite_eq_left ⟨rfl, rfl⟩)⟩

/-- **with one lamp two different goals can never be attained together**, not even with a small
chance.

* `g`, `g'`: what the first person wants of the lamp, and what the second wants
* `h`: they want different things
* `i`, `j`: the act of the first person and the act of the second

The result is the equation: the chance that both are attained is 0. -/
theorem both_either {g g' : Bool} (h : g ≠ g') (i : either.Own) (j : either.Other) :
    either.bothChance id id g g' i j = 0 :=
  (Duel.bothChance_fixed (fun i j : Option Bool => i.elim (j.elim true id) id) id id g g' i
    j).trans (ite_eq_right fun e => h (e.1.symm.trans e.2))

/-! ### The numbers of the note's metric -/

/-- each person alone has the power `log₂ 3 / ζ` in both rounds.

* `ζ`: the exponent of capabilities

The result is the equation for the metric of the note, with all volumes 1 and no waiting. -/
theorem own_lampMenu (ζ : ℝ) :
    noteMenu ζ (fun _ => 1) (fun _ => 1) lampMenu = 1 / ζ * Real.logb 2 3 := by
  show 1 / ζ * Real.logb 2 (goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) lampMenu) = _
  rw [count_even ζ ok_lampMenu reach_lampMenu, Real.one_rpow, Fintype.card_bool]
  norm_num

/-- **two people with two lamps have the power `log₂ 5 / ζ` as one agent** who decides for both.

* `ζ`: the exponent of capabilities

The result is the equation for the metric of the note, with all volumes 1 and no waiting. -/
theorem group_twoLamps (ζ : ℝ) :
    noteMenu ζ (fun _ => 1) (fun _ => 1) twoLamps.together = 1 / ζ * Real.logb 2 5 := by
  have hok : twoLamps.Ok := Duel.fixed_ok _
  have h : ∀ y, twoLamps.together.reach y = 1 := fun y => reach_eq_one hok.together
    ⟨((some y.1, some y.2) : Option Bool × Option Bool),
      (Duel.together_fixed (fun i j : Option Bool => (i.elim true id, j.elim true id))
        (some y.1, some y.2) y).trans (ite_eq_left rfl)⟩
  show 1 / ζ * Real.logb 2 (goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) twoLamps.together) = _
  rw [count_even ζ hok.together h, Real.one_rpow, Fintype.card_prod, Fintype.card_bool]
  norm_num

/-- **two people with one lamp have the power `log₂ 3 / ζ` as one agent**, no more than each of them
alone.

* `ζ`: the exponent of capabilities

The result is the equation for the metric of the note, with all volumes 1 and no waiting. -/
theorem group_either (ζ : ℝ) :
    noteMenu ζ (fun _ => 1) (fun _ => 1) either.together = 1 / ζ * Real.logb 2 3 := by
  have hok : either.Ok := Duel.fixed_ok _
  show 1 / ζ * Real.logb 2 (goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) either.together) = _
  rw [count_even ζ hok.together fun y => (either_reach y).2.2, Real.one_rpow, Fintype.card_bool]
  norm_num

/-- **the powers of the people do not fix their power as one agent.** No function of the two own
powers gives the power of the two as one agent in all rounds.

* `ζ`: the exponent of capabilities (implicit)
* `hζ`: it is positive
* `Φ`: a rule that reads the two own powers

The result says that the rule misses the power of the two as one agent in one of the two rounds. -/
theorem group_not_from_own {ζ : ℝ} (hζ : 0 < ζ) (Φ : ℝ → ℝ → ℝ) :
    ¬ ((let X := noteMenu ζ (fun _ : Bool => 1) fun _ => 1
        Φ (X (twoLamps.ownMenu Prod.fst passes)) (X (twoLamps.swap.ownMenu Prod.snd passes))
          = noteMenu ζ (fun _ => 1) (fun _ => 1) twoLamps.together) ∧
       (let X := noteMenu ζ (fun _ : Bool => 1) fun _ => 1
        Φ (X (either.ownMenu id passes)) (X (either.swap.ownMenu id passes))
          = noteMenu ζ (fun _ => 1) (fun _ => 1) either.together)) := by
  rintro ⟨h1, h2⟩
  simp only [ownMenu_twoLamps.1, ownMenu_twoLamps.2, group_twoLamps] at h1
  simp only [ownMenu_either.1, ownMenu_either.2, group_either] at h2
  have h3 : 1 / ζ * Real.logb 2 5 = 1 / ζ * Real.logb 2 3 := h1.symm.trans h2
  have h4 : Real.logb 2 5 = Real.logb 2 3 := mul_left_cancel₀ (one_div_pos.2 hζ).ne' h3
  have h5 : Real.logb 2 3 < Real.logb 2 5 :=
    Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  exact h5.ne' h4

end Pool

end SafeAgents

import Trial.Levels.EntityTeam

/-!
# A player that acts for a group as one: how far its power can be from the right value

Plan task 6.6 (trial, for review). Examples for `EntityTeam.lean`, where the power of the group as
one player is shown to be at least `oneValue` of the members' own powers.

* `oneValue_le_member`: the right value exceeds the power of no member by more than `(1/ξ) log₂` of
  the inverse of the share of humans for whom this member stands. So one weak member keeps it low.
* **`gap_unbounded`**: the power of the group exceeds the right value by any amount. In the round
  `onlooker N` one member chooses among `N + 1` outcomes and the other one looks on.
* **`secret_gap`**: this also happens where every member has little power. In the round `secret N`
  the acts of both members together fix the outcome, and neither act says anything about it alone.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `onlooker`, `Team.fixed`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births Pool

namespace Entity

/-- the number of humans of labelled players.

* `[Fintype I]`: `I` is finite
* `x`: a point for each index
* `I`, `X`: the players and what they have (implicit)
* `ω`: the numbers of humans, `x`: what they have

The result is the equation. -/
theorem number_players {I X : Type} [Fintype I] (ω : I → ℝ) (x : I → X) :
    number (players ω x) = ∑ i, ω i := by
  rw [number, players, Multiset.map_map]
  rfl

/-- **One weak member keeps the right value low.**

* `[Fintype I]`: `I` is finite
* `hξ`, `hω`: `0 < ξ`; `∀ (i : I), 0 < ω i`
* `I`: the members (implicit), finitely many
* `ξ`: the exponent over the humans (implicit), `hξ`: positive
* `ω`: the numbers of humans of the members (implicit), `hω`: positive
* `x`: the powers of the members
* `i`: a member

The result: the one value is at most the power of this member plus `(1/ξ) log₂ (N/ω_i)`, where `N`
is the number of all humans. -/
theorem oneValue_le_member {I : Type} [Fintype I] {ξ : ℝ} (hξ : 0 < ξ) {ω : I → ℝ}
    (hω : ∀ i, 0 < ω i) (x : I → ℝ) (i : I) :
    oneValue ξ (players ω x) ≤ x i + 1 / ξ * Real.logb 2 ((∑ j, ω j) / ω i) := by
  have : Nonempty I := ⟨i⟩
  have hm := players_peopled hω x
  have hN : 0 < ∑ j, ω j := number_players ω x ▸ number_pos hm
  refine oneValue_le_of hξ hm (c := x i) ?_
  have h1 : lowOf ξ (x i + 1 / ξ * Real.logb 2 ((∑ j, ω j) / ω i) - x i) = ω i / ∑ j, ω j := by
    have : 1 / ξ * Real.logb 2 ((∑ j, ω j) / ω i) = levelL ξ (ω i / ∑ j, ω j) := by
      rw [levelL, ← inv_div (∑ j, ω j) (ω i), Real.logb_inv]
      ring
    rw [add_sub_cancel_left, this, lowOf_levelL hξ.ne' (div_pos (hω i) hN)]
  rw [h1, number_players, mul_div_cancel₀ _ hN.ne', players, Multiset.map_map]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun j => ω j * lowOf ξ (x j - x i)) (fun j _ => (mul_pos (hω j) (lowOf_pos _ _)).le)
    (Finset.mem_univ i))
  rw [sub_self, lowOf_zero, mul_one]

/-! ### One decides, the other looks on -/

/-- **One member decides, the other looks on**: the plan of the first is the outcome, and the plan
of the other changes nothing.

* `N`: one less than the number of outcomes

The result is the team; `true` is the member that decides. -/
noncomputable def onlooker (N : ℕ) : Team Bool (Fin (N + 1)) where
  Plan := fun _ => Fin (N + 1)
  Joint := Fin (N + 1)
  asOne := fun g => g true
  law := fun j ω => if ω = j then 1 else 0

/-- the plans of this team have probability laws.

* `N`: one less than the number of outcomes

The result is `Team.Ok`. -/
theorem onlooker_ok (N : ℕ) : (onlooker N).Ok := fun (j : Fin (N + 1)) =>
  ⟨fun ω => by show (0 : ℝ) ≤ if ω = j then 1 else 0; split_ifs <;> norm_num, by
    show ∑ ω, (if ω = j then (1 : ℝ) else 0) = 1
    simp⟩

/-- the note's power of this team as one player: it attains every outcome.

* `N`: one less than the number of outcomes
* `ζ`: the exponent of capabilities, `N`: one less than the number of outcomes

The result is the equation. -/
theorem onlooker_group (ζ : ℝ) (N : ℕ) : noteMenu ζ (fun _ => 1) (fun _ => 1) (onlooker N).group =
    1 / ζ * Real.logb 2 (N + 2) := by
  have hok := (onlooker_ok N).menus.1
  have h : ∀ y, (onlooker N).group.reach y = 1 := fun (y : Fin (N + 1)) =>
    reach_eq_one hok ⟨y, by show (if y = y then (1 : ℝ) else 0) = 1; simp⟩
  rw [noteMenu, goalPower, count_even ζ hok h, Fintype.card_fin, Real.one_rpow, mul_one]
  push_cast
  congr 2
  ring

open Classical in
/-- **The belief that all follow a given tuple of plans.**

* `I`, `Ω`: the members and the outcomes (implicit)
* `T`: the team
* `g₀`: the tuple that all follow
* `g`: a tuple

The result is the probability of `g`: 1 for `g₀` and 0 for every other tuple. -/
noncomputable def Team.fixed {I Ω : Type} (T : Team I Ω) (g₀ g : ∀ j, T.Plan j) : ℝ :=
  if g = g₀ then 1 else 0

/-- it is a probability law, and a member against it chooses among the outcomes of its own plans
with those of the others.

* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `g₀`: the tuple that all follow
* `I`, `Ω`: the members and the outcomes (implicit), finitely many members
* `T`: the team, `g₀`: the tuple

The result is the pair of the two facts. -/
theorem Team.fixed_law {I Ω : Type} [Fintype I] [DecidableEq I] (T : Team I Ω)
    (g₀ : ∀ j, T.Plan j) : T.IsBelief (T.fixed g₀) ∧ ∀ i h ω,
      (T.member i (T.fixed g₀)).law h ω = T.law (T.asOne (Function.update g₀ i h)) ω := by
  have e : ∀ f : (∀ j, T.Plan j) → ℝ, ∑ g, T.fixed g₀ g * f g = f g₀ := fun f => by
    rw [Finset.sum_eq_single g₀ (fun g _ h => by rw [Team.fixed, ite_eq_right h, zero_mul])
      fun h => absurd (Finset.mem_univ g₀) h, Team.fixed, ite_eq_left rfl, one_mul]
  refine ⟨⟨fun g => ?_, ?_⟩, fun i h ω => e fun g => T.law (T.asOne (Function.update g i h)) ω⟩
  · unfold Team.fixed
    split_ifs <;> norm_num
  · have := e fun _ => 1
    simpa using this

/-- the note's power of the member that looks on: `1/ζ`, for to stay is attained, and the one
outcome that comes anyway.

* `hζ`: `0 < ζ`
* `ζ`: the exponent of capabilities (implicit), `hζ`: positive
* `N`: one less than the number of outcomes
* `g₀`: the plans that are followed

The result is the equation. -/
theorem onlooker_member {ζ : ℝ} (hζ : 0 < ζ) (N : ℕ) (g₀ : ∀ j, (onlooker N).Plan j) :
    noteMenu ζ (fun _ => 1) (fun _ => 1) ((onlooker N).member false ((onlooker N).fixed g₀)) =
      1 / ζ := by
  obtain ⟨hb, hl⟩ := (onlooker N).fixed_law g₀
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin (N + 1), y₀ = g₀ true := ⟨_, rfl⟩
  have hl' : ∀ h y, ((onlooker N).member false ((onlooker N).fixed g₀)).law h y =
      if y = y₀ then 1 else 0 := fun h y => by
    rw [hl, hy₀]
    rfl
  obtain ⟨h₀⟩ := ((onlooker N).member false ((onlooker N).fixed g₀)).ne
  have hr : ∀ y, ((onlooker N).member false ((onlooker N).fixed g₀)).reach y =
      if y = y₀ then 1 else 0 := fun y =>
    le_antisymm (Menu.reach_le fun h => (hl' h y).le) ((hl' h₀ y).ge.trans (Menu.le_reach _ y _))
  have hok := (onlooker_ok N).menus.2.2 false _ hb
  rw [noteMenu, goalPower, goalCount_step ζ _ (fun _ => zero_le_one) hok]
  have : ∑ y : Fin (N + 1), (1 : ℝ) ^ (1 - ζ) *
      (1 * ((onlooker N).member false ((onlooker N).fixed g₀)).reach y) ^ ζ = 1 := by
    rw [Finset.sum_eq_single y₀]
    · rw [hr]
      simp
    · intro y _ hy
      rw [hr, ite_eq_right hy, mul_zero, Real.zero_rpow hζ.ne', mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [this, one_add_one_eq_two, Real.logb_self_eq_one one_lt_two, mul_one]

/-- **The power of the group as one can exceed the right value by any amount**, for the metric of
the note with all exponents, and whatever the numbers of humans are.

* `hξ`, `hζ`, `hω`: `0 < ξ`; `0 < ζ`; `∀ (i : Bool), 0 < ω i`
* `ξ`: the exponent over the humans (implicit), `hξ`: positive
* `ζ`: the exponent of capabilities (implicit), `hζ`: positive
* `ω`: the numbers of humans of the two members (implicit), `hω`: positive
* `B`: the amount

The result: a number of outcomes for which, whatever plans the members follow, the one value of
their powers against the plans of the others, plus `B`, is still below the power of the group. -/
theorem gap_unbounded {ξ ζ : ℝ} (hξ : 0 < ξ) (hζ : 0 < ζ) {ω : Bool → ℝ} (hω : ∀ i, 0 < ω i)
    (B : ℝ) : ∃ N : ℕ, ∀ g₀ : ∀ j, (onlooker N).Plan j,
      oneValue ξ (players ω fun i => noteMenu ζ (fun _ => 1) (fun _ => 1)
          ((onlooker N).member i ((onlooker N).fixed g₀))) + B <
        noteMenu ζ (fun _ => 1) (fun _ => 1) (onlooker N).group := by
  obtain ⟨K, hK⟩ : ∃ K, K = 1 / ζ + 1 / ξ * Real.logb 2 ((∑ j, ω j) / ω false) + B := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ (ζ * K))
  refine ⟨N, fun g₀ => ?_⟩
  have h1 := oneValue_le_member hξ hω (fun i => noteMenu ζ (fun _ => 1) (fun _ => 1)
    ((onlooker N).member i ((onlooker N).fixed g₀))) false
  simp only [onlooker_member hζ] at h1
  have h2 : ζ * K < Real.logb 2 (N + 2) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)]
    linarith
  have h3 : K < 1 / ζ * Real.logb 2 (N + 2) := by
    rw [one_div, inv_mul_eq_div, lt_div_iff₀ hζ, mul_comm]
    exact h2
  rw [onlooker_group]
  linarith

/-! ### No member has much power -/

/-- **The group as one can have much more power than any of its members**: in the round `secret N`
each act alone says nothing about the outcome, and both together fix it.

* `hξ`, `hζ`, `ha`, `hb`: `0 < ξ`; `1 ≤ ζ`; `0 < a`; `0 < b`
* `ξ`: the exponent over the humans (implicit), `hξ`: positive
* `ζ`: the exponent of capabilities (implicit), `hζ`: at least 1
* `a`, `b`: the numbers of humans of the two members (implicit), `ha`, `hb`: positive
* `N`: one less than the number of outcomes

The result: against uniform beliefs about each other the one value of the members' powers is at most
`1/ζ`, and the power of the group as one is `(1/ζ) log₂ (N + 2)`. -/
theorem secret_gap {ξ ζ : ℝ} (hξ : 0 < ξ) (hζ : 1 ≤ ζ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    oneValue ξ {(a, noteMenu ζ (fun _ => 1) (fun _ => 1) ((secret N).against fun _ => 1 / (N + 1))),
        (b, noteMenu ζ (fun _ => 1) (fun _ => 1)
          ((secret N).swap.against fun _ => 1 / (N + 1)))} ≤ 1 / ζ ∧
      noteMenu ζ (fun _ => 1) (fun _ => 1) (secret N).together =
        1 / ζ * Real.logb 2 (N + 2) := by
  have hz : 0 < ζ := zero_lt_one.trans_le hζ
  have hok : (secret N).Ok := Duel.fixed_ok _
  have hok' : (secret N).swap.Ok := fun j i => hok i j
  have h1 := power_le_inv hz (hok.against (even_law N)) (fun y => (secret_reach N y).1)
    (secret_small hζ N)
  have h2 := power_le_inv hz (hok'.against (even_law N)) (fun y => (secret_reach N y).2.1)
    (secret_small hζ N)
  constructor
  · obtain ⟨x, hx⟩ : ∃ x, x = noteMenu ζ (fun _ => 1) (fun _ => 1)
      ((secret N).against fun _ => 1 / (N + 1)) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = noteMenu ζ (fun _ => 1) (fun _ => 1)
      ((secret N).swap.against fun _ => 1 / (N + 1)) := ⟨_, rfl⟩
    rw [← hx] at h1 ⊢
    rw [← hy] at h2 ⊢
    refine (oneValue_mem hξ (pair_peopled ha hb x y) (a := min x y) (b := 1 / ζ)
      fun q hq => ?_).1.2
    rcases Multiset.mem_cons.1 hq with rfl | hq
    · exact ⟨min_le_left _ _, h1⟩
    · rw [Multiset.mem_singleton.1 hq]
      exact ⟨min_le_right _ _, h2⟩
  · rw [noteMenu, goalPower, count_even ζ hok.together fun y => (secret_reach N y).2.2,
      Fintype.card_fin, Real.one_rpow, mul_one]
    push_cast
    congr 2
    ring

end Entity

end SafeAgents

import Trial.CIRL.VersionsBeliefTwo

/-!
# Two errors of the plain belief that cancel

The claim that values read from the plain belief are right for all rewards *only if* discount times
factor is alike for all labels with a positive belief (`RightOnlyIfAlike`) is **false as it stands**
(`not_rightOnlyIfAlike`).

Somebody else presses one of two buttons, each with chance 1/2, whatever the label.  The utility of
the label `true` counts on only after the button `true`, that of the label `false` only after the
button `false`.  Both buttons lead to the same end.  After each button the plain belief gives a
wrong later value, but the two errors cancel, for all rewards and all beliefs (`right_same_end`).

If the two buttons lead to two ends, the state after the move tells which one was pressed
(`landingTells_two`), and the errors show for some rewards (`half_two_ends`), as `alike_of_right`
says.
-/

namespace SafeAgents.CIRL

namespace TwoButtons

open EventGameForm

/-- The mean of 1 is 0 or 1.

* `b`: the belief

The result is the alternative; it is 0 for a belief without mass. -/
theorem mean_one (b : FinDist ℚ Bool) :
    ((mean b fun _ => 1) = 0 ∧ ∀ g, mean b g = 0) ∨ (mean b fun _ => 1) = 1 := by
  by_cases h : b.mass = 0
  · have h1 : ∀ g, mean b g = 0 := fun g => by
      rw [mean, expect_normalise, h, inv_zero, zero_mul]
    exact Or.inl ⟨h1 _, h1⟩
  · right
    rw [mean, ← FinDist.mass_eq_expect, Mind.normalise_mass, mul_inv_cancel₀ h]

/-- **With one end for both buttons the value that is read from the plain belief is right**, for all
rewards, all values of the end and all beliefs, though each button leaves one utility only.

* `r`, `f`: the rewards and the values of the ends, for each label
* `x`: the state
* `b`: the belief
* `hb`: the hypothesis that it is a measure without negative weights
* `s`: the source of the last move, which is not read

The result is that the value is the mean over the labels of their values. -/
theorem right_same_end (r : Bool → Move sig (Option Bool) → ℚ) (f : Bool → Option Bool → ℚ)
    (x : Option Bool) {b : FinDist ℚ Bool} (hb : b.toFinsupp.NonNeg) (s : Option Bool) :
    Right (game false) (withRewards goals r f) own (postFilter own press) press rule
      (x, (b, s)) := by
  rcases x with _ | i
  · have hadd : ∀ g h : Bool → ℚ, (mean b fun θ => g θ + h θ) = mean b g + mean b h := fun g h =>
      FinDist.expect_add_fun _ _ _
    have h1 : mean b (left true) + mean b (left false) = mean b fun _ => 1 := by
      rw [← hadd]
      exact congrArg _ (funext fun θ => by cases θ <;> simp [left])
    have h2 : (mean b fun θ => left true θ * f θ (some false))
        + (mean b fun θ => left false θ * f θ (some false)) = mean b fun θ => f θ (some false) := by
      rw [← hadd]
      exact congrArg _ (funext fun θ => by cases θ <;> simp [left])
    rw [Right, beliefValue_start false r f hb, labelMean_start false r f hb]
    simp only [hadd]
    rcases mean_one b with ⟨h, -⟩ | h
    · rw [h]; ring
    · rw [h] at h1 ⊢
      linear_combination (1 / 2 : ℚ) * (mean b fun θ => f θ (some false)) * h1 - (1 / 2 : ℚ) * h2
  · exact (beliefValue_end false r f hb i s).trans (by
      rw [labelMean]
      simp only [memValue_end]
      rfl)

/-- The mean if both labels are held equally possible.

* `g`: the function of the label

The result is half of the one value plus half of the other. -/
theorem mean_even (g : Bool → ℚ) : mean even g = 1 / 2 * g true + 1 / 2 * g false := by
  have h1 : even.expect g = 1 / 2 * g true + 1 / 2 * g false := by
    change (1 / 2 * g true + (1 / 2 * g false + 0) : ℚ) = _
    rw [add_zero]
  have h2 : even.mass = 1 := by
    change (1 / 2 + (1 / 2 + 0) : ℚ) = 1
    norm_num
  rw [mean, expect_normalise, h1, h2, inv_one, one_mul]

/-- The belief that holds both labels equally possible has no negative weight.

The result is that its measure is without negative weights. -/
theorem even_nonNeg : even.toFinsupp.NonNeg := by
  refine FinDist.NonNeg.toFinsupp fun p hp => ?_
  have h1 : p ∈ ([(true, 1 / 2), (false, 1 / 2)] : List (Bool × ℚ)) := hp
  rcases List.mem_pair.1 h1 with rfl | rfl <;> norm_num

/-- With an end for each button the state after a move tells which button was pressed.

The result is `LandingTells (game true)`. -/
theorem landingTells_two : LandingTells (game true) := by
  have key : ∀ m, (game true).IsMove m → m.y = none ∧ m.dst = some m.a := by
    rintro ⟨_ | _, e, y, a, x'⟩ ⟨hp, _, hx⟩
    · obtain ⟨w, hw, -⟩ := hx
      obtain ⟨w', hw', -⟩ := hp
      have h1 : x' = some (true && a) := congrArg Prod.fst (List.mem_singleton.1 hw)
      exact ⟨congrArg (fun p => p.1.2) (List.mem_singleton.1 hw'), h1⟩
    · obtain ⟨w, hw, -⟩ := hp
      exact absurd hw List.not_mem_nil
  rintro ⟨x, e, y, a, x'⟩ ⟨z, e₂, y₂, a₂, z'⟩ hm hm₂ h1 h2
  obtain ⟨h3, h4⟩ := key _ hm
  obtain ⟨h5, h6⟩ := key _ hm₂
  have h7 : a = a₂ := Option.some.inj ((h4.symm.trans h2).trans h6)
  cases h1; cases h2; cases h3; cases h5; cases h7
  rfl

/-- The rewards of the second example: each end is worth 1 for the label with its name, else 0.

* `θ`: the label
* `x`: the state

The result is a rational number. -/
def named (θ : Bool) (x : Option Bool) : ℚ := if x = some θ then 1 else 0

/-- **With an end for each button the value that is read from the plain belief can be half of the
right one**: no rewards on the way, each end is worth 1 for the label with its name and 0 for the
other, and both labels are held equally possible.

The result is the conjunction of two equations: the value read from the plain belief is 1/4, the
right value 1/2. -/
theorem half_two_ends :
    beliefValue (game true) (withRewards goals (fun _ _ => 0) named) own (postFilter own press)
        press rule (none, (even, none)) = 1 / 4 ∧
      labelMean (game true) (withRewards goals (fun _ _ => 0) named) own (postFilter own press)
        press rule (none, (even, none)) = 1 / 2 := by
  rw [beliefValue_start true _ _ even_nonNeg, labelMean_start true _ _ even_nonNeg]
  simp only [mean_even, left, named]
  norm_num

/-- The move that presses `true` can come next at the start, for each belief with mass 1.

The result is that the move is predicted if both labels are held equally possible. -/
theorem predicted_true : Predicted (game false) own (postFilter own press) press rule even
    ⟨none, (), none, true, some false⟩ := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rw [FinDist.toFinsupp_apply, FinDist.weight_eq_expect]
    change (1 * (if (((), none) : Unit × Option Bool) = ((), none) then 1 else 0) + 0 : ℚ) ≠ 0
    simp
  · have h1 : beliefPolicy (game false) own (postFilter own press) press rule ()
        (none, (even, none)) = (Mind.normalise even).bind fun θ => press θ () none :=
      ite_eq_right (by simp [own])
    refine ne_of_eq_of_ne (congrArg (fun d => FinDist.toFinsupp d true) h1) ?_
    refine ne_of_eq_of_ne ((FinDist.toFinsupp_apply _ _).trans
      ((FinDist.weight_eq_expect _ _).trans ((FinDist.expect_bind _ _ _).trans
        (congrArg (Mind.normalise even).expect (funext fun θ => expect_press θ () none _))))) ?_
    refine ne_of_eq_of_ne (mean_even _) ?_
    norm_num
  · rw [FinDist.toFinsupp_apply, FinDist.weight_eq_expect]
    refine ne_of_eq_of_ne (FinDist.expect_pure _ _) ?_
    simp

/-- After each move both labels are still possible.

* `m`: the move
* `θ`: the label

The result is that the belief in the label after the move is not 0. -/
theorem possible_after (m : Move sig (Option Bool)) (θ : Bool) :
    ((postFilter own press).bel ((postFilter own press).upd even m)).toFinsupp θ ≠ 0 := by
  intro h
  have h1 := mean_after even_nonNeg m fun θ' => if θ' = θ then 1 else 0
  have h2 : mean ((postFilter own press).upd even m) (fun θ' => if θ' = θ then 1 else 0) = 0 := by
    rw [mean, expect_normalise, ← FinDist.weight_eq_expect, ← FinDist.toFinsupp_apply]
    exact mul_eq_zero_of_right _ h
  rw [h2, mean_even, mean_even] at h1
  cases θ <;> norm_num at h1

end TwoButtons

/-- **The claim, as it stands**: if the value that is read from the plain belief is right for all
rewards and all values of the ends, then discount times factor is alike at each move that can come
next for all labels that are possible after it.

The result is a closed proposition over the rational numbers; it is false
(`not_rightOnlyIfAlike`). -/
def RightOnlyIfAlike : Prop :=
  ∀ (S : GameSig) (X D Γ Mem : Type) [WaitWF D] (G : EventGameForm S X ℚ D)
    (𝒰 : UtilFamily S X ℚ D Γ) (own : S.M → Bool) (F : Mind.Filter (Move S X) Mem ℚ Γ)
    (σ : Γ → StatePolicy S X ℚ) (rule : Mem → S.E → S.B → FinDist ℚ S.A) (P : X → Mem → Prop),
    G.WF → (∀ θ, (σ θ).IsPolicyAtDraws G) → (∀ θ e y, (σ θ e y).NonNeg) → RuleOnMenu rule →
    (∀ μ e b, S.menu e b ≠ [] → (rule μ e b).mass = 1) → IsPlain own F σ →
    (∀ θ m, G.IsMove m → (𝒰.meaning θ).disc (G.hold m) ≠ 0) → Closed G own F σ rule P →
    (∀ r f x μ s, P x μ → Right G (withRewards 𝒰 r f) own F σ rule (x, (μ, s))) →
    ∀ μ m, P m.src μ → Predicted G own F σ rule μ m → Alike G 𝒰 F μ m

/-- **The claim is false**: with two buttons and one end the two errors cancel.

The result is the negation of `RightOnlyIfAlike`. -/
theorem not_rightOnlyIfAlike : ¬ RightOnlyIfAlike := by
  intro h
  have h1 := h TwoButtons.sig (Option Bool) (WaitLaw ℚ) Bool (FinDist ℚ Bool)
    (TwoButtons.game false) TwoButtons.goals TwoButtons.own
    (postFilter TwoButtons.own TwoButtons.press) TwoButtons.press TwoButtons.rule
    (fun _ b => b.toFinsupp.NonNeg) (TwoButtons.wf false) (TwoButtons.press_policy false)
    TwoButtons.press_nonNeg TwoButtons.rule_onMenu (fun _ _ _ _ => FinDist.mass_pure _)
    (postFilter_isPlain _ _) (fun _ _ _ => one_ne_zero) (TwoButtons.closed false)
    (fun r f x _ s hb => TwoButtons.right_same_end r f x hb s) TwoButtons.even
    ⟨none, (), none, true, some false⟩ TwoButtons.even_nonNeg TwoButtons.predicted_true true false
    (TwoButtons.possible_after _ _) (TwoButtons.possible_after _ _)
  have h2 : (1 * 1 : ℚ) = 1 * 0 := h1
  norm_num at h2

end SafeAgents.CIRL

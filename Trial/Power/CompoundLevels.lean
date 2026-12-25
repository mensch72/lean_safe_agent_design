import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Trial: the levels above the count, with their scale factors

The candidate metric of the public note "A candidate power metric for a hierarchy of models"
turns counts into levels by logarithms with a prefactor that fixes the scale of each level:

* `levelI`: `I = (1/ζ) log₂ V`, individual power from a count of goals;
* `levelP`: `P = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h)`, the aggregate over the humans;
* `levelL`: `L = −(1/η) log₂ V_L`, power over time from the powerlessness count `V_L`;
* `softRule`: the robot's rule `π_r(a) ∝ 2^(β_r Q_r(a))`.

Each has a form without a logarithm, used wherever a value is computed:
`2^(ζ I) = V` (`two_rpow_levelI`), `2^(−ξ P) = ∑_h ω_h V_h^(−ξ/ζ)` (`lowAgg`,
`levelP_levelI`), `2^(−η P) = (∑_h ω_h V_h^(−ξ/ζ))^(η/ξ)` (`lowWeight`,
`two_rpow_neg_levelP`), `2^(−η L) = V_L` (`two_rpow_neg_levelL`), and
`π_r(a) ∝ W(a)^(−β_r/η)` for `Q_r = −(1/η) log₂ W` (`softRule_levelL`).

The checks of the note: `n` humans of equal power `I` have `P = I − (1/ξ) log₂ n`
(`levelP_const`); `min_h I_h − (1/ξ) log₂ n ≤ P ≤ min_h I_h` for `n` humans in total (`le_levelP`,
`levelP_le`); a player that stands for `k` humans counts as `k` players (`levelP_replicate`).

The functions here are plain functions of real numbers; `Trial/Power/CompoundMetric.lean` applies
them to a hierarchy of models. **Status**: definitions for review; every theorem is proved.
-/

namespace SafeAgents

/-- **Level I from a count**: `I = (1/ζ) log₂ V`. The factor `1/ζ` puts `I` on the scale of
capabilities: `k` goals of volume 1 that are reached for sure give `(1/ζ) log₂ (1 + k)`.

* `ζ`: the exponent of the count
* `V`: the count of goals

The result is the level in bits. -/
noncomputable def levelI (ζ V : ℝ) : ℝ := 1 / ζ * Real.logb 2 V

/-- the count is recovered from the level I: `2^(ζ I) = V`.

* `ζ`: the exponent (implicit)
* `V`: the count (implicit)
* `hζ`: the exponent is not 0
* `hV`: the count is positive

The result is `2 ^ (ζ * levelI ζ V) = V`. -/
theorem two_rpow_levelI {ζ V : ℝ} (hζ : ζ ≠ 0) (hV : 0 < V) :
    (2 : ℝ) ^ (ζ * levelI ζ V) = V := by
  have e : ζ * levelI ζ V = Real.logb 2 V := by
    unfold levelI
    rw [← mul_assoc, mul_one_div, div_self hζ, one_mul]
  rw [e, Real.rpow_logb two_pos (by norm_num) hV]

/-- the weight of a human in the aggregate, without a logarithm: `2^(−ξ I) = V^(−ξ/ζ)`.

* `ζ`: the exponent of the count (implicit)
* `V`: the count (implicit)
* `hV`: the count is positive
* `ξ`: the exponent of the aggregate

The result is `2 ^ (-(ξ * levelI ζ V)) = V ^ (-(ξ / ζ))`. -/
theorem two_rpow_neg_levelI {ζ V : ℝ} (hV : 0 < V) (ξ : ℝ) :
    (2 : ℝ) ^ (-(ξ * levelI ζ V)) = V ^ (-(ξ / ζ)) := by
  have e : -(ξ * levelI ζ V) = Real.logb 2 V * (-(ξ / ζ)) := by
    unfold levelI
    ring
  rw [e, Real.rpow_mul zero_le_two, Real.rpow_logb two_pos (by norm_num) hV]

/-- **Level P, the aggregate power of the humans**: `P = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h)`.
The factor `1/ξ` keeps `P` on the scale of the `I_h`.

* `H`: the players (implicit)
* `[Fintype H]`: finitely many players
* `ξ`: the exponent; the larger, the more the weakest count
* `ω`: the number of humans of each player
* `I`: the level I of each player

The result is the level in bits. -/
noncomputable def levelP {H : Type} [Fintype H] (ξ : ℝ) (ω I : H → ℝ) : ℝ :=
  -(1 / ξ) * Real.logb 2 (∑ h, ω h * (2 : ℝ) ^ (-(ξ * I h)))

/-- **The aggregate without a logarithm**: `∑_h ω_h V_h^(−ξ/ζ)`, which is `2^(−ξ P)`.

* `H`: the players (implicit)
* `[Fintype H]`: finitely many players
* `ζ`: the exponent of the counts
* `ξ`: the exponent of the aggregate
* `ω`: the number of humans of each player
* `V`: the count of each player

The result is a real number, small when all counts are large. -/
noncomputable def lowAgg {H : Type} [Fintype H] (ζ ξ : ℝ) (ω V : H → ℝ) : ℝ :=
  ∑ h, ω h * V h ^ (-(ξ / ζ))

/-- level P of the levels I of positive counts, by the aggregate without a logarithm.

* `H`: the players (implicit)
* `[Fintype H]`: finitely many players
* `ζ`, `ξ`: the exponents
* `ω`: the number of humans of each player
* `V`: the count of each player
* `hV`: the counts are positive

The result is `levelP ξ ω (fun h => levelI ζ (V h)) = -(1/ξ) * logb 2 (lowAgg ζ ξ ω V)`. -/
theorem levelP_levelI {H : Type} [Fintype H] (ζ ξ : ℝ) (ω V : H → ℝ) (hV : ∀ h, 0 < V h) :
    levelP ξ ω (fun h => levelI ζ (V h)) = -(1 / ξ) * Real.logb 2 (lowAgg ζ ξ ω V) := by
  have e : (∑ h, ω h * (2 : ℝ) ^ (-(ξ * levelI ζ (V h)))) = ∑ h, ω h * V h ^ (-(ξ / ζ)) :=
    Finset.sum_congr rfl fun h _ => by rw [two_rpow_neg_levelI (hV h)]
  show -(1 / ξ) * Real.logb 2 (∑ h, ω h * (2 : ℝ) ^ (-(ξ * levelI ζ (V h)))) = _
  rw [e]
  rfl

/-- **The weight of powerlessness without a logarithm**: `(∑_h ω_h V_h^(−ξ/ζ))^(η/ξ)`, which is
`2^(−η P)`, the weight of a moment in the powerlessness count `V_L`.

* `H`: the players (implicit)
* `[Fintype H]`: finitely many players
* `ζ`: the exponent of the counts
* `ξ`: the exponent of the aggregate
* `η`: the exponent of level L
* `ω`: the number of humans of each player
* `V`: the count of each player

The result is a real number, large when power is low. -/
noncomputable def lowWeight {H : Type} [Fintype H] (ζ ξ η : ℝ) (ω V : H → ℝ) : ℝ :=
  lowAgg ζ ξ ω V ^ (η / ξ)

/-- `2^(−η P)` is the weight of powerlessness, for positive counts.

* `H`: the players (implicit)
* `[Fintype H]`: finitely many players
* `ζ`, `ξ`, `η`: the exponents
* `ω`: the number of humans of each player
* `V`: the count of each player
* `hV`: the counts are positive
* `hA`: the aggregate is positive

The result is `2 ^ (-(η * levelP ξ ω fun h => levelI ζ (V h))) = lowWeight ζ ξ η ω V`. -/
theorem two_rpow_neg_levelP {H : Type} [Fintype H] (ζ ξ η : ℝ) (ω V : H → ℝ)
    (hV : ∀ h, 0 < V h) (hA : 0 < lowAgg ζ ξ ω V) :
    (2 : ℝ) ^ (-(η * levelP ξ ω (fun h => levelI ζ (V h)))) = lowWeight ζ ξ η ω V := by
  rw [levelP_levelI ζ ξ ω V hV]
  have e : -(η * (-(1 / ξ) * Real.logb 2 (lowAgg ζ ξ ω V))) =
      Real.logb 2 (lowAgg ζ ξ ω V) * (η / ξ) := by ring
  rw [e, Real.rpow_mul zero_le_two, Real.rpow_logb two_pos (by norm_num) hA]
  rfl

/-- **The check of the note**: `n` humans of equal power `I`, one of each player, have
`P = I − (1/ξ) log₂ n`.

* `H`: the players (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: at least one player
* `ξ`: the exponent (implicit)
* `hξ`: the exponent is not 0
* `I`: the common level I

The result is `levelP ξ (fun _ => 1) (fun _ => I) = I - 1/ξ * logb 2 (card H)`. -/
theorem levelP_const {H : Type} [Fintype H] [Nonempty H] {ξ : ℝ} (hξ : ξ ≠ 0) (I : ℝ) :
    levelP ξ (fun _ : H => 1) (fun _ => I) = I - 1 / ξ * Real.logb 2 (Fintype.card H) := by
  have hs : (∑ _h : H, (1 : ℝ) * (2 : ℝ) ^ (-(ξ * I))) =
      (Fintype.card H : ℝ) * (2 : ℝ) ^ (-(ξ * I)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul]
  show -(1 / ξ) * Real.logb 2 (∑ _h : H, (1 : ℝ) * (2 : ℝ) ^ (-(ξ * I))) = _
  rw [hs, Real.logb_mul (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (Real.rpow_pos_of_pos two_pos _).ne', Real.logb_rpow two_pos (by norm_num)]
  have e : -(1 / ξ) * (Real.logb 2 (Fintype.card H) + -(ξ * I)) =
      ξ * (1 / ξ) * I - 1 / ξ * Real.logb 2 (Fintype.card H) := by ring
  rw [e, mul_one_div, div_self hξ, one_mul]

/-- **Level L from the powerlessness count**: `L = −(1/η) log₂ V_L`. The factor `1/η` keeps
`L` on the scale of `P`.

* `η`: the exponent of level L
* `VL`: the powerlessness count, discounted powerlessness `2^(−η P)` added up over time

The result is the level in bits. -/
noncomputable def levelL (η VL : ℝ) : ℝ := -(1 / η) * Real.logb 2 VL

/-- the powerlessness count is recovered from level L: `2^(−η L) = V_L`.

* `η`: the exponent (implicit)
* `VL`: the powerlessness count (implicit)
* `hη`: the exponent is not 0
* `hV`: the count is positive

The result is `2 ^ (-(η * levelL η VL)) = VL`. -/
theorem two_rpow_neg_levelL {η VL : ℝ} (hη : η ≠ 0) (hV : 0 < VL) :
    (2 : ℝ) ^ (-(η * levelL η VL)) = VL := by
  have e : -(η * levelL η VL) = Real.logb 2 VL := by
    have e1 : -(η * levelL η VL) = η * (1 / η) * Real.logb 2 VL := by
      unfold levelL
      ring
    rw [e1, mul_one_div, div_self hη, one_mul]
  rw [e, Real.rpow_logb two_pos (by norm_num) hV]

/-- **A lower and an upper bound of the note for level P**, the upper one: `P ≤ I_h` for every
player that stands for at least one human.

* `H`: the players (implicit)
* `[Fintype H]`: finitely many players
* `ξ`: the exponent (implicit)
* `hξ`: `ξ` is positive
* `ω`: the numbers of humans (implicit)
* `hω`: the weights `ω` are not negative
* `I`: the levels I
* `h`: a player (implicit)
* `hh`: `h` stands for at least one human

The result is `levelP ξ ω I ≤ I h`. -/
theorem levelP_le {H : Type} [Fintype H] {ξ : ℝ} (hξ : 0 < ξ) {ω : H → ℝ} (hω : ∀ h, 0 ≤ ω h)
    (I : H → ℝ) {h : H} (hh : 1 ≤ ω h) : levelP ξ ω I ≤ I h := by
  have hp : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have h1 : (2 : ℝ) ^ (-(ξ * I h)) ≤ ∑ h', ω h' * (2 : ℝ) ^ (-(ξ * I h')) :=
    (le_mul_of_one_le_left (hp _).le hh).trans
      (Finset.single_le_sum (f := fun h' => ω h' * (2 : ℝ) ^ (-(ξ * I h')))
        (fun h' _ => mul_nonneg (hω h') (hp _).le) (Finset.mem_univ h))
  have h2 := Real.logb_le_logb_of_le one_lt_two (hp _) h1
  rw [Real.logb_rpow two_pos (by norm_num)] at h2
  have h3 : -(1 / ξ) * Real.logb 2 (∑ h', ω h' * (2 : ℝ) ^ (-(ξ * I h'))) ≤
      -(1 / ξ) * -(ξ * I h) :=
    mul_le_mul_of_nonpos_left h2 (neg_nonpos.2 (one_div_pos.2 hξ).le)
  refine h3.trans (le_of_eq ?_)
  field_simp

/-- **The lower bound of the note for level P**: with `n` humans in total, `P` is at least the
smallest level I minus `(1/ξ) log₂ n`.

* `H`: the players (implicit)
* `[Fintype H]`: finitely many players
* `ξ`: the exponent (implicit)
* `hξ`: `ξ` is positive
* `ω`: the numbers of humans (implicit)
* `hω`: the weights `ω` are not negative
* `hn`: the sum of the weights `ω` is positive
* `I`: the levels I (implicit)
* `c`: a lower bound (implicit)
* `hc`: `c ≤ I h` for every player

The result is `c - 1/ξ * logb 2 (∑ h, ω h) ≤ levelP ξ ω I`. -/
theorem le_levelP {H : Type} [Fintype H] {ξ : ℝ} (hξ : 0 < ξ) {ω : H → ℝ} (hω : ∀ h, 0 ≤ ω h)
    (hn : 0 < ∑ h, ω h) {I : H → ℝ} {c : ℝ} (hc : ∀ h, c ≤ I h) :
    c - 1 / ξ * Real.logb 2 (∑ h, ω h) ≤ levelP ξ ω I := by
  have hp : ∀ x : ℝ, 0 < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  obtain ⟨h₀, -, h₀p⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : H => (0 : ℝ))
    (g := ω) (by simpa using hn)
  have hS : 0 < ∑ h, ω h * (2 : ℝ) ^ (-(ξ * I h)) :=
    Finset.sum_pos' (fun h _ => mul_nonneg (hω h) (hp _).le)
      ⟨h₀, Finset.mem_univ _, mul_pos h₀p (hp _)⟩
  have h1 : ∑ h, ω h * (2 : ℝ) ^ (-(ξ * I h)) ≤ (∑ h, ω h) * (2 : ℝ) ^ (-(ξ * c)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (hω h)
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (neg_le_neg (mul_le_mul_of_nonneg_left (hc h) hξ.le))
  have h2 := Real.logb_le_logb_of_le one_lt_two hS h1
  rw [Real.logb_mul hn.ne' (hp _).ne', Real.logb_rpow two_pos (by norm_num)] at h2
  have h3 := mul_le_mul_of_nonpos_left h2 (neg_nonpos.2 (one_div_pos.2 hξ).le)
  refine le_trans (le_of_eq ?_) h3
  field_simp
  ring

/-- **A player that stands for `k` humans counts as `k` players** with the same power.

* `H`: the players (implicit)
* `[Fintype H]`: finitely many players
* `ξ`: the exponent
* `k`: the number of humans of each player
* `I`: the level I of each player

The result is `levelP ξ (fun h => k h) I = levelP ξ (fun _ => 1) (fun p => I p.1)`, the second over
the pairs of a player and one of its humans. -/
theorem levelP_replicate {H : Type} [Fintype H] (ξ : ℝ) (k : H → ℕ) (I : H → ℝ) :
    levelP ξ (fun h => (k h : ℝ)) I =
      levelP ξ (fun _ : Σ h, Fin (k h) => 1) (fun p => I p.1) := by
  unfold levelP
  rw [Fintype.sum_sigma]
  simp

open Classical in
/-- **The soft rule**: an action `a` of the menu is taken with a probability in proportion to
`2^(β Q(a))`, an action outside the menu never. Finite `β` means that the rule does not optimise.

* `Ar`: the actions (implicit)
* `t`: the menu, the actions that can be taken
* `β`: how decided the rule is
* `Q`: the value of each action
* `a`: the action

The result is the probability of `a`. -/
noncomputable def softRule {Ar : Type} (t : Finset Ar) (β : ℝ) (Q : Ar → ℝ) (a : Ar) : ℝ :=
  if a ∈ t then (2 : ℝ) ^ (β * Q a) / ∑ a' ∈ t, (2 : ℝ) ^ (β * Q a') else 0

/-- the probabilities of the soft rule are not negative.

* `Ar`: the actions (implicit)
* `t`: the menu
* `β`: how decided the rule is
* `Q`: the value of each action
* `a`: the action

The result is `0 ≤ softRule t β Q a`. -/
theorem softRule_nonneg {Ar : Type} (t : Finset Ar) (β : ℝ) (Q : Ar → ℝ) (a : Ar) :
    0 ≤ softRule t β Q a := by
  unfold softRule
  split_ifs
  · exact div_nonneg (Real.rpow_pos_of_pos two_pos _).le
      (Finset.sum_nonneg fun _ _ => (Real.rpow_pos_of_pos two_pos _).le)
  · exact le_rfl

/-- the probabilities of the soft rule add up to 1 over the menu.

* `Ar`: the actions (implicit)
* `t`: the menu (implicit)
* `ht`: `t` is not empty
* `β`: how decided the rule is
* `Q`: the value of each action

The result is `∑ a ∈ t, softRule t β Q a = 1`. -/
theorem softRule_sum {Ar : Type} {t : Finset Ar} (ht : t.Nonempty) (β : ℝ) (Q : Ar → ℝ) :
    ∑ a ∈ t, softRule t β Q a = 1 := by
  have e : ∑ a ∈ t, softRule t β Q a =
      ∑ a ∈ t, (2 : ℝ) ^ (β * Q a) / ∑ a' ∈ t, (2 : ℝ) ^ (β * Q a') :=
    Finset.sum_congr rfl fun a ha => ite_eq_left ha
  rw [e, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun a _ => Real.rpow_pos_of_pos two_pos _) ht).ne'

/-- **The soft rule without a logarithm**: for values `Q(a) = −(1/η) log₂ W(a)` the
probabilities are in proportion to `W(a)^(−β/η)`.

* `Ar`: the actions (implicit)
* `t`: the menu (implicit)
* `β`: how decided the rule is
* `η`: the exponent of level L
* `W`: the powerlessness count expected after each action (implicit)
* `hW`: these counts are positive on the menu
* `a`: the action (implicit)
* `ha`: `a` is on the menu

The result is `softRule t β (fun a => levelL η (W a)) a = W a ^ (-(β/η)) / ∑ a' ∈ t, …`. -/
theorem softRule_levelL {Ar : Type} {t : Finset Ar} (β η : ℝ) {W : Ar → ℝ}
    (hW : ∀ a ∈ t, 0 < W a) {a : Ar} (ha : a ∈ t) :
    softRule t β (fun a => levelL η (W a)) a =
      W a ^ (-(β / η)) / ∑ a' ∈ t, W a' ^ (-(β / η)) := by
  have e : ∀ a ∈ t, (2 : ℝ) ^ (β * levelL η (W a)) = W a ^ (-(β / η)) := fun a ha => by
    have e1 : β * levelL η (W a) = Real.logb 2 (W a) * (-(β / η)) := by
      unfold levelL
      ring
    rw [e1, Real.rpow_mul zero_le_two, Real.rpow_logb two_pos (by norm_num) (hW a ha)]
  rw [softRule, ite_eq_left ha, e a ha, Finset.sum_congr rfl e]

end SafeAgents

import Trial.AxiomPool.OthersThreeSides

/-!
# Four independent sides in one move

This file extends `Trial/AxiomPool/OthersThreeSides.lean` from three to four
simultaneously acting sides on the all-agree table:

* `table4 a0 a1 a2 a3` is `0` when all four actions agree and `1` otherwise
  (the same convention as `ThreeSides.diagTable`);
* `mix4 x y z w` is the expected payoff when side `0` uses the law `x` and
  the three independent opponents use `y`, `z`, `w`.

The results mirror the three-sided development:

* `independent_greatest_guarantee_four`: the greatest number that one law of
  side `0` guarantees against the three independent opponent laws is `1/2`;
* `independent_minimax_eq_seven_eighths`: the independent dual bound is `7/8`;
* `no_four_sided_value`: hence there is no four-sided saddle value;
* `sureHidden_pair4_eq_half`: if the three opponents are allowed one jointly
  correlated law, the ordinary two-sided value is again `1/2`;
* `no_independent_prevention_four`: no product of three independent opponent
  laws can play the preventing role at the value `1/2`.
-/

namespace SafeAgents.Others.FourSides

open Finset

/-- A four-option binary table: the payoff is `0` if all four actions agree
and `1` otherwise. This is the four-sided analogue of `ThreeSides.diagTable`. -/
noncomputable def table4 (a0 a1 a2 a3 : Bool) : ℝ :=
  if a0 = a1 ∧ a1 = a2 ∧ a2 = a3 then 0 else 1

/-- The same table on profiles indexed by the four sides `Fin 4`. -/
noncomputable def profileTable4 (a : Fin 4 → Bool) : ℝ :=
  if (∀ i : Fin 4, a i = a 0) then 0 else 1

/-- `profileTable4` and `table4` are the same table. -/
lemma profileTable4_eq_table4 (a : Fin 4 → Bool) :
    profileTable4 a = table4 (a 0) (a 1) (a 2) (a 3) := by
  unfold profileTable4 table4
  have hiff : (∀ i : Fin 4, a i = a 0) ↔
      (a 0 = a 1 ∧ a 1 = a 2 ∧ a 2 = a 3) := by
    constructor
    · intro h
      exact ⟨(h 1).symm, (h 1).trans (h 2).symm, (h 2).trans (h 3).symm⟩
    · rintro ⟨h01, h12, h23⟩ i
      have h02 : a 0 = a 2 := h01.trans h12
      have h03 : a 0 = a 3 := h02.trans h23
      fin_cases i
      · rfl
      · exact h01.symm
      · exact h02.symm
      · exact h03.symm
  simp only [hiff]

/-- Expected payoff with independent laws `x`, `y`, `z`, `w` for the four
sides of `table4`. -/
noncomputable def mix4 (x y z w : Bool → ℝ) : ℝ :=
  ∑ a, x a * ∑ b, y b * ∑ c, z c * ∑ d, w d * table4 a b c d

/-- For laws, the independent expectation is one minus the probabilities of
the two unanimous profiles. -/
lemma mix4_eq_of_law {x y z w : Bool → ℝ} (hx : IsLaw x) (hy : IsLaw y)
    (hz : IsLaw z) (hw : IsLaw w) :
    mix4 x y z w =
      1 - x false * y false * z false * w false -
        x true * y true * z true * w true := by
  unfold mix4 table4
  simp only [Fintype.sum_bool]
  norm_num
  have hxsum : x true + x false = 1 := by simpa using hx.2
  have hysum : y true + y false = 1 := by simpa using hy.2
  have hzsum : z true + z false = 1 := by simpa using hz.2
  have hwsum : w true + w false = 1 := by simpa using hw.2
  have hx1 : x true = 1 - x false := by linarith
  have hy1 : y true = 1 - y false := by linarith
  have hz1 : z true = 1 - z false := by linarith
  have hw1 : w true = 1 - w false := by linarith
  rw [hx1, hy1, hz1, hw1]
  ring

/-! ## Elementary laws on `Bool` -/

/-- The fair coin on `Bool`. -/
noncomputable def fairCoin : Bool → ℝ := fun _ => 1 / 2

lemma fairCoin_law : IsLaw fairCoin := by
  refine ⟨fun _ => by norm_num [fairCoin], ?_⟩
  norm_num [fairCoin, Fintype.sum_bool]

/-- A law on `Bool` has entries at most `1`. -/
lemma law_le_one {p : Bool → ℝ} (hp : IsLaw p) (b : Bool) : p b ≤ 1 := by
  have hsum : p true + p false = 1 := by simpa using hp.2
  have ht := hp.1 true
  have hf := hp.1 false
  cases b <;> simp <;> linarith

/-- The pure row at `false`. -/
lemma mix4_pure_false {y z w : Bool → ℝ} (hy : IsLaw y) (hz : IsLaw z)
    (hw : IsLaw w) :
    mix4 (Pi.single false (1 : ℝ)) y z w =
      1 - y false * z false * w false := by
  rw [mix4_eq_of_law (point_law false) hy hz hw]
  simp

/-- The pure row at `true`. -/
lemma mix4_pure_true {y z w : Bool → ℝ} (hy : IsLaw y) (hz : IsLaw z)
    (hw : IsLaw w) :
    mix4 (Pi.single true (1 : ℝ)) y z w =
      1 - y true * z true * w true := by
  rw [mix4_eq_of_law (point_law true) hy hz hw]
  simp

/-- Against three independent laws, one of the two pure own rows gets at
least `7/8`. -/
lemma pure_reply_ge_seven_eighths {y z w : Bool → ℝ} (hy : IsLaw y)
    (hz : IsLaw z) (hw : IsLaw w) :
    (7 / 8 : ℝ) ≤ mix4 (Pi.single false (1 : ℝ)) y z w ∨
      (7 / 8 : ℝ) ≤ mix4 (Pi.single true (1 : ℝ)) y z w := by
  have hysum : y true + y false = 1 := by simpa using hy.2
  have hzsum : z true + z false = 1 := by simpa using hz.2
  have hwsum : w true + w false = 1 := by simpa using hw.2
  have hyprod : y false * y true ≤ 1 / 4 := by
    nlinarith [sq_nonneg (y false - y true), hy.1 false, hy.1 true, hysum]
  have hzprod : z false * z true ≤ 1 / 4 := by
    nlinarith [sq_nonneg (z false - z true), hz.1 false, hz.1 true, hzsum]
  have hwprod : w false * w true ≤ 1 / 4 := by
    nlinarith [sq_nonneg (w false - w true), hw.1 false, hw.1 true, hwsum]
  have hyz : (y false * y true) * (z false * z true) ≤ (1 / 4) * (1 / 4) :=
    mul_le_mul hyprod hzprod (mul_nonneg (hz.1 false) (hz.1 true)) (by norm_num)
  have hyzw : ((y false * y true) * (z false * z true)) *
      (w false * w true) ≤ ((1 / 4) * (1 / 4)) * (1 / 4) :=
    mul_le_mul hyz hwprod (mul_nonneg (hw.1 false) (hw.1 true)) (by norm_num)
  have hprod :
      (y false * z false * w false) * (y true * z true * w true) ≤ 1 / 64 := by
    calc
      (y false * z false * w false) * (y true * z true * w true)
          = ((y false * y true) * (z false * z true)) *
              (w false * w true) := by ring
      _ ≤ ((1 / 4) * (1 / 4)) * (1 / 4) := hyzw
      _ = 1 / 64 := by norm_num
  by_cases hA : y false * z false * w false ≤ 1 / 8
  · left
    rw [mix4_pure_false hy hz hw]
    linarith
  · right
    have hA' : 1 / 8 < y false * z false * w false := lt_of_not_ge hA
    have hB : y true * z true * w true ≤ 1 / 8 := by
      by_contra hB
      have hB' : 1 / 8 < y true * z true * w true := lt_of_not_ge hB
      have hposA : 0 < y false * z false * w false := by linarith
      have h1 : (1 / 8) * (1 / 8) <
          (y false * z false * w false) * (1 / 8) :=
        mul_lt_mul_of_pos_right hA' (by norm_num)
      have h2 : (y false * z false * w false) * (1 / 8) <
          (y false * z false * w false) * (y true * z true * w true) :=
        mul_lt_mul_of_pos_left hB' hposA
      linarith
    rw [mix4_pure_true hy hz hw]
    linarith

/-- The fair coin of side `0` guarantees `1/2` against any three independent
opponent laws. -/
lemma fairCoin_guarantees {y z w : Bool → ℝ} (hy : IsLaw y) (hz : IsLaw z)
    (hw : IsLaw w) :
    (1 / 2 : ℝ) ≤ mix4 fairCoin y z w := by
  rw [mix4_eq_of_law fairCoin_law hy hz hw]
  have hysum : y true + y false = 1 := by simpa using hy.2
  have hzsum : z true + z false = 1 := by simpa using hz.2
  have hwsum : w true + w false = 1 := by simpa using hw.2
  have hyf_le : y false ≤ 1 := law_le_one hy false
  have hyt_le : y true ≤ 1 := law_le_one hy true
  have hzf_le : z false ≤ 1 := law_le_one hz false
  have hzt_le : z true ≤ 1 := law_le_one hz true
  have hwf_le : w false ≤ 1 := law_le_one hw false
  have hwt_le : w true ≤ 1 := law_le_one hw true
  have hzf_wf : z false * w false ≤ 1 := by
    nlinarith [hz.1 false, hw.1 false, hzf_le, hwf_le]
  have hzt_wt : z true * w true ≤ 1 := by
    nlinarith [hz.1 true, hw.1 true, hzt_le, hwt_le]
  have hle0 : y false * z false * w false ≤ y false := by
    calc
      y false * z false * w false = y false * (z false * w false) := by ring
      _ ≤ y false * 1 := mul_le_mul_of_nonneg_left hzf_wf (hy.1 false)
      _ = y false := by ring
  have hle1 : y true * z true * w true ≤ y true := by
    calc
      y true * z true * w true = y true * (z true * w true) := by ring
      _ ≤ y true * 1 := mul_le_mul_of_nonneg_left hzt_wt (hy.1 true)
      _ = y true := by ring
  have hle : y false * z false * w false + y true * z true * w true ≤ 1 := by
    linarith
  norm_num [fairCoin]
  linarith

/-- For pure opponents in one unanimous profile, the mixed row is the
probability of the opposite own action. -/
lemma mix4_all_false {x : Bool → ℝ} (hx : IsLaw x) :
    mix4 x (Pi.single false (1 : ℝ)) (Pi.single false (1 : ℝ))
      (Pi.single false (1 : ℝ)) = x true := by
  rw [mix4_eq_of_law hx (point_law false) (point_law false) (point_law false)]
  have hxsum : x true + x false = 1 := by simpa using hx.2
  simp
  linarith

lemma mix4_all_true {x : Bool → ℝ} (hx : IsLaw x) :
    mix4 x (Pi.single true (1 : ℝ)) (Pi.single true (1 : ℝ))
      (Pi.single true (1 : ℝ)) = x false := by
  rw [mix4_eq_of_law hx (point_law true) (point_law true) (point_law true)]
  have hxsum : x true + x false = 1 := by simpa using hx.2
  simp
  linarith

/-- Any law of side `0` that guarantees `v` against three independent laws has
`v ≤ 1/2`. -/
lemma guarantee_le_half {x : Bool → ℝ} (hx : IsLaw x) {v : ℝ}
    (h : ∀ y z w : Bool → ℝ, IsLaw y → IsLaw z → IsLaw w →
      v ≤ mix4 x y z w) : v ≤ 1 / 2 := by
  have h0 := h (Pi.single false (1 : ℝ)) (Pi.single false (1 : ℝ))
    (Pi.single false (1 : ℝ)) (point_law false) (point_law false)
    (point_law false)
  have h1 := h (Pi.single true (1 : ℝ)) (Pi.single true (1 : ℝ))
    (Pi.single true (1 : ℝ)) (point_law true) (point_law true)
    (point_law true)
  rw [mix4_all_false hx] at h0
  rw [mix4_all_true hx] at h1
  have hxsum : x true + x false = 1 := by simpa using hx.2
  linarith

/-- The fair triple leaves every own law exactly `7/8`. -/
lemma fairCoin_fairCoin_mix4 {x : Bool → ℝ} (hx : IsLaw x) :
    mix4 x fairCoin fairCoin fairCoin = 7 / 8 := by
  rw [mix4_eq_of_law hx fairCoin_law fairCoin_law fairCoin_law]
  have hxsum : x true + x false = 1 := by simpa using hx.2
  norm_num [fairCoin]
  linarith

/-- **The primal greatest-guarantee theorem for four sides.** With three
independent laws for the other sides, the greatest number that one law of
side `0` guarantees is `1/2`. -/
theorem independent_greatest_guarantee_four :
    IsGreatest
      {v : ℝ | ∃ x : Bool → ℝ, IsLaw x ∧
        ∀ y z w : Bool → ℝ, IsLaw y → IsLaw z → IsLaw w →
          v ≤ mix4 x y z w}
      (1 / 2) := by
  refine ⟨⟨fairCoin, fairCoin_law, fun y z w hy hz hw =>
    fairCoin_guarantees hy hz hw⟩, ?_⟩
  rintro v ⟨x, hx, h⟩
  exact guarantee_le_half hx h

/-- **The independent dual bound for four sides is exactly `7/8`:** every
independent triple leaves some pure own reply at least `7/8`, and the fair
triple leaves every own law exactly `7/8`. -/
theorem independent_minimax_eq_seven_eighths :
    (∀ y z w : Bool → ℝ, IsLaw y → IsLaw z → IsLaw w →
      ∃ a : Bool, (7 / 8 : ℝ) ≤ mix4 (Pi.single a (1 : ℝ)) y z w) ∧
    (∃ y z w : Bool → ℝ, IsLaw y ∧ IsLaw z ∧ IsLaw w ∧
      ∀ x : Bool → ℝ, IsLaw x → mix4 x y z w = 7 / 8) := by
  constructor
  · intro y z w hy hz hw
    rcases pure_reply_ge_seven_eighths hy hz hw with h0 | h1
    · exact ⟨false, h0⟩
    · exact ⟨true, h1⟩
  · exact ⟨fairCoin, fairCoin, fairCoin, fairCoin_law, fairCoin_law,
      fairCoin_law, fun x hx => fairCoin_fairCoin_mix4 hx⟩

/-- A saddle value for the one-move four-sided game with independent lots. -/
def IsFourSidedValue (v : ℝ) : Prop :=
  (∃ x : Bool → ℝ, IsLaw x ∧
    ∀ y z w : Bool → ℝ, IsLaw y → IsLaw z → IsLaw w →
      v ≤ mix4 x y z w) ∧
  (∃ y z w : Bool → ℝ, IsLaw y ∧ IsLaw z ∧ IsLaw w ∧
    ∀ x : Bool → ℝ, IsLaw x → mix4 x y z w ≤ v)

/-- **No four-sided value exists under the independent-lot reading.** The
greatest guarantee is `1/2`, while every independent triple permits a pure
own reply of at least `7/8`. -/
theorem no_four_sided_value : ¬ ∃ v : ℝ, IsFourSidedValue v := by
  rintro ⟨v, ⟨x, hx, hguar⟩, ⟨y, z, w, hy, hz, hw, hprev⟩⟩
  have hvle : v ≤ 1 / 2 := guarantee_le_half hx hguar
  rcases pure_reply_ge_seven_eighths hy hz hw with h0 | h1
  · have hle := hprev (Pi.single false (1 : ℝ)) (point_law false)
    linarith
  · have hle := hprev (Pi.single true (1 : ℝ)) (point_law true)
    linarith

/-! ## The three opponents as one correlated joint opponent -/

/-- A joint action profile of the three opponents. -/
abbrev Triple := Bool × (Bool × Bool)

/-- The same table viewed as a two-sided table with the triple of opponent
actions as the single opponent's action. -/
noncomputable def pairTable4 (a : Bool) (r : Triple) : ℝ :=
  table4 a r.1 r.2.1 r.2.2

/-- A correlated law on the three opponents: half on the all-false triple and
half on the all-true triple. This is a law on `Triple`, but not a product of
three independent laws. -/
noncomputable def corrTriple : Triple → ℝ :=
  fun r => if r = (false, (false, false)) then (1 / 2 : ℝ)
    else if r = (true, (true, true)) then (1 / 2 : ℝ) else 0

lemma corrTriple_law : IsLaw corrTriple := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, ⟨c, d⟩⟩
    cases b <;> cases c <;> cases d <;> norm_num [corrTriple]
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [corrTriple]

lemma corrTriple_otherMix (a : Bool) : otherMix corrTriple pairTable4 a = 1 / 2 := by
  cases a <;>
    simp [otherMix, pairTable4, table4, corrTriple, Fintype.sum_prod_type,
      Fintype.sum_bool]

lemma half_le_sureHidden_pair4 : (1 / 2 : ℝ) ≤ sureHidden pairTable4 := by
  refine le_sureHidden fairCoin_law ?_
  rintro ⟨b, ⟨c, d⟩⟩
  cases b <;> cases c <;> cases d <;>
    norm_num [ownMix, pairTable4, table4, fairCoin, Fintype.sum_bool]

lemma sureHidden_pair4_le_half : sureHidden pairTable4 ≤ (1 / 2 : ℝ) := by
  refine sureHidden_le corrTriple_law ?_
  intro a
  rw [corrTriple_otherMix a]

/-- **With one jointly correlated opponent, the value is again `1/2`.** -/
theorem sureHidden_pair4_eq_half : sureHidden pairTable4 = (1 / 2 : ℝ) :=
  le_antisymm sureHidden_pair4_le_half half_le_sureHidden_pair4

/-- The correlated triple restores the usual preventing lot at the value
`sureHidden pairTable4 = 1/2`. -/
theorem correlated_prevents_at_sureHidden_four :
    IsLaw corrTriple ∧ ∀ a : Bool,
      otherMix corrTriple pairTable4 a ≤ sureHidden pairTable4 := by
  refine ⟨corrTriple_law, fun a => ?_⟩
  rw [corrTriple_otherMix a, sureHidden_pair4_eq_half]

/-- The expected value with an independent product law for the three
opponents against a pure own action is the four-side independent
expectation. -/
lemma independent_otherMix_eq_four (a : Bool) (y z w : Bool → ℝ) :
    otherMix (fun r : Triple => y r.1 * z r.2.1 * w r.2.2) pairTable4 a =
      mix4 (Pi.single a (1 : ℝ)) y z w := by
  cases a <;>
    simp [otherMix, mix4, pairTable4, table4, Fintype.sum_prod_type,
      Fintype.sum_bool] <;>
    ring

/-- **No independent prevention for four sides.** Every independent triple
leaves some pure own action at least `7/8`, so none can hold all own actions
to the correlated value `sureHidden pairTable4 = 1/2`. -/
theorem no_independent_prevention_four :
    ¬ ∃ y z w : Bool → ℝ, IsLaw y ∧ IsLaw z ∧ IsLaw w ∧
      ∀ a : Bool,
        otherMix (fun r : Triple => y r.1 * z r.2.1 * w r.2.2) pairTable4 a ≤
          sureHidden pairTable4 := by
  rintro ⟨y, z, w, hy, hz, hw, h⟩
  rcases pure_reply_ge_seven_eighths hy hz hw with h0 | h1
  · have hle := h false
    rw [independent_otherMix_eq_four, sureHidden_pair4_eq_half] at hle
    linarith
  · have hle := h true
    rw [independent_otherMix_eq_four, sureHidden_pair4_eq_half] at hle
    linarith

/-- **Comparison of the four-sided readings.** The joint-opponent value is
`1/2`, the greatest independent guarantee is `1/2`, and the independent dual
bound is `7/8`. Thus replacing the joint opponent by three independent sides
keeps the guarantee but destroys prevention and the saddle value. -/
theorem comparison_four_sides :
    sureHidden pairTable4 = (1 / 2 : ℝ) ∧
      IsGreatest
        {v : ℝ | ∃ x : Bool → ℝ, IsLaw x ∧
          ∀ y z w : Bool → ℝ, IsLaw y → IsLaw z → IsLaw w →
            v ≤ mix4 x y z w}
        (1 / 2) ∧
      (∀ y z w : Bool → ℝ, IsLaw y → IsLaw z → IsLaw w →
        ∃ a : Bool, (7 / 8 : ℝ) ≤ mix4 (Pi.single a (1 : ℝ)) y z w) :=
  ⟨sureHidden_pair4_eq_half, independent_greatest_guarantee_four,
    independent_minimax_eq_seven_eighths.1⟩

end SafeAgents.Others.FourSides

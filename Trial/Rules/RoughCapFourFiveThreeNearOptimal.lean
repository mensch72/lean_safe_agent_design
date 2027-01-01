import Trial.Rules.RoughCapFourFiveThreeBelow
import Trial.Rules.RoughCapFourSixThreeWitness

/-!
# Near-optimal five-entry exponent-three cap

This module sharpens the positive four-ratio scalar certificate to
`cPos = 1237067799121 / 1000000000000 = 1.237067799121`, which is within
`≈ 9.82e-13` of the true scalar maximum.  The exact rational square certificate
is valid for all `t ≥ 0`.

Together with the two-large-ratio negative scalar bound `3 / 38`, the
five-entry absolute-coefficient cap becomes

`2 * cPos - 1 = 737067799121 / 500000000000 = 1.474135598242`.

Against the optimized symmetric five-entry witness
`621373400129631 / 421517125610081 ≈ 1.4741355982400215`, this yields a bracket
of exact width

`417007080538801 / 210758562805040500000000000 ≈ 1.9786e-12`,

which is below `10⁻¹¹`.  The unconditional gap below the six-entry witness
`379597425899 / 247608909589` is `7294158915985097328731 /
123804454794500000000000 ≈ 0.0589167726`.
-/

namespace SafeAgents.Rough.Cap4.FiveThreeNearOptimal

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough

variable {A : Type} [DecidableEq A]

/-- Exact rational square certificate for the near-optimal positive key
polynomial.  All coefficients are positive. -/
lemma positive_keyPoly_nearOptimal_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 19793084785936 * t ^ 5 + 12948271196484 * t ^ 3 -
      7051728803516 * t ^ 2 + 237067799121 := by
  have hcert : 19793084785936 * t ^ 5 + 12948271196484 * t ^ 3 -
      7051728803516 * t ^ 2 + 237067799121 =
      (19793084785936 * t ^ 3 +
        (36691133786137240761991101 / 3125000000000) * t ^ 2 +
        (11357420143164363766574300276099415046443 /
          625000000000000000000000000) * t +
        42107294183406630040812565495564313753265197267584261 /
          15625000000000000000000000000000000000000) *
        (t - 29659759806381 / 100000000000000) ^ 2 +
        (5010726682299153385581745671128102715750731284962969441 /
          1250000000000000000000000000000000000000000000000000000) * t +
        43158137953427371501104063400552876189702459984447558155851020196979 /
          156250000000000000000000000000000000000000000000000000000000000000000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 19793084785936 * t ^ 3 +
      (36691133786137240761991101 / 3125000000000) * t ^ 2 +
      (11357420143164363766574300276099415046443 /
        625000000000000000000000000) * t +
      42107294183406630040812565495564313753265197267584261 /
        15625000000000000000000000000000000000000 := by
    positivity
  have hprod : 0 ≤
      (19793084785936 * t ^ 3 +
        (36691133786137240761991101 / 3125000000000) * t ^ 2 +
        (11357420143164363766574300276099415046443 /
          625000000000000000000000000) * t +
        42107294183406630040812565495564313753265197267584261 /
          15625000000000000000000000000000000000000) *
        (t - 29659759806381 / 100000000000000) ^ 2 :=
    mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤
      (5010726682299153385581745671128102715750731284962969441 /
        1250000000000000000000000000000000000000000000000000000 : ℝ) * t :=
    mul_nonneg (by norm_num) ht
  have hc : (0 : ℝ) ≤
      43158137953427371501104063400552876189702459984447558155851020196979 /
        156250000000000000000000000000000000000000000000000000000000000000000 := by
    norm_num
  linarith

/-- The near-optimal scalar positive-coefficient estimate. -/
lemma normalized_four_le_nearOptimal {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 4 * t ^ 3) - 2 / (1 + 4 * t ^ 2) ≤
      1237067799121 / 1000000000000 := by
  have h₃ : 0 < 1 + 4 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 4 * t ^ 2 := by positivity
  have hg : 3 / (1 + 4 * t ^ 3) - 2 / (1 + 4 * t ^ 2) =
      (1 + 12 * t ^ 2 - 8 * t ^ 3) / ((1 + 4 * t ^ 3) * (1 + 4 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [positive_keyPoly_nearOptimal_nonneg ht]

/-- Power-mean relaxation for the near-optimal positive estimate. -/
lemma ratio_le_of_power_mean_four_nearOptimal {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 4 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ 1237067799121 / 1000000000000 := by
  let t : ℝ := Real.sqrt (X / 4)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = X / 4 := by
    dsimp [t]
    exact Real.sq_sqrt (by linarith)
  have htX : 4 * t ^ 2 = X := by rw [htsq]; ring
  have ht3 : 0 ≤ 4 * t ^ 3 := by positivity
  have hsq : (4 * t ^ 3) ^ 2 ≤ Y ^ 2 := by
    calc
      (4 * t ^ 3) ^ 2 = X ^ 3 / 4 := by rw [← htX]; ring
      _ ≤ Y ^ 2 := by linarith
  have htY : 4 * t ^ 3 ≤ Y := (sq_le_sq₀ ht3 hY).mp hsq
  have hdent : 0 < 1 + 4 * t ^ 3 := by positivity
  have hfrac : 3 / (1 + Y) ≤ 3 / (1 + 4 * t ^ 3) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  calc
    3 / (1 + Y) - 2 / (1 + X) ≤ 3 / (1 + 4 * t ^ 3) - 2 / (1 + X) := by
      linarith
    _ = 3 / (1 + 4 * t ^ 3) - 2 / (1 + 4 * t ^ 2) := by rw [htX]
    _ ≤ 1237067799121 / 1000000000000 := normalized_four_le_nearOptimal ht

/-- Positive coefficient bound for at most four normalized ratios, near-optimal. -/
lemma normalized_pos_sum_le_nearOptimal {s : Finset A} (hcard : s.card ≤ 4)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 2 / (1 + ∑ a ∈ s, f a ^ 2) ≤
      1237067799121 / 1000000000000 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg (f a)
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    Finset.sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  have hpow : (∑ a ∈ s, f a ^ 2) ^ 3 ≤
      4 * (∑ a ∈ s, f a ^ 3) ^ 2 := by
    have h := SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest.sum_sq_cubed_le_card_mul_sum_cube_sq
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 4 := by exact_mod_cast hcard
    have hYsq : 0 ≤ (∑ a ∈ s, f a ^ 3) ^ 2 := sq_nonneg _
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hYsq)
  exact ratio_le_of_power_mean_four_nearOptimal hX hY hpow

/-- Every exponent-three coefficient on a menu of cardinality at most five is
at most `1237067799121 / 1000000000000`. -/
lemma menuCoeff_three_le_nearOptimal {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) :
    SafeAgents.Rough.menuCoeff t 3 q a ≤ 1237067799121 / 1000000000000 := by
  classical
  have hsum2 : (∑ b ∈ t, (q a / q b) ^ 2) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 2) =
          (q a / q a) ^ 2 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 2) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum3 : (∑ b ∈ t, (q a / q b) ^ 3) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 3) =
          (q a / q a) ^ 3 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 3) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
        rw [div_self (hq a ha).ne']
        norm_num
  rw [SafeAgents.Rough.Cap3.NegativeMassThreeM10.menuCoeff_three_eq_normalized ht hq ha,
    hsum2, hsum3]
  have hcardErase : (t.erase a).card ≤ 4 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_nearOptimal hcardErase hratio

/-- Exact rational square certificate for the negative key polynomial at
`cNeg = 3 / 38`. -/
lemma negative_keyPoly_three_38_nonneg {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ 3 * z ^ 5 - 70 * z ^ 3 + 120 * z ^ 2 + 88 := by
  have hcert : 3 * z ^ 5 - 70 * z ^ 3 + 120 * z ^ 2 + 88 =
      (3 * z ^ 3 + (438 / 25) * z ^ 2 + (4211 / 625) * z +
          155704 / 15625) * (z - 73 / 25) ^ 2 +
        (58473 / 78125) * z + 29628384 / 9765625 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 3 * z ^ 3 + (438 / 25) * z ^ 2 + (4211 / 625) * z +
      155704 / 15625 := by
    positivity
  have hprod : 0 ≤ (3 * z ^ 3 + (438 / 25) * z ^ 2 + (4211 / 625) * z +
      155704 / 15625) * (z - 73 / 25) ^ 2 := mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤ (58473 / 78125 : ℝ) * z :=
    mul_nonneg (by norm_num) hz
  have hc : (0 : ℝ) ≤ 29628384 / 9765625 := by norm_num
  linarith

/-- Scalar inequality `2/(z^2+2) - 3/(z^3+2) ≤ 3/38` for `z ≥ 1`. -/
lemma scalar_two_large_le_three_38 {z : ℝ} (hz : 1 ≤ z) :
    2 / (z ^ 2 + 2) - 3 / (z ^ 3 + 2) ≤ 3 / 38 := by
  have hz0 : 0 ≤ z := by linarith
  have hden1 : 0 < z ^ 2 + 2 := by positivity
  have hden2 : 0 < z ^ 3 + 2 := by positivity
  have hg : 2 / (z ^ 2 + 2) - 3 / (z ^ 3 + 2) =
      (2 * z ^ 3 - 3 * z ^ 2 - 2) /
        ((z ^ 2 + 2) * (z ^ 3 + 2)) := by
    field_simp [hden1.ne', hden2.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hden1 hden2)]
  nlinarith [negative_keyPoly_three_38_nonneg hz0]

/-- Negative coefficient bound for a menu when two erased ratios are at least one. -/
lemma normalized_neg_le_three_38 {s : Finset A} {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) {b c : A} (hb : b ∈ s) (hc : c ∈ s) (hbc : b ≠ c)
    (hfb : 1 ≤ f b) (hfc : 1 ≤ f c) :
    2 / (1 + ∑ a ∈ s, f a ^ 2) - 3 / (1 + ∑ a ∈ s, f a ^ 3) ≤ 3 / 38 := by
  let X : ℝ := ∑ a ∈ s, f a ^ 2
  let Y : ℝ := ∑ a ∈ s, f a ^ 3
  have hX2 : 2 ≤ X := by
    have hb2 : (f b) ^ 2 ≤ X := by
      dsimp [X]
      exact Finset.single_le_sum (fun a _ => sq_nonneg (f a)) hb
    have hc2 : (f c) ^ 2 ≤ X := by
      dsimp [X]
      exact Finset.single_le_sum (fun a _ => sq_nonneg (f a)) hc
    have hpair : (f b) ^ 2 + (f c) ^ 2 ≤ X := by
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg (s := ({b, c} : Finset A))
        (t := s) (f := fun a => f a ^ 2)
        (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
        (fun x hx _ => sq_nonneg (f x))
      simpa [Finset.sum_pair hbc] using hsum
    nlinarith [sq_nonneg (f b - 1), sq_nonneg (f c - 1), hfb, hfc]
  have hYle : Y ≤ 1 + (Real.sqrt (X - 1)) ^ 3 := by
    dsimp [X, Y]
    exact SafeAgents.Rough.Cap4.FiveThreeBelow.sum_cubes_le_one_add_sqrt_of_two_ge_one
      hf hb hc hbc hfb hfc
  let z : ℝ := Real.sqrt (X - 1)
  have hz_sq : z ^ 2 = X - 1 := by
    dsimp [z]
    apply Real.sq_sqrt
    linarith
  have hz1 : 1 ≤ z := by
    have hsq : (1 : ℝ) ^ 2 ≤ X - 1 := by norm_num; linarith
    dsimp [z]
    exact Real.le_sqrt_of_sq_le hsq
  have hz0 : 0 ≤ z := by linarith
  have hYden : 0 < 1 + Y := by
    have hY0 : 0 ≤ Y := by
      dsimp [Y]
      exact sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
    linarith
  have hXden : 0 < 1 + X := by linarith
  have h1X : 1 + X = z ^ 2 + 2 := by linarith
  have hdenz : 0 < z ^ 3 + 2 := by positivity
  have hYZ : 1 + Y ≤ z ^ 3 + 2 := by
    have : (Real.sqrt (X - 1)) ^ 3 = z ^ 3 := by rfl
    linarith
  have hfrac : 3 / (z ^ 3 + 2) ≤ 3 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hYden hYZ
  have hZ : 2 / (1 + X) - 3 / (1 + Y) ≤
      2 / (z ^ 2 + 2) - 3 / (z ^ 3 + 2) := by
    rw [h1X]
    linarith
  exact hZ.trans (scalar_two_large_le_three_38 hz1)

/-- Exponent-three negative coefficient bound when two smaller entries are available. -/
lemma neg_menuCoeff_three_le_three_38_of_two_smaller {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a b c : A} (ha : a ∈ t) (hb : b ∈ t)
    (hc : c ∈ t) (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c)
    (hbq : q b ≤ q a) (hcq : q c ≤ q a) :
    -SafeAgents.Rough.menuCoeff t 3 q a ≤ 3 / 38 := by
  classical
  have hsum2 : (∑ d ∈ t, (q a / q d) ^ 2) =
      1 + ∑ d ∈ t.erase a, (q a / q d) ^ 2 := by
    calc
      (∑ d ∈ t, (q a / q d) ^ 2) =
          (q a / q a) ^ 2 + ∑ d ∈ t.erase a, (q a / q d) ^ 2 :=
        (Finset.add_sum_erase t (fun d => (q a / q d) ^ 2) ha).symm
      _ = 1 + ∑ d ∈ t.erase a, (q a / q d) ^ 2 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum3 : (∑ d ∈ t, (q a / q d) ^ 3) =
      1 + ∑ d ∈ t.erase a, (q a / q d) ^ 3 := by
    calc
      (∑ d ∈ t, (q a / q d) ^ 3) =
          (q a / q a) ^ 3 + ∑ d ∈ t.erase a, (q a / q d) ^ 3 :=
        (Finset.add_sum_erase t (fun d => (q a / q d) ^ 3) ha).symm
      _ = 1 + ∑ d ∈ t.erase a, (q a / q d) ^ 3 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hb' : b ∈ t.erase a := Finset.mem_erase.2 ⟨hba, hb⟩
  have hc' : c ∈ t.erase a := Finset.mem_erase.2 ⟨hca, hc⟩
  have hf : ∀ d ∈ t.erase a, 0 ≤ q a / q d := fun d hd =>
    (div_pos (hq a ha) (hq d (Finset.mem_erase.1 hd).2)).le
  have hfb : 1 ≤ q a / q b := by
    rw [le_div_iff₀ (hq b hb)]
    simpa using hbq
  have hfc : 1 ≤ q a / q c := by
    rw [le_div_iff₀ (hq c hc)]
    simpa using hcq
  have h := normalized_neg_le_three_38 hf hb' hc' hbc hfb hfc
  rw [SafeAgents.Rough.Cap3.NegativeMassThreeM10.menuCoeff_three_eq_normalized ht hq ha,
    hsum2, hsum3]
  linarith

/-- Near-optimal five-entry exponent-three absolute-coefficient cap
`737067799121 / 500000000000`. -/
lemma sum_abs_menuCoeff_three_le_nearOptimal {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 3 q a|) ≤
      737067799121 / 500000000000 := by
  classical
  let f : A → ℝ := fun a => SafeAgents.Rough.menuCoeff t 3 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 737067799121 / 500000000000
  have hsum : (∑ a ∈ t, f a) = 1 := by
    dsimp [f]
    exact SafeAgents.Rough.sum_menuCoeff ht hq
  have hpoint (b : A) : |f b| = f b + 2 * (if f b < 0 then -f b else 0) := by
    split_ifs with h
    · rw [abs_of_neg h]
      ring
    · rw [abs_of_nonneg (le_of_not_gt h)]
      ring
  have habs : (∑ b ∈ t, |f b|) = 1 + 2 * ∑ b ∈ n, -f b := by
    calc
      (∑ b ∈ t, |f b|) = ∑ b ∈ t, (f b + 2 * (if f b < 0 then -f b else 0)) := by
        apply sum_congr rfl
        intro b hb
        exact hpoint b
      _ = (∑ b ∈ t, f b) + 2 * ∑ b ∈ t, (if f b < 0 then -f b else 0) := by
        rw [sum_add_distrib, Finset.mul_sum]
      _ = 1 + 2 * ∑ b ∈ n, -f b := by
        rw [hsum, Finset.sum_filter]
  have hcards : n.card + p.card = t.card := by
    dsimp [n, p]
    exact Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
  have hex : ∃ a ∈ t, 0 ≤ f a := by
    by_contra! h
    have hlt : (∑ a ∈ t, f a) < ∑ _a ∈ t, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht (fun a ha => by simpa using h a ha)
    simp only [sum_const_zero] at hlt
    linarith
  obtain ⟨a₀, ha₀, ha₀0⟩ := hex
  have hpnonempty : p.Nonempty := by
    refine ⟨a₀, ?_⟩
    exact Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩
  have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
  by_cases hn2 : n.card ≤ 2
  · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1 / 10) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1 / 10 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.ThreeBelow27.M10.neg_menuCoeff_three_le_one_tenth
            ht hq hb'.1
        _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hmul : (n.card : ℝ) * (1 / 10) ≤ 2 * (1 / 10) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) = 7 / 5 := by norm_num
    have hle : (7 / 5 : ℝ) ≤ 737067799121 / 500000000000 := by norm_num
    linarith
  · have hn3 : 3 ≤ n.card := by omega
    have hp_le2 : p.card ≤ 2 := by omega
    have hp_cases : p.card = 1 ∨ p.card = 2 := by omega
    rcases hp_cases with hp1 | hp2
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp1
      have hap : a ∈ p := by rw [ha_eq]; simp
      have hat : a ∈ t := (Finset.mem_filter.1 hap).1
      have hsum_p : (∑ b ∈ p, f b) = f a := by rw [ha_eq]; simp
      have hsum_split : (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = 1 := by
        calc
          (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = ∑ b ∈ t, f b := by
            simpa only [n, p] using
              (Finset.sum_filter_add_sum_filter_not t (fun a => f a < 0) f)
          _ = 1 := hsum
      rw [hsum_p] at hsum_split
      have hneg_sum : (∑ b ∈ n, -f b) = f a - 1 := by
        rw [Finset.sum_neg_distrib]
        linarith
      rw [habs, hneg_sum]
      have hfa : f a ≤ 1237067799121 / 1000000000000 := by
        dsimp [f]
        exact menuCoeff_three_le_nearOptimal ht hcard hq hat
      have hcalc : 2 * (1237067799121 / 1000000000000 : ℝ) - 1 =
          737067799121 / 500000000000 := by norm_num
      linarith
    · have hp2' : 2 ≤ p.card := by omega
      have hpcR : p.card = 2 := by omega
      have hncardR : n.card = 3 := by omega
      obtain ⟨b, hbp, c, hcp, hbc⟩ := Finset.one_lt_card.1 hp2'
      have hb_t : b ∈ t := (Finset.mem_filter.1 hbp).1
      have hc_t : c ∈ t := (Finset.mem_filter.1 hcp).1
      have hb_nonneg : 0 ≤ f b := le_of_not_gt (Finset.mem_filter.1 hbp).2
      have hc_nonneg : 0 ≤ f c := le_of_not_gt (Finset.mem_filter.1 hcp).2
      have hneg_sum : (∑ x ∈ n, -f x) ≤ (n.card : ℝ) * (3 / 38) := by
        calc
          (∑ x ∈ n, -f x) ≤ ∑ _x ∈ n, (3 / 38 : ℝ) := by
            apply sum_le_sum
            intro x hx
            have hx' := Finset.mem_filter.1 hx
            have hx_t : x ∈ t := hx'.1
            have hx_neg : f x < 0 := hx'.2
            have hbx : b ≠ x := by
              intro h
              subst b
              exact (not_lt_of_ge hb_nonneg) hx_neg
            have hcx : c ≠ x := by
              intro h
              subst c
              exact (not_lt_of_ge hc_nonneg) hx_neg
            have hbq : q b ≤ q x :=
              SafeAgents.Rough.Cap4.FiveThreeBelow.le_of_menuCoeff_three_neg_of_nonneg
                ht hq hx_t hb_t hx_neg hb_nonneg
            have hcq : q c ≤ q x :=
              SafeAgents.Rough.Cap4.FiveThreeBelow.le_of_menuCoeff_three_neg_of_nonneg
                ht hq hx_t hc_t hx_neg hc_nonneg
            dsimp [f]
            exact neg_menuCoeff_three_le_three_38_of_two_smaller ht hq hx_t hb_t hc_t
              hbx hcx hbc hbq hcq
          _ = (n.card : ℝ) * (3 / 38) := by simp [nsmul_eq_mul]
      have hncardR' : (n.card : ℝ) = 3 := by exact_mod_cast hncardR
      have hmul : (n.card : ℝ) * (3 / 38) = 9 / 38 := by rw [hncardR']; norm_num
      rw [habs]
      have hcap : 1 + 2 * (9 / 38 : ℝ) = 28 / 19 := by norm_num
      have hle : (28 / 19 : ℝ) ≤ 737067799121 / 500000000000 := by norm_num
      linarith

/-- The near-optimal cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_five_three_nearOptimal :
    SafeAgents.Rough.MenuMeanBound (Fin 5) 5 3 (737067799121 / 500000000000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_nearOptimal ht hcard hq

/-- The near-optimal cap uniformly over all action types. -/
lemma universalMenuBound_five_three_nearOptimal :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 5 3
      (737067799121 / 500000000000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_nearOptimal ht hcard hq

/-- The sharp budget-five exponent-three constant is at most
`737067799121 / 500000000000`. -/
lemma sharpMenuConstant_five_three_le_nearOptimal :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ≤
      737067799121 / 500000000000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_five_three_nearOptimal

/-- The refined five-entry symmetric witness lower bound. -/
lemma fiveWitness_le_sharpMenuConstant_five_three_nearOptimal :
    (621373400129631 / 421517125610081 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 :=
  SafeAgents.Rough.Cap4.FiveThreeBelow.fiveWitness_le_sharpMenuConstant_five_three

/-- Exact near-optimal five-entry exponent-three bracket. -/
lemma sharpMenuConstant_five_three_bracket_nearOptimal :
    (621373400129631 / 421517125610081 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ≤
        737067799121 / 500000000000 :=
  ⟨fiveWitness_le_sharpMenuConstant_five_three_nearOptimal,
    sharpMenuConstant_five_three_le_nearOptimal⟩

/-- Exact width of the near-optimal bracket. -/
lemma five_three_bracket_width_nearOptimal :
    (737067799121 / 500000000000 : ℝ) -
        621373400129631 / 421517125610081 =
      417007080538801 / 210758562805040500000000000 := by
  norm_num

/-- The near-optimal bracket width is below `10⁻¹¹` (and hence below `10⁻⁸`). -/
lemma five_three_bracket_width_nearOptimal_lt_1e11 :
    (737067799121 / 500000000000 : ℝ) -
        621373400129631 / 421517125610081 < 1 / 100000000000 := by
  norm_num

/-- Improvement over the old `3 / 2` cap. -/
lemma three_halves_sub_nearOptimal_cap :
    (3 / 2 : ℝ) - 737067799121 / 500000000000 =
      12932200879 / 500000000000 := by
  norm_num

/-- The near-optimal cap is strictly below the previous `3 / 2` cap. -/
lemma sharpMenuConstant_five_three_lt_three_halves_nearOptimal :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 < 3 / 2 :=
  sharpMenuConstant_five_three_le_nearOptimal.trans_lt (by norm_num)

/-- The near-optimal cap lies strictly below the six-entry symmetric witness. -/
lemma nearOptimalCap_lt_sixWitness :
    (737067799121 / 500000000000 : ℝ) < 379597425899 / 247608909589 := by
  norm_num

/-- **Unconditional five-versus-six separation at exponent three, near-optimal gap.** -/
theorem sharpMenuConstant_five_three_lt_six_nearOptimal :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 3 := by
  calc
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ≤
        (737067799121 / 500000000000 : ℝ) :=
      sharpMenuConstant_five_three_le_nearOptimal
    _ < (379597425899 / 247608909589 : ℝ) := nearOptimalCap_lt_sixWitness
    _ ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 3 :=
      SafeAgents.Rough.Cap4.SixThreeWitness.M6.sixWitness174_49_le_sharpMenuConstant
        (by norm_num)

/-- Uniform five-versus-`K` separation at exponent three for every `K ≥ 6`. -/
theorem sharpMenuConstant_five_three_lt_of_six_le_nearOptimal {K : ℕ} (hK : 6 ≤ K) :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 := by
  calc
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ≤
        (737067799121 / 500000000000 : ℝ) :=
      sharpMenuConstant_five_three_le_nearOptimal
    _ < (379597425899 / 247608909589 : ℝ) := nearOptimalCap_lt_sixWitness
    _ ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
      SafeAgents.Rough.Cap4.SixThreeWitness.M6.sixWitness174_49_le_sharpMenuConstant hK

/-- Exact rational separation gap certificate below the six-entry witness. -/
lemma separation_gap_certificate_nearOptimal :
    (379597425899 / 247608909589 : ℝ) - 737067799121 / 500000000000 =
        7294158915985097328731 / 123804454794500000000000 ∧
      (0 : ℝ) < 7294158915985097328731 / 123804454794500000000000 := by
  constructor <;> norm_num

/-- The explicit rational gap lower-bounds the true difference of sharp constants. -/
theorem separation_gap_le_sharpConstant_sub_of_six_le_nearOptimal {K : ℕ} (hK : 6 ≤ K) :
    (7294158915985097328731 / 123804454794500000000000 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 -
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 := by
  have h5 := sharpMenuConstant_five_three_le_nearOptimal
  have h6 := SafeAgents.Rough.Cap4.SixThreeWitness.M6.sixWitness174_49_le_sharpMenuConstant hK
  rw [← separation_gap_certificate_nearOptimal.1]
  linarith

end SafeAgents.Rough.Cap4.FiveThreeNearOptimal

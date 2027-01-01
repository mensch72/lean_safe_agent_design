import Trial.AxiomPool.OthersThreeSides

/-!
# Ternary agreement tables beyond three sides

We keep the one-move independent-sides setup of `OthersThreeSides`, but replace
the Boolean alphabet by `Fin 3`.  The payoff table is `0` when all sides agree
and `1` otherwise, matching the three-sided convention.

* `tern_three_independent_greatest_guarantee`,
  `tern_four_independent_greatest_guarantee`: the greatest independent
  guarantee is `2/3` for both three and four sides.
* `tern_three_independent_minimax_eq_eight_ninths` and
  `tern_four_independent_minimax_eq_26_27`: the independent dual value is
  `1 - 3^{-(k-1)}`, namely `8/9` for three sides and `26/27` for four sides.
* `no_ternary_three_sided_value`, `no_ternary_four_sided_value`: the gap
  `2/3 < 8/9` resp. `2/3 < 26/27` rules out any saddle value.
* Correlated joint laws on the opponent restore the two-sided value `2/3`;
  see `sureHidden_ternPairTable_eq_two_thirds` and
  `sureHidden_ternTripleTable_eq_two_thirds`.
-/

namespace SafeAgents.Others.TernarySides

open Finset

/-- The three-sided ternary table: payoff `0` if all three actions agree,
`1` otherwise. -/
noncomputable def ternDiag3 (a b c : Fin 3) : ℝ :=
  if a = b ∧ b = c then 0 else 1

/-- Independent product expectation on three ternary sides. -/
noncomputable def ternMix3 (x y z : Fin 3 → ℝ) : ℝ :=
  ∑ a, x a * ∑ b, y b * ∑ c, z c * ternDiag3 a b c

/-- The four-sided ternary table: payoff `0` if all four actions agree,
`1` otherwise. -/
noncomputable def ternDiag4 (a b c d : Fin 3) : ℝ :=
  if a = b ∧ b = c ∧ c = d then 0 else 1

/-- Independent product expectation on four ternary sides. -/
noncomputable def ternMix4 (x y z w : Fin 3 → ℝ) : ℝ :=
  ∑ a, x a * ∑ b, y b * ∑ c, z c * ∑ d, w d * ternDiag4 a b c d

lemma law3_sum {x : Fin 3 → ℝ} (hx : IsLaw x) : x 0 + x 1 + x 2 = 1 := by
  simpa [Fin.sum_univ_three] using hx.2

lemma law3_le_one {x : Fin 3 → ℝ} (hx : IsLaw x) (a : Fin 3) : x a ≤ 1 := by
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have hs := law3_sum hx
  fin_cases a <;> simp <;> linarith

lemma uniform3_law : IsLaw (fun _ : Fin 3 => (1 / 3 : ℝ)) := by
  refine ⟨fun _ => by norm_num, ?_⟩
  simp only [Fin.sum_univ_three]
  norm_num

lemma ternMix3_eq_of_law {x y z : Fin 3 → ℝ} (hx : IsLaw x) (hy : IsLaw y)
    (hz : IsLaw z) :
    ternMix3 x y z =
      1 - (x 0 * y 0 * z 0 + x 1 * y 1 * z 1 + x 2 * y 2 * z 2) := by
  unfold ternMix3 ternDiag3
  simp only [Fin.sum_univ_three]
  norm_num
  have hxsum : x 0 + x 1 + x 2 = 1 := law3_sum hx
  have hysum : y 0 + y 1 + y 2 = 1 := law3_sum hy
  have hzsum : z 0 + z 1 + z 2 = 1 := law3_sum hz
  have hx1 : x 1 = 1 - x 0 - x 2 := by linarith
  have hy1 : y 1 = 1 - y 0 - y 2 := by linarith
  have hz1 : z 1 = 1 - z 0 - z 2 := by linarith
  rw [hx1, hy1, hz1]
  ring

lemma ternMix4_eq_of_law {x y z w : Fin 3 → ℝ} (hx : IsLaw x) (hy : IsLaw y)
    (hz : IsLaw z) (hw : IsLaw w) :
    ternMix4 x y z w =
      1 - (x 0 * y 0 * z 0 * w 0 + x 1 * y 1 * z 1 * w 1 +
        x 2 * y 2 * z 2 * w 2) := by
  unfold ternMix4 ternDiag4
  simp only [Fin.sum_univ_three]
  norm_num
  have hxsum : x 0 + x 1 + x 2 = 1 := law3_sum hx
  have hysum : y 0 + y 1 + y 2 = 1 := law3_sum hy
  have hzsum : z 0 + z 1 + z 2 = 1 := law3_sum hz
  have hwsum : w 0 + w 1 + w 2 = 1 := law3_sum hw
  have hx1 : x 1 = 1 - x 0 - x 2 := by linarith
  have hy1 : y 1 = 1 - y 0 - y 2 := by linarith
  have hz1 : z 1 = 1 - z 0 - z 2 := by linarith
  have hw1 : w 1 = 1 - w 0 - w 2 := by linarith
  rw [hx1, hy1, hz1, hw1]
  ring

lemma ternMix3_pure_opponents {x : Fin 3 → ℝ} (hx : IsLaw x) (a : Fin 3) :
    ternMix3 x (Pi.single a (1 : ℝ)) (Pi.single a (1 : ℝ)) = 1 - x a := by
  rw [ternMix3_eq_of_law hx (point_law a) (point_law a)]
  fin_cases a <;> simp

lemma ternMix4_pure_opponents {x : Fin 3 → ℝ} (hx : IsLaw x) (a : Fin 3) :
    ternMix4 x (Pi.single a (1 : ℝ)) (Pi.single a (1 : ℝ))
      (Pi.single a (1 : ℝ)) = 1 - x a := by
  rw [ternMix4_eq_of_law hx (point_law a) (point_law a) (point_law a)]
  fin_cases a <;> simp

lemma ternMix3_pure_own (a : Fin 3) {y z : Fin 3 → ℝ} (hy : IsLaw y)
    (hz : IsLaw z) :
    ternMix3 (Pi.single a (1 : ℝ)) y z = 1 - y a * z a := by
  rw [ternMix3_eq_of_law (point_law a) hy hz]
  fin_cases a <;> simp

lemma ternMix4_pure_own (a : Fin 3) {y z w : Fin 3 → ℝ} (hy : IsLaw y)
    (hz : IsLaw z) (hw : IsLaw w) :
    ternMix4 (Pi.single a (1 : ℝ)) y z w = 1 - y a * z a * w a := by
  rw [ternMix4_eq_of_law (point_law a) hy hz hw]
  fin_cases a <;> simp

lemma prod2_le_self {y z : Fin 3 → ℝ} (hy : IsLaw y) (hz : IsLaw z)
    (a : Fin 3) : y a * z a ≤ y a := by
  have hz0 := hz.1 a
  have hz1 := law3_le_one hz a
  have hy0 := hy.1 a
  calc y a * z a ≤ y a * 1 := mul_le_mul_of_nonneg_left hz1 hy0
    _ = y a := by ring

lemma prod3_le_self {y z w : Fin 3 → ℝ} (hy : IsLaw y) (hz : IsLaw z)
    (hw : IsLaw w) (a : Fin 3) : y a * z a * w a ≤ y a := by
  have hz0 := hz.1 a
  have hw0 := hw.1 a
  have hz1 := law3_le_one hz a
  have hw1 := law3_le_one hw a
  have hzw : z a * w a ≤ 1 := by
    calc z a * w a ≤ 1 * 1 := mul_le_mul hz1 hw1 hw0 (by norm_num)
      _ = 1 := by norm_num
  have hy0 := hy.1 a
  calc y a * z a * w a = y a * (z a * w a) := by ring
    _ ≤ y a * 1 := mul_le_mul_of_nonneg_left hzw hy0
    _ = y a := by ring

lemma ternMix3_uniform_guarantees {y z : Fin 3 → ℝ} (hy : IsLaw y)
    (hz : IsLaw z) :
    (2 / 3 : ℝ) ≤ ternMix3 (fun _ : Fin 3 => (1 / 3 : ℝ)) y z := by
  rw [ternMix3_eq_of_law uniform3_law hy hz]
  have h0 := prod2_le_self hy hz 0
  have h1 := prod2_le_self hy hz 1
  have h2 := prod2_le_self hy hz 2
  have hysum := law3_sum hy
  norm_num
  nlinarith

lemma ternMix4_uniform_guarantees {y z w : Fin 3 → ℝ} (hy : IsLaw y)
    (hz : IsLaw z) (hw : IsLaw w) :
    (2 / 3 : ℝ) ≤ ternMix4 (fun _ : Fin 3 => (1 / 3 : ℝ)) y z w := by
  rw [ternMix4_eq_of_law uniform3_law hy hz hw]
  have h0 := prod3_le_self hy hz hw 0
  have h1 := prod3_le_self hy hz hw 1
  have h2 := prod3_le_self hy hz hw 2
  have hysum := law3_sum hy
  norm_num
  nlinarith

lemma ternMix3_uniform_value {x : Fin 3 → ℝ} (hx : IsLaw x) :
    ternMix3 x (fun _ : Fin 3 => (1 / 3 : ℝ))
      (fun _ : Fin 3 => (1 / 3 : ℝ)) = 8 / 9 := by
  rw [ternMix3_eq_of_law hx uniform3_law uniform3_law]
  have hxsum := law3_sum hx
  norm_num
  linarith

lemma ternMix4_uniform_value {x : Fin 3 → ℝ} (hx : IsLaw x) :
    ternMix4 x (fun _ : Fin 3 => (1 / 3 : ℝ))
      (fun _ : Fin 3 => (1 / 3 : ℝ))
      (fun _ : Fin 3 => (1 / 3 : ℝ)) = 26 / 27 := by
  rw [ternMix4_eq_of_law hx uniform3_law uniform3_law uniform3_law]
  have hxsum := law3_sum hx
  norm_num
  linarith

lemma ternGuarantee_le_two_thirds {x : Fin 3 → ℝ} (hx : IsLaw x) {v : ℝ}
    (h : ∀ y z : Fin 3 → ℝ, IsLaw y → IsLaw z → v ≤ ternMix3 x y z) :
    v ≤ 2 / 3 := by
  have h0 := h (Pi.single (0 : Fin 3) (1 : ℝ)) (Pi.single (0 : Fin 3) (1 : ℝ))
    (point_law 0) (point_law 0)
  have h1 := h (Pi.single (1 : Fin 3) (1 : ℝ)) (Pi.single (1 : Fin 3) (1 : ℝ))
    (point_law 1) (point_law 1)
  have h2 := h (Pi.single (2 : Fin 3) (1 : ℝ)) (Pi.single (2 : Fin 3) (1 : ℝ))
    (point_law 2) (point_law 2)
  rw [ternMix3_pure_opponents hx 0] at h0
  rw [ternMix3_pure_opponents hx 1] at h1
  rw [ternMix3_pure_opponents hx 2] at h2
  have hxsum := law3_sum hx
  linarith

lemma ternGuarantee4_le_two_thirds {x : Fin 3 → ℝ} (hx : IsLaw x) {v : ℝ}
    (h : ∀ y z w : Fin 3 → ℝ, IsLaw y → IsLaw z → IsLaw w →
      v ≤ ternMix4 x y z w) : v ≤ 2 / 3 := by
  have h0 := h (Pi.single (0 : Fin 3) (1 : ℝ)) (Pi.single (0 : Fin 3) (1 : ℝ))
    (Pi.single (0 : Fin 3) (1 : ℝ)) (point_law 0) (point_law 0) (point_law 0)
  have h1 := h (Pi.single (1 : Fin 3) (1 : ℝ)) (Pi.single (1 : Fin 3) (1 : ℝ))
    (Pi.single (1 : Fin 3) (1 : ℝ)) (point_law 1) (point_law 1) (point_law 1)
  have h2 := h (Pi.single (2 : Fin 3) (1 : ℝ)) (Pi.single (2 : Fin 3) (1 : ℝ))
    (Pi.single (2 : Fin 3) (1 : ℝ)) (point_law 2) (point_law 2) (point_law 2)
  rw [ternMix4_pure_opponents hx 0] at h0
  rw [ternMix4_pure_opponents hx 1] at h1
  rw [ternMix4_pure_opponents hx 2] at h2
  have hxsum := law3_sum hx
  linarith

theorem tern_three_independent_greatest_guarantee :
    IsGreatest
      {v : ℝ | ∃ x : Fin 3 → ℝ, IsLaw x ∧
        ∀ y z : Fin 3 → ℝ, IsLaw y → IsLaw z → v ≤ ternMix3 x y z}
      (2 / 3) := by
  refine ⟨⟨fun _ : Fin 3 => (1 / 3 : ℝ), uniform3_law,
    fun y z hy hz => ternMix3_uniform_guarantees hy hz⟩, ?_⟩
  rintro v ⟨x, hx, h⟩
  exact ternGuarantee_le_two_thirds hx h

theorem tern_four_independent_greatest_guarantee :
    IsGreatest
      {v : ℝ | ∃ x : Fin 3 → ℝ, IsLaw x ∧
        ∀ y z w : Fin 3 → ℝ, IsLaw y → IsLaw z → IsLaw w →
          v ≤ ternMix4 x y z w}
      (2 / 3) := by
  refine ⟨⟨fun _ : Fin 3 => (1 / 3 : ℝ), uniform3_law,
    fun y z w hy hz hw => ternMix4_uniform_guarantees hy hz hw⟩, ?_⟩
  rintro v ⟨x, hx, h⟩
  exact ternGuarantee4_le_two_thirds hx h

lemma law3_prod_le {x : Fin 3 → ℝ} (hx : IsLaw x) :
    x 0 * x 1 * x 2 ≤ 1 / 27 := by
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have hs := law3_sum hx
  have hxy : x 0 * x 1 ≤ (1 - x 2) ^ 2 / 4 := by
    have hsq : 0 ≤ (x 0 - x 1) ^ 2 := sq_nonneg _
    nlinarith
  have h2le1 : x 2 ≤ 1 := by linarith
  have hfac : 0 ≤ (1 - 3 * x 2) ^ 2 * (4 - 3 * x 2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have key : x 2 * (1 - x 2) ^ 2 / 4 ≤ 1 / 27 := by
    nlinarith [hfac]
  calc x 0 * x 1 * x 2 = (x 0 * x 1) * x 2 := by ring
    _ ≤ ((1 - x 2) ^ 2 / 4) * x 2 := by
      exact mul_le_mul_of_nonneg_right hxy h2
    _ = x 2 * (1 - x 2) ^ 2 / 4 := by ring
    _ ≤ 1 / 27 := key

lemma tern_three_dual_lower {y z : Fin 3 → ℝ} (hy : IsLaw y) (hz : IsLaw z) :
    ∃ a : Fin 3, (8 / 9 : ℝ) ≤
      ternMix3 (Pi.single a (1 : ℝ)) y z := by
  have hprod : (y 0 * z 0) * (y 1 * z 1) * (y 2 * z 2) ≤ 1 / 729 := by
    have hyprod := law3_prod_le hy
    have hzprod := law3_prod_le hz
    have hy_nonneg : 0 ≤ y 0 * y 1 * y 2 :=
      mul_nonneg (mul_nonneg (hy.1 0) (hy.1 1)) (hy.1 2)
    have hz_nonneg : 0 ≤ z 0 * z 1 * z 2 :=
      mul_nonneg (mul_nonneg (hz.1 0) (hz.1 1)) (hz.1 2)
    calc (y 0 * z 0) * (y 1 * z 1) * (y 2 * z 2)
        = (y 0 * y 1 * y 2) * (z 0 * z 1 * z 2) := by ring
      _ ≤ (1 / 27) * (1 / 27) :=
        mul_le_mul hyprod hzprod hz_nonneg (by norm_num)
      _ = 1 / 729 := by norm_num
  have hsmall : ∃ a : Fin 3, y a * z a ≤ 1 / 9 := by
    by_contra h
    push_neg at h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have hp1pos : 0 < y 1 * z 1 := by linarith
    have hp2pos : 0 < y 2 * z 2 := by linarith
    have step1 : (1 / 9 : ℝ) * (1 / 9) < (1 / 9) * (y 1 * z 1) :=
      mul_lt_mul_of_pos_left h1 (by norm_num)
    have step2 : (1 / 9 : ℝ) * (y 1 * z 1) <
        (y 0 * z 0) * (y 1 * z 1) :=
      mul_lt_mul_of_pos_right h0 hp1pos
    have h01 : (1 / 9 : ℝ) * (1 / 9) <
        (y 0 * z 0) * (y 1 * z 1) := step1.trans step2
    have step3 : ((1 / 9 : ℝ) * (1 / 9)) * (1 / 9) <
        ((1 / 9 : ℝ) * (1 / 9)) * (y 2 * z 2) :=
      mul_lt_mul_of_pos_left h2 (by positivity)
    have step4 : ((1 / 9 : ℝ) * (1 / 9)) * (y 2 * z 2) <
        ((y 0 * z 0) * (y 1 * z 1)) * (y 2 * z 2) :=
      mul_lt_mul_of_pos_right h01 hp2pos
    have h012 := step3.trans step4
    norm_num at h012
    linarith
  rcases hsmall with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [ternMix3_pure_own a hy hz]
  linarith

lemma tern_four_dual_lower {y z w : Fin 3 → ℝ} (hy : IsLaw y) (hz : IsLaw z)
    (hw : IsLaw w) :
    ∃ a : Fin 3, (26 / 27 : ℝ) ≤
      ternMix4 (Pi.single a (1 : ℝ)) y z w := by
  have hprod : (y 0 * z 0 * w 0) * (y 1 * z 1 * w 1) * (y 2 * z 2 * w 2) ≤
      1 / 19683 := by
    have hyprod := law3_prod_le hy
    have hzprod := law3_prod_le hz
    have hwprod := law3_prod_le hw
    have hy_nonneg : 0 ≤ y 0 * y 1 * y 2 :=
      mul_nonneg (mul_nonneg (hy.1 0) (hy.1 1)) (hy.1 2)
    have hz_nonneg : 0 ≤ z 0 * z 1 * z 2 :=
      mul_nonneg (mul_nonneg (hz.1 0) (hz.1 1)) (hz.1 2)
    have hw_nonneg : 0 ≤ w 0 * w 1 * w 2 :=
      mul_nonneg (mul_nonneg (hw.1 0) (hw.1 1)) (hw.1 2)
    have hyzprod : y 0 * y 1 * y 2 * (z 0 * z 1 * z 2) ≤ (1 / 27) * (1 / 27) :=
      mul_le_mul hyprod hzprod hz_nonneg (by norm_num)
    have hyz_nonneg : 0 ≤ y 0 * y 1 * y 2 * (z 0 * z 1 * z 2) :=
      mul_nonneg hy_nonneg hz_nonneg
    calc (y 0 * z 0 * w 0) * (y 1 * z 1 * w 1) * (y 2 * z 2 * w 2)
        = (y 0 * y 1 * y 2) * (z 0 * z 1 * z 2) * (w 0 * w 1 * w 2) := by ring
      _ ≤ ((1 / 27) * (1 / 27)) * (1 / 27) :=
        mul_le_mul hyzprod hwprod hw_nonneg (by norm_num)
      _ = 1 / 19683 := by norm_num
  have hsmall : ∃ a : Fin 3, y a * z a * w a ≤ 1 / 27 := by
    by_contra h
    push_neg at h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have hp1pos : 0 < y 1 * z 1 * w 1 := by linarith
    have hp2pos : 0 < y 2 * z 2 * w 2 := by linarith
    have step1 : (1 / 27 : ℝ) * (1 / 27) <
        (1 / 27) * (y 1 * z 1 * w 1) :=
      mul_lt_mul_of_pos_left h1 (by norm_num)
    have step2 : (1 / 27 : ℝ) * (y 1 * z 1 * w 1) <
        (y 0 * z 0 * w 0) * (y 1 * z 1 * w 1) :=
      mul_lt_mul_of_pos_right h0 hp1pos
    have h01 : (1 / 27 : ℝ) * (1 / 27) <
        (y 0 * z 0 * w 0) * (y 1 * z 1 * w 1) := step1.trans step2
    have step3 : ((1 / 27 : ℝ) * (1 / 27)) * (1 / 27) <
        ((1 / 27 : ℝ) * (1 / 27)) * (y 2 * z 2 * w 2) :=
      mul_lt_mul_of_pos_left h2 (by positivity)
    have step4 : ((1 / 27 : ℝ) * (1 / 27)) * (y 2 * z 2 * w 2) <
        ((y 0 * z 0 * w 0) * (y 1 * z 1 * w 1)) * (y 2 * z 2 * w 2) :=
      mul_lt_mul_of_pos_right h01 hp2pos
    have h012 := step3.trans step4
    norm_num at h012
    linarith
  rcases hsmall with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rw [ternMix4_pure_own a hy hz hw]
  linarith

theorem tern_three_independent_minimax_eq_eight_ninths :
    (∀ y z : Fin 3 → ℝ, IsLaw y → IsLaw z →
        ∃ a : Fin 3, (8 / 9 : ℝ) ≤
          ternMix3 (Pi.single a (1 : ℝ)) y z) ∧
      (∃ y z : Fin 3 → ℝ, IsLaw y ∧ IsLaw z ∧
        ∀ x : Fin 3 → ℝ, IsLaw x → ternMix3 x y z = 8 / 9) := by
  constructor
  · intro y z hy hz
    exact tern_three_dual_lower hy hz
  · exact ⟨fun _ : Fin 3 => (1 / 3 : ℝ), fun _ : Fin 3 => (1 / 3 : ℝ),
      uniform3_law, uniform3_law, fun x hx => ternMix3_uniform_value hx⟩

theorem tern_four_independent_minimax_eq_26_27 :
    (∀ y z w : Fin 3 → ℝ, IsLaw y → IsLaw z → IsLaw w →
        ∃ a : Fin 3, (26 / 27 : ℝ) ≤
          ternMix4 (Pi.single a (1 : ℝ)) y z w) ∧
      (∃ y z w : Fin 3 → ℝ, IsLaw y ∧ IsLaw z ∧ IsLaw w ∧
        ∀ x : Fin 3 → ℝ, IsLaw x → ternMix4 x y z w = 26 / 27) := by
  constructor
  · intro y z w hy hz hw
    exact tern_four_dual_lower hy hz hw
  · exact ⟨fun _ : Fin 3 => (1 / 3 : ℝ), fun _ : Fin 3 => (1 / 3 : ℝ),
      fun _ : Fin 3 => (1 / 3 : ℝ), uniform3_law, uniform3_law, uniform3_law,
      fun x hx => ternMix4_uniform_value hx⟩

/-- A saddle value for the one-move three-sided ternary game with independent
laws: some own law guarantees at least `v`, and some pair of independent
opponent laws holds every own law to at most `v`. -/
def IsTernaryThreeSidedValue (v : ℝ) : Prop :=
  (∃ x : Fin 3 → ℝ, IsLaw x ∧
    ∀ y z : Fin 3 → ℝ, IsLaw y → IsLaw z → v ≤ ternMix3 x y z) ∧
  (∃ y z : Fin 3 → ℝ, IsLaw y ∧ IsLaw z ∧
    ∀ x : Fin 3 → ℝ, IsLaw x → ternMix3 x y z ≤ v)

/-- A saddle value for the one-move four-sided ternary game with independent
laws. -/
def IsTernaryFourSidedValue (v : ℝ) : Prop :=
  (∃ x : Fin 3 → ℝ, IsLaw x ∧
    ∀ y z w : Fin 3 → ℝ, IsLaw y → IsLaw z → IsLaw w →
      v ≤ ternMix4 x y z w) ∧
  (∃ y z w : Fin 3 → ℝ, IsLaw y ∧ IsLaw z ∧ IsLaw w ∧
    ∀ x : Fin 3 → ℝ, IsLaw x → ternMix4 x y z w ≤ v)

theorem no_ternary_three_sided_value :
    ¬ ∃ v : ℝ, IsTernaryThreeSidedValue v := by
  rintro ⟨v, ⟨x, hx, hguar⟩, ⟨y, z, hy, hz, hprev⟩⟩
  have hvle : v ≤ 2 / 3 := ternGuarantee_le_two_thirds hx hguar
  rcases tern_three_dual_lower hy hz with ⟨a, ha⟩
  have hle := hprev (Pi.single a (1 : ℝ)) (point_law a)
  linarith

theorem no_ternary_four_sided_value :
    ¬ ∃ v : ℝ, IsTernaryFourSidedValue v := by
  rintro ⟨v, ⟨x, hx, hguar⟩, ⟨y, z, w, hy, hz, hw, hprev⟩⟩
  have hvle : v ≤ 2 / 3 := ternGuarantee4_le_two_thirds hx hguar
  rcases tern_four_dual_lower hy hz hw with ⟨a, ha⟩
  have hle := hprev (Pi.single a (1 : ℝ)) (point_law a)
  linarith

end SafeAgents.Others.TernarySides

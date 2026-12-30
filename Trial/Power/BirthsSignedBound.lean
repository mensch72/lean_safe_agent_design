import Trial.Power.BirthsLevelForm

/-!
# Bounds for the signed power when the numbers change by a factor

With a critical level and `η ≠ ξ` the loss of a group has either sign and is raised to the power
`r = η / ξ` on both sides of zero (`Births.signedPow`). If a weighted sum `T` of powerlessnesses
rises by at most the factor `γ ≥ 1` and the credit `K` stays the same, the signed power rises by
at most the factor `γ^r`, plus a number that is proportional to `M^r`, where `M` bounds both `T`
and `K`. This is the estimate behind the promise of the accounts in
`Trial/Rules/HierBirthsSigned.lean`.

* `rpow_sub_le_small`, `rpow_sub_le_large`: a power difference under a shift.
* `signedPow_add_le_small`, `signedPow_add_le_large`: a shift of the argument of `signedPow`.
* **`signedPow_shift_le`**: the signed power of `γ T - K` is at most `γ^r` times the one of
  `T - K`, plus the number that is displayed.
-/

namespace SafeAgents

open WholeLow Births

/-- For `0 < r ≤ 1`, a power difference under a shift is at most the shift's power. -/
theorem rpow_sub_le_small {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {a c : ℝ}
    (hc : 0 ≤ c) (ha : c ≤ a) : a ^ r - (a - c) ^ r ≤ c ^ r := by
  have h := Real.rpow_add_le_add_rpow (sub_nonneg.2 ha) hc hr0.le hr1
  rw [sub_add_cancel] at h
  linarith

/-- For `1 ≤ r`, a power difference under a shift is at most `r M^(r-1) c`. -/
theorem rpow_sub_le_large {r : ℝ} (hr : 1 ≤ r) {a c M : ℝ}
    (hc : 0 ≤ c) (ha : c ≤ a) (haM : a ≤ M) : a ^ r - (a - c) ^ r ≤ r * M ^ (r - 1) * c := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  have hapos : 0 < a := lt_of_lt_of_le hcpos ha
  have hrt : 0 < r := zero_lt_one.trans_le hr
  have hs : -1 ≤ -c / a := by
    rw [neg_div]
    exact neg_le_neg (div_le_one_of_le₀ ha hapos.le)
  have hB := one_add_mul_self_le_rpow_one_add (s := -c / a) hs hr
  have h2 : (1 : ℝ) + (-c / a) = (a - c) / a := by
    field_simp
    ring
  have h1 : (1 : ℝ) + r * (-c / a) = 1 - r * c / a := by ring
  rw [h1, h2, Real.div_rpow (sub_nonneg.2 ha) hapos.le r] at hB
  have hrp : 0 < a ^ r := Real.rpow_pos_of_pos hapos r
  rw [le_div_iff₀ hrp] at hB
  have h4 : (1 - r * c / a) * a ^ r = a ^ r - r * a ^ (r - 1) * c := by
    have ha1 : a ^ (r - 1) = a ^ r / a := by
      rw [Real.rpow_sub_one hapos.ne' r]
    rw [ha1]
    field_simp [hapos.ne']
  have h5 : a ^ r - (a - c) ^ r ≤ r * a ^ (r - 1) * c := by
    linarith [hB, h4]
  have h6 : a ^ (r - 1) ≤ M ^ (r - 1) :=
    Real.rpow_le_rpow hapos.le haM (sub_nonneg.2 hr)
  have h7 : r * a ^ (r - 1) * c ≤ r * M ^ (r - 1) * c := by
    refine mul_le_mul_of_nonneg_right ?_ hc
    exact mul_le_mul_of_nonneg_left h6 hrt.le
  linarith

/-- For `0 < r ≤ 1`, shifting up by `c ≥ 0` raises `signedPow r b` by at most `(1+b)c^r`. -/
theorem signedPow_add_le_small {r b : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hb : 0 < b)
    {u c : ℝ} (hc : 0 ≤ c) :
    signedPow r b (u + c) ≤ signedPow r b u + (1 + b) * c ^ r := by
  have hcpos : 0 ≤ c ^ r := Real.rpow_nonneg hc r
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rcases le_or_gt 0 (u + c) with huc | hucneg
    · rw [(signedPow_sides r b).2 hu, (signedPow_sides r b).1 huc]
      have h1 : (u + c) ^ r ≤ c ^ r := Real.rpow_le_rpow (by linarith) (by linarith) hr0.le
      have h2 : (-u) ^ r ≤ c ^ r := Real.rpow_le_rpow (by linarith) (by linarith) hr0.le
      have h3 : b * (-u) ^ r ≤ b * c ^ r := mul_le_mul_of_nonneg_left h2 hb.le
      nlinarith
    · rw [(signedPow_sides r b).2 hu, (signedPow_sides r b).2 hucneg]
      have hsub := rpow_sub_le_small hr0 hr1 hc (a := -u) (by linarith)
      rw [show -u - c = -(u + c) by ring] at hsub
      have hb' := mul_le_mul_of_nonneg_left hsub hb.le
      nlinarith
  · rw [zero_add, (signedPow_sides r b).1 le_rfl, (signedPow_sides r b).1 hc, Real.zero_rpow hr0.ne']
    nlinarith
  · rw [(signedPow_sides r b).1 hu.le, (signedPow_sides r b).1 (by linarith : 0 ≤ u + c)]
    have hsub : (u + c) ^ r - u ^ r ≤ c ^ r := by
      have h := Real.rpow_add_le_add_rpow hu.le hc hr0.le hr1
      linarith
    nlinarith

/-- For `1 ≤ r`, shifting up by `c ≥ 0` on `[-M, M]` raises `signedPow r b` by at most
`(1+b) r M^(r-1) c`. -/
theorem signedPow_add_le_large {r b M : ℝ} (hr : 1 ≤ r) (hb : 0 < b) {u c : ℝ}
    (hc : 0 ≤ c) (hcM : c ≤ M) (hM : 0 ≤ M) (hu : -M ≤ u) (huc : u + c ≤ M) :
    signedPow r b (u + c) ≤ signedPow r b u + (1 + b) * (r * M ^ (r - 1) * c) := by
  have hrt : 0 < r := zero_lt_one.trans_le hr
  have hcpow : c ^ r ≤ r * M ^ (r - 1) * c := by
    rcases hc.eq_or_lt with rfl | hcpos
    · rw [Real.zero_rpow hrt.ne']
      simp
    · have h1 : c ^ r = c ^ (r - 1) * c := by
        rw [← Real.rpow_add_one hcpos.ne' (r - 1)]
        ring_nf
      rw [h1]
      have h2 : c ^ (r - 1) ≤ M ^ (r - 1) := Real.rpow_le_rpow hcpos.le hcM (sub_nonneg.2 hr)
      have h3 : c ^ (r - 1) * c ≤ M ^ (r - 1) * c := mul_le_mul_of_nonneg_right h2 hc
      have h4 : 0 ≤ M ^ (r - 1) * c := mul_nonneg (Real.rpow_nonneg hM _) hc
      nlinarith
  have hnonneg : 0 ≤ r * M ^ (r - 1) * c :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hM _)) hc
  rcases lt_trichotomy u 0 with hu' | rfl | hu'
  · rcases le_or_gt 0 (u + c) with huc' | hucneg
    · rw [(signedPow_sides r b).2 hu', (signedPow_sides r b).1 huc']
      have h1 : (u + c) ^ r ≤ c ^ r := Real.rpow_le_rpow (by linarith) (by linarith) hrt.le
      have h2 : (-u) ^ r ≤ c ^ r := Real.rpow_le_rpow (by linarith) (by linarith) hrt.le
      have h3 : b * (-u) ^ r ≤ b * c ^ r := mul_le_mul_of_nonneg_left h2 hb.le
      have h4 : c ^ r ≤ r * M ^ (r - 1) * c := hcpow
      nlinarith
    · rw [(signedPow_sides r b).2 hu', (signedPow_sides r b).2 hucneg]
      have hsub := rpow_sub_le_large hr hc (a := -u) (M := M) (by linarith) (by linarith)
      rw [show -u - c = -(u + c) by ring] at hsub
      have hb' := mul_le_mul_of_nonneg_left hsub hb.le
      nlinarith
  · rw [zero_add, (signedPow_sides r b).1 le_rfl, (signedPow_sides r b).1 hc, Real.zero_rpow hrt.ne']
    nlinarith
  · rw [(signedPow_sides r b).1 hu'.le, (signedPow_sides r b).1 (by linarith : 0 ≤ u + c)]
    have hsub := rpow_sub_le_large hr hc (a := u + c) (M := M) (by linarith) huc
    rw [show u + c - c = u by ring] at hsub
    nlinarith [mul_nonneg hb.le hnonneg]

/-- **The shift bound for the signed power with a critical level**: if a weighted sum of
powerlessnesses falls by the factor `γ ≥ 1` at most, the signed power falls by at most the factor
`γ^r`, plus the displayed number. -/
theorem signedPow_shift_le {r b γ M K T : ℝ} (hr : 0 < r) (hb : 0 < b) (hγ : 1 ≤ γ)
    (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hKM : K ≤ M) (hT0 : 0 ≤ T) (hTM : T ≤ M) :
    signedPow r b (γ * T - K) ≤
      γ ^ r * signedPow r b (T - K) +
        γ ^ r * (1 + b) * (r * (γ - 1) + (γ - 1) ^ r) * M ^ r := by
  have hγpos : 0 < γ := zero_lt_one.trans_le hγ
  have h1γ : 0 ≤ 1 - 1 / γ := by
    have : 1 / γ ≤ 1 := (div_le_one hγpos).2 hγ
    linarith
  have h1γ_le : 1 - 1 / γ ≤ γ - 1 := by
    have he : 1 - 1 / γ = (γ - 1) / γ := by
      field_simp [hγpos.ne']
    rw [he]
    rw [div_le_iff₀ hγpos]
    nlinarith
  rcases hM.eq_or_lt with hMzero | hMgt
  · subst hMzero
    have hK' : K = 0 := le_antisymm hKM hK0
    have hT' : T = 0 := le_antisymm hTM hT0
    subst hK'; subst hT'
    have hsz : signedPow r b 0 = 0 := by
      rw [(signedPow_sides r b).1 le_rfl, Real.zero_rpow hr.ne']
    simp [hsz, Real.zero_rpow hr.ne']
  set c : ℝ := K * (1 - 1 / γ) with hcdef
  have hc0 : 0 ≤ c := mul_nonneg hK0 h1γ
  have hcK : c ≤ K := by
    have hle : 1 - 1 / γ ≤ 1 := by
      have hpos : 0 ≤ 1 / γ := one_div_nonneg.2 hγpos.le
      linarith
    calc c = K * (1 - 1 / γ) := rfl
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hle hK0
      _ = K := mul_one K
  have hcM : c ≤ M := hcK.trans hKM
  have heq : γ * T - K = γ * ((T - K) + c) := by
    rw [hcdef]
    field_simp [hγpos.ne']
    ring
  have hu0 : -M ≤ T - K := by linarith
  have hucM : (T - K) + c ≤ M := by linarith
  rw [heq, signedPow_mul r b hγpos]
  have hGr : 0 ≤ γ ^ r := Real.rpow_nonneg hγpos.le r
  have hMr : 0 ≤ M ^ r := Real.rpow_nonneg hM r
  have hγm1 : 0 ≤ γ - 1 := sub_nonneg.2 hγ
  have hpowm1 : 0 ≤ (γ - 1) ^ r := Real.rpow_nonneg hγm1 r
  rcases le_or_gt r 1 with hr1 | hr1
  · -- small exponent
    have h := signedPow_add_le_small (r := r) (b := b) (u := T - K) (c := c) hr hr1 hb hc0
    have hc_bound : c ^ r ≤ (γ - 1) ^ r * M ^ r := by
      have hle : c ≤ M * (γ - 1) := by
        calc c ≤ K * (γ - 1) := mul_le_mul_of_nonneg_left h1γ_le hK0
          _ ≤ M * (γ - 1) := mul_le_mul_of_nonneg_right hKM hγm1
      have := Real.rpow_le_rpow hc0 hle hr.le
      rw [Real.mul_rpow hM hγm1, mul_comm] at this
      exact this
    have hcb : (1 + b) * c ^ r ≤ (1 + b) * ((γ - 1) ^ r * M ^ r) :=
      mul_le_mul_of_nonneg_left hc_bound (by linarith)
    have hbig : (1 + b) * ((γ - 1) ^ r * M ^ r) ≤
        (1 + b) * (r * (γ - 1) + (γ - 1) ^ r) * M ^ r := by
      have hnon : 0 ≤ r * (γ - 1) := mul_nonneg hr.le hγm1
      have h1 : (γ - 1) ^ r * M ^ r ≤ (r * (γ - 1) + (γ - 1) ^ r) * M ^ r := by
        refine mul_le_mul_of_nonneg_right ?_ hMr
        linarith
      calc (1 + b) * ((γ - 1) ^ r * M ^ r)
          ≤ (1 + b) * ((r * (γ - 1) + (γ - 1) ^ r) * M ^ r) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (1 + b) * (r * (γ - 1) + (γ - 1) ^ r) * M ^ r := by ring
    -- multiply by γ^r
    have := mul_le_mul_of_nonneg_left (show signedPow r b (T - K + c) ≤
      signedPow r b (T - K) + (1 + b) * (r * (γ - 1) + (γ - 1) ^ r) * M ^ r by
        linarith [h, hcb.trans hbig]) hGr
    linarith
  · -- large exponent
    have h := signedPow_add_le_large (r := r) (b := b) (M := M) (u := T - K) (c := c) hr1.le hb hc0 hcM hM hu0 hucM
    have hc_big : r * M ^ (r - 1) * c ≤ r * (γ - 1) * M ^ r := by
      have hc_le : c ≤ K * (γ - 1) := mul_le_mul_of_nonneg_left h1γ_le hK0
      have h1 : M ^ (r - 1) * c ≤ M ^ (r - 1) * (K * (γ - 1)) :=
        mul_le_mul_of_nonneg_left hc_le (Real.rpow_nonneg hM _)
      have hMK : M ^ (r - 1) * K ≤ M ^ r := by
        have hMpow : M ^ r = M ^ (r - 1) * M := by
          rw [← Real.rpow_add_one hMgt.ne' (r - 1)]
          ring_nf
        rw [hMpow]
        exact mul_le_mul_of_nonneg_left hKM (Real.rpow_nonneg hM _)
      calc r * M ^ (r - 1) * c = r * (M ^ (r - 1) * c) := by ring
        _ ≤ r * (M ^ (r - 1) * (K * (γ - 1))) :=
          mul_le_mul_of_nonneg_left h1 hr.le
        _ = r * ((M ^ (r - 1) * K) * (γ - 1)) := by ring
        _ ≤ r * (M ^ r * (γ - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMK hγm1) hr.le
        _ = r * (γ - 1) * M ^ r := by ring
    have hcb : (1 + b) * (r * M ^ (r - 1) * c) ≤
        (1 + b) * (r * (γ - 1) + (γ - 1) ^ r) * M ^ r := by
      have hnon : 0 ≤ r * M ^ (r - 1) * c :=
        mul_nonneg (mul_nonneg hr.le (Real.rpow_nonneg hM _)) hc0
      have h1 : r * M ^ (r - 1) * c ≤ (r * (γ - 1) + (γ - 1) ^ r) * M ^ r := by
        have h2 : r * (γ - 1) * M ^ r ≤ (r * (γ - 1) + (γ - 1) ^ r) * M ^ r := by
          refine mul_le_mul_of_nonneg_right ?_ hMr
          linarith [hpowm1]
        exact hc_big.trans h2
      calc (1 + b) * (r * M ^ (r - 1) * c) ≤ (1 + b) * ((r * (γ - 1) + (γ - 1) ^ r) * M ^ r) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = (1 + b) * (r * (γ - 1) + (γ - 1) ^ r) * M ^ r := by ring
    have hstep : signedPow r b (T - K + c) ≤
        signedPow r b (T - K) + (1 + b) * (r * (γ - 1) + (γ - 1) ^ r) * M ^ r := by
      linarith [h, hcb]
    have := mul_le_mul_of_nonneg_left hstep hGr
    linarith

end SafeAgents

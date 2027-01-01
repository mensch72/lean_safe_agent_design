import Trial.Rules.LedgerTwoPersonMetric
import Trial.Rules.LedgerTwoPersonStructure

/-!
# The exact radial two-step operator

This file parameterizes two-action offers by their four shortfall shifts and
proves a quadratic certificate: under its hypothesis no offer makes both
one-step continuation values exceed `K` on the centered line.
-/

namespace SafeAgents.Ledger.TwoPersonRadialTwo

open Finset SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers
  SafeAgents.Ledger.TwoPersonValue SafeAgents.Ledger.TwoPersonSmallHorizons
  SafeAgents.Ledger.TwoPersonMetric

/-! ## Offers specified by their action shifts -/

/-- Realize prescribed shortfall shifts.  The two `max` expressions choose the
smallest common mean that makes both gains nonnegative. -/
noncomputable def shiftOffer (p xf xt yf yt : ℝ) : Offer Bool Bool where
  lot a := if a then 1 - p else p
  gain a j :=
    if j then
      if a then max xf xt - xt else max xf xt - xf
    else
      if a then max yf yt - yt else max yf yt - yf

lemma shiftOffer_lot_law {p xf xt yf yt : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLaw (shiftOffer p xf xt yf yt).lot := by
  constructor
  · intro a
    cases a <;> simp [shiftOffer] <;> linarith
  · simp [shiftOffer, Fintype.sum_bool]

lemma shiftOffer_mean_true {p xf xt yf yt : ℝ}
    (hx : p * xf + (1 - p) * xt = 0) :
    (shiftOffer p xf xt yf yt).mean true = max xf xt := by
  simp only [Offer.mean, Fintype.sum_bool]
  change (1 - p) * (max xf xt - xt) + p * (max xf xt - xf) = max xf xt
  linear_combination -hx

lemma shiftOffer_mean_false {p xf xt yf yt : ℝ}
    (hy : p * yf + (1 - p) * yt = 0) :
    (shiftOffer p xf xt yf yt).mean false = max yf yt := by
  simp only [Offer.mean, Fintype.sum_bool]
  change (1 - p) * (max yf yt - yt) + p * (max yf yt - yf) = max yf yt
  linear_combination -hy

lemma shiftOffer_shift_false_true {p xf xt yf yt : ℝ}
    (hx : p * xf + (1 - p) * xt = 0) :
    shiftMean (shiftOffer p xf xt yf yt) false true = xf := by
  rw [shiftMean, shiftOffer_mean_true hx]
  simp [shiftOffer]

lemma shiftOffer_shift_true_true {p xf xt yf yt : ℝ}
    (hx : p * xf + (1 - p) * xt = 0) :
    shiftMean (shiftOffer p xf xt yf yt) true true = xt := by
  rw [shiftMean, shiftOffer_mean_true hx]
  simp [shiftOffer]

lemma shiftOffer_shift_false_false {p xf xt yf yt : ℝ}
    (hy : p * yf + (1 - p) * yt = 0) :
    shiftMean (shiftOffer p xf xt yf yt) false false = yf := by
  rw [shiftMean, shiftOffer_mean_false hy]
  simp [shiftOffer]

lemma shiftOffer_shift_true_false {p xf xt yf yt : ℝ}
    (hy : p * yf + (1 - p) * yt = 0) :
    shiftMean (shiftOffer p xf xt yf yt) true false = yt := by
  rw [shiftMean, shiftOffer_mean_false hy]
  simp [shiftOffer]

lemma max_sub_fst_le {x z G : ℝ} (hG : 0 ≤ G) (h : z - x ≤ G) :
    max x z - x ≤ G := by
  rcases le_total x z with hxz | hzx
  · rw [max_eq_right hxz]
    linarith
  · rw [max_eq_left hzx]
    linarith

lemma max_sub_snd_le {x z G : ℝ} (hG : 0 ≤ G) (h : x - z ≤ G) :
    max x z - z ≤ G := by
  rcases le_total x z with hxz | hzx
  · rw [max_eq_right hxz]
    linarith
  · rw [max_eq_left hzx]
    linarith

lemma shiftOffer_within {G p xf xt yf yt : ℝ} (hG : 0 ≤ G)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : p * xf + (1 - p) * xt = 0) (hy : p * yf + (1 - p) * yt = 0)
    (hxf : xf - xt ≤ G) (hxt : xt - xf ≤ G)
    (hyf : yf - yt ≤ G) (hyt : yt - yf ≤ G) :
    (shiftOffer p xf xt yf yt).Within G := by
  refine ⟨shiftOffer_lot_law hp0 hp1, ?_, ?_⟩
  · intro a j
    cases a <;> cases j <;>
      simp only [shiftOffer, Bool.false_eq_true, ite_true, ite_false] <;>
      apply sub_nonneg.mpr <;>
      first | exact le_max_left _ _ | exact le_max_right _ _
  · intro a j
    cases a <;> cases j <;>
      simp only [shiftOffer, Bool.false_eq_true, ite_true, ite_false]
    all_goals
      first
      | exact max_sub_snd_le hG hyf
      | exact max_sub_fst_le hG hyt
      | exact max_sub_snd_le hG hxf
      | exact max_sub_fst_le hG hxt

lemma move_shiftOffer_false {p xf xt yf yt : ℝ} (D : ℝ × ℝ)
    (hx : p * xf + (1 - p) * xt = 0) (hy : p * yf + (1 - p) * yt = 0) :
    move D (shiftOffer p xf xt yf yt) false = (D.1 + xf, D.2 + yf) := by
  apply Prod.ext
  · exact congrArg (D.1 + ·) (shiftOffer_shift_false_true hx)
  · exact congrArg (D.2 + ·) (shiftOffer_shift_false_false hy)

lemma move_shiftOffer_true {p xf xt yf yt : ℝ} (D : ℝ × ℝ)
    (hx : p * xf + (1 - p) * xt = 0) (hy : p * yf + (1 - p) * yt = 0) :
    move D (shiftOffer p xf xt yf yt) true = (D.1 + xt, D.2 + yt) := by
  apply Prod.ext
  · exact congrArg (D.1 + ·) (shiftOffer_shift_true_true hx)
  · exact congrArg (D.2 + ·) (shiftOffer_shift_true_false hy)

end SafeAgents.Ledger.TwoPersonRadialTwo

namespace SafeAgents.Ledger.TwoPersonRadialTwo

open Finset SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers
  SafeAgents.Ledger.TwoPersonValue SafeAgents.Ledger.TwoPersonSmallHorizons
  SafeAgents.Ledger.TwoPersonMetric

/-! ## The algebraic upper certificate -/

lemma oneValue_center_le {G h K : ℝ} (hh : 0 ≤ h) (hKh : h ≤ K)
    (hKG : G / 2 ≤ K) : oneValue G (h, -h) ≤ K := by
  unfold oneValue
  simp only [add_neg_cancel, zero_add]
  exact max_le hKh (max_le (by linarith) hKG)

lemma mixed_certificate_left {G K h p q : ℝ} (hG : 0 < G) (hpq : p + q = 1)
    (hcert : (K + h) ^ 2 = 4 * G * (2 * K - G)) :
    0 ≤ q * (2 * K - G) + p * (K - h) - p * q * G := by
  have hq : q = 1 - p := by linarith
  subst q
  have hid : 4 * G * ((1 - p) * (2 * K - G) + p * (K - h) -
      p * (1 - p) * G) = (2 * G * p - (K + h)) ^ 2 := by
    linear_combination -hcert
  have hmul : 0 ≤ 4 * G * ((1 - p) * (2 * K - G) + p * (K - h) -
      p * (1 - p) * G) := by rw [hid]; exact sq_nonneg _
  have hpos : 0 < 4 * G := by positivity
  have hle : (4 * G) * 0 ≤ (4 * G) * ((1 - p) * (2 * K - G) + p * (K - h) -
      p * (1 - p) * G) := by simpa using hmul
  nlinarith [hle, hpos]

lemma mixed_certificate_right {G K h p q : ℝ} (hG : 0 < G) (hpq : p + q = 1)
    (hcert : (K + h) ^ 2 = 4 * G * (2 * K - G)) :
    0 ≤ p * (2 * K - G) + q * (K - h) - p * q * G := by
  have hq : q = 1 - p := by linarith
  subst q
  have hcert' : (2 * G - (K + h)) ^ 2 = 4 * G * (K - h) := by
    nlinarith [hcert]
  have hid : 4 * G * (p * (2 * K - G) + (1 - p) * (K - h) -
      p * (1 - p) * G) = (2 * G * p - (2 * G - (K + h))) ^ 2 := by
    linear_combination -hcert'
  have hmul : 0 ≤ 4 * G * (p * (2 * K - G) + (1 - p) * (K - h) -
      p * (1 - p) * G) := by rw [hid]; exact sq_nonneg _
  have hpos : 0 < 4 * G := by positivity
  have hle : (4 * G) * 0 ≤ (4 * G) * (p * (2 * K - G) + (1 - p) * (K - h) -
      p * (1 - p) * G) := by simpa using hmul
  nlinarith [hle, hpos]

/-- If `K` satisfies the quadratic certificate, no offer can make both
one-step continuation values strictly larger than `K` on the centered line. -/
lemma min_oneValue_center_le_of_certificate {G K h p q xf xt yf yt : ℝ}
    (hG : 0 < G) (hh : 0 ≤ h) (hKh : h ≤ K) (hKG : G / 2 ≤ K)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hcert : (K + h) ^ 2 = 4 * G * (2 * K - G))
    (hx : p * xf + q * xt = 0) (hy : p * yf + q * yt = 0)
    (hxf : xf - xt ≤ G) (hxt : xt - xf ≤ G)
    (hyf : yf - yt ≤ G) (hyt : yt - yf ≤ G) :
    min (oneValue G (h + xf, -h + yf)) (oneValue G (h + xt, -h + yt)) ≤ K := by
  by_contra! hcontra
  obtain ⟨hf, ht⟩ := lt_min_iff.1 hcontra
  by_cases hp0 : p = 0
  · subst p
    have hq1 : q = 1 := by linarith
    subst q
    simp only [zero_mul, zero_add, one_mul] at hx hy
    have hxt0 : xt = 0 := by linarith
    have hyt0 : yt = 0 := by linarith
    subst xt
    subst yt
    simp only [add_zero] at ht
    have hc := oneValue_center_le (G := G) (K := K) hh hKh hKG
    linarith
  by_cases hq0 : q = 0
  · subst q
    have hp1 : p = 1 := by linarith
    subst p
    simp only [zero_mul, zero_add, one_mul] at hx hy
    have hxf0 : xf = 0 := by linarith
    have hyf0 : yf = 0 := by linarith
    subst xf
    subst yf
    simp only [add_zero] at hf
    have hc := oneValue_center_le (G := G) (K := K) hh hKh hKG
    linarith
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
  have hX : 0 ≤ K - h := by linarith
  have hY : 0 ≤ K + h := by linarith
  have hS : 0 ≤ 2 * K - G := by linarith
  have hxf_q : xf ≤ q * G := fst_le_of_weighted hpq hx hq hxf
  have hxt_p : xt ≤ p * G := snd_le_of_weighted hpq hx hp hxt
  have hyf_q : yf ≤ q * G := fst_le_of_weighted hpq hy hq hyf
  have hyt_p : yt ≤ p * G := snd_le_of_weighted hpq hy hp hyt
  have hcertL := mixed_certificate_left hG hpq hcert
  have hcertR := mixed_certificate_right hG hpq hcert
  have hfv : K - h < xf ∨ K + h < yf ∨ 2 * K - G < xf + yf := by
    simp only [oneValue, lt_max_iff] at hf
    rcases hf with h1 | h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  have htv : K - h < xt ∨ K + h < yt ∨ 2 * K - G < xt + yt := by
    simp only [oneValue, lt_max_iff] at ht
    rcases ht with h1 | h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  rcases hfv with hXf | hYf | hSf <;> rcases htv with hXt | hYt | hSt
  · have h1 : 0 < p * xf := mul_pos hp' (hX.trans_lt hXf)
    have h2 : 0 < q * xt := mul_pos hq' (hX.trans_lt hXt)
    linarith
  · have hlt : 2 * K < G := by
      calc
        2 * K = (K - h) + (K + h) := by ring
        _ < q * G + p * G := add_lt_add (hXf.trans_le hxf_q) (hYt.trans_le hyt_p)
        _ = (p + q) * G := by ring
        _ = G := by rw [hpq, one_mul]
    linarith
  · have hqx : q * xt < -(p * (K - h)) := by
      have h1 := mul_lt_mul_of_pos_left hXf hp'
      nlinarith [hx]
    have hqy : q * yt ≤ q * (p * G) := mul_le_mul_of_nonneg_left hyt_p hq
    have hqS : q * (2 * K - G) < q * (xt + yt) := mul_lt_mul_of_pos_left hSt hq'
    nlinarith [hcertL]
  · have hlt : 2 * K < G := by
      calc
        2 * K = (K + h) + (K - h) := by ring
        _ < q * G + p * G := add_lt_add (hYf.trans_le hyf_q) (hXt.trans_le hxt_p)
        _ = (p + q) * G := by ring
        _ = G := by rw [hpq, one_mul]
    linarith
  · have h1 : 0 < p * yf := mul_pos hp' (hY.trans_lt hYf)
    have h2 : 0 < q * yt := mul_pos hq' (hY.trans_lt hYt)
    linarith
  · have hqy : q * yt < -(p * (K + h)) := by
      have h1 := mul_lt_mul_of_pos_left hYf hp'
      nlinarith [hy]
    have hqx : q * xt ≤ q * (p * G) := mul_le_mul_of_nonneg_left hxt_p hq
    have hqS : q * (2 * K - G) < q * (xt + yt) := mul_lt_mul_of_pos_left hSt hq'
    have hpXY : p * (K - h) ≤ p * (K + h) :=
      mul_le_mul_of_nonneg_left (by linarith) hp
    nlinarith [hcertL]
  · have hpx : p * xf < -(q * (K - h)) := by
      have h1 := mul_lt_mul_of_pos_left hXt hq'
      nlinarith [hx]
    have hpy : p * yf ≤ p * (q * G) := mul_le_mul_of_nonneg_left hyf_q hp
    have hpS : p * (2 * K - G) < p * (xf + yf) := mul_lt_mul_of_pos_left hSf hp'
    nlinarith [hcertR]
  · have hpy : p * yf < -(q * (K + h)) := by
      have h1 := mul_lt_mul_of_pos_left hYt hq'
      nlinarith [hy]
    have hpx : p * xf ≤ p * (q * G) := mul_le_mul_of_nonneg_left hxf_q hp
    have hpS : p * (2 * K - G) < p * (xf + yf) := mul_lt_mul_of_pos_left hSf hp'
    have hqXY : q * (K - h) ≤ q * (K + h) :=
      mul_le_mul_of_nonneg_left (by linarith) hq
    nlinarith [hcertR]
  · have hsum : p * (xf + yf) + q * (xt + yt) = 0 := by
      linear_combination hx + hy
    have h1 : 0 < p * (xf + yf) := mul_pos hp' (hS.trans_lt hSf)
    have h2 : 0 < q * (xt + yt) := mul_pos hq' (hS.trans_lt hSt)
    linarith

end SafeAgents.Ledger.TwoPersonRadialTwo

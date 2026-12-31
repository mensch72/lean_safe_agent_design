import Trial.Rules.LedgerTwoPersonValue

/-!
# Exact small-horizon values for the two-person shortfall game

The one-step value at an arbitrary state is a maximum of three linear
functionals.  At the origin, the two-step value is `(4 - 2 * sqrt 3) * G`.
-/

namespace SafeAgents.Ledger.TwoPersonSmallHorizons

open Finset SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue

/-- The exact value with one offer still to play. -/
noncomputable def oneValue (G : ℝ) (D : ℝ × ℝ) : ℝ :=
  max D.1 (max D.2 ((D.1 + D.2 + G) / 2))

lemma eq_mul_sub_of_weighted {p q x z : ℝ} (hpq : p + q = 1)
    (h : p * x + q * z = 0) : x = q * (x - z) := by
  calc
    x = (p + q) * x := by rw [hpq, one_mul]
    _ = q * (x - z) := by nlinarith

lemma eq_mul_sub_of_weighted' {p q x z : ℝ} (hpq : p + q = 1)
    (h : p * x + q * z = 0) : z = p * (z - x) := by
  calc
    z = (p + q) * z := by rw [hpq, one_mul]
    _ = p * (z - x) := by nlinarith

lemma fst_le_of_weighted {G p q x z : ℝ} (hpq : p + q = 1)
    (h : p * x + q * z = 0) (hq : 0 ≤ q) (hxf : x - z ≤ G) : x ≤ q * G := by
  rw [eq_mul_sub_of_weighted hpq h]
  exact mul_le_mul_of_nonneg_left hxf hq

lemma snd_le_of_weighted {G p q x z : ℝ} (hpq : p + q = 1)
    (h : p * x + q * z = 0) (hp : 0 ≤ p) (hxf : z - x ≤ G) : z ≤ p * G := by
  rw [eq_mul_sub_of_weighted' hpq h]
  exact mul_le_mul_of_nonneg_left hxf hp

/-- If the two thresholds have sum at least `G`, one action meets both. -/
lemma exists_safe_action {G p q xf xt yf yt A B : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hx : p * xf + q * xt = 0) (hy : p * yf + q * yt = 0)
    (hxf : xf - xt ≤ G) (hxt : xt - xf ≤ G)
    (hyf : yf - yt ≤ G) (hyt : yt - yf ≤ G)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : G ≤ A + B) :
    (xf ≤ A ∧ yf ≤ B) ∨ (xt ≤ A ∧ yt ≤ B) := by
  by_cases hp0 : p = 0
  · have hq1 : q = 1 := by linarith
    right
    subst p
    subst q
    simp only [zero_mul, zero_add, one_mul] at hx hy
    constructor <;> linarith
  by_cases hq0 : q = 0
  · have hp1 : p = 1 := by linarith
    left
    subst p
    subst q
    simp only [zero_mul, add_zero, one_mul] at hx hy
    constructor <;> linarith
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
  by_contra h
  have hfn : ¬(xf ≤ A ∧ yf ≤ B) := fun hf => h (Or.inl hf)
  have htn : ¬(xt ≤ A ∧ yt ≤ B) := fun ht => h (Or.inr ht)
  have hf : A < xf ∨ B < yf := by
    by_cases h1 : xf ≤ A
    · exact Or.inr (lt_of_not_ge fun h2 => hfn ⟨h1, h2⟩)
    · exact Or.inl (lt_of_not_ge h1)
  have ht : A < xt ∨ B < yt := by
    by_cases h1 : xt ≤ A
    · exact Or.inr (lt_of_not_ge fun h2 => htn ⟨h1, h2⟩)
    · exact Or.inl (lt_of_not_ge h1)
  rcases hf with hxf' | hyf' <;> rcases ht with hxt' | hyt'
  · have h1 : 0 < p * xf := mul_pos hp' (hA.trans_lt hxf')
    have h2 : 0 < q * xt := mul_pos hq' (hA.trans_lt hxt')
    linarith
  · have h1 : xf ≤ q * G := fst_le_of_weighted hpq hx hq hxf
    have h2 : yt ≤ p * G := snd_le_of_weighted hpq hy hp hyt
    have hlt : A + B < G := by
      calc
        A + B < q * G + p * G := add_lt_add (hxf'.trans_le h1) (hyt'.trans_le h2)
        _ = (p + q) * G := by ring
        _ = G := by rw [hpq, one_mul]
    exact (not_lt_of_ge hAB) hlt
  · have h1 : yf ≤ q * G := fst_le_of_weighted hpq hy hq hyf
    have h2 : xt ≤ p * G := snd_le_of_weighted hpq hx hp hxt
    have hlt : B + A < G := by
      calc
        B + A < q * G + p * G := add_lt_add (hyf'.trans_le h1) (hxt'.trans_le h2)
        _ = (p + q) * G := by ring
        _ = G := by rw [hpq, one_mul]
    linarith
  · have h1 : 0 < p * yf := mul_pos hp' (hB.trans_lt hyf')
    have h2 : 0 < q * yt := mul_pos hq' (hB.trans_lt hyt')
    linarith

lemma weighted_shiftMean (o : Offer Bool Bool) (hlaw : IsLaw o.lot) (j : Bool) :
    o.lot false * shiftMean o false j + o.lot true * shiftMean o true j = 0 := by
  have hsum : o.lot false + o.lot true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using hlaw.2
  simp only [shiftMean, Offer.mean, Fintype.sum_bool]
  linear_combination
    (o.lot false * o.gain false j + o.lot true * o.gain true j) * hsum

lemma shiftMean_sub_le {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G)
    (a b j : Bool) : shiftMean o a j - shiftMean o b j ≤ G := by
  dsimp only [shiftMean]
  linarith [ho.le b j, ho.nonneg a j]

/-- The one-step upper bound at an arbitrary accumulated shortfall pair. -/
lemma value_one_le_oneValue {G : ℝ} (hG : 0 ≤ G) (D : ℝ × ℝ) :
    value G 1 D ≤ oneValue G D := by
  change sSup (nextValues G (value G 0) D) ≤ oneValue G D
  apply csSup_le (nextValues_nonempty hG _ _)
  rintro x ⟨o, ho, rfl⟩
  let A := oneValue G D - D.1
  let B := oneValue G D - D.2
  have hA : 0 ≤ A := sub_nonneg.2 (le_max_left _ _)
  have hB : 0 ≤ B := sub_nonneg.2 ((le_max_left _ _).trans (le_max_right _ _))
  have hAB : G ≤ A + B := by
    have h := (le_max_right D.2 ((D.1 + D.2 + G) / 2)).trans
      (le_max_right D.1 (max D.2 ((D.1 + D.2 + G) / 2)))
    dsimp only [A, B, oneValue]
    linarith
  obtain h | h := exists_safe_action (p := o.lot false) (q := o.lot true)
    (ho.law.1 false) (ho.law.1 true)
    (by simpa only [Fintype.sum_bool, add_comm] using ho.law.2)
    (weighted_shiftMean o ho.law true) (weighted_shiftMean o ho.law false)
    (shiftMean_sub_le ho false true true) (shiftMean_sub_le ho true false true)
    (shiftMean_sub_le ho false true false) (shiftMean_sub_le ho true false false)
    hA hB hAB
  · refine (min_le_left _ _).trans ?_
    simp only [value, move]
    apply max_le <;> dsimp only [A, B] at h <;> linarith [h.1, h.2]
  · refine (min_le_right _ _).trans ?_
    simp only [value, move]
    apply max_le <;> dsimp only [A, B] at h <;> linarith [h.1, h.2]

/-- An offer which helps exactly one person, with lot probability `p` on `false`. -/
noncomputable def asymmetricOffer (p G : ℝ) : Offer Bool Bool :=
  own (fun a => if a then 1 - p else p) (fun _ => G)

lemma asymmetricOffer_within {p G : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hG : 0 ≤ G) :
    (asymmetricOffer p G).Within G := by
  unfold asymmetricOffer
  apply own_within
  · constructor
    · intro a
      cases a <;> simp <;> linarith
    · simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
      ring
  · intro j
    exact ⟨hG, le_rfl⟩

lemma asymmetricOffer_shift_false_true (p G : ℝ) :
    shiftMean (asymmetricOffer p G) false true = (1 - p) * G := by
  simp [asymmetricOffer, shiftMean_own, shift]

lemma asymmetricOffer_shift_false_false (p G : ℝ) :
    shiftMean (asymmetricOffer p G) false false = p * G - G := by
  simp [asymmetricOffer, shiftMean_own, shift]

lemma asymmetricOffer_shift_true_true (p G : ℝ) :
    shiftMean (asymmetricOffer p G) true true = (1 - p) * G - G := by
  simp [asymmetricOffer, shiftMean_own, shift]

lemma asymmetricOffer_shift_true_false (p G : ℝ) :
    shiftMean (asymmetricOffer p G) true false = p * G := by
  simp [asymmetricOffer, shiftMean_own, shift]

/-- The closed form for the value with one offer remaining. -/
lemma value_one_eq_oneValue {G : ℝ} (hG : 0 ≤ G) (D : ℝ × ℝ) :
    value G 1 D = oneValue G D := by
  apply le_antisymm (value_one_le_oneValue hG D)
  change oneValue G D ≤ sSup (nextValues G (value G 0) D)
  apply le_of_forall_lt
  intro w hw
  let C := (w + oneValue G D) / 2
  have hwC : w < C := by dsimp only [C]; linarith
  have hCF : C < oneValue G D := by dsimp only [C]; linarith
  by_cases hCM : C < max D.1 D.2
  · have hmem : max D.1 D.2 ∈ nextValues G (value G 0) D := by
      refine ⟨zeroOffer, zeroOffer_within hG, ?_⟩
      rw [move_zeroOffer, move_zeroOffer]
      simp only [value, min_self]
    exact lt_csSup_of_lt (nextValues_bddAbove hG 0 D) hmem (hwC.trans hCM)
  · have hMC : max D.1 D.2 ≤ C := le_of_not_gt hCM
    have hD1 : D.1 ≤ C := (le_max_left _ _).trans hMC
    have hD2 : D.2 ≤ C := (le_max_right _ _).trans hMC
    have hCS : C < (D.1 + D.2 + G) / 2 := by
      by_contra! hS
      have hle : oneValue G D ≤ C := max_le hD1 (max_le hD2 hS)
      linarith
    let A := C - D.1
    let B := C - D.2
    have hA : 0 ≤ A := sub_nonneg.2 hD1
    have hB : 0 ≤ B := sub_nonneg.2 hD2
    have hAB : A + B < G := by
      dsimp only [A, B]
      linarith
    have hGpos : 0 < G := by linarith
    let p := (G + B - A) / (2 * G)
    have hp0 : 0 ≤ p := by
      have hnum : 0 < G + B - A := by linarith
      have hden : 0 < 2 * G := by positivity
      exact (div_pos hnum hden).le
    have hp1 : p ≤ 1 := by
      dsimp only [p]
      rw [div_le_one (by positivity : 0 < 2 * G)]
      linarith
    have hpG : p * G = (G + B - A) / 2 := by
      dsimp only [p]
      field_simp
    have h1pG : (1 - p) * G = (G + A - B) / 2 := by
      calc
        (1 - p) * G = G - p * G := by ring
        _ = (G + A - B) / 2 := by rw [hpG]; ring
    have hAf : A < (1 - p) * G := by rw [h1pG]; linarith
    have hBt : B < p * G := by rw [hpG]; linarith
    let o := asymmetricOffer p G
    have ho : o.Within G := asymmetricOffer_within hp0 hp1 hG
    let x := min (value G 0 (move D o false)) (value G 0 (move D o true))
    have hmem : x ∈ nextValues G (value G 0) D := ⟨o, ho, rfl⟩
    apply lt_csSup_of_lt (nextValues_bddAbove hG 0 D) hmem
    apply hwC.trans
    have hCf : C < value G 0 (move D o false) := by
      simp only [value, move]
      apply lt_max_iff.2
      left
      rw [show shiftMean o false true = (1 - p) * G from
        asymmetricOffer_shift_false_true p G]
      dsimp only [A] at hAf
      linarith
    have hCt : C < value G 0 (move D o true) := by
      simp only [value, move]
      apply lt_max_iff.2
      right
      rw [show shiftMean o true false = p * G from asymmetricOffer_shift_true_false p G]
      dsimp only [B] at hBt
      linarith
    exact lt_min_iff.2 ⟨hCf, hCt⟩

lemma oneValue_zero {G : ℝ} (hG : 0 ≤ G) : oneValue G (0, 0) = G / 2 := by
  have h : 0 ≤ G / 2 := by positivity
  simp [oneValue, max_eq_right h]

lemma sqrt_three_gt_one : 1 < Real.sqrt 3 := by
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num

lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
  norm_num

lemma half_lt_two_constant : (1 / 2 : ℝ) < 4 - 2 * Real.sqrt 3 := by
  have h : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 7 / 4)]
    norm_num
  linarith

lemma two_constant_pos : 0 < 4 - 2 * Real.sqrt 3 := by
  linarith [sqrt_three_lt_two]

/-- The strict inequality obtained when one action violates a coordinate
threshold and the other violates the sum threshold. -/
lemma mixed_violation_bound {G p q K xf xt yf yt : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hx : p * xf + q * xt = 0) (hy : p * yf + q * yt = 0)
    (hyt : yt - yf ≤ G) (hX : K < xf) (hS : 2 * K - G < xt + yt) :
    K * (p + 2 * q) < q * G * (1 + p) := by
  have hqx : q * xt = -(p * xf) := by nlinarith
  have hpx : p * K < p * xf := mul_lt_mul_of_pos_left hX hp
  have hqxt : q * xt < -(p * K) := by linarith
  have hyt_bound : yt ≤ p * G := snd_le_of_weighted hpq hy hp.le hyt
  have hqy : q * yt ≤ q * (p * G) := mul_le_mul_of_nonneg_left hyt_bound hq.le
  have hqs : q * (2 * K - G) < q * (xt + yt) := mul_lt_mul_of_pos_left hS hq
  nlinarith

/-- The algebraic identity at the optimizing constant: the difference is a square. -/
lemma one_sub_sq_le_two_constant (p : ℝ) :
    1 - p ^ 2 ≤ (4 - 2 * Real.sqrt 3) * (2 - p) := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [sq_nonneg (p - (2 - Real.sqrt 3))]

lemma constant_mixed_impossible {G p q : ℝ} (hG : 0 < G)
    (_hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (h : (4 - 2 * Real.sqrt 3) * G * (p + 2 * q) < q * G * (1 + p)) : False := by
  have hq' : q = 1 - p := by linarith
  have hcoef : 0 < p + 2 * q := by nlinarith
  have hpoly := mul_le_mul_of_nonneg_left (one_sub_sq_le_two_constant p) hG.le
  have hopp : q * G * (1 + p) ≤
      (4 - 2 * Real.sqrt 3) * G * (p + 2 * q) := by
    calc
      q * G * (1 + p) = G * (1 - p ^ 2) := by rw [hq']; ring
      _ ≤ G * ((4 - 2 * Real.sqrt 3) * (2 - p)) := hpoly
      _ = (4 - 2 * Real.sqrt 3) * G * (p + 2 * q) := by rw [hq']; ring
  linarith

/-- The exact horizon-two bound for arbitrary normalized action shifts. -/
lemma min_oneValue_le_two_constant {G p q xf xt yf yt : ℝ}
    (hG : 0 < G) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (hx : p * xf + q * xt = 0) (hy : p * yf + q * yt = 0)
    (hxf : xf - xt ≤ G) (hxt : xt - xf ≤ G)
    (hyf : yf - yt ≤ G) (hyt : yt - yf ≤ G) :
    min (oneValue G (xf, yf)) (oneValue G (xt, yt)) ≤
      (4 - 2 * Real.sqrt 3) * G := by
  by_contra! h
  let K := (4 - 2 * Real.sqrt 3) * G
  change K < min (oneValue G (xf, yf)) (oneValue G (xt, yt)) at h
  obtain ⟨hf, ht⟩ := lt_min_iff.1 h
  have hKhalf : G / 2 < K := by
    calc
      G / 2 = G * (1 / 2) := by ring
      _ < G * (4 - 2 * Real.sqrt 3) := mul_lt_mul_of_pos_left half_lt_two_constant hG
      _ = K := by dsimp only [K]; ring
  have hTpos : 0 < 2 * K - G := by linarith
  by_cases hp0 : p = 0
  · have hq1 : q = 1 := by linarith
    subst p
    subst q
    simp only [zero_mul, zero_add, one_mul] at hx hy
    have hxt0 : xt = 0 := by linarith
    have hyt0 : yt = 0 := by linarith
    subst xt
    subst yt
    rw [oneValue_zero hG.le] at ht
    linarith
  by_cases hq0 : q = 0
  · have hp1 : p = 1 := by linarith
    subst p
    subst q
    simp only [zero_mul, add_zero, one_mul] at hx hy
    have hxf0 : xf = 0 := by linarith
    have hyf0 : yf = 0 := by linarith
    subst xf
    subst yf
    rw [oneValue_zero hG.le] at hf
    linarith
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
  have hfv : K < xf ∨ K < yf ∨ 2 * K - G < xf + yf := by
    simp only [oneValue, lt_max_iff] at hf
    rcases hf with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (by linarith))
  have htv : K < xt ∨ K < yt ∨ 2 * K - G < xt + yt := by
    simp only [oneValue, lt_max_iff] at ht
    rcases ht with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (by linarith))
  rcases hfv with hXf | hYf | hSf <;> rcases htv with hXt | hYt | hSt
  · have h1 : 0 < p * xf := mul_pos hp' (by linarith [hKhalf] : 0 < xf)
    have h2 : 0 < q * xt := mul_pos hq' (by linarith [hKhalf] : 0 < xt)
    linarith
  · have h1 : xf ≤ q * G := fst_le_of_weighted hpq hx hq hxf
    have h2 : yt ≤ p * G := snd_le_of_weighted hpq hy hp hyt
    have hlt : 2 * K < G := by
      calc
        2 * K = K + K := by ring
        _ < q * G + p * G := add_lt_add (hXf.trans_le h1) (hYt.trans_le h2)
        _ = (p + q) * G := by ring
        _ = G := by rw [hpq, one_mul]
    linarith
  · apply constant_mixed_impossible hG hp hq hpq
    simpa only [K] using mixed_violation_bound hp' hq' hpq hx hy hyt hXf hSt
  · have h1 : yf ≤ q * G := fst_le_of_weighted hpq hy hq hyf
    have h2 : xt ≤ p * G := snd_le_of_weighted hpq hx hp hxt
    have hlt : 2 * K < G := by
      calc
        2 * K = K + K := by ring
        _ < q * G + p * G := add_lt_add (hYf.trans_le h1) (hXt.trans_le h2)
        _ = (p + q) * G := by ring
        _ = G := by rw [hpq, one_mul]
    linarith
  · have h1 : 0 < p * yf := mul_pos hp' (by linarith [hKhalf] : 0 < yf)
    have h2 : 0 < q * yt := mul_pos hq' (by linarith [hKhalf] : 0 < yt)
    linarith
  · apply constant_mixed_impossible hG hp hq hpq
    have hb := mixed_violation_bound (xf := yf) (xt := yt) (yf := xf) (yt := xt)
      hp' hq' hpq hy hx hxt hYf (by linarith [hSt] : 2 * K - G < yt + xt)
    simpa only [K] using hb
  · apply constant_mixed_impossible hG hq hp (by linarith [hpq] : q + p = 1)
    have hb := mixed_violation_bound (p := q) (q := p) (xf := xt) (xt := xf)
      (yf := yt) (yt := yf) hq' hp' (by linarith [hpq] : q + p = 1)
      (by nlinarith [hx] : q * xt + p * xf = 0)
      (by nlinarith [hy] : q * yt + p * yf = 0) hyf hXt hSf
    simpa only [K] using hb
  · apply constant_mixed_impossible hG hq hp (by linarith [hpq] : q + p = 1)
    have hb := mixed_violation_bound (p := q) (q := p) (xf := yt) (xt := yf)
      (yf := xt) (yt := xf) hq' hp' (by linarith [hpq] : q + p = 1)
      (by nlinarith [hy] : q * yt + p * yf = 0)
      (by nlinarith [hx] : q * xt + p * xf = 0) hxf hYt
      (by linarith [hSf] : 2 * K - G < yf + xf)
    simpa only [K] using hb
  · have hsum : p * (xf + yf) + q * (xt + yt) = 0 := by nlinarith
    have h1 : 0 < p * (xf + yf) := mul_pos hp' (hTpos.trans hSf)
    have h2 : 0 < q * (xt + yt) := mul_pos hq' (hTpos.trans hSt)
    linarith

lemma min_value_one_move_le_two_constant {G : ℝ} (hG : 0 < G)
    (o : Offer Bool Bool) (ho : o.Within G) :
    min (value G 1 (move (0, 0) o false)) (value G 1 (move (0, 0) o true)) ≤
      (4 - 2 * Real.sqrt 3) * G := by
  simp only [value_one_eq_oneValue hG.le, move, zero_add]
  apply min_oneValue_le_two_constant hG (ho.law.1 false) (ho.law.1 true)
    (by simpa only [Fintype.sum_bool, add_comm] using ho.law.2)
    (weighted_shiftMean o ho.law true) (weighted_shiftMean o ho.law false)
    (shiftMean_sub_le ho false true true) (shiftMean_sub_le ho true false true)
    (shiftMean_sub_le ho false true false) (shiftMean_sub_le ho true false false)

lemma value_two_le_two_constant {G : ℝ} (hG : 0 < G) :
    value G 2 (0, 0) ≤ (4 - 2 * Real.sqrt 3) * G := by
  change sSup (nextValues G (value G 1) (0, 0)) ≤ (4 - 2 * Real.sqrt 3) * G
  apply csSup_le (nextValues_nonempty hG.le _ _)
  rintro x ⟨o, ho, rfl⟩
  exact min_value_one_move_le_two_constant hG o ho

/-- The lot in the optimizing two-step offer. -/
noncomputable def optimalLot (a : Bool) : ℝ :=
  if a then Real.sqrt 3 - 1 else 2 - Real.sqrt 3

/-- The gains in the optimizing two-step offer. -/
noncomputable def optimalGain (G : ℝ) (a : Bool) : ℝ :=
  if a then (Real.sqrt 3 - 1) * G else G

/-- An offer attaining the exact two-step value at the origin. -/
noncomputable def optimalOffer (G : ℝ) : Offer Bool Bool :=
  own optimalLot (optimalGain G)

lemma optimalLot_false : optimalLot false = 2 - Real.sqrt 3 := rfl
lemma optimalLot_true : optimalLot true = Real.sqrt 3 - 1 := rfl
lemma optimalGain_false (G : ℝ) : optimalGain G false = G := rfl
lemma optimalGain_true (G : ℝ) : optimalGain G true = (Real.sqrt 3 - 1) * G := rfl

lemma optimalLot_law : IsLaw optimalLot := by
  constructor
  · intro a
    cases a
    · rw [optimalLot_false]
      linarith [sqrt_three_lt_two]
    · rw [optimalLot_true]
      linarith [sqrt_three_gt_one]
  · simp only [optimalLot, Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false]
    ring

lemma optimalOffer_within {G : ℝ} (hG : 0 ≤ G) : (optimalOffer G).Within G := by
  unfold optimalOffer
  apply own_within optimalLot_law
  intro j
  cases j
  · rw [optimalGain_false]
    exact ⟨hG, le_rfl⟩
  · rw [optimalGain_true]
    have hq0 : 0 ≤ Real.sqrt 3 - 1 := by linarith [sqrt_three_gt_one]
    have hq1 : Real.sqrt 3 - 1 ≤ 1 := by linarith [sqrt_three_lt_two]
    constructor
    · exact mul_nonneg hq0 hG
    · calc
        (Real.sqrt 3 - 1) * G ≤ 1 * G := mul_le_mul_of_nonneg_right hq1 hG
        _ = G := one_mul G

lemma sqrt_three_sub_one_sq : (Real.sqrt 3 - 1) ^ 2 = 4 - 2 * Real.sqrt 3 := by
  have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma optimal_shift_false_true (G : ℝ) :
    shiftMean (optimalOffer G) false true = (4 - 2 * Real.sqrt 3) * G := by
  rw [optimalOffer, shiftMean_own]
  simp only [shift, optimalLot_true, optimalGain_true, Bool.false_eq_true, ite_false, sub_zero]
  linear_combination G * (Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num))

lemma optimal_shift_false_false (G : ℝ) :
    shiftMean (optimalOffer G) false false = (1 - Real.sqrt 3) * G := by
  rw [optimalOffer, shiftMean_own]
  simp only [shift, optimalLot_false, optimalGain_false, ite_true]
  ring

lemma optimal_shift_true_true (G : ℝ) :
    shiftMean (optimalOffer G) true true = (5 - 3 * Real.sqrt 3) * G := by
  rw [optimalOffer, shiftMean_own]
  simp only [shift, optimalLot_true, optimalGain_true, ite_true]
  linear_combination G * (Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num))

lemma optimal_shift_true_false (G : ℝ) :
    shiftMean (optimalOffer G) true false = (2 - Real.sqrt 3) * G := by
  rw [optimalOffer, shiftMean_own]
  simp [shift, optimalLot_false, optimalGain_false]

lemma optimal_move_false (G : ℝ) :
    move (0, 0) (optimalOffer G) false =
      ((4 - 2 * Real.sqrt 3) * G, (1 - Real.sqrt 3) * G) := by
  apply Prod.ext
  · change 0 + shiftMean (optimalOffer G) false true = (4 - 2 * Real.sqrt 3) * G
    rw [zero_add, optimal_shift_false_true]
  · change 0 + shiftMean (optimalOffer G) false false = (1 - Real.sqrt 3) * G
    rw [zero_add, optimal_shift_false_false]

lemma optimal_move_true (G : ℝ) :
    move (0, 0) (optimalOffer G) true =
      ((5 - 3 * Real.sqrt 3) * G, (2 - Real.sqrt 3) * G) := by
  apply Prod.ext
  · change 0 + shiftMean (optimalOffer G) true true = (5 - 3 * Real.sqrt 3) * G
    rw [zero_add, optimal_shift_true_true]
  · change 0 + shiftMean (optimalOffer G) true false = (2 - Real.sqrt 3) * G
    rw [zero_add, optimal_shift_true_false]

lemma value_one_optimal_false {G : ℝ} (hG : 0 ≤ G) :
    value G 1 (move (0, 0) (optimalOffer G) false) = (4 - 2 * Real.sqrt 3) * G := by
  rw [value_one_eq_oneValue hG, optimal_move_false]
  have hp : 0 ≤ 2 - Real.sqrt 3 := by linarith [sqrt_three_lt_two]
  unfold oneValue
  apply max_eq_left
  apply max_le
  · nlinarith [mul_nonneg (show 0 ≤ 3 - Real.sqrt 3 by linarith [sqrt_three_lt_two]) hG]
  · nlinarith [mul_nonneg hp hG]

lemma value_one_optimal_true {G : ℝ} (hG : 0 ≤ G) :
    value G 1 (move (0, 0) (optimalOffer G) true) = (4 - 2 * Real.sqrt 3) * G := by
  rw [value_one_eq_oneValue hG, optimal_move_true]
  have hp : 0 ≤ 2 - Real.sqrt 3 := by linarith [sqrt_three_lt_two]
  have hq : 0 ≤ Real.sqrt 3 - 1 := by linarith [sqrt_three_gt_one]
  have hx : (5 - 3 * Real.sqrt 3) * G ≤ (4 - 2 * Real.sqrt 3) * G := by
    nlinarith [mul_nonneg hq hG]
  have hy : (2 - Real.sqrt 3) * G ≤ (4 - 2 * Real.sqrt 3) * G := by
    nlinarith [mul_nonneg hp hG]
  unfold oneValue
  have hS : ((5 - 3 * Real.sqrt 3) * G + (2 - Real.sqrt 3) * G + G) / 2 =
      (4 - 2 * Real.sqrt 3) * G := by ring
  rw [hS, max_eq_right hy, max_eq_right hx]

lemma optimalOffer_mem_nextValues {G : ℝ} (hG : 0 ≤ G) :
    (4 - 2 * Real.sqrt 3) * G ∈ nextValues G (value G 1) (0, 0) := by
  refine ⟨optimalOffer G, optimalOffer_within hG, ?_⟩
  rw [value_one_optimal_false hG, value_one_optimal_true hG, min_self]

/-- The exact two-person value at the origin with two offers remaining. -/
theorem value_two_origin_pos {G : ℝ} (hG : 0 < G) :
    value G 2 (0, 0) = (4 - 2 * Real.sqrt 3) * G := by
  apply le_antisymm (value_two_le_two_constant hG)
  change (4 - 2 * Real.sqrt 3) * G ≤ sSup (nextValues G (value G 1) (0, 0))
  exact le_csSup (nextValues_bddAbove hG.le 1 (0, 0)) (optimalOffer_mem_nextValues hG.le)

end SafeAgents.Ledger.TwoPersonSmallHorizons

import Mathlib
import Trial.Rules.LedgerTwoPersonRadialTwo

/-!
# An exact shift normal form for two-person offers

A valid two-action offer is completely described, for the purposes of the game,
by its lot probability and its four shortfall shifts.  This file proves both
directions of that representation and rewrites `nextValues` using it.
-/

namespace SafeAgents.Ledger.TwoPersonNormalForm

open Finset SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers
  SafeAgents.Ledger.TwoPersonValue SafeAgents.Ledger.TwoPersonSmallHorizons
  SafeAgents.Ledger.TwoPersonRadialTwo

/-- The five real parameters and the exact validity conditions for a two-action
offer in shortfall-shift coordinates.  Here `p` is the probability of `false`;
`xf`, `xt` are the first-coordinate shifts after `false`, `true`, and `yf`, `yt`
are the corresponding second-coordinate shifts. -/
structure ShiftData (G : ℝ) where
  p : ℝ
  xf : ℝ
  xt : ℝ
  yf : ℝ
  yt : ℝ
  hp0 : 0 ≤ p
  hp1 : p ≤ 1
  hx : p * xf + (1 - p) * xt = 0
  hy : p * yf + (1 - p) * yt = 0
  hxf : xf - xt ≤ G
  hxt : xt - xf ≤ G
  hyf : yf - yt ≤ G
  hyt : yt - yf ≤ G

namespace ShiftData

/-- Realize shift data by the canonical offer from `LedgerTwoPersonRadialTwo`. -/
noncomputable def offer {G : ℝ} (d : ShiftData G) : Offer Bool Bool :=
  shiftOffer d.p d.xf d.xt d.yf d.yt

theorem offer_within {G : ℝ} (hG : 0 ≤ G) (d : ShiftData G) : d.offer.Within G := by
  unfold offer
  exact shiftOffer_within hG d.hp0 d.hp1 d.hx d.hy d.hxf d.hxt d.hyf d.hyt

theorem move_false {G : ℝ} (d : ShiftData G) (D : ℝ × ℝ) :
    move D d.offer false = (D.1 + d.xf, D.2 + d.yf) := by
  unfold offer
  exact move_shiftOffer_false D d.hx d.hy

theorem move_true {G : ℝ} (d : ShiftData G) (D : ℝ × ℝ) :
    move D d.offer true = (D.1 + d.xt, D.2 + d.yt) := by
  unfold offer
  exact move_shiftOffer_true D d.hx d.hy

/-- All four shifts are bounded by the gain bound. -/
theorem abs_xf_le {G : ℝ} (hG : 0 ≤ G) (d : ShiftData G) : |d.xf| ≤ G := by
  have h := abs_shiftMean_le (offer_within hG d) false true
  change |shiftMean d.offer false true| ≤ G at h
  rw [show shiftMean d.offer false true = d.xf from
    shiftOffer_shift_false_true d.hx] at h
  exact h

theorem abs_xt_le {G : ℝ} (hG : 0 ≤ G) (d : ShiftData G) : |d.xt| ≤ G := by
  have h := abs_shiftMean_le (offer_within hG d) true true
  change |shiftMean d.offer true true| ≤ G at h
  rw [show shiftMean d.offer true true = d.xt from
    shiftOffer_shift_true_true d.hx] at h
  exact h

theorem abs_yf_le {G : ℝ} (hG : 0 ≤ G) (d : ShiftData G) : |d.yf| ≤ G := by
  have h := abs_shiftMean_le (offer_within hG d) false false
  change |shiftMean d.offer false false| ≤ G at h
  rw [show shiftMean d.offer false false = d.yf from
    shiftOffer_shift_false_false d.hy] at h
  exact h

theorem abs_yt_le {G : ℝ} (hG : 0 ≤ G) (d : ShiftData G) : |d.yt| ≤ G := by
  have h := abs_shiftMean_le (offer_within hG d) true false
  change |shiftMean d.offer true false| ≤ G at h
  rw [show shiftMean d.offer true false = d.yt from
    shiftOffer_shift_true_false d.hy] at h
  exact h

end ShiftData

/-- Every valid offer has exactly the same game moves as a canonical shift
offer.  This is the exhaustive direction of the normal form. -/
theorem exists_shiftData_of_within {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G) :
    ∃ d : ShiftData G, ∀ a j, shiftMean o a j = shiftMean d.offer a j := by
  let p := o.lot false
  let xf := shiftMean o false true
  let xt := shiftMean o true true
  let yf := shiftMean o false false
  let yt := shiftMean o true false
  have hp0 : 0 ≤ p := ho.law.1 false
  have hsum : o.lot true + o.lot false = 1 := by
    simpa only [Fintype.sum_bool] using ho.law.2
  have hp1 : p ≤ 1 := by
    dsimp only [p]
    linarith [ho.law.1 true]
  have hlot : o.lot true = 1 - p := by
    dsimp only [p]
    linarith
  have hx : p * xf + (1 - p) * xt = 0 := by
    have h := weighted_shiftMean o ho.law true
    rw [hlot] at h
    exact h
  have hy : p * yf + (1 - p) * yt = 0 := by
    have h := weighted_shiftMean o ho.law false
    rw [hlot] at h
    exact h
  let d : ShiftData G :=
    ⟨p, xf, xt, yf, yt, hp0, hp1, hx, hy,
      shiftMean_sub_le ho false true true, shiftMean_sub_le ho true false true,
      shiftMean_sub_le ho false true false, shiftMean_sub_le ho true false false⟩
  refine ⟨d, ?_⟩
  intro a j
  cases a with
  | false =>
      cases j with
      | false => exact (shiftOffer_shift_false_false d.hy).symm
      | true => exact (shiftOffer_shift_false_true d.hx).symm
  | true =>
      cases j with
      | false => exact (shiftOffer_shift_true_false d.hy).symm
      | true => exact (shiftOffer_shift_true_true d.hx).symm

/-- The values obtainable from one offer are exactly the values obtained from
canonical shift data. -/
def shiftValues (G : ℝ) (v : ℝ × ℝ → ℝ) (D : ℝ × ℝ) : Set ℝ :=
  {x | ∃ d : ShiftData G,
    x = min (v (D.1 + d.xf, D.2 + d.yf)) (v (D.1 + d.xt, D.2 + d.yt))}

theorem mem_shiftValues_of_mem_nextValues {G : ℝ} {v : ℝ × ℝ → ℝ} {D : ℝ × ℝ}
    {x : ℝ} (hx : x ∈ nextValues G v D) : x ∈ shiftValues G v D := by
  rcases hx with ⟨o, ho, rfl⟩
  obtain ⟨d, hd⟩ := exists_shiftData_of_within ho
  refine ⟨d, ?_⟩
  have hf : move D o false = (D.1 + d.xf, D.2 + d.yf) := by
    calc
      move D o false = move D d.offer false := by
        apply Prod.ext
        · simp only [move]
          rw [hd false true]
        · simp only [move]
          rw [hd false false]
      _ = (D.1 + d.xf, D.2 + d.yf) := d.move_false D
  have ht : move D o true = (D.1 + d.xt, D.2 + d.yt) := by
    calc
      move D o true = move D d.offer true := by
        apply Prod.ext
        · simp only [move]
          rw [hd true true]
        · simp only [move]
          rw [hd true false]
      _ = (D.1 + d.xt, D.2 + d.yt) := d.move_true D
  rw [hf, ht]

theorem mem_nextValues_of_mem_shiftValues {G : ℝ} (hG : 0 ≤ G)
    {v : ℝ × ℝ → ℝ} {D : ℝ × ℝ} {x : ℝ} (hx : x ∈ shiftValues G v D) :
    x ∈ nextValues G v D := by
  rcases hx with ⟨d, rfl⟩
  refine ⟨d.offer, d.offer_within hG, ?_⟩
  rw [d.move_false, d.move_true]

/-- Exact normal-form rewrite of the one-step adversarial set. -/
theorem nextValues_eq_shiftValues (G : ℝ) (hG : 0 ≤ G)
    (v : ℝ × ℝ → ℝ) (D : ℝ × ℝ) :
    nextValues G v D = shiftValues G v D := by
  ext x
  constructor
  · exact mem_shiftValues_of_mem_nextValues
  · exact mem_nextValues_of_mem_shiftValues hG

/-- The Bellman recursion in shift coordinates. -/
theorem value_succ_eq_sSup_shiftValues (G : ℝ) (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ) :
    value G (n + 1) D = sSup (shiftValues G (value G n) D) := by
  change sSup (nextValues G (value G n) D) = _
  rw [nextValues_eq_shiftValues G hG]

/-! ## Compact parameter space and attainment -/

/-- A five-coordinate vector containing `p, xf, xt, yf, yt`. -/
abbrev ShiftVector := Fin 5 → ℝ

namespace ShiftVector

/-- Validity of a shift vector, written using coordinate projections. -/
def Valid (G : ℝ) (x : ShiftVector) : Prop :=
  0 ≤ x 0 ∧ x 0 ≤ 1 ∧
    x 0 * x 1 + (1 - x 0) * x 2 = 0 ∧
    x 0 * x 3 + (1 - x 0) * x 4 = 0 ∧
    x 1 - x 2 ≤ G ∧ x 2 - x 1 ≤ G ∧
    x 3 - x 4 ≤ G ∧ x 4 - x 3 ≤ G

/-- Convert a valid vector to the structured normal form. -/
def toData {G : ℝ} (x : ShiftVector) (h : Valid G x) : ShiftData G where
  p := x 0
  xf := x 1
  xt := x 2
  yf := x 3
  yt := x 4
  hp0 := h.1
  hp1 := h.2.1
  hx := h.2.2.1
  hy := h.2.2.2.1
  hxf := h.2.2.2.2.1
  hxt := h.2.2.2.2.2.1
  hyf := h.2.2.2.2.2.2.1
  hyt := h.2.2.2.2.2.2.2

/-- Convert structured normal form to a vector. -/
def toVector {G : ℝ} (d : ShiftData G) : ShiftVector :=
  ![d.p, d.xf, d.xt, d.yf, d.yt]

theorem valid_toVector {G : ℝ} (d : ShiftData G) : Valid G (toVector d) := by
  change 0 ≤ d.p ∧ d.p ≤ 1 ∧
    d.p * d.xf + (1 - d.p) * d.xt = 0 ∧
    d.p * d.yf + (1 - d.p) * d.yt = 0 ∧
    d.xf - d.xt ≤ G ∧ d.xt - d.xf ≤ G ∧
    d.yf - d.yt ≤ G ∧ d.yt - d.yf ≤ G
  exact ⟨d.hp0, d.hp1, d.hx, d.hy, d.hxf, d.hxt, d.hyf, d.hyt⟩

/-- The set of all valid shift vectors. -/
def validVectors (G : ℝ) : Set ShiftVector := {x | Valid G x}

/-- A compact product box containing all valid shift vectors. -/
def vectorBox (G : ℝ) : Set ShiftVector :=
  Set.univ.pi fun i => if i = 0 then Set.Icc 0 1 else Set.Icc (-G) G

/-- The two-action continuation value as a function of shift coordinates. -/
def vectorValue (v : ℝ × ℝ → ℝ) (D : ℝ × ℝ) (x : ShiftVector) : ℝ :=
  min (v (D.1 + x 1, D.2 + x 3)) (v (D.1 + x 2, D.2 + x 4))

theorem validVectors_nonempty {G : ℝ} (hG : 0 ≤ G) : (validVectors G).Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  simp [validVectors, Valid, hG]

theorem isClosed_validVectors (G : ℝ) : IsClosed (validVectors G) := by
  simp only [validVectors, Valid, Set.ofPred_and]
  repeat' apply IsClosed.inter
  all_goals
    first
    | (apply isClosed_le <;> fun_prop)
    | (apply isClosed_eq <;> fun_prop)

theorem isCompact_vectorBox (G : ℝ) : IsCompact (vectorBox G) := by
  unfold vectorBox
  apply isCompact_univ_pi
  intro i
  by_cases hi : i = 0
  · simp [hi]
    exact isCompact_Icc
  · simp [hi]
    exact isCompact_Icc

theorem coordinate_bounds {G : ℝ} (hG : 0 ≤ G) {x : ShiftVector}
    (hx : Valid G x) :
    x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc (-G) G ∧
      x 2 ∈ Set.Icc (-G) G ∧ x 3 ∈ Set.Icc (-G) G ∧
      x 4 ∈ Set.Icc (-G) G := by
  have hxf := (toData x hx).abs_xf_le hG
  have hxt := (toData x hx).abs_xt_le hG
  have hyf := (toData x hx).abs_yf_le hG
  have hyt := (toData x hx).abs_yt_le hG
  change |x 1| ≤ G at hxf
  change |x 2| ≤ G at hxt
  change |x 3| ≤ G at hyf
  change |x 4| ≤ G at hyt
  exact ⟨⟨hx.1, hx.2.1⟩, abs_le.mp hxf, abs_le.mp hxt,
    abs_le.mp hyf, abs_le.mp hyt⟩

theorem validVectors_subset_vectorBox {G : ℝ} (hG : 0 ≤ G) :
    validVectors G ⊆ vectorBox G := by
  intro x hx i
  rcases coordinate_bounds hG hx with ⟨h0, h1, h2, h3, h4⟩
  fin_cases i
  · simpa [vectorBox] using h0
  · simpa [vectorBox] using h1
  · simpa [vectorBox] using h2
  · simpa [vectorBox] using h3
  · simpa [vectorBox] using h4

theorem isCompact_validVectors {G : ℝ} (hG : 0 ≤ G) : IsCompact (validVectors G) :=
  (isCompact_vectorBox G).of_isClosed_subset (isClosed_validVectors G)
    (validVectors_subset_vectorBox hG)

theorem shiftValues_eq_image_vectorValue (G : ℝ) (v : ℝ × ℝ → ℝ) (D : ℝ × ℝ) :
    shiftValues G v D = vectorValue v D '' validVectors G := by
  ext z
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨toVector d, valid_toVector d, ?_⟩
    simp [vectorValue, toVector]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨toData x hx, ?_⟩
    simp [vectorValue, toData]

theorem continuous_vectorValue {v : ℝ × ℝ → ℝ} (hv : Continuous v) (D : ℝ × ℝ) :
    Continuous (vectorValue v D) := by
  unfold vectorValue
  apply Continuous.min
  · exact hv.comp (by fun_prop)
  · exact hv.comp (by fun_prop)

/-- A continuous continuation value has an attaining shift vector. -/
theorem exists_sSup_shiftValues_eq {G : ℝ} (hG : 0 ≤ G)
    {v : ℝ × ℝ → ℝ} (hv : Continuous v) (D : ℝ × ℝ) :
    ∃ d : ShiftData G, sSup (shiftValues G v D) =
      min (v (D.1 + d.xf, D.2 + d.yf)) (v (D.1 + d.xt, D.2 + d.yt)) := by
  obtain ⟨x, hx, hmax, _hge⟩ :=
    (isCompact_validVectors hG).exists_sSup_image_eq_and_ge
      (validVectors_nonempty hG) (continuous_vectorValue hv D).continuousOn
  rw [← shiftValues_eq_image_vectorValue G v D] at hmax
  refine ⟨toData x hx, ?_⟩
  simpa [vectorValue, toData] using hmax

end ShiftVector

/-- The existing sup-norm Lipschitz estimate is Lipschitz continuity for the
standard product metric on `ℝ × ℝ`. -/
theorem lipschitz_value {G : ℝ} (hG : 0 ≤ G) (n : ℕ) :
    LipschitzWith 1 (value G n) := by
  apply LipschitzWith.of_dist_le_mul
  intro D E
  have h := SafeAgents.Ledger.TwoPersonMetric.value_abs_dist_le hG n D E
  simpa [Real.dist_eq, Prod.dist_eq, SafeAgents.Ledger.TwoPersonMetric.dist] using h

theorem continuous_value {G : ℝ} (hG : 0 ≤ G) (n : ℕ) : Continuous (value G n) :=
  (lipschitz_value hG n).continuous

/-- Every finite-horizon Bellman supremum is attained by shift data. -/
theorem exists_optimal_shiftData {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ) :
    ∃ d : ShiftData G, value G (n + 1) D =
      min (value G n (D.1 + d.xf, D.2 + d.yf))
        (value G n (D.1 + d.xt, D.2 + d.yt)) := by
  rw [value_succ_eq_sSup_shiftValues G hG]
  exact ShiftVector.exists_sSup_shiftValues_eq hG (continuous_value hG n) D

/-- Every finite-horizon Bellman supremum is attained by a valid two-action
offer.  In particular, an optimal first offer exists at every state. -/
theorem exists_optimal_offer {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ) :
    ∃ o : Offer Bool Bool, o.Within G ∧
      value G (n + 1) D =
        min (value G n (move D o false)) (value G n (move D o true)) := by
  obtain ⟨d, hd⟩ := exists_optimal_shiftData hG n D
  refine ⟨d.offer, d.offer_within hG, ?_⟩
  rw [d.move_false, d.move_true]
  exact hd

/-- The attained finite-horizon value is itself a member of the adversarial
one-step set, not merely its supremum. -/
theorem value_succ_mem_nextValues {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ) :
    value G (n + 1) D ∈ nextValues G (value G n) D := by
  obtain ⟨o, ho, h⟩ := exists_optimal_offer hG n D
  exact ⟨o, ho, h⟩

end SafeAgents.Ledger.TwoPersonNormalForm

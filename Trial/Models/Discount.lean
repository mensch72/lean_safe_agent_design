import SafeAgents.Core.Wait
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Trial: the metric's weights (step 4 of the batch)

The specification is `notes/model-design.md`, Sections 2.3, 2.4, 2.7, 2.8 and 2.9, as revised for
ruling 38: time is one real variable on a single scale, no model has a time unit, and a duration
is a number `d ≥ 0` of the model's field.  A metric's weight takes, beside its rate `ω`, a *factor
function* `χ`, where `χ d` stands for `e^(−ωd)`; over the real numbers it is `expFactor ω`.

This file holds: the closure of the well-formed laws; the mean duration and its condition; the
laws of the standard weight; the fit of a model's numbers to a metric's, exactly over the real
numbers and algebraically in an ordered field; `SameDiscount`; the terminal hazard, piece by
piece.  Everything is proved; the file has no `sorry`.

## Where the rest of Section 2 is

* The family of laws, its well-formedness and the definitions of the standard weight
  (`WaitLaw.weightOf`, `WaitPiece.discount`, `WaitLaw.discount`) are the core's
  (`SafeAgents/Core/Wait.lean`): the toy example reads the weight.  The fourth definition of
  Section 2.7, `WaitLaw.length`, and the laws of all four are here.
* Section 2.6 (the weight of a move, `UnitWeight`, the linear value) is the core's
  (`SafeAgents/Core/Fin.lean`).
* The mean duration of a move (`WorldModel.meanDuration`, Section 4.2) comes with the world model.

## Not printed in the specification

* Steps of proofs: `pow_bound_low`, `pow_bound_up`, `cut_bound_of_link`, `exp_neg_lt_one`,
  `cut_condition_exact`, `clock_split_pieces`.
* `WaitPiece.tilt`, the law of a piece given that the hazard has not struck, which `hazard_piece`
  states.
* The specification states in words, and gives no names for: `WaitLaw.WF.seq`, `WaitLaw.WF.mix`,
  `WaitLaw.none_wf`, `WaitLaw.fixed_wf` (Section 2.3); `WaitLaw.weightOf_seq`,
  `WaitLaw.weightOf_mix`, `WaitLaw.weightOf_none`, `WaitLaw.weightOf_fixed`,
  `WaitLaw.discount_none`, `WaitLaw.discount_fixed`, `WaitPiece.discount_zero_one`,
  `WaitLaw.discount_zero_one`, `WaitPiece.discount_nonneg`, `WaitLaw.discount_nonneg`,
  `WaitPiece.discount_fixed_le_one`, `WaitPiece.discount_clock_le_one`,
  `WaitPiece.discount_cut_le_one_iff`, `WaitPiece.discount_mapK`, `WaitLaw.discount_mapK`,
  `WaitLaw.length_seq`, `expFactor_pos`, `expFactor_le_one`, `expFactor_mul` (Section 2.7);
  `WaitLaw.SameDiscount.refl`, `.symm`, `.trans`, `fixed_seq_sameDiscount`,
  `clock_split_sameDiscount` (Section 2.8); `WaitLaw.none_mapK`, `WaitLaw.mean_none`,
  `WaitLaw.mean_fixed`.
-/

namespace SafeAgents

variable {K L : Type}

/-! ## Section 2.3: well-formed laws

`seq` and `mix` of well-formed laws are well-formed, `none` is well-formed, and `fixed d` is
well-formed for `0 ≤ d`, in an ordered semiring. -/

/-- the sequence of two well-formed laws is well-formed -/
theorem WaitLaw.WF.seq [Semiring K] [PartialOrder K] [IsOrderedRing K] {l₁ l₂ : WaitLaw K}
    (h₁ : l₁.WF) (h₂ : l₂.WF) : (l₁.seq l₂).WF := by
  refine ⟨FinDist.IsProb.bind h₁.1 fun _ _ _ => h₂.1.map _, fun ps hps p hp => ?_⟩
  obtain ⟨a, ha, hab⟩ := FinDist.Charges.of_bind hps
  obtain ⟨b, hb, rfl⟩ := FinDist.charges_map_iff.1 hab
  rcases List.mem_append.1 hp with h | h
  · exact h₁.2 a ha p h
  · exact h₂.2 b hb p h

/-- a mixture of well-formed laws, by a probability, is well-formed -/
theorem WaitLaw.WF.mix [Semiring K] [PartialOrder K] [IsOrderedRing K] {ι : Type}
    {d : FinDist K ι} {l : ι → WaitLaw K} (hd : d.IsProb) (hl : ∀ i, d.Charges i → (l i).WF) :
    (WaitLaw.mix d l).WF := by
  refine ⟨FinDist.IsProb.bind hd fun p hp hw => (hl p.1 ⟨p.2, hp, hw⟩).1, fun ps hps p hp => ?_⟩
  obtain ⟨i, hi, hb⟩ := FinDist.Charges.of_bind hps
  exact (hl i hi).2 ps hb p hp

/-- "no wait" is well-formed -/
theorem WaitLaw.none_wf [Semiring K] [PartialOrder K] [IsOrderedRing K] :
    (WaitLaw.none : WaitLaw K).WF :=
  ⟨FinDist.isProb_pure _, fun ps hps p hp => by
    rw [FinDist.Charges.of_pure hps] at hp; simp at hp⟩

/-- a fixed duration that is not negative is well-formed -/
theorem WaitLaw.fixed_wf [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : K} (hd : 0 ≤ d) :
    (WaitLaw.fixed d : WaitLaw K).WF :=
  ⟨FinDist.isProb_pure _, fun ps hps p hp => by
    rw [FinDist.Charges.of_pure hps] at hp
    obtain rfl := List.mem_singleton.1 hp
    exact hd⟩

/-- "no wait" is kept by a change of scalars -/
theorem WaitLaw.none_mapK [Semiring K] [Semiring L] (φ : K →+* L) :
    (WaitLaw.none : WaitLaw K).mapK φ = WaitLaw.none := by
  simp [WaitLaw.none, WaitLaw.mapK, FinDist.pure, FinDist.map, FinDist.mapK]

/-! ## Section 2.4: the mean duration

Rates and durations are measured on the one time scale (ruling 38). -/

/-- mean duration of a piece -/
def WaitPiece.mean [Field K] : WaitPiece K → K
  | .fixed d => d
  | .clock Λ => 1 / Λ
  | .cut Λ d s => 1 / Λ - d * s / (1 - s)

/-- mean duration of a law: the pieces of a list follow each other -/
def WaitLaw.mean [Field K] (l : WaitLaw K) : K :=
  l.expect fun ps => (ps.map WaitPiece.mean).sum

/-- "no wait" has the mean duration 0 -/
theorem WaitLaw.mean_none [Field K] : (WaitLaw.none : WaitLaw K).mean = 0 := by
  simp [WaitLaw.mean, WaitLaw.none]

/-- a fixed duration is its own mean -/
theorem WaitLaw.mean_fixed [Field K] (d : K) : (WaitLaw.fixed d : WaitLaw K).mean = d := by
  simp [WaitLaw.mean, WaitLaw.fixed, WaitPiece.mean]

/-- the mean of a cut clock is non-negative exactly under a link between its three numbers -/
theorem cut_mean_nonneg_iff [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Λ d s : K}
    (hΛ : 0 < Λ) (hs : s < 1) :
    0 ≤ (WaitPiece.cut Λ d s).mean ↔ Λ * d * s ≤ 1 - s := by
  have h1 : 0 < 1 - s := sub_pos.2 hs
  show 0 ≤ 1 / Λ - d * s / (1 - s) ↔ _
  rw [sub_nonneg, div_le_div_iff₀ h1 hΛ]
  constructor <;> intro h <;> nlinarith

/-- the counterexample of the specification: `Λ = d = 1`, `s = 9/10` give the mean `−8` -/
example : (WaitPiece.cut (1 : ℚ) 1 (9 / 10)).mean = -8 := by
  norm_num [WaitPiece.mean]

/-! ## Section 2.7: the standard weight, and how a model's numbers fit a metric's

`WaitLaw.weightOf`, `WaitPiece.discount` and `WaitLaw.discount` are the core's.  `weightOf w` is
multiplicative: it gives a sequence the product and a mixture the average of the weights, and
`none` the weight 1.  `discount ω χ` is the weight function of a metric with the rate `ω` and the
factor function `χ`, where `χ d` stands for `e^(−ωd)`. -/

/-- the discounted length of the wait.  Meant for `ω ≠ 0`: at `ω = 0` the term is 0, by the
division by 0, and not the mean duration -/
def WaitLaw.length [Field K] (ω : K) (χ : K → K) (l : WaitLaw K) : K :=
  (1 - l.discount ω χ) / ω

/-- a multiplicative weight function gives a sequence the product of the two weights -/
theorem WaitLaw.weightOf_seq [CommSemiring K] (w : WaitPiece K → K) (l₁ l₂ : WaitLaw K) :
    (l₁.seq l₂).weightOf w = l₁.weightOf w * l₂.weightOf w := by
  simp only [WaitLaw.weightOf, WaitLaw.seq, FinDist.expect_bind, FinDist.expect_map,
    List.map_append, List.prod_append, FinDist.expect_const_mul, FinDist.expect_mul_const]

/-- a multiplicative weight function gives a mixture the average of the weights -/
theorem WaitLaw.weightOf_mix [CommSemiring K] {ι : Type} (w : WaitPiece K → K) (d : FinDist K ι)
    (l : ι → WaitLaw K) : (WaitLaw.mix d l).weightOf w = d.expect fun i => (l i).weightOf w := by
  simp only [WaitLaw.weightOf, WaitLaw.mix, FinDist.expect_bind]

/-- a multiplicative weight function gives "no wait" the weight 1 -/
theorem WaitLaw.weightOf_none [CommSemiring K] (w : WaitPiece K → K) :
    (WaitLaw.none : WaitLaw K).weightOf w = 1 := by
  simp [WaitLaw.weightOf, WaitLaw.none]

/-- the weight of a fixed duration is the weight of the piece -/
theorem WaitLaw.weightOf_fixed [CommSemiring K] (w : WaitPiece K → K) (d : K) :
    (WaitLaw.fixed d : WaitLaw K).weightOf w = w (.fixed d) := by
  simp [WaitLaw.weightOf, WaitLaw.fixed]

/-- "no wait" is not discounted -/
theorem WaitLaw.discount_none [Field K] (ω : K) (χ : K → K) :
    (WaitLaw.none : WaitLaw K).discount ω χ = 1 :=
  WaitLaw.weightOf_none _

/-- a fixed duration `d` is discounted by the factor of `d` -/
theorem WaitLaw.discount_fixed [Field K] (ω : K) (χ : K → K) (d : K) :
    (WaitLaw.fixed d : WaitLaw K).discount ω χ = χ d :=
  WaitLaw.weightOf_fixed _ d

/-- at `ω = 0` with the factor function constant 1 a well-formed piece has the weight 1 -/
theorem WaitPiece.discount_zero_one [Field K] [LinearOrder K] {p : WaitPiece K} (hp : p.WF) :
    p.discount 0 (fun _ => 1) = 1 := by
  cases p with
  | fixed d => simp [WaitPiece.discount]
  | clock Λ =>
    have h : Λ ≠ 0 := ne_of_gt hp
    simp [WaitPiece.discount, h]
  | cut Λ d s =>
    obtain ⟨h1, -, -, h4⟩ := hp
    have h : Λ ≠ 0 := ne_of_gt h1
    have h' : (1 : K) - s ≠ 0 := sub_ne_zero.2 (ne_of_gt h4)
    simp [WaitPiece.discount, h, h']

/-- at `ω = 0` with the factor function constant 1 every well-formed law has the weight 1 -/
theorem WaitLaw.discount_zero_one [Field K] [LinearOrder K] {l : WaitLaw K} (hl : l.WF) :
    l.discount 0 (fun _ => 1) = 1 := by
  unfold WaitLaw.discount WaitLaw.weightOf
  rw [FinDist.expect_congr l _ (fun _ => (1 : K)) fun p hp hw =>
    List.prod_eq_one fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact WaitPiece.discount_zero_one (hl.2 p.1 ⟨p.2, hp, hw⟩ q hq)]
  rw [← FinDist.mass_eq_expect]; exact hl.1.2

/-- the weight of a well-formed piece is not negative, for `0 ≤ ω` and a factor function with
values between 0 and 1 on the durations `d ≥ 0` -/
theorem WaitPiece.discount_nonneg [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ω : K}
    {χ : K → K} (hω : 0 ≤ ω) (hχ : ∀ d, 0 ≤ d → 0 ≤ χ d) (hχ1 : ∀ d, 0 ≤ d → χ d ≤ 1)
    {p : WaitPiece K} (hp : p.WF) : 0 ≤ p.discount ω χ := by
  cases p with
  | fixed d => exact hχ d hp
  | clock Λ => exact div_nonneg (le_of_lt hp) (add_nonneg (le_of_lt hp) hω)
  | cut Λ d s =>
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have hg : χ d ≤ 1 := hχ1 d h2.le
    have hg0 : 0 ≤ χ d := hχ d h2.le
    refine mul_nonneg (div_nonneg h1.le (add_nonneg h1.le hω)) (div_nonneg ?_ (sub_nonneg.2 h4.le))
    nlinarith [mul_nonneg h3.le (sub_nonneg.2 hg)]

/-- the weight of a well-formed law is not negative, under the same hypotheses -/
theorem WaitLaw.discount_nonneg [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ω : K}
    {χ : K → K} (hω : 0 ≤ ω) (hχ : ∀ d, 0 ≤ d → 0 ≤ χ d) (hχ1 : ∀ d, 0 ≤ d → χ d ≤ 1)
    {l : WaitLaw K} (hl : l.WF) : 0 ≤ l.discount ω χ := by
  unfold WaitLaw.discount WaitLaw.weightOf FinDist.expect
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  by_cases hw : p.2 = 0
  · simp [hw]
  · refine mul_nonneg (hl.1.1 p hp) (List.prod_nonneg fun y hy => ?_)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
    exact WaitPiece.discount_nonneg hω hχ hχ1 (hl.2 p.1 ⟨p.2, hp, hw⟩ q hq)

/-- a fixed duration has a weight of at most 1 where its factor is at most 1 -/
theorem WaitPiece.discount_fixed_le_one [Field K] [LE K] {ω d : K} {χ : K → K} (hχ1 : χ d ≤ 1) :
    (WaitPiece.fixed d).discount ω χ ≤ 1 := hχ1

/-- a clock has a weight of at most 1 -/
theorem WaitPiece.discount_clock_le_one [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ω Λ : K} {χ : K → K} (hω : 0 ≤ ω) (hΛ : 0 < Λ) : (WaitPiece.clock Λ).discount ω χ ≤ 1 := by
  show Λ / (Λ + ω) ≤ 1
  rw [div_le_one (by linarith)]; linarith

/-- **the weight of a cut clock** is at most 1 exactly if `Λ s (1 − χ d) ≤ ω (1 − s)`, for
`ω ≥ 0`: a link between the numbers of the model and those of the metric -/
theorem WaitPiece.discount_cut_le_one_iff [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ω Λ d s : K} {χ : K → K} (hω : 0 ≤ ω) (hp : (WaitPiece.cut Λ d s).WF) :
    (WaitPiece.cut Λ d s).discount ω χ ≤ 1 ↔ Λ * s * (1 - χ d) ≤ ω * (1 - s) := by
  obtain ⟨h1, -, -, h4⟩ := hp
  have hs : 0 < 1 - s := sub_pos.2 h4
  have hΛω : 0 < Λ + ω := by linarith
  show Λ / (Λ + ω) * ((1 - s * χ d) / (1 - s)) ≤ 1 ↔ _
  rw [div_mul_div_comm, div_le_one (mul_pos hΛω hs)]
  constructor <;> intro h <;> nlinarith

/-- the counterexample of the specification: `Λ = 1`, `ω = 1/10`, `s = 9/10` and the factor
`1/2` give the weight 5 -/
example : (WaitPiece.cut (1 : ℚ) 1 (9 / 10)).discount (1 / 10) (fun _ => 1 / 2) = 5 := by
  norm_num [WaitPiece.discount]

/-- the toy values: the duration 1 has the weight 9/10 under the factor 9/10, and "no wait" the
weight 1 -/
example : (WaitLaw.fixed 1 : WaitLaw ℚ).discount 0 (fun _ => 9 / 10) = 9 / 10 :=
  WaitLaw.discount_fixed _ _ _

example : (WaitLaw.none : WaitLaw ℚ).discount 0 (fun _ => 9 / 10) = 1 :=
  WaitLaw.discount_none _ _

/-! ### Change of scalars -/

/-- the weight of a piece commutes with a homomorphism of fields, for factor functions that
correspond under it -/
theorem WaitPiece.discount_mapK [Field K] [Field L] (φ : K →+* L) (ω : K) {χ : K → K}
    {χ' : L → L} (hχ : ∀ d, χ' (φ d) = φ (χ d)) (p : WaitPiece K) :
    (p.mapK φ).discount (φ ω) χ' = φ (p.discount ω χ) := by
  cases p <;> simp [WaitPiece.discount, WaitPiece.mapK, hχ]

/-- the weight of a law commutes with a homomorphism of fields, for factor functions that
correspond under it -/
theorem WaitLaw.discount_mapK [Field K] [Field L] (φ : K →+* L) (ω : K) {χ : K → K}
    {χ' : L → L} (hχ : ∀ d, χ' (φ d) = φ (χ d)) (l : WaitLaw K) :
    (l.mapK φ).discount (φ ω) χ' = φ (l.discount ω χ) := by
  unfold WaitLaw.discount WaitLaw.weightOf WaitLaw.mapK
  rw [← FinDist.expect_mapK_scalar, FinDist.mapK_map, FinDist.expect_map]
  congr 1
  funext ps
  rw [map_list_prod, List.map_map, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun p _ => WaitPiece.discount_mapK φ ω hχ p)

/-! ### The discounted length -/

/-- the length of a fixed duration `d` is `(1 − χ d)/ω` -/
example [Field K] (ω d : K) (χ : K → K) :
    (WaitLaw.fixed d : WaitLaw K).length ω χ = (1 - χ d) / ω := by
  simp [WaitLaw.length, WaitLaw.discount_fixed]

/-- along a sequence the lengths add up with the earlier weights as factors (Section 2.7) -/
theorem WaitLaw.length_seq [Field K] (ω : K) (χ : K → K) (l₁ l₂ : WaitLaw K) :
    (l₁.seq l₂).length ω χ = l₁.length ω χ + l₁.discount ω χ * l₂.length ω χ := by
  simp only [WaitLaw.length, WaitLaw.discount, WaitLaw.weightOf_seq]
  ring

/-! ### The bound from the algebraic form of the fit, in every ordered field (item 3)

The weight of a cut clock is at most 1 exactly under a link between the numbers of the model
and those of the metric (`WaitPiece.discount_cut_le_one_iff`), so `UnitWeight` for a standard
weight is such a link; it is a hypothesis of statements, never a law of the world model.

With `s = t^p`, `χ d = t^q` for some `0 ≤ t ≤ 1` and the link `ω p = Λ q`.  The link is needed
(`t = 1/2`, `p = q = 1`, `Λ = 10`, `ω = 1` gives `5/2 > 1/2`; checked by the mathematics review
only). -/

theorem pow_bound_low [Field K] [LinearOrder K] [IsStrictOrderedRing K] {t : K} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (p : ℕ) : (p : K) * t ^ p * (1 - t) ≤ 1 - t ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have ht : 0 ≤ t ^ p := pow_nonneg h0 p
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 h1
    have hp : (0 : K) ≤ (p : K) + 1 := by positivity
    have e : (1 : K) - t ^ (p + 1) = (1 - t ^ p) + t ^ p * (1 - t) := by ring
    have hstep : ((p : K) + 1) * t ^ (p + 1) * (1 - t) ≤ ((p : K) + 1) * t ^ p * (1 - t) := by
      have : t ^ (p + 1) ≤ t ^ p := by
        rw [pow_succ]; exact mul_le_of_le_one_right ht h1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hp) h1t
    push_cast
    rw [e]
    linarith

theorem pow_bound_up [Field K] [LinearOrder K] [IsStrictOrderedRing K] {t : K} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (q : ℕ) : 1 - t ^ q ≤ (q : K) * (1 - t) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have ht1 : t ^ q ≤ 1 := pow_le_one₀ h0 h1
    have h1t : 0 ≤ 1 - t := sub_nonneg.2 h1
    have e : (1 : K) - t ^ (q + 1) = (1 - t ^ q) + t ^ q * (1 - t) := by ring
    have : t ^ q * (1 - t) ≤ 1 * (1 - t) := mul_le_mul_of_nonneg_right ht1 h1t
    push_cast
    rw [e]
    linarith

/-- the bound behind `UnitWeight`, from the algebraic form of the fit and the link `ω p = Λ q` -/
theorem cut_bound_of_link [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Λ ω t : K}
    (hΛ : 0 ≤ Λ) (hω : 0 ≤ ω) (h0 : 0 ≤ t) (h1 : t ≤ 1) (p q : ℕ) (hlink : ω * p = Λ * q) :
    Λ * t ^ p * (1 - t ^ q) ≤ ω * (1 - t ^ p) := by
  have ht : 0 ≤ t ^ p := pow_nonneg h0 p
  calc Λ * t ^ p * (1 - t ^ q) ≤ Λ * t ^ p * ((q : K) * (1 - t)) :=
        mul_le_mul_of_nonneg_left (pow_bound_up h0 h1 q) (mul_nonneg hΛ ht)
    _ = ω * ((p : K) * t ^ p * (1 - t)) := by
        have : Λ * t ^ p * ((q : K) * (1 - t)) = (Λ * q) * (t ^ p * (1 - t)) := by ring
        rw [this, ← hlink]; ring
    _ ≤ ω * (1 - t ^ p) := mul_le_mul_of_nonneg_left (pow_bound_low h0 h1 p) hω

/-- a cut clock whose numbers fit a metric's numbers algebraically has a weight of at most 1 -/
theorem cut_discount_le_one_of_fit [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {ω Λ d s t : K} {χ : K → K} {p q : ℕ} (hω : 0 ≤ ω)
    (hp : (WaitPiece.cut Λ d s).WF) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hs : s = t ^ p) (hχ : χ d = t ^ q) (hlink : ω * p = Λ * q) :
    (WaitPiece.cut Λ d s).discount ω χ ≤ 1 := by
  rw [WaitPiece.discount_cut_le_one_iff hω hp, hs, hχ]
  exact cut_bound_of_link hp.1.le hω h0 h1 p q hlink

/-! ### The exact fit over the real numbers (items 1 and 2; Section 2.4)

Over the real numbers the factor function is defined by the rate; it does not mention a model.
In a generic field it is supplied with the rate, and that it stands for `d ↦ e^(−ωd)` is a
hypothesis (`Discount.Fits`, Section 8.1).  No measure of the quality of an approximate fit is
specified (Section 11.2, item 2). -/

/-- the discount factor of a wait of the duration `d` at the rate `ω`; also the probability that
a clock of the rate `ω` does not ring within `d` -/
noncomputable def expFactor (ω d : ℝ) : ℝ := Real.exp (-(ω * d))

theorem expFactor_zero (ω : ℝ) : expFactor ω 0 = 1 := by simp [expFactor]

/-- the factor of a sum of durations is the product of the factors -/
theorem expFactor_add (ω a b : ℝ) : expFactor ω (a + b) = expFactor ω a * expFactor ω b := by
  unfold expFactor
  rw [← Real.exp_add]
  congr 1
  ring

theorem expFactor_pos (ω d : ℝ) : 0 < expFactor ω d := Real.exp_pos _

theorem exp_neg_lt_one {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)

theorem expFactor_le_one {ω d : ℝ} (hω : 0 ≤ ω) (hd : 0 ≤ d) : expFactor ω d ≤ 1 := by
  unfold expFactor
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hω hd])

/-- the factors of two rates multiply to the factor of their sum (Section 2.9) -/
theorem expFactor_mul (ω lam d : ℝ) : expFactor ω d * expFactor lam d = expFactor (ω + lam) d := by
  unfold expFactor
  rw [← Real.exp_add]
  congr 1
  ring

/-- the condition `Λ s (1 − χ d) ≤ ω (1 − s)` of a cut clock at the exact values
`χ d = e^(−ωd)`, `s = e^(−Λd)`, multiplied by `d`, with `a = Λ d` and `b = ω d` -/
theorem cut_condition_exact (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.exp (-a) * (1 - Real.exp (-b)) ≤ b * (1 - Real.exp (-a)) := by
  have h1 : 1 - Real.exp (-b) ≤ b := by have := Real.add_one_le_exp (-b); linarith
  have hpos : 0 < Real.exp (-a) := Real.exp_pos _
  have h2 : a * Real.exp (-a) ≤ 1 - Real.exp (-a) := by
    have h := Real.add_one_le_exp a
    have h' : (a + 1) * Real.exp (-a) ≤ Real.exp a * Real.exp (-a) :=
      mul_le_mul_of_nonneg_right h hpos.le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
    linarith
  have h3 : 0 ≤ a * Real.exp (-a) := mul_nonneg ha hpos.le
  calc a * Real.exp (-a) * (1 - Real.exp (-b)) ≤ a * Real.exp (-a) * b :=
        mul_le_mul_of_nonneg_left h1 h3
    _ ≤ (1 - Real.exp (-a)) * b := mul_le_mul_of_nonneg_right h2 hb
    _ = b * (1 - Real.exp (-a)) := mul_comm _ _

/-- the algebraic form: if `ω b = Λ a` then `s^a = (χ d)^b` at the exact values -/
theorem exact_fit_pow {Λ ω d : ℝ} {a b : ℕ} (h : ω * b = Λ * a) :
    expFactor Λ d ^ a = expFactor ω d ^ b := by
  unfold expFactor
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  congr 1
  have : (a : ℝ) * -(Λ * d) = -(Λ * a) * d := by ring
  rw [this, ← h]; ring

/-- the exact values satisfy the condition of `UnitWeight` for every rate `ω ≥ 0` -/
theorem exact_fit_cut_le_one {Λ ω d : ℝ} (hΛ : 0 < Λ) (hω : 0 ≤ ω) (hd : 0 < d) :
    (WaitPiece.cut Λ d (expFactor Λ d)).discount ω (expFactor ω) ≤ 1 := by
  have ha : 0 < Λ * d := mul_pos hΛ hd
  have hwf : (WaitPiece.cut Λ d (expFactor Λ d)).WF :=
    ⟨hΛ, hd, Real.exp_pos _, exp_neg_lt_one ha⟩
  rw [WaitPiece.discount_cut_le_one_iff hω hwf]
  have key := cut_condition_exact (Λ * d) (ω * d) ha.le (mul_nonneg hω hd.le)
  unfold expFactor
  have h2 : d * (Λ * Real.exp (-(Λ * d)) * (1 - Real.exp (-(ω * d))))
      ≤ d * (ω * (1 - Real.exp (-(Λ * d)))) := by
    calc d * (Λ * Real.exp (-(Λ * d)) * (1 - Real.exp (-(ω * d))))
        = Λ * d * Real.exp (-(Λ * d)) * (1 - Real.exp (-(ω * d))) := by ring
      _ ≤ ω * d * (1 - Real.exp (-(Λ * d))) := key
      _ = d * (ω * (1 - Real.exp (-(Λ * d)))) := by ring
  exact le_of_mul_le_mul_left h2 hd

/-- the exact values satisfy the condition for the mean duration -/
theorem exact_fit_mean_nonneg {Λ d : ℝ} (hΛ : 0 < Λ) (hd : 0 < d) :
    0 ≤ (WaitPiece.cut Λ d (expFactor Λ d)).mean := by
  have ha : 0 < Λ * d := mul_pos hΛ hd
  have hs : expFactor Λ d < 1 := exp_neg_lt_one ha
  rw [cut_mean_nonneg_iff hΛ hs]
  unfold expFactor
  have h := Real.add_one_le_exp (Λ * d)
  have hpos : 0 < Real.exp (-(Λ * d)) := Real.exp_pos _
  have h' : (Λ * d + 1) * Real.exp (-(Λ * d))
      ≤ Real.exp (Λ * d) * Real.exp (-(Λ * d)) := mul_le_mul_of_nonneg_right h hpos.le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h'
  linarith

/-! ## Section 2.8: when two laws count as the same

Proposed (Section 2.8): `SameDiscount`, the same standard weight at every rate, over the real
numbers.  The clauses of `InstantSubmoves` and of the first domain keep literal equality
(Section 11.1, item 11).  The identities behind the two examples hold in every field: the first
for a factor function that turns the sum of the two durations into the product, the second for
every factor function. -/

/-- two laws over the real numbers have the same standard weight at every rate `ω ≥ 0`;
proposed (Section 2.8) -/
def WaitLaw.SameDiscount (l₁ l₂ : WaitLaw ℝ) : Prop :=
  ∀ ω : ℝ, 0 ≤ ω → l₁.discount ω (expFactor ω) = l₂.discount ω (expFactor ω)

theorem WaitLaw.SameDiscount.refl (l : WaitLaw ℝ) : l.SameDiscount l := fun _ _ => rfl

theorem WaitLaw.SameDiscount.symm {l₁ l₂ : WaitLaw ℝ} (h : l₁.SameDiscount l₂) :
    l₂.SameDiscount l₁ := fun ω hω => (h ω hω).symm

theorem WaitLaw.SameDiscount.trans {l₁ l₂ l₃ : WaitLaw ℝ} (h : l₁.SameDiscount l₂)
    (h' : l₂.SameDiscount l₃) : l₁.SameDiscount l₃ := fun ω hω => (h ω hω).trans (h' ω hω)

/-- two fixed durations in a row weigh as their sum, where the factor function turns that sum
into the product -/
theorem fixed_seq_discount [Field K] (ω : K) {χ : K → K} {a b : K}
    (h : χ (a + b) = χ a * χ b) :
    ((WaitLaw.fixed a).seq (WaitLaw.fixed b)).discount ω χ
      = (WaitLaw.fixed (a + b)).discount ω χ := by
  rw [WaitLaw.discount_fixed, h, WaitLaw.discount, WaitLaw.weightOf_seq,
    WaitLaw.weightOf_fixed, WaitLaw.weightOf_fixed]
  rfl

/-- over the real numbers two fixed durations in a row are their sum -/
theorem fixed_seq_sameDiscount (a b : ℝ) :
    ((WaitLaw.fixed a).seq (WaitLaw.fixed b)).SameDiscount (WaitLaw.fixed (a + b)) :=
  fun ω _ => fixed_seq_discount ω (expFactor_add ω a b)

/-- a clock is the mixture of "it survives the time `d`, and starts afresh" and "it rings before
`d`": the identity of the weights of the pieces -/
theorem clock_split_pieces [Field K] {Λ s : K} (ω : K) (χ : K → K) (d : K) (hs : 1 - s ≠ 0) :
    s * ((WaitPiece.fixed d).discount ω χ * (WaitPiece.clock Λ).discount ω χ)
      + (1 - s) * (WaitPiece.cut Λ d s).discount ω χ = (WaitPiece.clock Λ).discount ω χ := by
  simp only [WaitPiece.discount]
  field_simp
  ring

/-- the same for the laws: the mixture of a cut clock, with the weight `1 − s`, and of the time
`d` followed by the clock, with the weight `s`, weighs as the clock, for every factor function -/
theorem clock_split [Field K] (ω : K) (χ : K → K) {Λ d s : K} (hs : s ≠ 1) :
    WaitLaw.discount ω χ ⟨[([.cut Λ d s], 1 - s), ([.fixed d, .clock Λ], s)]⟩
      = WaitLaw.discount ω χ (FinDist.pure [WaitPiece.clock Λ]) := by
  have h1 : (1 : K) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  have h := clock_split_pieces (Λ := Λ) ω χ d h1
  simp only [WaitLaw.discount, WaitLaw.weightOf, FinDist.expect, FinDist.pure, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil, smul_eq_mul,
    mul_one, one_mul, add_zero]
  linear_combination h

/-- over the real numbers, for every survival probability `s ≠ 1` -/
theorem clock_split_sameDiscount {Λ d s : ℝ} (hs : s ≠ 1) :
    WaitLaw.SameDiscount ⟨[([.cut Λ d s], 1 - s), ([.fixed d, .clock Λ], s)]⟩
      (FinDist.pure [WaitPiece.clock Λ]) :=
  fun ω _ => clock_split ω (expFactor ω) hs

/-! ## Section 2.9: the terminal hazard, piece by piece

Decision 11 restated for weights: a hazard of the rate `lam` acts as the change from `(ω, χ)` to
`(ω + lam, χ θ)`, where `θ d` stands for `e^(−lam d)`, the probability that the hazard does not
strike within `d`.  Law by law and move by move the identity is checked by the mathematics
reviews, not in Lean; it does not extend to the discounted length of a step. -/

/-- the conditional law of a piece given that a hazard with the rate `lam` and the survival
function `θ` has not struck -/
def WaitPiece.tilt [Field K] (lam : K) (θ : K → K) : WaitPiece K → WaitPiece K
  | .fixed d => .fixed d
  | .clock Λ => .clock (Λ + lam)
  | .cut Λ d s => .cut (Λ + lam) d (s * θ d)

/-- survival of the hazard during a piece, times the discount of the conditional piece, is the
discount of the piece at the rate `ω + lam` and the factor function `χ θ` -/
theorem hazard_piece [Field K] (ω lam : K) (χ θ : K → K) :
    ∀ p : WaitPiece K,
      (match p with
        | .fixed _ => True
        | .clock Λ => Λ + lam ≠ 0
        | .cut Λ d s => Λ + lam ≠ 0 ∧ 1 - s * θ d ≠ 0) →
      p.discount lam θ * (p.tilt lam θ).discount ω χ
        = p.discount (ω + lam) (fun d => χ d * θ d)
  | .fixed d, _ => by simp only [WaitPiece.discount, WaitPiece.tilt, mul_comm]
  | .clock Λ, h => by
      simp only [WaitPiece.discount, WaitPiece.tilt]
      have h' : Λ + lam ≠ 0 := h
      by_cases h2 : Λ + lam + ω = 0
      · have : Λ + (ω + lam) = 0 := by rw [← h2]; ring
        simp [h2, this]
      · have h3 : Λ + (ω + lam) ≠ 0 := by intro h4; apply h2; rw [← h4]; ring
        field_simp
        ring
  | .cut Λ d s, h => by
      simp only [WaitPiece.discount, WaitPiece.tilt]
      obtain ⟨h1, h2⟩ := h
      by_cases h3 : Λ + lam + ω = 0
      · have : Λ + (ω + lam) = 0 := by rw [← h3]; ring
        simp [h3, this]
      · have h4 : Λ + (ω + lam) ≠ 0 := by intro h5; apply h3; rw [← h5]; ring
        by_cases h5 : 1 - s = 0
        · simp [h5]
        · field_simp
          ring

/-- over the real numbers the changed weight is the standard weight of the rate `ω + lam` -/
example (ω lam : ℝ) (p : WaitPiece ℝ) :
    p.discount (ω + lam) (fun d => expFactor ω d * expFactor lam d)
      = p.discount (ω + lam) (expFactor (ω + lam)) := by
  have : (fun d => expFactor ω d * expFactor lam d) = expFactor (ω + lam) :=
    funext fun d => expFactor_mul ω lam d
  rw [this]

end SafeAgents

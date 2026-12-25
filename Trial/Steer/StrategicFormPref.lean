import Trial.Steer.StrategicFormAtt

/-!
# Trial: the exponents in Proposition 1 of the steerability note (plan task 4.5, part (A))

Moving capability from a more to a less attainable goal raises `∑_g C_g^ζ′` iff `ζ′ < 1`, and
lowers it iff `ζ′ > 1`.  So the axioms of `StrategicFormAtt.lean` with (sI5′), Weakest-Goal
Preference, give Proposition 1(a) of the steerability note (`prop1a`), and with (sI5), Reliability
Preference, the form of S⁺ in its Observation 1 (`obs1_attForm`).  Both hold in both directions, in
bits: two sure goals give one bit.

A move of capability is `Transfer` of `Strategic.lean`, read for the capabilities: an amount `δ > 0`
goes from one entry to another that stays at most as large.

The proof of Proposition 1(b) excludes the exponents `0 < e ≤ 1` in
`(1/e) log₂ (1 + ∑_g (C_g^e − 1))`, because the axioms are required for all profiles: the argument
of the logarithm is negative for some profile of two goals (`prevArg_neg`).  The note adds that the
expression is defined for the prevention goals of one partition, where `∑_g (1 − C_g) ≤ 1`.  This
holds for `e < 1`; for `e = 1` the argument is `1 − ∑_g (1 − C_g)`, which is 0 for an open-loop
robot, so that the value is `−∞` there (`prevArg_partition`).

Status [proved in Lean, standard axioms only].
-/

namespace SafeAgents

namespace Steerability

open Set

variable {S : List ℝ → ℝ}

/-! ### Transfers and strict concavity -/

/-- a transfer raises the sum of a strictly concave function.

* `D`: the set on which the function is strictly concave (implicit)
* `g`: the function (implicit)
* `hg`: it is strictly concave on `D`
* `u`, `v`: the two entries (implicit)
* `hu`, `hv`: they are in `D`
* `δ`: the amount moved from `v` to `u` (implicit)
* `hδ`: `0 < δ`
* `hle`: `u + δ ≤ v − δ`

The result is `g u + g v < g (u + δ) + g (v − δ)`. -/
theorem transfer_lt_of_strictConcaveOn {D : Set ℝ} {g : ℝ → ℝ} (hg : StrictConcaveOn ℝ D g)
    {u v : ℝ} (hu : u ∈ D) (hv : v ∈ D) {δ : ℝ} (hδ : 0 < δ) (hle : u + δ ≤ v - δ) :
    g u + g v < g (u + δ) + g (v - δ) := by
  have hd : 0 < v - u := by linarith
  have hne : u ≠ v := by
    intro e
    rw [e, sub_self] at hd
    exact lt_irrefl _ hd
  set a := δ / (v - u) with ha
  have ha₀ : 0 < a := div_pos hδ hd
  have ha₁ : 0 < 1 - a := by
    rw [sub_pos, ha, div_lt_one hd]
    linarith
  have had : a * (v - u) = δ := div_mul_cancel₀ _ hd.ne'
  have h₁ := hg.2 hu hv hne ha₁ ha₀ (by ring)
  have h₂ := hg.2 hu hv hne ha₀ ha₁ (by ring)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show (1 - a) * u + a * v = u + δ by rw [← had]; ring] at h₁
  rw [show a * u + (1 - a) * v = v - δ by rw [← had]; ring] at h₂
  linarith

/-- a transfer between two capabilities, for a function that is strictly concave on `[0, ∞)`.

* `g`: the function (implicit)
* `hg`: it is strictly concave on `[0, ∞)`
* `l`, `l'`: two lists (implicit)
* `hl`, `hl'`: their entries lie in `[0, 1]`
* `ht`: `l'` comes from `l` by a transfer

The result is `∑ g x (over l) < ∑ g x (over l')`. -/
theorem sum_lt_of_transfer {g : ℝ → ℝ} (hg : StrictConcaveOn ℝ (Ici 0) g) {l l' : List ℝ}
    (hl : ValuesIn (Icc 0 1) l) (hl' : ValuesIn (Icc 0 1) l') (ht : Transfer l l') :
    (l.map g).sum < (l'.map g).sum :=
  SepForm.sP6a (D := Icc 0 1) (Φ := fun l => (l.map g).sum) (G := fun _ t => -t)
    (φ := fun _ x => -g x) (S := univ)
    (fun l _ _ => by
      beta_reduce
      rw [mapIdx_const, sum_map_neg_eq_neg, neg_neg])
    (fun _ _ _ => mem_univ _) (fun _ _ s _ t _ hst => neg_lt_neg hst)
    (fun _ _ _ u hu v hv δ hδ hle => by
      linarith [transfer_lt_of_strictConcaveOn hg (mem_Ici.2 hu.1) (mem_Ici.2 hv.1) hδ hle])
    l l' hl hl' ht

/-! ### The exponent -/

/-- a sure and an impossible goal, and two goals of capability `1/2`: both are profiles, and the
second comes from the first by a transfer.

The result is the conjunction of these statements, with the sums of powers in both profiles. -/
theorem attCaps_half : AttCaps [0, 1] ∧ AttCaps [1 / 2, 1 / 2] ∧ Transfer [0, 1] [1 / 2, 1 / 2] ∧
    ∀ ζ : ℝ, 0 < ζ → (([0, 1] : List ℝ).map fun x => x ^ ζ).sum = 1 ∧
      (([1 / 2, 1 / 2] : List ℝ).map fun x => x ^ ζ).sum = 2 * (1 / 2 : ℝ) ^ ζ := by
  refine ⟨⟨fun y hy => ?_, 1, by simp, one_pos⟩, ⟨fun y hy => ?_, 1 / 2, by simp, by norm_num⟩,
    ⟨0, 1, 1 / 2, by simp, by simp, by norm_num, by norm_num, by norm_num⟩, fun ζ hζ => ⟨?_, ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> constructor <;> norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hy
    rw [hy]
    constructor <;> norm_num
  · simp [Real.zero_rpow hζ.ne']
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- **(sI5′) holds iff `ζ′ < 1`**, for a functional of the attainment form.

* `S`: the steerability (implicit)
* `κ`, `ζ'`: the factor and the exponent (implicit)
* `hκ`, `hζ`: they are positive
* `h`: `S` has the form

The result is: moving capability from a more to a less attainable goal raises `S` on the profiles
iff `ζ' < 1`. -/
theorem attForm_sI5'_iff {κ ζ' : ℝ} (hκ : 0 < κ) (hζ : 0 < ζ')
    (h : ∀ l : List ℝ, AttCaps l → S l = κ * steerAtt ζ' l) :
    (∀ l l' : List ℝ, AttCaps l → AttCaps l' → Transfer l l' → S l < S l') ↔ ζ' < 1 := by
  constructor
  · intro H
    obtain ⟨h₀, h₁, ht, hs⟩ := attCaps_half
    have := (attForm_lt_iff hκ h h₀ h₁).1 (H _ _ h₀ h₁ ht)
    rw [(hs ζ' hζ).1, (hs ζ' hζ).2] at this
    by_contra hcon
    have h₂ := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 1 / 2 by norm_num)
      (by norm_num) (not_lt.1 hcon)
    rw [Real.rpow_one] at h₂
    linarith
  · intro h₁ l l' hl hl' ht
    exact (attForm_lt_iff hκ h hl hl').2
      (sum_lt_of_transfer (Real.strictConcaveOn_rpow hζ h₁) hl.1 hl'.1 ht)

/-- **(sI5) holds iff `ζ′ > 1`**, for a functional of the attainment form.

* `S`: the steerability (implicit)
* `κ`, `ζ'`: the factor and the exponent (implicit)
* `hκ`, `hζ`: they are positive
* `h`: `S` has the form

The result is: moving capability from a less to a more attainable goal raises `S` on the profiles
iff `1 < ζ'`. -/
theorem attForm_sI5_iff {κ ζ' : ℝ} (hκ : 0 < κ) (hζ : 0 < ζ')
    (h : ∀ l : List ℝ, AttCaps l → S l = κ * steerAtt ζ' l) :
    (∀ l l' : List ℝ, AttCaps l → AttCaps l' → Transfer l l' → S l' < S l) ↔ 1 < ζ' := by
  constructor
  · intro H
    obtain ⟨h₀, h₁, ht, hs⟩ := attCaps_half
    have := (attForm_lt_iff hκ h h₁ h₀).1 (H _ _ h₀ h₁ ht)
    rw [(hs ζ' hζ).1, (hs ζ' hζ).2] at this
    by_contra hcon
    have h₂ := Real.rpow_le_rpow_of_exponent_ge (show (0 : ℝ) < 1 / 2 by norm_num)
      (by norm_num) (not_lt.1 hcon)
    rw [Real.rpow_one] at h₂
    linarith
  · intro h₁ l l' hl hl' ht
    refine (attForm_lt_iff hκ h hl' hl).2 ?_
    have := sum_lt_of_transfer (strictConvexOn_rpow h₁).neg hl.1 hl'.1 ht
    rw [show (-fun x : ℝ => x ^ ζ') = fun x : ℝ => -x ^ ζ' from rfl, sum_map_neg_eq_neg,
      sum_map_neg_eq_neg] at this
    linarith

/-- **Proposition 1(a) of the note, in both directions**: a functional on the profiles is
`log₂ ∑_g C_g^ζ′` with `0 < ζ′ < 1` iff it satisfies (sI1) to (sI4) and (sI7), (sI5′), and gives two
sure goals one bit.  (sI6) follows (`AttAxioms.sI6`).  Status [proved in Lean, standard axioms
only].

* `S`: the steerability as a function of the list of capabilities (implicit)

The result is that equivalence. -/
theorem prop1a :
    (∃ ζ' : ℝ, 0 < ζ' ∧ ζ' < 1 ∧ ∀ l : List ℝ, AttCaps l → S l = steerAtt ζ' l) ↔
      AttAxioms S ∧ (∀ l l' : List ℝ, AttCaps l → AttCaps l' → Transfer l l' → S l < S l') ∧
        S [1, 1] = 1 := by
  constructor
  · rintro ⟨ζ', hζ, h₁, h⟩
    obtain ⟨ha, hu⟩ := attForm_bits.1 ⟨ζ', hζ, h⟩
    exact ⟨ha, (attForm_sI5'_iff one_pos hζ fun l hl => by rw [one_mul]; exact h l hl).2 h₁, hu⟩
  · rintro ⟨ha, h5, hu⟩
    obtain ⟨ζ', hζ, h⟩ := attForm_bits.2 ⟨ha, hu⟩
    exact ⟨ζ', hζ, (attForm_sI5'_iff one_pos hζ fun l hl => by rw [one_mul]; exact h l hl).1 h5, h⟩

/-- **The form of S⁺ in Observation 1 of the note, in both directions**: a functional on the
profiles is `log₂ ∑_g C_g^ζ′` with `ζ′ > 1` iff it satisfies (sI1) to (sI4) and (sI7), (sI5), and
gives two sure goals one bit.  (sI6) follows (`AttAxioms.sI6`).  Status [proved in Lean, standard
axioms only].

* `S`: the steerability as a function of the list of capabilities (implicit)

The result is that equivalence. -/
theorem obs1_attForm :
    (∃ ζ' : ℝ, 1 < ζ' ∧ ∀ l : List ℝ, AttCaps l → S l = steerAtt ζ' l) ↔
      AttAxioms S ∧ (∀ l l' : List ℝ, AttCaps l → AttCaps l' → Transfer l l' → S l' < S l) ∧
        S [1, 1] = 1 := by
  constructor
  · rintro ⟨ζ', h₁, h⟩
    have hζ : 0 < ζ' := one_pos.trans h₁
    obtain ⟨ha, hu⟩ := attForm_bits.1 ⟨ζ', hζ, h⟩
    exact ⟨ha, (attForm_sI5_iff one_pos hζ fun l hl => by rw [one_mul]; exact h l hl).2 h₁, hu⟩
  · rintro ⟨ha, h5, hu⟩
    obtain ⟨ζ', hζ, h⟩ := attForm_bits.2 ⟨ha, hu⟩
    exact ⟨ζ', (attForm_sI5_iff one_pos hζ fun l hl => by rw [one_mul]; exact h l hl).1 h5, h⟩

/-! ### Exponents between 0 and 1 in the prevention form -/

/-- **Exponents `e > 0` do not give a form on all profiles**: for every `e > 0` there is a
capability `x ∈ (0, 1]` such that the argument `1 + ∑ (C^e − 1)` of the logarithm is negative for
two goals of capability `x`.

* `e`: the exponent (implicit)
* `he`: `0 < e`

The result is the existence of such an `x`. -/
theorem prevArg_neg {e : ℝ} (he : 0 < e) :
    ∃ x ∈ Ioc (0 : ℝ) 1, 1 + (([x, x] : List ℝ).map fun x => x ^ e - 1).sum < 0 := by
  refine ⟨(1 / 4 : ℝ) ^ (1 / e), ⟨Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_le_one (by norm_num) (by norm_num) (one_div_pos.2 he).le⟩, ?_⟩
  have : ((1 / 4 : ℝ) ^ (1 / e)) ^ e = 1 / 4 := by
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel he.ne', Real.rpow_one]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, this]
  norm_num

/-- **The prevention goals of one partition admit exponents between 0 and 1**: if the capabilities
lie in `(0, 1]` and `∑ (1 − C) ≤ 1`, the argument of the logarithm is positive for `0 < e < 1`; for
`e = 1` it is `1 − ∑ (1 − C)`, which is at least 0 and may be 0.

* `l`: the capabilities (implicit)
* `hl`: they lie in `(0, 1]`
* `hs`: `∑ (1 − C) ≤ 1`, which holds for the prevention goals of a partition of the behaviour

The result is the conjunction of the statement for all `e` with `0 < e < 1`, the equality for
`e = 1`, and that its right-hand side is at least 0. -/
theorem prevArg_partition {l : List ℝ} (hl : ValuesIn (Ioc 0 1) l)
    (hs : (l.map fun x => 1 - x).sum ≤ 1) :
    (∀ e : ℝ, 0 < e → e < 1 → 0 < 1 + (l.map fun x => x ^ e - 1).sum) ∧
      1 + (l.map fun x => x ^ (1 : ℝ) - 1).sum = 1 - (l.map fun x => 1 - x).sum ∧
      0 ≤ 1 - (l.map fun x => 1 - x).sum := by
  have hneg : (l.map fun x => x - 1).sum = -(l.map fun x => 1 - x).sum := by
    rw [← sum_map_neg_eq_neg]
    exact congrArg List.sum (List.map_congr_left fun x _ => by ring)
  refine ⟨fun e he he₁ => ?_, ?_, sub_nonneg.2 hs⟩
  · by_cases h : ∃ x ∈ l, x < 1
    · obtain ⟨x, hx, hx₁⟩ := h
      have := List.sum_lt_sum (l := l) (fun x => x - 1) (fun x => x ^ e - 1)
        (fun y hy => sub_le_sub_right (by
          simpa using Real.rpow_le_rpow_of_exponent_ge (hl y hy).1 (hl y hy).2 he₁.le) 1)
        ⟨x, hx, sub_lt_sub_right (by
          simpa using Real.rpow_lt_rpow_of_exponent_gt (hl x hx).1 hx₁ he₁) 1⟩
      linarith
    · have e₁ : (l.map fun x => x ^ e - 1).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        have : x = 1 := le_antisymm (hl x hx).2 (not_lt.1 fun hlt => h ⟨x, hx, hlt⟩)
        rw [this, Real.one_rpow, sub_self]
      rw [e₁, add_zero]
      exact one_pos
  · simp only [Real.rpow_one]
    rw [hneg]
    ring

end Steerability

end SafeAgents

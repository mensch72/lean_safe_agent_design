import SafeAgents.Steer.StrategicLists

/-!
# Propositions 2, 7(c), 9(a) and equation (16) of the steerability note
(plan task 4.5, part (A))

The definitions are those of `SafeAgents/Steer/Strategic.lean`, where these statements stood first;
the list lemmas are in `SafeAgents/Steer/StrategicLists.lean`.  Every statement here is proved.

* **Proposition 2**: (a) `prop2a_real` (with `prop2a_count` in `Strategic.lean`); (b), the order in
  ζ′: `prop2b_count`, `prop2b_real`; the bounds (8): `prop2b_bounds_count`, `prop2b_bounds_real`.
  `prevCount_mul_le_pow` shows that the hypothesis `1 ≤ θ` of `prop2b_count` is not needed.
* **Equation (16)**: `eq16_real`, `eq16_count`.
* **Proposition 9(a)**: `prop9a_real`, `prop9a_setting`, `prop9a_count`.
* **Proposition 7(c)**: `prop7c_real` (from `prop9a_setting`), `prop7c_sP6`.

The method: with `a_x = x^(−1/ζ′) ≥ 1` (at count level `a_x = (x⁻¹)^κ`) the functional (6) is
`−ζ′ log₂(1 + ∑ (a_x − 1))` (`steer_eq_map`, `prevCount_eq_map`), so that each statement is one on
sums of excesses over 1.
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {K : Type}

variable {Str Ω : Type}

/-! ### The functionals through excesses over 1 -/

/-- the count-level form of (6) through the values `(x⁻¹)^κ`.

* `K`: the scalars
* `[Field K]`: the field operations of the scalars
* `κ`: the natural exponent
* `caps`: the capabilities `x`

The result is `prevCount κ caps = 1 + ∑ (a − 1)` over the values `a = (x⁻¹)^κ`. -/
theorem prevCount_eq_map {K : Type} [Field K] (κ : ℕ) (caps : List K) :
    prevCount κ caps = 1 + ((caps.map fun x => x⁻¹ ^ κ).map fun a => a - 1).sum := by
  simp only [prevCount, deficit, List.map_map, Function.comp_def]

/-- the form (6) over ℝ through the values `x^(−1/ζ′)`.

* `ζ'`: the parameter of the functional
* `caps`: the capabilities `x`

The result is `steer ζ′ caps = −ζ′ log₂(1 + ∑ (a − 1))` over the values `a = x^(−1/ζ′)`. -/
theorem steer_eq_map (ζ' : ℝ) (caps : List ℝ) :
    steer ζ' caps
      = -ζ' * Real.logb 2 (1 + ((caps.map fun x => x ^ (-1 / ζ')).map fun a => a - 1).sum) := by
  simp only [steer, List.map_map, Function.comp_def]

/-- the values `x^(−1/ζ′)` of capabilities in `(0, 1]` are at least 1.

* `a`: a number
* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `caps`: the capabilities `x`
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is `1 ≤ a` for every value `a = x^(−1/ζ′)`. -/
theorem one_le_of_mem_map_rpow (ζ' : ℝ) (hζ : 0 < ζ') (caps : List ℝ)
    (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) : ∀ a ∈ caps.map fun x => x ^ (-1 / ζ'), 1 ≤ a := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hc x hx).1 (hc x hx).2
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hζ.le)

/-- the outer factor `−ζ′` of (6) cancels the exponent `−1/ζ′`.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `y`: a real number
* `hy`: the hypothesis `0 < y`

The result is `−ζ′ log₂(y^(−1/ζ′)) = log₂ y`. -/
theorem neg_mul_logb_rpow (ζ' : ℝ) (hζ : 0 < ζ') (y : ℝ) (hy : 0 < y) :
    -ζ' * Real.logb 2 (y ^ (-1 / ζ')) = Real.logb 2 y := by
  rw [Real.logb_rpow_eq_mul_logb_of_pos hy]
  field_simp

/-- the form (6) does not depend on the order of the capabilities.

* `ζ'`: the parameter of the functional
* `caps`, `caps'`: the two lists of capabilities
* `h`: the hypothesis that one is a permutation of the other

The result is `steer ζ′ caps = steer ζ′ caps'`. -/
theorem steer_perm (ζ' : ℝ) (caps caps' : List ℝ) (h : caps.Perm caps') :
    steer ζ' caps = steer ζ' caps' := by
  simp only [steer, (h.map fun x => x ^ (-1 / ζ') - 1).sum_eq]

/-- the value (6) of a robot gives back 1 plus its deficit.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `caps`: the capabilities `x`
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is `2^(−(1/ζ′) · steer ζ′ caps) = 1 + ∑ (x^(−1/ζ′) − 1)`. -/
theorem rpow_neg_mul_steer (ζ' : ℝ) (hζ : 0 < ζ') (caps : List ℝ)
    (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    (2 : ℝ) ^ (-(1 / ζ') * steer ζ' caps) = 1 + (caps.map fun x => x ^ (-1 / ζ') - 1).sum := by
  have h0 := sum_sub_one_nonneg _ (one_le_of_mem_map_rpow ζ' hζ caps hc)
  simp only [List.map_map, Function.comp_def] at h0
  have he : -(1 / ζ') * steer ζ' caps
      = Real.logb 2 (1 + (caps.map fun x => x ^ (-1 / ζ') - 1).sum) := by
    rw [steer, ← mul_assoc, show -(1 / ζ') * -ζ' = 1 by field_simp, one_mul]
  rw [he, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the values `(x⁻¹)^κ` of capabilities in `(0, 1]` are at least 1.

* `a`: a number
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the natural exponent
* `caps`: the capabilities `x`
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is `1 ≤ a` for every value `a = (x⁻¹)^κ`. -/
theorem one_le_of_mem_map_inv_pow (κ : ℕ) (caps : List K) (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    ∀ a ∈ caps.map fun x => x⁻¹ ^ κ, 1 ≤ a := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  exact one_le_pow₀ ((one_le_inv₀ (hc x hx).1).2 (hc x hx).2)

/-- the inequality of Prop. 2(b) at count level for every natural factor `θ`, 0 included.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the natural exponent
* `θ`: the natural factor
* `caps`: the capabilities
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is `prevCount (θκ) caps ≤ (prevCount κ caps)^θ`. -/
theorem prevCount_mul_le_pow (κ θ : ℕ) (caps : List K) (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    prevCount (θ * κ) caps ≤ prevCount κ caps ^ θ := by
  have h := one_add_sum_map_sub_one_le (fun a : K => a ^ θ) (one_pow θ)
    (pow_add_pow_sub_one_le θ) _ (one_le_of_mem_map_inv_pow κ caps hc)
  have hmap : prevCount (θ * κ) caps
      = 1 + ((caps.map fun x => x⁻¹ ^ κ).map fun a => a ^ θ - 1).sum := by
    simp only [prevCount, deficit, List.map_map, Function.comp_def, ← pow_mul, mul_comm κ θ]
  rw [hmap, prevCount_eq_map κ]
  exact h

/-! ### Proposition 2 -/

/-- **Prop. 2(a) over ℝ.**  `steer ζ′ caps ≤ 0`, with equality iff every capability is 1.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `caps`: the capabilities
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is `steer ζ′ caps ≤ 0`, with equality iff every capability is 1. -/
theorem prop2a_real (ζ' : ℝ) (hζ : 0 < ζ') (caps : List ℝ) (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    steer ζ' caps ≤ 0 ∧ (steer ζ' caps = 0 ↔ ∀ x ∈ caps, x = 1) := by
  have h1 := one_le_of_mem_map_rpow ζ' hζ caps hc
  have h0 := sum_sub_one_nonneg _ h1
  have hlog := Real.logb_nonneg (b := 2) (by norm_num) (le_add_of_nonneg_right h0)
  rw [steer_eq_map]
  refine ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hζ.le) hlog, ?_, ?_⟩
  · intro h x hx
    have hL := (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 hζ.ne')
    have hS := Real.rpow_logb (b := 2) (by norm_num) (by norm_num)
      (zero_lt_one.trans_le (le_add_of_nonneg_right h0))
    rw [hL, Real.rpow_zero] at hS
    have ha := (sum_sub_one_eq_zero_iff _ h1).1 (by linarith) _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    by_contra hne
    exact (Real.one_lt_rpow_of_pos_of_lt_one_of_neg (hc x hx).1
      (lt_of_le_of_ne (hc x hx).2 hne) (div_neg_of_neg_of_pos (by norm_num) hζ)).ne' ha
  · intro h
    have hS := (sum_sub_one_eq_zero_iff _ h1).2 fun a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      rw [h x hx, Real.one_rpow]
    rw [hS, add_zero, Real.logb_one, mul_zero]

/-- **Prop. 2(b), count level.**  For natural θ ≥ 1: `prevCount (θκ) ≤ (prevCount κ)^θ`.

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the natural exponent
* `θ`: the natural factor
* `hθ`: the hypothesis `1 ≤ θ`
* `caps`: the capabilities
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is `prevCount (θκ) caps ≤ (prevCount κ caps)^θ`. -/
theorem prop2b_count (κ θ : ℕ) (hθ : 1 ≤ θ) (caps : List K) (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    prevCount (θ * κ) caps ≤ prevCount κ caps ^ θ := by
  have _ := hθ
  exact prevCount_mul_le_pow κ θ caps hc

/-- **Prop. 2(b) over ℝ.**  ζ′ ↦ `steer ζ′ caps` is antitone on (0, ∞).

* `caps`: the capabilities
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is that `ζ′ ↦ steer ζ′ caps` is antitone on `(0, ∞)`. -/
theorem prop2b_real (caps : List ℝ) (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    AntitoneOn (fun ζ' => steer ζ' caps) (Set.Ioi 0) := by
  intro ζ₁ h₁ ζ₂ h₂ h₁₂
  have h₁ : 0 < ζ₁ := h₁
  have h₂ : 0 < ζ₂ := h₂
  have h1 := one_le_of_mem_map_rpow ζ₂ h₂ caps hc
  have h0 := sum_sub_one_nonneg _ h1
  have h0' := sum_sub_one_nonneg _ (one_le_of_mem_map_rpow ζ₁ h₁ caps hc)
  have h := one_add_sum_map_sub_one_le (fun a : ℝ => a ^ (ζ₂ / ζ₁)) (Real.one_rpow _)
    (rpow_add_rpow_sub_one_le (ζ₂ / ζ₁) ((one_le_div h₁).2 h₁₂)) _ h1
  have hmap : ((caps.map fun x => x ^ (-1 / ζ₂)).map fun a => a ^ (ζ₂ / ζ₁) - 1)
      = (caps.map fun x => x ^ (-1 / ζ₁)).map fun a => a - 1 := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul (hc x hx).1.le, show -1 / ζ₂ * (ζ₂ / ζ₁) = -1 / ζ₁ by field_simp]
  rw [hmap] at h
  have hL := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) h
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by linarith)] at hL
  have h3 := mul_le_mul_of_nonpos_left hL (neg_nonpos.2 h₁.le)
  rw [← mul_assoc, show -ζ₁ * (ζ₂ / ζ₁) = -ζ₂ by field_simp] at h3
  show steer ζ₂ caps ≤ steer ζ₁ caps
  rw [steer_eq_map, steer_eq_map]
  exact h3

/-- **Prop. 2(b), the bounds (8) at count level**, for a non-empty list of n capabilities in
(0, 1]: `(min)⁻¹^κ ≤ prevCount κ ≤ min(n·(min)⁻¹^κ, (prod)⁻¹^κ)`.

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the natural exponent
* `caps`: the capabilities
* `hne`: the hypothesis `caps ≠ []`
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is the two bounds on `prevCount κ caps` above. -/
theorem prop2b_bounds_count (κ : ℕ) (caps : List K) (hne : caps ≠ [])
    (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    (steerMinCount caps)⁻¹ ^ κ ≤ prevCount κ caps ∧
      prevCount κ caps
        ≤ min (caps.length * (steerMinCount caps)⁻¹ ^ κ) ((steerInfCount caps)⁻¹ ^ κ) := by
  have h1 := one_le_of_mem_map_inv_pow κ caps hc
  have hm : steerMinCount caps ∈ caps := minD_attained 1 caps hne
  rw [prevCount_eq_map]
  refine ⟨le_one_add_sum_sub_one _ h1 _ (List.mem_map.2 ⟨_, hm, rfl⟩), le_min ?_ ?_⟩
  · have h := one_add_sum_sub_one_le_mul (caps.map fun x => x⁻¹ ^ κ)
      ((steerMinCount caps)⁻¹ ^ κ) (by simpa using hne) fun a ha => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        exact pow_le_pow_left₀ (inv_nonneg.2 (hc x hx).1.le)
          (inv_anti₀ (hc _ hm).1 (minD_le_member 1 caps x hx)) κ
    rwa [List.length_map] at h
  · have h := one_add_sum_sub_one_le_prod _ h1
    rw [prod_map_inv_pow] at h
    exact h

/-- **Prop. 2(b), the bounds (8) over ℝ**: Σ log₂ x ≤ S ≤ log₂ min and S ≥ log₂ min − ζ′ log₂ n.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `caps`: the capabilities
* `hne`: the hypothesis `caps ≠ []`
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is the three bounds on `steer ζ′ caps` above. -/
theorem prop2b_bounds_real (ζ' : ℝ) (hζ : 0 < ζ') (caps : List ℝ) (hne : caps ≠ [])
    (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    steerInf caps ≤ steer ζ' caps ∧ steer ζ' caps ≤ steerMin caps ∧
      steerMin caps - ζ' * Real.logb 2 caps.length ≤ steer ζ' caps := by
  have h1 := one_le_of_mem_map_rpow ζ' hζ caps hc
  have h0 := sum_sub_one_nonneg _ h1
  have hpos : ∀ x ∈ caps, 0 < x := fun x hx => (hc x hx).1
  have hm : steerMinCount caps ∈ caps := minD_attained 1 caps hne
  have hn : -ζ' ≤ 0 := neg_nonpos.2 hζ.le
  have hb : (1 : ℝ) < 2 := by norm_num
  have hmr := Real.rpow_pos_of_pos (hpos _ hm) (-1 / ζ')
  rw [steer_eq_map, steerMin_eq, steerInf_eq_steerInfCount caps hpos]
  refine ⟨?_, ?_, ?_⟩
  · have h := one_add_sum_sub_one_le_prod _ h1
    rw [Real.list_prod_map_rpow caps fun x hx => (hpos x hx).le] at h
    have h2 := mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le hb (by linarith) h) hn
    rw [neg_mul_logb_rpow ζ' hζ _ (List.prod_pos hpos)] at h2
    exact h2
  · have h := le_one_add_sum_sub_one _ h1 _ (List.mem_map.2 ⟨_, hm, rfl⟩)
    have h2 := mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le hb hmr h) hn
    rw [neg_mul_logb_rpow ζ' hζ _ (hpos _ hm)] at h2
    exact h2
  · have h := one_add_sum_sub_one_le_mul (caps.map fun x => x ^ (-1 / ζ'))
      (steerMinCount caps ^ (-1 / ζ')) (by simpa using hne) fun a ha => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        exact Real.rpow_le_rpow_of_nonpos (hpos _ hm) (minD_le_member 1 caps x hx)
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) hζ.le)
    rw [List.length_map] at h
    have h2 := mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le hb (by linarith) h) hn
    rw [Real.logb_mul (Nat.cast_ne_zero.2 (by simpa using hne)) hmr.ne', mul_add,
      neg_mul_logb_rpow ζ' hζ _ (hpos _ hm)] at h2
    linarith

/-! ### Equation (16) -/

/-- **(16) over ℝ**, for a non-empty list of n reals: min − (log₂ n)/ξ′ ≤ F ≤ min.

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `0 < ξ′`
* `vals`: the robots' values
* `hne`: the hypothesis `vals ≠ []`

The result is `minD 0 vals − (log₂ n)/ξ′ ≤ fleet ξ′ vals ≤ minD 0 vals`, for `n` the length. -/
theorem eq16_real (ξ' : ℝ) (hξ : 0 < ξ') (vals : List ℝ) (hne : vals ≠ []) :
    minD 0 vals - Real.logb 2 vals.length / ξ' ≤ fleet ξ' vals ∧ fleet ξ' vals ≤ minD 0 vals := by
  have hm : minD 0 vals ∈ vals := minD_attained 0 vals hne
  have hb : (1 : ℝ) < 2 := by norm_num
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hn : -(1 / ξ') ≤ 0 := neg_nonpos.2 (one_div_nonneg.2 hξ.le)
  have hpos := Real.rpow_pos_of_pos h2 (-ξ' * minD 0 vals)
  have hlog : -(1 / ξ') * Real.logb 2 ((2 : ℝ) ^ (-ξ' * minD 0 vals)) = minD 0 vals := by
    rw [Real.logb_rpow h2 (by norm_num)]
    field_simp
  have hlow : (2 : ℝ) ^ (-ξ' * minD 0 vals) ≤ (vals.map fun v => (2 : ℝ) ^ (-ξ' * v)).sum :=
    List.single_le_sum (fun y hy => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy
      exact (Real.rpow_pos_of_pos h2 _).le) _ (List.mem_map.2 ⟨_, hm, rfl⟩)
  have hup := sum_le_length_mul (vals.map fun v => (2 : ℝ) ^ (-ξ' * v))
    ((2 : ℝ) ^ (-ξ' * minD 0 vals)) fun y hy => by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
      exact Real.rpow_le_rpow_of_exponent_le hb.le
        (mul_le_mul_of_nonpos_left (minD_le_member 0 vals v hv) (neg_nonpos.2 hξ.le))
  rw [List.length_map] at hup
  constructor
  · have h := mul_le_mul_of_nonpos_left
      (Real.logb_le_logb_of_le hb (hpos.trans_le hlow) hup) hn
    rw [Real.logb_mul (Nat.cast_ne_zero.2 (by simpa using hne)) hpos.ne', mul_add, hlog] at h
    calc minD 0 vals - Real.logb 2 vals.length / ξ'
        = -(1 / ξ') * Real.logb 2 vals.length + minD 0 vals := by ring
      _ ≤ fleet ξ' vals := h
  · have h := mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le hb hpos hlow) hn
    rw [hlog] at h
    exact h

/-- **(16) at count level**: max ≤ Σ ≤ n·max on the positive values c^e.

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `e`: the integer exponent
* `counts`: the values
* `hc`: the hypothesis that every value is `> 0`

The result is `max c^e ≤ fleetCount e counts ≤ n · max c^e`, for `n` the length. -/
theorem eq16_count (e : ℤ) (counts : List K) (hc : ∀ c ∈ counts, 0 < c) :
    maxD 0 (counts.map fun c => c ^ e) ≤ fleetCount e counts ∧
      fleetCount e counts ≤ counts.length * maxD 0 (counts.map fun c => c ^ e) := by
  have hnn : ∀ y ∈ counts.map fun c => c ^ e, 0 ≤ y := by
    intro y hy
    obtain ⟨c, h, rfl⟩ := List.mem_map.1 hy
    exact (zpow_pos (hc c h) e).le
  constructor
  · rcases eq_or_ne (counts.map fun c => c ^ e) [] with h0 | h0
    · rw [fleetCount, h0]
      simp [maxD]
    · exact List.single_le_sum hnn _ (maxD_attained 0 _ h0)
  · have h := sum_le_length_mul (counts.map fun c => c ^ e) _ (member_le_maxD 0 _)
    rw [List.length_map] at h
    exact h

/-! ### Proposition 9(a) -/

/-- **Prop. 9(a) over ℝ**, on lists of capabilities in (0, 1]: S^∪ = −ζ′ log₂(1 + Σ_r D_r) is
F⁰ with ξ′ = 1/ζ′, and Σ_r S_r ≤ S^∪ ≤ min_r S_r.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `rs`: the capabilities grouped by robot
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is the equation and the two bounds above. -/
theorem prop9a_real (ζ' : ℝ) (hζ : 0 < ζ') (rs : List (List ℝ))
    (hc : ∀ caps ∈ rs, ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    steer ζ' rs.flatten = fleet0 (1 / ζ') (rs.map (steer ζ')) ∧
      (rs.map (steer ζ')).sum ≤ steer ζ' rs.flatten ∧
      (rs ≠ [] → steer ζ' rs.flatten ≤ minD 0 (rs.map (steer ζ'))) := by
  set as := rs.map fun caps => 1 + (caps.map fun x => x ^ (-1 / ζ') - 1).sum with has
  have h1 : ∀ a ∈ as, 1 ≤ a := by
    intro a ha
    obtain ⟨caps, hcaps, rfl⟩ := List.mem_map.1 ha
    have h := sum_sub_one_nonneg _ (one_le_of_mem_map_rpow ζ' hζ caps (hc caps hcaps))
    rw [List.map_map] at h
    exact le_add_of_nonneg_right h
  have hS : steer ζ' rs.flatten = -ζ' * Real.logb 2 (1 + (as.map fun a => a - 1).sum) := by
    have hsum : (as.map fun a => a - 1).sum
        = (rs.flatten.map fun x => x ^ (-1 / ζ') - 1).sum := by
      rw [has, List.map_map, List.map_flatten, List.sum_flatten, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun caps _ => ?_)
      simp only [Function.comp_apply, add_sub_cancel_left]
    rw [hsum, steer]
  have h0 := sum_sub_one_nonneg as h1
  have hn : -ζ' ≤ 0 := neg_nonpos.2 hζ.le
  have hb : (1 : ℝ) < 2 := by norm_num
  have hpos : ∀ a ∈ as, 0 < a := fun a ha => zero_lt_one.trans_le (h1 a ha)
  refine ⟨?_, ?_, ?_⟩
  · have hmap : ((rs.map (steer ζ')).map fun v => (2 : ℝ) ^ (-(1 / ζ') * v) - 1)
        = as.map fun a => a - 1 := by
      rw [has, List.map_map, List.map_map]
      refine List.map_congr_left fun caps hcaps => ?_
      simp only [Function.comp_apply]
      rw [rpow_neg_mul_steer ζ' hζ caps (hc caps hcaps)]
    rw [hS, fleet0, hmap, one_div_one_div]
  · have hsum : (rs.map (steer ζ')).sum = -ζ' * Real.logb 2 as.prod := by
      rw [show Real.logb 2 as.prod = (as.map (Real.logb 2)).sum from
        (steerInf_eq_steerInfCount as hpos).symm, ← List.sum_map_mul_left, has, List.map_map]
      rfl
    rw [hsum, hS]
    exact mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le hb (by linarith)
      (one_add_sum_sub_one_le_prod as h1)) hn
  · intro hne
    obtain ⟨caps, hcaps, he⟩ :=
      List.mem_map.1 (minD_attained 0 (rs.map (steer ζ')) (by simpa using hne))
    have hmem : 1 + (caps.map fun x => x ^ (-1 / ζ') - 1).sum ∈ as :=
      List.mem_map.2 ⟨caps, hcaps, rfl⟩
    rw [← he, hS]
    exact mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le hb (hpos _ hmem)
      (le_one_add_sum_sub_one as h1 _ hmem)) hn

/-- **Prop. 9(a) on a setting**: S_R^∪ = F⁰ with ξ′ = 1/ζ′.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `s`: the setting over ℝ
* `hcap`: the hypothesis that `q(c) ∈ (0, 1]` for every cell

The result is `unionSteer ζ′ s = fleetSteer0 (1/ζ′) ζ′ s`. -/
theorem prop9a_setting (ζ' : ℝ) (hζ : 0 < ζ') (s : StratSetting ℝ Str Ω)
    (hcap : ∀ c ∈ s.robots.flatten, 0 < s.prevCap c ∧ s.prevCap c ≤ 1) :
    unionSteer ζ' s = fleetSteer0 (1 / ζ') ζ' s := by
  have h := (prop9a_real ζ' hζ (s.robots.map fun cells => cells.map s.prevCap) (by
    intro caps hcaps x hx
    obtain ⟨cells, hcells, rfl⟩ := List.mem_map.1 hcaps
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact hcap c (List.mem_flatten.2 ⟨cells, hcells, hc⟩))).1
  rw [← List.map_flatten, List.map_map] at h
  exact h

/-- **Prop. 9(a) at count level**: the deficit of the union is Σ_r D_r, and for D_r ≥ 0,
max_r (1 + D_r) ≤ 1 + Σ_r D_r ≤ Π_r (1 + D_r).

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the natural exponent
* `rs`: the capabilities grouped by robot
* `hD`: the hypothesis that every robot's deficit is `≥ 0`

The result is the equation and the two bounds above. -/
theorem prop9a_count (κ : ℕ) (rs : List (List K)) (hD : ∀ caps ∈ rs, 0 ≤ deficit κ caps) :
    deficit κ rs.flatten = (rs.map (deficit κ)).sum ∧
      maxD 0 (rs.map (prevCount κ)) ≤ prevCount κ rs.flatten ∧
      prevCount κ rs.flatten ≤ (rs.map (prevCount κ)).prod := by
  refine ⟨deficit_flatten κ rs, ?_⟩
  have h1 : ∀ a ∈ rs.map (prevCount κ), 1 ≤ a := by
    intro a ha
    obtain ⟨caps, hcaps, rfl⟩ := List.mem_map.1 ha
    exact le_add_of_nonneg_right (hD caps hcaps)
  have hS : prevCount κ rs.flatten
      = 1 + ((rs.map (prevCount κ)).map fun a => a - 1).sum := by
    rw [prevCount, deficit_flatten, List.map_map]
    refine congrArg (fun l => 1 + List.sum l) (List.map_congr_left fun caps _ => ?_)
    simp only [Function.comp_apply, prevCount, add_sub_cancel_left]
  rw [hS]
  constructor
  · rcases eq_or_ne (rs.map (prevCount κ)) [] with h0 | h0
    · rw [h0]
      simp [maxD]
    · exact le_one_add_sum_sub_one _ h1 _ (maxD_attained 0 _ h0)
  · exact one_add_sum_sub_one_le_prod _ h1

/-! ### Proposition 7(c) -/

/-- **Prop. 7(c) over ℝ.**  For ξ′ = 1/ζ′ and every grouping of the robots into blocks, each
block one robot with the union of its members' cells, F⁰ is unchanged.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ'`: the parameter of the robots' functional
* `hζ`: the hypothesis `0 < ζ′`
* `s`: the setting over ℝ
* `blocks`: the grouping of the robots into blocks
* `hb`: the hypothesis that the blocks, concatenated, are a permutation of the robots
* `hcap`: the hypothesis that `q(c) ∈ (0, 1]` for every cell

The result is `fleetSteer0 (1/ζ′) ζ′ (unionMerge s blocks) = fleetSteer0 (1/ζ′) ζ′ s`. -/
theorem prop7c_real (ζ' : ℝ) (hζ : 0 < ζ') (s : StratSetting ℝ Str Ω)
    (blocks : List (List (List (Ω → Bool)))) (hb : blocks.flatten.Perm s.robots)
    (hcap : ∀ c ∈ s.robots.flatten, 0 < s.prevCap c ∧ s.prevCap c ≤ 1) :
    fleetSteer0 (1 / ζ') ζ' (unionMerge s blocks) = fleetSteer0 (1 / ζ') ζ' s := by
  have hperm : (unionMerge s blocks).robots.flatten.Perm s.robots.flatten := by
    have h : (unionMerge s blocks).robots.flatten = blocks.flatten.flatten := by
      rw [List.flatten_flatten]
      rfl
    rw [h]
    exact hb.flatten
  have hcap' : ∀ c ∈ (unionMerge s blocks).robots.flatten,
      0 < (unionMerge s blocks).prevCap c ∧ (unionMerge s blocks).prevCap c ≤ 1 :=
    fun c hc => hcap c (hperm.mem_iff.1 hc)
  rw [← prop9a_setting ζ' hζ s hcap, ← prop9a_setting ζ' hζ _ hcap']
  exact steer_perm ζ' _ _ (hperm.map s.prevCap)

/-- **Prop. 7(c), (sP6) in the reading of Table 1**: on non-positive values, a transfer from a
more to a less steerable robot with the order kept raises F⁰.

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `0 < ξ′`
* `vals`, `vals'`: the robots' values before and after the transfer
* `hv`: the hypothesis that every value of `vals` is `≤ 0`
* `ht`: the hypothesis `Transfer vals vals'`

The result is `fleet0 ξ′ vals < fleet0 ξ′ vals'`. -/
theorem prop7c_sP6 (ξ' : ℝ) (hξ : 0 < ξ') (vals vals' : List ℝ) (hv : ∀ v ∈ vals, v ≤ 0)
    (ht : Transfer vals vals') : fleet0 ξ' vals < fleet0 ξ' vals' := by
  obtain ⟨i, j, δ, hi, hj, hδ, hle, rfl⟩ := ht
  have hij : i ≠ j := by
    rintro rfl
    linarith
  have hvj : vals.getD j 0 ≤ 0 := hv _ (getD_mem_of_lt 0 vals j hj)
  have hnn : ∀ y ∈ ((vals.set i (vals.getD i 0 + δ)).set j (vals.getD j 0 - δ)).map
      (fun v => (2 : ℝ) ^ (-ξ' * v) - 1), 0 ≤ y := by
    intro y hy
    obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hy
    have hv0 : v ≤ 0 := by
      rcases List.mem_or_eq_of_mem_set hv' with h | h
      · rcases List.mem_or_eq_of_mem_set h with h | h
        · exact hv v h
        · linarith
      · linarith
    exact sub_nonneg.2 (Real.one_le_rpow (by norm_num)
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hξ.le) hv0))
  have h0 := List.sum_nonneg hnn
  have hlt : (((vals.set i (vals.getD i 0 + δ)).set j (vals.getD j 0 - δ)).map
      (fun v => (2 : ℝ) ^ (-ξ' * v) - 1)).sum
      < (vals.map fun v => (2 : ℝ) ^ (-ξ' * v) - 1).sum := by
    have hget : (vals.set i (vals.getD i 0 + δ)).getD j 0 = vals.getD j 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]
    rw [sum_map_set _ 0 _ _ j (by simpa using hj), hget, sum_map_set _ 0 _ _ i hi]
    have h := rpow_transfer_lt (-ξ') (neg_neg_of_pos hξ) _ _ δ hδ hle
    linarith
  unfold fleet0
  exact mul_lt_mul_of_neg_left (Real.logb_lt_logb (by norm_num) (by linarith) (by linarith))
    (neg_neg_of_pos (one_div_pos.2 hξ))

end Steerability

end SafeAgents

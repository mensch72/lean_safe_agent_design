import SafeAgents.Power.Axioms.SMInstStep

/-!
# The two instant sums of T and their values on step paths

`notes/phase-a-g-semimarkov.md`, Section 3.6. The instant sum `∫_0^∞ γ^u 2^(−η p(u)) du` counts
the end value of a step path with the weight `1/(1 − γ)` against the segments
(`smInstStepAgreement`), where the sum per event of a play counts it with the weight 1. This file
gives both readings of the instant sum, each normalised so that a play with one start state
gets `2^(−η y)`:

* `instSum γ η p = ln(1/γ) ∫_0^∞ γ^u 2^(−η p(u)) du`, the end weight `1/(1 − γ)`: on a step path
  it is `evDiscSum` with the segments scaled by `1 − γ` (`instSum_stepPath`);
* `instEndSum γ η p D = ln(1/γ)/(1 − γ) ∫_0^(D+1) γ^u 2^(−η p(u)) du`, the end value held one
  unit of time after the duration `D`, the end weight 1: on a step path with the duration `D` it
  is the sum per event `evDiscSum` of its pairs (`instEndSum_stepPath`).

They agree on a step path whose segments have the length 0 (`instSum_stepPath_zero`,
`instEndSum_stepPath_zero`), and the first is smaller once a segment is longer than 0
(`evDiscSum_scale_lt`).
-/

namespace SafeAgents

open Set MeasureTheory

/-! ### The sums -/

/-- **the instant sum with the end weight `1/(1 − γ)`**: `ln(1/γ) ∫_0^∞ γ^u 2^(−η p(u)) du`, the
mean of `2^(−η p)` under the exponential law of the rate `ln(1/γ)`.

* `γ`: the discount factor
* `η`: the exponent
* `p`: the path of P

The result is that number. -/
noncomputable def instSum (γ η : ℝ) (p : ℝ → ℝ) : ℝ :=
  Real.log (1 / γ) * ∫ u in Ioi (0 : ℝ), γ ^ u * (2 : ℝ) ^ (-(η * p u))

/-- **the instant sum with the end weight 1**: `ln(1/γ)/(1 − γ) ∫_0^(D+1) γ^u 2^(−η p(u)) du`,
the end value held one unit of time after the duration `D`.

* `γ`: the discount factor
* `η`: the exponent
* `p`: the path of P
* `D`: the duration of the play

The result is that number. -/
noncomputable def instEndSum (γ η : ℝ) (p : ℝ → ℝ) (D : ℝ) : ℝ :=
  Real.log (1 / γ) / (1 - γ) * ∫ u in Ico (0 : ℝ) (D + 1), γ ^ u * (2 : ℝ) ^ (-(η * p u))

/-! ### Lemmas on the sum per event -/

/-- **The sum per event is linear in the values.**

* `γ`: the discount factor
* `c`: the factor
* `ps`: the pairs

The result is `c · evDiscSum γ ps = evDiscSum γ` of the pairs with the values times `c`. -/
theorem evDiscSum_mul_left (γ c : ℝ) : ∀ ps : List (ℝ × ℝ),
    c * evDiscSum γ ps = evDiscSum γ (ps.map fun p => (c * p.1, p.2))
  | [] => by simp [evDiscSum]
  | p :: ps => by
    rw [List.map_cons, evDiscSum, evDiscSum, ← evDiscSum_mul_left γ c ps]
    ring

/-- **Pairs of the duration 0 in front do not count.**

* `γ`: the discount factor
* `e`: the later pairs
* `qs`: the pairs in front
* `h`: they have the duration 0

The result is `evDiscSum γ (qs ++ e) = evDiscSum γ e`. -/
theorem evDiscSum_zero_prefix (γ : ℝ) (e : List (ℝ × ℝ)) : ∀ qs : List (ℝ × ℝ),
    (∀ p ∈ qs, p.2 = 0) → evDiscSum γ (qs ++ e) = evDiscSum γ e
  | [], _ => rfl
  | p :: qs, h => by
    rw [List.cons_append, evDiscSum, h p List.mem_cons_self, Real.rpow_zero, sub_self, zero_div,
      zero_mul, zero_add, one_mul]
    exact evDiscSum_zero_prefix γ e qs fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- **The sum per event of one pair of the duration 1 is its value.**

* `γ`: the discount factor (implicit)
* `hγ1`: `γ < 1`
* `c`: the value

The result is `evDiscSum γ [(c, 1)] = c`. -/
theorem evDiscSum_single {γ : ℝ} (hγ1 : γ < 1) (c : ℝ) : evDiscSum γ [(c, 1)] = c := by
  have h1 : (1 : ℝ) - γ ≠ 0 := (sub_pos.2 hγ1).ne'
  simp [evDiscSum, Real.rpow_one, div_self h1]

/-- **The sum per event of a list of a play with values `≥ 0` and a positive last value is
positive.**

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `c`: the last value (implicit)
* `hc`: `0 < c`
* `qs`: the other pairs
* `h`: their values and durations are `≥ 0`

The result is `0 < evDiscSum γ (qs ++ [(c, 1)])`. -/
theorem evDiscSum_pos {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) {c : ℝ} (hc : 0 < c) :
    ∀ qs : List (ℝ × ℝ), (∀ p ∈ qs, 0 ≤ p.1 ∧ 0 ≤ p.2) → 0 < evDiscSum γ (qs ++ [(c, 1)])
  | [], _ => by rw [List.nil_append, evDiscSum_single hγ1]; exact hc
  | p :: qs, h => by
    obtain ⟨h1, h2⟩ := h p List.mem_cons_self
    have ih := evDiscSum_pos hγ hγ1 hc qs fun q hq => h q (List.mem_cons_of_mem _ hq)
    rw [List.cons_append, evDiscSum]
    have hg : γ ^ p.2 ≤ 1 := Real.rpow_le_one hγ.le hγ1.le h2
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg (by linarith) (by linarith)) h1)
      (mul_pos (Real.rpow_pos_of_pos hγ _) ih)

/-- **Scaling the values in front by `1 − γ` lowers the sum per event, strictly once a duration
is positive.**

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `e`: the later pairs
* `qs`: the pairs in front
* `h`: their values are `> 0` and their durations `≥ 0`

The result is that `evDiscSum γ` of the scaled pairs in front of `e` is at most that of the
pairs in front of `e`, and smaller if some pair of `qs` has a positive duration. -/
theorem evDiscSum_scale_lt {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (e : List (ℝ × ℝ)) :
    ∀ qs : List (ℝ × ℝ), (∀ p ∈ qs, 0 < p.1 ∧ 0 ≤ p.2) →
      evDiscSum γ (qs.map (fun p => ((1 - γ) * p.1, p.2)) ++ e) ≤ evDiscSum γ (qs ++ e) ∧
      ((∃ p ∈ qs, 0 < p.2) →
        evDiscSum γ (qs.map (fun p => ((1 - γ) * p.1, p.2)) ++ e) < evDiscSum γ (qs ++ e))
  | [], _ => ⟨le_rfl, fun ⟨_, hp, _⟩ => absurd hp List.not_mem_nil⟩
  | (z, d) :: qs, h => by
    obtain ⟨hz, hd⟩ := h (z, d) List.mem_cons_self
    obtain ⟨ih1, ih2⟩ := evDiscSum_scale_lt hγ hγ1 e qs fun q hq =>
      h q (List.mem_cons_of_mem _ hq)
    have h1γ : 0 < 1 - γ := by linarith
    have hgd : 0 < γ ^ d := Real.rpow_pos_of_pos hγ d
    have hgd1 : γ ^ d ≤ 1 := Real.rpow_le_one hγ.le hγ1.le hd
    have key : evDiscSum γ ((z, d) :: qs ++ e)
        - evDiscSum γ (((z, d) :: qs).map (fun p => ((1 - γ) * p.1, p.2)) ++ e)
        = (1 - γ ^ d) / (1 - γ) * (γ * z) + γ ^ d * (evDiscSum γ (qs ++ e)
          - evDiscSum γ (qs.map (fun p => ((1 - γ) * p.1, p.2)) ++ e)) := by
      simp only [List.map_cons, List.cons_append, evDiscSum]
      field_simp
      ring
    have hA : 0 ≤ (1 - γ ^ d) / (1 - γ) * (γ * z) :=
      mul_nonneg (div_nonneg (by linarith) h1γ.le) (mul_pos hγ hz).le
    have hB : 0 ≤ γ ^ d * (evDiscSum γ (qs ++ e)
        - evDiscSum γ (qs.map (fun p => ((1 - γ) * p.1, p.2)) ++ e)) :=
      mul_nonneg hgd.le (by linarith)
    refine ⟨by linarith, fun ⟨p, hp, hp2⟩ => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · have hd' : 0 < d := hp2
      have : 0 < (1 - γ ^ d) / (1 - γ) * (γ * z) :=
        mul_pos (div_pos (sub_pos.2 (Real.rpow_lt_one hγ.le hγ1 hd')) h1γ) (mul_pos hγ hz)
      linarith
    · have := mul_pos hgd (sub_pos.2 (ih2 ⟨p, hp, hp2⟩))
      linarith

/-! ### The truncated integral along a step path -/

section Proof

variable {γ : ℝ} (f : ℝ → ℝ)

/-- **A step path with a first segment, under the discount, up to a time**: with `d ≥ 0` and
`R ≥ 0`, the discounted values of the path on `[0, d + R)` are those of the first segment on
`[0, d)` plus `γ^d` times those of the rest on `[0, R)`, delayed by `d`.

* `γ`: the discount factor (implicit)
* `f`: the function of the values
* `hγ`: `0 < γ`
* `z`, `d`: the value and the length of the first segment
* `qs`: the other segments
* `y`: the last value
* `R`: the length of the window after the first segment
* `hd`: `0 ≤ d`
* `hR`: `0 ≤ R`
* `u`: the age

The result is that equation at `u`. -/
theorem stepPath_cons_indicator_end (hγ : 0 < γ) (z d : ℝ) (qs : List (ℝ × ℝ)) (y R : ℝ)
    (hd : 0 ≤ d) (hR : 0 ≤ R) (u : ℝ) :
    (Ico 0 (d + R)).indicator (fun u => γ ^ u * f (stepPath ((z, d) :: qs) y u)) u
      = (Ico 0 d).indicator (fun u => γ ^ u * f z) u
        + γ ^ d * (Ico 0 R).indicator (fun u => γ ^ u * f (stepPath qs y u)) (u - d) := by
  simp only [indicator, mem_Ico, stepPath, prefixPath]
  by_cases h0 : 0 ≤ u
  · by_cases h1 : u < d
    · have h3 : ¬ 0 ≤ u - d := by linarith
      have h2 : u < d + R := by linarith
      simp [h0, h1, h2, h3, not_lt.2 h0]
    · have h3 : 0 ≤ u - d := by linarith
      by_cases h2 : u < d + R
      · have h4 : u - d < R := by linarith
        simp only [h0, h1, h2, h3, h4, not_lt.2 h0, and_self, and_false, ↓reduceIte]
        rw [zero_add, ← mul_assoc, ← Real.rpow_add hγ, add_sub_cancel]
      · have h4 : ¬ u - d < R := by linarith
        simp [h1, h2, h4]
  · have h3 : ¬ 0 ≤ u - d := by linarith
    simp [h0, h3]

/-- **The discounted values of a step path up to one unit after its duration are integrable and
sum to the scaled sum per event of its pairs**, by induction on the segments as
`stepPath_integral`, with the last value on `[0, 1)` only.

* `γ`: the discount factor (implicit)
* `f`: the function of the values
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `y`: the last value
* `qs`: the segments

The result is: if the lengths are `≥ 0`, the discounted values on `[0, D + 1)`, `D` the sum of
the lengths, are integrable and their integral is `(1 − γ)/ln(1/γ)` times `evDiscSum γ` of the
pairs `(f z_k, d_k)` and `(f y, 1)`. -/
theorem stepPath_integral_end (hγ : 0 < γ) (hγ1 : γ < 1) (y : ℝ) :
    ∀ qs : List (ℝ × ℝ), (∀ p ∈ qs, 0 ≤ p.2) →
      Integrable ((Ico 0 ((qs.map Prod.snd).sum + 1)).indicator
        (fun u => γ ^ u * f (stepPath qs y u))) ∧
      ∫ u, (Ico 0 ((qs.map Prod.snd).sum + 1)).indicator
          (fun u => γ ^ u * f (stepPath qs y u)) u
        = (1 - γ) / Real.log (1 / γ) * evDiscSum γ
          ((qs ++ [(y, 1)]).map (fun p : ℝ × ℝ => (f p.1, p.2))) := by
  have hlog : Real.log γ < 0 := Real.log_neg hγ hγ1
  have hl0 : Real.log γ ≠ 0 := hlog.ne
  have hl1 : Real.log (1 / γ) = -Real.log γ := by rw [one_div, Real.log_inv]
  have h1γ : 1 - γ ≠ 0 := by linarith
  have hpow : Continuous fun u : ℝ => γ ^ u :=
    continuous_const.rpow continuous_id fun _ => Or.inl hγ.ne'
  have hseg : ∀ (c d : ℝ), 0 ≤ d → Integrable ((Ico 0 d).indicator (fun u => γ ^ u * c)) ∧
      ∫ u, (Ico 0 d).indicator (fun u => γ ^ u * c) u = (γ ^ d * c - c) / Real.log γ := by
    intro c d hd
    refine ⟨((hpow.mul continuous_const).integrableOn_Icc.mono_set
        Ico_subset_Icc_self).integrable_indicator measurableSet_Ico, ?_⟩
    rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioo,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hd,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => γ ^ u * c / Real.log γ) (f' := fun u => γ ^ u * c) (fun x _ =>
          (((Real.hasStrictDerivAt_const_rpow hγ x).hasDerivAt.mul_const c).div_const
            (Real.log γ)).congr_deriv (by field_simp))
        ((hpow.mul continuous_const).intervalIntegrable _ _)]
    simp only [Real.rpow_zero, one_mul]
    ring
  intro qs
  induction qs with
  | nil =>
    intro _
    have e : (Ico 0 ((([] : List (ℝ × ℝ)).map Prod.snd).sum + 1)).indicator
        (fun u => γ ^ u * f (stepPath [] y u)) = (Ico 0 1).indicator (fun u => γ ^ u * f y) := by
      funext u
      simp only [indicator, mem_Ico, stepPath, List.map_nil, List.sum_nil, zero_add]
      by_cases h0 : 0 ≤ u
      · simp [h0, not_lt.2 h0]
      · simp [h0]
    obtain ⟨h1, h2⟩ := hseg (f y) 1 zero_le_one
    refine ⟨e ▸ h1, ?_⟩
    rw [e, h2]
    simp only [List.nil_append, List.map_cons, List.map_nil, evDiscSum, Real.rpow_one, mul_zero,
      add_zero, hl1]
    field_simp
    ring
  | cons p qs ih =>
    intro hqs
    obtain ⟨z, d⟩ := p
    have hd : 0 ≤ d := hqs (z, d) List.mem_cons_self
    have hqs' : ∀ q ∈ qs, 0 ≤ q.2 := fun q hq => hqs q (List.mem_cons_of_mem _ hq)
    have hR : 0 ≤ (qs.map Prod.snd).sum + 1 := by
      have : 0 ≤ (qs.map Prod.snd).sum := List.sum_nonneg fun a ha => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
        exact hqs' q hq
      linarith
    obtain ⟨ih1, ih2⟩ := ih hqs'
    have hsum : (((z, d) :: qs).map Prod.snd).sum + 1 = d + ((qs.map Prod.snd).sum + 1) := by
      simp [add_assoc]
    have e := funext (stepPath_cons_indicator_end f hγ z d qs y _ hd hR)
    rw [← hsum] at e
    obtain ⟨hA, hA'⟩ := hseg (f z) d hd
    have hB : Integrable fun u => γ ^ d * (Ico 0 ((qs.map Prod.snd).sum + 1)).indicator
        (fun u => γ ^ u * f (stepPath qs y u)) (u - d) :=
      (ih1.comp_sub_right d).const_mul _
    refine ⟨e ▸ hA.add hB, ?_⟩
    rw [e, integral_add hA hB, integral_const_mul, integral_sub_right_eq_self
      (fun u => (Ico 0 ((qs.map Prod.snd).sum + 1)).indicator
        (fun u => γ ^ u * f (stepPath qs y u)) u) d, ih2, hA']
    simp only [List.cons_append, List.map_cons, evDiscSum, hl1]
    field_simp
    ring

end Proof

/-! ### The sums on step paths -/

/-- **The instant sum with the end weight `1/(1 − γ)` on a step path** is the sum per event with
the segments scaled by `1 − γ` (`smInstStepAgreement`).

* `γ`: the discount factor
* `η`: the exponent
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `qs`: the segments
* `y`: the last value
* `hqs`: the lengths are `≥ 0`

The result is `instSum γ η (stepPath qs y) = evDiscSum γ` of the pairs
`((1 − γ) 2^(−η z_k), d_k)` and `(2^(−η y), 1)`. -/
theorem instSum_stepPath (γ η : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (qs : List (ℝ × ℝ)) (y : ℝ)
    (hqs : ∀ p ∈ qs, 0 ≤ p.2) :
    instSum γ η (stepPath qs y) = evDiscSum γ
      (qs.map (fun p => ((1 - γ) * (2 : ℝ) ^ (-(η * p.1)), p.2)) ++
        [((2 : ℝ) ^ (-(η * y)), 1)]) := by
  have hL : Real.log (1 / γ) ≠ 0 := by
    rw [one_div, Real.log_inv]
    exact neg_ne_zero.2 (Real.log_neg hγ hγ1).ne
  have h1γ : (1 : ℝ) - γ ≠ 0 := (sub_pos.2 hγ1).ne'
  have key : ∀ E : ℝ, Real.log (1 / γ) * ((1 - γ) / Real.log (1 / γ) * E) = (1 - γ) * E :=
    fun E => by field_simp
  rw [instSum, smInstStepAgreement γ η hγ hγ1 qs y hqs, key, evDiscSum_mul_left,
    List.map_append, List.map_map, List.map_singleton, mul_div_cancel₀ _ h1γ]
  rfl

/-- **The instant sum with the end weight 1 on a step path** is the sum per event of its pairs
(`stepPath_integral_end`).

* `γ`: the discount factor
* `η`: the exponent
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `qs`: the segments
* `y`: the last value
* `hqs`: the lengths are `≥ 0`

The result is `instEndSum γ η (stepPath qs y) D = evDiscSum γ` of the pairs `(2^(−η z_k), d_k)`
and `(2^(−η y), 1)`, with `D` the sum of the lengths. -/
theorem instEndSum_stepPath (γ η : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (qs : List (ℝ × ℝ)) (y : ℝ)
    (hqs : ∀ p ∈ qs, 0 ≤ p.2) :
    instEndSum γ η (stepPath qs y) (qs.map Prod.snd).sum =
      evDiscSum γ ((qs ++ [(y, 1)]).map fun p : ℝ × ℝ => ((2 : ℝ) ^ (-(η * p.1)), p.2)) := by
  have hL : Real.log (1 / γ) ≠ 0 := by
    rw [one_div, Real.log_inv]
    exact neg_ne_zero.2 (Real.log_neg hγ hγ1).ne
  have h1γ : (1 : ℝ) - γ ≠ 0 := (sub_pos.2 hγ1).ne'
  have h := (stepPath_integral_end (fun v => (2 : ℝ) ^ (-(η * v))) hγ hγ1 y qs hqs).2
  rw [instEndSum, ← integral_indicator measurableSet_Ico, h]
  field_simp

/-- **On a step path with segments of the length 0 the instant sum with the end weight
`1/(1 − γ)` is `2^(−η y)`.**

* `γ`: the discount factor
* `η`: the exponent
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `qs`: the segments
* `y`: the last value
* `hqs`: the lengths are 0

The result is `instSum γ η (stepPath qs y) = 2^(−η y)`. -/
theorem instSum_stepPath_zero (γ η : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (qs : List (ℝ × ℝ))
    (y : ℝ) (hqs : ∀ p ∈ qs, p.2 = 0) :
    instSum γ η (stepPath qs y) = (2 : ℝ) ^ (-(η * y)) := by
  rw [instSum_stepPath γ η hγ hγ1 qs y fun p hp => (hqs p hp).ge, evDiscSum_zero_prefix,
    evDiscSum_single hγ1]
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact hqs q hq

/-- **On a step path with segments of the length 0 the instant sum with the end weight 1 is
`2^(−η y)`.**

* `γ`: the discount factor
* `η`: the exponent
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `qs`: the segments
* `y`: the last value
* `hqs`: the lengths are 0

The result is `instEndSum γ η (stepPath qs y) D = 2^(−η y)`, with `D` the sum of the lengths. -/
theorem instEndSum_stepPath_zero (γ η : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (qs : List (ℝ × ℝ))
    (y : ℝ) (hqs : ∀ p ∈ qs, p.2 = 0) :
    instEndSum γ η (stepPath qs y) (qs.map Prod.snd).sum = (2 : ℝ) ^ (-(η * y)) := by
  rw [instEndSum_stepPath γ η hγ hγ1 qs y fun p hp => (hqs p hp).ge, List.map_append,
    List.map_singleton, evDiscSum_zero_prefix, evDiscSum_single hγ1]
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact hqs q hq

/-- **On a step path the instant sum with the end weight `1/(1 − γ)` is at most that with the
end weight 1, and smaller once a segment is longer than 0** (`evDiscSum_scale_lt`).

* `γ`: the discount factor
* `η`: the exponent
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `qs`: the segments
* `y`: the last value
* `hqs`: the lengths are `≥ 0`
* `hpos`: some length is positive

The result is `instSum γ η (stepPath qs y) < instEndSum γ η (stepPath qs y) D`, with `D` the sum
of the lengths. -/
theorem instSum_lt_instEndSum (γ η : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (qs : List (ℝ × ℝ)) (y : ℝ)
    (hqs : ∀ p ∈ qs, 0 ≤ p.2) (hpos : ∃ p ∈ qs, 0 < p.2) :
    instSum γ η (stepPath qs y) < instEndSum γ η (stepPath qs y) (qs.map Prod.snd).sum := by
  rw [instSum_stepPath γ η hγ hγ1 qs y hqs, instEndSum_stepPath γ η hγ hγ1 qs y hqs,
    List.map_append, List.map_singleton]
  have h := (evDiscSum_scale_lt hγ hγ1 [((2 : ℝ) ^ (-(η * y)), 1)]
    (qs.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2)) fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨Real.rpow_pos_of_pos two_pos _, hqs q hq⟩).2 (by
    obtain ⟨p, hp, hp2⟩ := hpos
    exact ⟨_, List.mem_map_of_mem hp, hp2⟩)
  rw [List.map_map] at h
  exact h

end SafeAgents

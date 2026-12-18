import SafeAgents.Power.Axioms.LimitPTL

/-!
# (T4) against the normalised first form (plan task 3.11 (e))

As `η → 0`, the third form of Proposition 5, rescaled, tends to the normalised first form
`T(xs) = ∑_u γ_r^u x_u / ∑_u γ_r^u` (`limitPTL_tendsto_mean`,
`SafeAgents/Power/Axioms/LimitPTL.lean`).  (T4), read as the formula
`lim_{y→∞} Φ(x₁, …, xₙ, y) = Φ(x₁, …, xₙ)` of the EMPO paper, excludes that form, as it excludes
the first and the second form (`FindingT4aForms`).

* **On sequences** (`limitT4Mean_append`): a further final value `y` changes the normalised mean
  `M(xs)` (`limitT4Mean`) by `γ_r^n (y − M(xs)) / ∑_{u ≤ n} γ_r^u`, `n` the length of `xs`.  For
  `γ_r > 0` the mean of the longer sequence tends to `+∞` as `y → ∞`
  (`limitT4Mean_tendsto_atTop`), so the formula of (T4) fails at every sequence
  (`limitT4Mean_not_tendsto`).  At `γ_r = 0` the mean is the first value and a further value
  changes nothing (`limitT4Mean_zero`): the exclusion needs `γ_r > 0`.
* **On the Round domain**, with the reading (T4a) (`AxiomT4a`) that `FindingT4aForms` uses: the
  normalised first form `T = λ ∑_u γ_r^u P(s_u) / ∑_u γ_r^u` with `λ > 0`, `γ_r ∈ (0, 1)`
  (`TPNormFirstForm`; `λ = 1` is the limit of `limitPTL_tendsto_mean`) is excluded where some
  realised sequence has realised extensions by arbitrarily large final values
  (`FindingT4aNormFirst`), the hypothesis of `FindingT4aForms`.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Filter Topology

/-- **the normalised first form on sequences**: the mean `∑_u γ^u x_u / ∑_u γ^u` of the sequence
with the weights `γ^u`, the limit of `limitPTL_tendsto_mean`; 0 for the empty sequence.

* `γ`: the discount factor `γ_r`
* `xs`: the sequence `x₀, x₁, …` of values of `P`

The result is that weighted mean. -/
noncomputable def limitT4Mean (γ : ℝ) (xs : List ℝ) : ℝ :=
  discSum γ xs / discSum γ (List.replicate xs.length 1)

/-- **the weights of one more step**: `∑_{u ≤ n} γ^u = ∑_{u < n} γ^u + γ^n`.

* `γ`: the discount factor
* `n`: the number of steps before the last

The result is `discSum γ (replicate (n + 1) 1) = discSum γ (replicate n 1) + γ ^ n`. -/
theorem limitT4_weight_succ (γ : ℝ) (n : ℕ) :
    discSum γ (List.replicate (n + 1) 1) = discSum γ (List.replicate n 1) + γ ^ n := by
  rw [List.replicate_succ', discSum_append_singleton, List.length_replicate, mul_one]

/-- **the weights of a sequence are `≥ 0`**: `∑_{u < n} γ^u ≥ 0` for `γ ≥ 0`.

* `γ`: the discount factor (implicit)
* `hγ`: `0 ≤ γ`
* `n`: the number of steps

The result is `0 ≤ discSum γ (replicate n 1)`. -/
theorem limitT4_weight_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    0 ≤ discSum γ (List.replicate n (1 : ℝ)) :=
  discSum_nonneg hγ fun x hx => by rw [List.eq_of_mem_replicate hx]; exact zero_le_one

/-- **a further final value moves the normalised mean towards it**: with `γ > 0`, appending `y`
to `xs` (of length `n`, weights `W = ∑_{u < n} γ^u`) changes the mean by
`γ^n (y − M(xs)) / (W + γ^n)`.

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `xs`: the sequence
* `y`: the further final value

The result is
`M(xs ++ [y]) − M(xs) = γ^n (y − M(xs)) / (W + γ^n)`, `M = limitT4Mean γ`. -/
theorem limitT4Mean_append {γ : ℝ} (hγ : 0 < γ) (xs : List ℝ) (y : ℝ) :
    limitT4Mean γ (xs ++ [y]) - limitT4Mean γ xs =
      γ ^ xs.length * (y - limitT4Mean γ xs) /
        (discSum γ (List.replicate xs.length 1) + γ ^ xs.length) := by
  have hg : 0 < γ ^ xs.length := pow_pos hγ _
  have hW := limitT4_weight_nonneg hγ.le xs.length
  have hWg : discSum γ (List.replicate xs.length 1) + γ ^ xs.length ≠ 0 := by positivity
  rw [limitT4Mean, limitT4Mean, List.length_append, List.length_singleton,
    limitT4_weight_succ, discSum_append_singleton]
  by_cases hne : xs = []
  · subst hne
    simp [discSum_nil]
  · have hWp : 0 < discSum γ (List.replicate xs.length (1 : ℝ)) := by
      rw [← List.map_const']
      exact limitPTL_weight_pos hγ.le hne
    field_simp
    ring

/-- **the normalised mean of a longer sequence grows without bound in its last value**: with
`γ > 0`, `M(xs ++ [y]) → +∞` as `y → +∞`, for every sequence `xs`.

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `xs`: the sequence

The result is `Tendsto (fun y => M(xs ++ [y])) atTop atTop`, `M = limitT4Mean γ`. -/
theorem limitT4Mean_tendsto_atTop {γ : ℝ} (hγ : 0 < γ) (xs : List ℝ) :
    Tendsto (fun y => limitT4Mean γ (xs ++ [y])) atTop atTop := by
  have hg : 0 < γ ^ xs.length := pow_pos hγ _
  have hW := limitT4_weight_nonneg hγ.le xs.length
  have hc : 0 < γ ^ xs.length / (discSum γ (List.replicate xs.length 1) + γ ^ xs.length) := by
    positivity
  have e : (fun y => limitT4Mean γ (xs ++ [y])) = fun y =>
      γ ^ xs.length / (discSum γ (List.replicate xs.length 1) + γ ^ xs.length) * y +
        discSum γ xs / (discSum γ (List.replicate xs.length 1) + γ ^ xs.length) := by
    funext y
    rw [limitT4Mean, List.length_append, List.length_singleton, limitT4_weight_succ,
      discSum_append_singleton, div_mul_eq_mul_div, ← add_div, add_comm (γ ^ _ * y)]
  rw [e]
  exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hc)

/-- **the formula of (T4) fails for the normalised first form at every sequence**: with `γ > 0`,
`M(xs ++ [y])` does not tend to `M(xs)` as `y → +∞`.

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `xs`: the sequence

The result is `¬ Tendsto (fun y => M(xs ++ [y])) atTop (𝓝 (M xs))`, `M = limitT4Mean γ`. -/
theorem limitT4Mean_not_tendsto {γ : ℝ} (hγ : 0 < γ) (xs : List ℝ) :
    ¬ Tendsto (fun y => limitT4Mean γ (xs ++ [y])) atTop (𝓝 (limitT4Mean γ xs)) :=
  not_tendsto_nhds_of_tendsto_atTop (limitT4Mean_tendsto_atTop hγ xs) _

/-- **at `γ = 0` a further value changes nothing**: the normalised mean with `γ = 0` is the first
value of a nonempty sequence, so it meets the formula of (T4); the exclusion needs `γ > 0`.

* `xs`: the sequence
* `hne`: `xs` is not empty
* `y`: the further final value

The result is `M(xs ++ [y]) = M(xs)`, `M = limitT4Mean 0`. -/
theorem limitT4Mean_zero (xs : List ℝ) (hne : xs ≠ []) (y : ℝ) :
    limitT4Mean 0 (xs ++ [y]) = limitT4Mean 0 xs := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp only [limitT4Mean, List.cons_append, List.length_cons, List.replicate_succ, discSum_cons,
    zero_mul, add_zero]

/-- **the normalised first form of Proposition 5**: `T = λ ∑_u γ_r^u P(s_u) / ∑_u γ_r^u`, `λ > 0`,
`γ_r ∈ (0, 1)`, on realised pairs (`TPOfSeq` with `limitT4Mean`); with `λ = 1` the limit of the
third form rescaled as `η → 0` (`limitPTL_tendsto_mean`).

* `P`: present aggregate power (level P)
* `T`: trajectory-specific power (level T), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `T` has this form on `𝒟` for some `λ` and `γ_r`. -/
def TPNormFirstForm (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam γ : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ TPOfSeq P T 𝒟 fun xs => lam * limitT4Mean γ xs

/-- **(T4a) excludes the normalised first form of Proposition 5** where some realised sequence
has realised extensions by arbitrarily large final values (plan task 3.11 (e)) [proved]: the
form changes by `λ γ_r^n (y − M(xs)) / ∑_{u ≤ n} γ_r^u` (`limitT4Mean_append`), without bound in
`y` (`limitT4Mean_tendsto_atTop`).  The hypotheses are those of `FindingT4aForms`.

* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed hypotheses
  after it are: some realised sequence `xs` (`TPAt`) has realised extensions `xs ++ [y]` with `y`
  above every bound, and (T4a), on the Round domain over ℝ

The result is that `T` does not have the normalised first form (`TPNormFirstForm`). -/
theorem FindingT4aNormFirst :
    ∀ (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
      (∃ (xs : List ℝ) (v : ℝ), TPAt P T (roundDomain ℝ) xs v ∧
        ∀ B : ℝ, ∃ y v' : ℝ, B < y ∧ TPAt P T (roundDomain ℝ) (xs ++ [y]) v') →
      AxiomT4a P T (roundDomain ℝ) →
      ¬ TPNormFirstForm P T (roundDomain ℝ) := by
  rintro P T ⟨xs, v, hxs, hext⟩ hT4 ⟨lam, γ, hl, hγ, -, hΦ⟩
  obtain ⟨B, hB⟩ := hT4 xs v hxs 1 one_pos
  have ht : Tendsto (fun y => lam * limitT4Mean γ (xs ++ [y]) - lam * limitT4Mean γ xs) atTop
      atTop :=
    tendsto_atTop_add_const_right _ _ ((limitT4Mean_tendsto_atTop hγ xs).const_mul_atTop hl)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop 1))
  obtain ⟨y, v', hy, hv'⟩ := hext (max B N)
  have h1 := hB y v' hv' (lt_of_le_of_lt (le_max_left _ _) hy)
  have h2 := hN y (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hy))
  rw [hΦ _ _ hv', hΦ _ _ hxs] at h1
  have := le_abs_self (lam * limitT4Mean γ (xs ++ [y]) - lam * limitT4Mean γ xs)
  linarith

end SafeAgents

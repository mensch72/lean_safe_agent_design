import Trial.Power.UncertainClash

/-!
# Uncertain models: what an observation changes, how far the versions are apart, and long-term power

It is uncertain which of finitely many models holds, with the probability `p(m)` of each. An
observation `o` that has the probability `l(m, o)` in the model `m` changes the belief to `p(m) l(m,
o) / ∑ p l` (`beliefAfter`).

**An observation.**

* First over the persons, then over the models (`modelsLast lam`): the lack of power before the
  observation is the mean of those after it (`modelsLast_learn`). So on average, in this sense, an
  observation changes nothing.
* The chances of the goals first (`chancesFirst`): for `ζ ≥ 1` the count of a person's goals before
  the observation is at most the mean of the counts after it (`count_before_le`), for `ζ ≤ 1` it is
  at least this mean (`count_after_le`). So for `ζ > 1` the count can only rise on average when
  whoever computes it learns something, although nothing changes for the persons.

**How far apart.** For `ζ ≥ 1` and `k` models with even chances the power of one person from the
averaged chances is at most `(1/ζ) log₂` of the mean count, and at least this number minus `(1 −
1/ζ) log₂ k` bits (`even_models_bits`). If in each of `k` models the person surely reaches a goal of
their own there, the power is `1/ζ` in each model; from the averaged chances it is `(1/ζ) log₂ (1 +
k^(1 − ζ))` (`own_goals`). For many models this goes to 0 if `ζ > 1` and grows without bound if `ζ <
1` (`own_goals_vanish`, `own_goals_grow`).

**Over time.** Let the power `L(m, s)` obey in each model the rule for long-term power of the main
theorem (`TimeRule`). Then the mean of the order `η` over the models obeys the same rule on beliefs,
if the present power is `modelsLast η` (`beliefs_timeRule`). So the exponent for the models is the
`η` of long-term power there, and the belief is updated by what is seen.

Definitions: `seenChance`, `beliefAfter`, `TimeRule`.
-/

namespace SafeAgents

open Finset WholeLow WholeAgg

namespace Uncertain

/-! ### An observation and the belief after it -/

/-- the probability of an observation.

* `M`: the models (implicit)
* `O`: the possible observations (implicit)
* `[Fintype M]`: finitely many models
* `p`: the probability of each model
* `l`: the probability of each observation in each model
* `o`: the observation

The result is a number. -/
noncomputable def seenChance {M O : Type} [Fintype M] (p : M → ℝ) (l : M → O → ℝ) (o : O) : ℝ :=
  ∑ m, p m * l m o

/-- **the belief after an observation**: `p(m) l(m, o)`, divided by the probability of the
observation. If the observation has the probability 0, all numbers are 0.

* `M`: the models (implicit)
* `O`: the possible observations (implicit)
* `[Fintype M]`: finitely many models
* `p`: the probability of each model before
* `l`: the probability of each observation in each model
* `o`: the observation

The result: a number for each model. -/
noncomputable def beliefAfter {M O : Type} [Fintype M] (p : M → ℝ) (l : M → O → ℝ) (o : O) :
    M → ℝ := fun m => p m * l m o / seenChance p l o

variable {M O : Type} [Fintype M]

/-- the probabilities of the observations are a law.

* `hp`, `hl`: `IsLaw p`; `∀ (m : M), IsLaw (l m)`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `O`: the possible observations (implicit)
* `[Fintype O]`: finitely many observations
* `p`: the probability of each model (implicit), with `hp`: a law
* `l`: the probability of each observation in each model (implicit), with `hl`: a law in each model

The result is the property. -/
theorem seenChance_law [Fintype O] {p : M → ℝ} (hp : IsLaw p) {l : M → O → ℝ}
    (hl : ∀ m, IsLaw (l m)) : IsLaw (seenChance p l) := by
  refine ⟨fun o => sum_nonneg fun m _ => mul_nonneg (hp.1 m) ((hl m).1 o), ?_⟩
  unfold seenChance
  rw [sum_comm, ← hp.2]
  exact sum_congr rfl fun m _ => by rw [← mul_sum, (hl m).2, mul_one]

/-- the probability of an observation, times a mean under the belief after it, is the part of the
mean that belongs to the observation.

* `hp`, `hl`: `∀ (m : M), 0 ≤ p m`; `∀ (m : M) (o : O), 0 ≤ l m o`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `O`: the possible observations (implicit)
* `p`: the probability of each model (implicit), with `hp`: not negative
* `l`: the probability of each observation in each model (implicit), with `hl`: not negative
* `f`: a number for each model
* `o`: the observation

The result is the equation. It holds for observations of the probability 0, too. -/
theorem seen_mul_after {p : M → ℝ} (hp : ∀ m, 0 ≤ p m) {l : M → O → ℝ} (hl : ∀ m o, 0 ≤ l m o)
    (f : M → ℝ) (o : O) :
    seenChance p l o * ∑ m, beliefAfter p l o m * f m = ∑ m, p m * l m o * f m := by
  by_cases h : seenChance p l o = 0
  · have h0 : ∀ m, p m * l m o = 0 := fun m =>
      (sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hp k) (hl k o)).1 h m (mem_univ m)
    rw [h, zero_mul]
    exact (sum_eq_zero fun m _ => by rw [h0 m, zero_mul]).symm
  · rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    unfold beliefAfter
    field_simp

/-- the belief after an observation with a positive probability is a law.

* `hp`, `hl`, `ho`: `∀ (m : M), 0 ≤ p m`; `∀ (m : M) (o : O), 0 ≤ l m o`; `seenChance p l o ≠ 0`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `O`: the possible observations (implicit)
* `p`: the probability of each model (implicit), with `hp`: not negative
* `l`: the probability of each observation in each model (implicit), with `hl`: not negative
* `o`: the observation (implicit), with `ho`: its probability is not 0

The result is the property. -/
theorem beliefAfter_law {p : M → ℝ} (hp : ∀ m, 0 ≤ p m) {l : M → O → ℝ} (hl : ∀ m o, 0 ≤ l m o)
    {o : O} (ho : seenChance p l o ≠ 0) : IsLaw (beliefAfter p l o) := by
  have h0 : 0 ≤ seenChance p l o := sum_nonneg fun m _ => mul_nonneg (hp m) (hl m o)
  refine ⟨fun m => div_nonneg (mul_nonneg (hp m) (hl m o)) h0, ?_⟩
  unfold beliefAfter
  rw [← sum_div]
  exact div_self ho

/-- the mean of the means after the observation is the mean before.

* `hp`, `hl`: `IsLaw p`; `∀ (m : M), IsLaw (l m)`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `O`: the possible observations (implicit)
* `[Fintype O]`: finitely many observations
* `p`: the probability of each model (implicit), with `hp`: a law
* `l`: the probability of each observation in each model (implicit), with `hl`: a law in each model
* `f`: a number for each model

The result is the equation. -/
theorem sum_after [Fintype O] {p : M → ℝ} (hp : IsLaw p) {l : M → O → ℝ}
    (hl : ∀ m, IsLaw (l m)) (f : M → ℝ) :
    ∑ o, seenChance p l o * ∑ m, beliefAfter p l o m * f m = ∑ m, p m * f m := by
  rw [sum_congr rfl fun o _ => seen_mul_after hp.1 (fun m o => (hl m).1 o) f o, sum_comm]
  exact sum_congr rfl fun m _ => by rw [← sum_mul, ← mul_sum, (hl m).2, mul_one]

/-! ### Models last: an observation leaves the value on average -/

variable {H G : Type} [Fintype H] [Fintype G]

/-- **first over the persons, then over the models: the lack of power before an observation is the
mean of those after it.**

* `hlam`, `hp`, `hl`: `lam ≠ 0`; `IsLaw p`; `∀ (m : M), IsLaw (l m)`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `O`: the possible observations (implicit)
* `[Fintype O]`: finitely many observations
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `lam`: the order of the mean over the models (implicit), with `hlam`: not 0
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person
* `p`: the probability of each model (implicit), with `hp`: a law
* `l`: the probability of each observation in each model (implicit), with `hl`: a law in each model
* `I`: the power of each person in each model

The result is the equation. -/
theorem modelsLast_learn [Fintype O] {lam : ℝ} (hlam : lam ≠ 0) (ξ : ℝ) (w : H → ℝ) {p : M → ℝ}
    (hp : IsLaw p) {l : M → O → ℝ} (hl : ∀ m, IsLaw (l m)) (I : M → H → ℝ) :
    lowOf lam (modelsLast lam ξ w M p I) =
      ∑ o, seenChance p l o * lowOf lam (modelsLast lam ξ w M (beliefAfter p l o) I) := by
  rw [lowOf_modelsLast hlam ξ w hp, ← sum_after hp hl]
  refine sum_congr rfl fun o _ => ?_
  by_cases h : seenChance p l o = 0
  · rw [h, zero_mul, zero_mul]
  · rw [lowOf_modelsLast hlam ξ w (beliefAfter_law hp.1 (fun m o => (hl m).1 o) h)]

/-! ### Chances first: the count before and after an observation -/

/-- **for `ζ ≥ 1` the count of the averaged chances is at most the average of the counts.**

* `hζ`, `hv`, `hp`, `hc`: `1 ≤ ζ`; `∀ (g : G), 0 ≤ v g`; `IsLaw p`; `∀ (m : M) (g : G), 0 ≤ c m g`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count (implicit), with `hζ`: at least 1
* `v`: the volume of each goal (implicit), with `hv`: not negative
* `p`: the probability of each model (implicit), with `hp`: a law
* `c`: the chance of each goal in each model (implicit), with `hc`: not negative

The result is the inequality. -/
theorem chanceCount_mean_le {ζ : ℝ} (hζ : 1 ≤ ζ) {v : G → ℝ} (hv : ∀ g, 0 ≤ v g) {p : M → ℝ}
    (hp : IsLaw p) {c : M → G → ℝ} (hc : ∀ m g, 0 ≤ c m g) :
    chanceCount ζ v (fun g => ∑ m, p m * c m g) ≤ ∑ m, p m * chanceCount ζ v (c m) := by
  unfold chanceCount
  simp only [mul_add, mul_one, sum_add_distrib, hp.2, mul_sum]
  rw [sum_comm]
  refine add_le_add_right (sum_le_sum fun g _ => ?_) 1
  calc v g ^ (1 - ζ) * (∑ m, p m * c m g) ^ ζ
      ≤ v g ^ (1 - ζ) * ∑ m, p m * c m g ^ ζ :=
        mul_le_mul_of_nonneg_left (Real.rpow_arith_mean_le_arith_mean_rpow univ p (fun m => c m g)
          (fun m _ => hp.1 m) hp.2 (fun m _ => hc m g) hζ) (Real.rpow_nonneg (hv g) _)
    _ = ∑ m, p m * (v g ^ (1 - ζ) * c m g ^ ζ) := by
        rw [mul_sum]
        exact sum_congr rfl fun m _ => by ring

/-- **for `ζ ≤ 1` the count of the averaged chances is at least the average of the counts.**

* `hζ`, `h1`, `hv`, `hp`, `hc`: `0 < ζ`; `ζ ≤ 1`; `∀ (g : G), 0 ≤ v g`; `IsLaw p`; `∀ (m : M) (g :
  G), 0 ≤ c m g`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count (implicit), with `hζ`: positive; `h1`: at most 1
* `v`: the volume of each goal (implicit), with `hv`: not negative
* `p`: the probability of each model (implicit), with `hp`: a law
* `c`: the chance of each goal in each model (implicit), with `hc`: not negative

The result is the inequality. -/
theorem le_chanceCount_mean {ζ : ℝ} (hζ : 0 < ζ) (h1 : ζ ≤ 1) {v : G → ℝ} (hv : ∀ g, 0 ≤ v g)
    {p : M → ℝ} (hp : IsLaw p) {c : M → G → ℝ} (hc : ∀ m g, 0 ≤ c m g) :
    ∑ m, p m * chanceCount ζ v (c m) ≤ chanceCount ζ v (fun g => ∑ m, p m * c m g) := by
  unfold chanceCount
  simp only [mul_add, mul_one, sum_add_distrib, hp.2, mul_sum]
  rw [sum_comm]
  refine add_le_add_right (sum_le_sum fun g _ => ?_) 1
  have h := Real.rpow_arith_mean_le_arith_mean_rpow univ p (fun m => c m g ^ ζ)
    (fun m _ => hp.1 m) hp.2 (fun m _ => Real.rpow_nonneg (hc m g) _) ((one_le_div hζ).2 h1)
  have e : ∀ m, (c m g ^ ζ) ^ (1 / ζ) = c m g := fun m => by
    rw [← Real.rpow_mul (hc m g), mul_one_div_cancel hζ.ne', Real.rpow_one]
  simp only [e] at h
  have s0 : 0 ≤ ∑ m, p m * c m g ^ ζ :=
    sum_nonneg fun m _ => mul_nonneg (hp.1 m) (Real.rpow_nonneg (hc m g) _)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg s0 _) h hζ.le
  rw [← Real.rpow_mul s0, one_div_mul_cancel hζ.ne', Real.rpow_one] at h2
  calc ∑ m, p m * (v g ^ (1 - ζ) * c m g ^ ζ) = v g ^ (1 - ζ) * ∑ m, p m * c m g ^ ζ := by
        rw [mul_sum]
        exact sum_congr rfl fun m _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (hv g) _)

/-- **chances first, `ζ ≥ 1`: the count before an observation is at most the mean of the counts
after it.**

* `hζ`, `hv`, `hp`, `hl`, `hc`: `1 ≤ ζ`; `∀ (g : G), 0 ≤ v g`; `IsLaw p`; `∀ (m : M), IsLaw (l m)`;
  `∀ (m : M) (g : G), 0 ≤ c m g`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `O`: the possible observations (implicit)
* `[Fintype O]`: finitely many observations
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count (implicit), with `hζ`: at least 1
* `v`: the volume of each goal (implicit), with `hv`: not negative
* `p`: the probability of each model (implicit), with `hp`: a law
* `l`: the probability of each observation in each model (implicit), with `hl`: a law in each model
* `c`: the chance of each goal in each model (implicit), with `hc`: not negative

The result is the inequality. -/
theorem count_before_le [Fintype O] {ζ : ℝ} (hζ : 1 ≤ ζ) {v : G → ℝ} (hv : ∀ g, 0 ≤ v g)
    {p : M → ℝ} (hp : IsLaw p) {l : M → O → ℝ} (hl : ∀ m, IsLaw (l m)) {c : M → G → ℝ}
    (hc : ∀ m g, 0 ≤ c m g) :
    chanceCount ζ v (fun g => ∑ m, p m * c m g) ≤
      ∑ o, seenChance p l o * chanceCount ζ v (fun g => ∑ m, beliefAfter p l o m * c m g) := by
  have h := chanceCount_mean_le hζ hv (seenChance_law hp hl)
    (c := fun o g => ∑ m, beliefAfter p l o m * c m g) fun o g => sum_nonneg fun m _ =>
      mul_nonneg (div_nonneg (mul_nonneg (hp.1 m) ((hl m).1 o))
        (sum_nonneg fun k _ => mul_nonneg (hp.1 k) ((hl k).1 o))) (hc m g)
  simp only [sum_after hp hl] at h
  exact h

/-- **chances first, `ζ ≤ 1`: the count before an observation is at least the mean of the counts
after it.**

* `hζ`, `h1`, `hv`, `hp`, `hl`, `hc`: `0 < ζ`; `ζ ≤ 1`; `∀ (g : G), 0 ≤ v g`; `IsLaw p`; `∀ (m : M),
  IsLaw (l m)`; `∀ (m : M) (g : G), 0 ≤ c m g`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `O`: the possible observations (implicit)
* `[Fintype O]`: finitely many observations
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count (implicit), with `hζ`: positive; `h1`: at most 1
* `v`: the volume of each goal (implicit), with `hv`: not negative
* `p`: the probability of each model (implicit), with `hp`: a law
* `l`: the probability of each observation in each model (implicit), with `hl`: a law in each model
* `c`: the chance of each goal in each model (implicit), with `hc`: not negative

The result is the inequality. -/
theorem count_after_le [Fintype O] {ζ : ℝ} (hζ : 0 < ζ) (h1 : ζ ≤ 1) {v : G → ℝ}
    (hv : ∀ g, 0 ≤ v g) {p : M → ℝ} (hp : IsLaw p) {l : M → O → ℝ} (hl : ∀ m, IsLaw (l m))
    {c : M → G → ℝ} (hc : ∀ m g, 0 ≤ c m g) :
    ∑ o, seenChance p l o * chanceCount ζ v (fun g => ∑ m, beliefAfter p l o m * c m g) ≤
      chanceCount ζ v (fun g => ∑ m, p m * c m g) := by
  have h := le_chanceCount_mean hζ h1 hv (seenChance_law hp hl)
    (c := fun o g => ∑ m, beliefAfter p l o m * c m g) fun o g => sum_nonneg fun m _ =>
      mul_nonneg (div_nonneg (mul_nonneg (hp.1 m) ((hl m).1 o))
        (sum_nonneg fun k _ => mul_nonneg (hp.1 k) ((hl k).1 o))) (hc m g)
  simp only [sum_after hp hl] at h
  exact h

/-! ### How much not to know the model can change -/

/-- for an exponent of at least 1 the sum of powers is at most the power of the sum.

* `hf`, `ht`: `∀ (i : ι), 0 ≤ f i`; `1 ≤ t`
* `ι`: the places (implicit)
* `[Fintype ι]`: finitely many places
* `f`: the numbers (implicit), with `hf`: not negative
* `t`: the exponent (implicit), with `ht`: at least 1

The result is the inequality. -/
theorem sum_rpow_le_sum {ι : Type} [Fintype ι] {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {t : ℝ}
    (ht : 1 ≤ t) : ∑ i, f i ^ t ≤ (∑ i, f i) ^ t := by
  have hs : 0 ≤ ∑ i, f i := sum_nonneg fun i _ => hf i
  have t0 : t ≠ 0 := (one_pos.trans_le ht).ne'
  have sp : ∀ x : ℝ, 0 ≤ x → x ^ t = x * x ^ (t - 1) := by
    intro x hx
    rcases hx.eq_or_lt with h | h
    · rw [← h, Real.zero_rpow t0, zero_mul]
    · nth_rewrite 2 [← Real.rpow_one x]
      rw [← Real.rpow_add h]
      congr 1
      ring
  rw [sp _ hs, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sp _ (hf i)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hf i)
    (single_le_sum (fun k _ => hf k) (mem_univ i)) (by linarith)) (hf i)

/-- **for `ζ ≥ 1` the count of the averaged chances is at least the sum of the counts, each
multiplied by `p(m)^ζ`.**

* `hζ`, `hv`, `hp`, `hc`: `1 ≤ ζ`; `∀ (g : G), 0 ≤ v g`; `IsLaw p`; `∀ (m : M) (g : G), 0 ≤ c m g`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count (implicit), with `hζ`: at least 1
* `v`: the volume of each goal (implicit), with `hv`: not negative
* `p`: the probability of each model (implicit), with `hp`: a law
* `c`: the chance of each goal in each model (implicit), with `hc`: not negative

The result is the inequality. -/
theorem chanceCount_mean_ge {ζ : ℝ} (hζ : 1 ≤ ζ) {v : G → ℝ} (hv : ∀ g, 0 ≤ v g) {p : M → ℝ}
    (hp : IsLaw p) {c : M → G → ℝ} (hc : ∀ m g, 0 ≤ c m g) :
    ∑ m, p m ^ ζ * chanceCount ζ v (c m) ≤ chanceCount ζ v (fun g => ∑ m, p m * c m g) := by
  unfold chanceCount
  simp only [mul_add, mul_one, sum_add_distrib, mul_sum]
  rw [sum_comm]
  refine add_le_add ?_ (sum_le_sum fun g _ => ?_)
  · have := sum_rpow_le_sum hp.1 hζ
    rwa [hp.2, Real.one_rpow] at this
  · have := sum_rpow_le_sum (fun m => mul_nonneg (hp.1 m) (hc m g)) hζ
    calc ∑ m, p m ^ ζ * (v g ^ (1 - ζ) * c m g ^ ζ) =
          v g ^ (1 - ζ) * ∑ m, (p m * c m g) ^ ζ := by
          rw [mul_sum]
          exact sum_congr rfl fun m _ => by rw [Real.mul_rpow (hp.1 m) (hc m g)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (Real.rpow_nonneg (hv g) _)

/-- **how far apart**: for `ζ ≥ 1` and `k` models with even chances the power of one person from the
averaged chances is at most `(1/ζ) log₂` of the mean count, and at most `(1 − 1/ζ) log₂ k` bits
less.

* `hζ`, `hv`, `hc`: `1 ≤ ζ`; `∀ (g : G), 0 < v g`; `∀ (m : M) (g : G), 0 ≤ c m g`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `[Nonempty M]`: there is a model
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count (implicit), with `hζ`: at least 1
* `v`: the volume of each goal (implicit), with `hv`: positive
* `c`: the chance of each goal in each model (implicit), with `hc`: not negative

The result: the two inequalities. -/
theorem even_models_bits [Nonempty M] {ζ : ℝ} (hζ : 1 ≤ ζ) {v : G → ℝ} (hv : ∀ g, 0 < v g)
    {c : M → G → ℝ} (hc : ∀ m g, 0 ≤ c m g) :
    levelI ζ (∑ m, 1 / (Fintype.card M : ℝ) * chanceCount ζ v (c m)) -
        (1 - 1 / ζ) * Real.logb 2 (Fintype.card M) ≤
      levelI ζ (chanceCount ζ v fun g => ∑ m, 1 / (Fintype.card M : ℝ) * c m g) ∧
    levelI ζ (chanceCount ζ v fun g => ∑ m, 1 / (Fintype.card M : ℝ) * c m g) ≤
      levelI ζ (∑ m, 1 / (Fintype.card M : ℝ) * chanceCount ζ v (c m)) := by
  have k0 : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have ζ0 : 0 < ζ := one_pos.trans_le hζ
  have hp : IsLaw (fun _ : M => 1 / (Fintype.card M : ℝ)) := by
    refine ⟨fun _ => by positivity, ?_⟩
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  have A := chanceCount_mean_ge hζ (fun g => (hv g).le) hp hc
  have B := chanceCount_mean_le hζ (fun g => (hv g).le) hp hc
  obtain ⟨m₀⟩ := ‹Nonempty M›
  have S0 : 0 < ∑ m, 1 / (Fintype.card M : ℝ) * chanceCount ζ v (c m) :=
    sum_pos (fun m _ => mul_pos (by positivity) (chanceCount_pos hv (hc m))) ⟨m₀, mem_univ _⟩
  have V0 : 0 < chanceCount ζ v fun g => ∑ m, 1 / (Fintype.card M : ℝ) * c m g :=
    chanceCount_pos hv fun g => sum_nonneg fun m _ => mul_nonneg (by positivity) (hc m g)
  constructor
  · have e : ∑ m, (1 / (Fintype.card M : ℝ)) ^ ζ * chanceCount ζ v (c m) =
        (Fintype.card M : ℝ) ^ (-(ζ - 1)) *
          ∑ m, 1 / (Fintype.card M : ℝ) * chanceCount ζ v (c m) := by
      rw [mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [← mul_assoc]
      congr 1
      rw [one_div, Real.inv_rpow k0.le, ← Real.rpow_neg k0.le, ← Real.rpow_neg_one,
        ← Real.rpow_add k0]
      congr 1
      ring
    rw [e] at A
    have h := Real.logb_le_logb_of_le one_lt_two (mul_pos (Real.rpow_pos_of_pos k0 _) S0) A
    rw [Real.logb_mul (Real.rpow_pos_of_pos k0 _).ne' S0.ne', Real.logb_rpow_eq_mul_logb_of_pos k0]
      at h
    unfold levelI
    have h3 := mul_le_mul_of_nonneg_left h (one_div_pos.2 ζ0).le
    refine le_trans (le_of_eq ?_) h3
    field_simp
    ring
  · unfold levelI
    exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two V0 B)
      (one_div_pos.2 ζ0).le

/-! ### Each model with a goal of its own -/

/-- **in each of `k` models another goal is sure**: the count is 2 in each model, and `1 + k^(1 −
ζ)` for the averaged chances.

* `hk`, `hζ`: `0 < k`; `ζ ≠ 0`
* `k`: the number of models (implicit), with `hk`: positive
* `ζ`: the exponent of the count (implicit), with `hζ`: not 0

The result: the two equations. -/
theorem own_goals {k : ℕ} (hk : 0 < k) {ζ : ℝ} (hζ : ζ ≠ 0) :
    (∀ m : Fin k, chanceCount ζ (fun _ => 1) (fun g : Fin k => if g = m then 1 else 0) = 2) ∧
    chanceCount ζ (fun _ => 1)
        (fun g : Fin k => ∑ m : Fin k, 1 / (k : ℝ) * if g = m then 1 else 0) =
      1 + (k : ℝ) ^ (1 - ζ) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · intro m
    unfold chanceCount
    have e : ∀ g : Fin k, (1 : ℝ) ^ (1 - ζ) * (if g = m then (1 : ℝ) else 0) ^ ζ =
        if g = m then 1 else 0 := by
      intro g
      split_ifs <;> simp [Real.zero_rpow hζ]
    rw [sum_congr rfl fun g _ => e g, sum_ite_eq']
    norm_num
  · unfold chanceCount
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, Real.one_rpow, one_mul,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    rw [one_div, Real.inv_rpow k0.le, ← Real.rpow_neg k0.le]
    nth_rewrite 1 [← Real.rpow_one (k : ℝ)]
    rw [← Real.rpow_add k0]
    congr 1

/-- **for `ζ > 1` the power from the averaged chances goes to 0 with the number of models**, if in
each of them another goal is sure.

* `hζ`: `1 < ζ`
* `ζ`: the exponent of the count (implicit), with `hζ`: above 1

The result is the limit. -/
theorem own_goals_vanish {ζ : ℝ} (hζ : 1 < ζ) :
    Filter.Tendsto (fun k : ℕ => levelI ζ (1 + (k : ℝ) ^ (1 - ζ))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ (1 - ζ)) Filter.atTop (nhds 0) := by
    have := (tendsto_rpow_neg_atTop (sub_pos.2 hζ)).comp tendsto_natCast_atTop_atTop
    refine this.congr fun k => ?_
    simp only [Function.comp_apply, neg_sub]
  have h2 : Filter.Tendsto (fun k : ℕ => 1 + (k : ℝ) ^ (1 - ζ)) Filter.atTop (nhds 1) := by
    simpa using h1.const_add 1
  have h3 := ((Real.continuousAt_logb (b := 2) one_ne_zero).tendsto.comp h2).const_mul (1 / ζ)
  rw [Real.logb_one, mul_zero] at h3
  exact h3

/-- **for `ζ < 1` the power from the averaged chances grows without bound with the number of
models**, if in each of them another goal is sure.

* `h0`, `hζ`: `0 < ζ`; `ζ < 1`
* `ζ`: the exponent of the count (implicit), with `h0`: positive; `hζ`: below 1

The result is the limit. -/
theorem own_goals_grow {ζ : ℝ} (h0 : 0 < ζ) (hζ : ζ < 1) :
    Filter.Tendsto (fun k : ℕ => levelI ζ (1 + (k : ℝ) ^ (1 - ζ))) Filter.atTop Filter.atTop := by
  have h1 : Filter.Tendsto (fun k : ℕ => 1 + (k : ℝ) ^ (1 - ζ)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ 1
      ((tendsto_rpow_atTop (sub_pos.2 hζ)).comp tendsto_natCast_atTop_atTop)
  exact ((Real.tendsto_logb_atTop one_lt_two).comp h1).const_mul_atTop (one_div_pos.2 h0)

/-! ### Over time -/

variable {S : Type} [Fintype S]

/-- **the rule of the main theorem for long-term power**, for finitely many situations and a
discount that depends only on the situation: `2^(−η L(s)) = κ (1 − a(s)) 2^(−η P(s)) + a(s) ∑ T(s,
s') 2^(−η L(s'))`.

* `S`: the situations (implicit)
* `[Fintype S]`: finitely many situations
* `η`: the exponent of long-term power
* `κ`: the unit of time
* `a`: the discount of the wait in each situation
* `T`: the probability of the next situation
* `P`: everybody's power in each situation
* `L`: long-term power in each situation

The result is a proposition. -/
def TimeRule (η κ : ℝ) (a : S → ℝ) (T : S → S → ℝ) (P L : S → ℝ) : Prop :=
  ∀ s, lowOf η (L s) = κ * (1 - a s) * lowOf η (P s) + a s * ∑ s', T s s' * lowOf η (L s')

/-- **long-term power on beliefs.** Let long-term power obey the rule of the main theorem in each
model. Then its mean of the order `η` over the models obeys the same rule, with the belief as a part
of the situation: the present power is `modelsLast η`, and after the next situation the belief is
the one after this observation.

* `hη`, `hT`, `h`, `hp`: `η ≠ 0`; `∀ (m : M) (s : S), IsLaw (T m s)`; the rule in each model; `IsLaw
  p`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `S`: the situations (implicit)
* `[Fintype S]`: finitely many situations
* `η`: the exponent of long-term power (implicit), with `hη`: not 0
* `κ`: the unit of time
* `ξ`: the exponent over the persons
* `a`: the discount of the wait in each situation, the same in all models
* `T`: the probability of the next situation in each model (implicit), with `hT`: a law
* `w`: the number of humans of each person
* `I`: the power of each person in each model and situation
* `L`: long-term power in each model and situation, with `h`: it obeys the rule in each model
* `p`: the probability of each model (implicit), with `hp`: a law
* `s`: the situation

The result is the equation. -/
theorem beliefs_timeRule {η : ℝ} (hη : η ≠ 0) (κ ξ : ℝ) (a : S → ℝ) {T : M → S → S → ℝ}
    (hT : ∀ m s, IsLaw (T m s)) (w : H → ℝ) (I : M → S → H → ℝ) (L : M → S → ℝ)
    (h : ∀ m, TimeRule η κ a (T m) (fun s => levelP ξ w (I m s)) (L m)) {p : M → ℝ}
    (hp : IsLaw p) (s : S) :
    lowOf η (levelP η p fun m => L m s) =
      κ * (1 - a s) * lowOf η (modelsLast η ξ w M p fun m => I m s) +
        a s * ∑ s', seenChance p (fun m => T m s) s' *
          lowOf η (levelP η (beliefAfter p (fun m => T m s) s') fun m => L m s') := by
  have one : ∀ {q : M → ℝ}, IsLaw q → 0 < ∑ m, q m := fun hq => by rw [hq.2]; exact one_pos
  rw [lowOf_levelP hη hp.1 (one hp), lowOf_modelsLast hη ξ w hp,
    sum_congr rfl fun m _ => by rw [h m s]]
  simp only [mul_add, sum_add_distrib]
  congr 1
  · rw [mul_sum]
    exact sum_congr rfl fun m _ => by ring
  · have e : ∀ s', seenChance p (fun m => T m s) s' *
        lowOf η (levelP η (beliefAfter p (fun m => T m s) s') fun m => L m s') =
        ∑ m, p m * T m s s' * lowOf η (L m s') := by
      intro s'
      by_cases h0 : seenChance p (fun m => T m s) s' = 0
      · rw [← seen_mul_after hp.1 (fun m k => (hT m s).1 k), h0, zero_mul, zero_mul]
      · have hq := beliefAfter_law hp.1 (fun m k => (hT m s).1 k) h0
        rw [lowOf_levelP hη hq.1 (one hq), seen_mul_after hp.1 (fun m k => (hT m s).1 k)]
    rw [sum_congr rfl fun s' _ => e s', sum_comm, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    simp only [mul_sum]
    exact sum_congr rfl fun s' _ => by ring

end Uncertain

end SafeAgents

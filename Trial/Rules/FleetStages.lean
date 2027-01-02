import Trial.Rules.RoughApart

/-!
# Staged risky trials

A risky action does harm with the same unknown chance `h` in every trial.  The trials are numbered
`0, 1, ...` in their order, and trial `j` is made only if the results of at least `j / ρ` earlier
trials are known and none of those was a harm.  Then the mean number of harms is at most `ρ`, for
every `h ∈ [0, 1]` and every number `N` of trials.  Without the order all `N` trials are made and the
mean is `N h`.

The proof uses the product law of the `N` Boolean outcomes (`harmWeight`, `drawMean`).  For one
trial `j` the known earlier results are a set `known j` of at least `j / ρ` trials, and the decision
to make trial `j` does not read the outcome of trial `j` itself (`hnopeek`).  The chance that trial
`j` is made and harms is at most `h (1 - h) ^ (known j).card`, and the sum over `j` is bounded by
the geometric series `h / (1 - (1 - h) ^ (1 / ρ)) ≤ ρ`.
-/

namespace SafeAgents.FleetStages

open Finset
open SafeAgents.Constrained
open scoped BigOperators

/-! ### The product law of the trials -/

/-- **The chance weight of one trial.**  The first argument is the index of the trial, which does
not affect the chance; `true` is a harm and `false` is none.

* `N`: the number of trials
* `h`: the chance of harm in each trial
* the first argument: the index of the trial
* `b`: whether this trial does harm

The result is `h` for `true` and `1 - h` for `false`. -/
noncomputable def harmWeight {N : ℕ} (h : ℝ) : Fin N → Bool → ℝ :=
  fun _ b => if b then h else 1 - h

/-- **The harm weights form the product law of the trials.**  Each trial has the harm chance `h`,
provided `0 ≤ h ≤ 1`.

* `N`: the number of trials
* `h`: the chance of harm in each trial
* `hh0`: `0 ≤ h`
* `hh1`: `h ≤ 1`

The result says that `harmWeight h` is a law on the full Boolean product. -/
theorem harmWeight_mem {N : ℕ} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    harmWeight h ∈ lawsOf (fun _ : Fin N => (Finset.univ : Finset Bool)) := by
  intro j
  refine ⟨fun b => ?_, fun b hb => ?_, ?_⟩
  · cases b <;> simp [harmWeight] <;> linarith
  · exact absurd (Finset.mem_toList.2 (Finset.mem_univ b)) hb
  · rw [Finset.sum_map_toList]
    simp [harmWeight]

/-- **The mean over a finite sum of coordinates or trials.**  `drawMean` is linear in the number
whose mean is taken.

* `J`: the trial indices
* `[Fintype J]`, `[DecidableEq J]`: finitely many indices; equality is decided
* `Ξ`: the outcomes of one index
* `t`: the possible outcomes at each index
* `w`: the chance of each outcome
* `s`: the finite set whose terms are added
* `F`: the number for each term and each draw

The result is that the mean of the sum is the sum of the means. -/
theorem drawMean_finset_sum' {J Ξ : Type} [Fintype J] [DecidableEq J]
    {t : J → Finset Ξ} {w : J → Ξ → ℝ} (s : Finset J) (F : J → (J → Ξ) → ℝ) :
    drawMean t w (fun θ => ∑ j ∈ s, F j θ) = ∑ j ∈ s, drawMean t w (F j) := by
  unfold drawMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- **The mean of a product of coordinate functions factorises.**  This is the finite-product Fubini
identity used for the product law of the trials.

* `J`: the trial indices
* `[Fintype J]`, `[DecidableEq J]`: finitely many indices; equality is decided
* `Ξ`: the outcomes of one index
* `t`: the possible outcomes at each index
* `w`: the chance of each outcome
* `g`: the coordinate function

The result is `∏ j, ∑ x ∈ t j, w j x * g j x`. -/
theorem drawMean_prod' {J Ξ : Type} [Fintype J] [DecidableEq J]
    (t : J → Finset Ξ) (w : J → Ξ → ℝ) (g : J → Ξ → ℝ) :
    drawMean t w (fun θ => ∏ j, g j (θ j)) =
      ∏ j, ∑ x ∈ t j, w j x * g j x := by
  unfold drawMean joint
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro θ _
  rw [Finset.prod_mul_distrib]

/-- **A product over a subset of coordinates.**  Coordinates outside the subset contribute their
total mass, which is one.

* `J`: the trial indices
* `[Fintype J]`, `[DecidableEq J]`: finitely many indices; equality is decided
* `Ξ`: the outcomes of one index
* `t`: the possible outcomes at each index
* `w`: the chance of each outcome
* `hw`: `w` is a law on `t`
* `s`: the subset of coordinates in the product
* `g`: the coordinate function

The result is `∏ j ∈ s, ∑ x ∈ t j, w j x * g j x`. -/
theorem drawMean_prod_subset' {J Ξ : Type} [Fintype J] [DecidableEq J]
    {t : J → Finset Ξ} {w : J → Ξ → ℝ} (hw : w ∈ lawsOf t) (s : Finset J)
    (g : J → Ξ → ℝ) :
    drawMean t w (fun θ => ∏ j ∈ s, g j (θ j)) =
      ∏ j ∈ s, ∑ x ∈ t j, w j x * g j x := by
  let g' : J → Ξ → ℝ := fun j x => if j ∈ s then g j x else 1
  have hleft : (fun θ : J → Ξ => ∏ j, g' j (θ j)) =
      (fun θ : J → Ξ => ∏ j ∈ s, g j (θ j)) := by
    funext θ
    symm
    apply Finset.prod_subset_one_on_sdiff (Finset.subset_univ s)
    · intro j hj
      have hjs : j ∉ s := (Finset.mem_sdiff.1 hj).2
      simp [g', hjs]
    · intro j hj
      simp [g', hj]
  rw [← hleft, drawMean_prod']
  symm
  apply Finset.prod_subset_one_on_sdiff (Finset.subset_univ s)
  · intro j hj
    have hjs : j ∉ s := (Finset.mem_sdiff.1 hj).2
    simp only [g', ite_eq_right hjs, mul_one]
    exact lawsOf_sum hw j
  · intro j hj
    simp [g', hj]

/-! ### One trial -/

/-- **The chance that one trial is made and harms.**  `made` says whether the trial is made;
`known` is the set of earlier trials whose results are known before it.  If `made` implies that
none of `known` was a harm, and `made` does not read the outcome of this trial, then the chance is
at most `h (1 - h) ^ known.card`.

* `N`: the number of trials
* `h`: the chance of harm in each trial
* `hh0`: `0 ≤ h`
* `hh1`: `h ≤ 1`
* `known`: the earlier trials whose results are known before trial `j`
* `j`: the trial whose harm is counted
* `made`: the decision whether trial `j` is made, as a function of all outcomes
* `hlegal`: whenever trial `j` is made, every trial in `known` has no harm
* `hnopeek`: the decision whether trial `j` is made does not depend on its own outcome

The result is the stated upper bound on the mean of the indicator of "made and harm". -/
theorem trial_harm_le {N : ℕ} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    {known : Finset (Fin N)} {j : Fin N} {made : (Fin N → Bool) → Bool}
    (hlegal : ∀ θ, made θ = true → ∀ i ∈ known, θ i = false)
    (hnopeek : ∀ θ, made (Function.update θ j true) = made θ) :
    drawMean (fun _ : Fin N => (Finset.univ : Finset Bool)) (harmWeight h)
        (fun θ => if made θ = true ∧ θ j = true then (1 : ℝ) else 0) ≤
      h * (1 - h) ^ known.card := by
  have hW := harmWeight_mem (N := N) hh0 hh1
  rw [drawMean_split hW j, Fintype.sum_bool]
  have hfalse : drawMean (fun _ : Fin N => (Finset.univ : Finset Bool)) (harmWeight h)
      (fun θ => if made (Function.update θ j false) = true ∧
          (Function.update θ j false) j = true then (1 : ℝ) else 0) = 0 := by
    have hzero : (fun θ : Fin N → Bool =>
        if made (Function.update θ j false) = true ∧
          (Function.update θ j false) j = true then (1 : ℝ) else 0) = fun _ => 0 := by
      funext θ
      simp
    rw [hzero, drawMean_const hW]
  have hstep : drawMean (fun _ : Fin N => (Finset.univ : Finset Bool)) (harmWeight h)
      (fun θ => if made (Function.update θ j true) = true ∧
          (Function.update θ j true) j = true then (1 : ℝ) else 0) =
      drawMean (fun _ : Fin N => (Finset.univ : Finset Bool)) (harmWeight h)
        (fun θ => if made θ = true then (1 : ℝ) else 0) := by
    refine drawMean_congr fun θ _ => ?_
    simp [hnopeek θ]
  rw [show harmWeight h j true = h by rfl, show harmWeight h j false = 1 - h by rfl,
    hstep, hfalse]
  simp only [mul_zero, add_zero]
  have hmono : drawMean (fun _ : Fin N => (Finset.univ : Finset Bool)) (harmWeight h)
      (fun θ => if made θ = true then (1 : ℝ) else 0) ≤
      drawMean (fun _ : Fin N => (Finset.univ : Finset Bool)) (harmWeight h)
        (fun θ => ∏ i ∈ known, (if θ i then (0 : ℝ) else 1)) := by
    refine drawMean_mono hW fun θ _ => ?_
    split_ifs with hm
    · rw [Finset.prod_eq_one]
      intro i hi
      simp [hlegal θ hm i hi]
    · exact Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
  refine (mul_le_mul_of_nonneg_left hmono hh0).trans ?_
  rw [drawMean_prod_subset' hW known (fun _ b => if b then (0 : ℝ) else 1)]
  have hcoord : ∀ i : Fin N,
      ∑ x ∈ (Finset.univ : Finset Bool), harmWeight h i x * (if x then (0 : ℝ) else 1) =
        1 - h := by
    intro i
    rw [Fintype.sum_bool]
    simp [harmWeight]
  simp only [hcoord, Finset.prod_const]
  exact le_rfl

/-! ### The bound over all trials -/

/-- **A power with a smaller or equal exponent is larger.**  For a base in `[0, 1]`, an integer
power `x ^ m` is at most the real power `x ^ y` when `y ≤ m`.

* `x`: the base
* `hx0`: `0 ≤ x`
* `hx1`: `x ≤ 1`
* `m`: the integer exponent
* `y`: the real exponent
* `hy0`: `0 ≤ y`
* `hym`: `y ≤ m`

The result is `x ^ m ≤ x ^ y`. -/
theorem pow_le_rpow_of_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {m : ℕ} {y : ℝ}
    (hy0 : 0 ≤ y) (hym : y ≤ ((m : ℕ) : ℝ)) : x ^ m ≤ x ^ y := by
  rw [← Real.rpow_natCast x m]
  rcases hx0.eq_or_lt with rfl | hxpos
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hy : y = 0 := le_antisymm (by simpa using hym) hy0
      rw [hy, Real.rpow_zero]
      exact Real.rpow_le_one le_rfl (by norm_num) (le_refl 0)
    · have hmR : ((m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      rcases hy0.eq_or_lt with hy | hypos
      · rw [← hy, Real.rpow_zero, Real.zero_rpow hmR]
        norm_num
      · rw [Real.zero_rpow hypos.ne', Real.zero_rpow hmR]
  · exact Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hym

/-- **The geometric sum is at most `ρ`.**  If each trial has harm chance `h ∈ [0, 1]` and
`ρ ≥ 1`, then `h ∑_{j < N} (1 - h) ^ (j / ρ) ≤ ρ`.

* `N`: the number of trials
* `h`: the chance of harm in each trial
* `ρ`: the stage parameter
* `hh0`: `0 ≤ h`
* `hh1`: `h ≤ 1`
* `hrho`: `1 ≤ ρ`

The result is the stated geometric bound. -/
theorem geometric_staged_le {N : ℕ} {h ρ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hrho : 1 ≤ ρ) :
    h * ∑ j : Fin N, (1 - h) ^ (((j : ℕ) : ℝ) / ρ) ≤ ρ := by
  rcases hh0.eq_or_lt with rfl | hpos
  · simp only [zero_mul]
    linarith
  · have hρpos : 0 < ρ := by linarith
    have hbase0 : 0 ≤ 1 - h := by linarith
    have hbaselt : 1 - h < 1 := by linarith
    let r : ℝ := (1 - h) ^ (1 / ρ)
    have hr0 : 0 ≤ r := Real.rpow_nonneg hbase0 _
    have hr1 : r < 1 := Real.rpow_lt_one hbase0 hbaselt (by positivity)
    have hsum : ∑ j : Fin N, (1 - h) ^ (((j : ℕ) : ℝ) / ρ) = ∑ j ∈ Finset.range N, r ^ j := by
      have hpow : ∀ j : ℕ, (1 - h) ^ (((j : ℕ) : ℝ) / ρ) = r ^ j := by
        intro j
        have hj : ((j : ℕ) : ℝ) / ρ = (1 / ρ) * (j : ℝ) := by ring
        rw [hj, Real.rpow_mul_natCast hbase0 (1 / ρ) j]
      calc
        ∑ j : Fin N, (1 - h) ^ (((j : ℕ) : ℝ) / ρ) = ∑ j : Fin N, r ^ (j : ℕ) := by
          exact Finset.sum_congr rfl fun j _ => hpow j
        _ = ∑ j ∈ Finset.range N, r ^ j := by
          rw [Fin.sum_univ_eq_sum_range (fun j => r ^ j) N]
    have hgeom : ∑ j ∈ Finset.range N, r ^ j ≤ (1 - r)⁻¹ := by
      have hsummable : Summable fun j : ℕ => r ^ j :=
        summable_geometric_of_lt_one hr0 hr1
      have hle := hsummable.sum_le_tsum (Finset.range N)
        (fun j _ => pow_nonneg hr0 j)
      rwa [tsum_geometric_of_lt_one hr0 hr1] at hle
    have hr_amgm : r ≤ 1 - h / ρ := by
      have hw1 : 0 ≤ (1 : ℝ) / ρ := by positivity
      have hw2 : 0 ≤ 1 - (1 : ℝ) / ρ := by
        rw [sub_nonneg]
        exact (div_le_one hρpos).2 hrho
      have hw : (1 : ℝ) / ρ + (1 - 1 / ρ) = 1 := by ring
      have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hbase0
        (by norm_num : (0 : ℝ) ≤ 1) hw
      have hone : (1 : ℝ) ^ (1 - 1 / ρ) = 1 := Real.one_rpow _
      have hamp : (1 - h) ^ (1 / ρ) * (1 : ℝ) ^ (1 - 1 / ρ) ≤
          (1 / ρ) * (1 - h) + (1 - 1 / ρ) * 1 := ham
      calc
        r = (1 - h) ^ (1 / ρ) * 1 ^ (1 - 1 / ρ) := by rw [hone, mul_one]
        _ ≤ (1 / ρ) * (1 - h) + (1 - 1 / ρ) * 1 := hamp
        _ = 1 - h / ρ := by field_simp; ring
    have hden : h / ρ ≤ 1 - r := by linarith
    have hposden : 0 < h / ρ := div_pos hpos hρpos
    have h1r : 0 < 1 - r := lt_of_lt_of_le hposden hden
    have hinv : (1 - r)⁻¹ ≤ ρ / h := by
      have hmul : h ≤ ρ * (1 - r) := by
        calc
          h = h / ρ * ρ := by field_simp
          _ ≤ (1 - r) * ρ := mul_le_mul_of_nonneg_right hden hρpos.le
          _ = ρ * (1 - r) := mul_comm _ _
      rw [le_div_iff₀ hpos]
      calc
        (1 - r)⁻¹ * h ≤ (1 - r)⁻¹ * (ρ * (1 - r)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = ρ := by field_simp
    have hN : h * ∑ j : Fin N, (1 - h) ^ (((j : ℕ) : ℝ) / ρ) ≤ h * (1 - r)⁻¹ := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_left hgeom hpos.le
    refine hN.trans ?_
    calc
      h * (1 - r)⁻¹ ≤ h * (ρ / h) := mul_le_mul_of_nonneg_left hinv hpos.le
      _ = ρ := by field_simp

/-- **The mean number of harms in staged trials is at most `ρ`.**  Trial `j` is made at most when
the results of at least `j / ρ` earlier trials are known (`known j`, each earlier than `j`), none of
those was a harm (`hlegal`), and the decision to make trial `j` does not read its own outcome
(`hnopeek`).  Then the mean number of harms is at most `ρ`.

* `N`: the number of trials
* `h`: the chance of harm in each trial
* `ρ`: the stage parameter
* `hh0`: `0 ≤ h`
* `hh1`: `h ≤ 1`
* `hrho`: `1 ≤ ρ`
* `known`: the earlier trials whose results are known before each trial
* `made`: whether each trial is made, as a function of all outcomes
* `hprev`: every member of `known j` is earlier than `j`
* `hcard`: `j / ρ` is at most the number of known earlier trials
* `hlegal`: whenever trial `j` is made, none of `known j` was a harm
* `hnopeek`: the decision to make trial `j` does not read the outcome of trial `j`

The result is that the mean of `∑ j, 1_{made j and harm j}` is at most `ρ`. -/
theorem staged_mean_le {N : ℕ} {h ρ : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hrho : 1 ≤ ρ)
    {known : Fin N → Finset (Fin N)} {made : Fin N → (Fin N → Bool) → Bool}
    (hprev : ∀ j i, i ∈ known j → i < j)
    (hcard : ∀ j : Fin N, ((j : ℕ) : ℝ) / ρ ≤ ((known j).card : ℝ))
    (hlegal : ∀ j θ, made j θ = true → ∀ i ∈ known j, θ i = false)
    (hnopeek : ∀ j θ, made j (Function.update θ j true) = made j θ) :
    drawMean (fun _ : Fin N => (Finset.univ : Finset Bool)) (harmWeight h)
        (fun θ => ∑ j : Fin N, if made j θ = true ∧ θ j = true then (1 : ℝ) else 0) ≤ ρ := by
  have _ := hprev
  have hW := harmWeight_mem (N := N) hh0 hh1
  rw [drawMean_finset_sum']
  have hsum : ∑ j : Fin N, drawMean (fun _ : Fin N => (Finset.univ : Finset Bool))
      (harmWeight h)
      (fun θ => if made j θ = true ∧ θ j = true then (1 : ℝ) else 0) ≤
      ∑ j : Fin N, h * (1 - h) ^ (((j : ℕ) : ℝ) / ρ) := by
    refine Finset.sum_le_sum fun j _ => ?_
    refine (trial_harm_le hh0 hh1 (hlegal j) (hnopeek j)).trans ?_
    have hcardj := hcard j
    have hpow := pow_le_rpow_of_le (x := 1 - h) (by linarith) (by linarith)
      (m := (known j).card) (y := ((j : ℕ) : ℝ) / ρ) (by positivity) hcardj
    exact mul_le_mul_of_nonneg_left hpow hh0
  refine hsum.trans ?_
  rw [← Finset.mul_sum]
  exact geometric_staged_le hh0 hh1 hrho

/-- **Without an order the mean number of harms is `N h`.**  If every trial is made, the mean of
the number of harms is `N` times the harm chance `h`.

* `N`: the number of trials
* `h`: the chance of harm in each trial
* `hh0`: `0 ≤ h`
* `hh1`: `h ≤ 1`

The result is that the mean of `∑ j, 1_{harm j}` is `N h`. -/
theorem unordered_mean_eq {N : ℕ} {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    drawMean (fun _ : Fin N => (Finset.univ : Finset Bool)) (harmWeight h)
        (fun θ => ∑ j : Fin N, if θ j = true then (1 : ℝ) else 0) = (N : ℝ) * h := by
  have hW := harmWeight_mem (N := N) hh0 hh1
  rw [drawMean_finset_sum']
  have hcoord : ∀ j : Fin N, drawMean (fun _ : Fin N => (Finset.univ : Finset Bool))
      (harmWeight h) (fun θ => if θ j = true then (1 : ℝ) else 0) = h := by
    intro j
    rw [drawMean_split hW j, Fintype.sum_bool]
    have hfalse : drawMean (fun _ : Fin N => (Finset.univ : Finset Bool)) (harmWeight h)
        (fun θ => if (Function.update θ j false) j = true then (1 : ℝ) else 0) = 0 := by
      have hzero : (fun θ : Fin N → Bool =>
          if (Function.update θ j false) j = true then (1 : ℝ) else 0) = fun _ => 0 := by
        funext θ
        simp
      rw [hzero, drawMean_const hW]
    have htrue : drawMean (fun _ : Fin N => (Finset.univ : Finset Bool)) (harmWeight h)
        (fun θ => if (Function.update θ j true) j = true then (1 : ℝ) else 0) = 1 := by
      have hone : (fun θ : Fin N → Bool =>
          if (Function.update θ j true) j = true then (1 : ℝ) else 0) = fun _ => 1 := by
        funext θ
        simp
      rw [hone, drawMean_const hW]
    rw [show harmWeight h j true = h by rfl, show harmWeight h j false = 1 - h by rfl,
      htrue, hfalse]
    simp
  rw [Finset.sum_congr rfl fun j _ => hcoord j]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- **The price of a new action.**  If one harm counts `c ≥ 0`, the mean counted harm in staged
trials is at most `ρ c`; thus an allowance `ρ c` for the whole fleet pays for the action.

* `N`: the number of trials
* `h`: the chance of harm in each trial
* `ρ`: the stage parameter
* `c`: what one harm counts
* `hh0`: `0 ≤ h`
* `hh1`: `h ≤ 1`
* `hrho`: `1 ≤ ρ`
* `hc`: `0 ≤ c`
* `known`: the earlier trials whose results are known before each trial
* `made`: whether each trial is made
* `hprev`: every member of `known j` is earlier than `j`
* `hcard`: `j / ρ` is at most the number of known earlier trials
* `hlegal`: whenever trial `j` is made, none of `known j` was a harm
* `hnopeek`: the decision to make trial `j` does not read the outcome of trial `j`

The result is that the mean of `c` times the number of harms is at most `ρ c`. -/
theorem staged_count_le {N : ℕ} {h ρ c : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hrho : 1 ≤ ρ)
    (hc : 0 ≤ c)
    {known : Fin N → Finset (Fin N)} {made : Fin N → (Fin N → Bool) → Bool}
    (hprev : ∀ j i, i ∈ known j → i < j)
    (hcard : ∀ j : Fin N, ((j : ℕ) : ℝ) / ρ ≤ ((known j).card : ℝ))
    (hlegal : ∀ j θ, made j θ = true → ∀ i ∈ known j, θ i = false)
    (hnopeek : ∀ j θ, made j (Function.update θ j true) = made j θ) :
    drawMean (fun _ : Fin N => (Finset.univ : Finset Bool)) (harmWeight h)
        (fun θ => c * ∑ j : Fin N,
          if made j θ = true ∧ θ j = true then (1 : ℝ) else 0) ≤ ρ * c := by
  have hmean := staged_mean_le hh0 hh1 hrho hprev hcard hlegal hnopeek
  have hmul := drawMean_mul (t := fun _ : Fin N => (Finset.univ : Finset Bool))
    (w := harmWeight h) c
    (fun θ => ∑ j : Fin N, if made j θ = true ∧ θ j = true then (1 : ℝ) else 0)
  rw [hmul]
  calc
    c * drawMean (fun _ : Fin N => (Finset.univ : Finset Bool)) (harmWeight h)
        (fun θ => ∑ j : Fin N, if made j θ = true ∧ θ j = true then (1 : ℝ) else 0) ≤
        c * ρ := mul_le_mul_of_nonneg_left hmean hc
    _ = ρ * c := by ring

end SafeAgents.FleetStages

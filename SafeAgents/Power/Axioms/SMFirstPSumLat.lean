import SafeAgents.Power.Axioms.FirstPRoundSum

/-!
# The log-sum form from (P4a) at the profiles of whole goal counts

The analytic steps of the log-sum form of the level P on the SemiMarkov domain (step Y7 of
`notes/phase-a-g-semimarkov.md`, Section 6, the sum form). On this domain (P4a) speaks of the
situations of the models of the type `SemiMarkovModel` only; the models used here have one
terminal state that lies in every goal, so every capability is 1 and an individual power is
`λ ld j`, `j ≥ 1` the number of goals (a profile of whole goal counts, `LatProfile`). The Round
steps `pRound_formN` and `pRound_descent` read (P4a) at every profile; here it is read at the
profiles of whole goal counts only (`LatLimAt`):

* `pLat_formN`: the form at one size `N ≥ 3`, as `pRound_formN`, with (P4a) at `{0, …, 0}` only;
* `pLat_descentAt`: the form at the size `n + 1` gives it at a profile of size `n` at which (P4a)
  holds, as `pRound_descent`;
* `pLat_dense`: a profile in `[0, ∞)` is approached by profiles `m'` whose shift by `λ ld k` has
  whole goal counts (`pLat_approx`); (P5-SC) carries the form from the shift to `m'`, and the
  continuity of the aggregate and of the form (`pLat_nearForm`) carry it to the profile;
* `pLat_logSum`: the form on `[0, ∞)`, as `pRound_logSum`; `pLatLine_logSum`: on the whole line,
  by (P5-SC) again.
-/

namespace SafeAgents

open Set

section LatAnalytic

variable {Φ : Multiset ℝ → ℝ}

/-- **(P4a) at one profile**: an added entry `λ ld k` changes `Φ` at `m` by less than any `ε > 0`
once `λ ld k` is large.

* `Φ`: the aggregate as a function of the profile
* `lam`: the factor `λ`
* `m`: the profile

The result is that proposition. -/
def LatLimAt (Φ : Multiset ℝ → ℝ) (lam : ℝ) (m : Multiset ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ k : ℕ, 0 < k → B < lam * Real.logb 2 k →
    |Φ ((lam * Real.logb 2 k) ::ₘ m) - Φ m| < ε

/-- **a profile of whole goal counts**: every entry is `λ ld j` with a whole `j ≥ 1`.

* `lam`: the factor `λ`
* `m`: the profile

The result is that proposition. -/
def LatProfile (lam : ℝ) (m : Multiset ℝ) : Prop :=
  ∀ x ∈ m, ∃ j : ℕ, 1 ≤ j ∧ x = lam * Real.logb 2 j

/-- **The log-sum form at one size `N ≥ 3`, with (P4a) at `{0, …, 0}` only**: the proof of
`pRound_formN`, which reads (P4a) at the profile of `N − 1` zeros only.

* `Φ`: the aggregate as a function of the profile, read on the non-empty profiles in
  `[0, ∞)` (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hmono`: `Φ` is strictly increasing in one entry of a profile in `[0, ∞)`, the others kept
  ((P2a))
* `hcont`: `Φ` is continuous at every non-empty profile in `[0, ∞)`, in the sense of
  `NearProfile` ((P2a))
* `hind`: the order of two profiles of one size with a common entry does not depend on that
  entry ((P3a))
* `lam`: the factor `λ` of the shifts `λ ld k` (implicit)
* `hlam`: `0 < λ`
* `hshift`: the shift of every entry by `λ ld k` changes `Φ` by an amount that depends only on
  the size of the profile and on `k` ((P5-SC))
* `N`: the size (implicit)
* `hN`: `3 ≤ N`
* `hlim`: (P4a) at the profile of `N − 1` zeros (`LatLimAt`)

The result is the existence of `β`, `κ' > 0` and `ξ > 0` with
`Φ m = β − κ' ld ∑_{x ∈ m} 2^(−ξ x)` for every profile `m` of size `N` in `[0, ∞)`. -/
theorem pLat_formN (hQ1 : QuasiArithRepSeq)
    (hmono : ∀ (r : Multiset ℝ) (x y : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ x → x < y →
      Φ (x ::ₘ r) < Φ (y ::ₘ r))
    (hcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' → |Φ m' - Φ m| < ε)
    (hind : ∀ (r₁ r₂ : Multiset ℝ) (z z' : ℝ), Multiset.card r₁ = Multiset.card r₂ →
      (∀ x ∈ r₁, 0 ≤ x) → (∀ x ∈ r₂, 0 ≤ x) → 0 ≤ z → 0 ≤ z' →
      (Φ (z ::ₘ r₁) < Φ (z ::ₘ r₂) ↔ Φ (z' ::ₘ r₁) < Φ (z' ::ₘ r₂)))
    {lam : ℝ} (hlam : 0 < lam)
    (hshift : ∀ (m m' : Multiset ℝ) (k : ℕ), m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) →
      Multiset.card m = Multiset.card m' → 1 ≤ k →
      Φ (m.map (· + lam * Real.logb 2 k)) - Φ m = Φ (m'.map (· + lam * Real.logb 2 k)) - Φ m')
    {N : ℕ} (hN : 3 ≤ N) (hlim : LatLimAt Φ lam (Multiset.replicate (N - 1) 0)) :
    ∃ β κ' ξ : ℝ, 0 < κ' ∧ 0 < ξ ∧ ∀ m : Multiset ℝ, Multiset.card m = N →
      (∀ x ∈ m, 0 ≤ x) → Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  obtain ⟨h, hhc, hhm, hh0, hrep⟩ := pRound_sumRep hQ1 hmono hcont hind hN
  obtain ⟨α, hα⟩ := pRound_diag hcont hlam hshift (by omega : 0 < N)
  have hrpos : ∀ u : ℝ, 0 ≤ u → ∀ (j : ℕ), ∀ x ∈ Multiset.replicate j u, 0 ≤ x :=
    fun u hu j x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact hu
  have hh1 : 0 < h 1 := hh0 ▸ hhm (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one
  -- `α > 0`
  have hα0 : 0 < α := by
    have := (hrep (Multiset.replicate N 0) (Multiset.replicate N 1) (by simp) (by simp)
      (hrpos 0 le_rfl N) (hrpos 1 zero_le_one N)).2 (by
        simp only [Multiset.map_replicate, Multiset.sum_replicate, hh0, smul_zero,
          nsmul_eq_mul]
        exact mul_pos (by exact_mod_cast (show 0 < N by omega)) hh1)
    rw [hα 1 zero_le_one] at this
    linarith
  have hshiftEq : ∀ (m m' : Multiset ℝ) (k : ℕ), Multiset.card m = N → Multiset.card m' = N →
      (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) → 1 ≤ k → Φ m = Φ m' →
      Φ (m.map (· + lam * Real.logb 2 k)) = Φ (m'.map (· + lam * Real.logb 2 k)) := by
    intro m m' k hm hm' hp hp' hk e
    have hne : m ≠ 0 := fun h0 => by rw [h0] at hm; simp at hm; omega
    have := hshift m m' k hne hp hp' (hm.trans hm'.symm) hk
    linarith
  have hgen := pRound_gen hlam (by omega) hhc hhm hh0 hrep hshiftEq
  -- the bound of (P4a)
  set r0 : Multiset ℝ := Multiset.replicate (N - 1) 0 with hr0
  have hr0ne : r0 ≠ 0 := fun h0 => by
    have := congrArg Multiset.card h0
    simp only [hr0, Multiset.card_replicate, Multiset.card_zero] at this
    omega
  have hbound : ∀ z, 0 ≤ z → Φ (z ::ₘ r0) < Φ r0 + 1 := by
    intro z hz
    obtain ⟨B, hB⟩ := hlim 1 one_pos
    obtain ⟨j, hj⟩ := exists_nat_gt (max B z / lam)
    rw [div_lt_iff₀ hlam] at hj
    have hl : lam * Real.logb 2 ((2 ^ j : ℕ) : ℝ) = lam * j := by rw [firstP_logb_two_pow]
    have e := hB (2 ^ j) (pow_pos (by norm_num) j)
      (by rw [hl]; linarith [le_max_left B z])
    rw [hl] at e
    have := hmono r0 z (lam * j) (hrpos 0 le_rfl _) hz (by linarith [le_max_right B z])
    linarith [(abs_lt.1 e).2]
  -- an unbounded generator is excluded
  have hnot : ¬ ∀ C : ℝ, ∃ z, 0 ≤ z ∧ C ≤ h z := by
    intro hunb
    set u := max 0 ((Φ r0 + 1 - Φ (Multiset.replicate N 0)) / α) with hu
    have hu0 : 0 ≤ u := le_max_left _ _
    have hu1 : Φ r0 + 1 ≤ Φ (Multiset.replicate N 0) + α * u := by
      have := le_max_right 0 ((Φ r0 + 1 - Φ (Multiset.replicate N 0)) / α)
      rw [← hu, div_le_iff₀ hα0] at this
      linarith
    obtain ⟨z, hz, hzC⟩ := hunb (N * h u)
    have hcard : Multiset.card (z ::ₘ r0) = N := by simp [hr0]; omega
    have hzr : ∀ x ∈ z ::ₘ r0, 0 ≤ x := fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact hz
      · exact hrpos 0 le_rfl _ x hx
    have hge : ¬ Φ (z ::ₘ r0) < Φ (Multiset.replicate N u) := fun hl => by
      have := (hrep _ _ hcard (by simp) hzr (hrpos u hu0 N)).1 hl
      simp only [hr0, Multiset.map_cons, Multiset.map_replicate, Multiset.sum_cons,
        Multiset.sum_replicate, hh0, smul_zero, add_zero, nsmul_eq_mul] at this
      linarith
    rw [hα u hu0] at hge
    linarith [hbound z hz]
  rcases hgen with ⟨a, b, ha, hab⟩ | ⟨a, r, b, har, hab⟩
  · refine absurd (fun C => ⟨max 0 ((C - b) / a), le_max_left _ _, ?_⟩) hnot
    rw [hab _ (le_max_left _ _)]
    have h1 := le_max_right 0 ((C - b) / a)
    have h2 : a * ((C - b) / a) = C - b := by field_simp
    nlinarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos har with ⟨ha, hr⟩ | ⟨ha, hr⟩
  · refine absurd (fun C => ⟨max 0 ((C - a - b) / (a * r)), le_max_left _ _, ?_⟩) hnot
    set z := max 0 ((C - a - b) / (a * r)) with hz
    rw [hab _ (le_max_left _ _)]
    have h1 := le_max_right 0 ((C - a - b) / (a * r))
    rw [← hz, div_le_iff₀ har] at h1
    have h2 := Real.add_one_le_exp (r * z)
    nlinarith
  -- the generator `a e^(r y) − a`, `a, r < 0`
  have hb : b = -a := by
    have := hab 0 le_rfl
    rw [hh0, mul_zero, Real.exp_zero, mul_one] at this
    linarith
  set ξ : ℝ := -r / Real.log 2 with hξd
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hξ : 0 < ξ := div_pos (neg_pos.2 hr) hlog2
  have hexp : ∀ y : ℝ, (2 : ℝ) ^ (-(ξ * y)) = Real.exp (r * y) := by
    intro y
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    rw [hξd]
    field_simp
  have hsumS : ∀ m : Multiset ℝ, (∀ x ∈ m, 0 ≤ x) →
      (m.map h).sum = a * (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum
        - a * Multiset.card m := by
    intro m hm
    rw [Multiset.map_congr rfl fun y hy => by rw [hab y (hm y hy), hb, ← hexp y],
      Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.map_const',
      Multiset.sum_replicate, nsmul_eq_mul]
    ring
  set S : Multiset ℝ → ℝ := fun m => (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum with hSd
  have hSeq : ∀ m m' : Multiset ℝ, Multiset.card m = N → Multiset.card m' = N →
      (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) → S m = S m' → Φ m = Φ m' := by
    intro m m' hm hm' hp hp' e
    have h₁ := hrep m m' hm hm' hp hp'
    have h₂ := hrep m' m hm' hm hp' hp
    rw [hsumS m hp, hsumS m' hp', hm, hm'] at h₁ h₂
    simp only [hSd] at e
    rw [e] at h₁ h₂
    rcases lt_trichotomy (Φ m) (Φ m') with hl | hl | hl
    · exact absurd (h₁.1 hl) (lt_irrefl _)
    · exact hl
    · exact absurd (h₂.1 hl) (lt_irrefl _)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨Φ (Multiset.replicate N 0) + α / ξ * Real.logb 2 N, α / ξ, ξ, div_pos hα0 hξ, hξ,
    fun m hm hp => ?_⟩
  have hm0 : m ≠ 0 := fun h0 => by rw [h0] at hm; simp at hm; omega
  have hSpos : 0 < S m := firstP_sum_pos (A := univ) (fun _ _ => Real.rpow_pos_of_pos two_pos _)
    hm0 fun _ _ => mem_univ _
  have hSle : S m ≤ N := by
    have := Multiset.sum_le_card_nsmul (m.map fun x => (2 : ℝ) ^ (-(ξ * x))) 1 (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (neg_nonpos.2 (mul_nonneg hξ.le (hp x hx))))
    rw [Multiset.card_map, hm, nsmul_eq_mul, mul_one] at this
    exact this
  set t : ℝ := Real.logb 2 (N / S m) / ξ with ht
  have ht0 : 0 ≤ t := div_nonneg (Real.logb_nonneg one_lt_two
    (by rw [le_div_iff₀ hSpos, one_mul]; exact hSle)) hξ.le
  have hSt : S (Multiset.replicate N t) = S m := by
    simp only [hSd, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    rw [show ξ * t = Real.logb 2 (N / S m) by rw [ht]; field_simp, Real.rpow_neg zero_le_two,
      Real.rpow_logb two_pos (by norm_num) (div_pos hN0 hSpos)]
    field_simp
    rfl
  have e := hSeq m (Multiset.replicate N t) hm (by simp) hp (hrpos t ht0 N) hSt.symm
  rw [e, hα t ht0, ht, Real.logb_div hN0.ne' hSpos.ne']
  ring

/-- **The form passes from the size `n + 1` to one profile of size `n`** at which (P4a) holds: the
proof of `pRound_descent`, at that profile.

* `Φ`: the aggregate as a function of the profile (implicit)
* `lam`: the factor `λ` (implicit)
* `hlam`: `0 < λ`
* `β`, `κ'`, `ξ`: the constants of the form (implicit)
* `hξ`: `0 < ξ`
* `n`: the smaller size (implicit)
* `hform`: `Φ m = β − κ' ld ∑_{x ∈ m} 2^(−ξ x)` for every profile of size `n + 1` in `[0, ∞)`
* `m`: the profile (implicit)
* `hm`: `m` has the size `n`
* `hm0`: `m ≠ 0`
* `hp`: the entries of `m` are not negative
* `hlim`: (P4a) at `m` (`LatLimAt`)

The result is the same equation at `m`. -/
theorem pLat_descentAt {lam : ℝ} (hlam : 0 < lam) {β κ' ξ : ℝ} (hξ : 0 < ξ) {n : ℕ}
    (hform : ∀ m : Multiset ℝ, Multiset.card m = n + 1 → (∀ x ∈ m, 0 ≤ x) →
      Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    {m : Multiset ℝ} (hm : Multiset.card m = n) (hm0 : m ≠ 0) (hp : ∀ x ∈ m, 0 ≤ x)
    (hlim : LatLimAt Φ lam m) :
    Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  set S : ℝ := (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum with hS
  have hSpos : 0 < S := firstP_sum_pos (A := univ) (fun _ _ => Real.rpow_pos_of_pos two_pos _)
    hm0 fun _ _ => mem_univ _
  set q : ℝ := (2 : ℝ) ^ (-(ξ * lam)) with hq
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos two_pos _).le
  have hq1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (mul_pos hξ hlam))
  set a : ℕ → ℝ := fun j => Φ ((lam * j) ::ₘ m) with hadef
  have hl : ∀ j : ℕ, lam * Real.logb 2 ((2 ^ j : ℕ) : ℝ) = lam * j := fun j => by
    rw [firstP_logb_two_pow]
  -- the limit by (P4a)
  have h1 : Filter.Tendsto a Filter.atTop (nhds (Φ m)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨B, hB⟩ := hlim ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (B / lam)
    rw [div_lt_iff₀ hlam] at hJ
    refine ⟨J, fun j hj => ?_⟩
    have hjJ : (J : ℝ) ≤ j := by exact_mod_cast hj
    have := hB (2 ^ j) (pow_pos (by norm_num) j) (by rw [hl]; nlinarith)
    rw [hl] at this
    rwa [Real.dist_eq]
  -- the limit by the form at `n + 1`
  have ha : ∀ j : ℕ, a j = β - κ' * Real.logb 2 (q ^ j + S) := by
    intro j
    simp only [hadef]
    rw [hform _ (by simp [hm]) (fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact mul_nonneg hlam.le (Nat.cast_nonneg j)
      · exact hp x hx), Multiset.map_cons, Multiset.sum_cons, hq, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
    congr 4
    ring_nf
  have h2 : Filter.Tendsto a Filter.atTop (nhds (β - κ' * Real.logb 2 S)) := by
    rw [show a = fun j : ℕ => β - κ' * Real.logb 2 (q ^ j + S) from funext ha]
    have hc : Filter.Tendsto (fun j : ℕ => q ^ j + S) Filter.atTop (nhds (0 + S)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).add_const S
    rw [zero_add] at hc
    exact ((hc.logb hSpos.ne').const_mul κ').const_sub β
  exact tendsto_nhds_unique h1 h2

/-- **The sum `∑ 2^(−ξ x)` of a shifted profile**: the shift by `t` multiplies it by `2^(−ξ t)`.

* `ξ`: the exponent
* `t`: the shift
* `m`: the profile

The result is `∑_{x ∈ m} 2^(−ξ (x + t)) = 2^(−ξ t) ∑_{x ∈ m} 2^(−ξ x)`. -/
theorem pLat_sum_shift (ξ t : ℝ) (m : Multiset ℝ) :
    ((m.map (· + t)).map fun x => (2 : ℝ) ^ (-(ξ * x))).sum
      = (2 : ℝ) ^ (-(ξ * t)) * (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp]
  rw [← Real.rpow_add two_pos]
  ring_nf

/-- **The form under a shift**: the shift of every entry by `t` raises `β − κ' ld ∑ 2^(−ξ x)`
by `κ' ξ t`.

* `β`, `κ'`, `ξ`: the constants of the form (implicit)
* `t`: the shift
* `m`: the profile (implicit)
* `hm`: `m ≠ 0`

The result is that equation. -/
theorem pLat_form_shift {β κ' ξ : ℝ} (t : ℝ) {m : Multiset ℝ} (hm : m ≠ 0) :
    β - κ' * Real.logb 2 ((m.map (· + t)).map fun x => (2 : ℝ) ^ (-(ξ * x))).sum
      = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum + κ' * ξ * t := by
  have hS : 0 < (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum :=
    firstP_sum_pos (A := univ) (fun _ _ => Real.rpow_pos_of_pos two_pos _) hm
      fun _ _ => mem_univ _
  rw [pLat_sum_shift, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hS.ne',
    Real.logb_rpow two_pos (by norm_num)]
  ring

/-- Entries that differ by less than `δ` change `∑ 2^(−ξ x)` by at most the factor `2^(ξ δ)`.

* `ξ`, `δ`: the exponent and the bound (implicit)
* `hξ`: `0 < ξ`
* `xs`, `ys`: the two lists (implicit)
* `h`: `NearList δ xs ys`

The result is `∑_{y ∈ ys} 2^(−ξ y) ≤ 2^(ξ δ) ∑_{x ∈ xs} 2^(−ξ x)`. -/
theorem pLat_sum_near {ξ δ : ℝ} (hξ : 0 < ξ) {xs ys : List ℝ} (h : NearList δ xs ys) :
    (ys.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum
      ≤ (2 : ℝ) ^ (ξ * δ) * (xs.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  unfold NearList at h
  induction h with
  | nil => simp
  | @cons x y xs ys hxy _ ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, mul_add]
    refine add_le_add ?_ ih
    rw [← Real.rpow_add two_pos]
    have h2 := (abs_lt.1 hxy).2
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)

/-- **The form is continuous**: near profiles have forms within `κ' ξ δ`.

* `β`, `κ'`, `ξ`, `δ`: the constants of the form and the bound (implicit)
* `hκ'`: `0 ≤ κ'`
* `hξ`: `0 < ξ`
* `m`, `m'`: the profiles (implicit)
* `hm`: `m ≠ 0`
* `h`: `NearProfile δ m m'`

The result is that the two forms differ by at most `κ' (ξ δ)`. -/
theorem pLat_nearForm {β κ' ξ δ : ℝ} (hκ' : 0 ≤ κ') (hξ : 0 < ξ) {m m' : Multiset ℝ} (hm : m ≠ 0)
    (h : NearProfile δ m m') :
    |(β - κ' * Real.logb 2 (m'.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
      - (β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)| ≤ κ' * (ξ * δ) := by
  obtain ⟨xs, ys, rfl, rfl, hn⟩ := h
  have hn' : NearList δ ys xs := by
    unfold NearList at hn ⊢
    exact hn.flip.imp fun a b hab => by rwa [abs_sub_comm]
  have hxs : xs ≠ [] := fun h0 => hm (by rw [h0]; rfl)
  have hys : (ys : Multiset ℝ) ≠ 0 := fun h0 => by
    have h1 : ys = [] := (Multiset.coe_eq_zero ys).1 h0
    exact hxs (List.length_eq_zero_iff.1 (by rw [List.Forall₂.length_eq hn, h1]; rfl))
  have hSx := firstP_sum_pos (A := univ) (e := fun x => (2 : ℝ) ^ (-(ξ * x)))
    (fun _ _ => Real.rpow_pos_of_pos two_pos _) hm fun _ _ => mem_univ _
  have hSy := firstP_sum_pos (A := univ) (e := fun x => (2 : ℝ) ^ (-(ξ * x)))
    (fun _ _ => Real.rpow_pos_of_pos two_pos _) hys fun _ _ => mem_univ _
  simp only [Multiset.map_coe, Multiset.sum_coe] at hSx hSy ⊢
  have hr := Real.rpow_pos_of_pos two_pos (ξ * δ)
  have e₁ := (Real.logb_le_logb one_lt_two hSy (mul_pos hr hSx)).2 (pLat_sum_near hξ hn)
  have e₂ := (Real.logb_le_logb one_lt_two hSx (mul_pos hr hSy)).2 (pLat_sum_near hξ hn')
  rw [Real.logb_mul hr.ne' hSx.ne', Real.logb_rpow two_pos (by norm_num)] at e₁
  rw [Real.logb_mul hr.ne' hSy.ne', Real.logb_rpow two_pos (by norm_num)] at e₂
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left e₁ hκ', mul_le_mul_of_nonneg_left e₂ hκ']

/-- **Whole goal counts approach every entry**: for `δ > 0` there is a `k ≥ 1` such that every
`x ≥ 0` lies within `δ` below some `λ ld j − λ ld k`, `j ≥ 1`.

* `lam`, `δ`: the factor `λ` and the bound (implicit)
* `hlam`: `0 < λ`
* `hδ`: `0 < δ`

The result is the existence of such a `k`. -/
theorem pLat_approx {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ x : ℝ, 0 ≤ x → ∃ j : ℕ, 1 ≤ j ∧
      x ≤ lam * Real.logb 2 j - lam * Real.logb 2 k ∧
      lam * Real.logb 2 j - lam * Real.logb 2 k < x + δ := by
  set r : ℝ := (2 : ℝ) ^ (δ / lam) with hr
  have hr1 : 1 < r := Real.one_lt_rpow one_lt_two (div_pos hδ hlam)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (r - 1))
  have hk0 : (0 : ℝ) < k := lt_trans (div_pos one_pos (sub_pos.2 hr1)) hk
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h0 => by rw [h0, Nat.cast_zero] at hk0; linarith
  have hkr : 1 < (k : ℝ) * (r - 1) := by rwa [div_lt_iff₀ (sub_pos.2 hr1)] at hk
  refine ⟨k, hk1, fun x hx => ?_⟩
  set A : ℝ := (2 : ℝ) ^ (x / lam) with hA
  have hA1 : 1 ≤ A := Real.one_le_rpow one_le_two (div_nonneg hx hlam.le)
  have hA0 : 0 < A := by linarith
  set j : ℕ := ⌈(k : ℝ) * A⌉₊ with hj
  have hj1 : (k : ℝ) * A ≤ j := Nat.le_ceil _
  have hj2 : (j : ℝ) < k * A + 1 := Nat.ceil_lt_add_one (by positivity)
  have hkA : (k : ℝ) ≤ k * A := le_mul_of_one_le_right hk0.le hA1
  have hj0 : (0 : ℝ) < j := lt_of_lt_of_le (mul_pos hk0 hA0) hj1
  refine ⟨j, Nat.one_le_iff_ne_zero.2 fun h0 => by rw [h0, Nat.cast_zero] at hj0; linarith,
    ?_, ?_⟩
  · have e : lam * Real.logb 2 ((k : ℝ) * A) - lam * Real.logb 2 k = x := by
      rw [Real.logb_mul hk0.ne' hA0.ne', hA, Real.logb_rpow two_pos (by norm_num)]
      field_simp
      ring
    have := (Real.logb_le_logb one_lt_two (mul_pos hk0 hA0) hj0).2 hj1
    nlinarith
  · have hr0 : 0 < r := by linarith
    have e : lam * Real.logb 2 ((k : ℝ) * A * r) - lam * Real.logb 2 k = x + δ := by
      rw [Real.logb_mul (mul_pos hk0 hA0).ne' hr0.ne', Real.logb_mul hk0.ne' hA0.ne', hA, hr,
        Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num)]
      field_simp
      ring
    have hjr : (j : ℝ) < k * A * r := by
      have : (k : ℝ) * (r - 1) ≤ k * A * (r - 1) := mul_le_mul_of_nonneg_right hkA (by linarith)
      nlinarith
    have := (Real.logb_lt_logb_iff one_lt_two hj0 (by positivity)).2 hjr
    nlinarith

/-- An entry `λ ld j` with `j ≥ 1` is not negative.

* `lam`: the factor `λ` (implicit)
* `hlam`: `0 ≤ λ`
* `j`: the whole number (implicit)
* `hj`: `1 ≤ j`

The result is `0 ≤ λ ld j`. -/
theorem pLat_entry_nonneg {lam : ℝ} (hlam : 0 ≤ lam) {j : ℕ} (hj : 1 ≤ j) :
    0 ≤ lam * Real.logb 2 j :=
  mul_nonneg hlam (Real.logb_nonneg one_lt_two (by exact_mod_cast hj))

/-- **The form on all of `[0, ∞)` at one size, from the profiles of whole goal counts**: if `Φ`
has the form at the profiles of size `n` with whole goal counts, it has the form at every profile
of size `n` in `[0, ∞)`. A profile `m` is approached by `m'` whose shift by `λ ld k` has whole
goal counts (`pLat_approx`); by (P5-SC) the shift changes `Φ` at `m'` as at `{0, …, 0}`, both of
whole goal counts, so `Φ m'` is the form at `m'` (`pLat_form_shift`); the continuity of `Φ` and of
the form (`pLat_nearForm`) carry it to `m`.

* `Φ`: the aggregate as a function of the profile (implicit)
* `hcont`: `Φ` is continuous at every non-empty profile in `[0, ∞)`, in the sense of
  `NearProfile` ((P2a))
* `lam`: the factor `λ` of the shifts `λ ld k` (implicit)
* `hlam`: `0 < λ`
* `hshift`: the shift of every entry by `λ ld k` changes `Φ` by an amount that depends only on
  the size of the profile and on `k` ((P5-SC))
* `β`, `κ'`, `ξ`: the constants of the form (implicit)
* `hκ'`: `0 < κ'`
* `hξ`: `0 < ξ`
* `n`: the size (implicit)
* `hn`: `0 < n`
* `hlat`: the form at every profile of size `n` with whole goal counts
* `m`: the profile (implicit)
* `hm`: `m` has the size `n`
* `hp`: the entries of `m` are not negative

The result is the form at `m`. -/
theorem pLat_dense
    (hcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' → |Φ m' - Φ m| < ε)
    {lam : ℝ} (hlam : 0 < lam)
    (hshift : ∀ (m m' : Multiset ℝ) (k : ℕ), m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) →
      Multiset.card m = Multiset.card m' → 1 ≤ k →
      Φ (m.map (· + lam * Real.logb 2 k)) - Φ m = Φ (m'.map (· + lam * Real.logb 2 k)) - Φ m')
    {β κ' ξ : ℝ} (hκ' : 0 < κ') (hξ : 0 < ξ) {n : ℕ} (hn : 0 < n)
    (hlat : ∀ m : Multiset ℝ, Multiset.card m = n → LatProfile lam m →
      Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    {m : Multiset ℝ} (hm : Multiset.card m = n) (hp : ∀ x ∈ m, 0 ≤ x) :
    Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  have hm0 : m ≠ 0 := fun h0 => by rw [h0, Multiset.card_zero] at hm; omega
  have hr0 : Multiset.replicate n (0 : ℝ) ≠ 0 := fun h0 => by
    have := congrArg Multiset.card h0
    rw [Multiset.card_replicate, Multiset.card_zero] at this
    omega
  have hrep0 := hlat _ (Multiset.card_replicate _ _) fun x hx => ⟨1, le_rfl, by
    rw [Multiset.eq_of_mem_replicate hx, Nat.cast_one, Real.logb_one, mul_zero]⟩
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ₁, hδ₁, H⟩ := hcont m hm0 hp (ε / 2) (half_pos hε)
  have hκξ : 0 < κ' * ξ := mul_pos hκ' hξ
  set δ : ℝ := min δ₁ (ε / (2 * (κ' * ξ))) with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ (div_pos hε (by positivity))
  obtain ⟨k, hk, hj⟩ := pLat_approx hlam hδ0
  choose! jf hj1 hjl hju using hj
  set t : ℝ := lam * Real.logb 2 k with ht
  obtain ⟨xs, rfl⟩ : ∃ xs : List ℝ, (xs : Multiset ℝ) = m := ⟨m.toList, Multiset.coe_toList m⟩
  set g : ℝ → ℝ := fun x => lam * Real.logb 2 (jf x) - t with hg
  set m' : Multiset ℝ := ((xs.map g : List ℝ) : Multiset ℝ) with hm'd
  have hxs : ∀ x ∈ xs, 0 ≤ x := fun x hx => hp x (Multiset.mem_coe.2 hx)
  have hnear : ∀ x ∈ xs, |x - g x| < δ := fun x hx => by
    rw [abs_sub_lt_iff]
    constructor <;> linarith [hjl x (hxs x hx), hju x (hxs x hx)]
  have hm'0 : m' ≠ 0 := fun h0 => hm0 (by
    have h1 : xs.map g = [] := (Multiset.coe_eq_zero _).1 h0
    rw [List.map_eq_nil_iff] at h1
    rw [h1]
    rfl)
  have hp' : ∀ y ∈ m', 0 ≤ y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hy)
    exact le_trans (hxs x hx) (hjl x (hxs x hx))
  have hcard' : Multiset.card m' = n := by
    rw [hm'd, Multiset.coe_card, List.length_map, ← hm, Multiset.coe_card]
  have hnearP : ∀ η, δ ≤ η → NearProfile η (xs : Multiset ℝ) m' := fun η hη =>
    ⟨xs, xs.map g, rfl, rfl, by
      unfold NearList
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun x hx => lt_of_lt_of_le (hnear x hx) hη⟩
  -- the shift of `m'` has whole goal counts
  have hsh : m'.map (· + t)
      = ((xs.map fun x => lam * Real.logb 2 (jf x) : List ℝ) : Multiset ℝ) := by
    rw [hm'd, Multiset.map_coe, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp [hg]
  have hlatsh := hlat (m'.map (· + t)) (by rw [Multiset.card_map, hcard']) (by
    rw [hsh]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hy)
    exact ⟨jf x, hj1 x (hxs x hx), rfl⟩)
  have hrept := hlat (Multiset.replicate n t) (Multiset.card_replicate _ _) fun x hx =>
    ⟨k, hk, Multiset.eq_of_mem_replicate hx⟩
  have e₁ := hshift m' (Multiset.replicate n 0) k hm'0 hp'
    (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]) (by rw [hcard', Multiset.card_replicate])
    hk
  rw [Multiset.map_replicate, zero_add] at e₁
  have f₁ := pLat_form_shift (β := β) (κ' := κ') (ξ := ξ) t hm'0
  have f₂ := pLat_form_shift (β := β) (κ' := κ') (ξ := ξ) t hr0
  rw [Multiset.map_replicate, zero_add] at f₂
  have hΦF : Φ m' = β - κ' * Real.logb 2 (m'.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
    linarith
  have hd₁ := H m' hm'0 hp' (hnearP δ₁ (min_le_left _ _))
  have hd₂ := pLat_nearForm (β := β) hκ'.le hξ hm0 (hnearP δ le_rfl)
  have hδε : κ' * (ξ * δ) ≤ ε / 2 := by
    have h1 := min_le_right δ₁ (ε / (2 * (κ' * ξ)))
    rw [← hδ] at h1
    calc κ' * (ξ * δ) = (κ' * ξ) * δ := by ring
      _ ≤ (κ' * ξ) * (ε / (2 * (κ' * ξ))) := mul_le_mul_of_nonneg_left h1 hκξ.le
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq]
  rw [hΦF] at hd₁
  have := abs_sub_lt_iff.1 hd₁
  have := abs_le.1 hd₂
  rw [abs_le]
  constructor <;> linarith

/-- **The form passes from the size `n + 1` to the size `n`**, with (P4a) at the profiles of
whole goal counts: at those profiles by `pLat_descentAt`, at the others by `pLat_dense`.

* `Φ`: the aggregate as a function of the profile (implicit)
* `hcont`: `Φ` is continuous at every non-empty profile in `[0, ∞)` ((P2a))
* `lam`: the factor `λ` (implicit)
* `hlam`: `0 < λ`
* `hshift`: (P5-SC), as in `pLat_dense`
* `hlim`: (P4a) at every non-empty profile of whole goal counts
* `β`, `κ'`, `ξ`: the constants of the form (implicit)
* `hκ'`: `0 < κ'`
* `hξ`: `0 < ξ`
* `n`: the smaller size (implicit)
* `hn`: `0 < n`
* `hform`: the form at every profile of size `n + 1` in `[0, ∞)`
* `m`: the profile of size `n` in `[0, ∞)`, bound in the result

The result is the form at every profile of size `n` in `[0, ∞)`. -/
theorem pLat_descent
    (hcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' → |Φ m' - Φ m| < ε)
    {lam : ℝ} (hlam : 0 < lam)
    (hshift : ∀ (m m' : Multiset ℝ) (k : ℕ), m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) →
      Multiset.card m = Multiset.card m' → 1 ≤ k →
      Φ (m.map (· + lam * Real.logb 2 k)) - Φ m = Φ (m'.map (· + lam * Real.logb 2 k)) - Φ m')
    (hlim : ∀ m : Multiset ℝ, m ≠ 0 → LatProfile lam m → LatLimAt Φ lam m)
    {β κ' ξ : ℝ} (hκ' : 0 < κ') (hξ : 0 < ξ) {n : ℕ} (hn : 0 < n)
    (hform : ∀ m : Multiset ℝ, Multiset.card m = n + 1 → (∀ x ∈ m, 0 ≤ x) →
      Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum) :
    ∀ m : Multiset ℝ, Multiset.card m = n → (∀ x ∈ m, 0 ≤ x) →
      Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  intro m hm hp
  refine pLat_dense hcont hlam hshift hκ' hξ hn (fun m' hm' hl => ?_) hm hp
  have hm'0 : m' ≠ 0 := fun h0 => by rw [h0, Multiset.card_zero] at hm'; omega
  have hp' : ∀ x ∈ m', 0 ≤ x := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := hl x hx
    exact pLat_entry_nonneg hlam.le hj
  exact pLat_descentAt hlam hξ hform hm' hm'0 hp' (hlim m' hm'0 hl)

/-- **The log-sum form on `[0, ∞)`, with (P4a) at the profiles of whole goal counts**: the proof
of `pRound_logSum`, with `pLat_formN` and `pLat_descent`.

* `Φ`: the aggregate as a function of the profile, read on the non-empty profiles in
  `[0, ∞)` (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hmono`: `Φ` is strictly increasing in one entry of a profile in `[0, ∞)` ((P2a))
* `hcont`: `Φ` is continuous at every non-empty profile in `[0, ∞)` ((P2a))
* `hind`: the order of two profiles of one size with a common entry does not depend on that
  entry ((P3a))
* `lam`: the factor `λ` of the shifts `λ ld k` (implicit)
* `hlam`: `0 < λ`
* `hshift`: (P5-SC), as in `pLat_dense`
* `hlim`: (P4a) at every non-empty profile of whole goal counts
* `κ`: the factor of the one-human aggregate (implicit)
* `hκ`: `0 < κ`
* `hone`: `Φ {x} = κ x` for every `x ≥ 0`

The result is the existence of `κ' > 0` and `ξ > 0` with `Φ m = −κ' ld ∑_{x ∈ m} 2^(−ξ x)` for
every non-empty profile `m` in `[0, ∞)`. -/
theorem pLat_logSum (hQ1 : QuasiArithRepSeq)
    (hmono : ∀ (r : Multiset ℝ) (x y : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ x → x < y →
      Φ (x ::ₘ r) < Φ (y ::ₘ r))
    (hcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' → |Φ m' - Φ m| < ε)
    (hind : ∀ (r₁ r₂ : Multiset ℝ) (z z' : ℝ), Multiset.card r₁ = Multiset.card r₂ →
      (∀ x ∈ r₁, 0 ≤ x) → (∀ x ∈ r₂, 0 ≤ x) → 0 ≤ z → 0 ≤ z' →
      (Φ (z ::ₘ r₁) < Φ (z ::ₘ r₂) ↔ Φ (z' ::ₘ r₁) < Φ (z' ::ₘ r₂)))
    {lam : ℝ} (hlam : 0 < lam)
    (hshift : ∀ (m m' : Multiset ℝ) (k : ℕ), m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) →
      Multiset.card m = Multiset.card m' → 1 ≤ k →
      Φ (m.map (· + lam * Real.logb 2 k)) - Φ m = Φ (m'.map (· + lam * Real.logb 2 k)) - Φ m')
    (hlim : ∀ m : Multiset ℝ, m ≠ 0 → LatProfile lam m → LatLimAt Φ lam m)
    {κ : ℝ} (hκ : 0 < κ) (hone : ∀ x : ℝ, 0 ≤ x → Φ {x} = κ * x) :
    ∃ κ' ξ : ℝ, 0 < κ' ∧ 0 < ξ ∧ ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) →
      Φ m = -κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  have hr0 : ∀ {N : ℕ}, 2 ≤ N → Multiset.replicate (N - 1) (0 : ℝ) ≠ 0 := fun hN h0 => by
    have := congrArg Multiset.card h0
    rw [Multiset.card_replicate, Multiset.card_zero] at this
    omega
  have hl0 : ∀ {N : ℕ}, LatProfile lam (Multiset.replicate (N - 1) (0 : ℝ)) := fun x hx =>
    ⟨1, le_rfl, by rw [Multiset.eq_of_mem_replicate hx, Nat.cast_one, Real.logb_one, mul_zero]⟩
  -- the form at every size up to `N ≥ 3`, with `β = 0`, `κ' ξ = κ` and `κ' = −Φ {0, 0}`
  have hall : ∀ N : ℕ, 3 ≤ N → ∃ ξ : ℝ, 0 < ξ ∧ -Φ (0 ::ₘ {0}) * ξ = κ ∧
      ∀ n : ℕ, 0 < n → n ≤ N → ∀ m : Multiset ℝ, Multiset.card m = n → (∀ x ∈ m, 0 ≤ x) →
        Φ m = -(-Φ (0 ::ₘ {0})) * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
    intro N hN
    obtain ⟨β, κ', ξ, hκ', hξ, hform⟩ :=
      pLat_formN hQ1 hmono hcont hind hlam hshift hN (hlim _ (hr0 (by omega)) hl0)
    have hdown : ∀ d : ℕ, d < N → ∀ m : Multiset ℝ, Multiset.card m = N - d →
        (∀ x ∈ m, 0 ≤ x) →
        Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
      intro d
      induction d with
      | zero => intro _ m hm hp; exact hform m (by simpa using hm) hp
      | succ d ih =>
        intro hd
        exact pLat_descent hcont hlam hshift hlim hκ' hξ (by omega) fun m hm hp =>
          ih (by omega) m (by rw [hm]; omega) hp
    have hsize : ∀ n : ℕ, 0 < n → n ≤ N → ∀ m : Multiset ℝ, Multiset.card m = n →
        (∀ x ∈ m, 0 ≤ x) →
        Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum :=
      fun n hn hnN m hm hp => hdown (N - n) (by omega) m (by rw [hm]; omega) hp
    -- size 1
    have h1 : ∀ x : ℝ, 0 ≤ x → κ * x = β + κ' * ξ * x := by
      intro x hx
      have := hsize 1 one_pos (by omega) {x} rfl (fun y hy => by
        rw [Multiset.mem_singleton.1 hy]; exact hx)
      rw [hone x hx, Multiset.map_singleton, Multiset.sum_singleton,
        Real.logb_rpow two_pos (by norm_num)] at this
      rw [this]; ring
    have hβ : β = 0 := by have := h1 0 le_rfl; linarith
    have hκξ : κ' * ξ = κ := by have := h1 1 zero_le_one; rw [hβ] at this; linarith
    -- size 2
    have h2 := hsize 2 two_pos (by omega) (0 ::ₘ {0}) rfl (fun y hy => by
      rcases Multiset.mem_cons.1 hy with rfl | hy
      · exact le_rfl
      · rw [Multiset.mem_singleton.1 hy])
    rw [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton,
      mul_zero, neg_zero, Real.rpow_zero, hβ, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.logb_self_eq_one one_lt_two] at h2
    have hκ'0 : κ' = -Φ (0 ::ₘ {0}) := by linarith
    refine ⟨ξ, hξ, by rw [← hκ'0]; exact hκξ, fun n hn hnN m hm hp => ?_⟩
    rw [hsize n hn hnN m hm hp, hβ, ← hκ'0]
    ring
  obtain ⟨ξ₃, hξ₃, hκξ₃, -⟩ := hall 3 le_rfl
  have hK : 0 < -Φ (0 ::ₘ {0}) := by
    by_contra hle
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hξ₃.le
    linarith
  refine ⟨-Φ (0 ::ₘ {0}), κ / -Φ (0 ::ₘ {0}), hK, div_pos hκ hK, fun m hm hp => ?_⟩
  obtain ⟨ξ, -, hκξ, hform⟩ := hall (Multiset.card m + 3) (by omega)
  have hξe : ξ = κ / -Φ (0 ::ₘ {0}) := by rw [← hκξ, mul_div_cancel_left₀ _ hK.ne']
  rw [hform _ (Multiset.card_pos.2 hm) (by omega) m rfl hp, hξe]

/-- **The log-sum form on the whole line**, with (P4a) at the profiles of whole goal counts: the
form on `[0, ∞)` (`pLat_logSum`), and for a profile `m` with negative entries the shift by
`λ ld k` into `[0, ∞)`: by (P5-SC) it changes `Φ` as at `{0, …, 0}`, and so the form
(`pLat_form_shift`).

* `Φ`: the aggregate as a function of the profile (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hmono`: `Φ` is strictly increasing in one entry ((P2a))
* `hcont`: `Φ` is continuous at every non-empty profile, in the sense of `NearProfile` ((P2a))
* `hind`: the order of two profiles of one size with a common entry does not depend on that
  entry ((P3a))
* `lam`: the factor `λ` of the shifts `λ ld k` (implicit)
* `hlam`: `0 < λ`
* `hshift`: the shift of every entry by `λ ld k` changes `Φ` by an amount that depends only on
  the size of the profile and on `k` ((P5-SC))
* `hlim`: (P4a) at every non-empty profile of whole goal counts
* `κ`: the factor of the one-human aggregate (implicit)
* `hκ`: `0 < κ`
* `hone`: `Φ {x} = κ x` for every `x`

The result is the existence of `κ' > 0` and `ξ > 0` with `Φ m = −κ' ld ∑_{x ∈ m} 2^(−ξ x)` for
every non-empty profile `m`. -/
theorem pLatLine_logSum (hQ1 : QuasiArithRepSeq)
    (hmono : ∀ (r : Multiset ℝ) (x y : ℝ), x < y → Φ (x ::ₘ r) < Φ (y ::ₘ r))
    (hcont : ∀ m : Multiset ℝ, m ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → NearProfile δ m m' → |Φ m' - Φ m| < ε)
    (hind : ∀ (r₁ r₂ : Multiset ℝ) (z z' : ℝ), Multiset.card r₁ = Multiset.card r₂ →
      (Φ (z ::ₘ r₁) < Φ (z ::ₘ r₂) ↔ Φ (z' ::ₘ r₁) < Φ (z' ::ₘ r₂)))
    {lam : ℝ} (hlam : 0 < lam)
    (hshift : ∀ (m m' : Multiset ℝ) (k : ℕ), m ≠ 0 → Multiset.card m = Multiset.card m' →
      1 ≤ k →
      Φ (m.map (· + lam * Real.logb 2 k)) - Φ m = Φ (m'.map (· + lam * Real.logb 2 k)) - Φ m')
    (hlim : ∀ m : Multiset ℝ, m ≠ 0 → LatProfile lam m → LatLimAt Φ lam m)
    {κ : ℝ} (hκ : 0 < κ) (hone : ∀ x : ℝ, Φ {x} = κ * x) :
    ∃ κ' ξ : ℝ, 0 < κ' ∧ 0 < ξ ∧ ∀ m : Multiset ℝ, m ≠ 0 →
      Φ m = -κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  obtain ⟨κ', ξ, hκ', hξ, hform⟩ := pLat_logSum hQ1 (fun r x y _ _ hxy => hmono r x y hxy)
    (fun m hm _ ε hε => by
      obtain ⟨δ, hδ, H⟩ := hcont m hm ε hε
      exact ⟨δ, hδ, fun m' hm' _ hn => H m' hm' hn⟩)
    (fun r₁ r₂ z z' hc _ _ _ _ => hind r₁ r₂ z z' hc) hlam
    (fun m m' k hm _ _ hc hk => hshift m m' k hm hc hk) hlim hκ (fun x _ => hone x)
  refine ⟨κ', ξ, hκ', hξ, fun m hm => ?_⟩
  -- a shift into `[0, ∞)`
  obtain ⟨j, hj⟩ := exists_nat_gt ((m.map fun x => |x|).sum / lam)
  rw [div_lt_iff₀ hlam] at hj
  set t : ℝ := lam * Real.logb 2 ((2 ^ j : ℕ) : ℝ) with ht
  have ht' : t = lam * j := by rw [ht, firstP_logb_two_pow]
  have hp : ∀ x ∈ m.map (· + t), 0 ≤ x := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have h1 : |x| ≤ (m.map fun x => |x|).sum :=
      Multiset.single_le_sum (fun y hy => by
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
        exact abs_nonneg z) _ (Multiset.mem_map_of_mem _ hx)
    have h2 := neg_abs_le x
    rw [ht']
    linarith
  have hr0 : Multiset.replicate (Multiset.card m) (0 : ℝ) ≠ 0 := fun h0 => hm (by
    have := congrArg Multiset.card h0
    rw [Multiset.card_replicate, Multiset.card_zero] at this
    exact Multiset.card_eq_zero.1 this)
  have hmt : m.map (· + t) ≠ 0 := fun h0 => hm (Multiset.map_eq_zero.1 h0)
  have hrt : Multiset.replicate (Multiset.card m) t ≠ 0 := fun h0 => hm (by
    have := congrArg Multiset.card h0
    rw [Multiset.card_replicate, Multiset.card_zero] at this
    exact Multiset.card_eq_zero.1 this)
  have ht0 : 0 ≤ t := by rw [ht']; exact mul_nonneg hlam.le (Nat.cast_nonneg j)
  have e₁ := hshift m (Multiset.replicate (Multiset.card m) 0) (2 ^ j) hm
    (Multiset.card_replicate _ _).symm (Nat.one_le_two_pow)
  rw [Multiset.map_replicate, zero_add] at e₁
  rw [← ht] at e₁
  have f₀ := hform _ hr0 fun x hx => by rw [Multiset.eq_of_mem_replicate hx]
  have f₁ := hform _ hmt hp
  have f₂ := hform _ hrt fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact ht0
  have g₁ := pLat_form_shift (β := 0) (κ' := κ') (ξ := ξ) t hm
  have g₂ := pLat_form_shift (β := 0) (κ' := κ') (ξ := ξ) t hr0
  rw [Multiset.map_replicate, zero_add] at g₂
  rw [zero_sub] at g₁ g₂
  rw [neg_mul] at f₀ f₁ f₂ ⊢
  linarith

end LatAnalytic

end SafeAgents

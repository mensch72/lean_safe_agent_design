import SafeAgents.Power.Axioms.FirstPRoundSum
import SafeAgents.Power.Axioms.Chain

/-!
# The first theorem of the level P on the Round domain, mean form: X6, sufficiency

Step X6 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.2, many humans; the
mean form after the sum form, ruling 111).

* **The candidate `FirstTheoremPRoundMean` is false.** It stays in the trial
  (`Trial/Power/Axioms/FirstPRound.lean`) with its disproof for every `C`, `I` that meet its
  hypotheses, `not_firstTheoremPRoundMean_of`, and `not_firstTheoremPRoundMean` with the EMPO
  paper's objects (`Trial/Power/Axioms/FirstPRoundPaper.lean`). (P7a) holds emptily for every
  aggregate (`pRound_axiomP7a`): its witness `x₁` may be negative, while every realised power is
  at least 0. The arithmetic mean `pRoundMeanPP` meets the other hypotheses on the level P and
  does not have `PPLogMeanForm` (`firstPRoundMean_counter`, with `pRoundMeanPP_ppAt`,
  `pRoundMeanPP_axiomP2a`, `pRoundMeanPP_axiomP3a`, `pRoundMeanPP_axiomP1b`,
  `pRoundMeanPP_axiomP8S`, `pRoundMeanPP_axiomP5S` and `pRoundMeanPP_not_logMeanForm`).
* **The repaired claim** (ruling 112) `FirstTheoremPRoundMeanNonneg`, with (P7a) read at
  realised powers (`AxiomP7aNonneg`, `0 ≤ x₁`), is proved (`firstTheoremPRoundMeanNonneg`). The
  log-mean form meets the new reading (`outerSumPP_axiomP7aNonneg`, the witnesses 0 and
  `1 / ξ`), so with `firstPRoundMean_necessity` its hypotheses are necessary.
* **The analytic steps**, on a function `Φ` of the non-empty profiles in `[0, ∞)`:
  `pRound_shiftLe` (ordinal shifts keep equal aggregates equal), `pRound_formMeanN` (the form
  at one size `N ≥ 3`, with `pRound_sumRep` and `pRound_gen` of the sum form),
  `pRound_xi_unique` and `pRound_logMean` (all sizes, one rate); the helper `pRound_near_cons`.
* **The model steps**: `pRoundF_nsmul` ((P1b)) and `pRoundF_shiftLt` ((P5-S), at two nodes of
  one chain model, `chain_realised`).

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`), under the named hypotheses Q1 and Q3, taken as arguments.

**Departures from the note's proof** ("Proof of the mean form", Section 6.2). Q1 is applied at
each size `N ≥ 3` on its own; the rates found at the sizes are made equal by (P1b) and a limit
(`pRound_xi_unique`), not by one `f` for all sizes. (P5-S) compares two states of one model, so
the two profiles are realised at two nodes of one chain model, and equal aggregates stay equal
under the shifts by the continuity of (P2a) (`pRound_shiftLe`). The outer function comes from
the diagonal `Φ (N × {u}) = Φ {u} = κ u` ((P1b) with `FirstTheoremPOne`), not from (P8-S) and
`S / n ≤ 1`. (P7a) is used in the reading `AxiomP7aNonneg` only: as stated, with `x₁` free, it
holds emptily.
-/

namespace SafeAgents

open Set

/-! ### (P7a) at realised powers -/

/-- **Axiom (P7), reading (P7a) at realised powers** (added beside (P7a) under ruling 112): as
(P7a), with the lower witness `x₁` at least 0, so that both witnesses can be individual powers
of a realised profile. In a formula: `∃ x₁ x₂, 0 ≤ x₁ < x₂`, and for all `x₃ > x₂` and all `r`,
`¬ Φ(x₂ ::ₘ x₂ ::ₘ r) < Φ(x₁ ::ₘ x₃ ::ₘ r)`. (P7a) itself holds for every aggregate when every
realised power is at least 0 (`pRound_axiomP7a`, with `x₁ = −1`).

* `I`: the individual power object (level I) on the Round domain over ℝ
* `P`: the present aggregate power object (level P) on the Round domain over ℝ
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP7aNonneg (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ x₁ x₂ : ℝ, 0 ≤ x₁ ∧ x₁ < x₂ ∧ ∀ (x₃ : ℝ) (r : Multiset ℝ) (v v' : ℝ), x₂ < x₃ →
    PPAt I P 𝒟 (x₂ ::ₘ x₂ ::ₘ r) v → PPAt I P 𝒟 (x₁ ::ₘ x₃ ::ₘ r) v' → ¬ v < v'

/-! ### The analytic steps -/

section MeanAnalytic

variable {Φ : Multiset ℝ → ℝ}

/-- two profiles that differ in one entry by less than `δ` are `δ`-near (`NearProfile`).

* `r`: the other entries
* `δ`: the distance (implicit)
* `x`: the entry of the first profile (implicit)
* `y`: the entry of the second profile (implicit)
* `hδ`: `0 < δ`
* `h`: `|x − y| < δ`

The result is `NearProfile δ (x ::ₘ r) (y ::ₘ r)`. -/
theorem pRound_near_cons (r : Multiset ℝ) {δ x y : ℝ} (hδ : 0 < δ) (h : |x - y| < δ) :
    NearProfile δ (x ::ₘ r) (y ::ₘ r) := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep r
  exact ⟨x :: l, y :: l, rfl, rfl,
    List.Forall₂.cons h (List.forall₂_same.2 fun a _ => by simpa using hδ)⟩

/-- **Ordinal shifts keep equal aggregates in order, one half** ((P5-S) with (P2a)): if the shift
of every entry by `c ≥ 0` keeps the strict order of the aggregates of two profiles of one size,
then two profiles with equal aggregates keep `≤` after the shift. One entry of the second profile
is raised a little, which raises its aggregate ((P2a)); the shift keeps the strict order, and
the continuity of (P2a) gives `≤` in the limit.

* `Φ`: the aggregate as a function of the profile, read on the non-empty profiles in
  `[0, ∞)` (implicit)
* `hmono`: `Φ` is strictly increasing in one entry of a profile in `[0, ∞)`, the others kept
  ((P2a))
* `hcont`: `Φ` is continuous at every non-empty profile in `[0, ∞)`, in the sense of
  `NearProfile` ((P2a))
* `c`: the shift (implicit)
* `hc`: `0 ≤ c`
* `hlt`: the shift by `c` keeps the strict order of the aggregates of two profiles of one size in
  `[0, ∞)` ((P5-S))
* `m`: the first profile (implicit)
* `m'`: the second profile (implicit)
* `hcard`: `m` and `m'` have the same size
* `hp`: every entry of `m` is at least 0
* `hp'`: every entry of `m'` is at least 0
* `hm'`: `m' ≠ 0`
* `e`: `Φ m = Φ m'`

The result is `Φ(m + c) ≤ Φ(m' + c)`, with `c` added to every entry. -/
theorem pRound_shiftLe
    (hmono : ∀ (r : Multiset ℝ) (x y : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ x → x < y →
      Φ (x ::ₘ r) < Φ (y ::ₘ r))
    (hcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' → |Φ m' - Φ m| < ε)
    {c : ℝ} (hc : 0 ≤ c)
    (hlt : ∀ m m' : Multiset ℝ, Multiset.card m = Multiset.card m' → (∀ x ∈ m, 0 ≤ x) →
      (∀ x ∈ m', 0 ≤ x) → Φ m < Φ m' → Φ (m.map (· + c)) < Φ (m'.map (· + c)))
    {m m' : Multiset ℝ} (hcard : Multiset.card m = Multiset.card m') (hp : ∀ x ∈ m, 0 ≤ x)
    (hp' : ∀ x ∈ m', 0 ≤ x) (hm' : m' ≠ 0) (e : Φ m = Φ m') :
    Φ (m.map (· + c)) ≤ Φ (m'.map (· + c)) := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hm'
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hx
  have hx0 : 0 ≤ x := hp' x (Multiset.mem_cons_self _ _)
  have hr : ∀ z ∈ r, 0 ≤ z := fun z hz => hp' z (Multiset.mem_cons_of_mem hz)
  have hrc : ∀ z ∈ r.map (· + c), 0 ≤ z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    exact add_nonneg (hr w hw) hc
  by_contra hne
  have hgt := not_le.1 hne
  obtain ⟨δ, hδ, H⟩ := hcont ((x ::ₘ r).map (· + c)) (by simp)
    (fun z hz => by
      rw [Multiset.map_cons] at hz
      rcases Multiset.mem_cons.1 hz with rfl | hz
      · exact add_nonneg hx0 hc
      · exact hrc z hz) _ (sub_pos.2 hgt)
  have ht : 0 < δ / 2 := half_pos hδ
  have h1 : Φ m < Φ ((x + δ / 2) ::ₘ r) := e ▸ hmono r x (x + δ / 2) hr hx0 (by linarith)
  have h2 := hlt m ((x + δ / 2) ::ₘ r) (by rw [hcard]; simp) hp
    (fun z hz => by
      rcases Multiset.mem_cons.1 hz with rfl | hz
      · linarith
      · exact hr z hz) h1
  have h3 := H (((x + δ / 2) ::ₘ r).map (· + c)) (by simp)
    (fun z hz => by
      rw [Multiset.map_cons] at hz
      rcases Multiset.mem_cons.1 hz with rfl | hz
      · linarith
      · exact hrc z hz)
    (by
      rw [Multiset.map_cons, Multiset.map_cons]
      exact pRound_near_cons _ hδ (by rw [abs_lt]; constructor <;> linarith))
  have := (abs_lt.1 h3).2
  linarith

/-- **The mean form at one size `N ≥ 3`** (`notes/phase-a-ptl-findings.md`, Section 6.2, proof
of the mean form): Q1 gives one generator `h` at the size `N` (`pRound_sumRep`); the shifts keep
equal aggregates equal, so `h` is affine or exponential (`pRound_gen`); (P6a) at `{2, 0, 0, …}`
against `{1, 1, 0, …}`, or (P7a) at realised powers, which bounds `h` above, leaves
`h y = c (1 − 2^(−ξ y))` with `c, ξ > 0`; the diagonal `Φ (N × {u}) = κ u` gives the outer
function, from the diagonal point with the same sum of `2^(−ξ x)`.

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
* `N`: the size (implicit)
* `hN`: `3 ≤ N`
* `hshiftEq`: two profiles of size `N` in `[0, ∞)` with equal aggregates keep equal aggregates
  when every entry is shifted by `λ ld k`, `k ≥ 1` ((P5-S), with `pRound_shiftLe`)
* `hsel`: (P6a) on the profiles in `[0, ∞)` (a transfer from a larger to a smaller entry that
  keeps their order raises `Φ`), or (P7a) with witnesses `0 ≤ x₁ < x₂`
* `κ`: the factor of the aggregate on the diagonal (implicit)
* `hdiag`: `Φ (N × {u}) = κ u` for every `u ≥ 0`

The result is the existence of `ξ > 0` with `Φ m = −(κ / ξ) ld ((1 / N) ∑_{x ∈ m} 2^(−ξ x))` for
every profile `m` of size `N` in `[0, ∞)`. -/
theorem pRound_formMeanN (hQ1 : QuasiArithRepSeq)
    (hmono : ∀ (r : Multiset ℝ) (x y : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ x → x < y →
      Φ (x ::ₘ r) < Φ (y ::ₘ r))
    (hcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' → |Φ m' - Φ m| < ε)
    (hind : ∀ (r₁ r₂ : Multiset ℝ) (z z' : ℝ), Multiset.card r₁ = Multiset.card r₂ →
      (∀ x ∈ r₁, 0 ≤ x) → (∀ x ∈ r₂, 0 ≤ x) → 0 ≤ z → 0 ≤ z' →
      (Φ (z ::ₘ r₁) < Φ (z ::ₘ r₂) ↔ Φ (z' ::ₘ r₁) < Φ (z' ::ₘ r₂)))
    {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 3 ≤ N)
    (hshiftEq : ∀ (m m' : Multiset ℝ) (k : ℕ), Multiset.card m = N → Multiset.card m' = N →
      (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) → 1 ≤ k → Φ m = Φ m' →
      Φ (m.map (· + lam * Real.logb 2 k)) = Φ (m'.map (· + lam * Real.logb 2 k)))
    (hsel : (∀ (r : Multiset ℝ) (x y δ : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ y → y < x → 0 < δ →
        y + δ ≤ x - δ → Φ (x ::ₘ y ::ₘ r) < Φ ((x - δ) ::ₘ (y + δ) ::ₘ r)) ∨
      ∃ x₁ x₂ : ℝ, 0 ≤ x₁ ∧ x₁ < x₂ ∧ ∀ (x₃ : ℝ) (r : Multiset ℝ), (∀ z ∈ r, 0 ≤ z) →
        x₂ < x₃ → ¬ Φ (x₂ ::ₘ x₂ ::ₘ r) < Φ (x₁ ::ₘ x₃ ::ₘ r))
    {κ : ℝ} (hdiag : ∀ u : ℝ, 0 ≤ u → Φ (Multiset.replicate N u) = κ * u) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ m : Multiset ℝ, Multiset.card m = N → (∀ x ∈ m, 0 ≤ x) →
      Φ m = -(κ / ξ) * Real.logb 2 ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / N) := by
  obtain ⟨h, hhc, hhm, hh0, hrep⟩ := pRound_sumRep hQ1 hmono hcont hind hN
  have hgen := pRound_gen hlam (by omega) hhc hhm hh0 hrep hshiftEq
  have hrpos : ∀ u : ℝ, 0 ≤ u → ∀ (j : ℕ), ∀ x ∈ Multiset.replicate j u, 0 ≤ x :=
    fun u hu j x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact hu
  set r0 : Multiset ℝ := Multiset.replicate (N - 2) 0 with hr0
  have hr0p : ∀ z ∈ r0, 0 ≤ z := hrpos 0 le_rfl _
  have hc2 : ∀ a b : ℝ, Multiset.card (a ::ₘ b ::ₘ r0) = N := fun a b => by
    simp only [hr0, Multiset.card_cons, Multiset.card_replicate]; omega
  have hp2 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ x ∈ a ::ₘ b ::ₘ r0, 0 ≤ x := fun a b ha hb x hx => by
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact ha
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact hb
    exact hr0p x hx
  have hs2 : ∀ a b : ℝ, ((a ::ₘ b ::ₘ r0).map h).sum = h a + h b := fun a b => by
    simp [hr0, hh0]
  have hbexp : ∀ a r b : ℝ, (∀ y, 0 ≤ y → h y = a * Real.exp (r * y) + b) → b = -a :=
    fun a r b hab => by
      have := hab 0 le_rfl
      rw [hh0, mul_zero, Real.exp_zero, mul_one] at this
      linarith
  -- the generator is `a e^(r y) − a` with `a, r < 0`
  have hcase : ∃ a r : ℝ, a < 0 ∧ r < 0 ∧ ∀ y, 0 ≤ y → h y = a * Real.exp (r * y) - a := by
    rcases hsel with h6 | ⟨x₁, x₂, hx₁, hx₁₂, h7⟩
    · have h6' := h6 r0 2 0 1 hr0p le_rfl (by norm_num) one_pos (by norm_num)
      norm_num at h6'
      have hlt := (hrep _ _ (hc2 2 0) (hc2 1 1) (hp2 2 0 (by norm_num) le_rfl)
        (hp2 1 1 zero_le_one zero_le_one)).1 h6'
      rw [hs2, hs2, hh0] at hlt
      rcases hgen with ⟨a, b, ha, hab⟩ | ⟨a, r, b, har, hab⟩
      · have hb := hab 0 le_rfl
        rw [hh0, mul_zero, zero_add] at hb
        rw [hab 2 (by norm_num), hab 1 zero_le_one] at hlt
        linarith
      · have hb := hbexp a r b hab
        rw [hab 2 (by norm_num), hab 1 zero_le_one, hb, mul_one,
          show r * 2 = r + r by ring, Real.exp_add] at hlt
        have ha : a < 0 := by
          by_contra hna
          have := mul_nonneg (not_lt.1 hna) (sq_nonneg (Real.exp r - 1))
          nlinarith
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos har with ⟨ha', -⟩ | ⟨-, hr⟩
        · exact absurd ha' (not_lt.2 ha.le)
        · exact ⟨a, r, ha, hr, fun y hy => by rw [hab y hy, hb]; ring⟩
    · have hx₂ : 0 ≤ x₂ := hx₁.trans hx₁₂.le
      have hbd : ∀ x₃, x₂ < x₃ → h x₃ ≤ 2 * h x₂ - h x₁ := fun x₃ hx₃ => by
        have := mt (hrep _ _ (hc2 x₂ x₂) (hc2 x₁ x₃) (hp2 _ _ hx₂ hx₂)
          (hp2 _ _ hx₁ (hx₂.trans hx₃.le))).2 (h7 x₃ r0 hr0p hx₃)
        rw [hs2, hs2] at this
        linarith [not_lt.1 this]
      rcases hgen with ⟨a, b, ha, hab⟩ | ⟨a, r, b, har, hab⟩
      · exfalso
        set z := max (x₂ + 1) ((2 * h x₂ - h x₁ - b) / a + 1) with hz
        have hz1 : x₂ < z := lt_of_lt_of_le (lt_add_one x₂) (le_max_left _ _)
        have hz2 := le_max_right (x₂ + 1) ((2 * h x₂ - h x₁ - b) / a + 1)
        rw [← hz] at hz2
        have h1 := hbd z hz1
        rw [hab z (hx₂.trans hz1.le)] at h1
        have h2 := mul_le_mul_of_nonneg_left hz2 ha.le
        rw [mul_add, mul_div_cancel₀ _ ha.ne'] at h2
        linarith
      · have hb := hbexp a r b hab
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos har with ⟨ha, hr⟩ | ⟨ha, hr⟩
        · exfalso
          set z := max (x₂ + 1) ((2 * h x₂ - h x₁ - a - b) / (a * r) + 1) with hz
          have hz1 : x₂ < z := lt_of_lt_of_le (lt_add_one x₂) (le_max_left _ _)
          have hz2 := le_max_right (x₂ + 1) ((2 * h x₂ - h x₁ - a - b) / (a * r) + 1)
          rw [← hz] at hz2
          have h1 := hbd z hz1
          rw [hab z (hx₂.trans hz1.le)] at h1
          have h2 := mul_le_mul_of_nonneg_left hz2 har.le
          rw [mul_add, mul_div_cancel₀ _ har.ne'] at h2
          have h3 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r * z)) ha.le
          nlinarith
        · exact ⟨a, r, ha, hr, fun y hy => by rw [hab y hy, hb]; ring⟩
  obtain ⟨a, r, ha, hr, hab⟩ := hcase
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
    rw [Multiset.map_congr rfl fun y hy => by rw [hab y (hm y hy), ← hexp y],
      Multiset.sum_map_sub, Multiset.sum_map_mul_left, Multiset.map_const',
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
  refine ⟨ξ, hξ, fun m hm hp => ?_⟩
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
  change Φ m = -(κ / ξ) * Real.logb 2 (S m / N)
  rw [e, hdiag t ht0, ht, Real.logb_div hN0.ne' hSpos.ne', Real.logb_div hSpos.ne' hN0.ne']
  ring

/-- **One family of values fixes the rate**: if `−(κ / ξ) ld ((2^(−ξ j) + c) / d)` and the same
with `ξ'` agree for every `j : ℕ`, where `0 < c < d`, then `ξ = ξ'`. As `j → ∞` the two tend to
`−(κ / ξ) ld (c / d)` and `−(κ / ξ') ld (c / d)`, and `ld (c / d) ≠ 0`.

* `κ`: the factor (implicit)
* `ξ`: the first rate (implicit)
* `ξ'`: the second rate (implicit)
* `c`: the constant added (implicit)
* `d`: the divisor (implicit)
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`
* `hξ'`: `0 < ξ'`
* `hc`: `0 < c`
* `hcd`: `c < d`
* `h`: the two values agree for every `j : ℕ`

The result is `ξ = ξ'`. -/
theorem pRound_xi_unique {κ ξ ξ' c d : ℝ} (hκ : 0 < κ) (hξ : 0 < ξ) (hξ' : 0 < ξ')
    (hc : 0 < c) (hcd : c < d)
    (h : ∀ j : ℕ, -(κ / ξ) * Real.logb 2 (((2 : ℝ) ^ (-(ξ * j)) + c) / d)
      = -(κ / ξ') * Real.logb 2 (((2 : ℝ) ^ (-(ξ' * j)) + c) / d)) : ξ = ξ' := by
  have hd : 0 < d := hc.trans hcd
  have lim : ∀ ζ : ℝ, 0 < ζ → Filter.Tendsto
      (fun j : ℕ => -(κ / ζ) * Real.logb 2 (((2 : ℝ) ^ (-(ζ * j)) + c) / d)) Filter.atTop
      (nhds (-(κ / ζ) * Real.logb 2 (c / d))) := by
    intro ζ hζ
    have hq0 : 0 ≤ (2 : ℝ) ^ (-ζ) := (Real.rpow_pos_of_pos two_pos _).le
    have hq1 : (2 : ℝ) ^ (-ζ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hζ)
    have e : ∀ j : ℕ, (2 : ℝ) ^ (-(ζ * j)) = ((2 : ℝ) ^ (-ζ)) ^ j := fun j => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      ring_nf
    simp_rw [e]
    have hc' : Filter.Tendsto (fun j : ℕ => (((2 : ℝ) ^ (-ζ)) ^ j + c) / d) Filter.atTop
        (nhds ((0 + c) / d)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).add_const c).div_const d
    rw [zero_add] at hc'
    exact (hc'.logb (div_pos hc hd).ne').const_mul _
  have e := tendsto_nhds_unique (lim ξ hξ) ((lim ξ' hξ').congr fun j => (h j).symm)
  have hl : Real.logb 2 (c / d) ≠ 0 :=
    (Real.logb_neg one_lt_two (div_pos hc hd) ((div_lt_one hd).2 hcd)).ne
  have e' := neg_inj.1 (mul_right_cancel₀ hl e)
  rw [div_eq_div_iff hξ.ne' hξ'.ne'] at e'
  exact (mul_left_cancel₀ hκ.ne' e').symm

/-- **The log-mean form on all realised profiles, from the properties of the aggregate**
(`notes/phase-a-ptl-findings.md`, Section 6.2, proof of the mean form): with Q1, a function `Φ`
of the non-empty profiles in `[0, ∞)` that has the properties that (P2a), (P3a), (P5-S), (P6a)
or (P7a) at realised powers, (P1b) and `FirstTheoremPOne` give is `−κ' ld ((1 / n) ∑ 2^(−ξ x))`.
At each size `N ≥ 3` the form holds with a rate `ξ_N` (`pRound_formMeanN`); (P1b) gives
`Φ (n • m) = Φ m`, so the profiles `{j, 0, 0}` and their `n`-fold copies give `ξ_{3n} = ξ_3`
(`pRound_xi_unique`), and a profile `m` of any size `n` has the value of `3 • m`, of size `3 n`.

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
* `hshiftEq`: two profiles of one size in `[0, ∞)` with equal aggregates keep equal aggregates
  when every entry is shifted by `λ ld k`, `k ≥ 1` ((P5-S))
* `hsel`: (P6a) on the profiles in `[0, ∞)` (a transfer from a larger to a smaller entry that
  keeps their order raises `Φ`), or (P7a) with witnesses `0 ≤ x₁ < x₂`
* `hrepl`: `Φ (k • m) = Φ m` for every non-empty profile `m` in `[0, ∞)` and every `k > 0`
  ((P1b))
* `κ`: the factor of the one-human aggregate (implicit)
* `hκ`: `0 < κ`
* `hone`: `Φ {x} = κ x` for every `x ≥ 0` (`FirstTheoremPOne`)

The result is the existence of `κ' > 0` and `ξ > 0` with
`Φ m = −κ' ld ((1 / card m) ∑_{x ∈ m} 2^(−ξ x))` for every non-empty profile `m` in `[0, ∞)`. -/
theorem pRound_logMean (hQ1 : QuasiArithRepSeq)
    (hmono : ∀ (r : Multiset ℝ) (x y : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ x → x < y →
      Φ (x ::ₘ r) < Φ (y ::ₘ r))
    (hcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' → |Φ m' - Φ m| < ε)
    (hind : ∀ (r₁ r₂ : Multiset ℝ) (z z' : ℝ), Multiset.card r₁ = Multiset.card r₂ →
      (∀ x ∈ r₁, 0 ≤ x) → (∀ x ∈ r₂, 0 ≤ x) → 0 ≤ z → 0 ≤ z' →
      (Φ (z ::ₘ r₁) < Φ (z ::ₘ r₂) ↔ Φ (z' ::ₘ r₁) < Φ (z' ::ₘ r₂)))
    {lam : ℝ} (hlam : 0 < lam)
    (hshiftEq : ∀ (m m' : Multiset ℝ) (k : ℕ), Multiset.card m = Multiset.card m' →
      (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) → 1 ≤ k → Φ m = Φ m' →
      Φ (m.map (· + lam * Real.logb 2 k)) = Φ (m'.map (· + lam * Real.logb 2 k)))
    (hsel : (∀ (r : Multiset ℝ) (x y δ : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ y → y < x → 0 < δ →
        y + δ ≤ x - δ → Φ (x ::ₘ y ::ₘ r) < Φ ((x - δ) ::ₘ (y + δ) ::ₘ r)) ∨
      ∃ x₁ x₂ : ℝ, 0 ≤ x₁ ∧ x₁ < x₂ ∧ ∀ (x₃ : ℝ) (r : Multiset ℝ), (∀ z ∈ r, 0 ≤ z) →
        x₂ < x₃ → ¬ Φ (x₂ ::ₘ x₂ ::ₘ r) < Φ (x₁ ::ₘ x₃ ::ₘ r))
    (hrepl : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ k : ℕ, 0 < k → Φ (k • m) = Φ m)
    {κ : ℝ} (hκ : 0 < κ) (hone : ∀ x : ℝ, 0 ≤ x → Φ {x} = κ * x) :
    ∃ κ' ξ : ℝ, 0 < κ' ∧ 0 < ξ ∧ ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) →
      Φ m = -κ' * Real.logb 2 ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / Multiset.card m) := by
  have hdiag : ∀ N : ℕ, 0 < N → ∀ u : ℝ, 0 ≤ u → Φ (Multiset.replicate N u) = κ * u :=
    fun N hN u hu => by
      rw [← Multiset.nsmul_singleton, hrepl {u} (Multiset.singleton_ne_zero u)
        (fun z hz => by rw [Multiset.mem_singleton.1 hz]; exact hu) N hN, hone u hu]
  have hform : ∀ N : ℕ, 3 ≤ N → ∃ ξ : ℝ, 0 < ξ ∧ ∀ m : Multiset ℝ, Multiset.card m = N →
      (∀ x ∈ m, 0 ≤ x) →
      Φ m = -(κ / ξ) * Real.logb 2 ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / N) :=
    fun N hN => pRound_formMeanN hQ1 hmono hcont hind hlam hN
      (fun m m' k hm hm' => hshiftEq m m' k (hm.trans hm'.symm)) hsel (hdiag N (by omega))
  choose! ξs hξs hformξ using hform
  have hSn : ∀ (ξ : ℝ) (k : ℕ) (m : Multiset ℝ),
      ((k • m).map fun x => (2 : ℝ) ^ (-(ξ * x))).sum
        = k * (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := fun ξ k m => by
    rw [Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]
  have hnsp : ∀ (m : Multiset ℝ) (k : ℕ), (∀ x ∈ m, 0 ≤ x) → ∀ x ∈ k • m, 0 ≤ x :=
    fun m k hp x hx => hp x (Multiset.mem_of_mem_nsmul hx)
  -- the rates agree: `ξ_{3n} = ξ_3`
  have hagree : ∀ n : ℕ, 0 < n → ξs (3 * n) = ξs 3 := by
    intro n hn
    refine pRound_xi_unique hκ (hξs _ (by omega)) (hξs 3 le_rfl) two_pos
      (show (2 : ℝ) < 3 by norm_num) fun j => ?_
    set m₃ : Multiset ℝ := (j : ℝ) ::ₘ Multiset.replicate 2 0 with hm₃d
    have hm₃ : Multiset.card m₃ = 3 := by simp [hm₃d]
    have hp₃ : ∀ x ∈ m₃, 0 ≤ x := fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact Nat.cast_nonneg j
      · rw [Multiset.eq_of_mem_replicate hx]
    have hm₃0 : m₃ ≠ 0 := Multiset.cons_ne_zero
    have hS : ∀ ξ : ℝ, (m₃.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum = (2 : ℝ) ^ (-(ξ * j)) + 2 :=
      fun ξ => by simp [hm₃d]; norm_num
    have e₁ := hformξ (3 * n) (by omega) (n • m₃) (by rw [Multiset.card_nsmul, hm₃]; ring)
      (hnsp m₃ n hp₃)
    have e₂ := hformξ 3 le_rfl m₃ hm₃ hp₃
    rw [hrepl m₃ hm₃0 hp₃ n hn, hSn, hS] at e₁
    rw [hS] at e₂
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show (n : ℝ) * ((2 : ℝ) ^ (-(ξs (3 * n) * j)) + 2) / ((3 * n : ℕ) : ℝ)
        = ((2 : ℝ) ^ (-(ξs (3 * n) * j)) + 2) / 3 by push_cast; field_simp] at e₁
    rw [← e₁, e₂]
    norm_num
  refine ⟨κ / ξs 3, ξs 3, div_pos hκ (hξs 3 le_rfl), hξs 3 le_rfl, fun m hm hp => ?_⟩
  have hn : 0 < Multiset.card m := Multiset.card_pos.2 hm
  have e := hformξ (3 * Multiset.card m) (by omega) (3 • m) (by rw [Multiset.card_nsmul])
    (hnsp m 3 hp)
  rw [hrepl m hm hp 3 (by norm_num), hSn, hagree _ hn] at e
  rw [e]
  have hc : (0 : ℝ) < Multiset.card m := by exact_mod_cast hn
  congr 2
  push_cast
  field_simp

end MeanAnalytic

/-! ### The model steps -/

section MeanModel

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ}

/-- **(P1b) on the realised profiles**: `k` copies of a realised profile have its aggregate.

* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `P`: the present aggregate power object (level P) on the Round domain over ℝ (implicit)
* `hP1b`: (P1b) for `I` and `P` on the Round domain
* `hreal`: every non-empty profile `m` in `[0, ∞)` is realised with the aggregate `pRoundF I P m`
* `m`: the profile (implicit)
* `hm`: `m ≠ 0`
* `hp`: every entry of `m` is at least 0
* `k`: the number of copies (implicit)
* `hk`: `0 < k`

The result is `pRoundF I P (k • m) = pRoundF I P m`. -/
theorem pRoundF_nsmul (hP1b : AxiomP1b I P (roundDomain ℝ))
    (hreal : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) →
      PPAt I P (roundDomain ℝ) m (pRoundF I P m))
    {m : Multiset ℝ} (hm : m ≠ 0) (hp : ∀ x ∈ m, 0 ≤ x) {k : ℕ} (hk : 0 < k) :
    pRoundF I P (k • m) = pRoundF I P m := by
  have hkm : k • m ≠ 0 := fun h0 => by
    have := congrArg Multiset.card h0
    rw [Multiset.card_nsmul, Multiset.card_zero] at this
    exact absurd this (Nat.mul_pos hk (Multiset.card_pos.2 hm)).ne'
  exact hP1b (k • m) m _ _ hkm hm (by rw [Multiset.card_nsmul, smul_smul, mul_comm])
    (hreal _ hkm fun x hx => hp x (Multiset.mem_of_mem_nsmul hx)) (hreal m hm hp)

/-- **(P5-S) on the realised profiles** (`notes/phase-a-ptl-findings.md`, Section 6.2, the shift
of the mean form): the shift of every entry by `λ ld k` keeps the strict order of the aggregates
of two profiles of one size in `[0, ∞)`. The two profiles are realised at the nodes 0 and 1 of
one chain model (`chain_realised`), as (P5-S) compares two states of one model; the static
component is R4 with all humans in `k` goals (`staticModel`), and with (I7-S) the product adds
`λ ld k` to every power (`firstP_static_shift`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `P`: the present aggregate power object (level P) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hsum`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `h7`: (I7-S) for `I` on the Round domain
* `hP1`: (P1a) for `I` and `P` on the Round domain
* `hP5`: (P5-S) for `P` on the Round domain
* `m`: the first profile
* `m'`: the second profile
* `k`: the number of goals of the static component
* `hm`: `m ≠ 0`
* `hp`: every entry of `m` is at least 0
* `hp'`: every entry of `m'` is at least 0
* `hcard`: `m` and `m'` have the same size
* `hk`: `1 ≤ k`
* `hlt`: `pRoundF I P m < pRoundF I P m'`

The result is `Φ(m + λ ld k) < Φ(m' + λ ld k)` for `Φ = pRoundF I P`. -/
theorem pRoundF_shiftLt (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hlam : 0 < lam) (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hP5 : AxiomP5S P (roundDomain ℝ)) (m m' : Multiset ℝ) (k : ℕ) (hm : m ≠ 0)
    (hp : ∀ x ∈ m, 0 ≤ x) (hp' : ∀ x ∈ m', 0 ≤ x)
    (hcard : Multiset.card m = Multiset.card m') (hk : 1 ≤ k)
    (hlt : pRoundF I P m < pRoundF I P m') :
    pRoundF I P (m.map (· + lam * Real.logb 2 k))
      < pRoundF I P (m'.map (· + lam * Real.logb 2 k)) := by
  obtain ⟨n, xs, rfl⟩ := pRound_point hm
  have hm' : Multiset.card m' = n + 1 := by rw [← hcard]; simp
  obtain ⟨xs', rfl⟩ := pRound_exists_point hm'
  have hxs : ∀ h, 0 ≤ xs h := fun h => hp _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val h))
  have hxs' : ∀ h, 0 ≤ xs' h := fun h =>
    hp' _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val h))
  have hk0 : 0 < k := hk
  have hM₂ := staticModel_wf (K := ℝ) (n + 1) hk0
  have hst := staticModel_isStatic ℝ (n + 1) k
  have hgc : (staticModel ℝ (n + 1) k).GoalCountIs (List.finRange (n + 1)) () k :=
    fun h _ => staticModel_goalCount ℝ (n + 1) k h
  set ys : ℕ → Fin (n + 1) → ℝ := fun u => if u = 0 then xs else xs' with hys
  obtain ⟨vss, -, hA₁, -, -, hI, -⟩ := chain_realised h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum n 2
    ys (fun u _ h => by by_cases hu : u = 0 <;> simp [hys, hu, hxs h, hxs' h]) fun _ => 0
  set M := chainModel n 2 vss (fun _ => 0) (gacInv C) with hM
  have hP := RoundModel.prodStatic_wf _ _ hA₁.1 hM₂
  have hAP : Adm (roundDomain ℝ) (M.prodStatic (staticModel ℝ (n + 1) k))
      (RoundModel.staticPolicy unitPolicy) := ⟨hP, staticPolicy_isPolicy _ hA₁.2⟩
  have key : ∀ (u : ℕ) (zs : Fin (n + 1) → ℝ),
      (∀ h, I.val M unitPolicy h (.node u) = zs h) →
      pRoundF I P (Finset.univ.val.map zs)
        = P.val M unitPolicy (List.finRange (n + 1)) (.node u) ∧
      pRoundF I P ((Finset.univ.val.map zs).map (· + lam * Real.logb 2 k))
        = P.val (M.prodStatic (staticModel ℝ (n + 1) k)) (RoundModel.staticPolicy unitPolicy)
          (List.finRange (n + 1)) (.node u, ()) := by
    intro u zs hz
    refine ⟨pRoundF_eq hP1 ⟨_, _, _, _, _, M, unitPolicy, List.finRange (n + 1), .node u, hA₁,
      List.nodup_finRange _, by simp, pRound_ipProfile _ _ _ hz, rfl⟩,
      pRoundF_eq hP1 ⟨_, _, _, _, _, _, _, List.finRange (n + 1), (.node u, ()), hAP,
        List.nodup_finRange _, by simp, ?_, rfl⟩⟩
    rw [Multiset.map_map]
    refine pRound_ipProfile _ _ _ fun h => ?_
    rw [firstP_static_shift h2 h3 hφ0 hφ1 hsum h7 hA₁ hM₂ hst hP h (.node u) (),
      staticModel_goalCount, hz h]
    rfl
  obtain ⟨e₀, e₀'⟩ := key 0 xs fun h => by simpa [hys] using hI 0 (by norm_num) h
  obtain ⟨e₁, e₁'⟩ := key 1 xs' fun h => by simpa [hys] using hI 1 (by norm_num) h
  rw [e₀, e₁] at hlt
  rw [e₀', e₁']
  exact hP5 M unitPolicy _ (List.finRange (n + 1)) (.node 0) (.node 1) () k hA₁ hM₂ hst hP
    (List.nodup_finRange _) (by simp) hgc hlt

end MeanModel

/-! ### The counter-model to `FirstTheoremPRoundMean`, and necessity -/

section MeanCounter

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- **(P7a) holds emptily for every aggregate** under `IPLogForm`, (C2a), (C3), (C4a) and (C5a):
every realised individual power is at least 0 (`firstP_ppAt_nonneg`), so with the witnesses
`x₁ = −1` and `x₂ = 0` no realised profile has the entry `x₁`. So (P7a) selects nothing, and
`FirstTheoremPRoundMean` is false (`firstPRoundMean_counter`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `P`: the present aggregate power object (level P) on the Round domain over ℝ

The result is `AxiomP7a I P (roundDomain ℝ)`. -/
theorem pRound_axiomP7a (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hlog : IPLogForm C I (roundDomain ℝ)) (P : RoundPPObject ℝ) :
    AxiomP7a I P (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, -, hφm, hφ0, hφ1, hsum⟩ := hlog
  refine ⟨-1, 0, by norm_num, fun x₃ r v v' _ _ hv' => absurd
    (firstP_ppAt_nonneg h2 h3 h4 h5 hlam hφm hφ0 hφ1 hsum hv' (-1) (Multiset.mem_cons_self _ _))
    (by norm_num)⟩

/-- **The arithmetic mean of the individual powers** (the counter-model to
`FirstTheoremPRoundMean`): `outerSumPP` with `e = id` and `H n S = S / n`.

* `I`: the individual power object (level I) on the Round domain over ℝ

The result is a present aggregate power object on the Round domain over ℝ. -/
noncomputable def pRoundMeanPP (I : RoundIPObject ℝ) : RoundPPObject ℝ :=
  outerSumPP I id fun n S => S / n

/-- the aggregate of a realised profile under `pRoundMeanPP`: the mean of its entries.

* `I`: the individual power object (level I) (implicit)
* `𝒟`: the domain (implicit)
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `h`: `PPAt I (pRoundMeanPP I) 𝒟 m v`

The result is `v = (∑_{x ∈ m} x) / card m` and `m ≠ 0`. -/
theorem pRoundMeanPP_ppAt {𝒟 : RoundDomain ℝ} {m : Multiset ℝ} {v : ℝ}
    (h : PPAt I (pRoundMeanPP I) 𝒟 m v) : v = m.sum / Multiset.card m ∧ m ≠ 0 := by
  obtain ⟨h1, h2⟩ := outerSumPP_ppAt h
  exact ⟨by rw [h1, Multiset.map_id], h2⟩

/-- **`pRoundMeanPP` satisfies (P2a)**: the mean is strictly increasing in each entry and
continuous.

* `I`: the individual power object (level I) (implicit)
* `𝒟`: the domain (implicit)

The result is `AxiomP2a I (pRoundMeanPP I) 𝒟`. -/
theorem pRoundMeanPP_axiomP2a {𝒟 : RoundDomain ℝ} : AxiomP2a I (pRoundMeanPP I) 𝒟 := by
  refine ⟨fun r x y v w hv hw hxy => ?_, fun m v hmv ε hε => ?_⟩
  · rw [(pRoundMeanPP_ppAt hv).1, (pRoundMeanPP_ppAt hw).1]
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have : (0 : ℝ) < ((Multiset.card r + 1 : ℕ) : ℝ) := by positivity
    exact (div_lt_div_iff_of_pos_right this).2 (by linarith)
  · obtain ⟨hv, hm0⟩ := pRoundMeanPP_ppAt hmv
    have hc : (0 : ℝ) < Multiset.card m := by exact_mod_cast Multiset.card_pos.2 hm0
    obtain ⟨δ, hδ, hδS⟩ := firstP_sum_cont (g := id) (S := univ) continuousOn_id
      (fun _ _ => mem_univ _) (mul_pos hε hc)
    refine ⟨δ, hδ, fun m' v' hm' hn => ?_⟩
    obtain ⟨hv', -⟩ := pRoundMeanPP_ppAt hm'
    have hcard : Multiset.card m' = Multiset.card m := by
      obtain ⟨xs, ys, rfl, rfl, hl⟩ := hn
      simp [hl.length_eq]
    have hb := hδS m' hn fun _ _ => mem_univ _
    rw [Multiset.map_id, Multiset.map_id] at hb
    rw [hv, hv', hcard, ← sub_div, abs_div, abs_of_pos hc, div_lt_iff₀ hc]
    exact hb

/-- **`pRoundMeanPP` satisfies (P3a)**: of two profiles of one size with a common entry, the one
with the larger sum of the other entries has the larger mean, whatever the common entry.

* `I`: the individual power object (level I) (implicit)
* `𝒟`: the domain (implicit)

The result is `AxiomP3a I (pRoundMeanPP I) 𝒟`. -/
theorem pRoundMeanPP_axiomP3a {𝒟 : RoundDomain ℝ} : AxiomP3a I (pRoundMeanPP I) 𝒟 := by
  intro r₁ r₂ z z' v₁ v₂ v₁' v₂' hc h₁ h₂ h₁' h₂'
  rw [(pRoundMeanPP_ppAt h₁).1, (pRoundMeanPP_ppAt h₂).1, (pRoundMeanPP_ppAt h₁').1,
    (pRoundMeanPP_ppAt h₂').1]
  simp only [Multiset.card_cons, Multiset.sum_cons, hc]
  have : (0 : ℝ) < ((Multiset.card r₂ + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_div_iff_of_pos_right this, div_lt_div_iff_of_pos_right this]
  constructor <;> intro h <;> linarith

/-- **`pRoundMeanPP` satisfies (P1b)**: profiles with the same relative frequencies have the same
mean.

* `I`: the individual power object (level I) (implicit)
* `𝒟`: the domain (implicit)

The result is `AxiomP1b I (pRoundMeanPP I) 𝒟`. -/
theorem pRoundMeanPP_axiomP1b {𝒟 : RoundDomain ℝ} : AxiomP1b I (pRoundMeanPP I) 𝒟 := by
  intro m m' v v' hm hm' hc hv hv'
  rw [(pRoundMeanPP_ppAt hv).1, (pRoundMeanPP_ppAt hv').1]
  have e := congrArg Multiset.sum hc
  rw [Multiset.sum_nsmul, Multiset.sum_nsmul, nsmul_eq_mul, nsmul_eq_mul] at e
  have h1 : (0 : ℝ) < Multiset.card m := by exact_mod_cast Multiset.card_pos.2 hm
  have h2 : (0 : ℝ) < Multiset.card m' := by exact_mod_cast Multiset.card_pos.2 hm'
  rw [div_eq_div_iff h1.ne' h2.ne']
  linear_combination e

/-- **`pRoundMeanPP` satisfies (P8-S)**, with (I7-S): for one human the mean is the power, which
(I7-S) adds over a product with a static model (`outerSumPP_axiomP8S`).

* `I`: the individual power object (level I) (implicit)
* `𝒟`: the domain (implicit)
* `h7`: (I7-S) for `I` on `𝒟`

The result is `AxiomP8S (pRoundMeanPP I) 𝒟`. -/
theorem pRoundMeanPP_axiomP8S {𝒟 : RoundDomain ℝ} (h7 : AxiomI7S I 𝒟) :
    AxiomP8S (pRoundMeanPP I) 𝒟 :=
  outerSumPP_axiomP8S (A := univ) (fun _ _ _ _ _ => mem_univ _) h7 fun x _ y _ => by simp

/-- **`pRoundMeanPP` satisfies (P5-S)**, with (I7-S): a static component in which every counted
human lies in `k` goals adds `λ ld k` to every power (`firstP_static_shift`), so to the mean.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hsum`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `h7`: (I7-S) for `I` on the Round domain

The result is `AxiomP5S (pRoundMeanPP I) (roundDomain ℝ)`. -/
theorem pRoundMeanPP_axiomP5S (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) : AxiomP5S (pRoundMeanPP I) (roundDomain ℝ) := by
  intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s s' t₂ k hA₁ hM₂ hst hP _ hne hk hlt
  have hl : (0 : ℝ) < who.length := by exact_mod_cast List.length_pos_of_ne_nil hne
  have e : ∀ s₀ : St₁, (pRoundMeanPP I).val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁)
      who (s₀, t₂) = (pRoundMeanPP I).val M₁ π₁ who s₀ + lam * Real.logb 2 k := by
    intro s₀
    simp only [pRoundMeanPP, outerSumPP, id]
    rw [show who.map (fun h => I.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h (s₀, t₂))
        = who.map (fun h => I.val M₁ π₁ h s₀ + lam * Real.logb 2 k) from
        List.map_congr_left fun h hh => by
          rw [firstP_static_shift h2 h3 hφ0 hφ1 hsum h7 hA₁ hM₂ hst hP h s₀ t₂, hk h hh],
      List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul]
    field_simp
  rw [e, e]
  linarith

/-- **`pRoundMeanPP` does not have `PPLogMeanForm`**: the profiles `{1}` and `{0, 2}` are realised
(`profileN_ppAt`, X4) and both have the mean 1. The form would give `κ ξ = 1` at `{1}`, and then
`ld ((1 + q²) / 2) = ld q` at `{0, 2}`, with `q = 2^(−ξ) < 1`; but `q < (1 + q²) / 2`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain

The result is `¬ PPLogMeanForm I (pRoundMeanPP I) (roundDomain ℝ)`. -/
theorem pRoundMeanPP_not_logMeanForm (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hlog : IPLogForm C I (roundDomain ℝ)) :
    ¬ PPLogMeanForm I (pRoundMeanPP I) (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hsum⟩ := hlog
  rintro ⟨κ, ξ, hκ, hξ, hf⟩
  obtain ⟨v₁, h₁⟩ := profileN_ppAt h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum (pRoundMeanPP I)
    (m := {1}) (Multiset.singleton_ne_zero 1) (by simp)
  obtain ⟨v₂, h₂⟩ := profileN_ppAt h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum (pRoundMeanPP I)
    (m := (0 : ℝ) ::ₘ {2}) Multiset.cons_ne_zero (fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · rw [Multiset.mem_singleton.1 hx]; norm_num)
  have e₁ := hf _ _ h₁
  have e₂ := hf _ _ h₂
  rw [(pRoundMeanPP_ppAt h₁).1] at e₁
  rw [(pRoundMeanPP_ppAt h₂).1] at e₂
  set q : ℝ := (2 : ℝ) ^ (-ξ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hξ)
  have hq2 : (2 : ℝ) ^ (-(ξ * 2)) = q ^ 2 := by
    rw [show -(ξ * 2) = -ξ * 2 by ring, Real.rpow_mul zero_le_two, Real.rpow_two]
  simp only [Multiset.sum_singleton, Multiset.card_singleton, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.card_cons, Multiset.map_cons, Nat.cast_one, div_one, mul_one,
    mul_zero, neg_zero, Real.rpow_zero, hq2] at e₁ e₂
  rw [← hq] at e₁
  norm_num at e₂
  have hlt : q < (1 + q ^ 2) / 2 := by nlinarith [sq_pos_of_pos (sub_pos.2 hq1)]
  have := Real.logb_lt_logb one_lt_two hq0 hlt
  nlinarith

/-- **The counter-model to `FirstTheoremPRoundMean`**: under `IPLogForm`, (C2a), (C3), (C4a),
(C5a) and (I7-S), the arithmetic mean `pRoundMeanPP I` satisfies the hypotheses of
`FirstTheoremPRoundMean` on the level P, with (P7a) for the disjunction (which holds emptily,
`pRound_axiomP7a`), and does not have `PPLogMeanForm` (`pRoundMeanPP_not_logMeanForm`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain

The result is that `pRoundMeanPP I` satisfies (P1a), (P2a), (P8-S), (P1b), (P3a), (P5-S) and
(P7a) and does not have `PPLogMeanForm`. -/
theorem firstPRoundMean_counter (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hlog : IPLogForm C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) :
    AxiomP1a I (pRoundMeanPP I) (roundDomain ℝ) ∧ AxiomP2a I (pRoundMeanPP I) (roundDomain ℝ) ∧
      AxiomP8S (pRoundMeanPP I) (roundDomain ℝ) ∧ AxiomP1b I (pRoundMeanPP I) (roundDomain ℝ) ∧
      AxiomP3a I (pRoundMeanPP I) (roundDomain ℝ) ∧ AxiomP5S (pRoundMeanPP I) (roundDomain ℝ) ∧
      AxiomP7a I (pRoundMeanPP I) (roundDomain ℝ) ∧
      ¬ PPLogMeanForm I (pRoundMeanPP I) (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hsum⟩ := id hlog
  exact ⟨outerSumPP_axiomP1a, pRoundMeanPP_axiomP2a, pRoundMeanPP_axiomP8S h7,
    pRoundMeanPP_axiomP1b, pRoundMeanPP_axiomP3a, pRoundMeanPP_axiomP5S h2 h3 hφ0 hφ1 hsum h7,
    pRound_axiomP7a h2 h3 h4 h5 hlog _, pRoundMeanPP_not_logMeanForm h2 h3 h4 h5 hlog⟩

/-- **`outerSumPP` with `e x = 2^(−ξ x)`, `ξ > 0`, satisfies (P7a) at realised powers**
(`AxiomP7aNonneg`) if every `H n`, `n > 0`, is strictly decreasing on `(0, ∞)`: the witnesses
are the powers 0 and `1 / ξ`, as for `outerSumPP_axiomP7a`. With `firstPRoundMean_necessity`,
the log-mean form `logMeanPP` meets the hypotheses of `FirstTheoremPRoundMeanNonneg`.

* `I`: the individual power object (level I) (implicit)
* `H`: the outer functions `H n` of the aggregate (implicit)
* `ξ`: the rate (implicit)
* `hξ`: `0 < ξ`
* `hHm`: every `H n`, `n > 0`, is strictly decreasing on `(0, ∞)`
* `𝒟`: the domain (implicit)

The result is `AxiomP7aNonneg I (outerSumPP I (fun x => 2^(−ξ x)) H) 𝒟`. -/
theorem outerSumPP_axiomP7aNonneg {H : ℕ → ℝ → ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (hHm : ∀ n, 0 < n → StrictAntiOn (H n) (Ioi 0)) {𝒟 : RoundDomain ℝ} :
    AxiomP7aNonneg I (outerSumPP I (fun x => (2 : ℝ) ^ (-(ξ * x))) H) 𝒟 := by
  refine ⟨0, 1 / ξ, le_rfl, by positivity, fun x₃ r v v' _ hv hv' hlt => ?_⟩
  rw [(outerSumPP_ppAt hv).1, (outerSumPP_ppAt hv').1] at hlt
  simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at hlt
  have e₂ : (2 : ℝ) ^ (-(ξ * (1 / ξ))) = 1 / 2 := by
    rw [mul_one_div_cancel hξ.ne', Real.rpow_neg_one]; norm_num
  have e₀ : (2 : ℝ) ^ (-(ξ * 0)) = 1 := by simp
  rw [e₂, e₀] at hlt
  have hR : 0 ≤ (r.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum :=
    Multiset.sum_nonneg fun y hy => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
      exact (Real.rpow_pos_of_pos two_pos _).le
  have h₃ := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-(ξ * x₃))
  have := hHm (Multiset.card r + 1 + 1) (Nat.succ_pos _)
    (mem_Ioi.2 (show (0 : ℝ) < 1 / 2 + (1 / 2 + _) by linarith))
    (mem_Ioi.2 (show (0 : ℝ) < 1 + ((2 : ℝ) ^ (-(ξ * x₃)) + _) by linarith))
    (show (1 : ℝ) / 2 + (1 / 2 + (r.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
      < 1 + ((2 : ℝ) ^ (-(ξ * x₃)) + (r.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum) by linarith)
  linarith

end MeanCounter

/-! ### The repaired first theorem of the level P, mean form -/

/-- **First theorem of the level P, mean form, with (P7a) at realised powers** (added beside the
false claim `FirstTheoremPRoundMean` under ruling 112; `notes/phase-a-ptl-findings.md`,
Section 6.2, many humans): the hypotheses of `FirstTheoremPOne`, with (P1b), (P3a), (P5-S), and
(P6a) or (P7a) with the lower witness at least 0 (`AxiomP7aNonneg`), give `PPLogMeanForm`.
Status [proved in Lean, standard axioms only]: `firstTheoremPRoundMeanNonneg` below.

The claim has no parameters. Inside it, the named hypotheses Q1 (`QuasiArithRepSeq`) and Q3
(`AdditiveOuter`) are arguments (rule 8a); for every capability object `C`, individual power
object `I` and aggregate `P` on the Round domain `roundDomain ℝ`, the hypotheses are those of
`FirstTheoremIPRound` ((C1a)–(C6a), (I1a)–(I4a)), (I7-S), (P1a), (P2a), (P8-S), (P1b), (P3a),
(P5-S), and (P6a) or (P7a) at realised powers.

The result is that proposition: under them, `P` has `PPLogMeanForm` on the Round domain. -/
def FirstTheoremPRoundMeanNonneg : Prop :=
  QuasiArithRepSeq → AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) →
    AxiomP1a I P (roundDomain ℝ) → AxiomP2a I P (roundDomain ℝ) →
    AxiomP8S P (roundDomain ℝ) → AxiomP1b I P (roundDomain ℝ) →
    AxiomP3a I P (roundDomain ℝ) → AxiomP5S P (roundDomain ℝ) →
    (AxiomP6a I P (roundDomain ℝ) ∨ AxiomP7aNonneg I P (roundDomain ℝ)) →
    PPLogMeanForm I P (roundDomain ℝ)

/-- **`FirstTheoremPRoundMeanNonneg` holds** (proved in Lean): `firstTheoremIPRound` gives
`IPLogForm`, `firstTheoremPOne` the one-human aggregate `κ x`; the aggregate as a function of the
profile (`pRoundF`) has the properties of `pRound_logMean` by (P2a), (P3a), (P5-S)
(`pRoundF_shiftLt` with `pRound_shiftLe`), (P6a) or (P7a) at realised powers, and (P1b)
(`pRoundF_nsmul`); every non-empty profile in `[0, ∞)` is realised (`profileN_ppAt`, X4).
(C1a) and (C6a) are not used.

The theorem has no parameters; it proves the claim `FirstTheoremPRoundMeanNonneg`, whose
hypotheses are named there. -/
theorem firstTheoremPRoundMeanNonneg : FirstTheoremPRoundMeanNonneg := by
  intro hQ1 hAO C I P h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7 hP1 hP2 hP8 hP1b hP3 hP5 hsel
  obtain ⟨κ, hκ, hone⟩ :=
    firstTheoremPOne hQ1 hAO C I P h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7 hP1 hP2 hP8
  obtain ⟨⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hsum⟩, -⟩ :=
    firstTheoremIPRound hQ1 hAO C I h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7
  have hreal : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) →
      PPAt I P (roundDomain ℝ) m (pRoundF I P m) := fun m hm hp =>
    pRoundF_ppAt (profileN_ppAt h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum P hm hp)
  have hcons : ∀ (x : ℝ) (r : Multiset ℝ), 0 ≤ x → (∀ z ∈ r, 0 ≤ z) → ∀ z ∈ x ::ₘ r, 0 ≤ z :=
    fun x r hx hr z hz => by
      rcases Multiset.mem_cons.1 hz with rfl | hz
      · exact hx
      · exact hr z hz
  have hmono : ∀ (r : Multiset ℝ) (x y : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ x → x < y →
      pRoundF I P (x ::ₘ r) < pRoundF I P (y ::ₘ r) := fun r x y hr hx hxy =>
    hP2.1 r x y _ _ (hreal _ (Multiset.cons_ne_zero) (hcons x r hx hr))
      (hreal _ (Multiset.cons_ne_zero) (hcons y r (hx.trans hxy.le) hr)) hxy
  have hcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' →
        |pRoundF I P m' - pRoundF I P m| < ε := fun m hm hp ε hε => by
    obtain ⟨δ, hδ, H⟩ := hP2.2 m _ (hreal m hm hp) ε hε
    exact ⟨δ, hδ, fun m' hm' hp' hn => H m' _ (hreal m' hm' hp') hn⟩
  have hc0 : ∀ k : ℕ, 1 ≤ k → 0 ≤ lam * Real.logb 2 k := fun k hk =>
    mul_nonneg hlam.le (Real.logb_nonneg one_lt_two (by exact_mod_cast hk))
  have hshiftEq : ∀ (m m' : Multiset ℝ) (k : ℕ), Multiset.card m = Multiset.card m' →
      (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) → 1 ≤ k → pRoundF I P m = pRoundF I P m' →
      pRoundF I P (m.map (· + lam * Real.logb 2 k))
        = pRoundF I P (m'.map (· + lam * Real.logb 2 k)) := by
    intro m m' k hc hp hp' hk e
    by_cases hm : m = 0
    · have hm' : m' = 0 := Multiset.card_eq_zero.1 (by rw [← hc, hm, Multiset.card_zero])
      rw [hm, hm']
    have hm' : m' ≠ 0 := fun h0 => hm (Multiset.card_eq_zero.1 (by rw [hc, h0, Multiset.card_zero]))
    have hlt : ∀ m₁ m₂ : Multiset ℝ, Multiset.card m₁ = Multiset.card m₂ → (∀ x ∈ m₁, 0 ≤ x) →
        (∀ x ∈ m₂, 0 ≤ x) → pRoundF I P m₁ < pRoundF I P m₂ →
        pRoundF I P (m₁.map (· + lam * Real.logb 2 k))
          < pRoundF I P (m₂.map (· + lam * Real.logb 2 k)) := by
      intro m₁ m₂ hc₁ hp₁ hp₂ hl
      have hm₁ : m₁ ≠ 0 := by
        rintro rfl
        have : m₂ = 0 := Multiset.card_eq_zero.1 (by rw [← hc₁, Multiset.card_zero])
        rw [this] at hl
        exact lt_irrefl _ hl
      exact pRoundF_shiftLt h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum i7 hP1 hP5 m₁ m₂ k hm₁ hp₁
        hp₂ hc₁ hk hl
    exact le_antisymm (pRound_shiftLe hmono hcont (hc0 k hk) hlt hc hp hp' hm' e)
      (pRound_shiftLe hmono hcont (hc0 k hk) hlt hc.symm hp' hp hm e.symm)
  have hsel' : (∀ (r : Multiset ℝ) (x y δ : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ y → y < x → 0 < δ →
        y + δ ≤ x - δ → pRoundF I P (x ::ₘ y ::ₘ r)
          < pRoundF I P ((x - δ) ::ₘ (y + δ) ::ₘ r)) ∨
      ∃ x₁ x₂ : ℝ, 0 ≤ x₁ ∧ x₁ < x₂ ∧ ∀ (x₃ : ℝ) (r : Multiset ℝ), (∀ z ∈ r, 0 ≤ z) →
        x₂ < x₃ → ¬ pRoundF I P (x₂ ::ₘ x₂ ::ₘ r) < pRoundF I P (x₁ ::ₘ x₃ ::ₘ r) := by
    rcases hsel with h6 | ⟨x₁, x₂, hx₁, hx₁₂, h7⟩
    · refine Or.inl fun r x y δ hr hy hyx hδ hδ' => h6 r x y δ _ _ hyx hδ hδ'
        (hreal _ Multiset.cons_ne_zero (hcons _ _ (hy.trans hyx.le) (hcons _ _ hy hr)))
        (hreal _ Multiset.cons_ne_zero (hcons _ _ (by linarith) (hcons _ _ (by linarith) hr)))
    · have hx₂ : 0 ≤ x₂ := hx₁.trans hx₁₂.le
      exact Or.inr ⟨x₁, x₂, hx₁, hx₁₂, fun x₃ r hr hx₃ => h7 x₃ r _ _ hx₃
        (hreal _ Multiset.cons_ne_zero (hcons _ _ hx₂ (hcons _ _ hx₂ hr)))
        (hreal _ Multiset.cons_ne_zero (hcons _ _ hx₁ (hcons _ _ (hx₂.trans hx₃.le) hr)))⟩
  obtain ⟨κ', ξ, hκ', hξ, hform⟩ := pRound_logMean (Φ := pRoundF I P) hQ1 hmono hcont
    (fun r₁ r₂ z z' hc hr₁ hr₂ hz hz' => hP3 r₁ r₂ z z' _ _ _ _ hc
      (hreal _ Multiset.cons_ne_zero (hcons z r₁ hz hr₁))
      (hreal _ Multiset.cons_ne_zero (hcons z r₂ hz hr₂))
      (hreal _ Multiset.cons_ne_zero (hcons z' r₁ hz' hr₁))
      (hreal _ Multiset.cons_ne_zero (hcons z' r₂ hz' hr₂)))
    hlam hshiftEq hsel' (fun m hm hp k hk => pRoundF_nsmul hP1b hreal hm hp hk) hκ
    (fun x hx => hone x _ (hreal {x} (Multiset.singleton_ne_zero x) fun z hz => by
      rw [Multiset.mem_singleton.1 hz]; exact hx))
  refine ⟨κ', ξ, hκ', hξ, fun m v hmv => ?_⟩
  rw [← pRoundF_eq hP1 hmv]
  exact hform m (pRound_ppAt_ne hmv)
    (firstP_ppAt_nonneg h2 h3 h4 h5 hlam hφm hφ0 hφ1 hsum hmv)

end SafeAgents

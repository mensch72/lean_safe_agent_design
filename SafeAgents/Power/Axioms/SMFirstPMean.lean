import SafeAgents.Power.Axioms.FirstPRoundMean
import SafeAgents.Power.Axioms.SMMultiRace
import SafeAgents.Power.Axioms.SMFirstPOne

/-!
# The log-mean form of the level P on the SemiMarkov domain

Step Y7 of `notes/phase-a-g-semimarkov.md`, Section 6, with several counted humans: under Q1 for
sequences and for lotteries, Q3, the level C, (I1a) to (I4b), (I7-S), (P1a), (P2a), (P8-S),
(P1b), (P3a), (P5-S) and (P6a) or (P7a), every realised profile has the log-mean aggregate
`−κ ld ((1 / n) ∑ 2^(−ξ x))` (`SMMulti.logMeanForm`).  (C01) is not used.

* **The analytic steps** on a function `Φ` of the non-empty real profiles: `pLine_formAbove`
  applies the Round lemma `pRound_logMean` to `Φ` shifted by `c`, which gives the form on the
  profiles with entries at least `−c`; `pLine_logMean` glues the shifts, whose rates agree
  (`pRound_xi_unique`).  On this domain every real power is realised, so (P7a) is not idle: its
  witness `x₁` becomes `x₁ + c ≥ 0` after the shift.
* **The model steps**: the gadget `SMMulti.sit` with two roots realises two profiles of the same
  size, the static situation `SMMulti.statN N k` adds `λ ld k` to each power ((I7-S)), and (P5-S)
  keeps the order of the aggregates (`SMMulti.multiPair`); every non-empty real profile is
  realised (`SMMulti.realised`).
-/

namespace SafeAgents

open Set

/-! ### The analytic steps on the whole line -/

section LineAnalytic

/-- Shifting every entry of two near profiles by `−c` keeps them near.

* `δ`: the bound (implicit)
* `m`, `m'`: the profiles (implicit)
* `h`: `NearProfile δ m m'`
* `c`: the shift

The result is `NearProfile δ (m.map (· − c)) (m'.map (· − c))`. -/
theorem near_map_sub {δ : ℝ} {m m' : Multiset ℝ} (h : NearProfile δ m m') (c : ℝ) :
    NearProfile δ (m.map (· - c)) (m'.map (· - c)) := by
  obtain ⟨xs, ys, rfl, rfl, hn⟩ := h
  refine ⟨xs.map (· - c), ys.map (· - c), by simp, by simp, ?_⟩
  unfold NearList at hn ⊢
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact hn.imp fun x y hxy => by simpa using hxy

variable {Φ : Multiset ℝ → ℝ}

/-- **The log-mean form above `−c`**: with Q1, a function `Φ` of the real profiles that has the
properties that (P2a), (P3a), (P5-S), (P1b) and the one-human form give on the whole line, and
(P6a) or (P7a) with a witness `x₁ ≥ −c`, is `−(κ / ξ) ld ((1 / n) ∑ 2^(−ξ x))` on the non-empty
profiles with entries at least `−c`.  The Round lemma `pRound_logMean` applies to
`Ψ m = Φ (m − c) + κ c` on the profiles in `[0, ∞)`; its shifts keep equal values equal by
`pRound_shiftLe`, and `Ψ {x} = κ x` fixes the factor.

* `Φ`: the aggregate as a function of the profile (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hmono`: `Φ` is strictly increasing in one entry ((P2a))
* `hcont`: `Φ` is continuous at every non-empty profile, in the sense of `NearProfile` ((P2a))
* `hind`: the order of two profiles of one size with a common entry does not depend on that
  entry ((P3a))
* `lam`: the factor `λ` of the shifts `λ ld k` (implicit)
* `hlam`: `0 < λ`
* `hlt`: the shift of every entry by `λ ld k`, `k ≥ 1`, keeps the strict order of two profiles
  of one size ((P5-S))
* `c`: the shift (implicit)
* `hsel`: (P6a), or (P7a) with witnesses `−c ≤ x₁ < x₂`
* `hrepl`: `Φ (k • m) = Φ m` for every non-empty `m` and `k > 0` ((P1b))
* `κ`: the factor of the one-human aggregate (implicit)
* `hκ`: `0 < κ`
* `hone`: `Φ {x} = κ x` for every `x`

The result is the existence of `ξ > 0` with the form on the non-empty profiles above `−c`. -/
theorem pLine_formAbove (hQ1 : QuasiArithRepSeq)
    (hmono : ∀ (r : Multiset ℝ) (x y : ℝ), x < y → Φ (x ::ₘ r) < Φ (y ::ₘ r))
    (hcont : ∀ m : Multiset ℝ, m ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → NearProfile δ m m' → |Φ m' - Φ m| < ε)
    (hind : ∀ (r₁ r₂ : Multiset ℝ) (z z' : ℝ), Multiset.card r₁ = Multiset.card r₂ →
      (Φ (z ::ₘ r₁) < Φ (z ::ₘ r₂) ↔ Φ (z' ::ₘ r₁) < Φ (z' ::ₘ r₂)))
    {lam : ℝ} (hlam : 0 < lam)
    (hlt : ∀ (m m' : Multiset ℝ) (k : ℕ), Multiset.card m = Multiset.card m' → 1 ≤ k →
      Φ m < Φ m' → Φ (m.map (· + lam * Real.logb 2 k)) < Φ (m'.map (· + lam * Real.logb 2 k)))
    {c : ℝ}
    (hsel : (∀ (r : Multiset ℝ) (x y δ : ℝ), y < x → 0 < δ → y + δ ≤ x - δ →
        Φ (x ::ₘ y ::ₘ r) < Φ ((x - δ) ::ₘ (y + δ) ::ₘ r)) ∨
      ∃ x₁ x₂ : ℝ, -c ≤ x₁ ∧ x₁ < x₂ ∧ ∀ (x₃ : ℝ) (r : Multiset ℝ), x₂ < x₃ →
        ¬ Φ (x₂ ::ₘ x₂ ::ₘ r) < Φ (x₁ ::ₘ x₃ ::ₘ r))
    (hrepl : ∀ m : Multiset ℝ, m ≠ 0 → ∀ k : ℕ, 0 < k → Φ (k • m) = Φ m)
    {κ : ℝ} (hκ : 0 < κ) (hone : ∀ x : ℝ, Φ {x} = κ * x) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, -c ≤ x) →
      Φ m = -(κ / ξ) * Real.logb 2
        ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / Multiset.card m) := by
  set Ψ : Multiset ℝ → ℝ := fun m => Φ (m.map (· - c)) + κ * c with hΨ
  have hmc : ∀ (x : ℝ) (r : Multiset ℝ), (x ::ₘ r).map (· - c) = (x - c) ::ₘ r.map (· - c) :=
    fun x r => Multiset.map_cons _ _ _
  have hshift : ∀ (m : Multiset ℝ) (s : ℝ),
      (m.map (· + s)).map (· - c) = (m.map (· - c)).map (· + s) := by
    intro m s
    simp only [Multiset.map_map]
    congr 1
    funext x
    simp only [Function.comp]
    ring
  have hΨmono : ∀ (r : Multiset ℝ) (x y : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ x → x < y →
      Ψ (x ::ₘ r) < Ψ (y ::ₘ r) := by
    intro r x y _ _ hxy
    simp only [hΨ, hmc]
    linarith [hmono (r.map (· - c)) (x - c) (y - c) (by linarith)]
  have hΨcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ,
      0 < δ ∧ ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' →
        |Ψ m' - Ψ m| < ε := by
    intro m hm _ ε hε
    obtain ⟨δ, hδ, H⟩ := hcont (m.map (· - c)) (by simpa using hm) ε hε
    refine ⟨δ, hδ, fun m' hm' _ hn => ?_⟩
    have := H (m'.map (· - c)) (by simpa using hm') (near_map_sub hn c)
    simp only [hΨ]
    rwa [add_sub_add_right_eq_sub]
  have hΨind : ∀ (r₁ r₂ : Multiset ℝ) (z z' : ℝ), Multiset.card r₁ = Multiset.card r₂ →
      (∀ x ∈ r₁, 0 ≤ x) → (∀ x ∈ r₂, 0 ≤ x) → 0 ≤ z → 0 ≤ z' →
      (Ψ (z ::ₘ r₁) < Ψ (z ::ₘ r₂) ↔ Ψ (z' ::ₘ r₁) < Ψ (z' ::ₘ r₂)) := by
    intro r₁ r₂ z z' hc _ _ _ _
    simp only [hΨ, hmc, add_lt_add_iff_right]
    exact hind _ _ _ _ (by simpa using hc)
  have hΨlt : ∀ k : ℕ, 1 ≤ k → ∀ m m' : Multiset ℝ, Multiset.card m = Multiset.card m' →
      (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) → Ψ m < Ψ m' →
      Ψ (m.map (· + lam * Real.logb 2 k)) < Ψ (m'.map (· + lam * Real.logb 2 k)) := by
    intro k hk m m' hc _ _ h
    simp only [hΨ, hshift, add_lt_add_iff_right] at h ⊢
    exact hlt _ _ k (by simpa using hc) hk h
  have hΨeq : ∀ (m m' : Multiset ℝ) (k : ℕ), Multiset.card m = Multiset.card m' →
      (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) → 1 ≤ k → Ψ m = Ψ m' →
      Ψ (m.map (· + lam * Real.logb 2 k)) = Ψ (m'.map (· + lam * Real.logb 2 k)) := by
    intro m m' k hc hp hp' hk e
    rcases eq_or_ne m' 0 with rfl | hm'
    · rw [Multiset.card_zero, Multiset.card_eq_zero] at hc
      rw [hc]
    have hm : m ≠ 0 := by
      intro h
      rw [h, Multiset.card_zero, eq_comm, Multiset.card_eq_zero] at hc
      exact hm' hc
    have hs : 0 ≤ lam * Real.logb 2 k :=
      mul_nonneg hlam.le (Real.logb_nonneg one_lt_two (by exact_mod_cast hk))
    exact le_antisymm (pRound_shiftLe hΨmono hΨcont hs (hΨlt k hk) hc hp hp' hm' e)
      (pRound_shiftLe hΨmono hΨcont hs (hΨlt k hk) hc.symm hp' hp hm e.symm)
  have hΨsel : (∀ (r : Multiset ℝ) (x y δ : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ y → y < x → 0 < δ →
        y + δ ≤ x - δ → Ψ (x ::ₘ y ::ₘ r) < Ψ ((x - δ) ::ₘ (y + δ) ::ₘ r)) ∨
      ∃ x₁ x₂ : ℝ, 0 ≤ x₁ ∧ x₁ < x₂ ∧ ∀ (x₃ : ℝ) (r : Multiset ℝ), (∀ z ∈ r, 0 ≤ z) →
        x₂ < x₃ → ¬ Ψ (x₂ ::ₘ x₂ ::ₘ r) < Ψ (x₁ ::ₘ x₃ ::ₘ r) := by
    rcases hsel with h6 | ⟨x₁, x₂, hx₁, h12, h7⟩
    · left
      intro r x y δ _ _ hyx hδ hyx'
      simp only [hΨ, hmc, add_lt_add_iff_right]
      have := h6 (r.map (· - c)) (x - c) (y - c) δ (by linarith) hδ (by linarith)
      rwa [show x - c - δ = x - δ - c by ring, show y - c + δ = y + δ - c by ring] at this
    · right
      refine ⟨x₁ + c, x₂ + c, by linarith, by linarith, fun x₃ r _ h3 => ?_⟩
      simp only [hΨ, hmc, add_lt_add_iff_right, add_sub_cancel_right]
      exact h7 (x₃ - c) _ (by linarith)
  have hΨrepl : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ k : ℕ, 0 < k →
      Ψ (k • m) = Ψ m := by
    intro m hm _ k hk
    simp only [hΨ, Multiset.map_nsmul]
    rw [hrepl _ (by simpa using hm) k hk]
  have hΨone : ∀ x : ℝ, 0 ≤ x → Ψ {x} = κ * x := by
    intro x _
    simp only [hΨ, Multiset.map_singleton]
    rw [hone]
    ring
  obtain ⟨κ', ξ, -, hξ, hform⟩ :=
    pRound_logMean hQ1 hΨmono hΨcont hΨind hlam hΨeq hΨsel hΨrepl hκ hΨone
  have hκξ : κ' = κ / ξ := by
    have e := hform {1} (Multiset.singleton_ne_zero 1) (by simp)
    rw [hΨone 1 zero_le_one, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.card_singleton, Nat.cast_one, div_one,
      Real.logb_rpow two_pos (by norm_num)] at e
    rw [eq_div_iff hξ.ne']
    linarith
  refine ⟨ξ, hξ, fun m hm hc => ?_⟩
  have e := hform (m.map (· + c)) (by simpa using hm) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    linarith [hc y hy])
  have hmm : (m.map (· + c)).map (· - c) = m := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id m]
    congr 1
    funext x
    simp
  have hpos' : ∀ m' : Multiset ℝ, m' ≠ 0 → 0 < (m'.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
    intro m' hm'
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm'
    obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos two_pos _)
      (Multiset.sum_nonneg fun x hx => by
        obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
        exact (Real.rpow_pos_of_pos two_pos _).le)
  have hpos := hpos' m hm
  have hsum : ((m.map (· + c)).map fun x => (2 : ℝ) ^ (-(ξ * x))).sum
      = (2 : ℝ) ^ (-(ξ * c)) * (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
    rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp]
    rw [← Real.rpow_add two_pos]
    ring_nf
  have hn : (0 : ℝ) < Multiset.card m := by exact_mod_cast Multiset.card_pos.2 hm
  simp only [hΨ, hmm] at e
  rw [hsum, Multiset.card_map, mul_div_assoc,
    Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' (div_pos hpos hn).ne',
    Real.logb_rpow two_pos (by norm_num), hκξ] at e
  have : -(κ / ξ) * (-(ξ * c) + Real.logb 2 ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum
      / Multiset.card m)) = κ * c + -(κ / ξ) * Real.logb 2
        ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / Multiset.card m) := by
    field_simp
    ring
  linarith

/-- **The log-mean form on the whole line** (the Round `pRound_logMean` for real profiles):
with Q1, a function `Φ` of the non-empty real profiles that has the properties that (P2a),
(P3a), (P5-S), (P6a) or (P7a), (P1b) and the one-human form give is
`−κ' ld ((1 / n) ∑ 2^(−ξ x))`.  For each shift `c` at least a threshold `c₀` (0 under (P6a),
`|x₁|` under (P7a)) the form holds above `−c` (`pLine_formAbove`); the rates agree at the
profiles `{j, 0, 0}` (`pRound_xi_unique`), and every profile lies above some `−c`.

* `Φ`: the aggregate as a function of the profile (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hmono`: `Φ` is strictly increasing in one entry ((P2a))
* `hcont`: `Φ` is continuous at every non-empty profile, in the sense of `NearProfile` ((P2a))
* `hind`: the order of two profiles of one size with a common entry does not depend on that
  entry ((P3a))
* `lam`: the factor `λ` of the shifts `λ ld k` (implicit)
* `hlam`: `0 < λ`
* `hlt`: the shift of every entry by `λ ld k`, `k ≥ 1`, keeps the strict order of two profiles
  of one size ((P5-S))
* `hsel`: (P6a), or (P7a) with witnesses `x₁ < x₂`
* `hrepl`: `Φ (k • m) = Φ m` for every non-empty `m` and `k > 0` ((P1b))
* `κ`: the factor of the one-human aggregate (implicit)
* `hκ`: `0 < κ`
* `hone`: `Φ {x} = κ x` for every `x`

The result is the existence of `κ' > 0` and `ξ > 0` with
`Φ m = −κ' ld ((1 / card m) ∑_{x ∈ m} 2^(−ξ x))` for every non-empty profile `m`. -/
theorem pLine_logMean (hQ1 : QuasiArithRepSeq)
    (hmono : ∀ (r : Multiset ℝ) (x y : ℝ), x < y → Φ (x ::ₘ r) < Φ (y ::ₘ r))
    (hcont : ∀ m : Multiset ℝ, m ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → NearProfile δ m m' → |Φ m' - Φ m| < ε)
    (hind : ∀ (r₁ r₂ : Multiset ℝ) (z z' : ℝ), Multiset.card r₁ = Multiset.card r₂ →
      (Φ (z ::ₘ r₁) < Φ (z ::ₘ r₂) ↔ Φ (z' ::ₘ r₁) < Φ (z' ::ₘ r₂)))
    {lam : ℝ} (hlam : 0 < lam)
    (hlt : ∀ (m m' : Multiset ℝ) (k : ℕ), Multiset.card m = Multiset.card m' → 1 ≤ k →
      Φ m < Φ m' → Φ (m.map (· + lam * Real.logb 2 k)) < Φ (m'.map (· + lam * Real.logb 2 k)))
    (hsel : (∀ (r : Multiset ℝ) (x y δ : ℝ), y < x → 0 < δ → y + δ ≤ x - δ →
        Φ (x ::ₘ y ::ₘ r) < Φ ((x - δ) ::ₘ (y + δ) ::ₘ r)) ∨
      ∃ x₁ x₂ : ℝ, x₁ < x₂ ∧ ∀ (x₃ : ℝ) (r : Multiset ℝ), x₂ < x₃ →
        ¬ Φ (x₂ ::ₘ x₂ ::ₘ r) < Φ (x₁ ::ₘ x₃ ::ₘ r))
    (hrepl : ∀ m : Multiset ℝ, m ≠ 0 → ∀ k : ℕ, 0 < k → Φ (k • m) = Φ m)
    {κ : ℝ} (hκ : 0 < κ) (hone : ∀ x : ℝ, Φ {x} = κ * x) :
    ∃ κ' ξ : ℝ, 0 < κ' ∧ 0 < ξ ∧ ∀ m : Multiset ℝ, m ≠ 0 →
      Φ m = -κ' * Real.logb 2 ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / Multiset.card m) := by
  obtain ⟨c₀, hc₀, hselc⟩ : ∃ c₀ : ℝ, 0 ≤ c₀ ∧ ∀ c : ℝ, c₀ ≤ c →
      ((∀ (r : Multiset ℝ) (x y δ : ℝ), y < x → 0 < δ → y + δ ≤ x - δ →
        Φ (x ::ₘ y ::ₘ r) < Φ ((x - δ) ::ₘ (y + δ) ::ₘ r)) ∨
      ∃ x₁ x₂ : ℝ, -c ≤ x₁ ∧ x₁ < x₂ ∧ ∀ (x₃ : ℝ) (r : Multiset ℝ), x₂ < x₃ →
        ¬ Φ (x₂ ::ₘ x₂ ::ₘ r) < Φ (x₁ ::ₘ x₃ ::ₘ r)) := by
    rcases hsel with h6 | ⟨x₁, x₂, h12, h7⟩
    · exact ⟨0, le_rfl, fun _ _ => Or.inl h6⟩
    · exact ⟨|x₁|, abs_nonneg _, fun c hc =>
        Or.inr ⟨x₁, x₂, by linarith [neg_abs_le x₁], h12, h7⟩⟩
  have hA : ∀ c : ℝ, c₀ ≤ c → ∃ ξ : ℝ, 0 < ξ ∧ ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, -c ≤ x) →
      Φ m = -(κ / ξ) * Real.logb 2
        ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / Multiset.card m) :=
    fun c hc => pLine_formAbove hQ1 hmono hcont hind hlam hlt (hselc c hc) hrepl hκ hone
  obtain ⟨ξ₀, hξ₀, h₀⟩ := hA c₀ le_rfl
  refine ⟨κ / ξ₀, ξ₀, div_pos hκ hξ₀, hξ₀, fun m hm => ?_⟩
  have hS0 : 0 ≤ (m.map abs).sum := Multiset.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
    exact abs_nonneg y
  have hcm : ∀ x ∈ m, -(c₀ + (m.map abs).sum) ≤ x := fun x hx => by
    have h1 : |x| ≤ (m.map abs).sum :=
      Multiset.single_le_sum (fun y hy => by
        obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
        exact abs_nonneg z) _ (Multiset.mem_map_of_mem abs hx)
    linarith [neg_abs_le x]
  obtain ⟨ξ, hξ, h⟩ := hA (c₀ + (m.map abs).sum) (by linarith)
  have hξeq : ξ = ξ₀ := by
    refine pRound_xi_unique hκ hξ hξ₀ two_pos (show (2 : ℝ) < 3 by norm_num) fun j => ?_
    set m₃ : Multiset ℝ := (j : ℝ) ::ₘ Multiset.replicate 2 0 with hm₃d
    have hp₃ : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ m₃, -c ≤ x := fun c hc x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      · rw [Multiset.eq_of_mem_replicate hx]
        linarith
    have hS : ∀ ζ : ℝ, (m₃.map fun x => (2 : ℝ) ^ (-(ζ * x))).sum = (2 : ℝ) ^ (-(ζ * j)) + 2 :=
      fun ζ => by simp [hm₃d]; norm_num
    have hc3 : (Multiset.card m₃ : ℝ) = 3 := by simp [hm₃d]
    have e₁ := h m₃ Multiset.cons_ne_zero (hp₃ _ (by linarith))
    have e₂ := h₀ m₃ Multiset.cons_ne_zero (hp₃ _ hc₀)
    rw [hS, hc3] at e₁ e₂
    rw [← e₁, e₂]
  rw [h m hm hcm, hξeq]

end LineAnalytic

/-- **(P7a) with `x₁ ≥ 0` implies (P7a)**: the same witnesses.

* `I`: the individual power object (implicit)
* `P`: the aggregate object (implicit)
* `h`: (P7a) with `x₁ ≥ 0`

The result is `AxiomP7aSM I P`. -/
theorem axiomP7aSM_of_nonneg {I : IPObject ℝ} {P : PPObject ℝ} (h : AxiomP7aNonnegSM I P) :
    AxiomP7aSM I P :=
  let ⟨x₁, x₂, _, h12, h7⟩ := h
  ⟨x₁, x₂, h12, h7⟩

/-! ### The model steps -/

namespace SMMulti

/-- **A given number of copies reach every sum below it**: for a generator `f` continuous and
strictly increasing on `[0, 1]` with `f 0 = 0`, and `0 < u < n f(1)`, some `c ∈ (0, 1)` has
`n f(c) = u`.

* `f`: the generator (implicit)
* `hfc`: `f` is continuous on `[0, 1]`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `u`: the sum (implicit)
* `hu`: `0 < u`
* `n`: the number of copies (implicit)
* `hn`: `u < n f(1)`

The result is the existence of `c ∈ (0, 1)` with `n f(c) = u`. -/
theorem exists_const {f : ℝ → ℝ} (hfc : ContinuousOn f (Icc 0 1))
    (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) {u : ℝ} (hu : 0 < u) {n : ℕ}
    (hn : u < n * f 1) : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ (n : ℝ) * f c = u := by
  have hf1 : 0 < f 1 := hf0 ▸ hfm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos
  have hNpos : (0 : ℝ) < n := by
    by_contra h
    have : (n : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg n)
    rw [this, zero_mul] at hn
    linarith
  have huN : u / n < f 1 := by rwa [div_lt_iff₀ hNpos, mul_comm]
  obtain ⟨c, hc, hfc'⟩ := intermediate_value_Icc zero_le_one hfc
    (show u / n ∈ Icc (f 0) (f 1) from ⟨by rw [hf0]; exact (div_pos hu hNpos).le, huN.le⟩)
  have hc0 : 0 < c := by
    rcases hc.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hf0] at hfc'
      exact absurd hfc' (div_pos hu hNpos).ne
  have hc1 : c < 1 := by
    rcases hc.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hfc'
      exact absurd hfc' huN.ne'
  refine ⟨c, hc0, hc1, ?_⟩
  rw [hfc']
  field_simp

variable {C : GACObject ℝ}

/-- **Two profiles of `N` counted humans and their shifts, realised by one static pair**: for a
capability object with the form `SMGACForm` and values in `[0, 1]` on the timed part, and an
individual power object with the logarithmic form `λ ld Σ φ` on the filled profiles and (I7-S),
the gadget `SMMulti.sit` realises any two real profiles `a false`, `a true` of `N ≥ 1` humans at
its two roots (each human has `n` goals with one capability `c`, `n φ(c) = 2^(x / λ)`); with the
static situation `SMMulti.statN N k` it is a static pair at both roots (`race_staticPair`), each
human of the static situation lies in its `k` goals and has the power `λ ld k`, and by (I7-S) the
race product realises the profiles shifted by `λ ld k`.  Every weight is 1.

* `C`: the capability object (implicit)
* `I`: the individual power object
* `P`: the aggregate object
* `hF`: `C` has the form `SMGACForm`
* `hmem`: the capabilities of the timed part lie in `[0, 1]`
* `lam`: the factor `λ` (implicit)
* `φ`: the generator (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hv`: every realised filled profile `m` has the power `λ ld Σ φ(m)`
* `hI7`: (I7-S)
* `N`: the number of humans (implicit)
* `hN`: `0 < N`
* `a`: the two profiles, `a l i` the power of the human `i` at the root `l`
* `k`: the number of goals of the static situation (implicit)
* `hk`: `1 ≤ k`

The result is such a static pair, with its start states and realisations. -/
theorem multiPair (I : IPObject ℝ) (P : PPObject ℝ) (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {lam : ℝ} {φ : ℝ → ℝ} (hlam : 0 < lam) (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hv : ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → SMIPC01.Fill m →
      v = lam * Real.logb 2 (m.map φ).sum)
    (hI7 : AxiomI7SSM I) {N : ℕ} (hN : 0 < N) (a : Bool → Fin N → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (x : Bool → σ₁.X)
      (x₂ : σ₂.X), (∀ l, StaticPairSM σ₁ σ₂ μ κ (x l) x₂) ∧ σ₁.Unit ∧ σ₂.Unit ∧
      σ₁.humans ≠ [] ∧ σ₂.GoalCountAt σ₂.humans x₂ k ∧
      (∀ l, SMPPAt I P ((List.finRange N).map (a l) : Multiset ℝ) (σ₁.ppv P (x l))) ∧
      ∀ l, SMPPAt I P
        ((List.finRange N).map (fun i => a l i + lam * Real.logb 2 k) : Multiset ℝ)
        ((σ₁.par σ₂ μ κ).ppv P (x l, x₂, .fresh)) := by
  -- one number of goals for all humans and both roots
  set y : Bool × Fin N → ℝ := fun li => (2 : ℝ) ^ (a li.1 li.2 / lam) with hyd
  have hy0 : ∀ li, 0 < y li := fun _ => Real.rpow_pos_of_pos two_pos _
  obtain ⟨n, hn⟩ := exists_nat_gt (∑ li, y li)
  have hyn : ∀ li, y li < n := fun li =>
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => (hy0 j).le) (Finset.mem_univ li)) hn
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have h := hyn (true, ⟨0, hN⟩)
      rw [h0, Nat.cast_zero] at h
      linarith [hy0 (true, ⟨0, hN⟩)]
    · exact h0
  have hc : ∀ l i, ∃ c : ℝ, 0 < c ∧ c < 1 ∧ (n : ℝ) * φ c = y (l, i) := fun l i =>
    exists_const hφc hφm hφ0 (hy0 (l, i)) (by rw [hφ1, mul_one]; exact hyn (l, i))
  choose c hc0 hc1 hcn using hc
  set p : Bool → Fin N × Fin n → ℝ := fun l ij => c l ij.1 with hpd
  obtain ⟨q, D, pos, hs, hcov, hcap⟩ := realise_sit hF hmem p
    (fun l ij => ⟨(hc0 l ij.1).le, (hc1 l ij.1).le⟩) (fun l i => ⟨⟨0, hn1⟩, hc0 l i⟩)
  have hk0 : 0 < k := hk
  have hmemh : ∀ i : Fin N, Mv.human i ∈ (List.finRange N).map Mv.human := fun i =>
    List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
  have hne : (List.finRange N).map Mv.human ≠ [] := by simpa using hN.ne'
  -- the powers in the gadget
  have e₁ : ∀ l i, (sit N (spec q D) n (tgt pos)).ipv I (Mv.human i) (St.root l) = a l i := by
    intro l i
    have hR : SMIPAt C I (Multiset.replicate n (c l i))
        ((sit N (spec q D) n (tgt pos)).ipv I (Mv.human i) (St.root l)) := by
      refine ⟨_, Mv.human i, St.root l, List.finRange n, tgt pos i, fun _ => 1,
        (sit_adm hs hcov).1, hmemh i, rfl, List.nodup_finRange _, rfl, ?_, rfl⟩
      rw [List.map_congr_left fun j _ => hcap l i j]
      simp only [hpd, List.map_const', List.length_finRange]
      rfl
    rw [hv _ _ hR (SMIPC01.fill_replicate hn1 (hc0 l i) (hc1 l i).le), Multiset.map_replicate,
      Multiset.sum_replicate, nsmul_eq_mul, hcn, hyd, Real.logb_rpow two_pos (by norm_num)]
    field_simp
  -- the powers in the static situation
  have e₂ : ∀ i, (statN N k).ipv I (Mv.human i) () = lam * Real.logb 2 k := by
    intro i
    have hR : SMIPAt C I (Multiset.replicate k 1) ((statN N k).ipv I (Mv.human i) ()) := by
      refine ⟨_, Mv.human i, (), List.finRange k, fun _ _ => true, fun _ => 1,
        (statN_adm hk0).1, hmemh i, rfl, List.nodup_finRange _, rfl, ?_, rfl⟩
      rw [List.map_congr_left fun j _ => statN_capv hF hmem hk0 i j]
      simp only [List.map_const', List.length_finRange]
      rfl
    rw [hv _ _ hR (SMIPC01.fill_replicate hk one_pos le_rfl), Multiset.map_replicate,
      Multiset.sum_replicate, nsmul_eq_mul, hφ1, mul_one]
  -- the powers in the race product
  have e₃ : ∀ l i, ((sit N (spec q D) n (tgt pos)).par (statN N k) id id).ipv I (Mv.human i)
      (St.root l, (), .fresh) = a l i + lam * Real.logb 2 k := by
    intro l i
    rw [hI7 (sit N (spec q D) n (tgt pos)) (statN N k) id id (Mv.human i) (St.root l) ()
      (race_staticPair hs hcov hk0 l) (hmemh i),
      e₁, id, e₂]
  have hU₁ : (sit N (spec q D) n (tgt pos)).Unit := fun _ _ _ => rfl
  have hU₂ : (statN N k).Unit := fun _ _ _ => rfl
  have hU₃ : (raceFresh N (spec q D) n (tgt pos) k).Unit := fun _ _ _ => rfl
  refine ⟨sit N (spec q D) n (tgt pos), statN N k, id, id, St.root, (),
    race_staticPair hs hcov hk0, hU₁, hU₂, hne, statN_goalCount N k, fun l => ?_, fun l => ?_⟩
  · refine ⟨(sit N (spec q D) n (tgt pos)).toSemiMarkovSit, St.root l, (sit_adm hs hcov).1, hU₁,
      hne, rfl, ?_, rfl⟩
    change (((List.finRange N).map Mv.human).map
      (fun h => (sit N (spec q D) n (tgt pos)).ipv I h (St.root l)) : Multiset ℝ) = _
    rw [List.map_map]
    exact congrArg _ (List.map_congr_left fun i _ => e₁ l i)
  · refine ⟨(raceFresh N (spec q D) n (tgt pos) k).toSemiMarkovSit, (St.root l, (), .fresh),
      (raceFresh_adm hs hcov hk0).1, hU₃, hne, rfl, ?_, rfl⟩
    exact congrArg _ (List.map_map.trans (List.map_congr_left fun i _ => e₃ l i))

section Mean

variable {I : IPObject ℝ} {P : PPObject ℝ}

/-- **the aggregate of a realised profile**: the aggregate of a realisation of `m` (a choice),
and 0 where none is realised.

* `I`: the individual power object
* `P`: the aggregate object
* `m`: the profile

The result is that real number. -/
noncomputable def ppF (I : IPObject ℝ) (P : PPObject ℝ) (m : Multiset ℝ) : ℝ :=
  by classical exact if h : ∃ v, SMPPAt I P m v then h.choose else 0

/-- Under (P1a), `ppF` is the aggregate of every realisation of `m`.

* `I`: the individual power object (implicit)
* `P`: the aggregate object (implicit)
* `hP1`: (P1a)
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `h`: `m` is realised with the aggregate `v`

The result is `ppF I P m = v`. -/
theorem ppF_eq (hP1 : AxiomP1aSM I P) {m : Multiset ℝ} {v : ℝ} (h : SMPPAt I P m v) :
    ppF I P m = v := by
  have hm : ∃ v, SMPPAt I P m v := ⟨v, h⟩
  rw [ppF, dite_eq_left_of_eq_true (eq_true hm)]
  exact hP1 _ _ _ (Exists.choose_spec _) h

/-- A realised profile is not empty.

* `I`: the individual power object (implicit)
* `P`: the aggregate object (implicit)
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `h`: `m` is realised with the aggregate `v`

The result is `m ≠ 0`. -/
theorem ne_zero_of_smPPAt {m : Multiset ℝ} {v : ℝ} (h : SMPPAt I P m v) : m ≠ 0 := by
  obtain ⟨σ, x, -, -, hne, -, hm, -⟩ := h
  rw [← hm]
  simpa using hne

/-- A profile of size `N` is the image of the list of `Fin N` under some vector.

* `N`: the size (implicit)
* `m`: the profile (implicit)
* `hm`: `card m = N`

The result is some `a : Fin N → ℝ` with `↑((List.finRange N).map a) = m`. -/
theorem exists_vec {N : ℕ} {m : Multiset ℝ} (hm : Multiset.card m = N) :
    ∃ a : Fin N → ℝ, ((List.finRange N).map a : Multiset ℝ) = m := by
  obtain ⟨p, hpm⟩ := SMIPC01.exists_point hm
  exact ⟨p, by rw [← List.ofFn_eq_map, ← Fin.univ_val_map]; exact hpm⟩

/-- **The log-mean form on the SemiMarkov domain**: under Q1 for sequences and for lotteries, Q3,
the level C, (I1a) to (I4b), (I7-S), (P1a), (P2a), (P8-S), (P1b), (P3a), (P5-S), and (P6a) or
(P7a), the aggregate has the log-mean form on every realised profile.  The aggregate of the
realised profiles is a function `ppF` ((P1a)); every non-empty real profile is realised and two
profiles of one size with their shifts by `λ ld k` are realised by one static pair (`multiPair`),
so the hypotheses on the level P give the properties of `pLine_logMean`, with `ppF {x} = κ x`
from `SMIPC01.one_linear`.  (C01) is not used.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `P`: the aggregate object (implicit)
* `hQ1`: Q1 for sequences (`QuasiArithRepSeq`)
* `hQL`: Q1 for lotteries (`QuasiArithRepLottery`)
* `hAO`: Q3 (`AdditiveOuter`)
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3-t), (C4-t) and (C5a), read at the end of the
  event
* `hI1`, `hI2`, `hI3`, `hI4`: (I1a), (I2a), (I3a) and (I4b)
* `hI7`: (I7-S)
* `hP1`, `hP2`, `hP8`, `hP1b`, `hP3`, `hP5`: (P1a), (P2a), (P8-S), (P1b), (P3a) and (P5-S)
* `hP67`: (P6a) or (P7a)

The result is `SMPPLogMeanForm I P`. -/
theorem logMeanForm {C : GACObject ℝ} (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter) (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) (hI1 : AxiomI1aSM C I) (hI2 : AxiomI2aSM C I)
    (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) (hI7 : AxiomI7SSM I) (hP1 : AxiomP1aSM I P)
    (hP2 : AxiomP2aSM I P) (hP8 : AxiomP8SSM P) (hP1b : AxiomP1bSM I P) (hP3 : AxiomP3aSM I P)
    (hP5 : AxiomP5SSM P) (hP67 : AxiomP6aSM I P ∨ AxiomP7aSM I P) : SMPPLogMeanForm I P := by
  have hF := smFirstTheoremGACEnd hQL hAO C h1 h2 h3 h4 h5
  have hmem := SMLeak.capv_mem_Icc_of_axioms h1 h2 h3 h4 h5
  obtain ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hv⟩ :=
    SMIPC01.logForm_filled hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7
  obtain ⟨κ, hκ, hκv⟩ :=
    SMIPC01.one_linear hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8
  have hmapc : ∀ {N : ℕ} (a : Fin N → ℝ) (s : ℝ),
      (((List.finRange N).map a : List ℝ) : Multiset ℝ).map (· + s)
        = ((List.finRange N).map fun i => a i + s : List ℝ) := fun a s => by
    rw [Multiset.map_coe, List.map_map]
    rfl
  -- two profiles of one size and their shifts, realised by one static pair
  have hpair : ∀ (m m' : Multiset ℝ) (k : ℕ), Multiset.card m = Multiset.card m' → m ≠ 0 →
      1 ≤ k → SMPPAt I P m (ppF I P m) ∧ SMPPAt I P m' (ppF I P m') ∧
      (ppF I P m < ppF I P m' →
        ppF I P (m.map (· + lam * Real.logb 2 k))
          < ppF I P (m'.map (· + lam * Real.logb 2 k))) := by
    intro m m' k hc hm hk
    obtain ⟨a₀, ha₀⟩ := exists_vec (rfl : Multiset.card m = Multiset.card m)
    obtain ⟨a₁, ha₁⟩ := exists_vec hc.symm
    obtain ⟨σ₁, σ₂, μ, κ', x, x₂, hst, hU₁, hU₂, hne, hgc, hR, hR'⟩ :=
      multiPair I P hF hmem hlam hφc hφm hφ0 hφ1 hv hI7 (Multiset.card_pos.2 hm)
        (fun l => if l then a₁ else a₀) hk
    have r₀ := hR false
    have r₁ := hR true
    have r₀' := hR' false
    have r₁' := hR' true
    simp only [Bool.false_eq_true, ite_false, ite_true] at r₀ r₁ r₀' r₁'
    rw [ha₀] at r₀
    rw [ha₁] at r₁
    rw [← hmapc, ha₀] at r₀'
    rw [← hmapc, ha₁] at r₁'
    refine ⟨(ppF_eq hP1 r₀).symm ▸ r₀, (ppF_eq hP1 r₁).symm ▸ r₁, fun hlt => ?_⟩
    rw [ppF_eq hP1 r₀, ppF_eq hP1 r₁] at hlt
    rw [ppF_eq hP1 r₀', ppF_eq hP1 r₁']
    exact hP5 σ₁ σ₂ μ κ' (x false) (x true) x₂ x₂ k (hst false) (hst true) hU₁ hU₂ hne hgc hgc
      hlt
  have hreal : ∀ m : Multiset ℝ, m ≠ 0 → SMPPAt I P m (ppF I P m) := fun m hm =>
    (hpair m m 1 rfl hm le_rfl).1
  have hc0 : ∀ (x : ℝ) (r : Multiset ℝ), x ::ₘ r ≠ 0 := fun _ _ => Multiset.cons_ne_zero
  obtain ⟨κ'', ξ, hκ'', hξ, hform⟩ := pLine_logMean (Φ := ppF I P) hQ1
    (fun r x y hxy => hP2.1 r x y _ _ (hreal _ (hc0 _ _)) (hreal _ (hc0 _ _)) hxy)
    (fun m hm ε hε => by
      obtain ⟨δ, hδ, H⟩ := hP2.2 m _ (hreal m hm) ε hε
      exact ⟨δ, hδ, fun m' hm' hn => H m' _ (hreal m' hm') hn⟩)
    (fun r₁ r₂ z z' hc => hP3 r₁ r₂ z z' _ _ _ _ hc (hreal _ (hc0 _ _)) (hreal _ (hc0 _ _))
      (hreal _ (hc0 _ _)) (hreal _ (hc0 _ _)))
    hlam
    (fun m m' k hc hk hlt => by
      rcases eq_or_ne m 0 with rfl | hm
      · rw [Multiset.card_zero, eq_comm, Multiset.card_eq_zero] at hc
        rw [hc] at hlt
        exact absurd hlt (lt_irrefl _)
      exact (hpair m m' k hc hm hk).2.2 hlt)
    (hP67.imp
      (fun h6 r x y δ hyx hδ hxy => h6 r x y δ _ _ hyx hδ hxy (hreal _ (hc0 _ _))
        (hreal _ (hc0 _ _)))
      (fun ⟨x₁, x₂, h12, h7⟩ => ⟨x₁, x₂, h12, fun x₃ r h3 => h7 x₃ r _ _ h3
        (hreal _ (hc0 _ _)) (hreal _ (hc0 _ _))⟩))
    (fun m hm k hk => by
      have hkm : k • m ≠ 0 := by
        intro h
        have := congrArg Multiset.card h
        rw [Multiset.card_nsmul, Multiset.card_zero, mul_eq_zero] at this
        rcases this with h' | h'
        · omega
        · exact hm (Multiset.card_eq_zero.1 h')
      refine (hP1b m (k • m) _ _ hm hkm ?_ (hreal m hm) (hreal _ hkm)).symm
      rw [Multiset.card_nsmul, smul_smul, mul_comm])
    hκ (fun x => hκv x _ (hreal {x} (Multiset.singleton_ne_zero x)))
  refine ⟨κ'', ξ, hκ'', hξ, fun m v h => ?_⟩
  rw [← ppF_eq hP1 h]
  exact hform m (ne_zero_of_smPPAt h)

end Mean

end SMMulti

end SafeAgents

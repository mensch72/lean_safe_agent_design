import SafeAgents.Power.Axioms.Findings

/-!
# The candidates (L-RA), (L-RAw) and (L-T4) against the forms of Proposition 6

Ruling 112 and `notes/phase-a-ptl-findings.md`, Section 6.4: the verdicts on the candidate axioms
`AxiomLRA`, `AxiomLRAw` and `AxiomLT4` of `SafeAgents/Power/Axioms/L.lean`, read on the realised
laws of `T` (`LPAt`), against the three forms of Proposition 6 on the Round domain over ℝ.

* (L-RA) and (L-RAw) hold for every `L` where no spread of a realised law is itself realised
  (`SpreadsLaw`): there they are vacuous, and the exclusions below carry a realised spread as a
  hypothesis.
* The forms of Proposition 6 allow every `λ ≠ 0`, and the sign of `λ` decides (L-RA): the first
  form meets (L-RAw) and, where a spread is realised, fails (L-RA) (`FindingLRAFirst`); the second
  meets (L-RA) for `λ < 0` and, where a spread is realised, meets (L-RAw) only for `λ < 0`
  (`FindingLRASecond`); the third meets (L-RA) for `λ > 0` and, where a spread is realised, meets
  (L-RAw) only for `λ > 0` (`FindingLRAThird`).  So "(L-RA) holds for the third form only" of
  Section 6.4 is false as worded; it holds for the forms with `λ > 0`, and so does "(L-RAw) for
  the first and third".
* (L-T4) holds for the third form, with any `λ ≠ 0` (`FindingLT4Third`), and excludes the first
  and second where the values of a branch are realised without bound (`FindingLT4Forms`).
-/

namespace SafeAgents

/-- **(L-RA) implies (L-RAw)**: a strict fall is a fall.

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `𝒟`: the domain (implicit)
* `h`: (L-RA) for `T`, `L` on `𝒟`

The result is (L-RAw) for `T`, `L` on `𝒟`. -/
theorem axiomLRAw_of_axiomLRA {K : Type} [Field K] [LinearOrder K] {T : RoundTPObject K}
    {L : RoundLPObject K} {𝒟 : RoundDomain K} (h : AxiomLRA T L 𝒟) : AxiomLRAw T L 𝒟 :=
  fun ℓ ℓ' v v' hv hv' hs => (h ℓ ℓ' v v' hv hv' hs).le

/-! ### Weighted sums over a law -/

/-- The weighted sum `∑_x ℓ(x) f(x)` adds over a sum of laws.

* `μ`, `ν`: the two laws
* `f`: the function summed

The result is `∑ (μ + ν) f = ∑ μ f + ∑ ν f`. -/
theorem lsel_sum_add (μ ν : Meas ℝ ℝ) (f : ℝ → ℝ) :
    ((μ + ν).sum fun x w => w * f x) = (μ.sum fun x w => w * f x) + ν.sum fun x w => w * f x :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

/-- The weighted sum over a point mass `w δ_x` is `w f(x)`.

* `x`: the point
* `w`: the mass
* `f`: the function summed

The result is `∑ (w δ_x) f = w f(x)`. -/
theorem lsel_sum_single (x w : ℝ) (f : ℝ → ℝ) :
    ((Finsupp.single x w).sum fun x w => w * f x) = w * f x :=
  Finsupp.sum_single_index (zero_mul _)

/-- The weighted sum of a positive function over a non-negative measure is non-negative.

* `μ`: the measure (implicit)
* `hμ`: `μ` is non-negative
* `f`: the function (implicit)
* `hf`: `f` is positive

The result is `0 ≤ ∑ μ f`. -/
theorem lsel_sum_nonneg {μ : Meas ℝ ℝ} (hμ : ∀ u, 0 ≤ μ u) {f : ℝ → ℝ} (hf : ∀ x, 0 < f x) :
    0 ≤ μ.sum fun x w => w * f x :=
  Finsupp.sum_nonneg fun u _ => mul_nonneg (hμ u) (hf u).le

/-- The weighted sum of a positive function over a non-zero non-negative measure is positive.

* `μ`: the measure (implicit)
* `hμ`: `μ` is non-negative
* `hne`: `μ` is not zero
* `f`: the function (implicit)
* `hf`: `f` is positive

The result is `0 < ∑ μ f`. -/
theorem lsel_sum_pos {μ : Meas ℝ ℝ} (hμ : ∀ u, 0 ≤ μ u) (hne : μ ≠ 0) {f : ℝ → ℝ}
    (hf : ∀ x, 0 < f x) : 0 < μ.sum fun x w => w * f x := by
  obtain ⟨u, hu⟩ := Finsupp.ne_iff.1 hne
  have hu' : u ∈ μ.support := Finsupp.mem_support_iff.2 hu
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hμ i) (hf i).le)
    ⟨u, hu', mul_pos (lt_of_le_of_ne (hμ u) (Ne.symm hu)) (hf u)⟩

/-- The power `2^(−ρx)` is positive.

* `ρ`: the risk parameter
* `x`: the value

The result is `0 < 2^(−ρx)`. -/
theorem lsel_exp_pos (ρ x : ℝ) : 0 < (2 : ℝ) ^ (-(ρ * x)) := Real.rpow_pos_of_pos two_pos _

/-- **Strict convexity of `x ↦ 2^(−ρx)` for `ρ ≠ 0`, at a spread**: it is `exp(k x)` with
`k = −ρ ln 2 ≠ 0` (`strictConvexOn_exp`).

* `ρ`: the risk parameter (implicit)
* `hρ`: `ρ ≠ 0`
* `x`, `y`, `z`: the old point and the two new points (implicit)
* `q`, `r`: the masses moved to `y` and to `z` (implicit)
* `hq`, `hr`: `q` and `r` are positive
* `hyz`: `y < z`
* `hm`: the mean is kept, `(q + r) x = q y + r z`

The result is `(q + r) 2^(−ρx) < q 2^(−ρy) + r 2^(−ρz)`. -/
theorem lsel_exp_spread {ρ : ℝ} (hρ : ρ ≠ 0) {x y z q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hyz : y < z) (hm : (q + r) * x = q * y + r * z) :
    (q + r) * (2 : ℝ) ^ (-(ρ * x)) < q * (2 : ℝ) ^ (-(ρ * y)) + r * (2 : ℝ) ^ (-(ρ * z)) := by
  have hqr : 0 < q + r := add_pos hq hr
  set k := -(ρ * Real.log 2) with hk
  have hk0 : k ≠ 0 := by
    rw [hk, neg_ne_zero]; exact mul_ne_zero hρ (Real.log_pos one_lt_two).ne'
  have he : ∀ t : ℝ, (2 : ℝ) ^ (-(ρ * t)) = Real.exp (k * t) := fun t => by
    rw [Real.rpow_def_of_pos two_pos, hk]; ring_nf
  rw [he, he, he]
  have hne : k * y ≠ k * z := fun h => hyz.ne (mul_left_cancel₀ hk0 h)
  have ha : 0 < q / (q + r) := div_pos hq hqr
  have hb : 0 < r / (q + r) := div_pos hr hqr
  have hab : q / (q + r) + r / (q + r) = 1 := by field_simp
  have hc := strictConvexOn_exp.2 (Set.mem_univ (k * y)) (Set.mem_univ (k * z)) hne ha hb hab
  have hx : x = q / (q + r) * y + r / (q + r) * z := by field_simp; linarith
  simp only [smul_eq_mul] at hc
  have : q / (q + r) * (k * y) + r / (q + r) * (k * z) = k * x := by rw [hx]; ring
  rw [this] at hc
  have := mul_lt_mul_of_pos_left hc hqr
  calc (q + r) * Real.exp (k * x) < (q + r) * (q / (q + r) * Real.exp (k * y) +
        r / (q + r) * Real.exp (k * z)) := this
    _ = q * Real.exp (k * y) + r * Real.exp (k * z) := by field_simp

/-- **A spread keeps the mean and raises `E 2^(−ρT)`** for `ρ ≠ 0` (`lsel_exp_spread`), and the
value before it is positive.

* `ℓ`, `ℓ'`: the laws before and after the spread (implicit)
* `hs`: `ℓ'` arises from `ℓ` by a spread that keeps the mean (`SpreadsLaw`)

The result is `E_{ℓ'} T = E_ℓ T`, and for every `ρ ≠ 0`, `0 < E_ℓ 2^(−ρT) < E_{ℓ'} 2^(−ρT)`. -/
theorem lsel_spread_values {ℓ ℓ' : Meas ℝ ℝ} (hs : SpreadsLaw ℓ ℓ') :
    ((ℓ'.sum fun x w => w * x) = ℓ.sum fun x w => w * x) ∧
    ∀ ρ : ℝ, ρ ≠ 0 →
      0 < (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))) ∧
      (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))) <
        ℓ'.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)) := by
  obtain ⟨μ, x, y, z, q, r, hμ, hq, hr, hyx, hxz, hm, rfl, rfl⟩ := hs
  refine ⟨?_, fun ρ hρ => ⟨?_, ?_⟩⟩
  · have e1 := lsel_sum_add (μ + Finsupp.single y q) (Finsupp.single z r) fun x => x
    have e2 := lsel_sum_add μ (Finsupp.single y q) fun x => x
    have e3 := lsel_sum_add μ (Finsupp.single x (q + r)) fun x => x
    simp only [lsel_sum_single] at e1 e2 e3
    rw [e1, e2, e3, hm]; ring
  · rw [lsel_sum_add, lsel_sum_single]
    exact add_pos_of_nonneg_of_pos (lsel_sum_nonneg hμ (lsel_exp_pos ρ))
      (mul_pos (add_pos hq hr) (lsel_exp_pos ρ x))
  · rw [lsel_sum_add, lsel_sum_add, lsel_sum_add, lsel_sum_single, lsel_sum_single,
      lsel_sum_single]
    have := lsel_exp_spread hρ hq hr (hyx.trans hxz) hm
    linarith

/-! ### (L-RA) and (L-RAw): verdicts -/

/-- **The first form of Proposition 6 meets (L-RAw) and, where a spread is realised, fails
(L-RA)** (ruling 112; `notes/phase-a-ptl-findings.md`, Section 6.4; proved): `λ E T` is kept by
a spread that keeps the mean.

* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain; the unnamed hypothesis after
  it is the first form of Proposition 6 for `L` against `T`, on the Round domain over ℝ

The result is (L-RAw) for `T`, `L`, and that (L-RA) fails where two realised laws of `T` differ
by a spread that keeps the mean. -/
theorem FindingLRAFirst :
    ∀ (T : RoundTPObject ℝ) (L : RoundLPObject ℝ), LPFirstForm T L (roundDomain ℝ) →
      AxiomLRAw T L (roundDomain ℝ) ∧
      ((∃ (ℓ ℓ' : Meas ℝ ℝ) (v v' : ℝ), LPAt T L (roundDomain ℝ) ℓ v ∧
        LPAt T L (roundDomain ℝ) ℓ' v' ∧ SpreadsLaw ℓ ℓ') → ¬ AxiomLRA T L (roundDomain ℝ)) := by
  rintro T L ⟨lam, -, h⟩
  have key : ∀ ℓ ℓ' v v', LPAt T L (roundDomain ℝ) ℓ v → LPAt T L (roundDomain ℝ) ℓ' v' →
      SpreadsLaw ℓ ℓ' → v' = v := fun ℓ ℓ' v v' hv hv' hs => by
    rw [h _ _ hv, h _ _ hv']; beta_reduce; rw [(lsel_spread_values hs).1]
  refine ⟨fun ℓ ℓ' v v' hv hv' hs => (key ℓ ℓ' v v' hv hv' hs).le, ?_⟩
  rintro ⟨ℓ, ℓ', v, v', hv, hv', hs⟩ hRA
  exact (hRA ℓ ℓ' v v' hv hv' hs).ne (key ℓ ℓ' v v' hv hv' hs)

/-- **The second form of Proposition 6 meets (L-RA) for `λ < 0`, and, where a spread is
realised, meets (L-RAw) only for `λ < 0`** (ruling 112; `notes/phase-a-ptl-findings.md`,
Section 6.4, which reads `λ > 0`; proved): for `ρ < 0` a spread raises `E 2^(−ρT)`, so
`λ ld E 2^(−ρT)` falls for `λ < 0` and rises for `λ > 0`.  So the verdict "(L-RA) holds for the
third form only" is false as worded for the forms with `λ ≠ 0`; it holds for those with `λ > 0`.

* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain
* `lam`: the factor `λ` of the form
* `ρ`: the risk parameter of the form; the unnamed hypotheses after it are `λ ≠ 0`, `ρ < 0` and
  that `L` is `λ ld E 2^(−ρT)` at the realised laws of `T` (the second form), on the Round domain
  over ℝ

The result is that `λ < 0` gives (L-RA) for `T`, `L`, and that where two realised laws of `T`
differ by a spread that keeps the mean, (L-RAw) gives `λ < 0`. -/
theorem FindingLRASecond :
    ∀ (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (lam ρ : ℝ), lam ≠ 0 → ρ < 0 →
      LPOfLaw T L (roundDomain ℝ)
        (fun ℓ => lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) →
      (lam < 0 → AxiomLRA T L (roundDomain ℝ)) ∧
      ((∃ (ℓ ℓ' : Meas ℝ ℝ) (v v' : ℝ), LPAt T L (roundDomain ℝ) ℓ v ∧
        LPAt T L (roundDomain ℝ) ℓ' v' ∧ SpreadsLaw ℓ ℓ') → AxiomLRAw T L (roundDomain ℝ) →
          lam < 0) := by
  intro T L lam ρ hl0 hρ h
  have key : ∀ ℓ ℓ' v v', LPAt T L (roundDomain ℝ) ℓ v → LPAt T L (roundDomain ℝ) ℓ' v' →
      SpreadsLaw ℓ ℓ' → ∃ a b : ℝ, a < b ∧ v = lam * a ∧ v' = lam * b := by
    intro ℓ ℓ' v v' hv hv' hs
    obtain ⟨h0, h1⟩ := (lsel_spread_values hs).2 ρ hρ.ne
    exact ⟨_, _, Real.logb_lt_logb one_lt_two h0 h1, h _ _ hv, h _ _ hv'⟩
  refine ⟨fun hl ℓ ℓ' v v' hv hv' hs => ?_, ?_⟩
  · obtain ⟨a, b, hab, rfl, rfl⟩ := key ℓ ℓ' v v' hv hv' hs
    exact mul_lt_mul_of_neg_left hab hl
  · rintro ⟨ℓ, ℓ', v, v', hv, hv', hs⟩ hRA
    obtain ⟨a, b, hab, rfl, rfl⟩ := key ℓ ℓ' v v' hv hv' hs
    have := hRA ℓ ℓ' _ _ hv hv' hs
    by_contra hl
    have hl' : 0 < lam := lt_of_le_of_ne (not_lt.1 hl) (Ne.symm hl0)
    nlinarith

/-- **The third form of Proposition 6 meets (L-RA) for `λ > 0`, and, where a spread is
realised, meets (L-RAw) only for `λ > 0`** (ruling 112; `notes/phase-a-ptl-findings.md`,
Section 6.4, which reads `λ > 0`; proved): for `ρ > 0` a spread raises `E 2^(−ρT)`, so
`−λ ld E 2^(−ρT)` falls for `λ > 0` and rises for `λ < 0`.

* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain
* `lam`: the factor `λ` of the form
* `ρ`: the risk parameter of the form; the unnamed hypotheses after it are `λ ≠ 0`, `0 < ρ` and
  that `L` is `−λ ld E 2^(−ρT)` at the realised laws of `T` (the third form), on the Round
  domain over ℝ

The result is that `λ > 0` gives (L-RA) for `T`, `L`, and that where two realised laws of `T`
differ by a spread that keeps the mean, (L-RAw) gives `λ > 0`. -/
theorem FindingLRAThird :
    ∀ (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (lam ρ : ℝ), lam ≠ 0 → 0 < ρ →
      LPOfLaw T L (roundDomain ℝ)
        (fun ℓ => -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))) →
      (0 < lam → AxiomLRA T L (roundDomain ℝ)) ∧
      ((∃ (ℓ ℓ' : Meas ℝ ℝ) (v v' : ℝ), LPAt T L (roundDomain ℝ) ℓ v ∧
        LPAt T L (roundDomain ℝ) ℓ' v' ∧ SpreadsLaw ℓ ℓ') → AxiomLRAw T L (roundDomain ℝ) →
          0 < lam) := by
  intro T L lam ρ hl0 hρ h
  have key : ∀ ℓ ℓ' v v', LPAt T L (roundDomain ℝ) ℓ v → LPAt T L (roundDomain ℝ) ℓ' v' →
      SpreadsLaw ℓ ℓ' → ∃ a b : ℝ, a < b ∧ v = -(lam * a) ∧ v' = -(lam * b) := by
    intro ℓ ℓ' v v' hv hv' hs
    obtain ⟨h0, h1⟩ := (lsel_spread_values hs).2 ρ hρ.ne'
    exact ⟨_, _, Real.logb_lt_logb one_lt_two h0 h1, h _ _ hv, h _ _ hv'⟩
  refine ⟨fun hl ℓ ℓ' v v' hv hv' hs => ?_, ?_⟩
  · obtain ⟨a, b, hab, rfl, rfl⟩ := key ℓ ℓ' v v' hv hv' hs
    exact neg_lt_neg (mul_lt_mul_of_pos_left hab hl)
  · rintro ⟨ℓ, ℓ', v, v', hv, hv', hs⟩ hRA
    obtain ⟨a, b, hab, rfl, rfl⟩ := key ℓ ℓ' v v' hv hv' hs
    have := hRA ℓ ℓ' _ _ hv hv' hs
    by_contra hl
    have hl' : lam < 0 := lt_of_le_of_ne (not_lt.1 hl) hl0
    nlinarith

/-! ### (L-T4): verdicts -/

/-- **A realised law on the Round domain has mass 1**: it is the image of the law of the
trajectories, a probability (`RoundModel.trajRestLaw_isProb`).

* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `ℓ`: the law (implicit)
* `v`: the value (implicit)
* `h`: `ℓ` is realised with the value `v` (`LPAt`) on the Round domain over ℝ

The result is `Meas.mass ℓ = 1`. -/
theorem lsel_mass_of_lpAt {T : RoundTPObject ℝ} {L : RoundLPObject ℝ} {ℓ : Meas ℝ ℝ} {v : ℝ}
    (h : LPAt T L (roundDomain ℝ) ℓ v) : Meas.mass ℓ = 1 := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, who, s, hA, -, -, rfl, -⟩ := h
  rw [valueLaw, FinDist.mass_toFinsupp]
  exact ((RoundModel.trajRestLaw_isProb hA.1 hA.2 hA.1.joint_joint s).map _).2

/-- **Beside a branch of mass `p < 1` a realised law has other branches**: the rest `μ` is not
zero, since the mass is 1 (`lsel_mass_of_lpAt`).

* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `μ`: the other branches (implicit)
* `y`: the value of the branch (implicit)
* `p`: its mass (implicit)
* `v`: the value of `L` (implicit)
* `hp1`: `p < 1`
* `h`: `μ + p δ_y` is realised with the value `v` on the Round domain over ℝ

The result is `μ ≠ 0`. -/
theorem lsel_ne_zero_of_lpAt {T : RoundTPObject ℝ} {L : RoundLPObject ℝ} {μ : Meas ℝ ℝ}
    {y p v : ℝ} (hp1 : p < 1) (h : LPAt T L (roundDomain ℝ) (μ + Finsupp.single y p) v) :
    μ ≠ 0 := by
  rintro rfl
  have := lsel_mass_of_lpAt h
  rw [zero_add, Meas.mass, Finsupp.sum_single_index rfl] at this
  linarith

/-- **A value `λ X` with `|λ| X` beyond `|B| + |v₀|` is not within `B` of `v₀`.**

* `lam`, `X`: the factor and the quantity (implicit)
* `v`, `v₀`: the new and the old value (implicit)
* `B`: the bound (implicit)
* `hv`: `v = λ X`
* `hX`: `|B| + |v₀| < |λ| X`

The result is `¬ |v − v₀| ≤ B`. -/
theorem lsel_not_bounded {lam X v v₀ B : ℝ} (hv : v = lam * X)
    (hX : |B| + |v₀| < |lam| * X) : ¬ |v - v₀| ≤ B := by
  intro h
  have h1 : |lam| * X ≤ |v| := by
    rw [hv, abs_mul]; exact mul_le_mul_of_nonneg_left (le_abs_self X) (abs_nonneg lam)
  have h2 := abs_sub_abs_le_abs_sub v v₀
  have h3 := le_abs_self B
  linarith

/-- **The third form of Proposition 6 meets (L-T4)**, for every `λ ≠ 0` (ruling 112;
`notes/phase-a-ptl-findings.md`, Section 6.4; proved): with `A = ∑_μ 2^(−ρT) > 0` (the other
branches are not empty, `lsel_ne_zero_of_lpAt`), `L = −λ ld (A + p 2^(−ρy))`, and for `y ≥ y₀`
the argument lies between `A` and `A + p 2^(−ρy₀)`; so `B = |λ| (ld (A + p 2^(−ρy₀)) − ld A)`.

* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain; the unnamed hypothesis after
  it is the third form of Proposition 6 for `L` against `T`, on the Round domain over ℝ

The result is (L-T4) for `T`, `L`. -/
theorem FindingLT4Third :
    ∀ (T : RoundTPObject ℝ) (L : RoundLPObject ℝ), LPThirdForm T L (roundDomain ℝ) →
      AxiomLT4 T L (roundDomain ℝ) := by
  rintro T L ⟨lam, ρ, -, hρ, h⟩ μ p y₀ v₀ hμ hp hp1 hv₀
  have hA : 0 < μ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)) :=
    lsel_sum_pos hμ (lsel_ne_zero_of_lpAt hp1 hv₀) (lsel_exp_pos ρ)
  set A := μ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)) with hAdef
  have hval : ∀ y v, LPAt T L (roundDomain ℝ) (μ + Finsupp.single y p) v →
      v = -(lam * Real.logb 2 (A + p * (2 : ℝ) ^ (-(ρ * y)))) := fun y v hv => by
    rw [h _ _ hv]; beta_reduce; rw [lsel_sum_add, lsel_sum_single]
  refine ⟨|lam| * (Real.logb 2 (A + p * (2 : ℝ) ^ (-(ρ * y₀))) - Real.logb 2 A),
    fun y v hy hv => ?_⟩
  rw [hval _ _ hv, hval _ _ hv₀]
  have hfy := lsel_exp_pos ρ y
  have hfle : (2 : ℝ) ^ (-(ρ * y)) ≤ (2 : ℝ) ^ (-(ρ * y₀)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (neg_le_neg (mul_le_mul_of_nonneg_left hy hρ.le))
  have h1 : Real.logb 2 A < Real.logb 2 (A + p * (2 : ℝ) ^ (-(ρ * y))) :=
    Real.logb_lt_logb one_lt_two hA (by nlinarith [mul_pos hp hfy])
  have h2 : Real.logb 2 (A + p * (2 : ℝ) ^ (-(ρ * y))) ≤
      Real.logb 2 (A + p * (2 : ℝ) ^ (-(ρ * y₀))) :=
    Real.logb_le_logb_of_le one_lt_two (by nlinarith [mul_pos hp hfy])
      (by nlinarith [mul_le_mul_of_nonneg_left hfle hp.le])
  rw [show ∀ a b : ℝ, -(lam * a) - -(lam * b) = lam * (b - a) from fun a b => by ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- **(L-T4) excludes the first and second forms of Proposition 6 where the values of a branch
are realised without bound** (ruling 112; `notes/phase-a-ptl-findings.md`, Section 6.4; proved):
the first form rises by `λ p (y − y₀)` and the second by at least `|λ|` times
`ld p − ρy → ∞`, without bound in `y`.  Without the realisation hypothesis (L-T4) is vacuous on
the branches that are not realised.

* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain; the unnamed hypotheses after
  it are that a law `μ + p δ_{y₀}` (with `μ ≥ 0`, `0 < p < 1`) is realised and so is
  `μ + p δ_y` for values `y` beyond every bound, and (L-T4) for `T`, `L`, on the Round domain
  over ℝ

The result is that `L` has neither the first nor the second form of Proposition 6 against `T`. -/
theorem FindingLT4Forms :
    ∀ (T : RoundTPObject ℝ) (L : RoundLPObject ℝ),
      (∃ (μ : Meas ℝ ℝ) (p y₀ v₀ : ℝ), (∀ u, 0 ≤ μ u) ∧ 0 < p ∧ p < 1 ∧
        LPAt T L (roundDomain ℝ) (μ + Finsupp.single y₀ p) v₀ ∧
        ∀ B : ℝ, ∃ y v : ℝ, B < y ∧ LPAt T L (roundDomain ℝ) (μ + Finsupp.single y p) v) →
      AxiomLT4 T L (roundDomain ℝ) →
      ¬ LPFirstForm T L (roundDomain ℝ) ∧ ¬ LPSecondForm T L (roundDomain ℝ) := by
  rintro T L ⟨μ, p, y₀, v₀, hμ, hp, hp1, hv₀, hbig⟩ hT4
  obtain ⟨B, hB⟩ := hT4 μ p y₀ v₀ hμ hp hp1 hv₀
  set C := |B| + |v₀|
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, hl, h⟩
    have hl' : 0 < |lam| := abs_pos.2 hl
    set E := μ.sum fun x w => w * x
    obtain ⟨y, v, hy, hv⟩ := hbig (max y₀ ((C / |lam| - E) / p))
    have hy₀ : y₀ ≤ y := (le_max_left _ _).trans hy.le
    have hyb : (C / |lam| - E) / p < y := (le_max_right _ _).trans_lt hy
    have hvv : v = lam * (E + p * y) := by
      rw [h _ _ hv]; beta_reduce; rw [lsel_sum_add, lsel_sum_single]
    refine lsel_not_bounded hvv ?_ (hB y v hy₀ hv)
    rw [div_lt_iff₀ hp] at hyb
    have : C / |lam| < E + p * y := by linarith
    rwa [div_lt_iff₀ hl', mul_comm] at this
  · rintro ⟨lam, ρ, hl, hρ, h⟩
    have hl' : 0 < |lam| := abs_pos.2 hl
    set A := μ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))
    have hA : 0 ≤ A := lsel_sum_nonneg hμ (lsel_exp_pos ρ)
    obtain ⟨y, v, hy, hv⟩ := hbig (max y₀ ((C / |lam| - Real.logb 2 p) / (-ρ)))
    have hy₀ : y₀ ≤ y := (le_max_left _ _).trans hy.le
    have hyb : (C / |lam| - Real.logb 2 p) / (-ρ) < y := (le_max_right _ _).trans_lt hy
    have hvv : v = lam * Real.logb 2 (A + p * (2 : ℝ) ^ (-(ρ * y))) := by
      rw [h _ _ hv]; beta_reduce; rw [lsel_sum_add, lsel_sum_single]
    refine lsel_not_bounded hvv ?_ (hB y v hy₀ hv)
    have hfy := lsel_exp_pos ρ y
    have hlow : Real.logb 2 p + -(ρ * y) ≤ Real.logb 2 (A + p * (2 : ℝ) ^ (-(ρ * y))) := by
      have e : Real.logb 2 (p * (2 : ℝ) ^ (-(ρ * y))) = Real.logb 2 p + -(ρ * y) := by
        rw [Real.logb_mul hp.ne' hfy.ne', Real.logb_rpow (by norm_num) (by norm_num)]
      rw [← e]
      exact Real.logb_le_logb_of_le one_lt_two (mul_pos hp hfy) (by linarith)
    rw [div_lt_iff₀ (neg_pos.2 hρ)] at hyb
    have : C / |lam| < Real.logb 2 (A + p * (2 : ℝ) ^ (-(ρ * y))) := by nlinarith
    rwa [div_lt_iff₀ hl', mul_comm] at this

end SafeAgents

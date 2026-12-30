import SafeAgents.Power.Axioms.FirstPRound

/-!
# The independence of (P3a) for the sum form: the `θ`-model (X6)

Step X6 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.2, "without (P3a), the
`θ`-model"), as library theorems: the aggregate `P = −κ ld S_θ` with
`S_θ = (1 − θ/2) ∑_h a_h + (θ/2) (∑_h √a_h)²`, `a_h = 2^(−ξ I_h)` (`pRoundThetaS`,
`pRoundThetaPP`). As `(∑_h √a_h)² = ∑_h a_h + 2 ∑_{h<h′} √(a_h a_{h′})`, `S_θ` is the note's
`∑_h a_h + θ ∑_{h<h′} √(a_h a_{h′})` [by hand; elementary].

* **The other axioms of `FirstTheoremPRoundSum` on the level P**, for `0 < θ < 2`:
  `pRoundTheta_axiomP1a`, `pRoundTheta_axiomP2a` (`S_θ` falls strictly in each entry and is
  continuous in the two sums), `pRoundTheta_axiomP8S` (one human: `S_θ = a`),
  `pRoundTheta_axiomP5SC` (a common shift `c` multiplies `S_θ` by `2^(−ξ c)`) and
  `pRoundTheta_axiomP4a` (a bystander with large power adds terms that tend to 0).
* **(P3a) fails** (`pRoundTheta_not_axiomP3a`): with `b = √a`,
  `S_θ(z, r) = b_z² + θ b_z ∑_r b + Q(r)`, so the order of `S_θ(z, r₁)` and `S_θ(z, r₂)` flips
  with `b_z` where `∑_{r₁} b > ∑_{r₂} b` and `Q(r₁) < Q(r₂)`. The profiles taken have three
  entries (with two entries the order never flips); every profile in `[0, ∞)` is realised
  (`profileN_ppAt`).
* **The log-sum form gives (P3a)** (`pRoundTheta_axiomP3a_of_logSum`), so the `θ`-model does not
  have it.
* **The theorem** `firstPRoundSum_indep_P3a`.

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`).

**Departures from the note.** The note asks for a small `θ > 0`; every `θ` in `(0, 2)` serves. At
`θ = 0` and at `θ = 2` (`−2κ ld ∑_h 2^(−ξ I_h / 2)`) the aggregate has the log-sum form
(`pRoundTheta_zero_logSum`, `pRoundTheta_two_logSum`).
-/

namespace SafeAgents

open Set

/-- **the sum of the `θ`-model**:
`S_θ(m) = (1 − θ/2) ∑_{x ∈ m} 2^(−ξ x) + (θ/2) (∑_{x ∈ m} 2^(−ξ x / 2))²`.

* `ξ`: the rate `ξ`
* `θ`: the weight `θ` of the cross terms
* `m`: the profile

The result is `S_θ(m)`. -/
noncomputable def pRoundThetaS (ξ θ : ℝ) (m : Multiset ℝ) : ℝ :=
  (1 - θ / 2) * (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum +
    θ / 2 * (m.map fun x => (2 : ℝ) ^ (-(ξ / 2 * x))).sum ^ 2

/-- **The `θ`-model of present aggregate power** (`notes/phase-a-ptl-findings.md`,
Section 6.2, independence of (P3a)): the counted humans have the aggregate `−κ ld S_θ` of their
profile of individual powers (`pRoundThetaS`).

* `I`: the individual power object (level I) on the Round domain over ℝ
* `κ`: the factor `κ`
* `ξ`: the rate `ξ`
* `θ`: the weight `θ` of the cross terms

The result is a present aggregate power object on the Round domain over ℝ. -/
noncomputable def pRoundThetaPP (I : RoundIPObject ℝ) (κ ξ θ : ℝ) : RoundPPObject ℝ :=
  ⟨fun M πr who s => -κ * Real.logb 2 (pRoundThetaS ξ θ (ipProfile I M πr who s))⟩

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {κ ξ θ : ℝ}

/-- the aggregate of a realised profile under the `θ`-model.

* `I`: the individual power object (level I) (implicit)
* `κ`, `ξ`, `θ`: the parameters of the model (implicit)
* `𝒟`: the domain (implicit)
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `h`: `PPAt I (pRoundThetaPP I κ ξ θ) 𝒟 m v`

The result is `v = −κ ld S_θ(m)` and `m ≠ 0`. -/
theorem pRoundTheta_ppAt {𝒟 : RoundDomain ℝ} {m : Multiset ℝ} {v : ℝ}
    (h : PPAt I (pRoundThetaPP I κ ξ θ) 𝒟 m v) :
    v = -κ * Real.logb 2 (pRoundThetaS ξ θ m) ∧ m ≠ 0 := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, -, -, hne, rfl, rfl⟩ := h
  exact ⟨rfl, by simp [ipProfile, hne]⟩

/-- `S_θ` at `θ = 0` is the sum `∑ 2^(−ξ x)`. -/
theorem pRoundThetaS_zero (ξ : ℝ) (m : Multiset ℝ) :
    pRoundThetaS ξ 0 m = (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  simp [pRoundThetaS]

/-- `S_θ` at `θ = 2` is `(∑ 2^(−ξ x / 2))²`. -/
theorem pRoundThetaS_two (ξ : ℝ) (m : Multiset ℝ) :
    pRoundThetaS ξ 2 m = ((m.map fun x => (2 : ℝ) ^ (-(ξ / 2 * x))).sum) ^ 2 := by
  simp [pRoundThetaS]

/-- **The `θ`-model at `θ = 0` has the log-sum form**: `−κ ld ∑ 2^(−ξ x)`. -/
theorem pRoundTheta_zero_logSum {I : RoundIPObject ℝ} {κ ξ : ℝ} (hκ : 0 < κ) (hξ : 0 < ξ) :
    PPLogSumForm I (pRoundThetaPP I κ ξ 0) (roundDomain ℝ) := by
  refine ⟨κ, ξ, hκ, hξ, fun m v h => ?_⟩
  rw [(pRoundTheta_ppAt h).1, pRoundThetaS_zero]

/-- **The `θ`-model at `θ = 2` has the log-sum form**: `−2κ ld ∑ 2^(−ξ x / 2)`. -/
theorem pRoundTheta_two_logSum {I : RoundIPObject ℝ} {κ ξ : ℝ} (hκ : 0 < κ) (hξ : 0 < ξ) :
    PPLogSumForm I (pRoundThetaPP I κ ξ 2) (roundDomain ℝ) := by
  refine ⟨2 * κ, ξ / 2, by positivity, by positivity, fun m v h => ?_⟩
  obtain ⟨hv, hm⟩ := pRoundTheta_ppAt h
  have hpos : 0 < (m.map fun x => (2 : ℝ) ^ (-(ξ / 2 * x))).sum := by
    refine firstP_sum_pos (A := Set.univ) (e := fun x => (2 : ℝ) ^ (-(ξ / 2 * x))) ?_ hm ?_
    · intro x _
      exact Real.rpow_pos_of_pos two_pos _
    · intro x _
      trivial
  rw [hv, pRoundThetaS_two, Real.logb_pow]
  ring

/-- `(2^(−ξ x / 2))² = 2^(−ξ x)`.

* `ξ`: the rate
* `x`: the power

The result is that equation. -/
private theorem pRoundTheta_sq (ξ x : ℝ) :
    ((2 : ℝ) ^ (-(ξ / 2 * x))) ^ 2 = (2 : ℝ) ^ (-(ξ * x)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  congr 1
  push_cast
  ring

/-- `S_θ` of a list.

* `ξ`, `θ`: the parameters
* `l`: the list

The result is `S_θ(l)` written with the sums over `l`. -/
private theorem pRoundTheta_coe (ξ θ : ℝ) (l : List ℝ) :
    pRoundThetaS ξ θ (l : Multiset ℝ) =
      (1 - θ / 2) * (l.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum +
        θ / 2 * (l.map fun x => (2 : ℝ) ^ (-(ξ / 2 * x))).sum ^ 2 := by
  simp only [pRoundThetaS, Multiset.map_coe, Multiset.sum_coe]

/-- `S_θ` of a profile with a further entry.

* `ξ`, `θ`: the parameters
* `x`: the further entry
* `r`: the rest of the profile

The result is `S_θ(x ::ₘ r)` written with the sums over `r`. -/
private theorem pRoundTheta_cons (ξ θ x : ℝ) (r : Multiset ℝ) :
    pRoundThetaS ξ θ (x ::ₘ r) =
      (1 - θ / 2) * ((2 : ℝ) ^ (-(ξ * x)) + (r.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum) +
        θ / 2 * ((2 : ℝ) ^ (-(ξ / 2 * x)) +
          (r.map fun x => (2 : ℝ) ^ (-(ξ / 2 * x))).sum) ^ 2 := by
  simp only [pRoundThetaS, Multiset.map_cons, Multiset.sum_cons]

/-- **one human**: `S_θ({x}) = 2^(−ξ x)`.

* `ξ`, `θ`: the parameters
* `x`: the power

The result is that equation. -/
private theorem pRoundTheta_singleton (ξ θ x : ℝ) :
    pRoundThetaS ξ θ ({x} : Multiset ℝ) = (2 : ℝ) ^ (-(ξ * x)) := by
  rw [← Multiset.cons_zero, pRoundTheta_cons]
  simp only [Multiset.map_zero, Multiset.sum_zero, add_zero, pRoundTheta_sq]
  ring

/-- a sum of powers of 2 over a multiset is at least 0.

* `c`: the rate
* `r`: the multiset

The result is `0 ≤ ∑_{x ∈ r} 2^(−c x)`. -/
private theorem pRoundTheta_sum_nonneg (c : ℝ) (r : Multiset ℝ) :
    0 ≤ (r.map fun x => (2 : ℝ) ^ (-(c * x))).sum :=
  Multiset.sum_nonneg fun y hy => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
    exact (Real.rpow_pos_of_pos two_pos _).le

/-- `S_θ` is positive on non-empty profiles for `0 ≤ θ < 2`.

* `ξ`, `θ`: the parameters (implicit)
* `hθ0`: `0 ≤ θ`
* `hθ2`: `θ < 2`
* `m`: the profile (implicit)
* `hm`: `m ≠ 0`

The result is `0 < S_θ(m)`. -/
theorem pRoundTheta_pos (hθ0 : 0 ≤ θ) (hθ2 : θ < 2) {m : Multiset ℝ} (hm : m ≠ 0) :
    0 < pRoundThetaS ξ θ m := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hm
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [pRoundTheta_cons]
  have h1 := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-(ξ * x))
  have h2 := pRoundTheta_sum_nonneg ξ r
  have h3 : 0 < 1 - θ / 2 := by linarith
  have h4 : 0 ≤ θ / 2 * ((2 : ℝ) ^ (-(ξ / 2 * x)) +
      (r.map fun x => (2 : ℝ) ^ (-(ξ / 2 * x))).sum) ^ 2 := by positivity
  nlinarith

/-- **the `θ`-model satisfies (P1a)**: its aggregate depends on the realised profile only.

* `I`: the individual power object (level I) (implicit)
* `κ`, `ξ`, `θ`: the parameters of the model (implicit)
* `𝒟`: the domain (implicit)

The result is `AxiomP1a I (pRoundThetaPP I κ ξ θ) 𝒟`. -/
theorem pRoundTheta_axiomP1a {𝒟 : RoundDomain ℝ} : AxiomP1a I (pRoundThetaPP I κ ξ θ) 𝒟 :=
  fun _ _ _ h h' => (pRoundTheta_ppAt h).1.trans (pRoundTheta_ppAt h').1.symm

/-- `S_θ` falls strictly in each entry, for `ξ > 0` and `0 ≤ θ < 2`.

* `ξ`, `θ`: the parameters (implicit)
* `hξ`: `0 < ξ`
* `hθ0`: `0 ≤ θ`
* `hθ2`: `θ < 2`
* `x`, `y`: the two values of the entry (implicit)
* `hxy`: `x < y`
* `r`: the rest of the profile

The result is `S_θ(y ::ₘ r) < S_θ(x ::ₘ r)`. -/
private theorem pRoundTheta_lt_cons (hξ : 0 < ξ) (hθ0 : 0 ≤ θ) (hθ2 : θ < 2) {x y : ℝ} (hxy : x < y)
    (r : Multiset ℝ) : pRoundThetaS ξ θ (y ::ₘ r) < pRoundThetaS ξ θ (x ::ₘ r) := by
  rw [pRoundTheta_cons, pRoundTheta_cons]
  have ha : (2 : ℝ) ^ (-(ξ * y)) < (2 : ℝ) ^ (-(ξ * x)) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
  have hb : (2 : ℝ) ^ (-(ξ / 2 * y)) < (2 : ℝ) ^ (-(ξ / 2 * x)) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
  have hb0 := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-(ξ / 2 * y))
  have hB := pRoundTheta_sum_nonneg (ξ / 2) r
  have h3 : 0 < 1 - θ / 2 := by linarith
  have hsq : ((2 : ℝ) ^ (-(ξ / 2 * y)) + (r.map fun x => (2 : ℝ) ^ (-(ξ / 2 * x))).sum) ^ 2 ≤
      ((2 : ℝ) ^ (-(ξ / 2 * x)) + (r.map fun x => (2 : ℝ) ^ (-(ξ / 2 * x))).sum) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ θ / 2 by linarith)
  nlinarith

/-- `NearProfile` is monotone in the tolerance.

* `δ`, `δ'`: the two tolerances (implicit)
* `hle`: `δ ≤ δ'`
* `m`, `m'`: the two profiles (implicit)
* `h`: `NearProfile δ m m'`

The result is `NearProfile δ' m m'`. -/
private theorem pRoundTheta_nearProfile_mono {δ δ' : ℝ} (hle : δ ≤ δ') {m m' : Multiset ℝ}
    (h : NearProfile δ m m') : NearProfile δ' m m' := by
  obtain ⟨xs, ys, h1, h2, hn⟩ := h
  exact ⟨xs, ys, h1, h2, hn.imp fun _ _ h => h.trans_le hle⟩

/-- **the `θ`-model satisfies (P2a)** for `κ, ξ > 0` and `0 ≤ θ < 2`: `S_θ` falls strictly in
each entry (`pRoundTheta_lt_cons`), and `−κ ld ((1 − θ/2) A + (θ/2) B²)` is continuous at the two
sums `A`, `B` of the profile, which are continuous in the profile (`firstP_sum_cont`).

* `I`: the individual power object (level I) (implicit)
* `κ`, `ξ`, `θ`: the parameters of the model (implicit)
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`
* `hθ0`: `0 ≤ θ`
* `hθ2`: `θ < 2`
* `𝒟`: the domain (implicit)

The result is `AxiomP2a I (pRoundThetaPP I κ ξ θ) 𝒟`. -/
theorem pRoundTheta_axiomP2a (hκ : 0 < κ) (hξ : 0 < ξ) (hθ0 : 0 ≤ θ) (hθ2 : θ < 2)
    {𝒟 : RoundDomain ℝ} : AxiomP2a I (pRoundThetaPP I κ ξ θ) 𝒟 := by
  refine ⟨fun r x y v w hv hw hxy => ?_, fun m v hmv ε hε => ?_⟩
  · rw [(pRoundTheta_ppAt hv).1, (pRoundTheta_ppAt hw).1]
    exact firstP_negLogb_strictAntiOn hκ
      (mem_Ioi.2 (pRoundTheta_pos hθ0 hθ2 (Multiset.cons_ne_zero)))
      (mem_Ioi.2 (pRoundTheta_pos hθ0 hθ2 (Multiset.cons_ne_zero)))
      (pRoundTheta_lt_cons hξ hθ0 hθ2 hxy r)
  · obtain ⟨hv, hm0⟩ := pRoundTheta_ppAt hmv
    have hS := pRoundTheta_pos (ξ := ξ) hθ0 hθ2 hm0
    set A := (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum
    set B := (m.map fun x => (2 : ℝ) ^ (-(ξ / 2 * x))).sum
    have hG : ContinuousAt (fun p : ℝ × ℝ =>
        -κ * Real.logb 2 ((1 - θ / 2) * p.1 + θ / 2 * p.2 ^ 2)) (A, B) :=
      continuousAt_const.mul (ContinuousAt.logb (by fun_prop) hS.ne')
    obtain ⟨η, hη, hηG⟩ := Metric.continuousAt_iff.1 hG ε hε
    obtain ⟨δ₁, hδ₁, hA⟩ := firstP_sum_cont (S := univ) (m := m)
      (firstP_exp_continuous ξ).continuousOn (fun _ _ => mem_univ _) hη
    obtain ⟨δ₂, hδ₂, hB⟩ := firstP_sum_cont (S := univ) (m := m)
      (firstP_exp_continuous (ξ / 2)).continuousOn (fun _ _ => mem_univ _) hη
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun m' v' hm' hn => ?_⟩
    have e1 := hA m' (pRoundTheta_nearProfile_mono (min_le_left _ _) hn) fun _ _ => mem_univ _
    have e2 := hB m' (pRoundTheta_nearProfile_mono (min_le_right _ _) hn) fun _ _ => mem_univ _
    rw [hv, (pRoundTheta_ppAt hm').1]
    have := hηG (x := ((m'.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum,
      (m'.map fun x => (2 : ℝ) ^ (-(ξ / 2 * x))).sum))
      (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt e1 e2)
    rwa [Real.dist_eq] at this

/-- **the `θ`-model satisfies (P8-S)**, with (I7-S): for one human `S_θ = 2^(−ξ x)`, so the
aggregate is `κ ξ x`, additive in the power.

* `I`: the individual power object (level I) (implicit)
* `κ`, `ξ`, `θ`: the parameters of the model (implicit)
* `𝒟`: the domain (implicit)
* `h7`: (I7-S) for `I` on `𝒟`

The result is `AxiomP8S (pRoundThetaPP I κ ξ θ) 𝒟`. -/
theorem pRoundTheta_axiomP8S {𝒟 : RoundDomain ℝ} (h7 : AxiomI7S I 𝒟) :
    AxiomP8S (pRoundThetaPP I κ ξ θ) 𝒟 := by
  intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ t₂ hA₁ hA₂ hst hP
  show -κ * Real.logb 2 (pRoundThetaS ξ θ (ipProfile I _ _ [0] _)) =
    -κ * Real.logb 2 (pRoundThetaS ξ θ (ipProfile I M₁ π₁ [0] s₁)) +
      -κ * Real.logb 2 (pRoundThetaS ξ θ (ipProfile I M₂ π₂ [0] t₂))
  simp only [ipProfile, List.map_cons, List.map_nil, Multiset.coe_singleton,
    pRoundTheta_singleton, firstP_negLogb_exp]
  rw [h7 M₁ π₁ M₂ π₂ 0 s₁ t₂ hA₁ hA₂ hst hP]
  ring

/-- a common shift `c` of the entries multiplies `S_θ` by `2^(−ξ c)` (`S_θ` is homogeneous of
degree 1 in the `a_h`).

* `ξ`, `θ`: the parameters
* `c`: the shift
* `xs`: the list of entries

The result is `S_θ(xs + c) = 2^(−ξ c) S_θ(xs)`. -/
private theorem pRoundTheta_shift (ξ θ c : ℝ) (xs : List ℝ) :
    pRoundThetaS ξ θ ((xs.map fun x => x + c : List ℝ) : Multiset ℝ) =
      (2 : ℝ) ^ (-(ξ * c)) * pRoundThetaS ξ θ (xs : Multiset ℝ) := by
  rw [pRoundTheta_coe, pRoundTheta_coe, List.map_map, List.map_map]
  simp only [Function.comp_def]
  rw [firstP_sum_exp_shift ξ c, firstP_sum_exp_shift (ξ / 2) c, mul_pow, pRoundTheta_sq]
  ring

/-- **the `θ`-model satisfies (P5-SC)**, with (I7-S): a static component with `k` goals adds
`λ ld k` to every counted power (`firstP_static_shift`), which multiplies `S_θ` by
`2^(−ξ λ ld k)` (`pRoundTheta_shift`) and adds `κ ξ λ ld k` to the aggregate.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `κ`, `ξ`, `θ`: the parameters of the model (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hsum`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `h7`: (I7-S) for `I` on the Round domain
* `hθ0`: `0 ≤ θ`
* `hθ2`: `θ < 2`

The result is `AxiomP5SC (pRoundThetaPP I κ ξ θ) (roundDomain ℝ)`. -/
theorem pRoundTheta_axiomP5SC (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) (hθ0 : 0 ≤ θ) (hθ2 : θ < 2) :
    AxiomP5SC (pRoundThetaPP I κ ξ θ) (roundDomain ℝ) := by
  have key : ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
      (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
      (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ) (who : List (Fin n)) (s : St₁) (t₂ : St₂) (k : ℕ),
      Adm (roundDomain ℝ) M₁ π₁ → (roundDomain ℝ) M₂ → M₂.IsStatic →
      (roundDomain ℝ) (M₁.prodStatic M₂) → who ≠ [] → M₂.GoalCountIs who t₂ k →
      (pRoundThetaPP I κ ξ θ).val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂) -
        (pRoundThetaPP I κ ξ θ).val M₁ π₁ who s = κ * ξ * (lam * Real.logb 2 k) := by
    intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s t₂ k hA₁ hM₂ hst hP hne hk
    have hprof : ipProfile I (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂) =
        (((who.map fun h => I.val M₁ π₁ h s).map fun x => x + lam * Real.logb 2 k : List ℝ) :
          Multiset ℝ) := by
      rw [ipProfile, List.map_map]
      congr 1
      refine List.map_congr_left fun h hh => ?_
      simp only [Function.comp_apply]
      rw [firstP_static_shift h2 h3 hφ0 hφ1 hsum h7 hA₁ hM₂ hst hP h s t₂, hk h hh]
    have hm0 : ipProfile I M₁ π₁ who s ≠ 0 := by simp [ipProfile, hne]
    have hS := pRoundTheta_pos (ξ := ξ) hθ0 hθ2 hm0
    show -κ * Real.logb 2 (pRoundThetaS ξ θ (ipProfile I _ _ who (s, t₂))) -
      -κ * Real.logb 2 (pRoundThetaS ξ θ (ipProfile I M₁ π₁ who s)) = _
    rw [hprof, pRoundTheta_shift, ← ipProfile,
      Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hS.ne',
      Real.logb_rpow two_pos (by norm_num)]
    ring
  intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s t₂ n' St₁' Ar₁' Ah₁' Γ₁' St₂' Ar₂' Ah₂'
    Γ₂' M₁' π₁' M₂' who' s' t₂' k hA₁ hM₂ hst hP _ hne hA₁' hM₂' hst' hP' _ hne' _ hk hk'
  rw [key M₁ π₁ M₂ who s t₂ k hA₁ hM₂ hst hP hne hk,
    key M₁' π₁' M₂' who' s' t₂' k hA₁' hM₂' hst' hP' hne' hk']

/-- **the `θ`-model satisfies (P4a)**, by (C1a) and (I1a): the old powers are kept
(`firstP_addHuman_ip`), and the bystander adds `2^(−ξ y)` to the first sum and `2^(−ξ y / 2)` to
the second, both below any `η > 0` for `y` large.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `κ`, `ξ`, `θ`: the parameters of the model (implicit)
* `h1`: (C1a) for `C` on the Round domain
* `i1`: (I1a) for `C`, `I` on the Round domain
* `hξ`: `0 < ξ`
* `hθ0`: `0 ≤ θ`
* `hθ2`: `θ < 2`

The result is `AxiomP4a I (pRoundThetaPP I κ ξ θ) (roundDomain ℝ)`. -/
theorem pRoundTheta_axiomP4a (h1 : AxiomC1a C (roundDomain ℝ))
    (i1 : AxiomI1a C I (roundDomain ℝ)) (hξ : 0 < ξ) (hθ0 : 0 ≤ θ) (hθ2 : θ < 2) :
    AxiomP4a I (pRoundThetaPP I κ ξ θ) (roundDomain ℝ) := by
  intro n St Ar Ah Γ M πr who s hM _ hne ε hε
  have hm0 : ipProfile I M πr who s ≠ 0 := by simp [ipProfile, hne]
  have hS := pRoundTheta_pos (ξ := ξ) hθ0 hθ2 hm0
  rw [ipProfile, pRoundTheta_coe] at hS
  have hG : ContinuousAt (fun p : ℝ × ℝ =>
      -κ * Real.logb 2 ((1 - θ / 2) * p.1 + θ / 2 * p.2 ^ 2))
      (((who.map fun h => I.val M πr h s).map fun x => (2 : ℝ) ^ (-(ξ * x))).sum,
        ((who.map fun h => I.val M πr h s).map fun x => (2 : ℝ) ^ (-(ξ / 2 * x))).sum) :=
    continuousAt_const.mul (ContinuousAt.logb (by fun_prop) hS.ne')
  obtain ⟨η, hη, hηG⟩ := Metric.continuousAt_iff.1 hG ε hε
  refine ⟨max (-Real.logb 2 η / ξ) (-Real.logb 2 η / (ξ / 2)),
    fun {Γ'} menu goals' target' cond' joint' hnew hK hB => ?_⟩
  have hprof : ipProfile I (M.addHuman menu goals' target' cond' joint') πr
      (who.map Fin.castSucc ++ [Fin.last n]) s =
      ((who.map (fun h => I.val M πr h s) ++
        [I.val (M.addHuman menu goals' target' cond' joint') πr (Fin.last n) s] : List ℝ) :
          Multiset ℝ) := by
    rw [ipProfile, List.map_append, List.map_map]
    congr 2
    refine List.map_congr_left fun h _ => ?_
    simp only [Function.comp_apply]
    rw [firstP_addHuman_ip h1 i1 hM hnew hK h s]
  show |-κ * Real.logb 2 (pRoundThetaS ξ θ (ipProfile I _ πr _ s)) -
    -κ * Real.logb 2 (pRoundThetaS ξ θ (ipProfile I M πr who s))| < ε
  rw [hprof, ipProfile, pRoundTheta_coe, pRoundTheta_coe, List.map_append, List.map_append,
    List.sum_append, List.sum_append]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  set y := I.val (M.addHuman menu goals' target' cond' joint') πr (Fin.last n) s
  have ha : (2 : ℝ) ^ (-(ξ * y)) < η := by
    rw [← Real.lt_logb_iff_rpow_lt one_lt_two hη]
    have := (le_max_left _ _).trans_lt hB
    rw [div_lt_iff₀ hξ] at this
    linarith
  have hb : (2 : ℝ) ^ (-(ξ / 2 * y)) < η := by
    rw [← Real.lt_logb_iff_rpow_lt one_lt_two hη]
    have := (le_max_right _ _).trans_lt hB
    rw [div_lt_iff₀ (by linarith)] at this
    linarith
  have hpa := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-(ξ * y))
  have hpb := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-(ξ / 2 * y))
  have := hηG (x := (((who.map fun h => I.val M πr h s).map fun x => (2 : ℝ) ^ (-(ξ * x))).sum +
      (2 : ℝ) ^ (-(ξ * y)),
    ((who.map fun h => I.val M πr h s).map fun x => (2 : ℝ) ^ (-(ξ / 2 * x))).sum +
      (2 : ℝ) ^ (-(ξ / 2 * y))))
    (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, add_sub_cancel_left,
      abs_of_pos hpa, abs_of_pos hpb]; exact max_lt ha hb)
  rwa [Real.dist_eq] at this

/-- **the log-sum form gives (P3a)**: `−κ ld` falls strictly, so the order of the aggregates of
`z ::ₘ r₁` and `z ::ₘ r₂` is that of `∑_{r₂} 2^(−ξ x)` and `∑_{r₁} 2^(−ξ x)`, whatever `z` is.

* `I`: the individual power object (level I) (implicit)
* `P`: the present aggregate power object (level P) (implicit)
* `𝒟`: the domain (implicit)
* `h`: `P` has `PPLogSumForm` on `𝒟`

The result is `AxiomP3a I P 𝒟`. -/
theorem pRoundTheta_axiomP3a_of_logSum {P : RoundPPObject ℝ} {𝒟 : RoundDomain ℝ}
    (h : PPLogSumForm I P 𝒟) : AxiomP3a I P 𝒟 := by
  obtain ⟨κ, ξ, hκ, -, hf⟩ := h
  intro r₁ r₂ z z' v₁ v₂ v₁' v₂' _ h₁ h₂ h₁' h₂'
  rw [hf _ _ h₁, hf _ _ h₂, hf _ _ h₁', hf _ _ h₂']
  simp only [Multiset.map_cons, Multiset.sum_cons]
  have ez := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-(ξ * z))
  have ez' := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-(ξ * z'))
  have hr₁ := pRoundTheta_sum_nonneg ξ r₁
  have hr₂ := pRoundTheta_sum_nonneg ξ r₂
  have hm := firstP_negLogb_strictAntiOn hκ
  have a₁ : (2 : ℝ) ^ (-(ξ * z)) + (r₁.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum ∈ Ioi (0 : ℝ) :=
    mem_Ioi.2 (by linarith)
  have a₂ : (2 : ℝ) ^ (-(ξ * z)) + (r₂.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum ∈ Ioi (0 : ℝ) :=
    mem_Ioi.2 (by linarith)
  have a₃ : (2 : ℝ) ^ (-(ξ * z')) + (r₁.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum ∈ Ioi (0 : ℝ) :=
    mem_Ioi.2 (by linarith)
  have a₄ : (2 : ℝ) ^ (-(ξ * z')) + (r₂.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum ∈ Ioi (0 : ℝ) :=
    mem_Ioi.2 (by linarith)
  constructor
  · intro h
    exact (hm.lt_iff_gt a₃ a₄).2 (by linarith [(hm.lt_iff_gt a₁ a₂).1 h])
  · intro h
    exact (hm.lt_iff_gt a₁ a₂).2 (by linarith [(hm.lt_iff_gt a₃ a₄).1 h])

/-- **the `θ`-model fails (P3a)** for `0 < θ < 2`. With `b = 2^(−ξ x / 2)`,
`δ = (2 − θ) / (32 (2 + θ))` and `M = 1/2 − θ / (2 (2 + θ)) − δ / 4`, take `r₁` with `b = M + δ/2`
twice and `r₂` with `b = M + 1/8` and `b = M − 1/8`; then
`S_θ(z ::ₘ r₁) − S_θ(z ::ₘ r₂) = θ δ (b_z − 1/2)`, which changes sign between `b_z = 1` (the power
0) and `b_z = 1/4`. All four profiles lie in `[0, ∞)`, so they are realised (`profileN_ppAt`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `κ`, `ξ`, `θ`: the parameters of the model (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`
* `hθ0`: `0 < θ`
* `hθ2`: `θ < 2`

The result is `¬ AxiomP3a I (pRoundThetaPP I κ ξ θ) (roundDomain ℝ)`. -/
theorem pRoundTheta_not_axiomP3a (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hlog : IPLogForm C I (roundDomain ℝ)) (hκ : 0 < κ)
    (hξ : 0 < ξ) (hθ0 : 0 < θ) (hθ2 : θ < 2) :
    ¬ AxiomP3a I (pRoundThetaPP I κ ξ θ) (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hform⟩ := hlog
  intro hP3
  have hb : ∀ c : ℝ, 0 < c → (2 : ℝ) ^ (-(ξ / 2 * (-(2 / ξ) * Real.logb 2 c))) = c :=
    fun c hc => by
      rw [show -(ξ / 2 * (-(2 / ξ) * Real.logb 2 c)) = Real.logb 2 c by field_simp,
        Real.rpow_logb two_pos (by norm_num) hc]
  have ha : ∀ c : ℝ, 0 < c → (2 : ℝ) ^ (-(ξ * (-(2 / ξ) * Real.logb 2 c))) = c ^ 2 :=
    fun c hc => by rw [← pRoundTheta_sq, hb c hc]
  have hpw : ∀ c : ℝ, 0 < c → c ≤ 1 → 0 ≤ -(2 / ξ) * Real.logb 2 c := fun c hc hc1 => by
    have := Real.logb_nonpos one_lt_two hc.le hc1
    have : 0 < 2 / ξ := by positivity
    nlinarith
  have hθ2' : 0 < 2 - θ := by linarith
  have hδ : 0 < (2 - θ) / (32 * (2 + θ)) := by positivity
  have hδ1 : (2 - θ) / (32 * (2 + θ)) < 1 / 32 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hq : θ / (2 * (2 + θ)) < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hq0 : 0 < θ / (2 * (2 + θ)) := by positivity
  set δ := (2 - θ) / (32 * (2 + θ)) with hδdef
  set M := 1 / 2 - θ / (2 * (2 + θ)) - δ / 4 with hMdef
  set pw : ℝ → ℝ := fun c => -(2 / ξ) * Real.logb 2 c with hpwdef
  set r₁ : Multiset ℝ := pw (M + δ / 2) ::ₘ pw (M + δ / 2) ::ₘ 0
  set r₂ : Multiset ℝ := pw (M + 1 / 8) ::ₘ pw (M - 1 / 8) ::ₘ 0
  have hu : 0 < M + δ / 2 := by linarith
  have hu1 : M + δ / 2 ≤ 1 := by linarith
  have hp : 0 < M + 1 / 8 := by linarith
  have hp1 : M + 1 / 8 ≤ 1 := by linarith
  have hq' : 0 < M - 1 / 8 := by linarith
  have hq1 : M - 1 / 8 ≤ 1 := by linarith
  have hS : ∀ z : ℝ, 0 < z → pRoundThetaS ξ θ (pw z ::ₘ r₁) - pRoundThetaS ξ θ (pw z ::ₘ r₂) =
      θ * δ * (z - 1 / 2) := fun z hz => by
    simp only [r₁, r₂, pRoundThetaS, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
      Multiset.sum_zero, pw, ha z hz, hb z hz, ha _ hu, hb _ hu, ha _ hp, hb _ hp, ha _ hq',
      hb _ hq']
    rw [hMdef, hδdef]
    field_simp
    ring
  have real : ∀ z : ℝ, 0 < z → z ≤ 1 → ∀ r : Multiset ℝ, (∀ x ∈ r, 0 ≤ x) →
      ∃ v, PPAt I (pRoundThetaPP I κ ξ θ) (roundDomain ℝ) (pw z ::ₘ r) v :=
    fun z hz hz1 r hr => profileN_ppAt h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hform _
      (Multiset.cons_ne_zero) fun x hx => by
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact hpw z hz hz1
        · exact hr x hx
  have hr₁ : ∀ x ∈ r₁, 0 ≤ x := fun x hx => by
    simp only [r₁, Multiset.mem_cons, Multiset.notMem_zero, or_false, or_self] at hx
    rw [hx]
    exact hpw _ hu hu1
  have hr₂ : ∀ x ∈ r₂, 0 ≤ x := fun x hx => by
    simp only [r₂, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl
    · exact hpw _ hp hp1
    · exact hpw _ hq' hq1
  obtain ⟨v₁, hv₁⟩ := real 1 one_pos le_rfl r₁ hr₁
  obtain ⟨v₂, hv₂⟩ := real 1 one_pos le_rfl r₂ hr₂
  obtain ⟨v₁', hv₁'⟩ := real (1 / 4) (by norm_num) (by norm_num) r₁ hr₁
  obtain ⟨v₂', hv₂'⟩ := real (1 / 4) (by norm_num) (by norm_num) r₂ hr₂
  have key := hP3 r₁ r₂ (pw 1) (pw (1 / 4)) v₁ v₂ v₁' v₂' (by simp [r₁, r₂]) hv₁ hv₂ hv₁' hv₂'
  rw [(pRoundTheta_ppAt hv₁).1, (pRoundTheta_ppAt hv₂).1, (pRoundTheta_ppAt hv₁').1,
    (pRoundTheta_ppAt hv₂').1] at key
  have hm := firstP_negLogb_strictAntiOn hκ
  have P : ∀ z, 0 < pRoundThetaS ξ θ (pw z ::ₘ r₁) ∧ 0 < pRoundThetaS ξ θ (pw z ::ₘ r₂) :=
    fun z => ⟨pRoundTheta_pos hθ0.le hθ2 Multiset.cons_ne_zero,
      pRoundTheta_pos hθ0.le hθ2 Multiset.cons_ne_zero⟩
  have e1 := hS 1 one_pos
  have e2 := hS (1 / 4) (by norm_num)
  have l1 : -κ * Real.logb 2 (pRoundThetaS ξ θ (pw 1 ::ₘ r₁)) <
      -κ * Real.logb 2 (pRoundThetaS ξ θ (pw 1 ::ₘ r₂)) :=
    hm (mem_Ioi.2 (P 1).2) (mem_Ioi.2 (P 1).1) (by nlinarith [mul_pos hθ0 hδ])
  have l2 : -κ * Real.logb 2 (pRoundThetaS ξ θ (pw (1 / 4) ::ₘ r₂)) <
      -κ * Real.logb 2 (pRoundThetaS ξ θ (pw (1 / 4) ::ₘ r₁)) :=
    hm (mem_Ioi.2 (P _).1) (mem_Ioi.2 (P _).2) (by nlinarith [mul_pos hθ0 hδ])
  exact lt_asymm (key.1 l1) l2

/-- **Independence of (P3a) in `FirstTheoremPRoundSum`** (`notes/phase-a-ptl-findings.md`,
Section 6.2, independence, "without (P3a), the `θ`-model"): for `0 < θ < 2` the `θ`-model
(`pRoundThetaPP`) satisfies the other axioms of `FirstTheoremPRoundSum` on the level P and fails
(P3a) and the log-sum form.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `κ`: the factor `κ` (implicit)
* `ξ`: the rate `ξ` (implicit)
* `θ`: the weight `θ` of the cross terms (implicit)
* `h1`: (C1a) for `C` on the Round domain
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `i1`: (I1a) for `C`, `I` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`
* `hθ0`: `0 < θ`
* `hθ2`: `θ < 2`

The result is that `pRoundThetaPP I κ ξ θ` satisfies (P1a), (P2a), (P8-S), (P4a) and (P5-SC)
and fails (P3a) and `PPLogSumForm`. -/
theorem firstPRoundSum_indep_P3a (h1 : AxiomC1a C (roundDomain ℝ))
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hlog : IPLogForm C I (roundDomain ℝ)) (i1 : AxiomI1a C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) (hκ : 0 < κ) (hξ : 0 < ξ) (hθ0 : 0 < θ) (hθ2 : θ < 2) :
    AxiomP1a I (pRoundThetaPP I κ ξ θ) (roundDomain ℝ) ∧
      AxiomP2a I (pRoundThetaPP I κ ξ θ) (roundDomain ℝ) ∧
      AxiomP8S (pRoundThetaPP I κ ξ θ) (roundDomain ℝ) ∧
      AxiomP4a I (pRoundThetaPP I κ ξ θ) (roundDomain ℝ) ∧
      AxiomP5SC (pRoundThetaPP I κ ξ θ) (roundDomain ℝ) ∧
      ¬ AxiomP3a I (pRoundThetaPP I κ ξ θ) (roundDomain ℝ) ∧
      ¬ PPLogSumForm I (pRoundThetaPP I κ ξ θ) (roundDomain ℝ) := by
  have hn := pRoundTheta_not_axiomP3a h2 h3 h4 h5 hlog hκ hξ hθ0 hθ2
  obtain ⟨lam, φ, -, -, -, hφ0, hφ1, hsum⟩ := hlog
  exact ⟨pRoundTheta_axiomP1a, pRoundTheta_axiomP2a hκ hξ hθ0.le hθ2, pRoundTheta_axiomP8S h7,
    pRoundTheta_axiomP4a h1 i1 hξ hθ0.le hθ2,
    pRoundTheta_axiomP5SC h2 h3 hφ0 hφ1 hsum h7 hθ0.le hθ2, hn,
    fun hf => hn (pRoundTheta_axiomP3a_of_logSum hf)⟩

end SafeAgents

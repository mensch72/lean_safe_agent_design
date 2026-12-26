import SafeAgents.Power.Axioms.SMFirstTEvPair

/-!
# The first theorem of the level T per event: the analytic core

Step Y9 of `notes/phase-a-g-semimarkov.md`, Section 6 (the note's Section 3.5): the analytic part
of the proof of the claims `SMFirstTheoremTEvSC` and `SMFirstTheoremTEv`
(`Trial/Power/SMLevels.lean`), on a function `Φ` of the lists of event pairs (value, duration).
The lists are those that plays can give (`EvValid`): not empty, durations not negative, and the
last pair of duration 1 (the terminal state counts one unit, `eventPairs`). The hypotheses
(`FirstTEvHyp`) are the per-event readings (T0-w), the merge, (T2-w), (T3-w), (T5-w), (T6-w) on
these lists, and the shift law that (T8-S) gives with static components of the values `c₀ ld j`:
`Φ (ps + c₀ ld j) = Φ ps + Φ [(c₀ ld j, 1)]` for `j ≥ 1`.

* **Unit durations** (`firstTEv_unit`): on the lists with durations 1 the hypotheses are those of
  the Round core (`FirstTSCHyp`, with every list realised and `c = c₀`), so `firstTSC_core` gives
  `Φ = s · firstTCE γ η` there.
* **The pair map** `Θ_d(z, y) = Φ [(z, d), (y, 1)] / s` (`evΘ`) carries all of `Φ`: by (T5-w),
  `Φ ((z, d) :: ps) = s Θ_d(z, Φ ps / s)` (`FirstTEvUnit.cons`). It is translation-equivariant
  for every real shift (`FirstTEvUnit.Θ_shift`: periodic under `c₀ ld j`, continuous, and the
  values `c₀ (ld k − ld N)` are dense). In the weights `w = 2^(−η v)` it is the map `K_d(a, m)`
  (`evK`): homogeneous, `K_0(a, m) = m` ((T0-w)), `K_(d+d') = K_d ∘ K_(d')` (the merge),
  `K_1(a, m) = a + γ m` (unit durations).
* **The half step** (`evAffine_of_comp`): a homogeneous map whose square is affine, with (T3-w)
  between a list `(x, h) (y, h) (z, 1)` and a list `(u, 2h) (z, 1)`, is affine; so
  `K_h(a, m) = [h] a + γ^h m` at `h = 2^(−i)` (`FirstTEvUnit.K_dyadic`), at the multiples of
  `2^(−i)` (`FirstTEvUnit.K_dyadicMul`), and by the continuity in the durations at every `d ≥ 0`
  (`FirstTEvUnit.K_eq`).
* **The form** (`firstTEv_core`): `Φ ps = s · (−ld W(ps) / η)` with
  `W(ps) = evDiscSum γ` of the pairs `(2^(−η P_k), d_k)`, for `s > 0`, `γ ∈ (0, 1)`, `η ≠ 0`;
  the third form (`η > 0`) under the reading of (T4a) (`firstTEv_core_T4a`).

**Status**: every result is proved in Lean, under the named hypothesis Q1 for sequences (through
`firstTSC_core`), taken as an argument.

The core is in three files: the lists, the hypotheses, unit durations and the half step in
`SafeAgents/Power/Axioms/SMFirstTEvBase.lean`; the pair map and the weight map in
`SafeAgents/Power/Axioms/SMFirstTEvPair.lean`; the dyadic durations and the form here.
-/

namespace SafeAgents
open Set Filter Topology

section Dyadic

variable {Φ : List (ℝ × ℝ) → ℝ} {c₀ s γ η : ℝ}

/-- **The weight map at the durations `2^(−i)`**: `K_h(a, m) = [h] a + γ^h m`, by induction on
`i` with the half step (`evAffine_of_comp`).

* `a`, `m`: a number
* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `i`: the exponent

The result is `K_h(a, m) = [h] a + γ^h m` for `h = (1/2)^i` and all `a, m > 0`. -/
theorem FirstTEvUnit.K_dyadic (U : FirstTEvUnit Φ c₀ s γ η) (i : ℕ) : ∀ a m : ℝ, 0 < a → 0 < m →
    evK Φ s η ((1 / 2 : ℝ) ^ i) a m =
      evBr γ ((1 / 2 : ℝ) ^ i) * a + γ ^ ((1 / 2 : ℝ) ^ i) * m := by
  have hγ0 := U.hγ0
  have hγ1 := U.hγ1
  induction i with
  | zero =>
    intro a m ha hm
    rw [pow_zero, U.K_one ha hm, evBr_one hγ1.ne, Real.rpow_one, one_mul]
  | succ i ih =>
    set h : ℝ := (1 / 2 : ℝ) ^ (i + 1) with hh_def
    have hh : 0 < h := by positivity
    have hh2 : h + h = (1 / 2 : ℝ) ^ i := by rw [hh_def, pow_succ]; ring
    have hT : ∀ a m, 0 < a → 0 < m →
        evK Φ s η (h + h) a m = evBr γ (h + h) * a + γ ^ (h + h) * m := by
      rw [hh2]; exact ih
    have hα : 0 < evBr γ (h + h) := evBr_pos hγ0 hγ1 (by linarith)
    have hβ : 0 < γ ^ (h + h) := Real.rpow_pos_of_pos hγ0 _
    have key := evAffine_of_comp (Kh := evK Φ s η h) hα hβ (fun a m _ _ => evK_pos h a m)
      (fun l a m hl ha hm => U.K_hom hh.le hl ha hm)
      (fun a m ha hm => by rw [← U.K_merge hh.le hh.le, hT a m ha hm])
      (fun a m m' _ hm hmm => U.K_lt_right hh.le hm hmm)
      (fun a a' m ha haa _ => U.K_lt_left hh ha haa)
      (fun a b c m m' _ _ hc hm hm' hlt => by
        rw [← hT c m' hc hm']
        rw [← hT c m hc hm] at hlt
        exact U.K_T3 hh.le a b c m m' hlt)
    have hsq : √(γ ^ (h + h)) = γ ^ h := by
      rw [Real.rpow_add hγ0, ← sq]
      exact Real.sqrt_sq (Real.rpow_nonneg hγ0.le _)
    have hbr : evBr γ (h + h) / (1 + γ ^ h) = evBr γ h := by
      have h1 : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ1.ne)
      have h2 : (1 : ℝ) + γ ^ h ≠ 0 := by have := Real.rpow_pos_of_pos hγ0 h; positivity
      unfold evBr
      rw [Real.rpow_add hγ0]
      field_simp
      ring
    intro a m ha hm
    rw [key a m ha hm, hsq, hbr]

/-- **The weight map at the multiples of `2^(−i)`**: `K_(j h)(a, m) = [j h] a + γ^(j h) m`, by
the merge.

* `a`, `m`: a number
* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `i`, `j`: the exponent and the multiple

The result is that equation for `h = (1/2)^i` and all `a, m > 0`. -/
theorem FirstTEvUnit.K_dyadicMul (U : FirstTEvUnit Φ c₀ s γ η) (i j : ℕ) :
    ∀ a m : ℝ, 0 < a → 0 < m →
      evK Φ s η (j * (1 / 2 : ℝ) ^ i) a m =
        evBr γ (j * (1 / 2 : ℝ) ^ i) * a + γ ^ ((j : ℝ) * (1 / 2 : ℝ) ^ i) * m := by
  have hγ0 := U.hγ0
  have hγ1 := U.hγ1
  have hh : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i := by positivity
  induction j with
  | zero =>
    intro a m _ hm
    simp only [Nat.cast_zero, zero_mul, Real.rpow_zero]
    rw [U.K_zero a hm]
    unfold evBr
    simp
  | succ j ih =>
    intro a m ha hm
    have e : ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i = (1 / 2 : ℝ) ^ i + j * (1 / 2 : ℝ) ^ i := by
      push_cast; ring
    rw [e, U.K_merge hh (by positivity), U.K_dyadic i a _ ha (evK_pos _ _ _), ih a m ha hm,
      evBr_add hγ0 hγ1.ne, Real.rpow_add hγ0]
    ring

/-- **The weight map at every duration**: `K_d(a, m) = [d] a + γ^d m` for `d ≥ 0`, from the
multiples of `2^(−i)` below `d` by the continuity in the duration.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`, `a`, `m`: the duration and the weights (implicit)
* `hd`: `0 ≤ d`
* `ha`, `hm`: `0 < a`, `0 < m`

The result is `K_d(a, m) = [d] a + γ^d m`. -/
theorem FirstTEvUnit.K_eq (U : FirstTEvUnit Φ c₀ s γ η) {d a m : ℝ} (hd : 0 ≤ d) (ha : 0 < a)
    (hm : 0 < m) : evK Φ s η d a m = evBr γ d * a + γ ^ d * m := by
  have hγ0 := U.hγ0
  set D : ℕ → ℝ := fun i => (⌊d * 2 ^ i⌋₊ : ℝ) * (1 / 2 : ℝ) ^ i with hD
  have h2 : ∀ i : ℕ, (2 : ℝ) ^ i * (1 / 2 : ℝ) ^ i = 1 := fun i => by
    rw [← mul_pow]; norm_num
  have hD0 : ∀ i, 0 ≤ D i := fun i => by positivity
  have hDle : ∀ i, D i ≤ d := fun i => by
    have := Nat.floor_le (a := d * 2 ^ i) (by positivity)
    calc D i ≤ d * 2 ^ i * (1 / 2 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = d := by rw [mul_assoc, h2, mul_one]
  have hDge : ∀ i, d - (1 / 2 : ℝ) ^ i ≤ D i := fun i => by
    have := Nat.lt_floor_add_one (d * 2 ^ i)
    have e : d - (1 / 2 : ℝ) ^ i = (d * 2 ^ i - 1) * (1 / 2 : ℝ) ^ i := by
      rw [sub_mul, mul_assoc, h2, mul_one, one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hDt : Tendsto D atTop (𝓝 d) := by
    have hlow : Tendsto (fun i : ℕ => d - (1 / 2 : ℝ) ^ i) atTop (𝓝 d) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_sub d
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hDge hDle
  -- the left side tends to `K_d(a, m)`
  have hΘ : Tendsto (fun i => evΘ Φ s (D i) (evG η a) (evG η m)) atTop
      (𝓝 (evΘ Φ s d (evG η a) (evG η m))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := U.Θ_cont hd (evG η a) (evG η m) hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hDt δ hδ
    exact ⟨N, fun n hn => by
      rw [Real.dist_eq]
      exact hδ' (D n) (hD0 n) (by rw [← Real.dist_eq]; exact hN n hn)⟩
  have hc : Continuous fun x : ℝ => (2 : ℝ) ^ (-(η * x)) :=
    continuous_const.rpow (continuous_const.mul continuous_id).neg fun _ => Or.inl two_ne_zero
  have hL : Tendsto (fun i => evK Φ s η (D i) a m) atTop (𝓝 (evK Φ s η d a m)) :=
    (hc.tendsto _).comp hΘ
  -- the right side tends to `[d] a + γ^d m`
  have hγc : Continuous fun x : ℝ => γ ^ x :=
    continuous_const.rpow continuous_id fun _ => Or.inl hγ0.ne'
  have hRc : Continuous fun x : ℝ => evBr γ x * a + γ ^ x * m := by
    unfold evBr
    exact (((continuous_const.sub hγc).div_const _).mul continuous_const).add
      (hγc.mul continuous_const)
  have hR : Tendsto (fun i => evBr γ (D i) * a + γ ^ (D i) * m) atTop
      (𝓝 (evBr γ d * a + γ ^ d * m)) := (hRc.tendsto d).comp hDt
  have heq : (fun i => evK Φ s η (D i) a m) = fun i => evBr γ (D i) * a + γ ^ (D i) * m :=
    funext fun i => U.K_dyadicMul i ⌊d * 2 ^ i⌋₊ a m ha hm
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

/-- **The pair map at every duration**: `Θ_d(z, y) = g([d] 2^(−η z) + γ^d 2^(−η y))`.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 ≤ d`
* `z`, `y`: the values

The result is that equation. -/
theorem FirstTEvUnit.Θ_eq (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 ≤ d) (z y : ℝ) :
    evΘ Φ s d z y =
      evG η (evBr γ d * (2 : ℝ) ^ (-(η * z)) + γ ^ d * (2 : ℝ) ^ (-(η * y))) := by
  have h := U.K_eq hd (a := (2 : ℝ) ^ (-(η * z))) (m := (2 : ℝ) ^ (-(η * y)))
    (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos two_pos _)
  unfold evK at h
  rw [evG_rpow U.hη, evG_rpow U.hη] at h
  rw [← h, evG_rpow U.hη]

end Dyadic

/-! ### The form -/

/-- **the weight of a list per event** `W(ps) = Σ_k γ^(t_k − t_0) [d_k] 2^(−η P_k)`
(`evDiscSum` of the pairs `(2^(−η P_k), d_k)`).

* `γ`, `η`: the discount factor and the rate
* `ps`: the pairs (value, duration)

The result is that real number. -/
noncomputable def evW (γ η : ℝ) (ps : List (ℝ × ℝ)) : ℝ :=
  evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2))

/-- **the certainty equivalent per event** `−ld W(ps) / η`.

* `γ`, `η`: the discount factor and the rate
* `ps`: the pairs (value, duration)

The result is that real number. -/
noncomputable def evCE (γ η : ℝ) (ps : List (ℝ × ℝ)) : ℝ := evG η (evW γ η ps)

/-- **`W` of the empty list is 0.**

* `γ`, `η`: the discount factor and the rate

The result is `evW γ η [] = 0`. -/
theorem evW_nil (γ η : ℝ) : evW γ η [] = 0 := rfl

/-- **`W` one pair at a time**: `W((z, d) :: ps) = [d] 2^(−η z) + γ^d W(ps)`.

* `γ`, `η`: the discount factor and the rate
* `z`, `d`: the first pair
* `ps`: the later pairs

The result is that equation. -/
theorem evW_cons (γ η z d : ℝ) (ps : List (ℝ × ℝ)) :
    evW γ η ((z, d) :: ps) = evBr γ d * (2 : ℝ) ^ (-(η * z)) + γ ^ d * evW γ η ps := rfl

/-- **`W` of a list of a play is positive**, for `γ ∈ (0, 1)`.

* `γ`, `η`: the discount factor and the rate (implicit)
* `hγ0`, `hγ1`: `0 < γ`, `γ < 1`
* `ps`: the list (implicit)
* `h`: `EvValid ps`

The result is `0 < evW γ η ps`. -/
theorem evW_pos {γ η : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {ps : List (ℝ × ℝ)} (h : EvValid ps) :
    0 < evW γ η ps := by
  induction ps with
  | nil => exact absurd rfl h.ne_nil
  | cons p ps ih =>
    obtain ⟨z, d⟩ := p
    rw [evW_cons]
    have hz : 0 < (2 : ℝ) ^ (-(η * z)) := Real.rpow_pos_of_pos two_pos _
    rcases h.cases with ⟨rfl, rfl⟩ | ⟨hd, hps⟩
    · rw [evBr_one hγ1.ne, evW_nil]; simpa using hz
    · have := ih hps
      have := evBr_nonneg hγ0 hγ1 hd
      have := Real.rpow_pos_of_pos hγ0 d
      positivity

/-- **The form on the lists of a play**: `Φ ps = s · evCE γ η ps`, by the cons law and the pair
map at every duration.

* `ps`: a list of pairs of numbers
* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms

The result is `Φ ps = s * evCE γ η ps` for every list `ps` with `EvValid ps`. -/
theorem FirstTEvUnit.form {Φ : List (ℝ × ℝ) → ℝ} {c₀ s γ η : ℝ} (U : FirstTEvUnit Φ c₀ s γ η) :
    ∀ ps, EvValid ps → Φ ps = s * evCE γ η ps := by
  intro ps
  induction ps with
  | nil => intro h; exact absurd rfl h.ne_nil
  | cons p ps ih =>
    intro h
    obtain ⟨z, d⟩ := p
    rcases h.cases with ⟨rfl, rfl⟩ | ⟨hd, hps⟩
    · rw [U.single]
      congr 1
      unfold evCE
      rw [evW_cons, evW_nil, evBr_one U.hγ1.ne, Real.rpow_one, mul_zero, add_zero, one_mul,
        evG_rpow U.hη]
    · rw [U.cons hd hps, ih hps, mul_div_cancel_left₀ _ U.hs.ne', U.Θ_eq hd]
      congr 1
      unfold evCE
      rw [evW_cons, evG_inv U.hη (evW_pos U.hγ0 U.hγ1 hps)]

/-- **The first theorem of the level T per event, the analytic core**: under the hypotheses of
the core and Q1, `Φ ps = s · (−ld W(ps) / η)` on the lists of a play, with `s > 0`,
`γ ∈ (0, 1)` and `η ≠ 0`.

* `Φ`, `c₀`: the function of the lists of pairs and the coefficient (implicit)
* `H`: the hypotheses of the core
* `hQ1`: the named hypothesis Q1 for sequences

The result is the existence of `s`, `γ`, `η` with those bounds and `Φ ps = s * evCE γ η ps`
for every list `ps` with `EvValid ps`. -/
theorem firstTEv_core {Φ : List (ℝ × ℝ) → ℝ} {c₀ : ℝ} (H : FirstTEvHyp Φ c₀)
    (hQ1 : QuasiArithRepSeq) :
    ∃ s γ η : ℝ, 0 < s ∧ 0 < γ ∧ γ < 1 ∧ η ≠ 0 ∧
      ∀ ps, EvValid ps → Φ ps = s * evCE γ η ps := by
  obtain ⟨s, γ, η, hs, hγ0, hγ1, hη, hU⟩ := firstTEv_unit H hQ1
  exact ⟨s, γ, η, hs, hγ0, hγ1, hη, (FirstTEvUnit.mk H hs hγ0 hγ1 hη hU).form⟩

/-- **With (T4a) the rate is positive** (the third form): a last pair `(y, 1)` with `y` large
changes `Φ` by little, which fails for `η < 0`, where `Φ [(0, 1), (y, 1)] ≥ s (y + ld γ / (−η))`.

* `Φ`, `c₀`: the function of the lists of pairs and the coefficient (implicit)
* `H`: the hypotheses of the core
* `hQ1`: the named hypothesis Q1 for sequences
* `hT4`: the reading of (T4a) on the lists of a play

The result is the conclusion of `firstTEv_core` with `0 < η`. -/
theorem firstTEv_core_T4a {Φ : List (ℝ × ℝ) → ℝ} {c₀ : ℝ} (H : FirstTEvHyp Φ c₀)
    (hQ1 : QuasiArithRepSeq)
    (hT4 : ∀ ps, EvValid ps → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ y : ℝ, B < y →
      |Φ (ps ++ [(y, 1)]) - Φ ps| < ε) :
    ∃ s γ η : ℝ, 0 < s ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧
      ∀ ps, EvValid ps → Φ ps = s * evCE γ η ps := by
  obtain ⟨s, γ, η, hs, hγ0, hγ1, hη, hF⟩ := firstTEv_core H hQ1
  refine ⟨s, γ, η, hs, hγ0, hγ1, ?_, hF⟩
  rcases lt_or_gt_of_ne hη with hneg | hpos
  swap
  · exact hpos
  exfalso
  obtain ⟨B, hB⟩ := hT4 [(0, 1)] (evValid_single 0) 1 one_pos
  set L := Real.logb 2 γ / -η
  set y : ℝ := max B 0 + 1 + |L| + 1 / s
  have hy : B < y := by
    have := le_max_left B 0; have := abs_nonneg L; have := one_div_pos.2 hs; linarith
  have h := hB y hy
  have v2 : EvValid [(0, 1), (y, 1)] := evValid_cons zero_le_one (evValid_single _)
  rw [show [(0, 1)] ++ [(y, 1)] = [((0 : ℝ), (1 : ℝ)), (y, 1)] from rfl, hF _ v2, H.zero_single,
    sub_zero] at h
  -- the lower bound on the certainty equivalent
  have hW : evW γ η [(0, 1), (y, 1)] = 1 + γ * (2 : ℝ) ^ (-(η * y)) := by
    rw [evW_cons, evW_cons, evW_nil, evBr_one hγ1.ne, Real.rpow_one]
    simp
  have hp : 0 < γ * (2 : ℝ) ^ (-(η * y)) := mul_pos hγ0 (Real.rpow_pos_of_pos two_pos _)
  have hlog : Real.logb 2 γ + -(η * y) ≤ Real.logb 2 (1 + γ * (2 : ℝ) ^ (-(η * y))) := by
    have e : Real.logb 2 (γ * (2 : ℝ) ^ (-(η * y))) = Real.logb 2 γ + -(η * y) := by
      rw [Real.logb_mul hγ0.ne' (Real.rpow_pos_of_pos two_pos _).ne',
        Real.logb_rpow two_pos (by norm_num)]
    rw [← e]
    exact Real.logb_le_logb_of_le one_lt_two hp (by linarith)
  have hCE : L + y ≤ evCE γ η [(0, 1), (y, 1)] := by
    unfold evCE evG
    rw [hW]
    have e : -Real.logb 2 (1 + γ * (2 : ℝ) ^ (-(η * y))) / η =
        Real.logb 2 (1 + γ * (2 : ℝ) ^ (-(η * y))) / -η := by rw [div_neg, neg_div]
    rw [e, le_div_iff₀ (neg_pos.2 hneg)]
    have : (L + y) * -η = Real.logb 2 γ + -(η * y) := by
      simp only [L]; field_simp; ring
    linarith
  have hLy : 1 / s < L + y := by
    have := neg_abs_le L; have := le_max_right B 0; linarith
  have h1 : 1 < s * evCE γ η [(0, 1), (y, 1)] := by
    have := mul_lt_mul_of_pos_left (hLy.trans_le hCE) hs
    rwa [mul_one_div_cancel hs.ne'] at this
  have := le_abs_self (s * evCE γ η [(0, 1), (y, 1)])
  linarith

end SafeAgents

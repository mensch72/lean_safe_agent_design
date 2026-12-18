import SafeAgents.Power.Axioms.SMFirstTEvBase

/-!
# The first theorem of the level T per event: the pair map and the weight map

The second part of the analytic core of step Y9 (`notes/phase-a-g-semimarkov.md`, Section 6; the
overview is in `SafeAgents/Power/Axioms/SMFirstTEvCore.lean`).

* **The pair map** `Θ_d(z, y) = Φ [(z, d), (y, 1)] / s` (`evΘ`) carries all of `Φ`
  (`FirstTEvUnit.cons`) and is translation-equivariant for every real shift
  (`FirstTEvUnit.Θ_shift`).
* **The weight map** `K_d(a, m)` (`evK`), the pair map in the weights `2^(−η v)`: homogeneous,
  `K_0(a, m) = m`, `K_(d+d') = K_d ∘ K_(d')` and `K_1(a, m) = a + γ m`; and the time weights
  `[d] = (1 − γ^d)/(1 − γ)` (`evBr`).
-/

namespace SafeAgents
open Set Filter Topology

/-! ### The pair map and the weights -/

/-- **The hypotheses of the core with the Round forms on unit durations**: the hypotheses of the
core and the conclusion of `firstTEv_unit` for given `s`, `γ`, `η`.

* `Φ`: the function of the lists of pairs
* `c₀`: the coefficient of the static components
* `s`, `γ`, `η`: the scale, the discount factor and the rate

The result is the proposition that the fields below hold. -/
structure FirstTEvUnit (Φ : List (ℝ × ℝ) → ℝ) (c₀ s γ η : ℝ) : Prop where
  /-- The hypotheses of the core. -/
  hyp : FirstTEvHyp Φ c₀
  /-- `0 < s`. -/
  hs : 0 < s
  /-- `0 < γ`. -/
  hγ0 : 0 < γ
  /-- `γ < 1`. -/
  hγ1 : γ < 1
  /-- `η ≠ 0`. -/
  hη : η ≠ 0
  /-- The Round form on the lists with durations 1. -/
  unit : ∀ xs : List ℝ, xs ≠ [] → Φ (xs.map fun x => (x, 1)) = s * firstTCE γ η xs

/-- **the pair map** `Θ_d(z, y) = Φ [(z, d), (y, 1)] / s`.

* `Φ`: the function of the lists of pairs
* `s`: the scale
* `d`: the duration of the first pair
* `z`: the value of the first pair
* `y`: the value of the last pair

The result is that real number. -/
noncomputable def evΘ (Φ : List (ℝ × ℝ) → ℝ) (s d z y : ℝ) : ℝ := Φ [(z, d), (y, 1)] / s

/-- **the value of a weight**: `g(w) = −ld w / η`, the inverse of `v ↦ 2^(−η v)`.

* `η`: the rate
* `w`: the weight

The result is that real number. -/
noncomputable def evG (η w : ℝ) : ℝ := -Real.logb 2 w / η

/-- **the pair map in the weights** `K_d(a, m) = 2^(−η Θ_d(g a, g m))`.

* `Φ`: the function of the lists of pairs
* `s`: the scale
* `η`: the rate
* `d`: the duration of the first pair
* `a`: the weight of the first value
* `m`: the weight of the last value

The result is that real number. -/
noncomputable def evK (Φ : List (ℝ × ℝ) → ℝ) (s η d a m : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(η * evΘ Φ s d (evG η a) (evG η m)))

/-- **the weight of a duration** `[d] = (1 − γ^d) / (1 − γ)`.

* `γ`: the discount factor
* `d`: the duration

The result is that real number. -/
noncomputable def evBr (γ d : ℝ) : ℝ := (1 - γ ^ d) / (1 - γ)

/-- **`2^(−η g(w)) = w`** for `w > 0`, `η ≠ 0`.

* `η`: the rate (implicit)
* `w`: the weight (implicit)
* `hη`: `η ≠ 0`
* `hw`: `0 < w`

The result is `(2 : ℝ) ^ (-(η * evG η w)) = w`. -/
theorem evG_inv {η w : ℝ} (hη : η ≠ 0) (hw : 0 < w) : (2 : ℝ) ^ (-(η * evG η w)) = w := by
  have : -(η * evG η w) = Real.logb 2 w := by unfold evG; field_simp
  rw [this, Real.rpow_logb two_pos (by norm_num) hw]

/-- **`g(2^(−η x)) = x`** for `η ≠ 0`.

* `η`: the rate (implicit)
* `hη`: `η ≠ 0`
* `x`: the value

The result is `evG η ((2 : ℝ) ^ (-(η * x))) = x`. -/
theorem evG_rpow {η : ℝ} (hη : η ≠ 0) (x : ℝ) : evG η ((2 : ℝ) ^ (-(η * x))) = x := by
  unfold evG
  rw [Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- **`g` of a product is the sum**: `g(l a) = g(a) + g(l)` for `l, a > 0`.

* `η`: the rate (implicit)
* `l`, `a`: the weights (implicit)
* `hl`: `0 < l`
* `ha`: `0 < a`

The result is `evG η (l * a) = evG η a + evG η l`. -/
theorem evG_mul {η l a : ℝ} (hl : 0 < l) (ha : 0 < a) : evG η (l * a) = evG η a + evG η l := by
  unfold evG
  rw [Real.logb_mul hl.ne' ha.ne']
  ring

/-- **The order of the weights `2^(−η u)`**: for `η > 0` it reverses the order of the values,
for `η < 0` it keeps it.

* `η`: the rate (implicit)
* `hη`: `η ≠ 0`
* `u`, `v`: the values

The result is `2^(−η u) < 2^(−η v) ↔ (η < 0 ∧ u < v) ∨ (0 < η ∧ v < u)`. -/
theorem evRpow_lt_iff {η : ℝ} (hη : η ≠ 0) (u v : ℝ) :
    (2 : ℝ) ^ (-(η * u)) < (2 : ℝ) ^ (-(η * v)) ↔ (η < 0 ∧ u < v) ∨ (0 < η ∧ v < u) := by
  rw [Real.rpow_lt_rpow_left_iff one_lt_two]
  rcases lt_or_gt_of_ne hη with h | h
  · constructor
    · intro hl; exact Or.inl ⟨h, by nlinarith⟩
    · rintro (⟨-, hl⟩ | ⟨h', -⟩)
      · nlinarith
      · linarith
  · constructor
    · intro hl; exact Or.inr ⟨h, by nlinarith⟩
    · rintro (⟨h', -⟩ | ⟨-, hl⟩)
      · linarith
      · nlinarith

/-- **The order of the values `g(w)`**: for `η < 0` `g` keeps the order of the weights, for
`η > 0` it reverses it.

* `η`: the rate (implicit)
* `hη`: `η ≠ 0`
* `a`, `a'`: the weights (implicit)
* `ha`: `0 < a`
* `haa`: `a < a'`

The result is `(η < 0 ∧ g a < g a') ∨ (0 < η ∧ g a' < g a)`. -/
theorem evG_lt {η a a' : ℝ} (hη : η ≠ 0) (ha : 0 < a) (haa : a < a') :
    (η < 0 ∧ evG η a < evG η a') ∨ (0 < η ∧ evG η a' < evG η a) := by
  have hl := Real.logb_lt_logb one_lt_two ha haa
  unfold evG
  rcases lt_or_gt_of_ne hη with h | h
  · have e : ∀ x : ℝ, -x / η = x / -η := fun x => by rw [div_neg, neg_div]
    exact Or.inl ⟨h, by rw [e, e]; exact div_lt_div_of_pos_right hl (neg_pos.2 h)⟩
  · exact Or.inr ⟨h, by rw [div_lt_div_iff_of_pos_right h]; linarith⟩

section Pair

variable {Φ : List (ℝ × ℝ) → ℝ} {c₀ s γ η : ℝ}

/-- **The values of one pair**: `Φ [(y, 1)] = s y`.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `y`: the value

The result is `Φ [(y, 1)] = s * y`. -/
theorem FirstTEvUnit.single (U : FirstTEvUnit Φ c₀ s γ η) (y : ℝ) : Φ [(y, 1)] = s * y := by
  simpa [firstTCE_singleton γ U.hη] using U.unit [y] (by simp)

/-- **The cons law**: `Φ ((z, d) :: ps) = s Θ_d(z, Φ ps / s)` for `d ≥ 0` and a list of a play
`ps`, from (T5-w) against the pair `[(Φ ps / s, 1)]` of the same value.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `z`, `d`: the first pair (implicit)
* `ps`: the later pairs (implicit)
* `hd`: `0 ≤ d`
* `hps`: `EvValid ps`

The result is `Φ ((z, d) :: ps) = s * evΘ Φ s d z (Φ ps / s)`. -/
theorem FirstTEvUnit.cons (U : FirstTEvUnit Φ c₀ s γ η) {z d : ℝ} {ps : List (ℝ × ℝ)}
    (hd : 0 ≤ d) (hps : EvValid ps) : Φ ((z, d) :: ps) = s * evΘ Φ s d z (Φ ps / s) := by
  have hs := U.hs
  have hq : Φ [(Φ ps / s, 1)] = Φ ps := by rw [U.single]; field_simp
  have v1 : EvValid ((z, d) :: ps) := evValid_cons hd hps
  have v2 : EvValid [(z, d), (Φ ps / s, 1)] := evValid_cons hd (evValid_single _)
  have h1 := U.hyp.pre ps [(Φ ps / s, 1)] z d hps (evValid_single _) v1 v2
  have h2 := U.hyp.pre [(Φ ps / s, 1)] ps z d (evValid_single _) hps v2 v1
  rw [hq, lt_self_iff_false, false_iff] at h1 h2
  unfold evΘ
  rw [mul_div_cancel₀ _ hs.ne']
  exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

/-- **The pair map under a shift by `c₀ ld j`** (the shift law).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 ≤ d`
* `z`, `y`: the values
* `j`: the number of goals of the static component (implicit)
* `hj`: `1 ≤ j`

The result is `Θ_d(z + c₀ ld j, y + c₀ ld j) = Θ_d(z, y) + c₀ ld j`. -/
theorem FirstTEvUnit.Θ_shift_logb (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 ≤ d) (z y : ℝ)
    {j : ℕ} (hj : 1 ≤ j) :
    evΘ Φ s d (z + c₀ * Real.logb 2 j) (y + c₀ * Real.logb 2 j) =
      evΘ Φ s d z y + c₀ * Real.logb 2 j := by
  have h := U.hyp.shift [(z, d), (y, 1)] j (evValid_cons hd (evValid_single _)) hj
  simp only [List.map_cons, List.map_nil] at h
  unfold evΘ
  rw [h, U.single]
  field_simp [U.hs.ne']

/-- **The pair map is continuous along the diagonal shifts** (the continuity per event).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 ≤ d`
* `z`, `y`: the values
* `ε`: the tolerance (implicit)
* `hε`: `0 < ε`

The result is the existence of `δ > 0` with `|Θ_d(z + t, y + t) − Θ_d(z, y)| < ε` for
`|t| < δ`. -/
theorem FirstTEvUnit.Θ_cont_val (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 ≤ d) (z y : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      |evΘ Φ s d (z + t) (y + t) - evΘ Φ s d z y| < ε := by
  have hs := U.hs
  obtain ⟨δ, hδ, hδ'⟩ := U.hyp.cont [(z, d), (y, 1)] (evValid_cons hd (evValid_single _))
    (ε * s) (mul_pos hε hs)
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have ht' : |z - (z + t)| < δ := by rw [show z - (z + t) = -t by ring, abs_neg]; exact ht
  have ht'' : |y - (y + t)| < δ := by rw [show y - (y + t) = -t by ring, abs_neg]; exact ht
  have h := hδ' [(z + t, d), (y + t, 1)] (evValid_cons hd (evValid_single _))
    (by simp only [List.map_cons, List.map_nil]
        exact List.Forall₂.cons ht' (List.Forall₂.cons ht'' List.Forall₂.nil))
    (by simp only [List.map_cons, List.map_nil]
        exact List.Forall₂.cons (by simpa using hδ) (List.Forall₂.cons (by simpa using hδ)
          List.Forall₂.nil))
  unfold evΘ
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  exact h

/-- **The pair map is translation-equivariant**: the defect `ψ(t) = Θ_d(z + t, y + t) − t` is
periodic under the shifts `c₀ ld j`, so constant on the dense values `c₀ (ld k − ld N)`
(`firstTSC_dense`), and continuous, so constant.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 ≤ d`
* `z`, `y`, `c`: the values and the shift

The result is `Θ_d(z + c, y + c) = Θ_d(z, y) + c`. -/
theorem FirstTEvUnit.Θ_shift (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 ≤ d) (z y c : ℝ) :
    evΘ Φ s d (z + c) (y + c) = evΘ Φ s d z y + c := by
  set ψ : ℝ → ℝ := fun t => evΘ Φ s d (z + t) (y + t) - t with hψ
  have hper : ∀ (t : ℝ) (j : ℕ), 1 ≤ j → ψ (t + c₀ * Real.logb 2 j) = ψ t := by
    intro t j hj
    simp only [hψ]
    rw [← add_assoc, ← add_assoc, U.Θ_shift_logb hd (z + t) (y + t) hj]
    ring
  have hcont : ∀ (t ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t', |t' - t| < δ → |ψ t' - ψ t| < ε := by
    intro t ε hε
    obtain ⟨δ, hδ, h⟩ := U.Θ_cont_val hd (z + t) (y + t) (half_pos hε)
    refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun t' ht' => ?_⟩
    have h1 := h (t' - t) (lt_of_lt_of_le ht' (min_le_left _ _))
    rw [show z + t + (t' - t) = z + t' by ring, show y + t + (t' - t) = y + t' by ring] at h1
    have h2 : |t' - t| < ε / 2 := lt_of_lt_of_le ht' (min_le_right _ _)
    simp only [hψ]
    have e : evΘ Φ s d (z + t') (y + t') - t' - (evΘ Φ s d (z + t) (y + t) - t) =
        (evΘ Φ s d (z + t') (y + t') - evΘ Φ s d (z + t) (y + t)) - (t' - t) := by ring
    rw [e]
    calc _ ≤ |evΘ Φ s d (z + t') (y + t') - evΘ Φ s d (z + t) (y + t)| + |t' - t| :=
          abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hD : ∀ N k : ℕ, 1 ≤ N → 1 ≤ k → ψ (firstTSCe c₀ c₀ N k) = ψ 0 := by
    intro N k hN hk
    unfold firstTSCe
    have h1 := hper (-c₀ * Real.logb 2 N) k hk
    have h2 := hper (-c₀ * Real.logb 2 N) N hN
    rw [h1, ← h2]
    congr 1
    ring
  have hall : ∀ t, ψ t = ψ 0 := by
    intro t
    by_contra hne
    have hε : 0 < |ψ t - ψ 0| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨δ, hδ, h⟩ := hcont t _ hε
    obtain ⟨N, k, -, hN, hk, h1, h2⟩ :=
      firstTSC_dense U.hyp.hc U.hyp.hc 0 (a := t - δ) (b := t + δ) (by linarith)
    have := h _ (by rw [abs_lt]; constructor <;> linarith)
    rw [hD N k hN hk, abs_sub_comm] at this
    exact lt_irrefl _ this
  have := hall c
  simp only [hψ, add_zero, sub_zero] at this
  linarith

/-- **A first pair of duration 0 counts nothing**: `Θ_0(z, y) = y` ((T0-w)).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `z`, `y`: the values

The result is `Θ_0(z, y) = y`. -/
theorem FirstTEvUnit.Θ_zero (U : FirstTEvUnit Φ c₀ s γ η) (z y : ℝ) : evΘ Φ s 0 z y = y := by
  have h := U.hyp.zero [] [(y, 1)] z (evValid_cons le_rfl (evValid_single _)) (evValid_single _)
  simp only [List.nil_append] at h
  unfold evΘ
  rw [h, U.single]
  field_simp [U.hs.ne']

/-- **The pair map of a sum of durations is the composition** (the merge).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`, `d'`: the durations (implicit)
* `hd`: `0 ≤ d`
* `hd'`: `0 ≤ d'`
* `z`, `y`: the values

The result is `Θ_(d+d')(z, y) = Θ_d(z, Θ_(d')(z, y))`. -/
theorem FirstTEvUnit.Θ_merge (U : FirstTEvUnit Φ c₀ s γ η) {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (z y : ℝ) : evΘ Φ s (d + d') z y = evΘ Φ s d z (evΘ Φ s d' z y) := by
  have v' : EvValid [(z, d'), (y, 1)] := evValid_cons hd' (evValid_single _)
  have h := U.hyp.merge [] [(y, 1)] z d d' hd hd' (evValid_cons hd v')
    (evValid_cons (add_nonneg hd hd') (evValid_single _))
  simp only [List.nil_append] at h
  have hc := U.cons (z := z) hd v'
  unfold evΘ at hc ⊢
  rw [← h, hc, mul_div_cancel_left₀ _ U.hs.ne']

/-- **The pair map of a unit duration is the Round map**.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `z`, `y`: the values

The result is `Θ_1(z, y) = firstTCE γ η [z, y]`. -/
theorem FirstTEvUnit.Θ_one (U : FirstTEvUnit Φ c₀ s γ η) (z y : ℝ) :
    evΘ Φ s 1 z y = firstTCE γ η [z, y] := by
  have h := U.unit [z, y] (by simp)
  simp only [List.map_cons, List.map_nil] at h
  unfold evΘ
  rw [h]
  field_simp [U.hs.ne']

/-- **The pair map is strictly increasing in the last value** ((T5-w)).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 ≤ d`
* `z`: the first value
* `y`, `y'`: the last values (implicit)
* `hy`: `y < y'`

The result is `Θ_d(z, y) < Θ_d(z, y')`. -/
theorem FirstTEvUnit.Θ_lt_right (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 ≤ d) (z : ℝ)
    {y y' : ℝ} (hy : y < y') : evΘ Φ s d z y < evΘ Φ s d z y' := by
  have h := (U.hyp.pre [(y, 1)] [(y', 1)] z d (evValid_single _) (evValid_single _)
    (evValid_cons hd (evValid_single _)) (evValid_cons hd (evValid_single _))).1
    (by rw [U.single, U.single]; exact mul_lt_mul_of_pos_left hy U.hs)
  exact div_lt_div_of_pos_right h U.hs

/-- **The pair map is strictly increasing in the first value for a positive duration**
((T2-w)).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 < d`
* `z`, `z'`: the first values (implicit)
* `y`: the last value
* `hz`: `z < z'`

The result is `Θ_d(z, y) < Θ_d(z', y)`. -/
theorem FirstTEvUnit.Θ_lt_left (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 < d) {z z' : ℝ}
    (y : ℝ) (hz : z < z') : evΘ Φ s d z y < evΘ Φ s d z' y := by
  have h := U.hyp.mono [] [(y, 1)] z z' d hd (evValid_cons hd.le (evValid_single _))
    (evValid_cons hd.le (evValid_single _)) hz
  exact div_lt_div_of_pos_right h U.hs

/-- **(T3-w) between `(x, h) (y, h) (z, 1)` and `(u, h + h) (z, 1)`**: the order of
`Θ_h(x, Θ_h(y, z))` against `Θ_(h+h)(u, z)` does not depend on `z`, either way round.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `h`: the half duration (implicit)
* `hh`: `0 ≤ h`
* `x`, `y`, `u`, `z`, `z'`: the values

The result is the conjunction of the two equivalences. -/
theorem FirstTEvUnit.Θ_T3 (U : FirstTEvUnit Φ c₀ s γ η) {h : ℝ} (hh : 0 ≤ h) (x y u z z' : ℝ) :
    (evΘ Φ s h x (evΘ Φ s h y z) < evΘ Φ s (h + h) u z ↔
      evΘ Φ s h x (evΘ Φ s h y z') < evΘ Φ s (h + h) u z') ∧
    (evΘ Φ s (h + h) u z < evΘ Φ s h x (evΘ Φ s h y z) ↔
      evΘ Φ s (h + h) u z' < evΘ Φ s h x (evΘ Φ s h y z')) := by
  have hs := U.hs
  have v3 : ∀ w, EvValid [(x, h), (y, h), (w, 1)] := fun w =>
    evValid_cons hh (evValid_cons hh (evValid_single _))
  have v2 : ∀ w, EvValid [(u, h + h), (w, 1)] := fun w =>
    evValid_cons (add_nonneg hh hh) (evValid_single _)
  have e3 : ∀ w, Φ [(x, h), (y, h), (w, 1)] = s * evΘ Φ s h x (evΘ Φ s h y w) := fun w => by
    rw [U.cons hh (evValid_cons hh (evValid_single _))]
    rfl
  have e2 : ∀ w, Φ [(u, h + h), (w, 1)] = s * evΘ Φ s (h + h) u w := fun w => by
    unfold evΘ; field_simp
  have hsum : ([(x, h), (y, h)].map Prod.snd).sum = ([(u, h + h)].map Prod.snd).sum := by simp
  have i1 := U.hyp.indep [(x, h), (y, h)] [] [(u, h + h)] [] z z' 1 hsum (v3 z) (v2 z) (v3 z')
    (v2 z')
  have i2 := U.hyp.indep [(u, h + h)] [] [(x, h), (y, h)] [] z z' 1 hsum.symm (v2 z) (v3 z)
    (v2 z') (v3 z')
  simp only [List.cons_append, List.nil_append] at i1 i2
  rw [e3, e3, e2, e2, mul_lt_mul_iff_of_pos_left hs, mul_lt_mul_iff_of_pos_left hs] at i1
  rw [e3, e3, e2, e2, mul_lt_mul_iff_of_pos_left hs, mul_lt_mul_iff_of_pos_left hs] at i2
  exact ⟨i1, i2⟩

/-- **The pair map is continuous in the duration** (the continuity per event).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`: the duration (implicit)
* `hd`: `0 ≤ d`
* `z`, `y`: the values
* `ε`: the tolerance (implicit)
* `hε`: `0 < ε`

The result is the existence of `δ > 0` with `|Θ_(d')(z, y) − Θ_d(z, y)| < ε` for every
`d' ≥ 0` with `|d' − d| < δ`. -/
theorem FirstTEvUnit.Θ_cont (U : FirstTEvUnit Φ c₀ s γ η) {d : ℝ} (hd : 0 ≤ d) (z y : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ d' : ℝ, 0 ≤ d' → |d' - d| < δ →
      |evΘ Φ s d' z y - evΘ Φ s d z y| < ε := by
  have hs := U.hs
  obtain ⟨δ, hδ, hδ'⟩ := U.hyp.cont [(z, d), (y, 1)] (evValid_cons hd (evValid_single _))
    (ε * s) (mul_pos hε hs)
  refine ⟨δ, hδ, fun d' hd' hdd => ?_⟩
  have h := hδ' [(z, d'), (y, 1)] (evValid_cons hd' (evValid_single _))
    (by simp only [List.map_cons, List.map_nil]
        exact List.Forall₂.cons (by simpa using hδ)
          (List.Forall₂.cons (by simpa using hδ) List.Forall₂.nil))
    (by simp only [List.map_cons, List.map_nil]
        exact List.Forall₂.cons (by rw [abs_sub_comm]; exact hdd)
          (List.Forall₂.cons (by simpa using hδ) List.Forall₂.nil))
  unfold evΘ
  rw [← sub_div, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
  exact h

end Pair

/-! ### The pair map in the weights -/

section Weights

variable {Φ : List (ℝ × ℝ) → ℝ} {c₀ s γ η : ℝ}

/-- **The weight map is positive.**

* `Φ`, `s`, `η`: the function and the constants (implicit)
* `d`, `a`, `m`: the duration and the weights

The result is `0 < evK Φ s η d a m`. -/
theorem evK_pos (d a m : ℝ) : 0 < evK Φ s η d a m := Real.rpow_pos_of_pos two_pos _

/-- **The weight map is homogeneous of degree 1** (the shift law).

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`, `l`, `a`, `m`: the duration, the factor and the weights (implicit)
* `hd`: `0 ≤ d`
* `hl`, `ha`, `hm`: `0 < l`, `0 < a`, `0 < m`

The result is `K_d(l a, l m) = l K_d(a, m)`. -/
theorem FirstTEvUnit.K_hom (U : FirstTEvUnit Φ c₀ s γ η) {d l a m : ℝ} (hd : 0 ≤ d) (hl : 0 < l)
    (ha : 0 < a) (hm : 0 < m) : evK Φ s η d (l * a) (l * m) = l * evK Φ s η d a m := by
  unfold evK
  rw [evG_mul hl ha, evG_mul hl hm, U.Θ_shift hd, mul_add, neg_add, Real.rpow_add two_pos,
    evG_inv U.hη hl, mul_comm]

/-- **A first pair of duration 0**: `K_0(a, m) = m`.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `a`: the first weight
* `m`: the last weight (implicit)
* `hm`: `0 < m`

The result is `K_0(a, m) = m`. -/
theorem FirstTEvUnit.K_zero (U : FirstTEvUnit Φ c₀ s γ η) (a : ℝ) {m : ℝ} (hm : 0 < m) :
    evK Φ s η 0 a m = m := by
  unfold evK
  rw [U.Θ_zero, evG_inv U.hη hm]

/-- **The merge in the weights**: `K_(d+d')(a, m) = K_d(a, K_(d')(a, m))`.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`, `d'`: the durations (implicit)
* `hd`, `hd'`: `0 ≤ d`, `0 ≤ d'`
* `a`, `m`: the weights

The result is that equation. -/
theorem FirstTEvUnit.K_merge (U : FirstTEvUnit Φ c₀ s γ η) {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (a m : ℝ) : evK Φ s η (d + d') a m = evK Φ s η d a (evK Φ s η d' a m) := by
  unfold evK
  rw [evG_rpow U.hη, U.Θ_merge hd hd']

/-- **A unit duration in the weights**: `K_1(a, m) = a + γ m`.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `a`, `m`: the weights (implicit)
* `ha`, `hm`: `0 < a`, `0 < m`

The result is `K_1(a, m) = a + γ m`. -/
theorem FirstTEvUnit.K_one (U : FirstTEvUnit Φ c₀ s γ η) {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    evK Φ s η 1 a m = a + γ * m := by
  have hW : firstTW γ η [evG η a, evG η m] = a + γ * m := by
    rw [firstTW_cons, firstTW_singleton, evG_inv U.hη ha, evG_inv U.hη hm]
  unfold evK
  rw [U.Θ_one, firstTCE, hW]
  exact evG_inv U.hη (by have := U.hγ0; positivity)

/-- **The weight map is strictly increasing in the last weight.**

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`, `a`, `m`, `m'`: the duration and the weights (implicit)
* `hd`: `0 ≤ d`
* `hm`: `0 < m`
* `hmm`: `m < m'`

The result is `K_d(a, m) < K_d(a, m')`. -/
theorem FirstTEvUnit.K_lt_right (U : FirstTEvUnit Φ c₀ s γ η) {d a m m' : ℝ} (hd : 0 ≤ d)
    (hm : 0 < m) (hmm : m < m') : evK Φ s η d a m < evK Φ s η d a m' := by
  unfold evK
  rw [evRpow_lt_iff U.hη]
  rcases evG_lt U.hη hm hmm with ⟨h, hg⟩ | ⟨h, hg⟩
  · exact Or.inl ⟨h, U.Θ_lt_right hd _ hg⟩
  · exact Or.inr ⟨h, U.Θ_lt_right hd _ hg⟩

/-- **The weight map is strictly increasing in the first weight for a positive duration.**

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `d`, `a`, `a'`, `m`: the duration and the weights (implicit)
* `hd`: `0 < d`
* `ha`: `0 < a`
* `haa`: `a < a'`

The result is `K_d(a, m) < K_d(a', m)`. -/
theorem FirstTEvUnit.K_lt_left (U : FirstTEvUnit Φ c₀ s γ η) {d a a' m : ℝ} (hd : 0 < d)
    (ha : 0 < a) (haa : a < a') : evK Φ s η d a m < evK Φ s η d a' m := by
  unfold evK
  rw [evRpow_lt_iff U.hη]
  rcases evG_lt U.hη ha haa with ⟨h, hg⟩ | ⟨h, hg⟩
  · exact Or.inl ⟨h, U.Θ_lt_left hd _ hg⟩
  · exact Or.inr ⟨h, U.Θ_lt_left hd _ hg⟩

/-- **(T3-w) in the weights**: the order of `K_h(a, K_h(b, m))` against `K_(h+h)(c, m)` does not
depend on `m`.

* `Φ`, `c₀`, `s`, `γ`, `η`: the function and the constants (implicit)
* `U`: the hypotheses with the unit forms
* `h`: the half duration (implicit)
* `hh`: `0 ≤ h`
* `a`, `b`, `c`, `m`, `m'`: the weights
* `hlt`: `K_h(a, K_h(b, m)) < K_(h+h)(c, m)`

The result is `K_h(a, K_h(b, m')) < K_(h+h)(c, m')`. -/
theorem FirstTEvUnit.K_T3 (U : FirstTEvUnit Φ c₀ s γ η) {h : ℝ} (hh : 0 ≤ h) (a b c m m' : ℝ)
    (hlt : evK Φ s η h a (evK Φ s η h b m) < evK Φ s η (h + h) c m) :
    evK Φ s η h a (evK Φ s η h b m') < evK Φ s η (h + h) c m' := by
  unfold evK at hlt ⊢
  rw [evG_rpow U.hη] at hlt ⊢
  rw [evRpow_lt_iff U.hη] at hlt ⊢
  have T := U.Θ_T3 hh (evG η a) (evG η b) (evG η c) (evG η m) (evG η m')
  rcases hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, T.1.1 h2⟩
  · exact Or.inr ⟨h1, T.2.1 h2⟩

end Weights

/-! ### The weight map of every duration -/

/-- **The weight of a positive duration is positive**: `[d] > 0` for `d > 0`, `γ ∈ (0, 1)`.

* `γ`, `d`: the discount factor and the duration (implicit)
* `hγ0`, `hγ1`: `0 < γ`, `γ < 1`
* `hd`: `0 < d`

The result is `0 < evBr γ d`. -/
theorem evBr_pos {γ d : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hd : 0 < d) : 0 < evBr γ d :=
  div_pos (sub_pos.2 (Real.rpow_lt_one hγ0.le hγ1 hd)) (sub_pos.2 hγ1)

/-- **The weight of a duration that is not negative is not negative.**

* `γ`, `d`: the discount factor and the duration (implicit)
* `hγ0`, `hγ1`: `0 < γ`, `γ < 1`
* `hd`: `0 ≤ d`

The result is `0 ≤ evBr γ d`. -/
theorem evBr_nonneg {γ d : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hd : 0 ≤ d) : 0 ≤ evBr γ d :=
  div_nonneg (sub_nonneg.2 (Real.rpow_le_one hγ0.le hγ1.le hd)) (sub_pos.2 hγ1).le

/-- **The weight of a unit duration is 1.**

* `γ`: the discount factor (implicit)
* `hγ`: `γ ≠ 1`

The result is `evBr γ 1 = 1`. -/
theorem evBr_one {γ : ℝ} (hγ : γ ≠ 1) : evBr γ 1 = 1 := by
  unfold evBr
  rw [Real.rpow_one, div_self (sub_ne_zero.2 (Ne.symm hγ))]

/-- **The weights of durations add with the discount**: `[d + d'] = [d] + γ^d [d']`.

* `γ`: the discount factor (implicit)
* `hγ0`: `0 < γ`
* `hγ1`: `γ ≠ 1`
* `d`, `d'`: the durations

The result is that equation. -/
theorem evBr_add {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1) (d d' : ℝ) :
    evBr γ (d + d') = evBr γ d + γ ^ d * evBr γ d' := by
  have h : (1 : ℝ) - γ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ1)
  unfold evBr
  rw [Real.rpow_add hγ0]
  field_simp
  ring

end SafeAgents

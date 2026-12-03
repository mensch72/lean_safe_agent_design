import Responsibility.Results.PastWeighted

/-!
# The fuzzy maximum: thresholds, Choquet integral, possibilistic conditioning (R5, R18)

`paper_v2/CLAIMS.md` §11.  `fuzzyMax_eq_integral` (`Results/PastWeighted.lean`) gives the
fuzzy maximum of (membership, value) pairs as `∫₀¹ max {δ : m ≥ t} dt`.  Here the three
readings of `sec_related_short.tex` and `appendix_related.tex`:

* **threshold rules averaged** (`fuzzyMax_eq_avg_threshold`): with likelihoods `Z_i ≥ 0`,
  `Z* = max Z_i > 0` and memberships `m_i = Z_i / Z*`, the fuzzy maximum is the average over
  `α ∈ [0, 1]` of the maximum of `δ` over the pairs kept by the `α`-maximum-likelihood rule
  `Z_i ≥ α Z*`;
* **Choquet integral** (`fuzzyMax_eq_choquet`): for values `δ_i ∈ [0, M]` it is
  `∫₀ᴹ Π({δ ≥ s}) ds`, the Choquet integral of `δ` with respect to the possibility measure
  `Π(A) = max_{i ∈ A} m_i` (`chStep`);
* **possibilistic conditioning** (`possCond_vacuous`): the product-based conditioning of a
  possibility distribution `π` on evidence of likelihood `Z`, `π(i) Z_i / max_j π(j) Z_j`, of the
  vacuous `π ≡ 1` is the membership `Z_i / Z*`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open MeasureTheory Set

section fuzzy

/-! ### Threshold rules -/

/-- the largest likelihood -/
def zMax (Z : List K) : K := Z.foldr max 0

/-- **the fuzzy maximum is the average over `α` of the `α`-maximum-likelihood rule** -/
theorem fuzzyMax_eq_avg_threshold (L : List (ℚ × ℚ)) (zs : ℚ) (hz : 0 < zs)
    (hZ : ∀ x ∈ L, 0 ≤ x.1 ∧ x.1 ≤ zs) (hd : ∀ x ∈ L, 0 ≤ x.2) :
    (fuzzyMax (L.map fun x => (x.1 / zs, x.2)) : ℝ) =
      ∫ α in (0 : ℝ)..1, L.foldr (fun x g => max (if α * (zs : ℝ) ≤ (x.1 : ℝ) then (x.2 : ℝ) else 0) g) 0 := by
  rw [fuzzyMax_eq_integral]
  · congr 1
    funext α
    induction L with
    | nil => rfl
    | cons x L ih =>
      simp only [List.map_cons, fzStep_cons, List.foldr_cons]
      rw [ih (fun y hy => hZ y (List.mem_cons_of_mem _ hy)) (fun y hy => hd y (List.mem_cons_of_mem _ hy))]
      congr 2
      have hzr : (0 : ℝ) < zs := by exact_mod_cast hz
      have : (α ≤ ((x.1 / zs : ℚ) : ℝ)) ↔ (α * (zs : ℝ) ≤ (x.1 : ℝ)) := by
        push_cast
        rw [le_div_iff₀ hzr]
      simp only [this]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h0, h1⟩ := hZ x hx
    exact ⟨div_nonneg h0 hz.le, (div_le_one hz).2 h1⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hd x hx

/-! ### The Choquet integral with respect to the possibility measure -/

/-- the possibility of the level set `{δ ≥ s}`: `max {m : (m, δ) ∈ l, s ≤ δ}` (`0` if empty) -/
noncomputable def chStep (l : List (ℚ × ℚ)) (s : ℝ) : ℝ :=
  l.foldr (fun x g => max (if s ≤ (x.2 : ℝ) then (x.1 : ℝ) else 0) g) 0

theorem chStep_cons (x : ℚ × ℚ) (l : List (ℚ × ℚ)) (s : ℝ) :
    chStep (x :: l) s = max (if s ≤ (x.2 : ℝ) then (x.1 : ℝ) else 0) (chStep l s) := rfl

theorem chStep_nonneg (l : List (ℚ × ℚ)) (s : ℝ) : 0 ≤ chStep l s := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => rw [chStep_cons]; exact ih.trans (le_max_right _ _)

theorem chStep_perm {l l' : List (ℚ × ℚ)} (h : l.Perm l') : chStep l = chStep l' := by
  funext t
  induction h with
  | nil => rfl
  | cons x _ ih => rw [chStep_cons, chStep_cons, ih]
  | swap x y l =>
    rw [chStep_cons, chStep_cons, chStep_cons, chStep_cons, ← max_assoc, ← max_assoc, max_comm
      (if t ≤ (y.2 : ℝ) then (y.1 : ℝ) else 0)]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem chStep_antitone (l : List (ℚ × ℚ)) (hm : ∀ x ∈ l, 0 ≤ x.1) : Antitone (chStep l) := by
  induction l with
  | nil => exact fun _ _ _ => le_rfl
  | cons x l ih =>
    intro s t hst
    rw [chStep_cons, chStep_cons]
    refine max_le_max ?_ (ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)) hst)
    have hx : (0 : ℝ) ≤ x.1 := by exact_mod_cast hm x List.mem_cons_self
    by_cases ht : t ≤ (x.2 : ℝ)
    · rw [ite_eq_left ht, ite_eq_left (hst.trans ht)]
    · rw [ite_eq_right ht]; split_ifs <;> simp [hx]

/-- above the largest value, nothing is left -/
theorem chStep_eq_zero (l : List (ℚ × ℚ)) (s : ℝ) (h : (sndMax l : ℝ) < s) : chStep l s = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hx : (x.2 : ℝ) ≤ sndMax (x :: l) := by
      show (x.2 : ℝ) ≤ ((max x.2 (sndMax l) : ℚ) : ℝ)
      exact_mod_cast le_max_left _ _
    have hl : (sndMax l : ℝ) ≤ sndMax (x :: l) := by
      show (sndMax l : ℝ) ≤ ((max x.2 (sndMax l) : ℚ) : ℝ)
      exact_mod_cast le_max_right _ _
    rw [chStep_cons, ih (hl.trans_lt h), ite_eq_right (by linarith)]
    simp

/-- for `0 < s ≤ sndMax l`, some pair has `s ≤ δ`, so the possibility is at least its
membership -/
theorem chStep_ge_of_le (l : List (ℚ × ℚ)) (c : ℚ) (hc : ∀ y ∈ l, c ≤ y.1) (s : ℝ) (hs : 0 < s)
    (h : s ≤ (sndMax l : ℝ)) : (c : ℝ) ≤ chStep l s := by
  induction l with
  | nil => simp [sndMax] at h; linarith
  | cons x l ih =>
    rw [chStep_cons]
    by_cases hx : s ≤ (x.2 : ℝ)
    · rw [ite_eq_left hx]
      exact le_max_of_le_left (by exact_mod_cast hc x List.mem_cons_self)
    · have h' : s ≤ (sndMax l : ℝ) := by
        have : (sndMax (x :: l) : ℝ) = max (x.2 : ℝ) (sndMax l) := by
          show ((max x.2 (sndMax l) : ℚ) : ℝ) = _
          push_cast; rfl
        rw [this] at h
        rcases le_max_iff.1 h with h1 | h1
        · exact absurd h1 hx
        · exact h1
      exact le_max_of_le_right (ih (fun y hy => hc y (List.mem_cons_of_mem _ hy)) h')

/-- adding a pair of least membership adds its membership on `(sndMax l, δ]` -/
theorem chStep_cons_of_le (x : ℚ × ℚ) (l : List (ℚ × ℚ)) (hx : ∀ y ∈ l, x.1 ≤ y.1)
    (hx0 : 0 ≤ x.1) (s : ℝ) (hs : 0 < s) :
    chStep (x :: l) s = chStep l s +
      (if (sndMax l : ℝ) < s ∧ s ≤ (x.2 : ℝ) then (x.1 : ℝ) else 0) := by
  rw [chStep_cons]
  by_cases h1 : (sndMax l : ℝ) < s
  · rw [chStep_eq_zero l s h1, zero_add]
    by_cases h2 : s ≤ (x.2 : ℝ)
    · have hc : (sndMax l : ℝ) < s ∧ s ≤ (x.2 : ℝ) := ⟨h1, h2⟩
      simp only [h2, hc, ite_true]
      exact max_eq_left (by exact_mod_cast hx0)
    · have hc : ¬ ((sndMax l : ℝ) < s ∧ s ≤ (x.2 : ℝ)) := fun h => h2 h.2
      simp only [h2, and_false, ite_false, max_self]
  · have hc : ¬ ((sndMax l : ℝ) < s ∧ s ≤ (x.2 : ℝ)) := fun h => h1 h.1
    simp only [hc, ite_false, add_zero]
    have hge := chStep_ge_of_le l x.1 hx s hs (not_lt.1 h1)
    refine max_eq_right ?_
    split_ifs
    · exact hge
    · exact chStep_nonneg l s

theorem step2_intervalIntegrable (a b c : ℝ) (M : ℝ) :
    IntervalIntegrable (fun s : ℝ => if a < s ∧ s ≤ b then c else 0) volume 0 M := by
  have e : (fun s : ℝ => if a < s ∧ s ≤ b then c else 0) = indicator (Ioc a b) (fun _ => c) := by
    funext s
    simp only [indicator, mem_Ioc]
  rw [e]
  refine (intervalIntegrable_const (c := |c|)).mono_fun'
    ((measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun s => ?_)
  simp only [indicator, Real.norm_eq_abs]
  split_ifs <;> simp

theorem integral_step2 (a b c M : ℝ) (ha : 0 ≤ a) (hb : b ≤ M) :
    ∫ s in (0 : ℝ)..M, (if a < s ∧ s ≤ b then c else 0) = max 0 (b - a) * c := by
  have e : (fun s : ℝ => if a < s ∧ s ≤ b then c else 0) = indicator (Ioc a b) (fun _ => c) := by
    funext s
    simp only [indicator, mem_Ioc]
  rw [e]
  rcases le_total b a with hab | hab
  · rw [Ioc_eq_empty (not_lt.2 hab), indicator_empty, intervalIntegral.integral_zero,
      max_eq_left (by linarith), zero_mul]
  · have hM : 0 ≤ M := by linarith
    rw [intervalIntegral.integral_of_le hM, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc, max_eq_left ha, min_eq_left hb,
      setIntegral_const, Real.volume_real_Ioc_of_le hab, smul_eq_mul, max_eq_right (by linarith)]

/-- the Choquet integral of a sorted list -/
theorem fzFold_eq_choquet (M : ℝ) : ∀ l : List (ℚ × ℚ), l.Pairwise fstLe →
    (∀ x ∈ l, 0 ≤ x.1) → (∀ x ∈ l, 0 ≤ x.2 ∧ (x.2 : ℝ) ≤ M) →
    (fzFold l : ℝ) = ∫ s in (0 : ℝ)..M, chStep l s
  | [], _, _, _ => by simp [fzFold, chStep]
  | x :: l, hs, hm, hd => by
    have hs' := List.pairwise_cons.1 hs
    have ih := fzFold_eq_choquet M l hs'.2 (fun y hy => hm y (List.mem_cons_of_mem _ hy))
      (fun y hy => hd y (List.mem_cons_of_mem _ hy))
    have hM : 0 ≤ M := le_trans (by exact_mod_cast (hd x List.mem_cons_self).1) (hd x List.mem_cons_self).2
    have e : ∀ s ∈ Ioc (0 : ℝ) M, chStep (x :: l) s = chStep l s +
        (if (sndMax l : ℝ) < s ∧ s ≤ (x.2 : ℝ) then (x.1 : ℝ) else 0) :=
      fun s hs => chStep_cons_of_le x l hs'.1 (hm x List.mem_cons_self) s hs.1
    rw [intervalIntegral.integral_congr_ae (g := fun s => chStep l s +
        (if (sndMax l : ℝ) < s ∧ s ≤ (x.2 : ℝ) then (x.1 : ℝ) else 0))
      (Filter.Eventually.of_forall fun s hs => e s (by rwa [uIoc_of_le hM] at hs))]
    rw [intervalIntegral.integral_add
      ((chStep_antitone l fun y hy => hm y (List.mem_cons_of_mem _ hy)).intervalIntegrable)
      (step2_intervalIntegrable _ _ _ _), ← ih,
      integral_step2 _ _ _ _ (by exact_mod_cast sndMax_nonneg l) (hd x List.mem_cons_self).2]
    simp only [fzFold]
    push_cast
    rw [show max (0 : ℝ) (x.2 - sndMax l) = ((max 0 (x.2 - sndMax l) : ℚ) : ℝ) by push_cast; rfl]
    push_cast
    ring

/-- **the fuzzy maximum is the Choquet integral** `∫₀ᴹ Π({δ ≥ s}) ds` with respect to the
possibility measure of the memberships -/
theorem fuzzyMax_eq_choquet (l : List (ℚ × ℚ)) (M : ℝ) (hm : ∀ x ∈ l, 0 ≤ x.1)
    (hd : ∀ x ∈ l, 0 ≤ x.2 ∧ (x.2 : ℝ) ≤ M) :
    (fuzzyMax l : ℝ) = ∫ s in (0 : ℝ)..M, chStep l s := by
  unfold fuzzyMax
  rw [fzFold_eq_choquet M _ (List.pairwise_insertionSort fstLe l)
    (fun x hx => hm x ((List.mem_insertionSort fstLe).1 hx))
    (fun x hx => hd x ((List.mem_insertionSort fstLe).1 hx)),
    chStep_perm (List.perm_insertionSort fstLe l)]

/-- the two layer-cake forms agree: `∫₀¹ max{δ : m ≥ t} dt = ∫₀ᴹ max{m : δ ≥ s} ds` -/
theorem threshold_eq_choquet (l : List (ℚ × ℚ)) (M : ℝ) (hm : ∀ x ∈ l, 0 ≤ x.1 ∧ x.1 ≤ 1)
    (hd : ∀ x ∈ l, 0 ≤ x.2 ∧ (x.2 : ℝ) ≤ M) :
    ∫ t in (0 : ℝ)..1, fzStep l t = ∫ s in (0 : ℝ)..M, chStep l s := by
  rw [← fuzzyMax_eq_integral l hm (fun x hx => (hd x hx).1),
    fuzzyMax_eq_choquet l M (fun x hx => (hm x hx).1) hd]

/-! ### Possibilistic conditioning -/

/-- product-based conditioning of a possibility distribution `π` on evidence with likelihoods
`Z`: `π(i) Z(i) / max_j π(j) Z(j)` -/
def possCond {ι : Type} (L : List ι) (π Z : ι → K) (i : ι) : K :=
  π i * Z i / zMax (L.map fun j => π j * Z j)

/-- **the vacuous possibility conditioned on reaching the set gives the memberships**
`Z_i / Z*` -/
theorem possCond_vacuous {ι : Type} (L : List ι) (Z : ι → K) (i : ι) :
    possCond L (fun _ => 1) Z i = Z i / zMax (L.map Z) := by
  simp [possCond]

end fuzzy

end Responsibility

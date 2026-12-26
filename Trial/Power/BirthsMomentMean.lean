import Trial.Power.BirthsMomentVerdicts

/-!
# Trial: births and deaths at one moment, the verdicts for the mean

`vMean` is aggregate power per human, `−(1/ξ) log₂ (∑_h ω_h 2^(−ξ I_h) / ∑_h ω_h)`. It compares two
populations by their powerlessness per human (`mean_le_iff`), so only the shares of the powers
count, not how many humans live.

* **`mean_verdicts`**: its column in the table of `BirthsMomentVerdicts.lean`. It fails existence
  independence: one human with 1 bit and two humans with 1 bit count the same; with one more human
  at 0 bits in both, the larger group counts more. It fails mere addition: newborn humans with
  less power than the others lower the mean.
* `mean_emptyNotBest_iff`: the formula gives no value where nobody lives.
* `mean_aggAxioms`: of the axioms (P1) to (P5) it breaks (P2), separability, alone.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

variable {ξ : ℝ}

/-- a population with somebody alive has a positive number of humans.

* `m`: the population (implicit)
* `h`: it is a profile

The result is `0 < size m`. -/
theorem size_pos {m : Population ℝ} (h : IsProfile m) : 0 < size m := by
  obtain ⟨⟨ω, x⟩, hq⟩ := Multiset.exists_mem_of_ne_zero h.ne_zero
  obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hq
  rw [size_cons]
  exact add_pos_of_pos_of_nonneg (h.weight_pos _ hq)
    (size_nonneg fun r hr => h.weight_pos r (Multiset.mem_cons_of_mem hr))

/-- the mean is the level of powerlessness per human.

* `ξ`, `N`: the exponent and the number of all humans
* `m`: the population (implicit)
* `h`: it is a profile

The result is that equation. -/
theorem mean_eq (ξ N : ℝ) {m : Population ℝ} (h : IsProfile m) :
    vMean ξ N m = levelL ξ (aggLow ξ m / size m) := by
  show levelL ξ (aggLow ξ m) + 1 / ξ * Real.logb 2 (size m) = _
  rw [levelL, levelL, Real.logb_div (aggLow_pos ξ h.ne_zero h.weight_pos).ne' (size_pos h).ne']
  ring

/-- **How the mean compares**: by powerlessness per human, less being more.

* `ξ`: how strongly the least powerful count (implicit)
* `hξ`: the exponent is positive
* `N`: the number of all humans
* `m`, `m'`: two populations (implicit)
* `h`, `h'`: they are profiles

The result is the equivalence, without fractions. -/
theorem mean_le_iff (hξ : 0 < ξ) (N : ℝ) {m m' : Population ℝ} (h : IsProfile m)
    (h' : IsProfile m') :
    vMean ξ N m ≤ vMean ξ N m' ↔ aggLow ξ m' * size m ≤ aggLow ξ m * size m' := by
  rw [mean_eq ξ N h, mean_eq ξ N h',
    levelL_le_iff hξ (div_pos (aggLow_pos ξ h.ne_zero h.weight_pos) (size_pos h))
      (div_pos (aggLow_pos ξ h'.ne_zero h'.weight_pos) (size_pos h')),
    div_le_div_iff₀ (size_pos h') (size_pos h)]

/-- the mean of equals is their power, however many they are.

* `ξ`: how strongly the least powerful count (implicit)
* `hξ`: the exponent is positive
* `N`, `x`: the number of all humans, and the power
* `ω`: the number of the living (implicit)
* `hω`: it is positive
* `hx`: the power is at least 0

The result is `vMean ξ N {(ω, x)} = x`. -/
theorem mean_one (hξ : 0 < ξ) (N : ℝ) {ω x : ℝ} (hω : 0 < ω) (hx : 0 ≤ x) :
    vMean ξ N {(ω, x)} = x := by
  rw [mean_eq ξ N (isProfile_singleton hω hx), aggLow_singleton, size_one]
  show levelL ξ (ω * lowOf ξ x / ω) = x
  rw [mul_div_cancel_left₀ _ hω.ne', levelL_lowOf hξ.ne']

/-- **The mean breaks separability**: one human and two humans with 1 bit count the same, but with a
human at 0 bits in both groups the larger group counts more.

* `ξ`: how strongly the least powerful count (implicit)
* `hξ`: the exponent is positive
* `N`: the number of all humans

The result is that comparison of the four values. -/
theorem mean_not_sep (hξ : 0 < ξ) (N : ℝ) : vMean ξ N {(2, 1)} ≤ vMean ξ N {(1, 1)} ∧
    vMean ξ N ((1, 0) ::ₘ {(1, 1)}) < vMean ξ N ((1, 0) ::ₘ {(2, 1)}) := by
  have p : ∀ ω : ℝ, 0 < ω → IsProfile ((1, 0) ::ₘ {(ω, 1)}) := fun ω hω =>
    IsProfile.cons (q := (1, 0)) one_pos le_rfl (isProfile_singleton hω zero_le_one)
  refine ⟨by rw [mean_one hξ N two_pos zero_le_one, mean_one hξ N one_pos zero_le_one], ?_⟩
  rw [← not_le, mean_le_iff hξ N (p 2 two_pos) (p 1 one_pos), not_le, size_cons, size_cons,
    size_one, size_one, aggLow_cons, aggLow_cons, aggLow_singleton, aggLow_singleton]
  have h1 := (lowOf_lt_iff hξ).2 one_pos
  rw [lowOf_zero] at h1
  show (1 * lowOf ξ 0 + 2 * lowOf ξ 1) * (1 + 1) < (1 * lowOf ξ 0 + 1 * lowOf ξ 1) * (1 + 2)
  rw [lowOf_zero]
  linarith

/-- (P3) for the mean.

* `ξ`: how strongly the least powerful count (implicit)
* `hξ`: the exponent is positive
* `N`: the number of all humans

The result is `AxiomRatio (vMean ξ N)`. -/
theorem mean_ratio (hξ : 0 < ξ) (N : ℝ) : AxiomRatio (vMean ξ N) := fun t m ht hm => by
  show aggOf ξ (raise t m) + 1 / ξ * Real.logb 2 (size (raise t m)) =
    aggOf ξ m + 1 / ξ * Real.logb 2 (size m) + t
  rw [aggOf_ratio hξ.ne' t m ht hm, size_raise]
  ring

/-- **The table of the mean.** For the empty population see `mean_emptyNotBest_iff`.

* `ξ`: how strongly the least powerful count (implicit)
* `hξ`: the exponent is positive

The result is the conjunction of the verdicts, in the order of the table. -/
theorem mean_verdicts (hξ : 0 < ξ) :
    AxiomMorePower (vMean ξ) ∧ AxiomCommonShift (vMean ξ) ∧ ¬ AxiomExistence (vMean ξ) ∧
    ¬ AxiomLevel (vMean ξ) ∧ ¬ AxiomAddition (vMean ξ) ∧
    (∀ b, 0 ≤ b → AxiomNoRepugnant b (vMean ξ)) ∧
    (∀ b, 0 < b → ¬ AxiomNoSadistic b (vMean ξ)) ∧ ¬ AxiomNeutralBirths (vMean ξ) ∧
    ¬ AxiomNoGainDeath (vMean ξ) ∧ ¬ AxiomNoGainReplace (vMean ξ) := by
  have h1 : AxiomMorePower (vMean ξ) := fun N ω x y m hxy hF => by
    have hω : 0 < ω := (Multiset.forall_mem_cons.1 hF.profile.weight_pos).1
    have hx : 0 ≤ x := (Multiset.forall_mem_cons.1 hF.profile.power_nonneg).1
    have hG := hF.replace hω le_rfl (hx.trans hxy.le)
    have hS := size_pos hF.profile
    rw [← not_le, mean_le_iff hξ N hG.profile hF.profile, not_le, aggLow_cons, aggLow_cons]
    rw [size_cons] at hS ⊢
    rw [size_cons]
    refine mul_lt_mul_of_pos_right (add_lt_add_left ?_ _) hS
    exact mul_lt_mul_of_pos_left ((lowOf_lt_iff hξ).2 hxy) hω
  have h2 : AxiomCommonShift (vMean ξ) := commonShift_of_ratio fun N t m ht hm =>
    mean_ratio hξ N t m ht hm.profile
  have h3 : ¬ AxiomAddition (vMean ξ) := by
    rintro ⟨c, hc⟩
    have hx : 0 ≤ max c 0 := le_max_right _ _
    have hF : Fits 2 ((1, max c 0) ::ₘ {(1, max c 0 + 1)}) := fits_two hx (by linarith)
    have hne : ({(1, max c 0 + 1)} : Population ℝ) ≠ 0 := Multiset.singleton_ne_zero _
    have h := (mean_le_iff hξ 2 (hF.tail hne).profile hF.profile).1
      (hc 2 1 _ _ (le_max_left _ _) hne hF)
    rw [aggLow_cons, aggLow_singleton, size_cons, size_one] at h
    have h4 := (lowOf_lt_iff hξ).2 (lt_add_one (max c 0))
    dsimp only at h
    linarith
  refine ⟨h1, h2, fun H => ?_, not_level h1 h2, h3, fun b hb H => ?_, fun b hb H => ?_,
    not_neutralBirths h1, fun H => h3 H.addition, not_noGainReplace h1⟩
  · have f : ∀ ω : ℝ, 0 < ω → ω ≤ 2 → Fits 3 ({(ω, 1)} + {(1, 0)}) := fun ω h0 h4 => by
      rw [Multiset.singleton_add]
      exact fits_cons h0 zero_le_one (isProfile_singleton one_pos le_rfl)
        (by rw [size_one]; linarith)
    have h := (H 3 {(2, 1)} {(1, 1)} {(1, 0)} (Multiset.singleton_ne_zero _)
      (Multiset.singleton_ne_zero _) (f 2 two_pos le_rfl) (f 1 one_pos one_le_two)).2
      (mean_not_sep hξ 3).1
    rw [add_comm, add_comm ({(1, 1)} : Population ℝ), Multiset.singleton_add,
      Multiset.singleton_add] at h
    exact absurd h (not_le.2 (mean_not_sep hξ 3).2)
  · obtain ⟨K, N, h5, h6, h7⟩ := H 1 (b + 2) (b + 1) one_pos (by linarith) (by linarith)
    rw [mean_one hξ N one_pos (by linarith), mean_one hξ N (one_pos.trans_le h5) (by linarith)]
      at h7
    linarith
  · have hpq := (lowOf_lt_iff hξ).2 (show b + 1 < b + 2 by linarith)
    have hq1 := (lowOf_lt_iff hξ).2 (show 0 < b + 1 by linarith)
    rw [lowOf_zero] at hq1
    have hp := lowOf_pos ξ (b + 2)
    set p := lowOf ξ (b + 2) with hp'
    set q := lowOf ξ (b + 1) with hq'
    have f : ∀ ω x : ℝ, 0 < ω → ω ≤ 1 → 0 ≤ x → Fits 2 (({(1, b + 2)} : Population ℝ) + {(ω, x)}) :=
      fun ω x h0 h4 hx => by
        rw [Multiset.singleton_add]
        exact fits_cons one_pos (by linarith) (isProfile_singleton h0 hx)
          (by rw [size_one]; linarith)
    have hα : 0 < (q - p) / 4 := by linarith
    have fa := f ((q - p) / 4) 0 hα (by linarith) le_rfl
    have fd := f 1 (b + 1) one_pos le_rfl (by linarith)
    have h := (mean_le_iff hξ 2 fa.profile fd.profile).1 (H 2 _ _ _ (Multiset.singleton_ne_zero _)
      (Multiset.singleton_ne_zero _) (Multiset.singleton_ne_zero _) fa fd
      (fun r hr => by rw [Multiset.mem_singleton.1 hr]; exact hb)
      fun r hr => by rw [Multiset.mem_singleton.1 hr]; exact lt_add_one b)
    rw [Multiset.singleton_add, Multiset.singleton_add, aggLow_cons, aggLow_cons,
      aggLow_singleton, aggLow_singleton, size_cons, size_cons, size_one, size_one] at h
    dsimp only at h
    rw [lowOf_zero, ← hp', ← hq'] at h
    nlinarith [mul_pos hα hp, mul_pos hα (hp.trans hpq)]

/-- **The mean and the empty population**: the axiom holds exactly if no `⊤` is given to the empty
population. The formula of the mean gives no value there: equals with the power `x` have the mean
`x`, however few they are (`mean_one`).

* `ξ`: how strongly the least powerful count (implicit)
* `hξ`: the exponent is positive
* `e`: the value given to the empty population, for each number of all humans

The result is the equivalence. -/
theorem mean_emptyNotBest_iff (hξ : 0 < ξ) (e : ℝ → WithTop ℝ) :
    AxiomEmptyNotBest e (vMean ξ) ↔ ∀ N, 0 < N → e N ≠ ⊤ := by
  constructor
  · intro h N hN
    obtain ⟨m, -, hlt⟩ := h N hN
    exact ne_top_of_lt hlt
  · intro h N hN
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (h N hN)
    refine ⟨{(N, max (r + 1) 0)}, fits_one hN (le_max_right _ _) le_rfl, ?_⟩
    rw [← hr, mean_one hξ N hN (le_max_right _ _), WithTop.coe_lt_coe]
    linarith [le_max_left (r + 1) 0]

/-- **The mean and the list (P1) to (P5)**: it breaks (P2), separability, and meets the others.

* `ξ`: how strongly the least powerful count (implicit)
* `hξ`: the exponent is positive
* `N`: the number of all humans

The result is the conjunction. -/
theorem mean_aggAxioms (hξ : 0 < ξ) (N : ℝ) : AxiomSplit (vMean ξ N) ∧
    ¬ AxiomSeparable (vMean ξ N) ∧ AxiomRatio (vMean ξ N) ∧ WholeAgg.AxiomNoComp (vMean ξ N) ∧
    AxiomUnit (vMean ξ N) := by
  have h0 : IsProfile {((1 : ℝ), (0 : ℝ))} := isProfile_singleton one_pos le_rfl
  refine ⟨fun a b x m _ => (versions_split ξ 0 N a b x m).2.1, fun h => ?_, mean_ratio hξ N,
    ⟨1, 1 / ξ, {(1, 0)}, one_pos, h0, fun x hx => ?_⟩, fun x hx => mean_one hξ N one_pos hx⟩
  · exact absurd ((h (1, 0) {(2, 1)} {(1, 1)} one_pos le_rfl (isProfile_singleton two_pos
      zero_le_one) (isProfile_singleton one_pos zero_le_one)).2 (mean_not_sep hξ N).1)
      (not_le.2 (mean_not_sep hξ N).2)
  · have hx' : 0 ≤ x := hx
    have e : 1 / ξ = vMean ξ N {(1, 1 / ξ)} :=
      (mean_one hξ N one_pos (one_div_pos.2 hξ).le).symm
    rw [e, mean_le_iff hξ N (IsProfile.cons (q := (1, x)) one_pos hx' h0)
      (isProfile_singleton one_pos (one_div_pos.2 hξ).le), aggLow_cons, aggLow_singleton,
      aggLow_singleton, size_cons, size_one, size_one]
    have h1 : lowOf ξ (1 / ξ) = 1 / 2 := by
      rw [lowOf, mul_one_div_cancel hξ.ne', Real.rpow_neg_one, one_div]
    dsimp only
    rw [h1, lowOf_zero]
    linarith [lowOf_pos ξ x]

end Births

end SafeAgents

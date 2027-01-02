import Trial.Rules.RoughMenuLeastPace
import Trial.Rules.RoughCapThreeVariational

/-!
# Fixed-error obstruction to self-paced least menu bounds

The sharp scalar menu constant is the supremum of logarithmic coefficient
sums.  If it exceeds `1 + 2β`, a coefficient sum above `1 + 2β` gives an
exponential logarithmic path whose tilted-mean error has the wrong slope.
The canonical zero-duration one-step hierarchy realizes every such path.

The main theorem gives a threshold `δ > 0` such that **every** edge error
`ε₀ ∈ (0, δ)` satisfies
`(1 + 2β) * ε₀ < leastLevelBound m K ε₀ 1`.
Thus the all-horizon self-pace equality fails throughout a small-error
regime.  The file does not compute the least sequences at larger fixed errors
or at horizons `n ≥ 2`.
-/

namespace SafeAgents.Rough.MenuFixedErrorM7

open Classical
open scoped Real Topology
open Set Filter Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuDerivative
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.VariationalM10
open SafeAgents.Rough.MenuLeastPaceM1
open SafeAgents.Rough.LeastInfimum
open Hierarchy Constrained OpenHier

/-- The sign direction which makes every logarithmic menu coefficient nonnegative. -/
noncomputable def coeffDir {A : Type} [DecidableEq A] (t : Finset A) (s : ℝ)
    (q : A → ℝ) (a : A) : ℝ :=
  if 0 ≤ menuCoeff t s q a then 1 else -1

/-- The exponential affine path in logarithmic coordinates. -/
noncomputable def logPathValues {A : Type} (q u : A → ℝ) (l : ℝ) (a : A) : ℝ :=
  Real.exp (Real.log (q a) + l * u a)


lemma coeffDir_abs {A : Type} [DecidableEq A] (t : Finset A) (s : ℝ)
    (q : A → ℝ) (a : A) : |coeffDir t s q a| = 1 := by
  unfold coeffDir
  split_ifs <;> norm_num

lemma coeffDir_mul_coeff {A : Type} [DecidableEq A] (t : Finset A) (s : ℝ)
    (q : A → ℝ) (a : A) :
    coeffDir t s q a * menuCoeff t s q a = |menuCoeff t s q a| := by
  unfold coeffDir
  split_ifs with hge
  · rw [one_mul, abs_of_nonneg hge]
  · have hlt : menuCoeff t s q a < 0 := lt_of_not_ge hge
    rw [neg_one_mul, abs_of_neg hlt]

lemma logPathValues_pos {A : Type} (q u : A → ℝ) (l : ℝ) (a : A) :
    0 < logPathValues q u l a := by
  exact Real.exp_pos _

lemma logPathValues_upto {A : Type} [DecidableEq A] {t : Finset A} {s : ℝ}
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {l : ℝ} (hl : 0 < l)
    {a : A} (ha : a ∈ t) :
    Upto (l / Real.log 2) (q a) (logPathValues q (coeffDir t s q) l a) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdiff : |Real.log (logPathValues q (coeffDir t s q) l a) - Real.log (q a)| = l := by
    have hlog : Real.log (logPathValues q (coeffDir t s q) l a) - Real.log (q a) =
        l * coeffDir t s q a := by
      dsimp [logPathValues]
      rw [Real.log_exp]
      ring
    rw [hlog, abs_mul, abs_of_pos hl, coeffDir_abs, mul_one]
  have hlogdiv : Real.log 2 * (l / Real.log 2) = l := by
    field_simp [hlog2.ne']
  have hcalc : |Real.log (logPathValues q (coeffDir t s q) l a) - Real.log (q a)| ≤
      1 * (Real.log 2 * (l / Real.log 2)) := by
    rw [hdiff, one_mul, hlogdiv]
  simpa using (upto_of_abs_log_sub_le (c := 1) (e := l / Real.log 2)
    (hq a ha) (logPathValues_pos q (coeffDir t s q) l a) hcalc)

lemma menuPathDeriv_coeffDir {A : Type} [DecidableEq A] {t : Finset A}
    (s : ℝ) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    menuPathDeriv t s (fun a => Real.log (q a)) (coeffDir t s q) 0 =
      ∑ a ∈ t, |menuCoeff t s q a| := by
  let x : A → ℝ := fun a => Real.log (q a)
  let u : A → ℝ := coeffDir t s q
  have hfun : ∀ b ∈ t, Real.exp (x b + 0 * u b) = q b := by
    intro b hb
    dsimp [x, u]
    rw [show Real.log (q b) + 0 * coeffDir t s q b = Real.log (q b) by ring,
      Real.exp_log (hq b hb)]
  unfold menuPathDeriv
  calc
    (∑ a ∈ t, coeffDir t s q a * menuCoeff t s
        (fun b => Real.exp (x b + 0 * coeffDir t s q b)) a) =
        ∑ a ∈ t, coeffDir t s q a * menuCoeff t s q a := by
      apply sum_congr rfl
      intro a ha
      rw [menuCoeff_eq_of_eq_on hfun ha]
    _ = ∑ a ∈ t, |menuCoeff t s q a| := by
      apply sum_congr rfl
      intro a ha
      exact coeffDir_mul_coeff t s q a

lemma exists_threshold_logPath_abs_gt {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) {s g : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a)
    (hcoeff : g < ∑ a ∈ t, |menuCoeff t s q a|) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Set.Ioo (0 : ℝ) δ,
      g * l < |menuLogPath t s (fun a => Real.log (q a)) (coeffDir t s q) l -
        menuLogPath t s (fun a => Real.log (q a)) (coeffDir t s q) 0| := by
  let x : A → ℝ := fun a => Real.log (q a)
  let u : A → ℝ := coeffDir t s q
  have hderiv := hasDerivAt_menuLogPath ht s x u 0
  have hf' : menuPathDeriv t s x u 0 = ∑ a ∈ t, |menuCoeff t s q a| := by
    exact menuPathDeriv_coeffDir s hq
  have hsum : 0 ≤ ∑ a ∈ t, |menuCoeff t s q a| :=
    sum_nonneg fun a _ => abs_nonneg _
  have hDabs : g < |menuPathDeriv t s x u 0| := by
    rw [hf', abs_of_nonneg hsum]
    exact hcoeff
  have htend := hderiv.tendsto_slope_zero_right
  have hev : ∀ᶠ l in 𝓝[>] (0 : ℝ),
      g < |l⁻¹ • (menuLogPath t s x u (0 + l) - menuLogPath t s x u 0)| :=
    htend.abs.eventually (lt_mem_nhds hDabs)
  let B : Set ℝ := {l | g * l < |menuLogPath t s x u l - menuLogPath t s x u 0|}
  have hB : B ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [hev, self_mem_nhdsWithin] with l hl hlpos
    rw [zero_add, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hlpos, inv_mul_eq_div] at hl
    exact (lt_div_iff₀ hlpos).1 hl
  obtain ⟨δ, hδ, hsub⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' (a := (0 : ℝ)) (u' := 1) (s := B)
      zero_lt_one).1 hB
  refine ⟨δ, hδ, ?_⟩
  intro l hl
  exact hsub hl

lemma exists_threshold_path_not_upto {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) {s g : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a)
    (hcoeff : g < ∑ a ∈ t, |menuCoeff t s q a|) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Set.Ioo (0 : ℝ) δ,
      (∀ a ∈ t, Upto (l / Real.log 2) (q a)
        (logPathValues q (coeffDir t s q) l a)) ∧
      (∀ a ∈ t, 0 < logPathValues q (coeffDir t s q) l a) ∧
      ¬ Upto (g * (l / Real.log 2)) (tiltedMean t s q)
        (tiltedMean t s (logPathValues q (coeffDir t s q) l)) := by
  obtain ⟨δ, hδ, hgt⟩ := exists_threshold_logPath_abs_gt ht hq hcoeff
  refine ⟨δ, hδ, ?_⟩
  intro l hl
  have hlpos : 0 < l := hl.1
  let q' : A → ℝ := logPathValues q (coeffDir t s q) l
  have hpath0 : menuLogPath t s (fun a => Real.log (q a)) (coeffDir t s q) 0 =
      Real.log (tiltedMean t s q) := by
    rw [menuLogPath_eq_log_tiltedMean_exp ht]
    congr 1
    apply tiltedMean_eq_of_eq_on
    intro a ha
    rw [show Real.log (q a) + 0 * coeffDir t s q a = Real.log (q a) by ring,
      Real.exp_log (hq a ha)]
  have hpathl : menuLogPath t s (fun a => Real.log (q a)) (coeffDir t s q) l =
      Real.log (tiltedMean t s q') := by
    rw [menuLogPath_eq_log_tiltedMean_exp ht]
    congr 1
  have hlog := hgt l hl
  rw [hpathl, hpath0] at hlog
  have hqpos : 0 < tiltedMean t s q := tiltedMean_pos_of_positive ht hq
  have hq'pos : 0 < tiltedMean t s q' :=
    tiltedMean_pos_of_positive ht (fun a _ => logPathValues_pos q (coeffDir t s q) l a)
  have hnot : ¬ Upto (g * (l / Real.log 2)) (tiltedMean t s q) (tiltedMean t s q') := by
    intro hup
    have hle := abs_log_sub_le_of_upto hqpos hq'pos hup
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hscale : Real.log 2 * (g * (l / Real.log 2)) = g * l := by
      field_simp [hlog2.ne']
    rw [hscale] at hle
    linarith
  refine ⟨?_, ?_, hnot⟩
  · intro a ha
    exact logPathValues_upto hq hlpos ha
  · intro a _
    exact logPathValues_pos q (coeffDir t s q) l a

lemma fixedError_obstruction_of_scalar
    {m : MetricPar} (hζ : 0 < m.ζ) (hη : 0 < m.η)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {K : ℕ} {g b : ℝ}
    {t : Finset (Fin K)} {q q' : Fin K → ℝ}
    (ht : t.Nonempty) (hcard : t.card ≤ K) (hb : 0 ≤ b)
    (hq : ∀ a ∈ t, 0 < q a) (hq' : ∀ a ∈ t, 0 < q' a)
    (hup : ∀ a ∈ t, Upto b (q a) (q' a))
    (hout : ¬ Upto (g * b) (tiltedMean t (m.β / m.η) q)
      (tiltedMean t (m.β / m.η) q')) :
    ∃ ε₀ : ℝ, 0 ≤ ε₀ ∧ m.η * ε₀ = b ∧
      ∀ (E F : ℕ → ℝ), E 1 ≤ g * ε₀ → ¬ EvenBoundsAtMost m K ε₀ E F := by
  let ε₀ : ℝ := b / m.η
  have hε : 0 ≤ ε₀ := div_nonneg hb hη.le
  have hηε : m.η * ε₀ = b := by
    dsimp [ε₀]
    field_simp
  have hup' : ∀ a ∈ t, Upto (m.η * ε₀) (q a) (q' a) := by
    rwa [hηε]
  refine ⟨ε₀, hε, hηε, ?_⟩
  intro E F hE hvalid
  obtain ⟨p, hp, _hpu⟩ := consistent_exactly_one (hier_ok (m := m) (q := q) ht)
  obtain ⟨p', hp', _hpu'⟩ := consistent_exactly_one (hier_ok (m := m) (q := q') ht)
  have hnear := hier_near (m := m) (t := t) (q := q) (q' := q') (ε₀ := ε₀)
    hζ.le hη.le hε hq hq' hup'
  have hbound := hvalid (Fin K) (hier m t q) (hier m t q') rfl
    (hier_even (m := m) (t := t) q) (hier_budget (m := m) (q := q) hcard)
    hnear.1 (hier_ok ht) (hier_ok ht)
    (hier_sound hζ hp₀ hω hq) (hier_sound hζ hp₀ hω hq')
    hnear.2 p p' hp hp' rootSpot
  have hboundL0 : |(hier m t q).L p rootSpot - (hier m t q').L p' rootSpot| ≤ E 1 := by
    simpa [rank_root] using hbound.1
  have hboundL : |(hier m t q).L p rootSpot - (hier m t q').L p' rootSpot| ≤ g * ε₀ :=
    hboundL0.trans hE
  rw [l_root ht hq p hp, l_root ht hq' p' hp'] at hboundL
  have hpos : 0 < tiltedMean t (m.β / m.η) q := tiltedMean_pos_of_positive ht hq
  have hpos' : 0 < tiltedMean t (m.β / m.η) q' := tiltedMean_pos_of_positive ht hq'
  have hupout := (levelL_upto hη hpos hpos').1 hboundL
  have hscale : m.η * (g * ε₀) = g * b := by
    dsimp [ε₀]
    field_simp
  rw [hscale] at hupout
  exact hout hupout

/-- **A uniform small-error threshold in the opposite regime.**  If
`1 + 2β < sharpMenuConstant K (β/η)`, there is `δ > 0` such that every
`ε₀ ∈ (0, δ)` has horizon-one pointwise least level bound strictly above
`(1 + 2β) * ε₀`. -/
theorem exists_threshold_fixedError_level_one_gt_selfPace
    {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {K : ℕ} (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η)
    (hopp : 1 + 2 * m.β < sharpMenuConstant K (m.β / m.η)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε₀ ∈ Set.Ioo (0 : ℝ) δ,
      (1 + 2 * m.β) * ε₀ < leastLevelBound m K ε₀ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC : 1 + 2 * m.β < sSup (canonicalCoeffValues K (m.β / m.η)) := by
    rw [← sharpMenuConstant_eq_sSup_canonicalCoeffValues (by omega) hs]
    exact hopp
  obtain ⟨c, hc, hgc⟩ := exists_lt_of_lt_csSup
    (nonempty_canonicalCoeffValues (K := K) (by omega) (m.β / m.η)) hC
  obtain ⟨t, q, ht, hcard, hq, hEq⟩ := hc
  have hcoeff : 1 + 2 * m.β < ∑ a ∈ t, |menuCoeff t (m.β / m.η) q a| := by
    have h : 1 + 2 * m.β < coeffSum t (m.β / m.η) q := by
      rw [hEq]
      exact hgc
    simpa only [coeffSum] using h
  obtain ⟨δ', hδ', hpath⟩ := exists_threshold_path_not_upto ht hq hcoeff
  have hden : 0 < m.η * Real.log 2 := mul_pos hη hlog2
  let δ : ℝ := δ' / (m.η * Real.log 2)
  have hδ : 0 < δ := div_pos hδ' hden
  refine ⟨δ, hδ, ?_⟩
  intro ε₀ hε₀
  have hεpos : 0 < ε₀ := hε₀.1
  have hεlt : ε₀ < δ := hε₀.2
  let l : ℝ := ε₀ * (m.η * Real.log 2)
  have hl : l ∈ Set.Ioo (0 : ℝ) δ' := by
    constructor
    · exact mul_pos hεpos hden
    · exact (lt_div_iff₀ hden).1 hεlt
  obtain ⟨hup, hq', hout⟩ := hpath l hl
  have hb : 0 ≤ l / Real.log 2 :=
    div_nonneg hl.1.le hlog2.le
  obtain ⟨ε₁, _hε₁, hηε₁, hno⟩ := fixedError_obstruction_of_scalar
    (m := m) (K := K) (g := 1 + 2 * m.β) (b := l / Real.log 2)
    (t := t) (q := q) (q' := logPathValues q (coeffDir t (m.β / m.η) q) l)
    hζ hη hp₀ hω ht hcard hb hq hq' hup hout
  have hbEq : l / Real.log 2 = m.η * ε₀ := by
    dsimp [l]
    field_simp [hlog2.ne']
  have hε₁eq : ε₁ = ε₀ :=
    mul_left_cancel₀ hη.ne' (hηε₁.trans hbEq)
  rw [hε₁eq] at hno
  have hvalid := evenBoundsAtMost_leastInf (m := m) (K := K) (ε₀ := ε₀)
    hξ hη hβ.le hεpos.le
  by_contra! hle
  exact (hno _ _ hle) hvalid

/-- The strict horizon-one gap occurs at arbitrarily small positive edge errors. -/
theorem exists_small_fixedError_level_one_gt_selfPace
    {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {K : ℕ} (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η)
    (hopp : 1 + 2 * m.β < sharpMenuConstant K (m.β / m.η))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < δ ∧
      (1 + 2 * m.β) * ε₀ < leastLevelBound m K ε₀ 1 := by
  obtain ⟨δ', hδ', hgt⟩ := exists_threshold_fixedError_level_one_gt_selfPace
    hζ hξ hη hβ hp₀ hω hK hs hopp
  let ε₀ : ℝ := min δ δ' / 2
  have hmin : 0 < min δ δ' := lt_min hδ hδ'
  have hεpos : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hεδ : ε₀ < δ := by
    have h := min_le_left δ δ'
    dsimp [ε₀]
    linarith
  have hεδ' : ε₀ < δ' := by
    have h := min_le_right δ δ'
    dsimp [ε₀]
    linarith
  exact ⟨ε₀, hεpos, hεδ, hgt ε₀ ⟨hεpos, hεδ'⟩⟩

/-- In particular, some strictly positive fixed edge error has the strict
horizon-one gap. -/
theorem exists_fixedError_level_one_gt_selfPace
    {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {K : ℕ} (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η)
    (hopp : 1 + 2 * m.β < sharpMenuConstant K (m.β / m.η)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (1 + 2 * m.β) * ε₀ < leastLevelBound m K ε₀ 1 := by
  obtain ⟨ε₀, hε, _hεδ, hgt⟩ := exists_small_fixedError_level_one_gt_selfPace
    hζ hξ hη hβ hp₀ hω hK hs hopp (δ := 1) zero_lt_one
  exact ⟨ε₀, hε, hgt⟩

/-- The opposite regime refutes the proposed all-horizon self-pace equality
throughout a small-error regime. -/
theorem not_leastInf_eq_selfPace_threshold_of_opposite
    {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {K : ℕ} (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η)
    (hopp : 1 + 2 * m.β < sharpMenuConstant K (m.β / m.η)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε₀ ∈ Set.Ioo (0 : ℝ) δ,
      ¬ (leastLevelBound m K ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
        leastPowerBound m K ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀)) := by
  obtain ⟨δ, hδ, hgt⟩ := exists_threshold_fixedError_level_one_gt_selfPace
    hζ hξ hη hβ hp₀ hω hK hs hopp
  refine ⟨δ, hδ, ?_⟩
  intro ε₀ hε₀ hEq
  have h := congrFun hEq.1 1
  simp only [pow_one] at h
  have hstrict := hgt ε₀ hε₀
  linarith

/-- The opposite regime refutes the proposed all-horizon self-pace equality
for at least one strictly positive fixed edge error. -/
theorem not_leastInf_eq_selfPace_of_opposite
    {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {K : ℕ} (hK : 2 ≤ K)
    (hs : 1 ≤ m.β / m.η)
    (hopp : 1 + 2 * m.β < sharpMenuConstant K (m.β / m.η)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ¬ (leastLevelBound m K ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
        leastPowerBound m K ε₀ = (fun n => (1 + 2 * m.β) ^ n * ε₀)) := by
  obtain ⟨ε₀, hε, hgt⟩ := exists_fixedError_level_one_gt_selfPace
    hζ hξ hη hβ hp₀ hω hK hs hopp
  refine ⟨ε₀, hε, ?_⟩
  rintro ⟨hL, _hP⟩
  have h := congrFun hL 1
  simp only [pow_one] at h
  linarith

end SafeAgents.Rough.MenuFixedErrorM7

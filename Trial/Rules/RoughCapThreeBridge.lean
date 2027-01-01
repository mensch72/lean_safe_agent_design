import Trial.Rules.RoughCapThreeSharpBudget
import Trial.Rules.RoughTripleBounds
import Trial.Rules.RoughMenuDerivative
import Trial.Rules.RoughMenuNormalize
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Infinitesimal–finite bridge for the three-action tilted mean

The logarithmic derivative of the tilted mean along an affine path in
logarithmic coordinates is bounded by the coefficient sum `∑ |menuCoeff|`
times the largest coordinate speed.  The mean value theorem then integrates
this bound along the path from `q` to `q'`, which yields a `MenuMeanBound`
from any uniform bound on the coefficient sums.

Conversely, taking the one-sided difference quotient at any positive input
vector forces every admissible `MenuMeanBound` coefficient to dominate the
coefficient sum at that vector.  Applied to the rational witness
`q = (1, 3, 3)` with `s = 3` this proves
`419 / 319 ≤ sharpMenuConstant K 3` for all `K ≥ 3`.
-/

namespace SafeAgents.Rough.Cap3.Bridge

open scoped Real
open Set Finset Filter Topology
open SafeAgents.Rough
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuDerivative

section Bridge

variable {A : Type} [DecidableEq A]

/-- The `menuCoeff` vector depends only on the values of `q` on the menu. -/
lemma menuCoeff_eq_of_eq_on {t : Finset A} {s : ℝ} {q q' : A → ℝ}
    (h : ∀ a ∈ t, q a = q' a) {a : A} (ha : a ∈ t) :
    menuCoeff t s q a = menuCoeff t s q' a := by
  have hD : ∀ r : ℝ, (∑ b ∈ t, q b ^ r) = ∑ b ∈ t, q' b ^ r := fun r =>
    sum_congr rfl fun b hb => by rw [h b hb]
  simp only [menuCoeff, menuDenWeight, menuNumWeight]
  rw [h a ha, hD (-s), hD (1 - s)]

/-- A tilted mean depends only on the values of `q` on the menu. -/
lemma tiltedMean_eq_of_eq_on {t : Finset A} {s : ℝ} {q q' : A → ℝ}
    (h : ∀ a ∈ t, q a = q' a) :
    tiltedMean t s q = tiltedMean t s q' := by
  unfold tiltedMean
  congr 1 <;> exact sum_congr rfl fun a ha => by rw [h a ha]

/-- A coefficient-sum bound along one point of the log path bounds the
logarithmic derivative there. -/
lemma abs_menuPathDeriv_le_of_coeffSum {t : Finset A} (ht : t.Nonempty) (s : ℝ)
    (x u : A → ℝ) (l : ℝ) {c M : ℝ}
    (hcoeff : (∑ a ∈ t, |menuCoeff t s (fun b => Real.exp (x b + l * u b)) a|) ≤ c)
    (hM : ∀ a ∈ t, |u a| ≤ M) :
    |menuPathDeriv t s x u l| ≤ c * M := by
  have hM0 : 0 ≤ M := by
    obtain ⟨a₀, ha₀⟩ := ht
    exact (abs_nonneg (u a₀)).trans (hM a₀ ha₀)
  unfold menuPathDeriv
  calc
    |∑ a ∈ t, u a * menuCoeff t s (fun b => Real.exp (x b + l * u b)) a| ≤
        ∑ a ∈ t, |u a * menuCoeff t s (fun b => Real.exp (x b + l * u b)) a| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a ∈ t, |u a| *
          |menuCoeff t s (fun b => Real.exp (x b + l * u b)) a| := by
      apply sum_congr rfl
      intro a _
      rw [abs_mul]
    _ ≤ ∑ a ∈ t, M *
          |menuCoeff t s (fun b => Real.exp (x b + l * u b)) a| := by
      apply sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_right (hM a ha) (abs_nonneg _)
    _ = M * ∑ a ∈ t,
          |menuCoeff t s (fun b => Real.exp (x b + l * u b)) a| := by
      rw [Finset.mul_sum]
    _ ≤ M * c := mul_le_mul_of_nonneg_left hcoeff hM0
    _ = c * M := mul_comm _ _

/-- A uniform derivative bound along the segment `[0, 1]` integrates to a
bound on the change of `menuLogPath`. -/
theorem abs_menuLogPath_sub_le_of_derivBound {t : Finset A} (ht : t.Nonempty) (s : ℝ)
    (x u : A → ℝ) {C : ℝ}
    (hderiv : ∀ l ∈ Set.Icc (0 : ℝ) 1, |menuPathDeriv t s x u l| ≤ C) :
    |menuLogPath t s x u 1 - menuLogPath t s x u 0| ≤ C := by
  let f : ℝ → ℝ := menuLogPath t s x u
  let f' : ℝ → ℝ := menuPathDeriv t s x u
  have hd (l : ℝ) : HasDerivAt f (f' l) l := by
    dsimp [f, f']
    exact hasDerivAt_menuLogPath ht s x u l
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := f) (f' := f') (C := C)
    (fun l _ => (hd l).hasDerivWithinAt)
    (fun l hl => by
      have hl' : l ∈ Set.Icc (0 : ℝ) 1 := ⟨hl.1, le_of_lt hl.2⟩
      dsimp [f']
      simpa [Real.norm_eq_abs] using hderiv l hl')
  simpa [f, Real.norm_eq_abs] using h

/-- **The infinitesimal–finite bridge along a log-linear path.**  A uniform
coefficient-sum bound along the path bounds the change of the log tilted
mean by `c` times the largest coordinate speed. -/
theorem abs_menuLogPath_sub_le_of_coeffBound {t : Finset A} (ht : t.Nonempty) (s : ℝ)
    (x u : A → ℝ) {c M : ℝ}
    (hcoeff : ∀ l ∈ Set.Icc (0 : ℝ) 1,
      (∑ a ∈ t, |menuCoeff t s (fun b => Real.exp (x b + l * u b)) a|) ≤ c)
    (hM : ∀ a ∈ t, |u a| ≤ M) :
    |menuLogPath t s x u 1 - menuLogPath t s x u 0| ≤ c * M := by
  apply abs_menuLogPath_sub_le_of_derivBound ht s x u
  intro l hl
  exact abs_menuPathDeriv_le_of_coeffSum ht s x u l (hcoeff l hl) hM

/-- **Coefficient sums bound the tilted-mean error on a fixed menu.** -/
theorem upto_tiltedMean_of_coeffBound {t : Finset A} (ht : t.Nonempty) {s c : ℝ}
    (hcoeff : ∀ q : A → ℝ, (∀ a ∈ t, 0 < q a) →
      (∑ a ∈ t, |menuCoeff t s q a|) ≤ c)
    {b : ℝ} {q q' : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) (hq' : ∀ a ∈ t, 0 < q' a)
    (hup : ∀ a ∈ t, Upto b (q a) (q' a)) :
    Upto (c * b) (tiltedMean t s q) (tiltedMean t s q') := by
  classical
  let x : A → ℝ := fun a => Real.log (q a)
  let u : A → ℝ := fun a => Real.log (q' a) - Real.log (q a)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM : ∀ a ∈ t, |u a| ≤ Real.log 2 * b := fun a ha =>
    abs_log_sub_le_of_upto (hq a ha) (hq' a ha) (hup a ha)
  have hcoeffpath : ∀ l ∈ Set.Icc (0 : ℝ) 1,
      (∑ a ∈ t, |menuCoeff t s (fun b' => Real.exp (x b' + l * u b')) a|) ≤ c := by
    intro l _
    exact hcoeff _ (fun a _ => Real.exp_pos _)
  have hpath := abs_menuLogPath_sub_le_of_coeffBound ht s x u hcoeffpath hM
  have hq0 : ∀ a ∈ t, Real.exp (x a + 0 * u a) = q a := fun a ha => by
    dsimp [x]
    rw [show Real.log (q a) + 0 * u a = Real.log (q a) by ring, Real.exp_log (hq a ha)]
  have hq1 : ∀ a ∈ t, Real.exp (x a + 1 * u a) = q' a := fun a ha => by
    dsimp [x, u]
    rw [show Real.log (q a) + 1 * (Real.log (q' a) - Real.log (q a)) =
        Real.log (q' a) by ring, Real.exp_log (hq' a ha)]
  have h0 : menuLogPath t s x u 0 = Real.log (tiltedMean t s q) := by
    rw [menuLogPath_eq_log_tiltedMean_exp ht]
    congr 1
    exact tiltedMean_eq_of_eq_on hq0
  have h1 : menuLogPath t s x u 1 = Real.log (tiltedMean t s q') := by
    rw [menuLogPath_eq_log_tiltedMean_exp ht]
    congr 1
    exact tiltedMean_eq_of_eq_on hq1
  rw [h1, h0] at hpath
  exact upto_of_abs_log_sub_le (tiltedMean_pos_of_positive ht hq)
    (tiltedMean_pos_of_positive ht hq') hpath

/-- **The bridge packaged as a `MenuMeanBound`.**  If every positive vector on
every menu of size at most `K` has coefficient sum at most `c`, then `c` is a
valid menu mean factor. -/
theorem menuMeanBound_of_coeffBound {Ar : Type} {K : ℕ} {s c : ℝ}
    (hcoeff : ∀ (t : Finset Ar), t.Nonempty → t.card ≤ K → ∀ q : Ar → ℝ,
      (∀ a ∈ t, 0 < q a) → (∑ a ∈ t, |menuCoeff t s q a|) ≤ c) :
    MenuMeanBound Ar K s c := by
  classical
  intro t ht hcard b q q' hq hq' hup
  exact upto_tiltedMean_of_coeffBound ht (fun r hr => hcoeff t ht hcard r hr) hq hq' hup

/-- The bridge recovers the finite-menu cardinality factor bound. -/
theorem menuMeanBound_cardFactor_via_bridge (Ar : Type) {K : ℕ} {s : ℝ} (hs : 1 ≤ s) :
    MenuMeanBound Ar K s (cardFactor K s) := by
  classical
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  have hk : 0 < t.card := card_pos.2 ht
  calc
    (∑ a ∈ t, |menuCoeff t s q a|) ≤
        2 * s - 1 - 2 * (s - 1) / (t.card : ℝ) := sum_abs_menuCoeff_le ht hs hq
    _ = cardFactor t.card s := rfl
    _ ≤ cardFactor K s := cardFactor_mono hk hcard hs

/-- **Sharpness of coefficient sums.**  Any valid `MenuMeanBound` coefficient
dominates the coefficient sum at every positive input vector. -/
theorem coeffSum_le_of_menuMeanBound {Ar : Type} {K : ℕ} {s : ℝ}
    {t : Finset Ar} (ht : t.Nonempty) (hcard : t.card ≤ K) {q : Ar → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {c : ℝ}
    (h : MenuMeanBound Ar K s c) :
    (∑ a ∈ t, |menuCoeff t s q a|) ≤ c := by
  classical
  let x : Ar → ℝ := fun a => Real.log (q a)
  let u : Ar → ℝ := fun a => if 0 ≤ menuCoeff t s q a then (1 : ℝ) else -1
  let qp : ℝ → Ar → ℝ := fun l a => Real.exp (x a + l * u a)
  have hu_abs : ∀ a, |u a| = 1 := by
    intro a
    dsimp [u]
    split_ifs <;> norm_num
  have hu_coeff : ∀ a ∈ t, u a * menuCoeff t s q a = |menuCoeff t s q a| := by
    intro a _
    dsimp [u]
    split_ifs with hge
    · rw [one_mul, abs_of_nonneg hge]
    · have hlt : menuCoeff t s q a < 0 := lt_of_not_ge hge
      rw [neg_one_mul, abs_of_neg hlt]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hqp_pos : ∀ l a, 0 < qp l a := fun l a => Real.exp_pos _
  have hf0 : menuLogPath t s x u 0 = Real.log (tiltedMean t s q) := by
    rw [menuLogPath_eq_log_tiltedMean_exp ht]
    congr 1
    apply tiltedMean_eq_of_eq_on
    intro a ha
    dsimp [qp, x]
    rw [show Real.log (q a) + 0 * u a = Real.log (q a) by ring, Real.exp_log (hq a ha)]
  have hup : ∀ l ∈ Set.Ioi (0 : ℝ), ∀ a ∈ t, Upto (l / Real.log 2) (q a) (qp l a) := by
    intro l hl a ha
    have hdiff : |Real.log (qp l a) - Real.log (q a)| = l := by
      have hlog : Real.log (qp l a) - Real.log (q a) = l * u a := by
        dsimp [qp, x]
        rw [Real.log_exp]
        ring
      rw [hlog, abs_mul, abs_of_pos hl, hu_abs a, mul_one]
    have hlogdiv : Real.log 2 * (l / Real.log 2) = l := by
      field_simp [hlog2.ne']
    have hcalc : |Real.log (qp l a) - Real.log (q a)| ≤
        1 * (Real.log 2 * (l / Real.log 2)) := by
      rw [hdiff, one_mul, hlogdiv]
    simpa using (upto_of_abs_log_sub_le (c := 1) (e := l / Real.log 2)
      (x := q a) (y := qp l a) (hq a ha) (hqp_pos l a) hcalc)
  have hbound : ∀ l ∈ Set.Ioi (0 : ℝ),
      |menuLogPath t s x u l - menuLogPath t s x u 0| ≤ c * l := by
    intro l hl
    have hlpos : 0 < l := hl
    have hmap := h ht hcard (b := l / Real.log 2) (q := q) (q' := qp l) hq
      (fun a _ => hqp_pos l a) (fun a ha => hup l hl a ha)
    have hApos : 0 < tiltedMean t s q := tiltedMean_pos_of_positive ht hq
    have hBpos : 0 < tiltedMean t s (qp l) :=
      tiltedMean_pos_of_positive ht (fun a _ => hqp_pos l a)
    rw [upto_iff hApos hBpos, Real.logb, Real.logb] at hmap
    have hcomb : |Real.log (tiltedMean t s q) / Real.log 2 -
          Real.log (tiltedMean t s (qp l)) / Real.log 2| =
        |Real.log (tiltedMean t s (qp l)) - Real.log (tiltedMean t s q)| /
          Real.log 2 := by
      rw [← sub_div, abs_div, abs_of_pos hlog2, abs_sub_comm]
    rw [hcomb] at hmap
    have hrhs : c * (l / Real.log 2) = c * l / Real.log 2 := by ring
    rw [hrhs] at hmap
    have hle := (div_le_div_iff_of_pos_right hlog2).1 hmap
    have hfl : menuLogPath t s x u l = Real.log (tiltedMean t s (qp l)) := by
      rw [menuLogPath_eq_log_tiltedMean_exp ht]
    rw [hfl, hf0]
    exact hle
  have hderiv := hasDerivAt_menuLogPath (t := t) ht s x u 0
  have hf' : menuPathDeriv t s x u 0 = ∑ a ∈ t, |menuCoeff t s q a| := by
    unfold menuPathDeriv
    have hfun : ∀ b ∈ t, Real.exp (x b + 0 * u b) = q b := fun b hb => by
      dsimp [x]
      rw [show Real.log (q b) + 0 * u b = Real.log (q b) by ring, Real.exp_log (hq b hb)]
    calc
      (∑ a ∈ t, u a * menuCoeff t s (fun b => Real.exp (x b + 0 * u b)) a) =
          ∑ a ∈ t, u a * menuCoeff t s q a := by
        apply sum_congr rfl
        intro a ha
        rw [menuCoeff_eq_of_eq_on hfun ha]
      _ = ∑ a ∈ t, |menuCoeff t s q a| := by
        apply sum_congr rfl
        intro a ha
        exact hu_coeff a ha
  have hslope : ∀ l ∈ Set.Ioi (0 : ℝ),
      |l⁻¹ • (menuLogPath t s x u (0 + l) - menuLogPath t s x u 0)| ≤ c := by
    intro l hl
    have hlpos : 0 < l := hl
    rw [zero_add, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hlpos]
    -- |...| * l⁻¹ ≤ c
    have h := hbound l hl
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hlpos).2 h
  have htend := hderiv.tendsto_slope_zero_right
  have habs_tend := htend.abs
  have hev : ∀ᶠ l in 𝓝[>] (0 : ℝ),
      |l⁻¹ • (menuLogPath t s x u (0 + l) - menuLogPath t s x u 0)| ≤ c := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with l hl
    exact hslope l hl
  have hfinal : |menuPathDeriv t s x u 0| ≤ c := le_of_tendsto habs_tend hev
  have hsum : 0 ≤ ∑ a ∈ t, |menuCoeff t s q a| := sum_nonneg fun a _ => abs_nonneg _
  simpa [hf', abs_of_nonneg hsum] using hfinal

end Bridge

section Witness

/-- The rational witness vector `q = (1, 3, 3)` on `Fin 3`. -/
def bridgeQ : Fin 3 → ℝ := fun i => if i = 0 then 1 else 3

lemma bridgeQ_pos : ∀ i, 0 < bridgeQ i := by
  intro i
  fin_cases i <;> norm_num [bridgeQ]

/-- The exact rational coefficient sum at the witness `q = (1, 3, 3)`, `s = 3`. -/
lemma bridge_coeffSum :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3 bridgeQ a|) =
      419 / 319 := by
  change (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
    (fun i => if i = 0 then 1 else 3) a|) = 419 / 319
  exact SafeAgents.Rough.TripleBounds.witness_coeffSum

/-- **The witness forces `419 / 319` at exponent three.**  Every valid
three-action bound at `s = 3` is at least `419 / 319`. -/
theorem coeffSum_le_of_universalMenuBound {K : ℕ} (hK : 3 ≤ K) {c : ℝ}
    (h : SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound K 3 c) :
    (419 / 319 : ℝ) ≤ c := by
  have h3 : MenuMeanBound (Fin 3) 3 3 c :=
    menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (menuMeanBound_mono_budget hK (h (Fin K)))
  have hle := coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 3))) (by exact ⟨0, by simp⟩) (by simp)
    (q := bridgeQ) (fun _ _ => bridgeQ_pos _) h3
  rwa [bridge_coeffSum] at hle

/-- **A sharp rational lower bound for the three-action constant.** -/
theorem witness_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (419 / 319 : ℝ) ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 := by
  apply SafeAgents.Rough.Cap3.SharpBudget.le_sharpMenuConstant_of_lowerBound
    (by norm_num : (1 : ℝ) ≤ 3)
  intro c hc
  exact coeffSum_le_of_universalMenuBound hK hc

/-- No coefficient below `419 / 319` is a valid `Fin K` menu bound at `s = 3`
when `K ≥ 3`. -/
theorem not_menuMeanBound_fin_of_lt_witness {K : ℕ} (hK : 3 ≤ K) {c : ℝ}
    (hc : c < (419 / 319 : ℝ)) :
    ¬ MenuMeanBound (Fin K) K 3 c := by
  intro h
  have h3 : MenuMeanBound (Fin 3) 3 3 c :=
    menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (menuMeanBound_mono_budget hK h)
  have hle := coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 3))) (by exact ⟨0, by simp⟩) (by simp)
    (q := bridgeQ) (fun _ _ => bridgeQ_pos _) h3
  rw [bridge_coeffSum] at hle
  linarith

/-- No coefficient below `419 / 319` is universally admissible at exponent
three when `K ≥ 3`. -/
theorem not_universalMenuBound_of_lt_witness {K : ℕ} (hK : 3 ≤ K) {c : ℝ}
    (hc : c < (419 / 319 : ℝ)) :
    ¬ SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound K 3 c := fun h =>
  not_menuMeanBound_fin_of_lt_witness hK hc (h (Fin K))

/-- Explicit rational form at `K = 3`. -/
theorem witness_le_sharpMenuConstant_three :
    (419 / 319 : ℝ) ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 3 3 :=
  witness_le_sharpMenuConstant (by norm_num)

end Witness

end SafeAgents.Rough.Cap3.Bridge

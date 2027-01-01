import Trial.Rules.RoughCapThreeSymmetry
import Trial.Rules.RoughCapThreeExponentBounds
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Variational structure of finite-menu coefficient sums

This module proves continuity on the positive cone, continuity in the exponent,
and attainment on compact normalized coordinate boxes.  It also identifies the
sharp universal menu constant with the supremum of the canonical coefficient
sums, using the two existing bridge directions.
-/

namespace SafeAgents.Rough.Cap3.VariationalM10

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.Bridge SafeAgents.Rough.Cap3.SharpBudget

variable {A : Type} [DecidableEq A]

/-- The absolute coefficient sum of a finite menu. -/
noncomputable def coeffSum (t : Finset A) (s : ℝ) (q : A → ℝ) : ℝ :=
  ∑ a ∈ t, |menuCoeff t s q a|

/-- The cone on which all coordinates occurring in `t` are positive. -/
def positiveCone (t : Finset A) : Set (A → ℝ) :=
  {q | ∀ a ∈ t, 0 < q a}

omit [DecidableEq A] in
/-- Denominator weights are continuous on the positive cone. -/
lemma continuousOn_menuDenWeight (t : Finset A) (ht : t.Nonempty) (s : ℝ)
    {a : A} (ha : a ∈ t) :
    ContinuousOn (fun q : A → ℝ => menuDenWeight t s q a) (positiveCone t) := by
  apply ContinuousOn.div
  · exact (continuousOn_apply a _).rpow_const
      (fun q hq => Or.inl (ne_of_gt (hq a ha)))
  · apply continuousOn_finsetSum t
    intro b hb
    exact (continuousOn_apply b _).rpow_const
      (fun q hq => Or.inl (ne_of_gt (hq b hb)))
  · intro q hq
    exact (sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht).ne'

omit [DecidableEq A] in
/-- Numerator weights are continuous on the positive cone. -/
lemma continuousOn_menuNumWeight (t : Finset A) (ht : t.Nonempty) (s : ℝ)
    {a : A} (ha : a ∈ t) :
    ContinuousOn (fun q : A → ℝ => menuNumWeight t s q a) (positiveCone t) := by
  apply ContinuousOn.div
  · exact (continuousOn_apply a _).rpow_const
      (fun q hq => Or.inl (ne_of_gt (hq a ha)))
  · apply continuousOn_finsetSum t
    intro b hb
    exact (continuousOn_apply b _).rpow_const
      (fun q hq => Or.inl (ne_of_gt (hq b hb)))
  · intro q hq
    exact (sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht).ne'

/-- A menu coefficient is continuous on the positive cone. -/
lemma continuousOn_menuCoeff (t : Finset A) (ht : t.Nonempty) (s : ℝ)
    {a : A} (ha : a ∈ t) :
    ContinuousOn (fun q : A → ℝ => menuCoeff t s q a) (positiveCone t) := by
  unfold menuCoeff
  exact (continuousOn_const.mul (continuousOn_menuDenWeight t ht s ha)).sub
    (continuousOn_const.mul (continuousOn_menuNumWeight t ht s ha))

/-- The absolute coefficient sum is continuous on the positive cone. -/
lemma continuousOn_coeffSum (t : Finset A) (ht : t.Nonempty) (s : ℝ) :
    ContinuousOn (coeffSum t s) (positiveCone t) := by
  unfold coeffSum
  apply continuousOn_finsetSum t
  intro a ha
  exact (continuousOn_menuCoeff t ht s ha).abs

omit [DecidableEq A] in
/-- The positive cone of a finite menu is open in the product topology. -/
lemma isOpen_positiveCone (t : Finset A) : IsOpen (positiveCone t) := by
  have hset : positiveCone t = ⋂ a ∈ t, {q : A → ℝ | 0 < q a} := by
    ext q
    simp [positiveCone]
  rw [hset]
  exact isOpen_biInter_finset fun a _ =>
    isOpen_lt continuous_const (continuous_apply a)

/-- Pointwise continuity of the absolute coefficient sum at a positive vector. -/
lemma continuousAt_coeffSum (t : Finset A) (ht : t.Nonempty) (s : ℝ)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    ContinuousAt (coeffSum t s) q := by
  exact (continuousOn_coeffSum t ht s).continuousAt
    ((isOpen_positiveCone t).mem_nhds hq)

omit [DecidableEq A] in
/-- Denominator weights are continuous in the exponent for a fixed positive menu. -/
lemma continuous_menuDenWeight_exponent (t : Finset A) (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    Continuous (fun s : ℝ => menuDenWeight t s q a) := by
  unfold menuDenWeight
  apply Continuous.div
  · exact (Real.continuous_const_rpow (ne_of_gt (hq a ha))).comp continuous_neg
  · apply continuous_finsetSum t
    intro b hb
    exact (Real.continuous_const_rpow (ne_of_gt (hq b hb))).comp continuous_neg
  · intro s
    exact (sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht).ne'

omit [DecidableEq A] in
/-- Numerator weights are continuous in the exponent for a fixed positive menu. -/
lemma continuous_menuNumWeight_exponent (t : Finset A) (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    Continuous (fun s : ℝ => menuNumWeight t s q a) := by
  unfold menuNumWeight
  apply Continuous.div
  · exact (Real.continuous_const_rpow (ne_of_gt (hq a ha))).comp
      (continuous_const.sub continuous_id)
  · apply continuous_finsetSum t
    intro b hb
    exact (Real.continuous_const_rpow (ne_of_gt (hq b hb))).comp
      (continuous_const.sub continuous_id)
  · intro s
    exact (sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht).ne'

/-- A menu coefficient is continuous in the exponent for a fixed positive menu. -/
lemma continuous_menuCoeff_exponent (t : Finset A) (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    Continuous (fun s : ℝ => menuCoeff t s q a) := by
  unfold menuCoeff
  exact (continuous_id.mul (continuous_menuDenWeight_exponent t ht hq ha)).sub
    ((continuous_id.sub continuous_const).mul
      (continuous_menuNumWeight_exponent t ht hq ha))

/-- The absolute coefficient sum is continuous in the exponent on every fixed
positive finite menu. -/
lemma continuous_coeffSum_exponent (t : Finset A) (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    Continuous (fun s : ℝ => coeffSum t s q) := by
  unfold coeffSum
  apply continuous_finsetSum t
  intro a ha
  exact (continuous_menuCoeff_exponent t ht hq ha).abs

/-- Pointwise continuity in the exponent at every real exponent. -/
lemma continuousAt_coeffSum_exponent (t : Finset A) (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) (s : ℝ) :
    ContinuousAt (fun r : ℝ => coeffSum t r q) s := by
  exact (continuous_coeffSum_exponent t ht hq).continuousAt

/-- A product of closed coordinate intervals. -/
def coordinateBox (lo hi : A → ℝ) : Set (A → ℝ) :=
  {q | ∀ a, q a ∈ Icc (lo a) (hi a)}

/-- A coordinate box normalized by fixing one coordinate to one. -/
def normalizedCoordinateBox (a₀ : A) (lo hi : A → ℝ) : Set (A → ℝ) :=
  coordinateBox lo hi ∩ {q | q a₀ = 1}

omit [DecidableEq A] in
/-- Coordinate boxes are compact by Tychonoff's theorem. -/
lemma isCompact_coordinateBox (lo hi : A → ℝ) : IsCompact (coordinateBox lo hi) := by
  exact isCompact_pi_infinite fun a => isCompact_Icc

omit [DecidableEq A] in
/-- Fixing one coordinate preserves compactness. -/
lemma isCompact_normalizedCoordinateBox (a₀ : A) (lo hi : A → ℝ) :
    IsCompact (normalizedCoordinateBox a₀ lo hi) := by
  exact (isCompact_coordinateBox lo hi).inter_right
    (isClosed_eq (continuous_apply a₀) continuous_const)

omit [DecidableEq A] in
/-- A normalized box containing its lower endpoint is nonempty. -/
lemma normalizedCoordinateBox_nonempty {a₀ : A} {lo hi : A → ℝ}
    (hlo : lo a₀ = 1) (hmono : ∀ a, lo a ≤ hi a) :
    (normalizedCoordinateBox a₀ lo hi).Nonempty := by
  refine ⟨lo, ?_, hlo⟩
  intro a
  exact ⟨le_rfl, hmono a⟩

omit [DecidableEq A] in
/-- A coordinate box with positive lower bounds lies in the positive cone. -/
lemma positive_of_mem_coordinateBox {t : Finset A} {lo hi q : A → ℝ}
    (hq : q ∈ coordinateBox lo hi) (hpos : ∀ a ∈ t, 0 < lo a) :
    q ∈ positiveCone t := by
  intro a ha
  exact (hpos a ha).trans_le (hq a).1

/-- The coefficient sum is continuous on a positive normalized coordinate box. -/
lemma continuousOn_coeffSum_normalizedCoordinateBox (t : Finset A) (ht : t.Nonempty)
    (s : ℝ) {a₀ : A} {lo hi : A → ℝ} (hpos : ∀ a ∈ t, 0 < lo a) :
    ContinuousOn (coeffSum t s) (normalizedCoordinateBox a₀ lo hi) := by
  apply (continuousOn_coeffSum t ht s).mono
  intro q hq
  exact positive_of_mem_coordinateBox hq.1 hpos

/-- **Attainment on a compact normalized slice.**  Every positive normalized
coordinate box contains a maximizer of the absolute coefficient sum. -/
theorem exists_max_coeffSum_normalizedCoordinateBox (t : Finset A) (ht : t.Nonempty)
    (s : ℝ) {a₀ : A} {lo hi : A → ℝ} (hpos : ∀ a ∈ t, 0 < lo a)
    (hlo : lo a₀ = 1) (hmono : ∀ a, lo a ≤ hi a) :
    ∃ q ∈ normalizedCoordinateBox a₀ lo hi,
      IsMaxOn (coeffSum t s) (normalizedCoordinateBox a₀ lo hi) q := by
  apply (isCompact_normalizedCoordinateBox a₀ lo hi).exists_isMaxOn
    (normalizedCoordinateBox_nonempty hlo hmono)
  exact continuousOn_coeffSum_normalizedCoordinateBox t ht s hpos

omit [DecidableEq A] in
/-- A singleton menu has absolute coefficient sum exactly one. -/
lemma coeffSum_singleton (s : ℝ) {q : A → ℝ} {a : A} (ha : 0 < q a) :
    coeffSum ({a} : Finset A) s q = 1 := by
  have hD : q a ^ (-s) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hN : q a ^ (1 - s) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  simp [coeffSum, menuCoeff, menuDenWeight, menuNumWeight, hD, hN]

/-- The values attained by positive menus on the canonical action type `Fin K`. -/
def canonicalCoeffValues (K : ℕ) (s : ℝ) : Set ℝ :=
  {c | ∃ (t : Finset (Fin K)) (q : Fin K → ℝ),
    t.Nonempty ∧ t.card ≤ K ∧ (∀ a ∈ t, 0 < q a) ∧ coeffSum t s q = c}

/-- The canonical coefficient-value set is nonempty for every positive budget. -/
lemma nonempty_canonicalCoeffValues {K : ℕ} (hK : 0 < K) (s : ℝ) :
    (canonicalCoeffValues K s).Nonempty := by
  let a : Fin K := ⟨0, hK⟩
  refine ⟨1, {a}, fun _ => 1, by simp,
    by simp only [Finset.card_singleton]; exact hK, ?_, ?_⟩
  · intro b hb
    rw [Finset.mem_singleton] at hb
    subst b
    norm_num
  · exact coeffSum_singleton s (by norm_num)

/-- The generic finite-menu estimate bounds all canonical coefficient values. -/
lemma bddAbove_canonicalCoeffValues {K : ℕ} {s : ℝ} (hs : 1 ≤ s) :
    BddAbove (canonicalCoeffValues K s) := by
  refine ⟨cardFactor K s, ?_⟩
  intro c hc
  obtain ⟨t, q, ht, hcard, hq, rfl⟩ := hc
  unfold coeffSum
  calc
    (∑ a ∈ t, |menuCoeff t s q a|) ≤
        2 * s - 1 - 2 * (s - 1) / (t.card : ℝ) := sum_abs_menuCoeff_le ht hs hq
    _ = cardFactor t.card s := rfl
    _ ≤ cardFactor K s := cardFactor_mono (card_pos.2 ht) hcard hs

/-- **Coefficient-sum characterization of the sharp constant.**  For positive
budgets and exponents at least one, the sharp universal constant is exactly the
supremum of the positive canonical finite-menu coefficient sums. -/
theorem sharpMenuConstant_eq_sSup_canonicalCoeffValues {K : ℕ} (hK : 0 < K)
    {s : ℝ} (hs : 1 ≤ s) :
    sharpMenuConstant K s = sSup (canonicalCoeffValues K s) := by
  apply le_antisymm
  · apply sharpMenuConstant_le_of_bound hK
    intro Ar
    refine menuMeanBound_of_fin (K := K) (s := s)
      (c := sSup (canonicalCoeffValues K s)) ?_ Ar
    apply menuMeanBound_of_coeffBound
    intro t ht hcard q hq
    exact le_csSup (bddAbove_canonicalCoeffValues hs)
      ⟨t, q, ht, hcard, hq, rfl⟩
  · apply csSup_le (nonempty_canonicalCoeffValues hK s)
    intro c hc
    obtain ⟨t, q, ht, hcard, hq, hEq⟩ := hc
    rw [← hEq]
    exact coeffSum_le_of_menuMeanBound ht hcard hq
      (menuMeanBound_fin_sharpMenuConstant hs)

/-- Every canonical positive coefficient sum is a lower bound for the sharp
constant, with the budget and exponent hypotheses made explicit. -/
lemma coeffSum_le_sharpMenuConstant_canonical {K : ℕ} (hK : 0 < K)
    {s : ℝ} (hs : 1 ≤ s) {t : Finset (Fin K)} (ht : t.Nonempty)
    {q : Fin K → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    coeffSum t s q ≤ sharpMenuConstant K s := by
  rw [sharpMenuConstant_eq_sSup_canonicalCoeffValues hK hs]
  apply le_csSup (bddAbove_canonicalCoeffValues hs)
  exact ⟨t, q, ht, by simpa using t.card_le_univ, hq, rfl⟩

/-- The existing rational `(1,3,3)` witness, expressed using `coeffSum`. -/
lemma ratioWitnessQ_coeffSum :
    coeffSum (Finset.univ : Finset (Fin 3)) 3
      SafeAgents.Rough.Cap3.Symmetry.ratioWitnessQ = 419 / 319 := by
  simpa [coeffSum] using SafeAgents.Rough.Cap3.Symmetry.ratioWitnessQ_coeffSum

/-- The exact rational witness value is a canonical coefficient value. -/
lemma ratioWitness_mem_canonicalCoeffValues :
    (419 / 319 : ℝ) ∈ canonicalCoeffValues 3 3 := by
  refine ⟨Finset.univ, SafeAgents.Rough.Cap3.Symmetry.ratioWitnessQ,
    ⟨0, by simp⟩, by simp, ?_, ratioWitnessQ_coeffSum⟩
  intro a _
  exact SafeAgents.Rough.Cap3.Symmetry.ratioWitnessQ_pos a

/-- Lower endpoints for an explicit normalized box containing `(1,3,3)`. -/
def certificateLo : Fin 3 → ℝ := fun _ => 1

/-- Upper endpoints for an explicit normalized box containing `(1,3,3)`. -/
def certificateHi : Fin 3 → ℝ := fun i => if i = 0 then 1 else 3

/-- The rational witness belongs to the explicit compact normalized box. -/
lemma ratioWitness_mem_certificateBox :
    SafeAgents.Rough.Cap3.Symmetry.ratioWitnessQ ∈
      normalizedCoordinateBox 0 certificateLo certificateHi := by
  constructor
  · intro i
    fin_cases i <;>
      norm_num [certificateLo, certificateHi,
        SafeAgents.Rough.Cap3.Symmetry.ratioWitnessQ]
  · norm_num [SafeAgents.Rough.Cap3.Symmetry.ratioWitnessQ]

/-- On the explicit compact normalized box, the maximum is at least the exact
rational value `419 / 319`. -/
theorem exists_max_certificateBox :
    ∃ q ∈ normalizedCoordinateBox 0 certificateLo certificateHi,
      IsMaxOn (coeffSum (Finset.univ : Finset (Fin 3)) 3)
        (normalizedCoordinateBox 0 certificateLo certificateHi) q ∧
      (419 / 319 : ℝ) ≤ coeffSum (Finset.univ : Finset (Fin 3)) 3 q := by
  obtain ⟨q, hq, hmax⟩ := exists_max_coeffSum_normalizedCoordinateBox
    (Finset.univ : Finset (Fin 3)) ⟨0, by simp⟩ 3
    (a₀ := 0) (lo := certificateLo) (hi := certificateHi)
    (by intro a _; norm_num [certificateLo])
    (by norm_num [certificateLo])
    (by intro a; fin_cases a <;> norm_num [certificateLo, certificateHi])
  refine ⟨q, hq, hmax, ?_⟩
  have hle := hmax ratioWitness_mem_certificateBox
  change coeffSum (Finset.univ : Finset (Fin 3)) 3
    SafeAgents.Rough.Cap3.Symmetry.ratioWitnessQ ≤
      coeffSum (Finset.univ : Finset (Fin 3)) 3 q at hle
  rwa [ratioWitnessQ_coeffSum] at hle

end SafeAgents.Rough.Cap3.VariationalM10

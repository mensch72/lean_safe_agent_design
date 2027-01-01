import Trial.Rules.RoughEven
import Trial.Rules.RoughPacedEven
import Trial.Rules.RoughMenuNormalize

/-!
# The exact finite-menu constant at exponent one

At `s = 1`, `tiltedMean` is the harmonic mean.  Inverses preserve the input
error, so the inverse-sum form gives error factor one directly.  A singleton
menu scaled from one to two shows that no smaller factor can work.
-/

namespace SafeAgents.Rough.Cap3.HarmonicM10

open Finset
open SafeAgents SafeAgents.Rough

/-- At exponent one, the tilted mean is the harmonic mean. -/
lemma tiltedMean_one_eq_harmonic {A : Type} (t : Finset A) (q : A → ℝ) :
    tiltedMean t 1 q = (t.card : ℝ) / ∑ a ∈ t, (q a)⁻¹ := by
  simp [tiltedMean, Real.rpow_neg_one]

/-- The harmonic-mean form preserves the input error with factor exactly one. -/
lemma tiltedMean_upto_one {A : Type} {t : Finset A} (ht : t.Nonempty)
    {b : ℝ} {q q' : A → ℝ} (hq : ∀ a ∈ t, 0 < q a)
    (hq' : ∀ a ∈ t, 0 < q' a) (h : ∀ a ∈ t, Upto b (q a) (q' a)) :
    Upto b (tiltedMean t 1 q) (tiltedMean t 1 q') := by
  rw [tiltedMean_one_eq_harmonic t q, tiltedMean_one_eq_harmonic t q']
  have hcard : 0 < (t.card : ℝ) := by
    exact_mod_cast card_pos.2 ht
  have hsum : 0 < ∑ a ∈ t, (q a)⁻¹ :=
    sum_pos (fun a ha => inv_pos.2 (hq a ha)) ht
  have hsum' : 0 < ∑ a ∈ t, (q' a)⁻¹ :=
    sum_pos (fun a ha => inv_pos.2 (hq' a ha)) ht
  have hnum : Upto 0 (t.card : ℝ) (t.card : ℝ) := upto_self le_rfl hcard.le
  have hden : Upto b (∑ a ∈ t, (q a)⁻¹) (∑ a ∈ t, (q' a)⁻¹) := by
    apply upto_sum
    intro a ha
    simpa [Real.rpow_neg_one] using
      (h a ha).rpow_any (hq a ha) (hq' a ha) (-1)
  simpa using hnum.ratio hden hcard hcard hsum hsum'

/-- Factor one is a valid menu-mean bound at exponent one, for every action
budget and every action type. -/
lemma menuMeanBound_one (Ar : Type) (K : ℕ) : MenuMeanBound Ar K 1 1 := by
  intro t ht _ b q q' hq hq' h
  simpa using tiltedMean_upto_one ht hq hq' h

/-- On a singleton, the exponent-one tilted mean is the value itself. -/
lemma tiltedMean_singleton_one {A : Type} (a : A) {q : A → ℝ} :
    tiltedMean {a} 1 q = q a := by
  rw [tiltedMean_one_eq_harmonic]
  simp

/-- Every admissible exponent-one factor is at least one.  The witness is a
singleton menu whose value changes from one to two, an input error of one bit. -/
lemma one_le_of_menuMeanBound_one {Ar : Type} [Nonempty Ar] {K : ℕ}
    (hK : 0 < K) {c : ℝ} (h : MenuMeanBound Ar K 1 c) : 1 ≤ c := by
  classical
  let a : Ar := Classical.choice (inferInstance : Nonempty Ar)
  let q : Ar → ℝ := fun _ => 1
  let q' : Ar → ℝ := fun _ => 2
  have ht : ({a} : Finset Ar).Nonempty := singleton_nonempty a
  have hcard : ({a} : Finset Ar).card ≤ K := by
    simp only [card_singleton]
    exact hK
  have hup : ∀ b ∈ ({a} : Finset Ar), Upto (1 : ℝ) (q b) (q' b) := by
    intro b hb
    rw [mem_singleton.1 hb]
    simp only [q, q']
    rw [upto_iff (by norm_num) (by norm_num)]
    norm_num [Real.logb_self_eq_one one_lt_two]
  have hout := h ht hcard (b := (1 : ℝ)) (q := q) (q' := q')
    (fun b _ => by simp [q]) (fun b _ => by simp [q']) hup
  have hmean : tiltedMean ({a} : Finset Ar) 1 q = 1 := by
    rw [tiltedMean_singleton_one a]
  have hmean' : tiltedMean ({a} : Finset Ar) 1 q' = 2 := by
    rw [tiltedMean_singleton_one a]
  rw [hmean, hmean', mul_one] at hout
  have hlog := (upto_iff (show 0 < (1 : ℝ) by norm_num)
    (show 0 < (2 : ℝ) by norm_num)).1 hout
  rw [Real.logb_one, Real.logb_self_eq_one one_lt_two] at hlog
  norm_num at hlog
  exact hlog

/-- At exponent one, the admissible finite-menu factors are exactly those at
least one (provided the action type and budget are nonempty). -/
lemma menuMeanBound_one_iff {Ar : Type} [Nonempty Ar] {K : ℕ}
    (hK : 0 < K) {c : ℝ} : MenuMeanBound Ar K 1 c ↔ 1 ≤ c := by
  constructor
  · exact one_le_of_menuMeanBound_one hK
  · intro hc
    exact MenuNormalize.menuMeanBound_mono_factor hc (menuMeanBound_one Ar K)

/-- **The sharp three-action scalar constant at `s = 1` is exactly one.** -/
lemma menuMeanBound_fin_three_one_iff {c : ℝ} :
    MenuMeanBound (Fin 3) 3 1 c ↔ 1 ≤ c :=
  menuMeanBound_one_iff (by norm_num)

/-- Factor one is valid and is a lower bound for every valid factor on the
canonical three-action menu. -/
lemma sharp_menuMeanBound_fin_three_one :
    MenuMeanBound (Fin 3) 3 1 1 ∧
      ∀ c : ℝ, MenuMeanBound (Fin 3) 3 1 c → 1 ≤ c := by
  refine ⟨menuMeanBound_one (Fin 3) 3, fun c hc => ?_⟩
  exact (menuMeanBound_fin_three_one_iff.1 hc)

end SafeAgents.Rough.Cap3.HarmonicM10

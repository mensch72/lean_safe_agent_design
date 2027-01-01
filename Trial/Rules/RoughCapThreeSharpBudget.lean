import Trial.Rules.RoughFiniteMenuCap
import Trial.Rules.RoughMenuNormalize
import Trial.Rules.RoughTripleMenu

/-!
# Sharp universal menu constants and their budget structure

The sharp constant is the infimum of all coefficients giving a `MenuMeanBound`
for every action type.  Using all action types, rather than the changing type
`Fin K`, makes monotonicity in the menu budget immediate.  Singleton menus give
the exact budget-one value, and the existing three-action finite-difference
witness gives an explicit lower bound at every larger budget.
-/

namespace SafeAgents.Rough.Cap3.SharpBudget

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.TripleMenu SafeAgents.Rough.ExactSupremum

/-- A coefficient is universally admissible when it works for every action type. -/
def UniversalMenuBound (K : ℕ) (s c : ℝ) : Prop :=
  ∀ Ar : Type, MenuMeanBound Ar K s c

/-- The sharp universal finite-menu constant, as an infimum of admissible coefficients. -/
noncomputable def sharpMenuConstant (K : ℕ) (s : ℝ) : ℝ :=
  sInf {c : ℝ | UniversalMenuBound K s c}

private lemma one_le_of_upto_one_two {e : ℝ} (h : Upto e 1 2) : 1 ≤ e := by
  by_contra! he
  have hpow : (2 : ℝ) ^ e < 2 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) he
  have hle : (2 : ℝ) ≤ 2 ^ e := by simpa using h.2
  exact (not_le_of_gt hpow) hle

/-- Every nonvacuous universal menu bound has coefficient at least one.
The singleton menu with values `1` and `2` forces this, independently of `s`. -/
lemma one_le_of_universalMenuBound {K : ℕ} (hK : 0 < K) {s c : ℝ}
    (h : UniversalMenuBound K s c) : 1 ≤ c := by
  let a : Fin K := ⟨0, hK⟩
  have hout := h (Fin K) (t := {a}) (by simp) (by simp only [card_singleton]; exact hK)
    (b := 1) (q := fun _ => 1) (q' := fun _ => 2)
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ _ => by norm_num [Upto])
  have hout' : Upto (c * 1) 1 2 := by
    simpa [m10_tiltedMean_singleton] using hout
  exact one_le_of_upto_one_two (by simpa using hout')

lemma universalMenuBound_nonempty (K : ℕ) {s : ℝ} (hs : 1 ≤ s) :
    {c : ℝ | UniversalMenuBound K s c}.Nonempty := by
  refine ⟨cardFactor K s, ?_⟩
  intro Ar
  exact menuMeanBound_cardFactor Ar hs

lemma universalMenuBound_bddBelow {K : ℕ} (hK : 0 < K) (s : ℝ) :
    BddBelow {c : ℝ | UniversalMenuBound K s c} := by
  refine ⟨1, ?_⟩
  intro c hc
  exact one_le_of_universalMenuBound hK hc

/-- The infimum is itself universally admissible.  Homogeneity in the input
error makes this a direct division argument when `b > 0`, not a limit argument. -/
lemma universalMenuBound_sharpMenuConstant {K : ℕ} {s : ℝ} (hs : 1 ≤ s) :
    UniversalMenuBound K s (sharpMenuConstant K s) := by
  classical
  intro Ar t ht hcard b q q' hq hq' hup
  have hb : 0 ≤ b := by
    obtain ⟨a, ha⟩ := ht
    exact (abs_nonneg _).trans ((upto_iff (hq a ha) (hq' a ha)).1 (hup a ha))
  have hx : 0 < tiltedMean t s q := tiltedMean_pos_of_positive ht hq
  have hy : 0 < tiltedMean t s q' := tiltedMean_pos_of_positive ht hq'
  rw [upto_iff hx hy]
  by_cases hb0 : b = 0
  · subst b
    obtain ⟨d, hd⟩ := universalMenuBound_nonempty K hs
    have hout := hd Ar ht hcard hq hq' hup
    have hlog := (upto_iff hx hy).1 hout
    simpa using hlog
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    apply (div_le_iff₀ hbpos).1
    apply le_csInf (universalMenuBound_nonempty K hs)
    intro d hd
    have hout := hd Ar ht hcard hq hq' hup
    have hlog := (upto_iff hx hy).1 hout
    exact (div_le_iff₀ hbpos).2 hlog

/-- Admissibility is exactly dominance of the sharp constant. -/
lemma universalMenuBound_iff_sharpMenuConstant_le {K : ℕ} (hK : 0 < K)
    {s c : ℝ} (hs : 1 ≤ s) :
    UniversalMenuBound K s c ↔ sharpMenuConstant K s ≤ c := by
  constructor
  · intro h
    exact csInf_le (universalMenuBound_bddBelow hK s) h
  · intro hc Ar
    exact menuMeanBound_mono_factor hc
      ((universalMenuBound_sharpMenuConstant hs) Ar)

/-- The same least-coefficient characterization on the canonical action type `Fin K`. -/
lemma menuMeanBound_fin_iff_sharpMenuConstant_le {K : ℕ} (hK : 0 < K)
    {s c : ℝ} (hs : 1 ≤ s) :
    MenuMeanBound (Fin K) K s c ↔ sharpMenuConstant K s ≤ c := by
  constructor
  · intro h
    apply (universalMenuBound_iff_sharpMenuConstant_le hK hs).1
    exact menuMeanBound_forall_iff_fin.2 h
  · intro h
    apply menuMeanBound_forall_iff_fin.1
    exact (universalMenuBound_iff_sharpMenuConstant_le hK hs).2 h

/-- The sharp constant itself gives a canonical finite-menu bound. -/
lemma menuMeanBound_fin_sharpMenuConstant {K : ℕ} {s : ℝ} (hs : 1 ≤ s) :
    MenuMeanBound (Fin K) K s (sharpMenuConstant K s) :=
  menuMeanBound_forall_iff_fin.1 (universalMenuBound_sharpMenuConstant hs)

/-- Any universally admissible coefficient is an upper bound for the sharp constant. -/
lemma sharpMenuConstant_le_of_bound {K : ℕ} (hK : 0 < K) {s c : ℝ}
    (h : UniversalMenuBound K s c) : sharpMenuConstant K s ≤ c := by
  exact csInf_le (universalMenuBound_bddBelow hK s) h

/-- A common lower bound for all admissible coefficients bounds the sharp constant below. -/
lemma le_sharpMenuConstant_of_lowerBound {K : ℕ} {s c : ℝ} (hs : 1 ≤ s)
    (h : ∀ d : ℝ, UniversalMenuBound K s d → c ≤ d) :
    c ≤ sharpMenuConstant K s := by
  exact le_csInf (universalMenuBound_nonempty K hs) h

lemma one_le_sharpMenuConstant {K : ℕ} (hK : 0 < K) {s : ℝ} (hs : 1 ≤ s) :
    1 ≤ sharpMenuConstant K s := by
  apply le_sharpMenuConstant_of_lowerBound hs
  intro d hd
  exact one_le_of_universalMenuBound hK hd

lemma sharpMenuConstant_le_cardFactor {K : ℕ} (hK : 0 < K) {s : ℝ} (hs : 1 ≤ s) :
    sharpMenuConstant K s ≤ cardFactor K s := by
  apply sharpMenuConstant_le_of_bound hK
  intro Ar
  exact menuMeanBound_cardFactor Ar hs

lemma cardFactor_at_one (K : ℕ) : cardFactor K 1 = 1 := by
  norm_num [cardFactor]

/-- At exponent one the sharp constant is exactly one for every positive budget. -/
lemma sharpMenuConstant_at_one {K : ℕ} (hK : 0 < K) :
    sharpMenuConstant K 1 = 1 := by
  apply le_antisymm
  · have h := sharpMenuConstant_le_cardFactor (K := K) hK (s := 1) le_rfl
    rwa [cardFactor_at_one K] at h
  · exact one_le_sharpMenuConstant hK le_rfl

/-- The sharp universal constant is monotone in the action budget. -/
lemma sharpMenuConstant_mono {K L : ℕ} (hK : 0 < K) (hKL : K ≤ L) {s : ℝ}
    (hs : 1 ≤ s) : sharpMenuConstant K s ≤ sharpMenuConstant L s := by
  unfold sharpMenuConstant
  apply csInf_le_csInf (universalMenuBound_bddBelow hK s)
    (universalMenuBound_nonempty L hs)
  intro c hc
  intro Ar
  exact menuMeanBound_mono_budget hKL (hc Ar)

/-- If a coefficient itself is impossible, it is a lower bound for the infimum. -/
lemma le_sharpMenuConstant_of_not_bound {K : ℕ} {s c : ℝ} (hs : 1 ≤ s)
    (hno : ¬ UniversalMenuBound K s c) : c ≤ sharpMenuConstant K s := by
  apply le_sharpMenuConstant_of_lowerBound hs
  intro d hd
  by_contra! hdc
  apply hno
  intro Ar
  exact menuMeanBound_mono_factor hdc.le (hd Ar)

/-- If every coefficient strictly below `c` is impossible, then `c` is still a
lower bound for the infimum (equality at `c` need not be impossible). -/
lemma le_sharpMenuConstant_of_forall_lt_not_bound {K : ℕ} {s c : ℝ} (hs : 1 ≤ s)
    (hno : ∀ d < c, ¬ UniversalMenuBound K s d) : c ≤ sharpMenuConstant K s := by
  apply le_sharpMenuConstant_of_lowerBound hs
  intro d hd
  by_contra! hdc
  exact hno d hdc hd

/-- The exact two-action cap remains a lower bound at every budget at least three. -/
lemma yStar_half_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    yStar / 2 ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_not_bound (by norm_num : (1 : ℝ) ≤ 2)
  intro h
  exact not_menuMeanBound_fin_exactCap hK (h (Fin K))

/-- The exact base-two logarithmic ratio of the existing three-action witness. -/
noncomputable def tripleLogRatio : ℝ := Real.logb 2 (43 / 18)

/-- No smaller coefficient can accommodate the explicit three-action finite difference. -/
lemma not_menuMeanBound_three_of_lt_tripleLogRatio {c : ℝ}
    (hc : c < tripleLogRatio) : ¬ MenuMeanBound (Fin 3) 3 2 c := by
  intro h
  have hout := h (t := (Finset.univ : Finset (Fin 3))) (by exact ⟨0, by simp⟩)
    (by simp) (b := 1) (q := tripleQ) (q' := tripleQ')
    (fun i _ => tripleQ_pos i) (fun i _ => tripleQ'_pos i)
    (fun i _ => triple_input_upto i)
  rw [tripleMean_eq, tripleMean'_eq] at hout
  have hfrac : (43 / 18 : ℝ) ≤ (2 : ℝ) ^ (c * 1) := by
    rw [show (43 / 18 : ℝ) = (4 / 3) / (24 / 43) by norm_num]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 24 / 43)).2
    simpa using hout.1
  have hpow : (2 : ℝ) ^ (c * 1) < 43 / 18 := by
    rw [mul_one]
    calc
      (2 : ℝ) ^ c < 2 ^ tripleLogRatio :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two hc
      _ = 43 / 18 := by
        rw [tripleLogRatio, Real.rpow_logb two_pos (by norm_num) (by norm_num)]
  exact (not_le_of_gt hpow) hfrac

/-- The finite-difference witness gives its exact logarithmic ratio as a lower
bound for the sharp constant at every budget at least three. -/
lemma tripleLogRatio_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    tripleLogRatio ≤ sharpMenuConstant K 2 := by
  apply le_sharpMenuConstant_of_forall_lt_not_bound (by norm_num : (1 : ℝ) ≤ 2)
  intro d hd hbound
  apply not_menuMeanBound_three_of_lt_tripleLogRatio hd
  exact menuMeanBound_mono_budget hK (hbound (Fin 3))

/-- The logarithmic witness is strictly stronger than the two-action cap. -/
lemma yStar_half_lt_tripleLogRatio : yStar / 2 < tripleLogRatio := by
  rw [tripleLogRatio, Real.lt_logb_iff_rpow_lt one_lt_two
    (by norm_num : (0 : ℝ) < 43 / 18)]
  calc
    (2 : ℝ) ^ (yStar / 2) < 2 ^ (6 / 5 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (by linarith [yStar_lt_twelve_div_five])
    _ < 43 / 18 := two_rpow_six_div_five_lt

lemma yStar_half_lt_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    yStar / 2 < sharpMenuConstant K 2 :=
  yStar_half_lt_tripleLogRatio.trans_le (tripleLogRatio_le_sharpMenuConstant hK)

/-- A rational power certificate for the three-action witness. -/
lemma two_rpow_five_div_four_lt : (2 : ℝ) ^ (5 / 4 : ℝ) < 43 / 18 := by
  have h : (2 : ℝ) ^ (5 / 4 : ℝ) = ((2 : ℝ) ^ 5) ^ (4⁻¹ : ℝ) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 5 (4⁻¹ : ℝ)]
    congr 1
  rw [h, Real.rpow_inv_lt_iff_of_pos (by positivity) (by norm_num)
    (by norm_num : (0 : ℝ) < 4)]
  norm_num [Real.rpow_natCast]

lemma five_div_four_lt_tripleLogRatio : (5 / 4 : ℝ) < tripleLogRatio := by
  rw [tripleLogRatio, Real.lt_logb_iff_rpow_lt one_lt_two
    (by norm_num : (0 : ℝ) < 43 / 18)]
  exact two_rpow_five_div_four_lt

/-- A closer rational power certificate for the same finite-difference witness. -/
lemma two_rpow_54_div_43_lt : (2 : ℝ) ^ (54 / 43 : ℝ) < 43 / 18 := by
  have h : (2 : ℝ) ^ (54 / 43 : ℝ) = ((2 : ℝ) ^ 54) ^ (43⁻¹ : ℝ) := by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 54 (43⁻¹ : ℝ)]
    congr 1
  rw [h, Real.rpow_inv_lt_iff_of_pos (by positivity) (by norm_num)
    (by norm_num : (0 : ℝ) < 43)]
  norm_num [Real.rpow_natCast]

lemma fiftyFour_div_43_lt_tripleLogRatio : (54 / 43 : ℝ) < tripleLogRatio := by
  rw [tripleLogRatio, Real.lt_logb_iff_rpow_lt one_lt_two
    (by norm_num : (0 : ℝ) < 43 / 18)]
  exact two_rpow_54_div_43_lt

lemma fiftyFour_div_43_lt_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (54 / 43 : ℝ) < sharpMenuConstant K 2 :=
  fiftyFour_div_43_lt_tripleLogRatio.trans_le (tripleLogRatio_le_sharpMenuConstant hK)

/-- The explicit rational coefficient `54/43` is not a valid three-action bound. -/
lemma not_universalMenuBound_54_div_43 {K : ℕ} (hK : 3 ≤ K) :
    ¬ UniversalMenuBound K 2 (54 / 43) := by
  intro h
  have hle := sharpMenuConstant_le_of_bound (K := K) (by omega) h
  linarith [fiftyFour_div_43_lt_sharpMenuConstant hK]

/-- Canonical finite-menu form of the explicit rational counterexample. -/
lemma not_menuMeanBound_fin_54_div_43 {K : ℕ} (hK : 3 ≤ K) :
    ¬ MenuMeanBound (Fin K) K 2 (54 / 43) := by
  intro h
  have hle := (menuMeanBound_fin_iff_sharpMenuConstant_le (K := K)
    (by omega) (by norm_num : (1 : ℝ) ≤ 2)).1 h
  linarith [fiftyFour_div_43_lt_sharpMenuConstant hK]

/-- A completely rational lower bound for the sharp three-action finite-difference constant. -/
lemma five_div_four_lt_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) :
    (5 / 4 : ℝ) < sharpMenuConstant K 2 :=
  five_div_four_lt_tripleLogRatio.trans_le (tripleLogRatio_le_sharpMenuConstant hK)

/-- At budget one every nonempty menu is a singleton, so coefficient one is valid for every `s`. -/
lemma universalMenuBound_one (s : ℝ) : UniversalMenuBound 1 s 1 := by
  classical
  intro Ar t ht hcard b q q' hq hq' hup
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp
    (le_antisymm hcard (Finset.card_pos.mpr ht))
  have ha : a ∈ ({a} : Finset Ar) := by simp
  rw [m10_tiltedMean_singleton (hq a ha), m10_tiltedMean_singleton (hq' a ha)]
  simpa using hup a ha

/-- The exact sharp universal constant at budget one is one, without any hypothesis on `s`. -/
lemma sharpMenuConstant_one (s : ℝ) : sharpMenuConstant 1 s = 1 := by
  apply le_antisymm
  · exact sharpMenuConstant_le_of_bound (by norm_num) (universalMenuBound_one s)
  · apply le_csInf ⟨1, universalMenuBound_one s⟩
    intro c hc
    exact one_le_of_universalMenuBound (by norm_num) hc

/-- The restriction of `MenuMeanBound` to pairs of constant input vectors on each menu. -/
def UniformMenuBound (Ar : Type) (K : ℕ) (s c : ℝ) : Prop :=
  ∀ {t : Finset Ar} (ht : t.Nonempty) (hcard : t.card ≤ K) {b x y : ℝ},
    0 < x → 0 < y → Upto b x y →
      Upto (c * b) (tiltedMean t s (fun _ => x)) (tiltedMean t s (fun _ => y))

/-- Uniform-menu bounds simultaneously for all action types. -/
def UniversalUniformMenuBound (K : ℕ) (s c : ℝ) : Prop :=
  ∀ Ar : Type, UniformMenuBound Ar K s c

/-- The sharp constant for the constant-input restriction. -/
noncomputable def sharpUniformMenuConstant (K : ℕ) (s : ℝ) : ℝ :=
  sInf {c : ℝ | UniversalUniformMenuBound K s c}

/-- On a nonempty constant menu the tilted mean is the common value, for every exponent. -/
lemma tiltedMean_const {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) {s x : ℝ} (hx : 0 < x) :
    tiltedMean t s (fun _ => x) = x := by
  have hcard : (t.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ht).ne'
  have hpow : x ^ (-s) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  rw [tiltedMean]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have h : x ^ (1 - s) = x * x ^ (-s) := by
    rw [show 1 - s = 1 + (-s) by ring, Real.rpow_add hx, Real.rpow_one]
  rw [h]
  field_simp

/-- Coefficient one works on all constant-input menus, at every budget and exponent. -/
lemma universalUniformMenuBound_one (K : ℕ) (s : ℝ) :
    UniversalUniformMenuBound K s 1 := by
  classical
  intro Ar t ht hcard b x y hx hy hxy
  rw [tiltedMean_const ht hx, tiltedMean_const ht hy]
  simpa using hxy

/-- Constant-input menu bounds are monotone in their coefficient. -/
lemma uniformMenuBound_mono_factor {Ar : Type} {K : ℕ} {s c d : ℝ}
    (hcd : c ≤ d) (h : UniformMenuBound Ar K s c) :
    UniformMenuBound Ar K s d := by
  classical
  intro t ht hcard b x y hx hy hxy
  have hb : 0 ≤ b := (abs_nonneg _).trans ((upto_iff hx hy).1 hxy)
  have hout := h (t := t) ht hcard (b := b) (x := x) (y := y) hx hy hxy
  rw [tiltedMean_const ht hx, tiltedMean_const ht hy] at hout ⊢
  exact hout.mono hx.le hy.le (mul_le_mul_of_nonneg_right hcd hb)

/-- Every full menu bound restricts to a constant-input menu bound. -/
lemma UniversalMenuBound.uniform {K : ℕ} {s c : ℝ}
    (h : UniversalMenuBound K s c) : UniversalUniformMenuBound K s c := by
  classical
  intro Ar t ht hcard b x y hx hy hxy
  exact h Ar ht hcard (q := fun _ => x) (q' := fun _ => y)
    (fun _ _ => hx) (fun _ _ => hy) (fun _ _ => hxy)

/-- A singleton with values `1` and `2` also forces coefficient at least one
in the constant-input restriction. -/
lemma one_le_of_universalUniformMenuBound {K : ℕ} (hK : 0 < K) {s c : ℝ}
    (h : UniversalUniformMenuBound K s c) : 1 ≤ c := by
  let a : Fin K := ⟨0, hK⟩
  have hout := h (Fin K) (t := {a}) (by simp) (by simp only [card_singleton]; exact hK)
    (b := 1) (x := 1) (y := 2) (by norm_num) (by norm_num) (by norm_num [Upto])
  have hout' : Upto (c * 1) 1 2 := by
    simpa [m10_tiltedMean_singleton] using hout
  exact one_le_of_upto_one_two (by simpa using hout')

/-- For a positive budget, universal constant-input bounds are exactly the
coefficients at least one. -/
lemma universalUniformMenuBound_iff {K : ℕ} (hK : 0 < K) {s c : ℝ} :
    UniversalUniformMenuBound K s c ↔ 1 ≤ c := by
  constructor
  · exact one_le_of_universalUniformMenuBound hK
  · intro hc Ar
    exact uniformMenuBound_mono_factor hc ((universalUniformMenuBound_one K s) Ar)

/-- The sharp constant-input value is exactly one at every positive budget and every `s`. -/
lemma sharpUniformMenuConstant_eq_one {K : ℕ} (hK : 0 < K) (s : ℝ) :
    sharpUniformMenuConstant K s = 1 := by
  have hset : {c : ℝ | UniversalUniformMenuBound K s c} = Set.Ici 1 := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_Ici]
    exact universalUniformMenuBound_iff hK
  rw [sharpUniformMenuConstant, hset]
  simp

end SafeAgents.Rough.Cap3.SharpBudget

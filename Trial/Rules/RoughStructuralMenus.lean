import Trial.Rules.RoughTripleMenu

/-!
# Structural reductions and obstructions for finite rough menus
-/

namespace SafeAgents.Rough.SupportMultiplicity

open SafeAgents.Rough SafeAgents.Rough.TripleMenu
open scoped Real
open Finset

/-- A menu with `m` copies of `x` followed by `n` copies of `y`. -/
def twoValueQ (m n : ℕ) (x y : ℝ) : Fin (m + n) → ℝ :=
  Fin.addCases (fun _ => x) (fun _ => y)

/-- A two-value menu reduces exactly to a scalar formula with integer multiplicities. -/
lemma tiltedMean_twoValueQ (m n : ℕ) (s x y : ℝ) :
    tiltedMean Finset.univ s (twoValueQ m n x y) =
      ((m : ℝ) * x ^ (1 - s) + (n : ℝ) * y ^ (1 - s)) /
        ((m : ℝ) * x ^ (-s) + (n : ℝ) * y ^ (-s)) := by
  rw [tiltedMean, Fin.sum_univ_add, Fin.sum_univ_add]
  simp [twoValueQ, nsmul_eq_mul]

/-- The numerator power is the count times the denominator power. -/
lemma rpow_one_sub_eq_mul_rpow_neg {x s : ℝ} (hx : 0 < x) :
    x ^ (1 - s) = x * x ^ (-s) := by
  rw [show 1 - s = 1 + (-s) by ring, Real.rpow_add hx, Real.rpow_one]

/-- A termwise lower bound for the counts gives the same bound after multiplying the
negative-power sum. -/
lemma lower_powersum_le {A : Type} [DecidableEq A] {t : Finset A}
    {s m : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (hm : ∀ a ∈ t, m ≤ q a) :
    m * (∑ a ∈ t, q a ^ (-s)) ≤ ∑ a ∈ t, q a ^ (1 - s) := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro a ha
  rw [rpow_one_sub_eq_mul_rpow_neg (hq a ha)]
  exact mul_le_mul_of_nonneg_right (hm a ha) (Real.rpow_pos_of_pos (hq a ha) _).le

/-- A termwise lower bound is strict after summation if it is strict at one action. -/
lemma lower_powersum_lt {A : Type} [DecidableEq A] {t : Finset A}
    {s m : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (hm : ∀ a ∈ t, m ≤ q a)
    (hex : ∃ a ∈ t, m < q a) :
    m * (∑ a ∈ t, q a ^ (-s)) < ∑ a ∈ t, q a ^ (1 - s) := by
  rw [Finset.mul_sum]
  apply sum_lt_sum
  · intro a ha
    rw [rpow_one_sub_eq_mul_rpow_neg (hq a ha)]
    exact mul_le_mul_of_nonneg_right (hm a ha) (Real.rpow_pos_of_pos (hq a ha) _).le
  · obtain ⟨a, ha, hlt⟩ := hex
    refine ⟨a, ha, ?_⟩
    rw [rpow_one_sub_eq_mul_rpow_neg (hq a ha)]
    exact mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos (hq a ha) _)

/-- A termwise upper bound for the counts bounds the numerator by the corresponding
multiple of the negative-power sum. -/
lemma upper_powersum_le {A : Type} [DecidableEq A] {t : Finset A}
    {s M : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (hM : ∀ a ∈ t, q a ≤ M) :
    (∑ a ∈ t, q a ^ (1 - s)) ≤ M * ∑ a ∈ t, q a ^ (-s) := by
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro a ha
  rw [rpow_one_sub_eq_mul_rpow_neg (hq a ha)]
  exact mul_le_mul_of_nonneg_right (hM a ha) (Real.rpow_pos_of_pos (hq a ha) _).le

/-- A termwise upper bound is strict after summation if it is strict at one action. -/
lemma upper_powersum_lt {A : Type} [DecidableEq A] {t : Finset A}
    {s M : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (hM : ∀ a ∈ t, q a ≤ M)
    (hex : ∃ a ∈ t, q a < M) :
    (∑ a ∈ t, q a ^ (1 - s)) < M * ∑ a ∈ t, q a ^ (-s) := by
  rw [Finset.mul_sum]
  apply sum_lt_sum
  · intro a ha
    rw [rpow_one_sub_eq_mul_rpow_neg (hq a ha)]
    exact mul_le_mul_of_nonneg_right (hM a ha) (Real.rpow_pos_of_pos (hq a ha) _).le
  · obtain ⟨a, ha, hlt⟩ := hex
    refine ⟨a, ha, ?_⟩
    rw [rpow_one_sub_eq_mul_rpow_neg (hq a ha)]
    exact mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos (hq a ha) _)

/-- Every termwise lower bound for the counts is a lower bound for their tilted mean. -/
lemma le_tiltedMean_of_forall_le {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) {s m : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (hm : ∀ a ∈ t, m ≤ q a) :
    m ≤ tiltedMean t s q := by
  have hD : 0 < ∑ a ∈ t, q a ^ (-s) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  unfold tiltedMean
  exact (le_div_iff₀ hD).2 (lower_powersum_le hq hm)

/-- A lower bound strict at one action is strictly below the tilted mean. -/
lemma lt_tiltedMean_of_exists_lt {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) {s m : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (hm : ∀ a ∈ t, m ≤ q a)
    (hex : ∃ a ∈ t, m < q a) :
    m < tiltedMean t s q := by
  have hD : 0 < ∑ a ∈ t, q a ^ (-s) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  unfold tiltedMean
  exact (lt_div_iff₀ hD).2 (lower_powersum_lt hq hm hex)

/-- Every termwise upper bound for the counts is an upper bound for their tilted mean. -/
lemma tiltedMean_le_of_forall_le {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) {s M : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (hM : ∀ a ∈ t, q a ≤ M) :
    tiltedMean t s q ≤ M := by
  have hD : 0 < ∑ a ∈ t, q a ^ (-s) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  unfold tiltedMean
  exact (div_le_iff₀ hD).2 (upper_powersum_le hq hM)

/-- An upper bound strict at one action is strictly above the tilted mean. -/
lemma tiltedMean_lt_of_exists_lt {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) {s M : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (hM : ∀ a ∈ t, q a ≤ M)
    (hex : ∃ a ∈ t, q a < M) :
    tiltedMean t s q < M := by
  have hD : 0 < ∑ a ∈ t, q a ^ (-s) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  unfold tiltedMean
  exact (div_lt_iff₀ hD).2 (upper_powersum_lt hq hM hex)

/-- A positive finite menu has positive tilted mean. -/
lemma tiltedMean_pos {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) {s : ℝ} {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    0 < tiltedMean t s q := by
  unfold tiltedMean
  exact div_pos
    (sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht)
    (sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht)

/-- Equality with a termwise lower endpoint forces every count on the menu to equal it. -/
lemma tiltedMean_eq_lower_iff {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) {s m : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (hm : ∀ a ∈ t, m ≤ q a) :
    tiltedMean t s q = m ↔ ∀ a ∈ t, q a = m := by
  constructor
  · intro heq a ha
    apply le_antisymm
    · by_contra h
      have hlt : m < q a := lt_of_not_ge h
      have hstrict : m < tiltedMean t s q :=
        lt_tiltedMean_of_exists_lt ht hq hm ⟨a, ha, hlt⟩
      rw [heq] at hstrict
      exact lt_irrefl _ hstrict
    · exact hm a ha
  · intro hall
    apply le_antisymm
    · apply tiltedMean_le_of_forall_le ht hq
      intro a ha
      rw [hall a ha]
    · exact le_tiltedMean_of_forall_le ht hq hm

/-- Equality with a termwise upper endpoint forces every count on the menu to equal it. -/
lemma tiltedMean_eq_upper_iff {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) {s M : ℝ} {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) (hM : ∀ a ∈ t, q a ≤ M) :
    tiltedMean t s q = M ↔ ∀ a ∈ t, q a = M := by
  constructor
  · intro heq a ha
    apply le_antisymm (hM a ha)
    by_contra h
    have hlt : q a < M := lt_of_not_ge h
    have hstrict : tiltedMean t s q < M :=
      tiltedMean_lt_of_exists_lt ht hq hM ⟨a, ha, hlt⟩
    rw [heq] at hstrict
    exact lt_irrefl _ hstrict
  · intro hall
    apply le_antisymm
    · exact tiltedMean_le_of_forall_le ht hq hM
    · apply le_tiltedMean_of_forall_le ht hq
      intro a ha
      rw [hall a ha]

/-- Relabeling actions by an equivalence leaves the tilted mean unchanged. -/
lemma tiltedMean_map_equiv {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (t : Finset A) (s : ℝ) (q : B → ℝ) :
    tiltedMean (t.map e.toEmbedding) s q = tiltedMean t s (q ∘ e) := by
  simp only [tiltedMean, Finset.sum_map, Function.comp_apply, Equiv.coe_toEmbedding]

/-- A common positive rescaling of all counts rescales their tilted mean by the same factor. -/
lemma tiltedMean_const_mul {A : Type} [DecidableEq A] {t : Finset A}
    (ht : t.Nonempty) {s : ℝ} {q : A → ℝ} {c : ℝ}
    (hc : 0 < c) (hq : ∀ a ∈ t, 0 < q a) :
    tiltedMean t s (fun a => c * q a) = c * tiltedMean t s q := by
  have hD : 0 < ∑ a ∈ t, q a ^ (-s) :=
    sum_pos (fun a ha => Real.rpow_pos_of_pos (hq a ha) _) ht
  have hpow (r : ℝ) : (∑ a ∈ t, (c * q a) ^ r) = c ^ r * ∑ a ∈ t, q a ^ r := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun a ha => Real.mul_rpow hc.le (hq a ha).le
  have hcr (r : ℝ) : c ^ r ≠ 0 := (Real.rpow_pos_of_pos hc r).ne'
  have hcpow : c ^ (1 - s) = c * c ^ (-s) := by
    rw [show 1 - s = 1 + (-s) by ring, Real.rpow_add hc, Real.rpow_one]
  unfold tiltedMean
  rw [hpow, hpow, hcpow]
  field_simp [hD.ne', hcr]

/-- Uniform menu-mean bounds are invariant under relabeling the action type. -/
theorem menuMeanBound_equiv {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) {K : ℕ} {s c : ℝ}
    (h : MenuMeanBound A K s c) : MenuMeanBound B K s c := by
  intro t ht hcard b q q' hq hq' hqq'
  let u := t.map e.symm.toEmbedding
  have hu : u.Nonempty := by
    obtain ⟨a, ha⟩ := ht
    exact ⟨e.symm a, by simp [u, ha]⟩
  have hucard : u.card ≤ K := by simpa [u] using hcard
  have hq_u : ∀ a ∈ u, 0 < (q ∘ e) a := by
    intro a ha
    change a ∈ t.map e.symm.toEmbedding at ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    simpa [Function.comp_def] using hq x hx
  have hq'_u : ∀ a ∈ u, 0 < (q' ∘ e) a := by
    intro a ha
    change a ∈ t.map e.symm.toEmbedding at ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    simpa [Function.comp_def] using hq' x hx
  have h_upto_u : ∀ a ∈ u, Upto b ((q ∘ e) a) ((q' ∘ e) a) := by
    intro a ha
    change a ∈ t.map e.symm.toEmbedding at ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    simpa [Function.comp_def] using hqq' x hx
  have hout := h hu hucard hq_u hq'_u h_upto_u
  have hue : u.map e.toEmbedding = t := by
    ext x
    simp [u]
  have hmean (r : B → ℝ) : tiltedMean u s (r ∘ e) = tiltedMean t s r := by
    rw [← tiltedMean_map_equiv e u s r, hue]
  rwa [hmean q, hmean q'] at hout

/-- The two-element submenu of the explicit three-action example. -/
lemma tripleQ_pairMean :
    tiltedMean ({0, 1} : Finset (Fin 3)) 2 tripleQ = 20 / 17 := by
  norm_num [tiltedMean, tripleQ, Real.rpow_neg, Real.rpow_natCast]

/-- The image of the full three-action menu and of its two-element submenu agree. -/
lemma tripleQ_support_eq :
    (Finset.univ.image tripleQ) = ({0, 1} : Finset (Fin 3)).image tripleQ := by
  ext x
  simp [tripleQ, Fin.exists_fin_succ]
  tauto

/-- Support alone does not determine a tilted mean: multiplicities change the power sums. -/
theorem tiltedMean_not_determined_by_support :
    ∃ (t u : Finset (Fin 3)) (q : Fin 3 → ℝ),
      t.Nonempty ∧ u.Nonempty ∧ t.image q = u.image q ∧
        tiltedMean t 2 q ≠ tiltedMean u 2 q := by
  refine ⟨Finset.univ, {0, 1}, tripleQ, ⟨0, by simp⟩, ⟨0, by simp⟩,
    tripleQ_support_eq, ?_⟩
  rw [tripleMean_eq, tripleQ_pairMean]
  norm_num

end SafeAgents.Rough.SupportMultiplicity

import Trial.Rules.RoughAccount
import Trial.Rules.RoughSharpVariance
import Trial.Rules.FleetChecker
import Trial.Rules.HierTeamArranged
import Trial.Rules.RoughLearn

open scoped Classical


namespace SafeAgents.FleetSharing

open Finset

noncomputable section

/-- Robot indices sorted by decreasing reported price. -/
def reportOrder {N : ℕ} (r : Fin N → ℝ) : List (Fin N) :=
  (List.ofFn fun i => i).mergeSort (fun i j => decide (r i ≥ r j))

lemma length_reportOrder {N : ℕ} (r : Fin N → ℝ) : (reportOrder r).length = N := by
  simp [reportOrder]

lemma nodup_reportOrder {N : ℕ} (r : Fin N → ℝ) : (reportOrder r).Nodup := by
  rw [reportOrder, List.nodup_mergeSort]
  exact List.nodup_ofFn_ofInjective Function.injective_id

lemma pairwise_reportOrder {N : ℕ} (r : Fin N → ℝ) :
    (reportOrder r).Pairwise (fun i j => r i ≥ r j) := by
  simpa [reportOrder] using
    (List.pairwise_mergeSort' (r := fun i j : Fin N => r i ≥ r j) (List.ofFn fun i => i))

/-- The robot at zero-based position `i` in the decreasing price order. -/
def orderGet {N : ℕ} (r : Fin N → ℝ) (i : Fin N) : Fin N :=
  (reportOrder r)[i.val]'(by simpa [reportOrder] using i.isLt)

lemma orderGet_mem {N : ℕ} (r : Fin N → ℝ) (i : Fin N) : orderGet r i ∈ reportOrder r := by
  exact List.getElem_mem _

lemma orderGet_rel {N : ℕ} (r : Fin N → ℝ) {i j : Fin N} (hij : i ≤ j) :
    r (orderGet r j) ≤ r (orderGet r i) := by
  let i' : Fin (reportOrder r).length := ⟨i.val, by simpa [reportOrder] using i.isLt⟩
  let j' : Fin (reportOrder r).length := ⟨j.val, by simpa [reportOrder] using j.isLt⟩
  have h := (pairwise_reportOrder r).rel_get_of_le (a := i') (b := j') (by exact hij)
  simpa only [orderGet, i', j', List.get_eq_getElem] using h

/-- The `(k+1)`-st largest report, with zero-based `k`. -/
def kthLargest {N : ℕ} (r : Fin N → ℝ) (k : Fin N) : ℝ := r (orderGet r k)

lemma countP_reportOrder {N : ℕ} (r : Fin N → ℝ) (p : Fin N → Prop) [DecidablePred p] :
    (reportOrder r).countP p = (Finset.univ.filter p).card := by
  rw [← (nodup_reportOrder r).card_eq_countP]
  congr 1
  ext i
  simp [reportOrder]

lemma exists_orderGet_of_mem_take {N : ℕ} {r : Fin N → ℝ} {a : Fin N} {n : ℕ}
    (ha : a ∈ (reportOrder r).take n) : ∃ i : Fin N, i.val < n ∧ orderGet r i = a := by
  rw [List.mem_take_iff_getElem] at ha
  obtain ⟨j, hj, hja⟩ := ha
  have hjN : j < N := by
    have h := lt_of_lt_of_le hj (Nat.min_le_right n (reportOrder r).length)
    simpa only [length_reportOrder] using h
  refine ⟨⟨j, hjN⟩, lt_of_lt_of_le hj (Nat.min_le_left _ _), ?_⟩
  simpa only [orderGet] using hja

lemma exists_orderGet_of_mem_drop {N : ℕ} {r : Fin N → ℝ} {a : Fin N} {n : ℕ}
    (ha : a ∈ (reportOrder r).drop n) : ∃ i : Fin N, n ≤ i.val ∧ orderGet r i = a := by
  rw [List.mem_drop_iff_getElem] at ha
  obtain ⟨j, hj, hja⟩ := ha
  have hji : n + j < N := by simpa only [length_reportOrder, Nat.add_comm] using hj
  refine ⟨⟨n + j, hji⟩, Nat.le_add_right n j, ?_⟩
  simpa only [orderGet] using hja

/-- A report is above `θ` at position `k` exactly when at least `k+1` reports are above `θ`. -/
lemma lt_kthLargest_iff {N : ℕ} (r : Fin N → ℝ) (k : Fin N) (θ : ℝ) :
    θ < kthLargest r k ↔ k.val + 1 ≤ (Finset.univ.filter fun i => θ < r i).card := by
  constructor
  · intro h
    have htake : ∀ a ∈ (reportOrder r).take (k.val + 1), θ < r a := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := exists_orderGet_of_mem_take ha
      have hik : i ≤ k := by
        apply Fin.le_def.mpr
        omega
      exact h.trans_le (orderGet_rel r hik)
    have hc : ((reportOrder r).take (k.val + 1)).countP (fun i => θ < r i) = k.val + 1 := by
      calc
        ((reportOrder r).take (k.val + 1)).countP (fun i => θ < r i) =
            ((reportOrder r).take (k.val + 1)).length := by
          apply List.countP_eq_length.mpr
          intro a ha
          exact decide_eq_true (htake a ha)
        _ = k.val + 1 := by
          simp only [List.length_take, length_reportOrder,
            Nat.min_eq_left (by omega : k.val + 1 ≤ N)]
    calc
      k.val + 1 = ((reportOrder r).take (k.val + 1)).countP (fun i => θ < r i) := hc.symm
      _ ≤ (reportOrder r).countP (fun i => θ < r i) := (List.take_sublist _ _).countP_le
      _ = (Finset.univ.filter fun i => θ < r i).card := countP_reportOrder r _
  · intro hcard
    by_contra hnot
    have hk : kthLargest r k ≤ θ := le_of_not_gt hnot
    have hdrop : ∀ a ∈ (reportOrder r).drop k.val, ¬θ < r a := by
      intro a ha hhigh
      obtain ⟨i, hi, rfl⟩ := exists_orderGet_of_mem_drop ha
      have hki : k ≤ i := Fin.le_def.mpr hi
      have hle : r (orderGet r i) ≤ θ := (orderGet_rel r hki).trans hk
      exact (not_lt_of_ge hle) hhigh
    have hc : ((reportOrder r).drop k.val).countP (fun i => θ < r i) = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      simp [hdrop a ha]
    have htotal : (reportOrder r).countP (fun i => θ < r i) =
        ((reportOrder r).take k.val).countP (fun i => θ < r i) := by
      conv_lhs => rw [← List.take_append_drop k.val (reportOrder r)]
      rw [List.countP_append, hc, add_zero]
    have hle : (Finset.univ.filter fun i => θ < r i).card ≤ k.val := by
      rw [← countP_reportOrder r, htotal]
      calc
        ((reportOrder r).take k.val).countP (fun i => θ < r i) ≤
            ((reportOrder r).take k.val).length := List.countP_le_length
        _ = k.val := by
          simp only [List.length_take, length_reportOrder,
            Nat.min_eq_left (by omega : k.val ≤ N)]
    omega

/-- A report is below `θ` at position `k` exactly when at least `N-k` reports are below `θ`. -/
lemma kthLargest_lt_iff {N : ℕ} (r : Fin N → ℝ) (k : Fin N) (θ : ℝ) :
    kthLargest r k < θ ↔ N - k.val ≤ (Finset.univ.filter fun i => r i < θ).card := by
  constructor
  · intro h
    have hdrop : ∀ a ∈ (reportOrder r).drop k.val, r a < θ := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := exists_orderGet_of_mem_drop ha
      have hki : k ≤ i := Fin.le_def.mpr hi
      exact (orderGet_rel r hki).trans_lt h
    have hc : ((reportOrder r).drop k.val).countP (fun i => r i < θ) = N - k.val := by
      calc
        ((reportOrder r).drop k.val).countP (fun i => r i < θ) =
            ((reportOrder r).drop k.val).length := by
          apply List.countP_eq_length.mpr
          intro a ha
          exact decide_eq_true (hdrop a ha)
        _ = N - k.val := by simp only [List.length_drop, length_reportOrder]
    calc
      N - k.val = ((reportOrder r).drop k.val).countP (fun i => r i < θ) := hc.symm
      _ ≤ (reportOrder r).countP (fun i => r i < θ) := (List.drop_sublist _ _).countP_le
      _ = (Finset.univ.filter fun i => r i < θ).card := countP_reportOrder r _
  · intro hcard
    by_contra hnot
    have hk : θ ≤ kthLargest r k := le_of_not_gt hnot
    have htake : ∀ a ∈ (reportOrder r).take (k.val + 1), ¬r a < θ := by
      intro a ha hlow
      obtain ⟨i, hi, rfl⟩ := exists_orderGet_of_mem_take ha
      have hik : i ≤ k := by
        apply Fin.le_def.mpr
        omega
      exact (not_lt_of_ge (hk.trans (orderGet_rel r hik))) hlow
    have hc : ((reportOrder r).take (k.val + 1)).countP (fun i => r i < θ) = 0 := by
      rw [List.countP_eq_zero]
      intro a ha
      simp [htake a ha]
    have htotal : (reportOrder r).countP (fun i => r i < θ) =
        ((reportOrder r).drop (k.val + 1)).countP (fun i => r i < θ) := by
      conv_lhs => rw [← List.take_append_drop (k.val + 1) (reportOrder r)]
      rw [List.countP_append, hc, zero_add]
    have hle : (Finset.univ.filter fun i => r i < θ).card ≤ N - (k.val + 1) := by
      rw [← countP_reportOrder r, htotal]
      calc
        ((reportOrder r).drop (k.val + 1)).countP (fun i => r i < θ) ≤
            ((reportOrder r).drop (k.val + 1)).length := List.countP_le_length
        _ = N - (k.val + 1) := by simp only [List.length_drop, length_reportOrder]
    omega

/-- Reports outside `L` lie in the honest interval `[p, p+e]`; reports in `L` are unrestricted. -/
def HonestReports {N : ℕ} (p e : ℝ) (L : Finset (Fin N)) (r : Fin N → ℝ) : Prop :=
  ∀ i, i ∉ L → p ≤ r i ∧ r i ≤ p + e

/-- The zero-based order statistic keeps the honest price interval under the two rank hypotheses. -/
theorem kthLargest_mem_honestInterval {N f : ℕ} {e p : ℝ} (r : Fin N → ℝ)
    (L : Finset (Fin N)) (k : Fin N) (hL : L.card ≤ f)
    (hh : HonestReports p e L r) (hupper : f ≤ k.val) (hlower : k.val + 1 ≤ N - f) :
    p ≤ kthLargest r k ∧ kthLargest r k ≤ p + e := by
  have hLN : L.card ≤ N := by
    simpa using Finset.card_le_card (Finset.subset_univ L)
  constructor
  · by_contra hnot
    have hk : kthLargest r k < p := lt_of_not_ge hnot
    have hcard := (kthLargest_lt_iff r k p).mp hk
    have hsub : (Finset.univ.filter fun i => r i < p) ⊆ L := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hiL
      exact (not_lt_of_ge (hh i hiL).1) hi
    have hle := (Finset.card_le_card hsub).trans hL
    omega
  · by_contra hnot
    have hk : p + e < kthLargest r k := lt_of_not_ge hnot
    have hcard := (lt_kthLargest_iff r k (p + e)).mp hk
    have hsub : (Finset.univ.filter fun i => p + e < r i) ⊆ L := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hiL
      exact (not_lt_of_ge (hh i hiL).2) hi
    have hle := (Finset.card_le_card hsub).trans hL
    omega

/-- The rank condition is exact: outside it, explicit lying reports break the corresponding endpoint. -/
theorem kthLargest_guarantee_iff {N f : ℕ} {e : ℝ} (hf : f ≤ N) (he : 0 ≤ e) (k : Fin N) :
    (∀ (p : ℝ) (r : Fin N → ℝ) (L : Finset (Fin N)), L.card ≤ f →
      HonestReports p e L r → p ≤ kthLargest r k ∧ kthLargest r k ≤ p + e) ↔
    f ≤ k.val ∧ k.val + 1 ≤ N - f := by
  constructor
  · intro h
    obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin N))) (by simpa using hf)
    constructor
    · by_contra hnot
      have hkf : k.val < f := by omega
      let r : Fin N → ℝ := fun i => if i ∈ L then e + 1 else 0
      have hh : HonestReports 0 e L r := by
        intro i hi
        simp [r, hi, he]
      have hb := h 0 r L (by omega) hh
      have hfilter : (Finset.univ.filter fun i => (0 : ℝ) + e < r i) = L := by
        ext i
        by_cases hi : i ∈ L <;> simp [r, hi, he]
      have hcard : k.val + 1 ≤ (Finset.univ.filter fun i => (0 : ℝ) + e < r i).card := by
        rw [hfilter, hLcard]
        omega
      have hk := (lt_kthLargest_iff r k ((0 : ℝ) + e)).mpr hcard
      simp only [zero_add] at hk ⊢
      linarith [hb.2]
    · by_contra hnot
      let r : Fin N → ℝ := fun i => if i ∈ L then -1 else 0
      have hh : HonestReports 0 e L r := by
        intro i hi
        simp [r, hi, he]
      have hb := h 0 r L (by omega) hh
      have hfilter : (Finset.univ.filter fun i => r i < (0 : ℝ)) = L := by
        ext i
        by_cases hi : i ∈ L <;> simp [r, hi]
      have hcard : N - k.val ≤ (Finset.univ.filter fun i => r i < (0 : ℝ)).card := by
        rw [hfilter, hLcard]
        omega
      have hk := (kthLargest_lt_iff r k (0 : ℝ)).mpr hcard
      linarith [hb.1]
  · rintro ⟨hupper, hlower⟩ p r L hL hh
    exact kthLargest_mem_honestInterval r L k hL hh hupper hlower

/-- Every constant report vector has that constant as every order statistic. -/
@[simp] theorem kthLargest_const {N : ℕ} (c : ℝ) (k : Fin N) :
    kthLargest (fun _ : Fin N => c) k = c := by
  simp [kthLargest]

/-- An arbitrary rule that always returns a price in the honest interval. -/
def RuleGuarantees {N : ℕ} (rule : (Fin N → ℝ) → ℝ) (f : ℕ) (e : ℝ) : Prop :=
  ∀ (p : ℝ) (r : Fin N → ℝ) (L : Finset (Fin N)), L.card ≤ f →
    HonestReports p e L r → p ≤ rule r ∧ rule r ≤ p + e

/-- With at most twice as many robots as liars, no rule can guarantee the honest price interval
when two possible true prices are more than `e` apart. -/
theorem no_price_rule_of_card_le_two_liars {N f : ℕ} (hN : N ≤ 2 * f) {e d : ℝ}
    (he : 0 ≤ e) (hd : e < d) (rule : (Fin N → ℝ) → ℝ) : ¬RuleGuarantees rule f e := by
  intro h
  let A : Finset (Fin N) := Finset.univ.filter fun i => i.val < f
  let B : Finset (Fin N) := Finset.univ.filter fun i => ¬i.val < f
  let r : Fin N → ℝ := fun i => if i.val < f then d else 0
  have hA : A.card = min N f := by
    simpa [A] using (Fin.card_filter_val_lt (n := N) (m := f))
  have hsum : A.card + B.card = N := by
    simpa [A, B] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (fun i : Fin N => i.val < f))
  have hAc : A.card ≤ f := by rw [hA]; exact min_le_right _ _
  have hBc : B.card ≤ f := by
    by_cases h : N ≤ f
    · have hA' : A.card = N := hA.trans (min_eq_left h)
      omega
    · have hfN : f ≤ N := by omega
      have hA' : A.card = f := hA.trans (min_eq_right hfN)
      omega
  have hzero := h 0 r A hAc (by
    intro i hi
    have hi' : ¬i.val < f := by simpa [A] using hi
    simp [r, hi', he])
  have hhigh := h d r B hBc (by
    intro i hi
    have hi' : i.val < f := by
      by_contra hnot
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩)
    simp [r, hi', he])
  linarith [hzero.1, hzero.2, hhigh.1, hhigh.2]


end

end SafeAgents.FleetSharing



namespace SafeAgents.FleetSharing

open scoped BigOperators
open Finset
open SafeAgents SafeAgents.Constrained

noncomputable section

variable {Ω ι : Type}

/-- The chance of a predicate on a finite probability space. -/
def chance (μ : Meas ℝ Ω) (p : Ω → Prop) [∀ ω, Decidable (p ω)] : ℝ :=
  Meas.expect μ fun ω => if p ω then 1 else 0

/-- Expectation commutes with a finite sum. -/
theorem expect_sum (μ : Meas ℝ Ω) (s : Finset ι) (f : ι → Ω → ℝ) :
    Meas.expect μ (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, Meas.expect μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      rw [compound_expect_const, zero_mul]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [Meas.expect_add_fun, ih]

/-- A weighted mean of reports, with weights summing to one. -/
def weightedMean [Fintype ι] (w : ι → ℝ) (E : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, w i * E i ω

/-- A weighted mean of nonnegative reports is nonnegative. -/
theorem weightedMean_nonneg [Fintype ι] {w : ι → ℝ} {E : ι → Ω → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hE : ∀ i ω, 0 ≤ E i ω) (ω : Ω) : 0 ≤ weightedMean w E ω := by
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hE i ω)

/-- The mean of a weighted mean is the weighted sum of the report means. -/
theorem expect_weightedMean [Fintype ι] (μ : Meas ℝ Ω) (w : ι → ℝ) (E : ι → Ω → ℝ) :
    Meas.expect μ (weightedMean w E) = ∑ i, w i * Meas.expect μ (E i) := by
  classical
  unfold weightedMean
  rw [expect_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [smul_eq_mul] using Meas.expect_smul_fun μ (w i) (E i)

/-- **Arbitrary dependence cannot make weighted-mean false rejection more likely than `α`.** -/
theorem false_rejection_le [Fintype ι] {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ)
    {w : ι → ℝ} {E : ι → Ω → ℝ} (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (hE : ∀ i ω, 0 ≤ E i ω) (hmean : ∀ i, Meas.expect μ (E i) ≤ 1)
    {α : ℝ} (hα : 0 < α) :
    chance μ (fun ω => 1 / α ≤ weightedMean w E ω) ≤ α := by
  classical
  have hpoint : ∀ ω, (if 1 / α ≤ weightedMean w E ω then (1 : ℝ) else 0) ≤
      α * weightedMean w E ω := by
    intro ω
    split_ifs with h
    · calc
        (1 : ℝ) = α * (1 / α) := by field_simp
        _ ≤ α * weightedMean w E ω := mul_le_mul_of_nonneg_left h hα.le
    · exact mul_nonneg hα.le (weightedMean_nonneg hw hE ω)
  calc
    chance μ (fun ω => 1 / α ≤ weightedMean w E ω) ≤
        Meas.expect μ (fun ω => α * weightedMean w E ω) := by
      exact Meas.expect_mono hμ.1 fun ω _ => hpoint ω
    _ = α * Meas.expect μ (weightedMean w E) := by
      simpa only [smul_eq_mul] using Meas.expect_smul_fun μ α (weightedMean w E)
    _ = α * ∑ i, w i * Meas.expect μ (E i) := by rw [expect_weightedMean]
    _ ≤ α * ∑ i, w i * 1 := by
      apply mul_le_mul_of_nonneg_left _ hα.le
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmean i) (hw i)
    _ = α := by simp [hwsum]

/-- The robots outside the unrestricted set `L`. -/
def honestReporters [Fintype ι] [DecidableEq ι] (L : Finset ι) : Finset ι :=
  Finset.univ \ L

/-- Reports of at least `c`. -/
def highReports [Fintype ι] [DecidableEq ι] (E : ι → Ω → ℝ) (c : ℝ) (ω : Ω) : Finset ι :=
  Finset.univ.filter fun i => c ≤ E i ω

/-- Honest reports of at least `c`. -/
def honestHighReports [Fintype ι] [DecidableEq ι] (L : Finset ι)
    (E : ι → Ω → ℝ) (c : ℝ) (ω : Ω) : Finset ι :=
  (honestReporters L).filter fun i => c ≤ E i ω

/-- The sum of all honest reports. -/
def honestSum [Fintype ι] [DecidableEq ι] (L : Finset ι) (E : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ honestReporters L, E i ω

/-- Rule a world out when at least `L.card + r` reports reach `c`. -/
def countRuleOut [Fintype ι] [DecidableEq ι] (L : Finset ι) (r : ℕ)
    (E : ι → Ω → ℝ) (c : ℝ) (ω : Ω) : Prop :=
  L.card + r ≤ (highReports E c ω).card

/-- The honest reporters are exactly the complement of `L`. -/
theorem card_honestReporters [Fintype ι] [DecidableEq ι] (L : Finset ι) :
    (honestReporters L).card = Fintype.card ι - L.card := by
  simpa [honestReporters] using Finset.card_sdiff_of_subset (Finset.subset_univ L)

/-- The mean of the honest sum is the sum of the honest means. -/
theorem expect_honestSum [Fintype ι] [DecidableEq ι] (μ : Meas ℝ Ω)
    (L : Finset ι) (E : ι → Ω → ℝ) :
    Meas.expect μ (honestSum L E) = ∑ i ∈ honestReporters L, Meas.expect μ (E i) := by
  exact expect_sum μ (honestReporters L) E

/-- **With `L.card` unrestricted reports, requiring `L.card + r` reports at `c` gives false
rejection chance at most `(N - L.card) / (r*c)`, however the reports depend on one another.** -/
theorem false_rejection_count_le [Fintype ι] [DecidableEq ι] {μ : Meas ℝ Ω}
    (hμ : Meas.IsProb μ) {L : Finset ι} {E : ι → Ω → ℝ}
    (hE : ∀ i ω, 0 ≤ E i ω) (hmean : ∀ i, i ∉ L → Meas.expect μ (E i) ≤ 1)
    {r : ℕ} {c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    chance μ (countRuleOut L r E c) ≤
      ((Fintype.card ι - L.card : ℕ) : ℝ) / (r * c) := by
  classical
  have hrc : 0 < (r : ℝ) * c := mul_pos (by exact_mod_cast hr) hc
  have hpoint : ∀ ω, (if countRuleOut L r E c ω then (1 : ℝ) else 0) ≤
      ((r : ℝ) * c)⁻¹ * honestSum L E ω := by
    intro ω
    split_ifs with hω
    · have hsub : highReports E c ω ⊆ honestHighReports L E c ω ∪ L := by
        intro i hi
        simp only [highReports, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases hiL : i ∈ L
        · exact Finset.mem_union_right _ hiL
        · apply Finset.mem_union_left
          simp [honestHighReports, honestReporters, hi, hiL]
      have hcard := (Finset.card_le_card hsub).trans
        (Finset.card_union_le (honestHighReports L E c ω) L)
      have hrCard : r ≤ (honestHighReports L E c ω).card := by
        simp only [countRuleOut] at hω
        omega
      have hhighSum : ((honestHighReports L E c ω).card : ℝ) * c ≤
          ∑ i ∈ honestHighReports L E c ω, E i ω := by
        simpa only [nsmul_eq_mul] using
          (Finset.card_nsmul_le_sum (honestHighReports L E c ω) (fun i => E i ω) c (by
            intro i hi
            exact (Finset.mem_filter.mp hi).2))
      have hsubset : honestHighReports L E c ω ⊆ honestReporters L :=
        Finset.filter_subset _ _
      have hsumSubset : (∑ i ∈ honestHighReports L E c ω, E i ω) ≤ honestSum L E ω := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
        intro i _ _
        exact hE i ω
      have hrsum : (r : ℝ) * c ≤ honestSum L E ω := by
        have hcast : (r : ℝ) ≤ ((honestHighReports L E c ω).card : ℝ) := by
          exact_mod_cast hrCard
        calc
          (r : ℝ) * c ≤ ((honestHighReports L E c ω).card : ℝ) * c :=
            mul_le_mul_of_nonneg_right hcast hc.le
          _ ≤ ∑ i ∈ honestHighReports L E c ω, E i ω := hhighSum
          _ ≤ honestSum L E ω := hsumSubset
      calc
        (1 : ℝ) = ((r : ℝ) * c) * ((r : ℝ) * c)⁻¹ := by field_simp
        _ ≤ honestSum L E ω * ((r : ℝ) * c)⁻¹ :=
          mul_le_mul_of_nonneg_right hrsum (inv_nonneg.mpr hrc.le)
        _ = ((r : ℝ) * c)⁻¹ * honestSum L E ω := mul_comm _ _
    · have hnonneg : 0 ≤ honestSum L E ω :=
        Finset.sum_nonneg fun i _ => hE i ω
      positivity
  have hmeanSum : Meas.expect μ (honestSum L E) ≤
      ((Fintype.card ι - L.card : ℕ) : ℝ) := by
    rw [expect_honestSum]
    calc
      (∑ i ∈ honestReporters L, Meas.expect μ (E i)) ≤
          ∑ _i ∈ honestReporters L, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        apply hmean i
        simpa [honestReporters] using hi
      _ = ((Fintype.card ι - L.card : ℕ) : ℝ) := by
        simp [card_honestReporters]
  calc
    chance μ (countRuleOut L r E c) ≤
        Meas.expect μ (fun ω => ((r : ℝ) * c)⁻¹ * honestSum L E ω) := by
      exact Meas.expect_mono hμ.1 fun ω _ => hpoint ω
    _ = ((r : ℝ) * c)⁻¹ * Meas.expect μ (honestSum L E) := by
      simpa only [smul_eq_mul] using Meas.expect_smul_fun μ ((r : ℝ) * c)⁻¹ (honestSum L E)
    _ ≤ ((r : ℝ) * c)⁻¹ * ((Fintype.card ι - L.card : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hmeanSum (inv_nonneg.mpr hrc.le)
    _ = ((Fintype.card ι - L.card : ℕ) : ℝ) / (r * c) := by
      rw [div_eq_inv_mul]

/-- The report's formula is the case of exactly `f` unrestricted reports. -/
theorem false_rejection_count_exactly_f_le [Fintype ι] [DecidableEq ι] {μ : Meas ℝ Ω}
    (hμ : Meas.IsProb μ) {L : Finset ι} {E : ι → Ω → ℝ}
    (hE : ∀ i ω, 0 ≤ E i ω) (hmean : ∀ i, i ∉ L → Meas.expect μ (E i) ≤ 1)
    {f r : ℕ} {c : ℝ} (hL : L.card = f) (hr : 0 < r) (hc : 0 < c) :
    chance μ (countRuleOut L r E c) ≤
      ((Fintype.card ι - f : ℕ) : ℝ) / (r * c) := by
  simpa [hL] using false_rejection_count_le hμ hE hmean hr hc

/-- Two possible independent error values at every coordinate. -/
def bernoulliSupport (ι : Type) (_ : ι) : Finset Bool := Finset.univ

/-- Probability `δ` of a low report (`true`) at each coordinate. -/
def bernoulliWeight (δ : ℝ) (_ : ι) (b : Bool) : ℝ := if b then δ else 1 - δ

/-- The independent Bernoulli coordinates form a finite product law. -/
theorem bernoulliWeight_mem {ι : Type} [Fintype ι] [DecidableEq ι] {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    bernoulliWeight δ ∈ lawsOf (bernoulliSupport ι) := by
  intro j
  refine ⟨fun b => by unfold bernoulliWeight; split_ifs <;> linarith, ?_, ?_⟩
  · intro x hx
    exact absurd (Finset.mem_toList.2 (Finset.mem_univ x)) hx
  · rw [Finset.sum_map_toList]
    show ∑ x : Bool, bernoulliWeight δ j x = 1
    rw [Fintype.sum_bool]
    unfold bernoulliWeight
    dsimp
    ring

/-- The number of low reports in an independent draw. -/
def lowCount {ι : Type} [Fintype ι] (θ : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i => θ i).card

/-- The indicator that every coordinate in `S` is low. -/
def allLowIndicator {ι : Type} [DecidableEq ι] (S : Finset ι) (θ : ι → Bool) : ℝ :=
  ∏ i ∈ S, if θ i then (1 : ℝ) else 0

/-- The all-low indicator is nonnegative. -/
theorem allLowIndicator_nonneg {ι : Type} [DecidableEq ι] (S : Finset ι) (θ : ι → Bool) :
    0 ≤ allLowIndicator S θ := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs <;> norm_num

/-- **Union bound for at least `m` independent low reports.** -/
theorem drawMean_low_tail_le {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    drawMean (bernoulliSupport ι) (bernoulliWeight δ)
        (fun θ => if m ≤ lowCount θ then (1 : ℝ) else 0) ≤
      (Nat.choose (Fintype.card ι) m : ℝ) * δ ^ m := by
  let t : ι → Finset Bool := bernoulliSupport ι
  let w : ι → Bool → ℝ := bernoulliWeight (ι := ι) δ
  have hw : w ∈ lawsOf t := bernoulliWeight_mem hδ0 hδ1
  have hpoint : ∀ θ : ι → Bool, (if m ≤ lowCount θ then (1 : ℝ) else 0) ≤
      ∑ S ∈ Finset.univ.powersetCard m, allLowIndicator S θ := by
    intro θ
    by_cases hθ : m ≤ lowCount θ
    · have hcardθ : m ≤ (Finset.univ.filter fun i => θ i).card := hθ
      obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hcardθ
      have hSmem : S ∈ Finset.univ.powersetCard m :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩
      have hQ : allLowIndicator S θ = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        have hiLow := (Finset.mem_filter.mp (hSsub hi)).2
        simp [allLowIndicator, hiLow]
      have hle : allLowIndicator S θ ≤
          ∑ T ∈ Finset.univ.powersetCard m, allLowIndicator T θ :=
        Finset.single_le_sum (fun T _ => allLowIndicator_nonneg T θ) hSmem
      simpa [hθ, hQ] using hle
    · simp only [if_neg hθ]
      exact Finset.sum_nonneg fun S _ => allLowIndicator_nonneg S θ
  calc
    drawMean t w (fun θ => if m ≤ lowCount θ then (1 : ℝ) else 0) ≤
        drawMean t w (fun θ => ∑ S ∈ Finset.univ.powersetCard m, allLowIndicator S θ) :=
      drawMean_mono hw (fun θ _ => hpoint θ)
    _ = ∑ S ∈ Finset.univ.powersetCard m, drawMean t w (allLowIndicator S) := by
      unfold drawMean
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ S ∈ Finset.univ.powersetCard m, δ ^ S.card := by
      apply Finset.sum_congr rfl
      intro S _
      unfold allLowIndicator
      have hfactor := Events.BoundedDifferencesSharpness.drawMean_prod_subset hw S
        (fun _i x => if x then (1 : ℝ) else 0)
      rw [hfactor]
      calc
        (∏ i ∈ S, ∑ x ∈ t i, w i x * (if x then (1 : ℝ) else 0)) = ∏ _i ∈ S, δ := by
          apply Finset.prod_congr rfl
          intro i _
          simp [t, w, bernoulliSupport, bernoulliWeight, Fintype.sum_bool]
        _ = δ ^ S.card := by simp
    _ = ∑ _S ∈ Finset.univ.powersetCard m, δ ^ m := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    _ = (Nat.choose (Fintype.card ι) m : ℝ) * δ ^ m := by
      simp [Finset.card_powersetCard, nsmul_eq_mul]

/-- The union bound with the binomial coefficient written using the complementary lower index. -/
theorem drawMean_low_tail_choose_compl {ι : Type} [Fintype ι] [DecidableEq ι] {f : ℕ}
    (hf : f ≤ Fintype.card ι) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    drawMean (bernoulliSupport ι) (bernoulliWeight δ)
        (fun θ => if Fintype.card ι - f ≤ lowCount θ then (1 : ℝ) else 0) ≤
      (Nat.choose (Fintype.card ι) f : ℝ) * δ ^ (Fintype.card ι - f) := by
  simpa only [Nat.choose_symm hf] using
    (drawMean_low_tail_le (ι := ι) (m := Fintype.card ι - f) hδ0 hδ1)

/-- Reports in which unrestricted robots and independent low honest reports all say `p-1`. -/
def reportsWithLow {N : ℕ} (p : ℝ) (L : Finset (Fin N))
    (θ : {i : Fin N // i ∉ L} → Bool) (i : Fin N) : ℝ :=
  if hi : i ∈ L then p - 1 else if θ ⟨i, hi⟩ then p - 1 else p

/-- The paid `(f+1)`-st largest report, with zero-based index `f`. -/
def byzantinePaidPrice {N f : ℕ} (hf : f < N) (p : ℝ) (L : Finset (Fin N))
    (θ : {i : Fin N // i ∉ L} → Bool) : ℝ :=
  kthLargest (reportsWithLow p L θ) ⟨f, hf⟩

/-- The honest subtype has `N-f` members when `L` has `f` members. -/
theorem card_honest_subtype {N f : ℕ} {L : Finset (Fin N)} (hL : L.card = f) :
    Fintype.card {i : Fin N // i ∉ L} = N - f := by
  rw [Fintype.card_subtype_compl]
  simp [hL]

/-- Low honest reports on the robot indices are exactly the low coordinates of `θ`. -/
theorem card_honest_low_reports {N : ℕ} (p : ℝ) (L : Finset (Fin N))
    (θ : {i : Fin N // i ∉ L} → Bool) :
    (Finset.univ.filter fun i => i ∉ L ∧ reportsWithLow p L θ i < p).card = lowCount θ := by
  let e := Equiv.subtypeSubtypeEquivSubtypeInter (fun i : Fin N => i ∉ L)
    (fun i => reportsWithLow p L θ i < p)
  calc
    (Finset.univ.filter fun i => i ∉ L ∧ reportsWithLow p L θ i < p).card =
        Fintype.card {i : Fin N // i ∉ L ∧ reportsWithLow p L θ i < p} :=
      (Fintype.card_subtype _).symm
    _ = Fintype.card {x : {i : Fin N // i ∉ L} // reportsWithLow p L θ x.val < p} :=
      Fintype.card_congr e.symm
    _ = (Finset.univ.filter fun x : {i : Fin N // i ∉ L} =>
        reportsWithLow p L θ x.val < p).card := Fintype.card_subtype _
    _ = lowCount θ := by
      unfold lowCount
      congr 1
      ext x
      by_cases hθ : θ x <;> simp [reportsWithLow, x.property, hθ]

/-- A too-low paid price forces at least `N-2f` low honest reports. -/
theorem lowCount_of_byzantinePaidPrice_lt {N f : ℕ} (hf : f < N) (hN : 2 * f ≤ N)
    (p : ℝ) {L : Finset (Fin N)} (hL : L.card = f)
    {θ : {i : Fin N // i ∉ L} → Bool} (hpaid : byzantinePaidPrice hf p L θ < p) :
    Fintype.card {i : Fin N // i ∉ L} - f ≤ lowCount θ := by
  have htotal := (kthLargest_lt_iff (reportsWithLow p L θ) ⟨f, hf⟩ p).mp (by
    change kthLargest (reportsWithLow p L θ) ⟨f, hf⟩ < p at hpaid
    exact hpaid)
  have hsub : (Finset.univ.filter fun i => reportsWithLow p L θ i < p) ⊆
      (Finset.univ.filter fun i => i ∉ L ∧ reportsWithLow p L θ i < p) ∪ L := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hiL : i ∈ L
    · exact Finset.mem_union_right _ hiL
    · apply Finset.mem_union_left
      simp [hi, hiL]
  have hcard := (Finset.card_le_card hsub).trans
    (Finset.card_union_le (Finset.univ.filter fun i => i ∉ L ∧ reportsWithLow p L θ i < p) L)
  rw [card_honest_low_reports, hL] at hcard
  have hcardHonest := card_honest_subtype hL
  have hle : Fintype.card {i : Fin N // i ∉ L} ≤ lowCount θ + f := by
    rw [hcardHonest]
    exact htotal.trans hcard
  omega

/-- **The paid price is too low with chance at most `(N-f choose f) δ^(N-2f)`.** -/
theorem byzantine_price_too_low_le {N f : ℕ} (hf : f < N) (hN : 2 * f ≤ N)
    (p : ℝ) {L : Finset (Fin N)} (hL : L.card = f) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    drawMean (bernoulliSupport {i : Fin N // i ∉ L}) (bernoulliWeight δ)
        (fun θ => if byzantinePaidPrice hf p L θ < p then (1 : ℝ) else 0) ≤
      (Nat.choose (N - f) f : ℝ) * δ ^ (N - 2 * f) := by
  have hcardHonest := card_honest_subtype hL
  have hfCard : f ≤ Fintype.card {i : Fin N // i ∉ L} := by rw [hcardHonest]; omega
  have hpoint : ∀ θ : {i : Fin N // i ∉ L} → Bool,
      (if byzantinePaidPrice hf p L θ < p then (1 : ℝ) else 0) ≤
      if Fintype.card {i : Fin N // i ∉ L} - f ≤ lowCount θ then (1 : ℝ) else 0 := by
    intro θ
    by_cases hpaid : byzantinePaidPrice hf p L θ < p
    · have htail := lowCount_of_byzantinePaidPrice_lt hf hN p hL hpaid
      rw [if_pos hpaid, if_pos htail]
    · rw [if_neg hpaid]
      split_ifs <;> norm_num
  calc
    drawMean (bernoulliSupport {i : Fin N // i ∉ L}) (bernoulliWeight δ)
        (fun θ => if byzantinePaidPrice hf p L θ < p then (1 : ℝ) else 0) ≤
      drawMean (bernoulliSupport {i : Fin N // i ∉ L}) (bernoulliWeight δ)
        (fun θ => if Fintype.card {i : Fin N // i ∉ L} - f ≤ lowCount θ then (1 : ℝ) else 0) :=
      drawMean_mono (bernoulliWeight_mem hδ0 hδ1) (fun θ _ => hpoint θ)
    _ ≤ (Nat.choose (Fintype.card {i : Fin N // i ∉ L}) f : ℝ) *
        δ ^ (Fintype.card {i : Fin N // i ∉ L} - f) :=
      drawMean_low_tail_choose_compl hfCard hδ0 hδ1
    _ = (Nat.choose (N - f) f : ℝ) * δ ^ (N - 2 * f) := by
      have hsub : N - f - f = N - 2 * f := by omega
      rw [hcardHonest, hsub]

end

end SafeAgents.FleetSharing


/-! ### General reported prices, repeated evidence, and worlds that remain -/

namespace SafeAgents.FleetSharing

open scoped BigOperators
open Finset
open SafeAgents SafeAgents.Constrained

noncomputable section

/-- `LowReports` says that an honest report is below `p` exactly on its independent low coordinate.
Reports in `L` are unrestricted. -/
def LowReports {N : ℕ} (p : ℝ) (L : Finset (Fin N))
    (r : ({i : Fin N // i ∉ L} → Bool) → Fin N → ℝ) : Prop :=
  ∀ θ i (hi : i ∉ L), (r θ i < p ↔ θ ⟨i, hi⟩ = true)

/-- The `(f+1)`-st largest report, with zero-based index `f`. -/
def paidReportPrice {N f : ℕ} (hf : f < N) (r : Fin N → ℝ) : ℝ :=
  kthLargest r ⟨f, hf⟩

/-- For arbitrary reports, the low honest reports are exactly the low coordinates. -/
theorem card_honest_low_reports_general {N : ℕ} (p : ℝ) {L : Finset (Fin N)}
    (r : ({i : Fin N // i ∉ L} → Bool) → Fin N → ℝ)
    (θ : {i : Fin N // i ∉ L} → Bool) (hr : LowReports p L r) :
    (Finset.univ.filter fun i => i ∉ L ∧ r θ i < p).card = lowCount θ := by
  let e := Equiv.subtypeSubtypeEquivSubtypeInter (fun i : Fin N => i ∉ L)
    (fun i => r θ i < p)
  calc
    (Finset.univ.filter fun i => i ∉ L ∧ r θ i < p).card =
        Fintype.card {i : Fin N // i ∉ L ∧ r θ i < p} :=
      (Fintype.card_subtype _).symm
    _ = Fintype.card {x : {i : Fin N // i ∉ L} // r θ x.val < p} :=
      Fintype.card_congr e.symm
    _ = (Finset.univ.filter fun x : {i : Fin N // i ∉ L} => r θ x.val < p).card :=
      Fintype.card_subtype _
    _ = lowCount θ := by
      unfold lowCount
      congr 1
      ext x
      by_cases hθ : θ x
      · have hlow := (hr θ x.val x.property).2 hθ
        simp [hθ, hlow]
      · have hnot : ¬r θ x.val < p := fun h => hθ ((hr θ x.val x.property).1 h)
        simp [hθ, hnot]

/-- A too-low `(f+1)`-st report forces at least `N-2f` independent low honest reports. -/
theorem lowCount_of_paidReportPrice_lt {N f : ℕ} (hf : f < N) (hN : 2 * f ≤ N)
    (p : ℝ) {L : Finset (Fin N)} (hL : L.card = f)
    {r : ({i : Fin N // i ∉ L} → Bool) → Fin N → ℝ} (hr : LowReports p L r)
    {θ : {i : Fin N // i ∉ L} → Bool} (hpaid : paidReportPrice hf (r θ) < p) :
    Fintype.card {i : Fin N // i ∉ L} - f ≤ lowCount θ := by
  have htotal := (kthLargest_lt_iff (r θ) ⟨f, hf⟩ p).mp hpaid
  have hsub : (Finset.univ.filter fun i => r θ i < p) ⊆
      (Finset.univ.filter fun i => i ∉ L ∧ r θ i < p) ∪ L := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_cases hiL : i ∈ L
    · exact Finset.mem_union_right _ hiL
    · apply Finset.mem_union_left
      simp [hi, hiL]
  have hcard := (Finset.card_le_card hsub).trans
    (Finset.card_union_le (Finset.univ.filter fun i => i ∉ L ∧ r θ i < p) L)
  rw [card_honest_low_reports_general p r θ hr, hL] at hcard
  have hcardHonest := card_honest_subtype hL
  have hle : Fintype.card {i : Fin N // i ∉ L} ≤ lowCount θ + f := by
    rw [hcardHonest]
    exact htotal.trans hcard
  omega

/-- **Arbitrary liar reports:** the paid price is too low with chance at most
`(N-f choose f) δ^(N-2f)`, when honest low reports are independent with chance `δ`. -/
theorem general_byzantine_price_too_low_le {N f : ℕ} (hf : f < N) (hN : 2 * f ≤ N)
    (p : ℝ) {L : Finset (Fin N)} (hL : L.card = f)
    {r : ({i : Fin N // i ∉ L} → Bool) → Fin N → ℝ} (hr : LowReports p L r) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    drawMean (bernoulliSupport {i : Fin N // i ∉ L}) (bernoulliWeight δ)
        (fun θ => if paidReportPrice hf (r θ) < p then (1 : ℝ) else 0) ≤
      (Nat.choose (N - f) f : ℝ) * δ ^ (N - 2 * f) := by
  have hcardHonest := card_honest_subtype hL
  have hfCard : f ≤ Fintype.card {i : Fin N // i ∉ L} := by rw [hcardHonest]; omega
  have hpoint : ∀ θ : {i : Fin N // i ∉ L} → Bool,
      (if paidReportPrice hf (r θ) < p then (1 : ℝ) else 0) ≤
        if Fintype.card {i : Fin N // i ∉ L} - f ≤ lowCount θ then (1 : ℝ) else 0 := by
    intro θ
    by_cases hpaid : paidReportPrice hf (r θ) < p
    · have htail := lowCount_of_paidReportPrice_lt hf hN p hL hr hpaid
      rw [if_pos hpaid, if_pos htail]
    · rw [if_neg hpaid]
      split_ifs <;> norm_num
  calc
    drawMean (bernoulliSupport {i : Fin N // i ∉ L}) (bernoulliWeight δ)
        (fun θ => if paidReportPrice hf (r θ) < p then (1 : ℝ) else 0) ≤
      drawMean (bernoulliSupport {i : Fin N // i ∉ L}) (bernoulliWeight δ)
        (fun θ => if Fintype.card {i : Fin N // i ∉ L} - f ≤ lowCount θ then (1 : ℝ) else 0) :=
      drawMean_mono (bernoulliWeight_mem hδ0 hδ1) (fun θ _ => hpoint θ)
    _ ≤ (Nat.choose (Fintype.card {i : Fin N // i ∉ L}) f : ℝ) *
        δ ^ (Fintype.card {i : Fin N // i ∉ L} - f) :=
      drawMean_low_tail_choose_compl hfCard hδ0 hδ1
    _ = (Nat.choose (N - f) f : ℝ) * δ ^ (N - 2 * f) := by
      have hsub : N - f - f = N - 2 * f := by omega
      rw [hcardHonest, hsub]

/-- One fair report is `9/5` or `1/5`, each with chance one half. -/
def repeatedRatio (b : Bool) : ℝ := if b then 9 / 5 else 1 / 5

/-- Ten reports all read the same fair coordinate: repetition is not independence. -/
def tenReports (θ : Unit → Bool) (_ : Fin 10) : ℝ := repeatedRatio (θ ())

/-- The product merging rule applied to the ten repeated reports. -/
def productReports (θ : Unit → Bool) : ℝ := ∏ _i : Fin 10, tenReports θ _i

/-- The product rule rejects at `α = 1/20`. -/
def productRuleOut (θ : Unit → Bool) : Prop := 1 / (1 / 20 : ℝ) ≤ productReports θ

/-- Each repeated report has mean one under the true fair law. -/
theorem repeatedRatio_mean :
    drawMean (Events.BoundedDifferencesSharpness.fairSupport Unit)
      (Events.BoundedDifferencesSharpness.fairWeight Unit)
      (fun θ => repeatedRatio (θ ())) = 1 := by
  rw [Events.BoundedDifferencesSharpness.drawMean_unit_fair]
  norm_num [repeatedRatio]

/-- Every one of the ten reports has mean one. -/
theorem tenReports_mean (i : Fin 10) :
    drawMean (Events.BoundedDifferencesSharpness.fairSupport Unit)
      (Events.BoundedDifferencesSharpness.fairWeight Unit) (tenReports · i) = 1 := by
  simpa [tenReports] using repeatedRatio_mean

@[simp] theorem productReports_true :
    productReports (fun _ => true) = (9 / 5 : ℝ) ^ 10 := by
  simp [productReports, tenReports, repeatedRatio, div_pow]

@[simp] theorem productReports_false :
    productReports (fun _ => false) = (1 / 5 : ℝ) ^ 10 := by
  simp [productReports, tenReports, repeatedRatio, div_pow]

/-- **Product counterexample:** ten copies of one mean-one report reject the true world with
chance `1/2`, although `α = 1/20`. -/
theorem product_counterexample :
    drawMean (Events.BoundedDifferencesSharpness.fairSupport Unit)
      (Events.BoundedDifferencesSharpness.fairWeight Unit)
      (fun θ => if productRuleOut θ then (1 : ℝ) else 0) = 1 / 2 := by
  rw [Events.BoundedDifferencesSharpness.drawMean_unit_fair]
  have ht : productRuleOut (fun _ => true) := by
    unfold productRuleOut
    rw [productReports_true]
    norm_num
  have hf : ¬productRuleOut (fun _ => false) := by
    unfold productRuleOut
    rw [productReports_false]
    norm_num
  simp [ht, hf]

/-- The largest price over a finite set of worlds, totalised to zero on the empty set. -/
def greatestOver {W : Type} [DecidableEq W] (S : Finset W) (P : W → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h P else 0

/-- A world that remains is no dearer than the greatest remaining price. -/
theorem le_greatestOver {W : Type} [DecidableEq W] {S : Finset W} {P : W → ℝ} {i : W}
    (hi : i ∈ S) : P i ≤ greatestOver S P := by
  unfold greatestOver
  rw [dif_pos ⟨i, hi⟩]
  exact Finset.le_sup' P hi

/-- The greatest remaining price is bounded by any common upper bound. -/
theorem greatestOver_le {W : Type} [DecidableEq W] {S : Finset W} {P : W → ℝ} {b : ℝ}
    (hS : S.Nonempty) (h : ∀ i ∈ S, P i ≤ b) : greatestOver S P ≤ b := by
  unfold greatestOver
  rw [dif_pos hS]
  exact Finset.sup'_le _ _ h

/-- If the true world remains, greatest-price charging preserves its task-1 bound; otherwise one
indicator pays for the possible harm. -/
theorem harm_le_greatestRemaining {Ω W : Type} [DecidableEq W]
    {harm : Ω → ℝ} {bound : ℝ → Ω → ℝ} {price : W → ℝ}
    {remaining : Ω → Finset W} {θ : W}
    (htrue : ∀ ω, θ ∈ remaining ω → harm ω ≤ bound (price θ) ω)
    (hmono : ∀ ω a b, a ≤ b → bound a ω ≤ bound b ω)
    (hharm : ∀ ω, harm ω ≤ 1)
    (hbound : ∀ ω, 0 ≤ bound (greatestOver (remaining ω) price) ω) (ω : Ω) :
    harm ω ≤ bound (greatestOver (remaining ω) price) ω +
      if θ ∉ remaining ω then 1 else 0 := by
  by_cases hθ : θ ∈ remaining ω
  · have hle : price θ ≤ greatestOver (remaining ω) price := le_greatestOver hθ
    have h := (htrue ω hθ).trans (hmono ω _ _ hle)
    simpa [hθ] using h
  · have h0 := hbound ω
    have h1 := hharm ω
    rw [if_pos hθ]
    linarith

/-- **Remaining worlds:** expected harm is at most the greatest-remaining task-1 bound plus the
chance of rejecting the true world. -/
theorem expect_harm_le_greatestRemaining {Ω W : Type} [DecidableEq W]
    {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) {harm : Ω → ℝ} {bound : ℝ → Ω → ℝ}
    {price : W → ℝ} {remaining : Ω → Finset W} {θ : W}
    (htrue : ∀ ω, θ ∈ remaining ω → harm ω ≤ bound (price θ) ω)
    (hmono : ∀ ω a b, a ≤ b → bound a ω ≤ bound b ω)
    (hharm : ∀ ω, harm ω ≤ 1)
    (hbound : ∀ ω, 0 ≤ bound (greatestOver (remaining ω) price) ω) :
    Meas.expect μ harm ≤ Meas.expect μ (fun ω => bound (greatestOver (remaining ω) price) ω) +
      chance μ (fun ω => θ ∉ remaining ω) := by
  classical
  calc
    Meas.expect μ harm ≤ Meas.expect μ (fun ω =>
        bound (greatestOver (remaining ω) price) ω + if θ ∉ remaining ω then 1 else 0) :=
      Meas.expect_mono hμ.1 fun ω _ => harm_le_greatestRemaining htrue hmono hharm hbound ω
    _ = Meas.expect μ (fun ω => bound (greatestOver (remaining ω) price) ω) +
        Meas.expect μ (fun ω => if θ ∉ remaining ω then (1 : ℝ) else 0) :=
      Meas.expect_add_fun _ _ _
    _ = _ := by rfl

/-- The same bound with a separately proved false-rejection estimate `α`. -/
theorem expect_harm_le_task1_plus_rejection {Ω W : Type} [DecidableEq W]
    {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ) {harm : Ω → ℝ} {bound : ℝ → Ω → ℝ}
    {price : W → ℝ} {remaining : Ω → Finset W} {θ : W} {α : ℝ}
    (htrue : ∀ ω, θ ∈ remaining ω → harm ω ≤ bound (price θ) ω)
    (hmono : ∀ ω a b, a ≤ b → bound a ω ≤ bound b ω)
    (hharm : ∀ ω, harm ω ≤ 1)
    (hbound : ∀ ω, 0 ≤ bound (greatestOver (remaining ω) price) ω)
    (hreject : chance μ (fun ω => θ ∉ remaining ω) ≤ α) :
    Meas.expect μ harm ≤ Meas.expect μ (fun ω => bound (greatestOver (remaining ω) price) ω) + α :=
  (expect_harm_le_greatestRemaining hμ htrue hmono hharm hbound).trans
    (add_le_add_right hreject _)

end

end SafeAgents.FleetSharing


/-! ### A Team corollary for reported charges -/

namespace SafeAgents.FleetSharing

open scoped BigOperators
open Finset
open SafeAgents SafeAgents.Constrained

noncomputable section

/-- An honest `(f+1)`-st report is at least the true charge when `2f+1 ≤ N`. -/
theorem chargeFor_le_paidReportPrice
    {H A Act B Γ Θ ι : Type} {St : ι → Type} {N f : ℕ}
    {T : Team H A (Fin N) Act B Γ Θ ι St} [DecidableEq Act]
    {c : Sit ι St → Fin N → Act} {v : Sit ι St → ℝ}
    {q : Sit ι St → Fin N → Act → Fin N → ℝ}
    (hf : f < N) (hN : 2 * f + 1 ≤ N) {e : ℝ}
    (s : Sit ι St) (i : Fin N) (x : Act)
    (h : ∃ L : Finset (Fin N), L.card ≤ f ∧
      HonestReports (T.chargeFor c v s i x) e L (q s i x)) :
    T.chargeFor c v s i x ≤ paidReportPrice hf (q s i x) := by
  obtain ⟨L, hL, hh⟩ := h
  have hrank : f + 1 ≤ N - f := by omega
  exact (kthLargest_mem_honestInterval (q s i x) L ⟨f, hf⟩ hL hh
    (le_refl f) (by simpa using hrank)).1

/-- **Team corollary:** if every report vector brackets its true `chargeFor` apart from at most `f`
liars, the usual whole-play harm bound holds with the `(f+1)`-st reported prices as charges. -/
theorem harm_le_paidReportPrices
    {H A Act B Γ Θ ι : Type} {St : ι → Type} {N f : ℕ}
    {T : Team H A (Fin N) Act B Γ Θ ι St} [DecidableEq Act]
    {p : Sit ι St → Fin N → Act → ℝ} {c : Sit ι St → Fin N → Act}
    {q : Sit ι St → Fin N → Act → Fin N → ℝ}
    (hT : T.Ok) (hS : T.hier.Sound)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (hf : f < N) (hN : 2 * f + 1 ≤ N) {e : ℝ} {o : Fin N}
    (hq : ∀ s i x, ∃ L : Finset (Fin N), L.card ≤ f ∧
      HonestReports (T.chargeFor c ((T.robot o).harmChance (_root_.SafeAgents.Team.arranged c))
        s i x) e L (q s i x)) (s : Sit ι St) :
    (T.robot o).harmChance (_root_.SafeAgents.Constrained.TeamRule.together p) s ≤
      (T.robot o).harmChance (_root_.SafeAgents.Team.arranged c) s +
        T.hier.playSum (fun s _ => ∑ i, ∑ x ∈ T.menu s i,
          p s i x * paidReportPrice hf (q s i x))
          (_root_.SafeAgents.Constrained.TeamRule.together p) s := by
  have hP : T.hier.Laws (_root_.SafeAgents.Constrained.TeamRule.together p) :=
    fun s hs => hT.laws hs (hp s hs)
  refine (Team.harm_le_charges hT hS hp hc o s).trans (add_le_add_right ?_ _)
  apply OpenHier.playSum_mono hT.hier hS hP
  intro s hs a ha
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ ((hp s hs i).1 x)
  exact chargeFor_le_paidReportPrice hf hN s i x (hq s i x)

end

end SafeAgents.FleetSharing


namespace SafeAgents.FleetSharing

open scoped BigOperators
open Finset
open SafeAgents SafeAgents.Constrained

noncomputable section

/-- The number of low coordinates in a fixed finite set. -/
def lowCountOn {ι : Type} [DecidableEq ι] (S : Finset ι) (θ : ι → Bool) : ℕ :=
  (S.filter fun i => θ i).card

/-- Union bound for low coordinates in a fixed subset of an independent product draw. -/
theorem drawMean_low_tail_on_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) {m : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    drawMean (bernoulliSupport ι) (bernoulliWeight δ)
        (fun θ => if m ≤ lowCountOn S θ then (1 : ℝ) else 0) ≤
      (Nat.choose S.card m : ℝ) * δ ^ m := by
  let t : ι → Finset Bool := bernoulliSupport ι
  let w : ι → Bool → ℝ := bernoulliWeight (ι := ι) δ
  have hw : w ∈ lawsOf t := bernoulliWeight_mem hδ0 hδ1
  have hpoint : ∀ θ : ι → Bool, (if m ≤ lowCountOn S θ then (1 : ℝ) else 0) ≤
      ∑ T ∈ S.powersetCard m, allLowIndicator T θ := by
    intro θ
    by_cases hθ : m ≤ lowCountOn S θ
    · have hcardθ : m ≤ (S.filter fun i => θ i).card := hθ
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcardθ
      have hTmem : T ∈ S.powersetCard m :=
        Finset.mem_powersetCard.mpr ⟨hTsub.trans (Finset.filter_subset _ _), hTcard⟩
      have hQ : allLowIndicator T θ = 1 := by
        apply Finset.prod_eq_one
        intro i hi
        have hiLow := (Finset.mem_filter.mp (hTsub hi)).2
        simp [allLowIndicator, hiLow]
      have hle : allLowIndicator T θ ≤
          ∑ U ∈ S.powersetCard m, allLowIndicator U θ :=
        Finset.single_le_sum (fun U _ => allLowIndicator_nonneg U θ) hTmem
      simpa [hθ, hQ] using hle
    · simp only [if_neg hθ]
      exact Finset.sum_nonneg fun T _ => allLowIndicator_nonneg T θ
  calc
    drawMean t w (fun θ => if m ≤ lowCountOn S θ then (1 : ℝ) else 0) ≤
        drawMean t w (fun θ => ∑ T ∈ S.powersetCard m, allLowIndicator T θ) :=
      drawMean_mono hw (fun θ _ => hpoint θ)
    _ = ∑ T ∈ S.powersetCard m, drawMean t w (allLowIndicator T) := by
      unfold drawMean
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ T ∈ S.powersetCard m, δ ^ T.card := by
      apply Finset.sum_congr rfl
      intro T _
      unfold allLowIndicator
      have hfactor := Events.BoundedDifferencesSharpness.drawMean_prod_subset hw T
        (fun _i x => if x then (1 : ℝ) else 0)
      rw [hfactor]
      calc
        (∏ i ∈ T, ∑ x ∈ t i, w i x * (if x then (1 : ℝ) else 0)) = ∏ _i ∈ T, δ := by
          apply Finset.prod_congr rfl
          intro i _
          simp [t, w, bernoulliSupport, bernoulliWeight, Fintype.sum_bool]
        _ = δ ^ T.card := by simp
    _ = ∑ _T ∈ S.powersetCard m, δ ^ m := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [(Finset.mem_powersetCard.mp hT).2]
    _ = (Nat.choose S.card m : ℝ) * δ ^ m := by
      simp [Finset.card_powersetCard, nsmul_eq_mul]

end

end SafeAgents.FleetSharing

namespace SafeAgents.FleetSharing

open scoped BigOperators
open Finset
open SafeAgents SafeAgents.Constrained

noncomputable section

/-- **At most `f` liars:** the paid price is too low with chance at most
`(N-f choose f) δ^(N-2f)`.  The proof uses a fixed set of `N-f` honest reporters, so it also
covers fewer than `f` liars. -/
theorem general_byzantine_price_too_low_le_of_card_le {N f : ℕ} (hf : f < N) (hN : 2 * f ≤ N)
    (p : ℝ) {L : Finset (Fin N)} (hL : L.card ≤ f)
    {r : ({i : Fin N // i ∉ L} → Bool) → Fin N → ℝ} (hr : LowReports p L r) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    drawMean (bernoulliSupport {i : Fin N // i ∉ L}) (bernoulliWeight δ)
        (fun θ => if paidReportPrice hf (r θ) < p then (1 : ℝ) else 0) ≤
      (Nat.choose (N - f) f : ℝ) * δ ^ (N - 2 * f) := by
  have hcardHonest : Fintype.card {i : Fin N // i ∉ L} = N - L.card := by
    rw [Fintype.card_subtype_compl]
    simp
  have hSf : N - f ≤ Fintype.card {i : Fin N // i ∉ L} := by rw [hcardHonest]; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset {i : Fin N // i ∉ L})) hSf
  have hevent : ∀ θ : {i : Fin N // i ∉ L} → Bool,
      paidReportPrice hf (r θ) < p → N - 2 * f ≤ lowCountOn S θ := by
    intro θ hpaid
    have htotal := (kthLargest_lt_iff (r θ) ⟨f, hf⟩ p).mp hpaid
    change N - f ≤ (Finset.univ.filter fun i => r θ i < p).card at htotal
    have hsub : (Finset.univ.filter fun i => r θ i < p) ⊆
        (Finset.univ.filter fun i => i ∉ L ∧ r θ i < p) ∪ L := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hiL : i ∈ L
      · exact Finset.mem_union_right _ hiL
      · apply Finset.mem_union_left
        simp [hi, hiL]
    have hcard := (Finset.card_le_card hsub).trans
      (Finset.card_union_le (Finset.univ.filter fun i => i ∉ L ∧ r θ i < p) L)
    rw [card_honest_low_reports_general p r θ hr] at hcard
    have hpartition := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i : {i : Fin N // i ∉ L} => θ i) (fun i => i ∈ S)
    have hpartition' : lowCountOn S θ +
        (Finset.univ.filter fun i : {i : Fin N // i ∉ L} => i ∉ S ∧ θ i).card = lowCount θ := by
      have hSlow : lowCountOn S θ =
          (Finset.univ.filter fun i : {i : Fin N // i ∉ L} => θ i ∧ i ∈ S).card := by
        unfold lowCountOn
        congr 1
        ext i
        simp [and_comm]
      rw [hSlow]
      simpa [lowCount, Finset.filter_filter, and_comm, and_left_comm] using hpartition
    have hout : (Finset.univ.filter fun i : {i : Fin N // i ∉ L} => i ∉ S ∧ θ i).card ≤
        f - L.card := by
      calc
        (Finset.univ.filter fun i : {i : Fin N // i ∉ L} => i ∉ S ∧ θ i).card ≤
            (Finset.univ.filter fun i : {i : Fin N // i ∉ L} => i ∉ S).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact hi.1
        _ = Fintype.card {i : Fin N // i ∉ L} - S.card := by
          have hnot : (Finset.univ.filter fun i : {i : Fin N // i ∉ L} => i ∉ S) =
              Finset.univ \ S := by
            ext i
            simp
          rw [hnot, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
        _ = f - L.card := by rw [hcardHonest, hScard]; omega
    have hlow : N - f ≤ lowCountOn S θ + f := by omega
    omega
  have hpoint : ∀ θ : {i : Fin N // i ∉ L} → Bool,
      (if paidReportPrice hf (r θ) < p then (1 : ℝ) else 0) ≤
        if N - 2 * f ≤ lowCountOn S θ then (1 : ℝ) else 0 := by
    intro θ
    by_cases hpaid : paidReportPrice hf (r θ) < p
    · rw [if_pos hpaid, if_pos (hevent θ hpaid)]
    · rw [if_neg hpaid]
      split_ifs <;> norm_num
  calc
    drawMean (bernoulliSupport {i : Fin N // i ∉ L}) (bernoulliWeight δ)
        (fun θ => if paidReportPrice hf (r θ) < p then (1 : ℝ) else 0) ≤
      drawMean (bernoulliSupport {i : Fin N // i ∉ L}) (bernoulliWeight δ)
        (fun θ => if N - 2 * f ≤ lowCountOn S θ then (1 : ℝ) else 0) :=
      drawMean_mono (bernoulliWeight_mem hδ0 hδ1) (fun θ _ => hpoint θ)
    _ ≤ (Nat.choose S.card (N - 2 * f) : ℝ) * δ ^ (N - 2 * f) :=
      drawMean_low_tail_on_le S hδ0 hδ1
    _ = (Nat.choose (N - f) f : ℝ) * δ ^ (N - 2 * f) := by
      have hsub : N - f - f = N - 2 * f := by omega
      have hchoose : Nat.choose (N - f) (N - 2 * f) = Nat.choose (N - f) f := by
        rw [← hsub]
        exact Nat.choose_symm (by omega)
      rw [hScard, hchoose]

end

end SafeAgents.FleetSharing

namespace SafeAgents.FleetSharing

open scoped BigOperators
open Finset
open SafeAgents SafeAgents.Constrained

noncomputable section

/-- The report's one-based rank condition: the `k`-th largest is guaranteed exactly when
`f+1 ≤ k ≤ N-f`. -/
theorem kthLargest_guarantee_iff_one_based {N f k : ℕ} {e : ℝ}
    (hf : f ≤ N) (he : 0 ≤ e) (hk : 1 ≤ k) (hkn : k ≤ N) :
    (∀ (p : ℝ) (r : Fin N → ℝ) (L : Finset (Fin N)), L.card ≤ f →
      HonestReports p e L r →
        p ≤ kthLargest r ⟨k - 1, by omega⟩ ∧ kthLargest r ⟨k - 1, by omega⟩ ≤ p + e) ↔
      f + 1 ≤ k ∧ k ≤ N - f := by
  let k' : Fin N := ⟨k - 1, by omega⟩
  have h := kthLargest_guarantee_iff (N := N) (f := f) (e := e) hf he k'
  constructor
  · intro hall
    have hz := h.mp (by
      intro p r L hL hh
      exact hall p r L hL hh)
    dsimp [k'] at hz
    constructor <;> omega
  · intro hrank
    have hz : f ≤ k'.val ∧ k'.val + 1 ≤ N - f := by
      dsimp [k']
      constructor <;> omega
    intro p r L hL hh
    exact (h.mpr hz) p r L hL hh

/-- A small computation: the second largest of `3,1,2` is `2`. -/
example : kthLargest ![(3 : ℝ), 1, 2] ⟨1, by omega⟩ = 2 := by
  norm_num [kthLargest, orderGet, reportOrder, List.mergeSort]

/-- The lower endpoint is attained with one liar and three reporters. -/
example : kthLargest ![(-1 : ℝ), 0, 1] ⟨1, by omega⟩ = 0 := by
  norm_num [kthLargest, orderGet, reportOrder, List.mergeSort]

end

end SafeAgents.FleetSharing

namespace SafeAgents.FleetSharing

open scoped BigOperators
open Finset
open SafeAgents SafeAgents.Constrained

noncomputable section

/-- Chance is monotone in the predicate. -/
theorem chance_mono {Ω : Type} {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ)
    {p q : Ω → Prop} [∀ ω, Decidable (p ω)] [∀ ω, Decidable (q ω)]
    (h : ∀ ω, p ω → q ω) : chance μ p ≤ chance μ q := by
  classical
  apply Meas.expect_mono hμ.1
  intro ω _
  by_cases hp : p ω
  · have hq := h ω hp
    simp [hp, hq]
  · have hq : (0 : ℝ) ≤ if q ω then 1 else 0 := by
      split_ifs <;> norm_num
    simpa [hp] using hq

/-- High reports on a subtype of `S` have the same cardinality as high reports in `S`. -/
theorem card_highReports_subtype {Ω ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (E : ι → Ω → ℝ) (c : ℝ) (ω : Ω) :
    (Finset.univ.filter fun i : ↥S => c ≤ E i.val ω).card =
      (S.filter fun i => c ≤ E i ω).card := by
  let e := Equiv.subtypeSubtypeEquivSubtypeInter (fun i : ι => i ∈ S)
    (fun i => c ≤ E i ω)
  calc
    (Finset.univ.filter fun i : ↥S => c ≤ E i.val ω).card =
        Fintype.card {i : ↥S // c ≤ E i.val ω} := (Fintype.card_subtype _).symm
    _ = Fintype.card {i : ι // i ∈ S ∧ c ≤ E i ω} := Fintype.card_congr e
    _ = (Finset.univ.filter fun i : ι => i ∈ S ∧ c ≤ E i ω).card :=
      Fintype.card_subtype _
    _ = (S.filter fun i => c ≤ E i ω).card := by
      congr 1
      ext i
      simp [and_comm]

/-- **At most `f` liars:** requiring `f+r` reports at `c` gives false-rejection chance at most
`(N-f)/(r*c)`, with arbitrary dependence. -/
theorem false_rejection_count_le_of_card_le {N f r : ℕ} {Ω : Type} {μ : Meas ℝ Ω}
    (hμ : Meas.IsProb μ) {L : Finset (Fin N)} (hL : L.card ≤ f) (hf : f ≤ N)
    {E : Fin N → Ω → ℝ} (hE : ∀ i ω, 0 ≤ E i ω)
    (hmean : ∀ i, i ∉ L → Meas.expect μ (E i) ≤ 1) (hr : 0 < r) {c : ℝ} (hc : 0 < c) :
    chance μ (fun ω => f + r ≤ (highReports E c ω).card) ≤
      ((N - f : ℕ) : ℝ) / (r * c) := by
  classical
  have hcardHonest : (honestReporters L).card = N - L.card := by
    simpa using card_honestReporters L
  have hSf : N - f ≤ (honestReporters L).card := by rw [hcardHonest]; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
    (s := honestReporters L) hSf
  let E_S : ↥S → Ω → ℝ := fun i ω => E i.val ω
  have hmeanS : ∀ i : ↥S, Meas.expect μ (E_S i) ≤ 1 := by
    intro i
    apply hmean i.val
    have hi := hSsub i.property
    simpa [honestReporters] using hi
  have hbound := false_rejection_count_le (ι := ↥S) (L := (∅ : Finset ↥S)) (E := E_S)
    hμ (fun i ω => hE i.val ω) (fun i _ => hmeanS i) hr hc
  have hevent : ∀ ω, f + r ≤ (highReports E c ω).card → countRuleOut ∅ r E_S c ω := by
    intro ω hω
    have hsub : highReports E c ω ⊆ (S.filter fun i => c ≤ E i ω) ∪ (Finset.univ \ S) := by
      intro i hi
      by_cases hiS : i ∈ S
      · apply Finset.mem_union_left
        simp only [highReports, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [hiS, hi]
      · exact Finset.mem_union_right _ (by simp [hiS])
    have hcard := (Finset.card_le_card hsub).trans
      (Finset.card_union_le (S.filter fun i => c ≤ E i ω) (Finset.univ \ S))
    have houtside : (Finset.univ \ S).card = f := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
      simp only [Fintype.card_fin]
      omega
    rw [houtside] at hcard
    simp only [countRuleOut, Finset.card_empty, zero_add, highReports, E_S]
    rw [card_highReports_subtype]
    omega
  calc
    chance μ (fun ω => f + r ≤ (highReports E c ω).card) ≤
        chance μ (countRuleOut ∅ r E_S c) := chance_mono hμ hevent
    _ ≤ ((Fintype.card ↥S - (∅ : Finset ↥S).card : ℕ) : ℝ) / (r * c) := hbound
    _ = ((N - f : ℕ) : ℝ) / (r * c) := by simp [hScard]

end

end SafeAgents.FleetSharing

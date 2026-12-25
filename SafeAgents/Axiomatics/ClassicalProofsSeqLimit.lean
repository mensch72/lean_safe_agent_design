import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import SafeAgents.Axiomatics.ClassicalProofsSeqStep

/-!
# The measure of an interval in each coordinate (third tool of the proof of Q1 for sequences)

* `exists_rulers`: units of length that tend to zero;
* `exists_cov`, `covNum_comparable`: covering numbers are finite, and those of two intervals, also
  in different coordinates, are comparable uniformly in the unit;
* `exists_measure`: the covering numbers of a unit that tends to zero, divided by that of one fixed
  interval, have limits along an ultrafilter (as in the construction of Haar measure). The limits
  `L i a b` are positive for `a < b`, additive, and if `Φ x ≤ Φ x'` then the signed lengths of the
  moves from `x i` to `x' i` have a sum that is not negative.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents
open Set Function Filter Topology

namespace SepData

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Set ℝ} {Φ : (ι → ℝ) → ℝ}

/-- **Units of length that tend to zero.**

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`, `[Nonempty ι]`: the type of the coordinates, finite, with
  decidable equality, not empty
* `S`, `Φ`: the set of the entries and the function
* `s`: a point of `S`
* `s₁`: points of `S`
* `H`: the hypotheses of Q1
* `hs`, `hs₁`, `h`: two points `s < s₁` of `S`

The result is a sequence of rulers from `s` such that every step up in every coordinate is at
least one unit for all but finitely many of them. -/
theorem exists_rulers [Nonempty ι] (H : SepData S Φ) {s s₁ : ℝ} (hs : s ∈ S) (hs₁ : s₁ ∈ S)
    (h : s < s₁) : ∃ r : ℕ → ι → ℝ, (∀ k, IsRuler S Φ s (r k)) ∧
      ∀ i, ∀ a ∈ S, ∀ b ∈ S, a < b → ∀ᶠ k in atTop, BigR S Φ s (r k) i a b := by
  set B : ι → ℝ := fun _ => s with hBdef
  have hB : ∀ k, B k ∈ S := fun _ => hs
  have e : ∀ i, update B i s = B := fun i => update_eq_self i B
  have hup : ∀ i, ∀ t ∈ S, s < t → Φ B < Φ (update B i t) := fun i t ht hst => by
    have := H.mono i B s t hB hs ht hst
    rwa [e] at this
  let V : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i => Φ (update B i s₁)
  have hV : Φ B < V := (Finset.lt_inf'_iff _).2 fun i _ => hup i s₁ hs₁ h
  have hVle : ∀ i, V ≤ Φ (update B i s₁) := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  let v : ℕ → ℝ := fun k => Φ B + (V - Φ B) * (1 / ((k : ℝ) + 1))
  have hv0 : ∀ k, Φ B < v k := fun k =>
    lt_add_of_pos_right _ (mul_pos (sub_pos.2 hV) Nat.one_div_pos_of_nat)
  have hv1 : ∀ k, v k ≤ V := fun k => by
    have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
    have := mul_le_mul_of_nonneg_left h1 (sub_pos.2 hV).le
    change Φ B + (V - Φ B) * (1 / ((k : ℝ) + 1)) ≤ V
    linarith
  have hex : ∀ k i, ∃ t ∈ S, s < t ∧ Φ (update B i t) = v k := fun k i => by
    have hc : Continuous fun t : ℝ => update B i t := continuous_pi fun k => by
      simp only [update_apply]
      split_ifs <;> fun_prop
    have hcS : ContinuousOn (fun t : ℝ => Φ (update B i t)) (Icc s s₁) :=
      H.cont.comp hc.continuousOn fun t ht => upd hB (H.ord.out hs hs₁ ht) i
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc h.le hcS
      ⟨by simpa only [e] using (hv0 k).le, (hv1 k).trans (hVle i)⟩
    refine ⟨t, H.ord.out hs hs₁ ht, lt_of_le_of_ne ht.1 ?_, hte⟩
    rintro rfl
    simp only [e] at hte
    exact (hv0 k).ne hte
  choose r hrS hrs hrv using hex
  have hR : ∀ k, IsRuler S Φ s (r k) := fun k => ⟨hrS k, hrs k, fun i j hij => by
    refine H.stepLe_of_one hij hs (hrS k i) hs (hrS k j) hB (le_of_eq ?_)
    rw [update_comm hij, e, e, hrv, hrv]⟩
  refine ⟨r, hR, fun i a ha b hb hab => ?_⟩
  obtain ⟨l, hl, -⟩ := H.third i i
  obtain ⟨e', he', h1, -, h3⟩ := H.exists_small hl.symm ha hb hs hs₁ hab h
  have ht : Tendsto v atTop (𝓝 (Φ B)) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (V - Φ B)).const_add
      (Φ B)
    simpa only [mul_zero, add_zero] using this
  filter_upwards [ht.eventually_lt_const (hup l e' he' h1)] with k hk
  have h5 : r k l < e' := by
    by_contra hge
    rcases (not_lt.1 hge).eq_or_lt with h6 | h6
    · rw [← hrv k l, h6] at hk
      exact lt_irrefl _ hk
    · have := H.mono l B e' (r k l) hB he' (hrS k l) h6
      rw [hrv] at this
      exact lt_asymm hk this
  exact H.bigR_of_one (hR k) hs ha hb hl
    (H.stepLe_mono hl hs hs he' (hrS k l) ha ha hb hb le_rfl h5.le le_rfl le_rfl h3)

/-- finitely many units cover an interval.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `s`, `r`: the start of the units and their ends, one per coordinate
* `a`, `b`: points of `S`
* `H`, `hr`, `hs`: the hypotheses of Q1, and `r` is a ruler from `s ∈ S`
* `i`: the coordinate
* `ha`, `hb`, `hab`: `a ≤ b` in `S`

The result: some number of units covers `[a, b]`. -/
theorem exists_cov (H : SepData S Φ) {s : ℝ} {r : ι → ℝ} (hr : IsRuler S Φ s r) (hs : s ∈ S)
    (i : ι) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≤ b) :
    ∃ m, covN S (SmallR S Φ s r i) m a b := by
  obtain ⟨l, hl, -⟩ := H.third i i
  obtain ⟨M, t, h0, hM, htS, ht⟩ := H.exists_chain hl.symm ha hb hs (hr.mem l) hab (hr.lt l)
  have : ∀ k, covN S (SmallR S Φ s r i) k (t 0) (t k) := by
    intro k
    induction k with
    | zero => exact le_refl (t 0)
    | succ k ih =>
      exact covN_add (H.stepPair hr hs i) (htS 0) (htS k) ih
        ⟨t (k + 1), htS _, H.smallR_of_one hr hs (htS k) (htS _) hl (ht k), le_refl _⟩
  exact ⟨M, h0 ▸ hM ▸ this M⟩

/-- the covering numbers of an interval in one coordinate are bounded by those of a step up in
another one, uniformly in the unit.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `i`, `j`: coordinates
* `a`, `b`, `c`, `d`: points of `S`
* `H`: the hypotheses of Q1
* `hij`: the coordinates differ
* `ha`, `hb`, `hab`: `a < b` in `S`
* `hc`, `hd`, `hcd`: `c ≤ d` in `S`

The result is a number `M` with `covNum c d ≤ M * (covNum a b + 1)` for every ruler. -/
theorem covNum_comparable_of_ne (H : SepData S Φ) {i j : ι} (hij : i ≠ j) {a b c d : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) (hc : c ∈ S) (hd : d ∈ S) (hcd : c ≤ d) :
    ∃ M : ℕ, ∀ s ∈ S, ∀ r : ι → ℝ, IsRuler S Φ s r →
      covNum S (SmallR S Φ s r j) c d ≤ M * (covNum S (SmallR S Φ s r i) a b + 1) := by
  obtain ⟨M, t, h0, hM, htS, ht⟩ := H.exists_chain hij.symm hc hd ha hb hcd hab
  refine ⟨M, fun s hs r hr => ?_⟩
  set m := covNum S (SmallR S Φ s r i) a b with hm
  have hcov := covN_covNum (H.exists_cov hr hs i ha hb hab.le)
  rw [← hm] at hcov
  have hPj := H.stepPair hr hs j
  have hz : ∀ k : ι, (fun _ : ι => a) k ∈ S := fun _ => ha
  have hq : ∀ k, covN S (SmallR S Φ s r j) (m + 1) (t k) (t (k + 1)) := by
    intro k
    by_contra hno
    have hpk := packN_of_not_covN hPj (htS k) (htS (k + 1)) hno
    have hlt := H.lt_of_counts hr hs m
      (update (update (fun _ => a) i a) j (t (k + 1))) (update (update (fun _ => a) i b) j (t k))
      (update 0 i m) (update 0 j (m + 1)) (upd (upd hz ha i) (htS _) j)
      (upd (upd hz hb i) (htS _) j) (fun l => ?_)
      (by simp [Finset.sum_update_of_mem]) (by simp [Finset.sum_update_of_mem])
    · have := ht k _ hz
      rw [update_comm hij.symm, update_comm hij.symm] at this
      exact absurd this (not_le.2 hlt)
    · rcases eq_or_ne l i with rfl | hli
      · left
        rw [update_of_ne hij, update_self, update_of_ne hij, update_self, update_of_ne hij,
          update_self]
        exact ⟨rfl, hcov⟩
      · rcases eq_or_ne l j with rfl | hlj
        · right
          rw [update_of_ne hli, update_self, update_self, update_self]
          exact ⟨rfl, hpk⟩
        · left
          rw [update_of_ne hlj, update_of_ne hli, update_of_ne hlj, update_of_ne hli,
            update_of_ne hlj, update_of_ne hli]
          exact ⟨rfl, le_refl a⟩
  have hall : ∀ n, covN S (SmallR S Φ s r j) (n * (m + 1)) (t 0) (t n) := by
    intro n
    induction n with
    | zero => rw [Nat.zero_mul]; exact le_refl (t 0)
    | succ n ih => rw [Nat.succ_mul]; exact covN_add hPj (htS 0) (htS n) ih (hq n)
  exact Nat.sInf_le (s := {m | covN S (SmallR S Φ s r j) m c d}) (h0 ▸ hM ▸ hall M)

/-- **The covering numbers of two intervals are comparable**, uniformly in the unit.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `a`, `b`, `c`, `d`: points of `S`
* `H`: the hypotheses of Q1
* `i`, `j`: the coordinates of the two intervals
* `ha`, `hb`, `hab`: `a < b` in `S`
* `hc`, `hd`, `hcd`: `c ≤ d` in `S`

The result is a number `M` with `covNum c d ≤ M * (covNum a b + 1)` for every ruler. -/
theorem covNum_comparable (H : SepData S Φ) (i j : ι) {a b c d : ℝ} (ha : a ∈ S) (hb : b ∈ S)
    (hab : a < b) (hc : c ∈ S) (hd : d ∈ S) (hcd : c ≤ d) :
    ∃ M : ℕ, ∀ s ∈ S, ∀ r : ι → ℝ, IsRuler S Φ s r →
      covNum S (SmallR S Φ s r j) c d ≤ M * (covNum S (SmallR S Φ s r i) a b + 1) := by
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨l, hl, -⟩ := H.third i i
    obtain ⟨M₁, h₁⟩ := H.covNum_comparable_of_ne hl ha hb hab hc hd hcd
    obtain ⟨M₂, h₂⟩ := H.covNum_comparable_of_ne hl.symm ha hb hab ha hb hab.le
    refine ⟨M₁ * (M₂ + 1), fun s hs r hr => (h₁ s hs r hr).trans ?_⟩
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have := h₂ s hs r hr
    nlinarith
  · exact H.covNum_comparable_of_ne hij ha hb hab hc hd hcd

/-- **The measure of an interval in each coordinate.**

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`, `[Nonempty ι]`: the type of the coordinates, finite, with
  decidable equality, not empty
* `S`, `Φ`: the set of the entries and the function
* `s`: a point of `S`
* `s₁`: points of `S`
* `H`: the hypotheses of Q1
* `hs`, `hs₁`, `h`: two points `s < s₁` of `S`

The result is a function `L`, with `L i a b` the length of `[a, b]` in the coordinate `i`, that is
positive for `a < b`, additive, and such that `Φ x ≤ Φ x'` makes the sum of the signed lengths of
the moves from `x i` to `x' i` non-negative. -/
theorem exists_measure [Nonempty ι] (H : SepData S Φ) {s s₁ : ℝ} (hs : s ∈ S) (hs₁ : s₁ ∈ S)
    (h : s < s₁) : ∃ L : ι → ℝ → ℝ → ℝ,
      (∀ i, ∀ a ∈ S, ∀ b ∈ S, a < b → 0 < L i a b) ∧
      (∀ i, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≤ b → b ≤ c → L i a c = L i a b + L i b c) ∧
      ∀ x x' : ι → ℝ, (∀ k, x k ∈ S) → (∀ k, x' k ∈ S) → Φ x ≤ Φ x' →
        0 ≤ ∑ i, if x i ≤ x' i then L i (x i) (x' i) else -L i (x' i) (x i) := by
  obtain ⟨r, hR, hbig⟩ := H.exists_rulers hs hs₁ h
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let N : ℕ → ι → ℝ → ℝ → ℕ := fun k i a b => covNum S (SmallR S Φ s (r k) i) a b
  let R : ℕ → ℝ := fun k => (N k i₀ s s₁ : ℝ) + 1
  have hRpos : ∀ k, 0 < R k := fun k => by positivity
  have hP := fun k i => H.stepPair (hR k) hs i
  have hcov : ∀ k i, ∀ a ∈ S, ∀ b ∈ S, a ≤ b → ∃ m, covN S (SmallR S Φ s (r k) i) m a b :=
    fun k i a ha b hb hab => H.exists_cov (hR k) hs i ha hb hab
  -- the limits exist
  have hlim : ∀ i a b, ∃ L : ℝ, a ∈ S → b ∈ S → a ≤ b →
      Tendsto (fun k => (N k i a b : ℝ) / R k) U (𝓝 L) := by
    intro i a b
    by_cases hh : a ∈ S ∧ b ∈ S ∧ a ≤ b
    · obtain ⟨M, hM⟩ := H.covNum_comparable i₀ i hs hs₁ h hh.1 hh.2.1 hh.2.2
      have hbd : ∀ k, (N k i a b : ℝ) / R k ∈ Icc (0 : ℝ) M := fun k => by
        refine ⟨by positivity, (div_le_iff₀ (hRpos k)).2 ?_⟩
        have := hM s hs (r k) (hR k)
        change (N k i a b : ℝ) ≤ M * ((N k i₀ s s₁ : ℝ) + 1)
        exact_mod_cast this
      obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds
        (U.map fun k => (N k i a b : ℝ) / R k)
        (le_principal_iff.2 (Ultrafilter.mem_coe.2 (Ultrafilter.mem_map.2 (univ_mem' hbd))))
      exact ⟨L, fun _ _ _ => hL⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hh⟩
  choose L hL using hlim
  -- the unit tends to zero
  have hpk : ∀ M : ℕ, ∀ a ∈ S, ∀ b ∈ S, a < b →
      ∀ᶠ k in atTop, packN S (BigR S Φ s (r k) i₀) M a b := by
    intro M
    induction M with
    | zero => exact fun a _ b _ hab => Eventually.of_forall fun _ => hab.le
    | succ M ih =>
      intro a ha b hb hab
      have hc : (a + b) / 2 ∈ S := H.ord.out ha hb ⟨by linarith, by linarith⟩
      filter_upwards [ih a ha _ hc (by linarith), hbig i₀ _ hc b hb (by linarith)] with k h1 h2
      exact ⟨_, hc, h1, h2⟩
  have hinv : Tendsto (fun k => (R k)⁻¹) U (𝓝 0) := by
    have hN : Tendsto (fun k => N k i₀ s s₁) atTop atTop := tendsto_atTop.2 fun M => by
      filter_upwards [hpk M s hs s₁ hs₁ h] with k hk
      exact packN_le_covN (hP k i₀) hs hs₁ hk (covN_covNum (hcov k i₀ s hs s₁ hs₁ h.le))
    have hR' : Tendsto R atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hN)
    exact (tendsto_inv_atTop_zero.comp hR').mono_left hU
  refine ⟨L, fun i a ha b hb hab => ?_, fun i a ha b hb c hc hab hbc => le_antisymm ?_ ?_,
    fun x x' hx hx' hle => ?_⟩
  · -- positive
    obtain ⟨M, hM⟩ := H.covNum_comparable i i₀ ha hb hab hs hs₁ h.le
    have hk : ∀ k, (1 : ℝ) ≤ M * ((N k i a b : ℝ) / R k + (R k)⁻¹) + (R k)⁻¹ := fun k => by
      have h1 : (N k i₀ s s₁ : ℝ) ≤ M * ((N k i a b : ℝ) + 1) := by
        exact_mod_cast hM s hs (r k) (hR k)
      have h2 : R k ≤ M * ((N k i a b : ℝ) + 1) + 1 := by
        change (N k i₀ s s₁ : ℝ) + 1 ≤ _
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 (hRpos k).le)
      rw [mul_inv_cancel₀ (hRpos k).ne'] at h3
      calc (1 : ℝ) ≤ (M * ((N k i a b : ℝ) + 1) + 1) * (R k)⁻¹ := h3
        _ = _ := by rw [div_eq_mul_inv]; ring
    have hl := le_of_tendsto_of_tendsto' tendsto_const_nhds
      ((((hL i a b ha hb hab.le).add hinv).const_mul (M : ℝ)).add hinv) hk
    by_contra hneg
    have := mul_nonpos_of_nonneg_of_nonpos (M.cast_nonneg (α := ℝ)) (not_lt.1 hneg)
    linarith
  · -- subadditive
    refine le_of_tendsto_of_tendsto' (hL i a c ha hc (hab.trans hbc))
      ((hL i a b ha hb hab).add (hL i b c hb hc hbc)) fun k => ?_
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (hRpos k).le
    exact_mod_cast covNum_add_le (hP k i) ha hb (hcov k i a ha b hb hab) (hcov k i b hb c hc hbc)
  · -- superadditive
    have hl := le_of_tendsto_of_tendsto' ((hL i a b ha hb hab).add (hL i b c hb hc hbc))
      ((hL i a c ha hc (hab.trans hbc)).add (hinv.const_mul 2)) fun k => ?_
    · simpa only [mul_zero, add_zero] using hl
    rw [← add_div, ← div_eq_mul_inv, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (hRpos k).le
    exact_mod_cast add_covNum_le (hP k i) ha hb hc hab hbc (hcov k i a ha c hc (hab.trans hbc))
  · -- the order
    have hk : ∀ k, (0 : ℝ) ≤ (∑ i, if x i ≤ x' i then (N k i (x i) (x' i) : ℝ) / R k
        else -((N k i (x' i) (x i) : ℝ) / R k)) + Fintype.card ι * (R k)⁻¹ := fun k => by
      let p : ι → ℕ := fun i => if x i ≤ x' i then N k i (x i) (x' i) else 0
      let q : ι → ℕ := fun i => if x i ≤ x' i then 0 else N k i (x' i) (x i) - 1
      have hpq : ∑ i, q i ≤ ∑ i, p i := by
        by_contra hno
        refine absurd hle (not_le.2 (H.lt_of_counts (hR k) hs _ x x' p q hx hx' (fun i => ?_) rfl
          (not_le.1 hno)))
        by_cases hi : x i ≤ x' i
        · left
          simp only [p, q, ite_eq_left hi]
          exact ⟨trivial, covN_covNum (hcov k i _ (hx i) _ (hx' i) hi)⟩
        · right
          simp only [p, q, ite_eq_right hi]
          exact ⟨trivial, packN_covNum (hP k i) (hx' i) (hx i) (not_le.1 hi).le⟩
      have h1 : ∀ i, (p i : ℝ) - q i ≤ (if x i ≤ x' i then (N k i (x i) (x' i) : ℝ)
          else -(N k i (x' i) (x i) : ℝ)) + 1 := fun i => by
        by_cases hi : x i ≤ x' i
        · simp only [p, q, ite_eq_left hi, Nat.cast_zero]
          linarith
        · simp only [p, q, ite_eq_right hi, Nat.cast_zero]
          have : (N k i (x' i) (x i) : ℝ) ≤ ((N k i (x' i) (x i) - 1 : ℕ) : ℝ) + 1 := by
            have h0 : N k i (x' i) (x i) ≤ N k i (x' i) (x i) - 1 + 1 := by omega
            exact_mod_cast h0
          linarith
      have h2 : (0 : ℝ) ≤ ∑ i, ((p i : ℝ) - q i) := by
        rw [Finset.sum_sub_distrib, sub_nonneg]
        exact_mod_cast hpq
      have h3 := h2.trans (Finset.sum_le_sum fun i _ => h1 i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h3
      have h4 := mul_nonneg h3 (inv_nonneg.2 (hRpos k).le)
      rw [add_mul, Finset.sum_mul] at h4
      refine h4.trans_eq (congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_))
      split_ifs <;> rw [div_eq_mul_inv]
      ring
    have hl : Tendsto (fun k => (∑ i, if x i ≤ x' i then (N k i (x i) (x' i) : ℝ) / R k
        else -((N k i (x' i) (x i) : ℝ) / R k)) + Fintype.card ι * (R k)⁻¹) U
        (𝓝 ((∑ i, if x i ≤ x' i then L i (x i) (x' i) else -L i (x' i) (x i))
          + Fintype.card ι * 0)) := by
      refine (tendsto_finsetSum _ fun i _ => ?_).add (hinv.const_mul _)
      split_ifs with hi
      · exact hL i _ _ (hx i) (hx' i) hi
      · exact (hL i _ _ (hx' i) (hx i) (not_le.1 hi).le).neg
    have := ge_of_tendsto' hl hk
    rwa [mul_zero, add_zero] at this

end SepData

end SafeAgents

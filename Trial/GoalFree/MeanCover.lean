import Trial.GoalFree.BetweenOrder

/-!
# Disjoint sets of one size inside the sets of a family (trial, for review)

A device for the lower half of the proof that the common axioms, together with the mean of order `β`
after a seen lot, hold for no metric but `betweenPower β ζ r` (`MeanUnique.lean`). There `E i` will
be the outcomes that the plan `i` yields with about the same chance; disjoint subsets of these sets
serve as words of a code (`MeanWords.lean`).

* `exists_maxFamily`: for each size `s` there are disjoint sets of `s` elements, each inside one of
  the sets `E i`, such that less than `s` elements of each `E i` are left over.
* `cover_sum_le`: if `s K^β ≤ A` whenever there are `K` disjoint sets of size `s` of this kind, then
  the sum `∑_y (∑_{i : y ∈ E i} p_i)^(1 − β)` is at most `2 j A`, where `2^j` exceeds the size of
  each set `E i`. The proof goes through the sizes `1, 2, 4, …`; what the sets of size `2^j` cover
  and the sets of size `2^(j+1)` do not is bounded by Hölder's inequality.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {ι Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- **as many disjoint sets of `s` elements as possible, each inside one set of the family.**

* `[Fintype Ω]`, `[DecidableEq Ω]`: `Ω` is finite; equality in `Ω` can be decided
* `hs`: `0 < s`
* `ι`, `Ω`: the index and the elements (implicit), with finitely many elements
* `E`: the sets
* `s`: the size (implicit), with `hs`: not 0

The result: a finite set `F` of such sets, which leaves less than `s` elements of each `E i`. -/
theorem exists_maxFamily (E : ι → Finset Ω) {s : ℕ} (hs : 0 < s) :
    ∃ F : Finset (Finset Ω), (F : Set (Finset Ω)).PairwiseDisjoint id ∧
      (∀ A ∈ F, A.card = s ∧ ∃ i, A ⊆ E i) ∧ ∀ i, (E i \ F.biUnion id).card < s := by
  classical
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image (Finset.univ.filter
    fun F : Finset (Finset Ω) => (F : Set (Finset Ω)).PairwiseDisjoint id ∧
      ∀ A ∈ F, A.card = s ∧ ∃ i, A ⊆ E i) Finset.card ⟨∅, by simp⟩
  rw [Finset.mem_filter] at hF
  refine ⟨F, hF.2.1, hF.2.2, fun i => ?_⟩
  by_contra hi
  push Not at hi
  obtain ⟨A, hA, hc⟩ := Finset.exists_subset_card_eq hi
  have dis : ∀ B ∈ F, Disjoint A B := fun B hB => Finset.disjoint_left.2 fun y hy hy' =>
    (Finset.mem_sdiff.1 (hA hy)).2 (Finset.mem_biUnion.2 ⟨B, hB, hy'⟩)
  have hn : A ∉ F := fun h => by
    have e : A = ∅ := by simpa using dis A h
    rw [e, Finset.card_empty] at hc
    omega
  have le := hmax (insert A F) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩)
  · rw [Finset.card_insert_of_notMem hn] at le
    omega
  · rw [Finset.coe_insert]
    exact hF.2.1.insert fun B hB _ => dis B hB
  · intro B hB
    rcases Finset.mem_insert.1 hB with rfl | hB
    exacts [⟨hc, i, hA.trans Finset.sdiff_subset⟩, hF.2.2 B hB]

/-- **a bound for the sum of the powers of the covered chance**, from a bound for families of
disjoint sets of one size.

* `[Fintype Ω]`, `[DecidableEq Ω]`, `[Fintype ι]`: `Ω` is finite; equality in `Ω` can be decided;
  `ι` is finite
* `β`: a number (implicit)
* `U`: a finite set of outcomes
* `h0`, `h1`, `hp`, `A0`: `0 < β`; `β < 1`; `GoalFree.IsLaw p`; `0 ≤ A`
* `h`: `∀ (s : ℕ) (F : Finset (Finset Ω)), 0 < s → F.Nonempty → (↑F).PairwiseDisjoint id → (∀ B ∈ F,
  B.card = s ∧ ∃ i, B ⊆ E i) → ↑s * ↑F.card ^ β ≤ A`
* `ι`, `Ω`: the index and the elements, finitely many (implicit)
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `p`: the weights of the sets (implicit), with `hp`: a probability law
* `E`: the sets
* `A`: the bound (implicit), with `A0`: not negative, `h`: for `K` disjoint sets of `s` elements,
  each inside one of the sets `E i`, the number `s K^β` is at most `A`
* `j`: the number of doublings
* the last arguments: a set `U` that leaves less than `2^j` elements of each `E i`

The result is the inequality for the elements outside `U`. -/
theorem cover_sum_le [Fintype ι] {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {p : ι → ℝ} (hp : IsLaw p)
    (E : ι → Finset Ω) {A : ℝ} (A0 : 0 ≤ A) (h : ∀ (s : ℕ) (F : Finset (Finset Ω)), 0 < s →
      F.Nonempty → (F : Set (Finset Ω)).PairwiseDisjoint id →
        (∀ B ∈ F, B.card = s ∧ ∃ i, B ⊆ E i) → s * (F.card : ℝ) ^ β ≤ A) (j : ℕ) :
    ∀ U : Finset Ω, (∀ i, (E i \ U).card < 2 ^ j) →
      ∑ y ∈ Uᶜ, (∑ i, p i * if y ∈ E i then 1 else 0) ^ (1 - β) ≤ 2 * j * A := by
  have b1 : 0 < 1 - β := sub_pos.2 h1
  obtain ⟨c, hc⟩ : ∃ c : Ω → ℝ, ∀ y, ∑ i, p i * (if y ∈ E i then (1 : ℝ) else 0) = c y :=
    ⟨_, fun _ => rfl⟩
  have c0 : ∀ y, 0 ≤ c y := fun y => hc y ▸ Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp.1 i) (by split_ifs <;> norm_num)
  simp only [hc]
  induction j with
  | zero =>
    intro U hU
    rw [Nat.cast_zero, mul_zero, zero_mul]
    refine (Finset.sum_eq_zero fun y hy => ?_).le
    rw [← hc, Finset.sum_eq_zero fun i _ => ?_, Real.zero_rpow b1.ne']
    have e : E i \ U = ∅ := Finset.card_eq_zero.1 (Nat.lt_one_iff.1 (hU i))
    have hi : y ∉ E i := fun hi => by
      have m := Finset.mem_sdiff.2 ⟨hi, Finset.mem_compl.1 hy⟩
      rw [e] at m
      exact Finset.notMem_empty y m
    rw [ite_eq_right hi, mul_zero]
  | succ j ih =>
    intro U hU
    obtain ⟨F, dis, mem, rest⟩ := exists_maxFamily E (s := 2 ^ j) (by positivity)
    obtain ⟨V, hV⟩ : ∃ V, F.biUnion id = V := ⟨_, rfl⟩
    rw [hV] at rest
    have f0 : ∀ y, 0 ≤ c y ^ (1 - β) := fun y => Real.rpow_nonneg (c0 y) _
    have split : ∑ y ∈ Uᶜ, c y ^ (1 - β)
        ≤ ∑ y ∈ Vᶜ, c y ^ (1 - β) + ∑ y ∈ V \ U, c y ^ (1 - β) := by
      rw [← Finset.sum_union (Finset.disjoint_left.2 fun y hy hy' =>
        Finset.mem_compl.1 hy (Finset.mem_sdiff.1 hy').1)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => f0 y
      by_cases hv : y ∈ V
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hv, Finset.mem_compl.1 hy⟩)
      · exact Finset.mem_union_left _ (Finset.mem_compl.2 hv)
    have part : ∑ y ∈ V \ U, c y ^ (1 - β) ≤ 2 * A := by
      rcases F.eq_empty_or_nonempty with rfl | hne
      · rw [← hV]
        simpa using A0
      have hA := h (2 ^ j) F (by positivity) hne dis mem
      have s0 : (0 : ℝ) < 2 ^ j := by positivity
      have K0 : (0 : ℝ) < F.card := Nat.cast_pos.2 (Finset.card_pos.2 hne)
      have o := sum_rpow_mul_rpow_le (V \ U) (f := fun _ => (1 : ℝ)) (fun _ => zero_le_one) c0 h0 h1
      simp only [Real.one_rpow, one_mul] at o
      have o1 : ∑ _y ∈ V \ U, (1 : ℝ) ≤ 2 ^ j * F.card := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have := (Finset.card_le_card (Finset.sdiff_subset (s := V) (t := U))).trans
          (hV ▸ Finset.card_biUnion_le_card_mul F id (2 ^ j) fun B hB => (mem B hB).1.le)
        rw [mul_comm] at this
        exact_mod_cast this
      have o2 : ∑ y ∈ V \ U, c y ≤ 2 ^ j * 2 := by
        have e : ∑ y ∈ V \ U, c y
            = ∑ i, p i * ∑ y ∈ V \ U, if y ∈ E i then (1 : ℝ) else 0 := by
          simp only [← hc, Finset.mul_sum]
          exact Finset.sum_comm
        have e' : (2 : ℝ) ^ j * 2 = ∑ i, p i * (2 ^ j * 2) := by
          rw [← Finset.sum_mul, hp.2, one_mul]
        rw [e, e']
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.1 i)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          mul_one, ← pow_succ]
        have : ((V \ U).filter fun y => y ∈ E i).card ≤ (E i \ U).card :=
          Finset.card_le_card fun y hy => Finset.mem_sdiff.2
            ⟨(Finset.mem_filter.1 hy).2, (Finset.mem_sdiff.1 (Finset.mem_filter.1 hy).1).2⟩
        exact_mod_cast this.trans (hU i).le
      refine o.trans ((mul_le_mul (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => zero_le_one) o1
        h0.le) (Real.rpow_le_rpow (Finset.sum_nonneg fun y _ => c0 y) o2 b1.le)
        (Real.rpow_nonneg (Finset.sum_nonneg fun y _ => c0 y) _)
        (Real.rpow_nonneg (mul_pos s0 K0).le _)).trans ?_)
      have e : ((2 : ℝ) ^ j * F.card) ^ β * (2 ^ j * 2) ^ (1 - β)
          = 2 ^ (1 - β) * (2 ^ j * (F.card : ℝ) ^ β) := by
        have e1 : ((2 : ℝ) ^ j) ^ β * (2 ^ j) ^ (1 - β) = 2 ^ j := by
          rw [← Real.rpow_add s0, add_sub_cancel, Real.rpow_one]
        rw [Real.mul_rpow s0.le K0.le, Real.mul_rpow s0.le two_pos.le]
        linear_combination (F.card : ℝ) ^ β * 2 ^ (1 - β) * e1
      rw [e]
      push_cast at hA
      have t : (2 : ℝ) ^ (1 - β) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 - β ≤ 1)
      exact mul_le_mul t hA (mul_nonneg s0.le (Real.rpow_nonneg K0.le _)) two_pos.le
    refine split.trans ((add_le_add (ih V rest) part).trans (le_of_eq ?_))
    push_cast
    ring

end GoalFree

end SafeAgents

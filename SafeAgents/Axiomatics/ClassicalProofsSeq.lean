import SafeAgents.Axiomatics.Classical
import SafeAgents.Axiomatics.ClassicalProofsOuter
import SafeAgents.Axiomatics.ClassicalProofsSeqLimit

/-!
# Q1 for sequences is a theorem (`quasiArithRepSeq_holds`)

The named hypothesis `QuasiArithRepSeq` (`Classical.lean`, unchanged) is Debreu's theorem on
additive representations, for one interval and at least three coordinates. The proof here is
self-contained and elementary (no group theory):

1. `ClassicalProofsSeqCount.lean`: counting the steps of a given size that cover an interval;
2. `ClassicalProofsSeqStep.lean`: steps in different coordinates are comparable, a third
   coordinate makes the comparison transitive, and the counts decide the order of `Φ`;
3. `ClassicalProofsSeqLimit.lean`: for a step size that tends to zero, the counts, divided by that
   of one fixed interval, have limits along an ultrafilter: an additive length in each coordinate;
4. here: the lengths give functions `f i` (`exists_scales`), whose sum orders the points as `Φ`
   does (`order_iff`) and which are continuous (`continuousOn_scale`); the outer function comes
   from `exists_outer_of_le_iff`.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents
open Set Function Filter Topology

/-- a function on an interval has arbitrarily small increments over steps up.

* `s`: a point of `S`
* `ε`: the bound
* `s₁`: points of `S`
* `S`, `g`: the interval and the function (implicit)
* `hS`: `S` is an interval
* `hs`, `hs₁`, `h`: two points `s < s₁` of `S`
* `hε`: the bound `ε` is positive

The result: some `c < d` in `S` with `g d - g c < ε`. -/
theorem exists_small_increment {S : Set ℝ} {g : ℝ → ℝ} (hS : S.OrdConnected) {s s₁ : ℝ}
    (hs : s ∈ S) (hs₁ : s₁ ∈ S) (h : s < s₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ S, ∃ d ∈ S, c < d ∧ g d - g c < ε := by
  have key : ∀ n : ℕ, ∃ c ∈ S, ∃ d ∈ S, c < d ∧ g d - g c ≤ (g s₁ - g s) / 2 ^ n := by
    intro n
    induction n with
    | zero => exact ⟨s, hs, s₁, hs₁, h, by simp⟩
    | succ n ih =>
      obtain ⟨c, hc, d, hd, hcd, hle⟩ := ih
      have hm : (c + d) / 2 ∈ S := hS.out hc hd ⟨by linarith, by linarith⟩
      have e : (g s₁ - g s) / 2 ^ (n + 1) = (g s₁ - g s) / 2 ^ n / 2 := by rw [pow_succ, div_div]
      rcases le_total (g ((c + d) / 2) - g c) ((g d - g c) / 2) with h1 | h1
      · exact ⟨c, hc, _, hm, by linarith, by rw [e]; linarith⟩
      · exact ⟨_, hm, d, hd, by linarith, by rw [e]; linarith⟩
  have ht : Tendsto (fun n : ℕ => (g s₁ - g s) / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const hε).exists
  obtain ⟨c, hc, d, hd, hcd, hle⟩ := key n
  exact ⟨c, hc, d, hd, hcd, hle.trans_lt hn⟩

namespace SepData

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Set ℝ} {Φ : (ι → ℝ) → ℝ}

/-- a sum of functions of the entries after one entry is replaced.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `f`: the functions, one per coordinate
* `y`, `i`, `a`: the point, the coordinate and the new entry

The result: the sum changes by `f i a - f i (y i)`. -/
theorem sum_upd (f : ι → ℝ → ℝ) (y : ι → ℝ) (i : ι) (a : ℝ) :
    ∑ k, f k (update y i a k) = ∑ k, f k (y k) + (f i a - f i (y i)) := by
  have h : ∀ k, f k (update y i a k) = update (fun k => f k (y k)) i (f i a) k := fun k =>
    apply_update f y i a k
  simp only [h]
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) fun k => f k (y k)]
  ring

/-- **Functions of the entries from the measure**: strictly increasing `f i` whose sum does not
fall when `Φ` does not fall.

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`, `[Nonempty ι]`: the type of the coordinates, finite, with
  decidable equality, not empty
* `S`, `Φ`: the set of the entries and the function
* `s`: a point of `S`
* `s₁`: points of `S`
* `H`: the hypotheses of Q1
* `hs`, `hs₁`, `h`: two points `s < s₁` of `S`

The result is the family `f`. -/
theorem exists_scales [Nonempty ι] (H : SepData S Φ) {s s₁ : ℝ} (hs : s ∈ S) (hs₁ : s₁ ∈ S)
    (h : s < s₁) : ∃ f : ι → ℝ → ℝ, (∀ i, StrictMonoOn (f i) S) ∧
      ∀ x x' : ι → ℝ, (∀ k, x k ∈ S) → (∀ k, x' k ∈ S) → Φ x ≤ Φ x' →
        ∑ i, f i (x i) ≤ ∑ i, f i (x' i) := by
  obtain ⟨L, hpos, hadd, hord⟩ := H.exists_measure hs hs₁ h
  let f : ι → ℝ → ℝ := fun i t => if s ≤ t then L i s t else -L i t s
  have hf : ∀ i, ∀ a ∈ S, ∀ b ∈ S, a ≤ b → f i b - f i a = L i a b := by
    intro i a ha b hb hab
    by_cases h1 : s ≤ a
    · have h2 : s ≤ b := h1.trans hab
      simp only [f, ite_eq_left h1, ite_eq_left h2]
      linarith [hadd i s hs a ha b hb h1 hab]
    · have h1' := (not_le.1 h1).le
      by_cases h2 : s ≤ b
      · simp only [f, ite_eq_right h1, ite_eq_left h2]
        linarith [hadd i a ha s hs b hb h1' h2]
      · simp only [f, ite_eq_right h1, ite_eq_right h2]
        linarith [hadd i a ha b hb s hs hab (not_le.1 h2).le]
  refine ⟨f, fun i a ha b hb hab => ?_, fun x x' hx hx' hle => ?_⟩
  · linarith [hf i a ha b hb hab.le, hpos i a ha b hb hab]
  · have h0 := hord x x' hx hx' hle
    have h1 : ∀ i, (if x i ≤ x' i then L i (x i) (x' i) else -L i (x' i) (x i))
        = f i (x' i) - f i (x i) := by
      intro i
      split_ifs with hi
      · exact (hf i _ (hx i) _ (hx' i) hi).symm
      · rw [← hf i _ (hx' i) _ (hx i) (not_le.1 hi).le]
        ring
    simp only [h1, Finset.sum_sub_distrib] at h0
    linarith

/-- **The sum orders the points as `Φ` does.**

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `x`, `x'`: points, given by their entries
* `f`: the functions, one per coordinate
* `H`: the hypotheses of Q1
* `hf`: the functions `f i` are strictly increasing on `S`
* `hle`: their sum does not fall when `Φ` does not fall
* `hx`, `hx'`: the entries of the points `x` and `x'` are in `S`

The result: `Φ x ≤ Φ x'` exactly when the sum at `x` is at most the sum at `x'`. -/
theorem order_iff (H : SepData S Φ) {f : ι → ℝ → ℝ} (hf : ∀ i, StrictMonoOn (f i) S)
    (hle : ∀ x x' : ι → ℝ, (∀ k, x k ∈ S) → (∀ k, x' k ∈ S) → Φ x ≤ Φ x' →
      ∑ i, f i (x i) ≤ ∑ i, f i (x' i)) {x x' : ι → ℝ} (hx : ∀ k, x k ∈ S)
    (hx' : ∀ k, x' k ∈ S) : Φ x ≤ Φ x' ↔ ∑ i, f i (x i) ≤ ∑ i, f i (x' i) := by
  refine ⟨hle x x' hx hx', fun h => ?_⟩
  by_contra hno
  have hlt := not_le.1 hno
  obtain ⟨i, hi⟩ : ∃ i, x' i < x i := by
    by_contra hne
    push Not at hne
    exact hno (H.mono_all hx hx' hne)
  -- lower the entry `i` of `x` a little, still not below `x'`
  obtain ⟨t, ht, htx, hΦ⟩ : ∃ t ∈ S, t < x i ∧ Φ x' ≤ Φ (update x i t) := by
    rcases le_total (Φ x') (Φ (update x i (x' i))) with h1 | h1
    · exact ⟨x' i, hx' i, hi, h1⟩
    · have hc : Continuous fun t : ℝ => update x i t := continuous_pi fun k => by
        simp only [update_apply]
        split_ifs <;> fun_prop
      have hIS : Icc (x' i) (x i) ⊆ S := H.ord.out (hx' i) (hx i)
      have hcS : ContinuousOn (fun t : ℝ => Φ (update x i t)) (Icc (x' i) (x i)) :=
        H.cont.comp hc.continuousOn fun t ht => upd hx (hIS ht) i
      obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hi.le hcS
        ⟨h1, by simpa only [update_eq_self] using hlt.le⟩
      refine ⟨t, hIS ht, lt_of_le_of_ne ht.2 ?_, ge_of_eq hte⟩
      rintro rfl
      simp only [update_eq_self] at hte
      exact hlt.ne' hte
  have h2 := hle x' (update x i t) hx' (upd hx ht i) hΦ
  rw [sum_upd] at h2
  linarith [hf i ht (hx i) htx]

/-- **The functions `f i` are continuous.**

* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the type of the coordinates, finite, with decidable
  equality
* `S`, `Φ`: the set of the entries and the function
* `s`: a point of `S`
* `s₁`: points of `S`
* `f`: the functions, one per coordinate
* `H`: the hypotheses of Q1
* `hiff`: the sum of the `f i` orders the points as `Φ` does
* `hs`, `hs₁`, `h`: two points `s < s₁` of `S`
* `i`: the coordinate

The result is the continuity of `f i` on `S`: small increments of another `f l` bound those of
`f i`. -/
theorem continuousOn_scale (H : SepData S Φ) {f : ι → ℝ → ℝ}
    (hiff : ∀ x x' : ι → ℝ, (∀ k, x k ∈ S) → (∀ k, x' k ∈ S) →
      (Φ x ≤ Φ x' ↔ ∑ i, f i (x i) ≤ ∑ i, f i (x' i))) {s s₁ : ℝ} (hs : s ∈ S) (hs₁ : s₁ ∈ S)
    (h : s < s₁) (i : ι) : ContinuousOn (f i) S := by
  obtain ⟨l, hl, -⟩ := H.third i i
  have hlt : ∀ x x' : ι → ℝ, (∀ k, x k ∈ S) → (∀ k, x' k ∈ S) → Φ x < Φ x' →
      ∑ i, f i (x i) < ∑ i, f i (x' i) := fun x x' hx hx' h1 =>
    lt_of_not_ge fun h2 => h1.not_ge ((hiff x' x hx' hx).2 h2)
  intro x₀ hx₀
  have hz : ∀ k : ι, (fun _ : ι => x₀) k ∈ S := fun _ => hx₀
  have hsum : ∀ t e, ∑ k, f k (update (update (fun _ => x₀) i t) l e k)
      = ∑ k, f k x₀ + (f i t - f i x₀) + (f l e - f l x₀) := fun t e => by
    rw [sum_upd, sum_upd, update_of_ne hl]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hc, d, hd, hcd, hε⟩ :=
      exists_small_increment (g := f l) H.ord hs hs₁ h (sub_pos.2 ha)
    have h1 := H.mono l _ c d (upd hz hx₀ i) hc hd hcd
    filter_upwards [Tendsto.eventually_const_lt h1 (H.cont_line i l hz hd x₀ hx₀),
      self_mem_nhdsWithin] with t ht htS
    have h2 := hlt _ _ (upd (upd hz hx₀ i) hc l) (upd (upd hz htS i) hd l) ht
    rw [hsum, hsum] at h2
    linarith
  · obtain ⟨c, hc, d, hd, hcd, hε⟩ :=
      exists_small_increment (g := f l) H.ord hs hs₁ h (sub_pos.2 hb)
    have h1 := H.mono l _ c d (upd hz hx₀ i) hc hd hcd
    filter_upwards [Tendsto.eventually_lt_const h1 (H.cont_line i l hz hc x₀ hx₀),
      self_mem_nhdsWithin] with t ht htS
    have h2 := hlt _ _ (upd (upd hz htS i) hc l) (upd (upd hz hx₀ i) hd l) ht
    rw [hsum, hsum] at h2
    linarith

end SepData

/-- **Q1 for sequences holds**: the named hypothesis `QuasiArithRepSeq` is a theorem (Debreu's
theorem on additive representations, for one interval and at least three coordinates).

No parameters.  The result: a continuous function on `Sⁿ`, `S` an interval and `n ≥ 3`, that is
strictly increasing in each entry and orders two points with a common entry independently of that
entry is `F (∑ᵢ fᵢ (xᵢ))` with continuous strictly increasing `fᵢ` and `F`. -/
theorem quasiArithRepSeq_holds : QuasiArithRepSeq := by
  intro n hn S hS Φ hc hm hi
  have H : SepData (ι := Fin n) S Φ := ⟨hS, hc, hm, hi, fun i j => by
    have hcard : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact Finset.card_le_two.trans_lt hn
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨l, by simpa [not_or] using hl⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨f, hfc, hfm, hiff⟩ : ∃ f : Fin n → ℝ → ℝ, (∀ i, ContinuousOn (f i) S) ∧
      (∀ i, StrictMonoOn (f i) S) ∧ ∀ x ∈ {x : Fin n → ℝ | ∀ i, x i ∈ S},
        ∀ y ∈ {x : Fin n → ℝ | ∀ i, x i ∈ S},
          (Φ x ≤ Φ y ↔ ∑ i, f i (x i) ≤ ∑ i, f i (y i)) := by
    by_cases hS2 : S.Subsingleton
    · refine ⟨fun _ => id, fun _ => continuousOn_id, fun _ => strictMonoOn_id,
        fun x hx y hy => ?_⟩
      have hxy : x = y := funext fun i => hS2 (hx i) (hy i)
      simp [hxy]
    · obtain ⟨s, hs, s₁, hs₁, h⟩ : ∃ s ∈ S, ∃ s₁ ∈ S, s < s₁ := by
        obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.1 hS2
        rcases lt_or_gt_of_ne hxy with h | h
        exacts [⟨x, hx, y, hy, h⟩, ⟨y, hy, x, hx, h⟩]
      obtain ⟨f, hfm, hle⟩ := H.exists_scales hs hs₁ h
      have hiff := fun (x x' : Fin n → ℝ) (hx : ∀ k, x k ∈ S) (hx' : ∀ k, x' k ∈ S) =>
        H.order_iff hfm hle hx hx'
      exact ⟨f, fun i => H.continuousOn_scale hiff hs hs₁ h i, hfm, fun x hx y hy =>
        hiff x y hx hy⟩
  have hpre : IsPreconnected {x : Fin n → ℝ | ∀ i, x i ∈ S} := by
    have e : {x : Fin n → ℝ | ∀ i, x i ∈ S} = Set.pi univ fun _ => S := by ext; simp
    rw [e]
    exact isPreconnected_univ_pi fun _ => hS.isPreconnected
  have huc : ContinuousOn (fun x : Fin n → ℝ => ∑ i, f i (x i)) {x | ∀ i, x i ∈ S} :=
    continuousOn_finsetSum _ fun i _ =>
      (hfc i).comp (continuous_apply i).continuousOn fun x hx => hx i
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_outer_of_le_iff hiff (hpre.image _ huc).ordConnected
    (hpre.image _ hc).ordConnected
  exact ⟨f, F, fun i => ⟨hfc i, hfm i⟩, hF1, hF2, hF3⟩

end SafeAgents

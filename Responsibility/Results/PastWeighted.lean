import Responsibility.Results.Weighted
import Responsibility.Results.NoPContIZP
import Responsibility.Results.CastTransport

set_option linter.unusedSectionVars false

/-!
# Past-likelihood weighting: PLW (`eodksuw`) and PLW.t (`eodksuw_t`)

`paper_v2/PAST_WEIGHTING.md`, prototype `prototype/past_weighting.py`.  eodpsuw (`eodpsuw`) takes,
at a decision node `v` with information set `y` and in a scenario `ζ`, the *maximum* of the
shortfall `δ(ζ, h) = ω_{y,a}(ζ, h) − ω_y(ζ, h)` over the own pasts `h` whose cell is nonempty
(`Z(ζ, h) > 0`, `Z = cellMass`).  PLW weights the pasts by their likelihood instead: with
`Z* = max_{ζ', h'} Z(ζ', h')` (`zStar`) the *membership* of `(ζ, h)` is `m = Z(ζ, h) / Z*`
(`0` if `Z* = 0`), and the maximum is replaced by the *fuzzy maximum*
`Δ̃ = ∫₀¹ max {δ_h : m_h ≥ t} dt = Σ_k (m_k − m_{k+1}) max_{j ≤ k} δ_j`
(pasts sorted by decreasing membership, `m_{K+1} = 0`).  The crisp maximum over the scenarios
stays outside the sum along the path.

**The fuzzy maximum** (`fuzzyMax`) is computed on the list of pairs `(m, δ)` sorted by
*increasing* membership as `Σ_k m_k (δ_k − max_{j > k} δ_j)⁺` (`fzFold`), which is the same
sum written from the other end; `fuzzyMax_eq_integral` identifies it with the integral
`∫₀¹ max {δ : m ≥ t} dt` (a real interval integral of the step function `fzStep`), from which
the Lipschitz bound `fuzzyMax_sub_le` follows.

Definitions: `zStar`, `membW`, `shortW`, `riskZ_eodksuw_Dec`, `Rb_eodksuw`, `Rf_eodksuw`, `eodksuw`, and
`eodksuw_t := (eodksuw ownerInfos).atomClosure` (PLW.t).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open MeasureTheory Set

/-! ### The fuzzy maximum -/

section fuzzy

section generic
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]


/-- comparison of (membership, value) pairs by membership -/
def fstLe {K : Type} [LinearOrder K] (x y : K × K) : Prop := x.1 ≤ y.1

instance : DecidableRel (fstLe (K := K)) := fun x y => inferInstanceAs (Decidable (x.1 ≤ y.1))
instance : Std.Total (fstLe (K := K)) := ⟨fun x y => le_total x.1 y.1⟩
instance : IsTrans (K × K) (fstLe (K := K)) := ⟨fun _ _ _ h1 h2 => le_trans h1 h2⟩

/-- the largest value in a list of pairs (`0` for the empty list) -/
@[elab_without_expected_type]
def sndMax (l : List (K × K)) : K := l.foldr (fun x m => max x.2 m) 0

/-- the fuzzy maximum of a list sorted by increasing membership:
`Σ_k m_k (δ_k − max_{j > k} δ_j)⁺` -/
@[elab_without_expected_type]
def fzFold : List (K × K) → K
  | [] => 0
  | x :: l => x.1 * max 0 (x.2 - sndMax l) + fzFold l

/-- the fuzzy maximum `∫₀¹ max {δ : (m, δ) ∈ l, m ≥ t} dt` of a list of (membership, value)
pairs -/
@[elab_without_expected_type]
def fuzzyMax (l : List (K × K)) : K := fzFold (l.insertionSort fstLe)

theorem sndMax_nonneg (l : List (K × K)) : 0 ≤ sndMax l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact ih.trans (le_max_right _ _)

theorem fzFold_nonneg : ∀ l : List (K × K), (∀ x ∈ l, 0 ≤ x.1) → 0 ≤ fzFold l
  | [], _ => le_rfl
  | x :: l, h => add_nonneg (mul_nonneg (h x List.mem_cons_self) (le_max_left _ _))
      (fzFold_nonneg l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem fuzzyMax_nonneg (l : List (K × K)) (h : ∀ x ∈ l, 0 ≤ x.1) : 0 ≤ fuzzyMax l :=
  fzFold_nonneg _ fun x hx => h x ((List.mem_insertionSort fstLe).1 hx)


theorem sndMax_eq_zero (l : List (K × K)) (h : ∀ x ∈ l, x.2 = 0) : sndMax l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show max x.2 (sndMax l) = 0
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy), max_self]

theorem fzFold_eq_zero : ∀ l : List (K × K), (∀ x ∈ l, x.2 = 0) → fzFold l = 0
  | [], _ => rfl
  | x :: l, h => by
    show x.1 * max 0 (x.2 - sndMax l) + fzFold l = 0
    rw [h x List.mem_cons_self, sndMax_eq_zero l fun y hy => h y (List.mem_cons_of_mem _ hy),
      fzFold_eq_zero l fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp

/-- with all values `0`, the fuzzy maximum is `0` -/
theorem fuzzyMax_eq_zero (l : List (K × K)) (h : ∀ x ∈ l, x.2 = 0) : fuzzyMax l = 0 :=
  fzFold_eq_zero _ fun x hx => h x ((List.mem_insertionSort fstLe).1 hx)

/-- the fuzzy maximum of crisp memberships is the maximum over the members -/
theorem foldr_ite_eq_lmax {ι : Type} (L : List ι) (P : ι → Prop) [DecidablePred P] (d : ι → K)
    (hd : ∀ i ∈ L, 0 ≤ d i) :
    L.foldr (fun i g => max (if P i then d i else 0) g) 0 = lmax d (L.filter fun i => P i) := by
  have h0 : (0 : K) ≤ lmax d (L.filter fun i => P i) :=
    lmax_nonneg' _ fun i hi => hd i (List.mem_filter.1 hi).1
  apply le_antisymm
  · refine foldr_max_le (f := fun i => if P i then d i else 0) (l := L) (x := 0)
      (y := lmax d (L.filter fun i => P i)) h0 fun i hi => ?_
    by_cases hP : P i
    · simp only [hP, ite_true]
      exact le_lmax d (List.mem_filter.2 ⟨hi, by simpa using hP⟩)
    · simp only [hP, ite_false]
      exact h0
  · refine lmax_le' d (l := L.filter fun i => P i)
      (y := L.foldr (fun i g => max (if P i then d i else 0) g) 0)
      (init_le_foldr_max (fun i => if P i then d i else 0) L 0) fun i hi => ?_
    obtain ⟨hi, hP⟩ := List.mem_filter.1 hi
    have hP' : P i := by simpa using hP
    have := le_foldr_max_of_mem (fun i => if P i then d i else 0) hi 0
    simpa [hP'] using this

/-! The fuzzy maximum depends only on the set of pairs, over every ordered field: `fzFold` is an
Abel sum `Σ_k (m_k − m_{k−1}) · max_{j ≥ k} δ_j` (`fzFold_eq_fzAbel_add`); over a sorted list,
`max_{j ≥ k} δ_j` is the threshold function `fzThr` at `m_k` wherever `m_k > m_{k−1}`, so the sum is
the finite layer-cake sum `fzLayer` (`fuzzyMax_eq_fzLayer`), which does not change when a
duplicate threshold is dropped (`fzLayer_congr_mem`). -/

theorem le_sndMax_mem {x : K × K} {l : List (K × K)} (hx : x ∈ l) : x.2 ≤ sndMax l := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    show x.2 ≤ max z.2 (sndMax l)
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

theorem sndMax_le_all {l : List (K × K)} {c : K} (h0 : 0 ≤ c) (h : ∀ x ∈ l, x.2 ≤ c) :
    sndMax l ≤ c := by
  induction l with
  | nil => exact h0
  | cons z l ih =>
    exact max_le (h z List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem sndMax_congr_mem {l l' : List (K × K)} (h : ∀ x, x ∈ l ↔ x ∈ l') : sndMax l = sndMax l' :=
  le_antisymm (sndMax_le_all (sndMax_nonneg _) fun x hx => le_sndMax_mem ((h x).1 hx))
    (sndMax_le_all (sndMax_nonneg _) fun x hx => le_sndMax_mem ((h x).2 hx))

/-- Abel summation of `fzFold`: `Σ_k (m_k − m_{k−1}) · max_{j ≥ k} δ_j`, with `m_0 = prev` -/
def fzAbel : K → List (K × K) → K
  | _, [] => 0
  | prev, x :: l => (x.1 - prev) * sndMax (x :: l) + fzAbel x.1 l

theorem fzFold_eq_fzAbel_add : ∀ (prev : K) (l : List (K × K)),
    fzFold l = fzAbel prev l + prev * sndMax l
  | prev, [] => by simp [fzFold, fzAbel, sndMax]
  | prev, x :: l => by
    have ih := fzFold_eq_fzAbel_add x.1 l
    show x.1 * max 0 (x.2 - sndMax l) + fzFold l =
      (x.1 - prev) * max x.2 (sndMax l) + fzAbel x.1 l + prev * max x.2 (sndMax l)
    have e : max 0 (x.2 - sndMax l) = max x.2 (sndMax l) - sndMax l := by
      rcases le_total x.2 (sndMax l) with h | h
      · rw [max_eq_left (by linarith), max_eq_right h]; ring
      · rw [max_eq_right (by linarith), max_eq_left h]
    rw [e, ih]; ring

/-- the threshold function `t ↦ max {δ : (m, δ) ∈ L, t ≤ m}` -/
def fzThr (L : List (K × K)) (t : K) : K := sndMax (L.filter fun y => decide (t ≤ y.1))

theorem fzThr_congr_mem {L L' : List (K × K)} (h : ∀ x, x ∈ L ↔ x ∈ L') : fzThr L = fzThr L' :=
  funext fun t => sndMax_congr_mem fun x => by simp [List.mem_filter, h x]

/-- the layer-cake sum `Σ_k (m_k − m_{k−1}) F(m_k)`, with `m_0 = prev` -/
def fzLayer (F : K → K) : K → List K → K
  | _, [] => 0
  | prev, a :: l => (a - prev) * F a + fzLayer F a l

theorem fzAbel_eq_fzLayer (L : List (K × K)) : ∀ (P l : List (K × K)) (prev : K),
    L = P ++ l → l.Pairwise fstLe → (∀ y ∈ P, y.1 ≤ prev) → (∀ x ∈ l, prev ≤ x.1) →
    fzAbel prev l = fzLayer (fzThr L) prev (l.map Prod.fst)
  | _, [], _, _, _, _, _ => rfl
  | P, x :: l, prev, hL, hs, hP, hl => by
    rw [List.pairwise_cons] at hs
    have ih := fzAbel_eq_fzLayer L (P ++ [x]) l x.1 (by simp [hL]) hs.2
      (fun y hy => by
        rcases List.mem_append.1 hy with hy | hy
        · exact (hP y hy).trans (hl x List.mem_cons_self)
        · rw [List.mem_singleton.1 hy])
      (fun y hy => hs.1 y hy)
    show (x.1 - prev) * sndMax (x :: l) + fzAbel x.1 l =
      (x.1 - prev) * fzThr L x.1 + fzLayer (fzThr L) x.1 (l.map Prod.fst)
    rw [ih]
    congr 1
    rcases (hl x List.mem_cons_self).eq_or_lt with h | h
    · rw [← h]; simp
    · congr 1
      unfold fzThr
      rw [hL, List.filter_append, List.filter_eq_nil_iff.2 fun y hy => by
          simpa using lt_of_le_of_lt (hP y hy) h, List.nil_append,
        List.filter_eq_self.2 fun y hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · simp
          · simpa [fstLe] using hs.1 y hy]

theorem fzLayer_dup (F : K → K) (prev a : K) (l : List K) :
    fzLayer F prev (a :: a :: l) = fzLayer F prev (a :: l) := by
  simp [fzLayer]

/-- the layer-cake sum over a sorted list depends only on the set of its entries -/
theorem fzLayer_congr_mem (F : K → K) (prev : K) : ∀ (n : ℕ) (l l' : List K),
    l.length + l'.length ≤ n → l.Pairwise (· ≤ ·) → l'.Pairwise (· ≤ ·) →
    (∀ x, x ∈ l ↔ x ∈ l') → fzLayer F prev l = fzLayer F prev l'
  | _, [], [], _, _, _, _ => rfl
  | _, [], a :: _, _, _, _, h => absurd ((h a).2 List.mem_cons_self) (by simp)
  | _, a :: _, [], _, _, _, h => absurd ((h a).1 List.mem_cons_self) (by simp)
  | 0, a :: l, a' :: l', hn, _, _, _ => by simp at hn
  | n + 1, a :: l, a' :: l', hn, hs, hs', h => by
    have hs1 := List.pairwise_cons.1 hs
    have hs1' := List.pairwise_cons.1 hs'
    have haa : a = a' := by
      apply le_antisymm
      · rcases List.mem_cons.1 ((h a').2 List.mem_cons_self) with e | e
        · exact e.ge
        · exact hs1.1 _ e
      · rcases List.mem_cons.1 ((h a).1 List.mem_cons_self) with e | e
        · exact e.ge
        · exact hs1'.1 _ e
    subst haa
    -- drop a duplicate head if there is one
    rcases l with _ | ⟨b, l⟩
    · rcases l' with _ | ⟨b', l'⟩
      · rfl
      · rcases (hs1'.1 b' List.mem_cons_self).eq_or_lt with e | e
        · subst e
          rw [fzLayer_dup]
          exact fzLayer_congr_mem F prev n _ _ (by simp at hn ⊢; omega) hs (List.pairwise_cons.1 hs').2
            fun x => by rw [h x]; simp
        · exfalso
          rcases List.mem_cons.1 ((h b').2 (by simp)) with e' | e'
          · exact e.ne e'.symm
          · simp at e'
    · rcases (hs1.1 b List.mem_cons_self).eq_or_lt with e | e
      · subst e
        rw [fzLayer_dup]
        exact fzLayer_congr_mem F prev n _ _ (by simp at hn ⊢; omega) (List.pairwise_cons.1 hs).2 hs'
          fun x => by rw [← h x]; simp
      · rcases l' with _ | ⟨b', l'⟩
        · exfalso
          rcases List.mem_cons.1 ((h b).1 (by simp)) with e' | e'
          · exact e.ne e'.symm
          · simp at e'
        · rcases (hs1'.1 b' List.mem_cons_self).eq_or_lt with e2 | e2
          · subst e2
            rw [fzLayer_dup F prev a l']
            exact fzLayer_congr_mem F prev n _ _ (by simp at hn ⊢; omega) hs
              (List.pairwise_cons.1 hs').2 fun x => by rw [h x]; simp
          · -- both tails avoid `a`
            show (a - prev) * F a + fzLayer F a (b :: l) = (a - prev) * F a + fzLayer F a (b' :: l')
            congr 1
            have hgt : ∀ x ∈ b :: l, a < x := fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx
              · exact e
              · exact e.trans_le ((List.pairwise_cons.1 hs1.2).1 x hx)
            have hgt' : ∀ x ∈ b' :: l', a < x := fun x hx => by
              rcases List.mem_cons.1 hx with rfl | hx
              · exact e2
              · exact e2.trans_le ((List.pairwise_cons.1 hs1'.2).1 x hx)
            refine fzLayer_congr_mem F a n _ _ (by simp at hn ⊢; omega) hs1.2 hs1'.2 fun x => ?_
            constructor
            · intro hx
              rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with e3 | e3
              · exact absurd e3 (hgt x hx).ne'
              · exact e3
            · intro hx
              rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with e3 | e3
              · exact absurd e3 (hgt' x hx).ne'
              · exact e3

theorem fuzzyMax_eq_fzLayer {l : List (K × K)} (hm : ∀ x ∈ l, 0 ≤ x.1) :
    fuzzyMax l = fzLayer (fzThr l) 0 ((l.insertionSort fstLe).map Prod.fst) := by
  show fzFold (l.insertionSort fstLe) = _
  have e := fzFold_eq_fzAbel_add 0 (l.insertionSort fstLe)
  rw [zero_mul, add_zero] at e
  rw [e]
  refine (fzAbel_eq_fzLayer (l.insertionSort fstLe) [] (l.insertionSort fstLe) 0
    (List.nil_append _).symm (List.pairwise_insertionSort fstLe l) (by simp)
    fun x hx => hm x ((List.mem_insertionSort fstLe).1 hx)).trans ?_
  rw [fzThr_congr_mem fun x => List.mem_insertionSort fstLe]

theorem fzFold_eq_fzLayer {A : List (K × K)} (hs : A.Pairwise fstLe) (hm : ∀ x ∈ A, 0 ≤ x.1) :
    fzFold A = fzLayer (fzThr A) 0 (A.map Prod.fst) := by
  have e := fzFold_eq_fzAbel_add 0 A
  rw [zero_mul, add_zero] at e
  rw [e]
  exact fzAbel_eq_fzLayer A [] A 0 (List.nil_append _).symm hs (by simp) hm

/-- `fzFold` of a sorted list depends only on the set of its pairs -/
theorem fzFold_congr_sorted {A B : List (K × K)} (hA : A.Pairwise fstLe) (hB : B.Pairwise fstLe)
    (hm : ∀ x ∈ A, 0 ≤ x.1) (h : ∀ x, x ∈ A ↔ x ∈ B) : fzFold A = fzFold B := by
  rw [fzFold_eq_fzLayer hA hm, fzFold_eq_fzLayer hB fun x hx => hm x ((h x).2 hx),
    fzThr_congr_mem h]
  refine fzLayer_congr_mem _ 0 _ _ _ le_rfl (List.pairwise_map.2 hA) (List.pairwise_map.2 hB)
    fun x => ?_
  simp only [List.mem_map, h]

/-- **the fuzzy maximum depends only on the set of pairs**, over every ordered field -/
theorem fuzzyMax_congr_mem {l l' : List (K × K)} (hm : ∀ x ∈ l, 0 ≤ x.1 ∧ x.1 ≤ 1)
    (_hd : ∀ x ∈ l, 0 ≤ x.2) (h : ∀ x, x ∈ l ↔ x ∈ l') : fuzzyMax l = fuzzyMax l' :=
  fzFold_congr_sorted (List.pairwise_insertionSort fstLe l) (List.pairwise_insertionSort fstLe l')
    (fun x hx => (hm x ((List.mem_insertionSort fstLe).1 hx)).1)
    fun x => by simp only [List.mem_insertionSort, h]

theorem sndMax_filter_ne_zero (A : List (K × K)) :
    sndMax (A.filter fun x => decide (x.2 ≠ 0)) = sndMax A := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    by_cases h : x.2 = 0
    · simp only [List.filter_cons, h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ite_false]
      rw [ih]
      show sndMax A = max x.2 (sndMax A)
      rw [h, max_eq_right (sndMax_nonneg _)]
    · simp only [List.filter_cons, h, ne_eq, not_false_eq_true, decide_true, ite_true]
      show max x.2 (sndMax _) = max x.2 (sndMax A)
      rw [ih]

theorem fzFold_filter_ne_zero : ∀ A : List (K × K),
    fzFold (A.filter fun x => decide (x.2 ≠ 0)) = fzFold A
  | [] => rfl
  | x :: A => by
    by_cases h : x.2 = 0
    · simp only [List.filter_cons, h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ite_false]
      rw [fzFold_filter_ne_zero A]
      show fzFold A = x.1 * max 0 (x.2 - sndMax A) + fzFold A
      rw [h, zero_sub, max_eq_left (neg_nonpos.2 (sndMax_nonneg _)), mul_zero, zero_add]
    · simp only [List.filter_cons, h, ne_eq, not_false_eq_true, decide_true, ite_true]
      show x.1 * max 0 (x.2 - sndMax _) + fzFold _ = x.1 * max 0 (x.2 - sndMax A) + fzFold A
      rw [sndMax_filter_ne_zero, fzFold_filter_ne_zero A]

/-- **the fuzzy maximum ignores pairs with value `0`**, over every ordered field -/
theorem fuzzyMax_congr_mem0 {l l' : List (K × K)} (hm : ∀ x ∈ l, 0 ≤ x.1 ∧ x.1 ≤ 1)
    (_hd : ∀ x ∈ l, 0 ≤ x.2) (hm' : ∀ x ∈ l', 0 ≤ x.1 ∧ x.1 ≤ 1) (_hd' : ∀ x ∈ l', 0 ≤ x.2)
    (h1 : ∀ x ∈ l, x.2 = 0 ∨ x ∈ l') (h2 : ∀ x ∈ l', x.2 = 0 ∨ x ∈ l) :
    fuzzyMax l = fuzzyMax l' := by
  show fzFold _ = fzFold _
  rw [← fzFold_filter_ne_zero (l.insertionSort fstLe), ← fzFold_filter_ne_zero (l'.insertionSort fstLe)]
  refine fzFold_congr_sorted ((List.pairwise_insertionSort fstLe l).filter _)
    ((List.pairwise_insertionSort fstLe l').filter _)
    (fun x hx => (hm x ((List.mem_insertionSort fstLe).1 (List.mem_filter.1 hx).1)).1) fun x => ?_
  simp only [List.mem_filter, List.mem_insertionSort, ne_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨hx, h0⟩; exact ⟨(h1 x hx).resolve_left h0, h0⟩
  · rintro ⟨hx, h0⟩; exact ⟨(h2 x hx).resolve_left h0, h0⟩

theorem fzLayer_crisp (F : K → K) : ∀ (p : K) (ms : List K), ms.Pairwise (· ≤ ·) →
    (∀ a ∈ ms, a = 0 ∨ a = 1) → (∀ a ∈ ms, p ≤ a) → (p = 0 ∨ p = 1) →
    fzLayer F p ms = if p = 0 ∧ (1 : K) ∈ ms then F 1 else 0
  | p, [], _, _, _, _ => by simp [fzLayer]
  | p, a :: r, hs, h01, hp, hp01 => by
    rw [List.pairwise_cons] at hs
    have ih := fzLayer_crisp F a r hs.2 (fun b hb => h01 b (List.mem_cons_of_mem _ hb))
      (fun b hb => hs.1 b hb) (h01 a List.mem_cons_self)
    show (a - p) * F a + fzLayer F a r = _
    rw [ih]
    rcases h01 a List.mem_cons_self with rfl | rfl
    · have : p = 0 := by
        rcases hp01 with h | h
        · exact h
        · have := hp 0 List.mem_cons_self; rw [h] at this; norm_num at this
      subst this
      simp
    · rcases hp01 with rfl | rfl <;> simp

/-- **crisp memberships**: if every membership is `0` or `1`, the fuzzy maximum is the
maximum of the values of membership `1` (every ordered field) -/
theorem fuzzyMax_crisp {ι : Type} (L : List ι) (m d : ι → K) (hm : ∀ i ∈ L, m i = 0 ∨ m i = 1)
    (hd : ∀ i ∈ L, 0 ≤ d i) :
    fuzzyMax (L.map fun i => (m i, d i)) = lmax d (L.filter fun i => m i = 1) := by
  set l := L.map fun i => (m i, d i) with hl
  have hl01 : ∀ x ∈ l, x.1 = 0 ∨ x.1 = 1 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact hm i hi
  have hl0 : ∀ x ∈ l, 0 ≤ x.1 := fun x hx => by
    rcases hl01 x hx with h | h <;> rw [h]; norm_num
  rw [fuzzyMax_eq_fzLayer hl0, fzLayer_crisp _ 0 _
    (List.pairwise_map.2 (List.pairwise_insertionSort fstLe l))
    (fun a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact hl01 x ((List.mem_insertionSort fstLe).1 hx))
    (fun a ha => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact hl0 x ((List.mem_insertionSort fstLe).1 hx)) (Or.inl rfl)]
  have hthr : fzThr l 1 = L.foldr (fun i g => max (if m i = 1 then d i else 0) g) 0 := by
    unfold fzThr
    rw [hl]
    clear hl l hl01 hl0
    induction L with
    | nil => rfl
    | cons i L ih =>
      have ih := ih (fun j hj => hm j (List.mem_cons_of_mem _ hj))
        (fun j hj => hd j (List.mem_cons_of_mem _ hj))
      rcases hm i List.mem_cons_self with h | h
      · simp only [List.map_cons, List.filter_cons, h, List.foldr_cons]
        simp only [show ¬ ((1 : K) ≤ 0) by norm_num, decide_false, Bool.false_eq_true, ite_false,
          show ¬ ((0 : K) = 1) by norm_num]
        rw [ih, max_eq_right (ih ▸ sndMax_nonneg _)]
      · simp only [List.map_cons, List.filter_cons, h, List.foldr_cons, le_refl, decide_true,
          ite_true]
        show max (d i) (sndMax _) = _
        rw [ih]
  rw [← foldr_ite_eq_lmax L (fun i => m i = 1) d hd, ← hthr]
  split_ifs with h
  · rfl
  · unfold fzThr
    rw [List.filter_eq_nil_iff.2 fun x hx => ?_]
    · rfl
    · simp only [decide_eq_true_eq]
      intro h1
      rcases hl01 x hx with h0 | h0
      · rw [h0] at h1; norm_num at h1
      · exact h ⟨rfl, List.mem_map.2 ⟨x, (List.mem_insertionSort fstLe).2 hx, h0⟩⟩

end generic

/-! #### The integral form, for rational data -/


/-- the step function `t ↦ max {δ : (m, δ) ∈ l, t ≤ m}` (`0` if no pair qualifies) -/
noncomputable def fzStep (l : List (ℚ × ℚ)) (t : ℝ) : ℝ :=
  l.foldr (fun x g => max (if t ≤ (x.1 : ℝ) then (x.2 : ℝ) else 0) g) 0

theorem fzStep_nil (t : ℝ) : fzStep [] t = 0 := rfl

theorem fzStep_cons (x : ℚ × ℚ) (l : List (ℚ × ℚ)) (t : ℝ) :
    fzStep (x :: l) t = max (if t ≤ (x.1 : ℝ) then (x.2 : ℝ) else 0) (fzStep l t) := rfl

theorem fzStep_nonneg (l : List (ℚ × ℚ)) (t : ℝ) : 0 ≤ fzStep l t := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => rw [fzStep_cons]; exact ih.trans (le_max_right _ _)

theorem fzStep_antitone (l : List (ℚ × ℚ)) (hd : ∀ x ∈ l, 0 ≤ x.2) : Antitone (fzStep l) := by
  induction l with
  | nil => exact fun _ _ _ => le_rfl
  | cons x l ih =>
    intro s t hst
    rw [fzStep_cons, fzStep_cons]
    refine max_le_max ?_ (ih (fun y hy => hd y (List.mem_cons_of_mem _ hy)) hst)
    have hx : (0 : ℝ) ≤ x.2 := by exact_mod_cast hd x List.mem_cons_self
    by_cases ht : t ≤ (x.1 : ℝ)
    · rw [ite_eq_left ht, ite_eq_left (hst.trans ht)]
    · rw [ite_eq_right ht]; split_ifs <;> simp [hx]

theorem fzStep_perm {l l' : List (ℚ × ℚ)} (h : l.Perm l') : fzStep l = fzStep l' := by
  funext t
  induction h with
  | nil => rfl
  | cons x _ ih => rw [fzStep_cons, fzStep_cons, ih]
  | swap x y l =>
    rw [fzStep_cons, fzStep_cons, fzStep_cons, fzStep_cons, ← max_assoc, ← max_assoc, max_comm
      (if t ≤ (y.1 : ℝ) then (y.2 : ℝ) else 0)]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- below every membership, the step function is the largest value -/
theorem fzStep_of_le (l : List (ℚ × ℚ)) (t : ℝ) (h : ∀ x ∈ l, t ≤ (x.1 : ℝ)) :
    fzStep l t = ((sndMax l : ℚ) : ℝ) := by
  induction l with
  | nil => simp [fzStep_nil, sndMax]
  | cons x l ih =>
    rw [fzStep_cons, ite_eq_left (h x List.mem_cons_self), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp [sndMax, List.foldr_cons]

/-- adding a pair of least membership adds its excess over the rest, below its membership -/
theorem fzStep_cons_of_le (x : ℚ × ℚ) (l : List (ℚ × ℚ)) (hx : ∀ y ∈ l, x.1 ≤ y.1) (t : ℝ) :
    fzStep (x :: l) t =
      fzStep l t + (if t ≤ (x.1 : ℝ) then ((max 0 (x.2 - sndMax l) : ℚ) : ℝ) else 0) := by
  rw [fzStep_cons]
  by_cases ht : t ≤ (x.1 : ℝ)
  · rw [ite_eq_left ht, ite_eq_left ht, fzStep_of_le l t fun y hy => ht.trans (by exact_mod_cast hx y hy)]
    push_cast
    rcases le_total (x.2 : ℝ) ((sndMax l : ℚ) : ℝ) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [ite_eq_right ht, ite_eq_right ht, add_zero, max_eq_right (fzStep_nonneg l t)]

/-- the indicator step `t ↦ c [t ≤ m]` -/
theorem integral_step (m c : ℝ) (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    ∫ t in (0 : ℝ)..1, (if t ≤ m then c else 0) = m * c := by
  have e : (fun t : ℝ => if t ≤ m then c else 0) = indicator {x | x ≤ m} (fun _ => c) := by
    funext t
    simp only [indicator, mem_ofPred_eq]
  rw [e, intervalIntegral.integral_indicator ⟨h0, h1⟩, intervalIntegral.integral_const, smul_eq_mul,
    sub_zero]

theorem step_antitone (m c : ℝ) (hc : 0 ≤ c) : Antitone fun t : ℝ => if t ≤ m then c else 0 := by
  intro s t hst
  dsimp only
  by_cases ht : t ≤ m
  · rw [ite_eq_left ht, ite_eq_left (hst.trans ht)]
  · rw [ite_eq_right ht]; split_ifs <;> simp [hc]

theorem step_intervalIntegrable (m c : ℝ) :
    IntervalIntegrable (fun t : ℝ => if t ≤ m then c else 0) volume 0 1 := by
  rcases le_total 0 c with hc | hc
  · exact (step_antitone m c hc).intervalIntegrable
  · have e : (fun t : ℝ => if t ≤ m then c else 0) = fun t => -(if t ≤ m then -c else 0) := by
      funext t; split_ifs <;> simp
    rw [e]
    exact ((step_antitone m (-c) (by linarith)).intervalIntegrable).neg

/-- the fuzzy fold of a sorted list is the integral of its step function -/
theorem fzFold_eq_integral : ∀ l : List (ℚ × ℚ), l.Pairwise fstLe →
    (∀ x ∈ l, 0 ≤ x.1 ∧ x.1 ≤ 1) → (∀ x ∈ l, 0 ≤ x.2) →
    ((fzFold l : ℚ) : ℝ) = ∫ t in (0 : ℝ)..1, fzStep l t
  | [], _, _, _ => by simp [fzFold, fzStep_nil]
  | x :: l, hs, hm, hd => by
    have hs' := List.pairwise_cons.1 hs
    have ih := fzFold_eq_integral l hs'.2 (fun y hy => hm y (List.mem_cons_of_mem _ hy))
      (fun y hy => hd y (List.mem_cons_of_mem _ hy))
    have e : fzStep (x :: l) = fun t => fzStep l t +
        (if t ≤ (x.1 : ℝ) then ((max 0 (x.2 - sndMax l) : ℚ) : ℝ) else 0) :=
      funext (fzStep_cons_of_le x l hs'.1)
    rw [e, intervalIntegral.integral_add
      ((fzStep_antitone l fun y hy => hd y (List.mem_cons_of_mem _ hy)).intervalIntegrable)
      (step_intervalIntegrable _ _), ← ih,
      integral_step _ _ (by exact_mod_cast (hm x List.mem_cons_self).1)
        (by exact_mod_cast (hm x List.mem_cons_self).2)]
    simp only [fzFold]
    push_cast
    ring

/-- **the fuzzy maximum is the integral** `∫₀¹ max {δ : m ≥ t} dt` -/
theorem fuzzyMax_eq_integral (l : List (ℚ × ℚ)) (hm : ∀ x ∈ l, 0 ≤ x.1 ∧ x.1 ≤ 1)
    (hd : ∀ x ∈ l, 0 ≤ x.2) : ((fuzzyMax l : ℚ) : ℝ) = ∫ t in (0 : ℝ)..1, fzStep l t := by
  unfold fuzzyMax
  rw [fzFold_eq_integral _ (List.pairwise_insertionSort fstLe l)
    (fun x hx => hm x ((List.mem_insertionSort fstLe).1 hx))
    (fun x hx => hd x ((List.mem_insertionSort fstLe).1 hx)),
    fzStep_perm (List.perm_insertionSort fstLe l)]

/-! #### The integral form, for real data -/


/-- the step function `t ↦ max {δ : (m, δ) ∈ l, t ≤ m}` (`0` if no pair qualifies) -/
noncomputable def fzStepR (l : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  l.foldr (fun x g => max (if t ≤ (x.1 : ℝ) then (x.2 : ℝ) else 0) g) 0

theorem fzStep_nilR (t : ℝ) : fzStepR [] t = 0 := rfl

theorem fzStep_consR (x : ℝ × ℝ) (l : List (ℝ × ℝ)) (t : ℝ) :
    fzStepR (x :: l) t = max (if t ≤ (x.1 : ℝ) then (x.2 : ℝ) else 0) (fzStepR l t) := rfl

theorem fzStep_nonnegR (l : List (ℝ × ℝ)) (t : ℝ) : 0 ≤ fzStepR l t := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => rw [fzStep_consR]; exact ih.trans (le_max_right _ _)

theorem fzStep_antitoneR (l : List (ℝ × ℝ)) (hd : ∀ x ∈ l, 0 ≤ x.2) : Antitone (fzStepR l) := by
  induction l with
  | nil => exact fun _ _ _ => le_rfl
  | cons x l ih =>
    intro s t hst
    rw [fzStep_consR, fzStep_consR]
    refine max_le_max ?_ (ih (fun y hy => hd y (List.mem_cons_of_mem _ hy)) hst)
    have hx : (0 : ℝ) ≤ x.2 := by exact_mod_cast hd x List.mem_cons_self
    by_cases ht : t ≤ (x.1 : ℝ)
    · rw [ite_eq_left ht, ite_eq_left (hst.trans ht)]
    · rw [ite_eq_right ht]; split_ifs <;> simp [hx]

theorem fzStep_permR {l l' : List (ℝ × ℝ)} (h : l.Perm l') : fzStepR l = fzStepR l' := by
  funext t
  induction h with
  | nil => rfl
  | cons x _ ih => rw [fzStep_consR, fzStep_consR, ih]
  | swap x y l =>
    rw [fzStep_consR, fzStep_consR, fzStep_consR, fzStep_consR, ← max_assoc, ← max_assoc, max_comm
      (if t ≤ (y.1 : ℝ) then (y.2 : ℝ) else 0)]
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

/-- below every membership, the step function is the largest value -/
theorem fzStep_of_leR (l : List (ℝ × ℝ)) (t : ℝ) (h : ∀ x ∈ l, t ≤ (x.1 : ℝ)) :
    fzStepR l t = (sndMax l : ℝ) := by
  induction l with
  | nil => simp [fzStep_nilR, sndMax]
  | cons x l ih =>
    rw [fzStep_consR, ite_eq_left (h x List.mem_cons_self), ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp [sndMax, List.foldr_cons]

/-- adding a pair of least membership adds its excess over the rest, below its membership -/
theorem fzStep_cons_of_leR (x : ℝ × ℝ) (l : List (ℝ × ℝ)) (hx : ∀ y ∈ l, x.1 ≤ y.1) (t : ℝ) :
    fzStepR (x :: l) t =
      fzStepR l t + (if t ≤ (x.1 : ℝ) then ((max 0 (x.2 - sndMax l) : ℝ) : ℝ) else 0) := by
  rw [fzStep_consR]
  by_cases ht : t ≤ (x.1 : ℝ)
  · rw [ite_eq_left ht, ite_eq_left ht, fzStep_of_leR l t fun y hy => ht.trans (by exact_mod_cast hx y hy)]
    push_cast
    rcases le_total (x.2 : ℝ) (sndMax l : ℝ) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [ite_eq_right ht, ite_eq_right ht, add_zero, max_eq_right (fzStep_nonnegR l t)]

/-- the fuzzy fold of a sorted list is the integral of its step function -/
theorem fzFold_eq_integralR : ∀ l : List (ℝ × ℝ), l.Pairwise fstLe →
    (∀ x ∈ l, 0 ≤ x.1 ∧ x.1 ≤ 1) → (∀ x ∈ l, 0 ≤ x.2) →
    (fzFold l : ℝ) = ∫ t in (0 : ℝ)..1, fzStepR l t
  | [], _, _, _ => by simp [fzFold, fzStep_nilR]
  | x :: l, hs, hm, hd => by
    have hs' := List.pairwise_cons.1 hs
    have ih := fzFold_eq_integralR l hs'.2 (fun y hy => hm y (List.mem_cons_of_mem _ hy))
      (fun y hy => hd y (List.mem_cons_of_mem _ hy))
    have e : fzStepR (x :: l) = fun t => fzStepR l t +
        (if t ≤ (x.1 : ℝ) then ((max 0 (x.2 - sndMax l) : ℝ) : ℝ) else 0) :=
      funext (fzStep_cons_of_leR x l hs'.1)
    rw [e, intervalIntegral.integral_add
      ((fzStep_antitoneR l fun y hy => hd y (List.mem_cons_of_mem _ hy)).intervalIntegrable)
      (step_intervalIntegrable _ _), ← ih,
      integral_step _ _ (by exact_mod_cast (hm x List.mem_cons_self).1)
        (by exact_mod_cast (hm x List.mem_cons_self).2)]
    simp only [fzFold]
    push_cast
    ring

/-- **the fuzzy maximum is the integral** `∫₀¹ max {δ : m ≥ t} dt` -/
theorem fuzzyMax_eq_integralR (l : List (ℝ × ℝ)) (hm : ∀ x ∈ l, 0 ≤ x.1 ∧ x.1 ≤ 1)
    (hd : ∀ x ∈ l, 0 ≤ x.2) : (fuzzyMax l : ℝ) = ∫ t in (0 : ℝ)..1, fzStepR l t := by
  unfold fuzzyMax
  rw [fzFold_eq_integralR _ (List.pairwise_insertionSort fstLe l)
    (fun x hx => hm x ((List.mem_insertionSort fstLe).1 hx))
    (fun x hx => hd x ((List.mem_insertionSort fstLe).1 hx)),
    fzStep_permR (List.perm_insertionSort fstLe l)]


theorem fzStep_crispR {ι : Type} (L : List ι) (m d : ι → ℝ) (hm : ∀ i ∈ L, m i = 0 ∨ m i = 1)
    (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
    fzStepR (L.map fun i => (m i, d i)) t =
      ((L.foldr (fun i g => max (if m i = 1 then d i else 0) g) 0 : ℝ) : ℝ) := by
  induction L with
  | nil => simp [fzStep_nilR]
  | cons i L ih =>
    simp only [List.map_cons, fzStep_consR, List.foldr_cons]
    rw [ih fun j hj => hm j (List.mem_cons_of_mem _ hj)]
    congr 1
    rcases hm i List.mem_cons_self with h | h
    · rw [h]
      have h' : ¬ t ≤ ((0 : ℝ) : ℝ) := by push_cast; exact not_le.2 ht.1
      rw [ite_eq_right h']
      simp
    · rw [h]
      have h' : t ≤ ((1 : ℝ) : ℝ) := by push_cast; exact ht.2
      rw [ite_eq_left h']
      simp

/-- **crisp memberships**: if every membership is `0` or `1`, the fuzzy maximum is the
maximum of the values of membership `1` -/
theorem fuzzyMax_crispR {ι : Type} (L : List ι) (m d : ι → ℝ) (hm : ∀ i ∈ L, m i = 0 ∨ m i = 1)
    (hd : ∀ i ∈ L, 0 ≤ d i) :
    fuzzyMax (L.map fun i => (m i, d i)) = lmax d (L.filter fun i => m i = 1) := by
  rw [← foldr_ite_eq_lmax L (fun i => m i = 1) d hd]
  have hl : ∀ x ∈ L.map (fun i => (m i, d i)), 0 ≤ x.1 ∧ x.1 ≤ 1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    rcases hm i hi with h | h <;> simp [h]
  have hdl : ∀ x ∈ L.map (fun i => (m i, d i)), 0 ≤ x.2 := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact hd i hi
  rw [fuzzyMax_eq_integralR _ hl hdl,
    intervalIntegral.integral_congr_ae (g := fun _ => ((L.foldr (fun i g =>
      max (if m i = 1 then d i else 0) g) 0 : ℝ) : ℝ)) (Filter.Eventually.of_forall fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        exact fzStep_crispR L m d hm t ht)]
  simp

/-! #### The Lipschitz bound -/


section lipR
variable {ι : Type*} (m d m' d' : ι → ℝ)

/-- the pointwise bound on the difference of two steps -/
noncomputable def stepBndR (i : ι) (t : ℝ) : ℝ :=
  (if t ≤ (m i : ℝ) then (|d i - d' i| : ℝ) else 0) +
    ((if t ≤ (max (m i) (m' i) : ℝ) then (d' i : ℝ) else 0) -
      (if t ≤ (min (m i) (m' i) : ℝ) then (d' i : ℝ) else 0))

theorem step_sub_leR (i : ι) (hd' : 0 ≤ d' i) (t : ℝ) :
    |(if t ≤ (m i : ℝ) then (d i : ℝ) else 0) - (if t ≤ (m' i : ℝ) then (d' i : ℝ) else 0)| ≤
      stepBndR m d m' d' i t := by
  have hd'r : (0 : ℝ) ≤ d' i := by exact_mod_cast hd'
  unfold stepBndR
  by_cases h1 : t ≤ (m i : ℝ) <;> by_cases h2 : t ≤ (m' i : ℝ)
  · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1, ite_eq_left (le_max_of_le_left h1), ite_eq_left (le_min h1 h2)]
    simp
  · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h1, ite_eq_left (le_max_of_le_left h1),
      ite_eq_right fun h => h2 (h.trans (min_le_right _ _))]
    have := abs_sub_abs_le_abs_sub (d i : ℝ) (d' i)
    rw [abs_of_nonneg hd'r] at this
    rw [sub_zero, sub_zero]
    linarith
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left (le_max_of_le_right h2),
      ite_eq_right fun h => h1 (h.trans (min_le_left _ _))]
    simp [abs_of_nonneg hd'r]
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right fun h => by
        rcases le_max_iff.1 h with h | h
        exacts [h1 h, h2 h],
      ite_eq_right fun h => h1 (h.trans (min_le_left _ _))]
    simp

theorem stepBnd_intervalIntegrableR (i : ι) :
    IntervalIntegrable (stepBndR m d m' d' i) volume 0 1 :=
  (step_intervalIntegrable _ _).add ((step_intervalIntegrable _ _).sub (step_intervalIntegrable _ _))

theorem integral_stepBndR (i : ι) (hm : 0 ≤ m i ∧ m i ≤ 1) (hm' : 0 ≤ m' i ∧ m' i ≤ 1) :
    ∫ t in (0 : ℝ)..1, stepBndR m d m' d' i t =
      ((m i * |d i - d' i| + d' i * |m i - m' i| : ℝ) : ℝ) := by
  unfold stepBndR
  rw [intervalIntegral.integral_add (step_intervalIntegrable _ _)
      ((step_intervalIntegrable _ _).sub (step_intervalIntegrable _ _)),
    intervalIntegral.integral_sub (step_intervalIntegrable _ _) (step_intervalIntegrable _ _),
    integral_step _ _ (by exact_mod_cast hm.1) (by exact_mod_cast hm.2),
    integral_step _ _ (by exact_mod_cast le_max_of_le_left hm.1)
      (by exact_mod_cast max_le hm.2 hm'.2),
    integral_step _ _ (by exact_mod_cast le_min hm.1 hm'.1)
      (by exact_mod_cast (min_le_left _ _).trans hm.2)]
  have : |m i - m' i| = max (m i) (m' i) - min (m i) (m' i) := by
    rcases le_total (m i) (m' i) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (by linarith)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
  rw [this]
  push_cast
  ring

theorem fzStep_sub_leR (L : List ι) (hd' : ∀ i ∈ L, 0 ≤ d' i) (t : ℝ) :
    |fzStepR (L.map fun i => (m i, d i)) t - fzStepR (L.map fun i => (m' i, d' i)) t| ≤
      (L.map fun i => stepBndR m d m' d' i t).sum := by
  induction L with
  | nil => simp [fzStep_nilR]
  | cons i L ih =>
    simp only [List.map_cons, fzStep_consR, List.sum_cons]
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · exact (step_sub_leR m d m' d' i (hd' i List.mem_cons_self) t).trans
        (le_add_of_nonneg_right (List.sum_nonneg fun x hx => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
          exact (abs_nonneg _).trans (step_sub_leR m d m' d' j
            (hd' j (List.mem_cons_of_mem _ hj)) t)))
    · exact (ih fun j hj => hd' j (List.mem_cons_of_mem _ hj)).trans
        (le_add_of_nonneg_left ((abs_nonneg _).trans (step_sub_leR m d m' d' i
          (hd' i List.mem_cons_self) t)))

theorem integral_list_sum {F : ι → ℝ → ℝ} (L : List ι)
    (hF : ∀ i ∈ L, IntervalIntegrable (F i) volume 0 1) :
    IntervalIntegrable (fun t => (L.map fun i => F i t).sum) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, (L.map fun i => F i t).sum = (L.map fun i => ∫ t in (0 : ℝ)..1, F i t).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => hF j (List.mem_cons_of_mem _ hj)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨(hF i List.mem_cons_self).add h1, by
      rw [intervalIntegral.integral_add (hF i List.mem_cons_self) h1, h2]⟩

/-- **the Lipschitz bound of the fuzzy maximum**: moving a value changes it by at most the
membership times the move, moving a membership by at most the value times the move -/
theorem fuzzyMax_sub_leR (L : List ι) (hm : ∀ i ∈ L, 0 ≤ m i ∧ m i ≤ 1)
    (hm' : ∀ i ∈ L, 0 ≤ m' i ∧ m' i ≤ 1) (hd : ∀ i ∈ L, 0 ≤ d i) (hd' : ∀ i ∈ L, 0 ≤ d' i) :
    |fuzzyMax (L.map fun i => (m i, d i)) - fuzzyMax (L.map fun i => (m' i, d' i))| ≤
      (L.map fun i => m i * |d i - d' i| + d' i * |m i - m' i|).sum := by
  have hl : ∀ x ∈ L.map (fun i => (m i, d i)), 0 ≤ x.1 ∧ x.1 ≤ 1 := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact hm i hi
  have hl' : ∀ x ∈ L.map (fun i => (m' i, d' i)), 0 ≤ x.1 ∧ x.1 ≤ 1 := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact hm' i hi
  have hdl : ∀ x ∈ L.map (fun i => (m i, d i)), 0 ≤ x.2 := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact hd i hi
  have hdl' : ∀ x ∈ L.map (fun i => (m' i, d' i)), 0 ≤ x.2 := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact hd' i hi
  have hi1 := (fzStep_antitoneR _ hdl).intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have hi2 := (fzStep_antitoneR _ hdl').intervalIntegrable (μ := volume) (a := 0) (b := 1)
  obtain ⟨hs1, hs2⟩ := integral_list_sum (F := stepBndR m d m' d') L
    fun i _ => stepBnd_intervalIntegrableR m d m' d' i
  rw [fuzzyMax_eq_integralR _ hl hdl,
    fuzzyMax_eq_integralR _ hl' hdl', ← intervalIntegral.integral_sub hi1 hi2]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  refine (intervalIntegral.integral_mono_on zero_le_one (hi1.sub hi2).abs hs1
    fun t _ => fzStep_sub_leR m d m' d' L hd' t).trans (le_of_eq ?_)
  rw [hs2]
  exact congrArg List.sum (List.map_congr_left fun i hi => integral_stepBndR m d m' d' i (hm i hi) (hm' i hi))

end lipR

/-! #### From the reals to every Archimedean ordered field -/

section transport
variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L] (e : K →+* L) (he : StrictMono e)
include he

theorem sndMax_map (l : List (K × K)) : e (sndMax l) = sndMax (l.map (Prod.map e e)) := by
  induction l with
  | nil => exact map_zero e
  | cons x l ih =>
    show e (max x.2 (sndMax l)) = max (e x.2) (sndMax (l.map (Prod.map e e)))
    rw [he.monotone.map_max, ih]

theorem fzFold_map : ∀ l : List (K × K), e (fzFold l) = fzFold (l.map (Prod.map e e))
  | [] => map_zero e
  | x :: l => by
    show e (x.1 * max 0 (x.2 - sndMax l) + fzFold l) =
      e x.1 * max 0 (e x.2 - sndMax (l.map (Prod.map e e))) + fzFold (l.map (Prod.map e e))
    rw [map_add, map_mul, he.monotone.map_max, map_zero, map_sub, sndMax_map e he, fzFold_map l]

/-- the fuzzy maximum commutes with an order embedding -/
theorem fuzzyMax_map (l : List (K × K)) : e (fuzzyMax l) = fuzzyMax (l.map (Prod.map e e)) := by
  unfold fuzzyMax
  rw [fzFold_map e he, List.map_insertionSort fstLe fstLe (Prod.map e e) l fun a _ b _ =>
    (show a.1 ≤ b.1 ↔ e a.1 ≤ e b.1 from he.le_iff_le.symm)]

theorem abs_map_of_strictMono (x : K) : e |x| = |e x| := by
  rw [abs_eq_max_neg, abs_eq_max_neg, he.monotone.map_max, map_neg]

end transport

/-- the order embedding of an Archimedean ordered field into the reals -/
noncomputable def toReal (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] : K →+* ℝ :=
  (ConditionallyCompleteLinearOrderedField.inducedOrderRingHom K ℝ).toRingHom

theorem toReal_strictMono (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] : StrictMono (toReal K) :=
  Monotone.strictMono_of_injective
    (fun _ _ h => (ConditionallyCompleteLinearOrderedField.inducedOrderRingHom K ℝ).monotone' h)
    (toReal K).injective

section arch
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

/-- **the Lipschitz bound of the fuzzy maximum**: moving a value changes it by at most the
membership times the move, moving a membership by at most the value times the move -/
theorem fuzzyMax_sub_le {ι : Type*} (m d m' d' : ι → K) (L : List ι)
    (hm : ∀ i ∈ L, 0 ≤ m i ∧ m i ≤ 1)
    (hm' : ∀ i ∈ L, 0 ≤ m' i ∧ m' i ≤ 1) (hd : ∀ i ∈ L, 0 ≤ d i) (hd' : ∀ i ∈ L, 0 ≤ d' i) :
    |fuzzyMax (L.map fun i => (m i, d i)) - fuzzyMax (L.map fun i => (m' i, d' i))| ≤
      (L.map fun i => m i * |d i - d' i| + d' i * |m i - m' i|).sum := by
  have he := toReal_strictMono K
  have h0 : ∀ x : K, 0 ≤ x → 0 ≤ toReal K x := fun x hx => by
    rw [← map_zero (toReal K)]; exact he.monotone hx
  have h1 : ∀ x : K, x ≤ 1 → toReal K x ≤ 1 := fun x hx => by
    rw [← map_one (toReal K)]; exact he.monotone hx
  rw [← he.le_iff_le, abs_map_of_strictMono _ he, map_sub, fuzzyMax_map _ he, fuzzyMax_map _ he,
    map_list_sum, List.map_map, List.map_map, List.map_map]
  refine (fuzzyMax_sub_leR (fun i => toReal K (m i)) (fun i => toReal K (d i))
    (fun i => toReal K (m' i)) (fun i => toReal K (d' i)) L
    (fun i hi => ⟨h0 _ (hm i hi).1, h1 _ (hm i hi).2⟩)
    (fun i hi => ⟨h0 _ (hm' i hi).1, h1 _ (hm' i hi).2⟩)
    (fun i hi => h0 _ (hd i hi)) (fun i hi => h0 _ (hd' i hi))).trans (le_of_eq ?_)
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, map_add, map_mul, abs_map_of_strictMono _ he, map_sub]

end arch


section tend
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
  [TopologicalSpace K] [OrderTopology K]

open Filter Topology in
/-- **convergence of the fuzzy maximum**: memberships converge, and so do the values of the
pairs whose limit membership is positive; the other values only need to stay in `[0, 1]` -/
theorem tendsto_fuzzyMax {β ι : Type*} {F : Filter β} (L : List ι) (m d : β → ι → K)
    (m0 d0 : ι → K) (hm : ∀ b, ∀ i ∈ L, 0 ≤ m b i ∧ m b i ≤ 1)
    (hm0 : ∀ i ∈ L, 0 ≤ m0 i ∧ m0 i ≤ 1) (hd : ∀ b, ∀ i ∈ L, 0 ≤ d b i ∧ d b i ≤ 1)
    (hd0 : ∀ i ∈ L, 0 ≤ d0 i ∧ d0 i ≤ 1)
    (Hm : ∀ i ∈ L, Tendsto (fun b => m b i) F (𝓝 (m0 i)))
    (Hd : ∀ i ∈ L, m0 i ≠ 0 → Tendsto (fun b => d b i) F (𝓝 (d0 i))) :
    Tendsto (fun b => fuzzyMax (L.map fun i => (m b i, d b i))) F
      (𝓝 (fuzzyMax (L.map fun i => (m0 i, d0 i)))) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hb : Tendsto (fun b => (L.map fun i => m b i * |d b i - d0 i| + d0 i * |m b i - m0 i|).sum)
      F (𝓝 0) := by
    have : (0 : K) = (L.map fun _ => (0 : K)).sum := by simp
    rw [this]
    refine tendsto_list_sum _ fun i hi => ?_
    have h2 : Tendsto (fun b => d0 i * |m b i - m0 i|) F (𝓝 0) := by
      have := ((Hm i hi).sub (tendsto_const_nhds (x := m0 i))).abs.const_mul (d0 i)
      simpa using this
    rw [← add_zero (0 : K)]
    refine Tendsto.add ?_ h2
    by_cases h0 : m0 i = 0
    · have hm' := Hm i hi
      rw [h0] at hm'
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hm'
        (fun b => mul_nonneg (hm b i hi).1 (abs_nonneg _)) (fun b => ?_)
      have : |d b i - d0 i| ≤ 1 := abs_sub_le_iff.2
        ⟨by linarith [(hd b i hi).2, (hd0 i hi).1], by linarith [(hd b i hi).1, (hd0 i hi).2]⟩
      exact (mul_le_mul_of_nonneg_left this (hm b i hi).1).trans (le_of_eq (mul_one _))
    · have := (Hm i hi).mul ((Hd i hi h0).sub (tendsto_const_nhds (x := d0 i))).abs
      simpa using this
  have hb' := hb.neg
  rw [neg_zero] at hb'
  have H := fun b => abs_le.1 (fuzzyMax_sub_le (m b) (d b) m0 d0 L (hm b) hm0
    (fun i hi => (hd b i hi).1) (fun i hi => (hd0 i hi).1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hb' hb (fun b => (H b).1) (fun b => (H b).2)

end tend

end fuzzy

/-! ### The definition of PLW -/

variable {I : Type} {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section defs
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O K)

/-- `Z*`: the largest cell mass at `p` over all scenarios and own pasts -/
def zStar (p : Path T) : K :=
  pmax fun τ => rmax T fun r => pmax fun h => cellMass IM ag G T τ h r p

/-- the membership `m(ζ, h) = Z(ζ, h) / Z*` of the scenario `ζ = (τ, r)` and the own past `h`
(`0` if `Z* = 0`) -/
def membW (τ h : Profile S) (r : Res T) (p : Path T) : K :=
  cellMass IM ag G T τ h r p / zStar IM ag G T p

/-- the shortfall `δ(ζ, h) = ω_{y,a}(ζ, h) − ω_y(ζ, h)` of the action `a` of label `y` in the
cell of `(ζ, h)` (eodpsuw's term for one own past) -/
def shortW (τ h : Profile S) (r : Res T) (p : Path T) (y : S.Y) (a : S.Act y) : K :=
  (pmin fun σ => cellLike IM ag G ε T τ h r p (Function.update σ y a)) -
    (pmin fun σ => cellLike IM ag G ε T τ h r p σ)

/-- PLW's per-scenario term of the action `a` of label `y` at `p`: the fuzzy maximum of the
shortfalls over the own pasts, weighted by their memberships -/
def riskZ_eodksuw_Dec (τ : Profile S) (r : Res T) (p : Path T) (y : S.Y) (a : S.Act y) : K :=
  fuzzyMax (S.allProfiles.map fun h =>
    (membW IM ag G T τ h r p, shortW IM ag G ε T τ h r p y a))

/-- PLW's per-scenario term of the step `s` at `p` -/
def riskZ_eodksuw (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) : K :=
  match s.actAt with
  | some ⟨y, a⟩ => riskZ_eodksuw_Dec IM ag G ε T τ r p y a
  | none => 0

/-- PLW, backward: the crisp maximum over the scenarios of the sum along the path -/
def Rb_eodksuw (p : Path T) : K := pmax fun τ => rmax T fun r => pathSum ag G T (riskZ_eodksuw IM ag G ε T τ r) p

/-- the scenario maximum of PLW's term of a step -/
def rho_eodksuw (p : Path T) (s : Step p.subtree) : K :=
  pmax fun τ => rmax T fun r => riskZ_eodksuw IM ag G ε T τ r p s

/-- PLW, forward -/
def Rf_eodksuw (p : Path T) : K := stepMax T (rho_eodksuw IM ag G ε T) p

end defs

/-- PLW, relative to an information model -/
def eodksuw (IM : InfoModels K) : RF K where
  Rb S ag T ε _ G p := Rb_eodksuw (IM S _) ag G ε T p
  Rf S ag T ε _ G p := Rf_eodksuw (IM S _) ag G ε T p

/-- PLW.t: the atom closure of PLW -/
def eodksuw_t (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K :=
  (eodksuw (ownerInfos K)).atomClosure

/-! ### Basic properties -/

section general
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K}

theorem cellMass_nonneg (τ h : Profile S) (r : Res T) (p : Path T) :
    0 ≤ cellMass IM ag G T τ h r p :=
  List.sum_nonneg fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact (Path.prob_pos_of_reachP _ r q ((mem_cellE IM ag G).1 hq).2).le

theorem cellMass_le_zStar (τ h : Profile S) (r : Res T) (p : Path T) :
    cellMass IM ag G T τ h r p ≤ zStar IM ag G T p :=
  (le_pmax (fun h => cellMass IM ag G T τ h r p) h).trans
    ((le_rmax (fun r => pmax fun h => cellMass IM ag G T τ h r p) r).trans
      (le_pmax (fun τ => rmax T fun r => pmax fun h => cellMass IM ag G T τ h r p) τ))

theorem zStar_nonneg (p : Path T) : 0 ≤ zStar IM ag G T p :=
  (cellMass_nonneg IM ag G S.defaultProfile S.defaultProfile (Res.default T) p).trans
    (cellMass_le_zStar IM ag G _ _ _ p)

theorem membW_nonneg (τ h : Profile S) (r : Res T) (p : Path T) : 0 ≤ membW IM ag G T τ h r p :=
  div_nonneg (cellMass_nonneg IM ag G τ h r p) (zStar_nonneg IM ag G p)

theorem membW_le_one (τ h : Profile S) (r : Res T) (p : Path T) : membW IM ag G T τ h r p ≤ 1 := by
  unfold membW
  rcases (zStar_nonneg IM ag G p).eq_or_lt with hz | hz
  · rw [← hz, div_zero]; exact zero_le_one
  · exact (div_le_one hz).2 (cellMass_le_zStar IM ag G τ h r p)

theorem cellLike_nonneg (hT : T.WF) (τ h : Profile S) (r : Res T) (p : Path T) (σ : Profile S) :
    0 ≤ cellLike IM ag G ε T τ h r p σ :=
  div_nonneg (List.sum_nonneg fun x hx => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (Path.prob_pos_of_reachP _ r q ((mem_cellE IM ag G).1 hq).2).le
      (likeAt_nonneg ag G ε σ τ hT r q)) (cellMass_nonneg IM ag G τ h r p)

theorem cellLike_le_one (hT : T.WF) (τ h : Profile S) (r : Res T) (p : Path T) (σ : Profile S) :
    cellLike IM ag G ε T τ h r p σ ≤ 1 := by
  unfold cellLike
  rcases (cellMass_nonneg IM ag G τ h r p).eq_or_lt with hz | hz
  · rw [← hz, div_zero]; exact zero_le_one
  · refine (div_le_one hz).2 ?_
    unfold cellMass
    refine List.sum_le_sum fun q hq => ?_
    have := Path.prob_pos_of_reachP _ r q ((mem_cellE IM ag G).1 hq).2
    exact (mul_le_mul_of_nonneg_left (likeAt_le_one ag G ε σ τ hT r q) this.le).trans
      (le_of_eq (mul_one _))

theorem shortW_nonneg (τ h : Profile S) (r : Res T) (p : Path T) (y : S.Y) (a : S.Act y) :
    0 ≤ shortW IM ag G ε T τ h r p y a :=
  sub_nonneg.2 (le_pmin fun _ => pmin_le (fun σ => cellLike IM ag G ε T τ h r p σ) _)

theorem shortW_le_one (hT : T.WF) (τ h : Profile S) (r : Res T) (p : Path T) (y : S.Y)
    (a : S.Act y) : shortW IM ag G ε T τ h r p y a ≤ 1 := by
  unfold shortW
  have h1 := (pmin_le (fun σ => cellLike IM ag G ε T τ h r p (Function.update σ y a))
    S.defaultProfile).trans (cellLike_le_one IM ag G ε hT τ h r p _)
  have h2 := le_pmin fun σ => cellLike_nonneg IM ag G ε hT τ h r p σ
  linarith

theorem riskZ_eodksuw_Dec_nonneg (τ : Profile S) (r : Res T) (p : Path T) (y : S.Y) (a : S.Act y) :
    0 ≤ riskZ_eodksuw_Dec IM ag G ε T τ r p y a :=
  fuzzyMax_nonneg _ fun x hx => by
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx
    exact membW_nonneg IM ag G τ h r p

theorem riskZ_eodksuw_eq_dec (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) {y : S.Y}
    {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) :
    riskZ_eodksuw IM ag G ε T τ r p s = riskZ_eodksuw_Dec IM ag G ε T τ r p y a := by
  unfold riskZ_eodksuw
  rw [hs]

theorem riskZ_eodksuw_eq_zero_of_actAt_none (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree)
    (hs : s.actAt = none) : riskZ_eodksuw IM ag G ε T τ r p s = 0 := by
  unfold riskZ_eodksuw
  rw [hs]

theorem riskZ_eodksuw_nonneg (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) :
    0 ≤ riskZ_eodksuw IM ag G ε T τ r p s := by
  unfold riskZ_eodksuw
  split
  · exact riskZ_eodksuw_Dec_nonneg IM ag G ε τ r p _ _
  · exact le_rfl

/-- the scenario maximum of a decision step, as a function of its label and action -/
def rho_eodksuw_Dec (p : Path T) (y : S.Y) (a : S.Act y) : K :=
  pmax fun τ => rmax T fun r => riskZ_eodksuw_Dec IM ag G ε T τ r p y a

theorem rho_eodksuw_eq_dec (p : Path T) (s : Step p.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) : rho_eodksuw IM ag G ε T p s = rho_eodksuw_Dec IM ag G ε p y a := by
  unfold rho_eodksuw rho_eodksuw_Dec
  exact pmax_congr fun τ => rmax_congr fun r => riskZ_eodksuw_eq_dec IM ag G ε τ r p s hs

/-- a term all of whose shortfalls vanish is `0` -/
theorem riskZ_eodksuw_Dec_eq_zero (τ : Profile S) (r : Res T) (p : Path T) (y : S.Y) (a : S.Act y)
    (h : ∀ h' : Profile S, shortW IM ag G ε T τ h' r p y a = 0) :
    riskZ_eodksuw_Dec IM ag G ε T τ r p y a = 0 :=
  fuzzyMax_eq_zero _ fun x hx => by
    obtain ⟨h', -, rfl⟩ := List.mem_map.1 hx
    exact h h'

/-- a step with a single action carries no term -/
theorem riskZ_eodksuw_eq_zero_of_single (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree)
    (h : ∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y, b = a) :
    riskZ_eodksuw IM ag G ε T τ r p s = 0 := by
  unfold riskZ_eodksuw
  cases hs : s.actAt with
  | none => rfl
  | some ya =>
    obtain ⟨y, a⟩ := ya
    simp only
    refine riskZ_eodksuw_Dec_eq_zero IM ag G ε τ r p y a fun h' => ?_
    unfold shortW
    rw [sub_eq_zero]
    exact pmin_congr fun σ => by rw [← h y a hs (σ y), Function.update_eq_self]

/-- the term of a step at a node of a non-member is zero -/
theorem riskZ_eodksuw_eq_zero_of_not_mem (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree)
    (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) : riskZ_eodksuw IM ag G ε T τ r p s = 0 := by
  match hs : s.actAt with
  | none => exact riskZ_eodksuw_eq_zero_of_actAt_none IM ag G ε τ r p s hs
  | some ⟨y, a⟩ =>
    have hy := h y (Step.label_of_actAt s hs)
    rw [riskZ_eodksuw_eq_dec IM ag G ε τ r p s hs]
    refine riskZ_eodksuw_Dec_eq_zero IM ag G ε τ r p y a fun h' => ?_
    unfold shortW
    rw [sub_eq_zero]
    refine pmin_congr fun σ => ?_
    unfold cellLike
    congr 2
    refine List.map_congr_left fun q _ => ?_
    rw [likeAt_congr_mem ag G ε τ (fun y' hy' =>
      Function.update_of_ne (fun h : y' = y => hy (h ▸ hy')) a σ) r q]

theorem rho_eodksuw_eq_zero_of_not_mem (p : Path T) (s : Step p.subtree)
    (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) : rho_eodksuw IM ag G ε T p s = 0 := by
  unfold rho_eodksuw
  rw [pmax_congr fun τ => rmax_congr fun r => riskZ_eodksuw_eq_zero_of_not_mem IM ag G ε τ r p s h,
    Voting.rmax_const, Voting.pmax_const]

theorem rho_eodksuw_nonneg (p : Path T) (s : Step p.subtree) : 0 ≤ rho_eodksuw IM ag G ε T p s := by
  unfold rho_eodksuw
  obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r => riskZ_eodksuw IM ag G ε T τ r p s
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => riskZ_eodksuw IM ag G ε T τ r p s
  rw [hτ, hr]
  exact riskZ_eodksuw_nonneg IM ag G ε τ r p s

theorem Rf_eodksuw_nonneg (p : Path T) : 0 ≤ Rf_eodksuw IM ag G ε T p :=
  lmax_nonneg' _ fun s _ => rho_eodksuw_nonneg IM ag G ε p s

theorem Rb_eodksuw_nonneg (p : Path T) : 0 ≤ Rb_eodksuw IM ag G ε T p := by
  unfold Rb_eodksuw
  obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r =>
    pathSum ag G T (riskZ_eodksuw IM ag G ε T τ r) p
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => pathSum ag G T (riskZ_eodksuw IM ag G ε T τ r) p
  rw [hτ, hr]
  exact pathSum_nonneg ag G _ (fun q s _ => riskZ_eodksuw_nonneg IM ag G ε τ r q s) p

theorem Rf_eodksuw_eq_zero_of_not_mem (p : Path T) (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) :
    Rf_eodksuw IM ag G ε T p = 0 :=
  le_antisymm (lmax_le' _ le_rfl fun s _ => (rho_eodksuw_eq_zero_of_not_mem IM ag G ε p s h).le)
    (Rf_eodksuw_nonneg IM ag G ε p)

theorem Rb_eodksuw_empty (p : Path T) : Rb_eodksuw IM ag ∅ ε T p = 0 := by
  unfold Rb_eodksuw
  rw [pmax_congr fun τ => rmax_congr fun r => pathSum_empty ag _ p, Voting.rmax_const,
    Voting.pmax_const]

theorem Rf_eodksuw_empty (p : Path T) : Rf_eodksuw IM ag ∅ ε T p = 0 :=
  Rf_eodksuw_eq_zero_of_not_mem IM ag ∅ ε p fun _ _ => by simp

/-- (BIL) for PLW -/
theorem Rb_eodksuw_eq_of_decPrefixes {p q : Path T} (h : p.decPrefixes = q.decPrefixes) :
    Rb_eodksuw IM ag G ε T p = Rb_eodksuw IM ag G ε T q := by
  unfold Rb_eodksuw
  exact pmax_congr fun τ => rmax_congr fun r => by
    rw [pathSum_eq_decPrefixes, pathSum_eq_decPrefixes, h]

/-- (MBF) for PLW -/
theorem Rf_eodksuw_le_Rb_eodksuw (p : Path T) (hp : p.subtree.isGdec ag G = true) :
    ∃ (σ : Profile S) (q : Path p.subtree), q.subtree.isOutcome = true ∧
      q.follows ag G σ = true ∧ Rf_eodksuw IM ag G ε T p ≤ Rb_eodksuw IM ag G ε T (p.append q) := by
  obtain ⟨s, -, hmax⟩ := exists_lmax_eq (rho_eodksuw IM ag G ε T p) (Step.all_ne_nil_of_isGdec p hp)
  refine ⟨s.profile S.defaultProfile, .cons s (Path.followTo (s.profile S.defaultProfile) s.target),
    Path.followTo_isOutcome _ _, Step.follows_cons_profile ag G s _, ?_⟩
  unfold Rf_eodksuw stepMax
  rw [hmax]
  unfold rho_eodksuw
  obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r => riskZ_eodksuw IM ag G ε T τ r p s
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => riskZ_eodksuw IM ag G ε T τ r p s
  rw [hτ, hr]
  unfold Rb_eodksuw
  refine le_trans ?_ (le_pmax _ τ)
  refine le_trans ?_ (le_rmax _ r)
  exact le_pathSum_of_mem ag G _ (fun q s _ => riskZ_eodksuw_nonneg IM ag G ε τ r q s) _
    (Path.mem_prefixes_append_cons p s _) hp

/-- forward responsibility of PLW as a maximum over the actions of the label -/
theorem Rf_eodksuw_eq_lmax (p : Path T) {y : S.Y} (hp : p.subtree.label? = some y) :
    Rf_eodksuw IM ag G ε T p = lmax (rho_eodksuw_Dec IM ag G ε p y) (S.act y).elems :=
  stepMax_eq_lmax_act _ (fun y a => rho_eodksuw_Dec IM ag G ε p y a) p hp fun s _ hs =>
    rho_eodksuw_eq_dec IM ag G ε p s hs

/-! #### Positions with the same class -/

theorem cellMass_congr_cls {p q : Path T} (hc : ∀ x, x ∈ IM.cls T ag G p ↔ x ∈ IM.cls T ag G q)
    (τ h : Profile S) (r : Res T) : cellMass IM ag G T τ h r p = cellMass IM ag G T τ h r q := by
  unfold cellMass
  rw [((cellE_perm_of_cls IM ag G hc τ h r).map _).sum_eq]

theorem zStar_congr_cls {p q : Path T} (hc : ∀ x, x ∈ IM.cls T ag G p ↔ x ∈ IM.cls T ag G q) :
    zStar IM ag G T p = zStar IM ag G T q := by
  unfold zStar
  exact pmax_congr fun τ => rmax_congr fun r => pmax_congr fun h => cellMass_congr_cls IM ag G hc τ h r

theorem riskZ_eodksuw_Dec_congr_cls {p q : Path T} (hc : ∀ x, x ∈ IM.cls T ag G p ↔ x ∈ IM.cls T ag G q)
    (τ : Profile S) (r : Res T) (y : S.Y) (a : S.Act y) :
    riskZ_eodksuw_Dec IM ag G ε T τ r p y a = riskZ_eodksuw_Dec IM ag G ε T τ r q y a := by
  unfold riskZ_eodksuw_Dec membW shortW
  congr 1
  refine List.map_congr_left fun h _ => ?_
  rw [cellMass_congr_cls IM ag G hc, zStar_congr_cls IM ag G hc,
    pmin_congr fun σ => cellLike_congr_cls IM ag G ε hc τ h r _,
    pmin_congr fun σ => cellLike_congr_cls IM ag G ε hc τ h r σ]

theorem rho_eodksuw_Dec_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) (y' : S.Y) (a : S.Act y') :
    rho_eodksuw_Dec ownerInfo ag G ε p y' a = rho_eodksuw_Dec ownerInfo ag G ε q y' a := by
  unfold rho_eodksuw_Dec
  exact pmax_congr fun τ => rmax_congr fun r => riskZ_eodksuw_Dec_congr_cls ownerInfo ag G ε
    (fun x => by rw [ownerInfo_mem_cls ag G hp, ownerInfo_mem_cls ag G hq]) τ r y' a

/-- (FIU) for PLW under the paper's information model -/
theorem Rf_eodksuw_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) : Rf_eodksuw ownerInfo ag G ε T p = Rf_eodksuw ownerInfo ag G ε T q := by
  rw [Rf_eodksuw_eq_lmax ownerInfo ag G ε p hp, Rf_eodksuw_eq_lmax ownerInfo ag G ε q hq]
  exact lmax_congr _ fun a _ => rho_eodksuw_Dec_ownerInfo_congr ag G ε hp hq y a

/-! #### Dependence on the assignment through membership only -/

section own
variable {I' : Type} [DecidableEq I'] {ag' : OwnerMap S I'} {G' : Group I'}
  (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G')
include h

theorem cellMass_congr_own (τ h' : Profile S) (r : Res T) (p : Path T) :
    cellMass ownerInfo ag G T τ h' r p = cellMass ownerInfo ag' G' T τ h' r p := by
  unfold cellMass
  rw [cellE_congr_own ag G h]

theorem zStar_congr_own (p : Path T) : zStar ownerInfo ag G T p = zStar ownerInfo ag' G' T p := by
  unfold zStar
  exact pmax_congr fun τ => rmax_congr fun r => pmax_congr fun h' => cellMass_congr_own ag G h τ h' r p

theorem riskZ_eodksuw_congr_own (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) :
    riskZ_eodksuw ownerInfo ag G ε T τ r p s = riskZ_eodksuw ownerInfo ag' G' ε T τ r p s := by
  rcases hs : s.actAt with _ | ⟨y, a⟩
  · rw [riskZ_eodksuw_eq_zero_of_actAt_none ownerInfo ag G ε τ r p s hs,
      riskZ_eodksuw_eq_zero_of_actAt_none ownerInfo ag' G' ε τ r p s hs]
  · rw [riskZ_eodksuw_eq_dec ownerInfo ag G ε τ r p s hs, riskZ_eodksuw_eq_dec ownerInfo ag' G' ε τ r p s hs]
    unfold riskZ_eodksuw_Dec membW shortW
    congr 1
    refine List.map_congr_left fun h' _ => ?_
    rw [cellMass_congr_own ag G h, zStar_congr_own ag G h,
      pmin_congr fun σ => cellLike_congr_own ag G ε h τ h' r p _,
      pmin_congr fun σ => cellLike_congr_own ag G ε h τ h' r p σ]

theorem rho_eodksuw_congr_own (p : Path T) (s : Step p.subtree) :
    rho_eodksuw ownerInfo ag G ε T p s = rho_eodksuw ownerInfo ag' G' ε T p s :=
  pmax_congr fun τ => rmax_congr fun r => riskZ_eodksuw_congr_own ag G ε h τ r p s

theorem Rb_eodksuw_congr_own (p : Path T) : Rb_eodksuw ownerInfo ag G ε T p = Rb_eodksuw ownerInfo ag' G' ε T p := by
  unfold Rb_eodksuw
  exact pmax_congr fun τ => rmax_congr fun r =>
    (pathSum_congr ag G (fun q s _ => riskZ_eodksuw_congr_own ag G ε h τ r q s) p).trans
      (pathSum_congr_own ag G h _ p)

theorem Rf_eodksuw_congr_own (p : Path T) : Rf_eodksuw ownerInfo ag G ε T p = Rf_eodksuw ownerInfo ag' G' ε T p :=
  lmax_congr _ fun s _ => rho_eodksuw_congr_own ag G ε h p s

end own

end general

/-! ### Group and structural axioms -/

theorem eodksuw_FIU : (eodksuw (ownerInfos K)).FIU := fun _ ag _ _ ε _ i _ _ _ hp hq _ =>
  Rf_eodksuw_ownerInfo_congr ag {i} ε hp hq

theorem eodksuw_BIL (IM : InfoModels K) : (eodksuw IM).BIL := fun _ ag _ _ ε _ G _ _ _ _ hpq =>
  Rb_eodksuw_eq_of_decPrefixes (IM _ _) ag G ε hpq

theorem eodksuw_MBF (IM : InfoModels K) : (eodksuw IM).MBF := fun _ ag _ _ ε _ G p hp =>
  Rf_eodksuw_le_Rb_eodksuw (IM _ _) ag G ε p hp

theorem eodksuw_ownOnly : (eodksuw (ownerInfos K)).OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' h p
  exact ⟨Rb_eodksuw_congr_own ag G ε h p, Rf_eodksuw_congr_own ag G ε h p⟩

theorem eodksuw_Anon : (eodksuw (ownerInfos K)).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  exact ⟨(Rb_eodksuw_congr_own ag G ε (own_iff_image ag G f hf) p).symm,
    (Rf_eodksuw_congr_own ag G ε (own_iff_image ag G f hf) p).symm⟩

theorem eodksuw_IGC : (eodksuw (ownerInfos K)).IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact ⟨(Rb_eodksuw_congr_own ag G ε (own_iff_merge ag G hi hi') p).symm,
    (Rf_eodksuw_congr_own ag G ε (own_iff_merge ag G hi hi') p).symm⟩

theorem eodksuw_IGCminus : (eodksuw (ownerInfos K)).IGCminus := (eodksuw (ownerInfos K)).IGCminus_of_IGC eodksuw_IGC

theorem eodksuw_tame (IM : InfoModels K) : (eodksuw IM).Tame where
  Rb_nonneg S ag _ ε _ G p := Rb_eodksuw_nonneg (IM S _) ag G ε p
  Rf_nonneg S ag _ ε _ G p := Rf_eodksuw_nonneg (IM S _) ag G ε p
  Rb_empty S ag _ ε _ p := Rb_eodksuw_empty (IM S _) ag ε p
  Rf_empty S ag _ ε _ p := Rf_eodksuw_empty (IM S _) ag ε p

theorem eodksuw_t_GSM : (eodksuw_t K).GSM := RF.atomClosure_GSM _
theorem eodksuw_t_IGCminus : (eodksuw_t K).IGCminus := RF.atomClosure_IGCminus _ eodksuw_ownOnly
theorem eodksuw_t_Anon : (eodksuw_t K).Anon := RF.atomClosure_Anon _ eodksuw_ownOnly
theorem eodksuw_t_ASM : (eodksuw_t K).ASM := RF.atomClosure_ASM _ eodksuw_ownOnly

/-- PLW lies below PLW.t -/
theorem eodksuw_le_eodksuw_t {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (eodksuw (ownerInfos K)).Rb S ag T ε G p ≤ (eodksuw_t K).Rb S ag T ε G p ∧
      (eodksuw (ownerInfos K)).Rf S ag T ε G p ≤ (eodksuw_t K).Rf S ag T ε G p :=
  ⟨RF.le_atomClosure_Rb_self _ ag T ε eodksuw_ownOnly p, RF.le_atomClosure_Rf_self _ ag T ε eodksuw_ownOnly p⟩

/-! ### Agreement with eodpsuw where the memberships are crisp -/

section agree
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K}

/-- the memberships at `p` are crisp: every nonempty cell has the largest mass, so every
membership is `0` or `1` -/
def CrispAt (p : Path T) : Prop :=
  ∀ (τ h : Profile S) (r : Res T), cellE IM ag G T τ h r p ≠ [] →
    cellMass IM ag G T τ h r p = zStar IM ag G T p

theorem membW_crisp {p : Path T} (hc : CrispAt IM ag G p) (τ h : Profile S) (r : Res T) :
    membW IM ag G T τ h r p = if cellE IM ag G T τ h r p = [] then 0 else 1 := by
  unfold membW
  split_ifs with he
  · simp [cellMass, he]
  · rw [← hc τ h r he]
    exact div_self (cellMass_pos IM ag G he).ne'

/-- **agreement**: with crisp memberships, PLW's term is eodpsuw's -/
theorem riskZ_eodksuw_Dec_eq_of_crisp {p : Path T} (hc : CrispAt IM ag G p) (τ : Profile S) (r : Res T)
    (y : S.Y) (a : S.Act y) :
    riskZ_eodksuw_Dec IM ag G ε T τ r p y a = riskZ_eodpsuw_Dec IM ag G ε T τ r p y a := by
  unfold riskZ_eodksuw_Dec riskZ_eodpsuw_Dec
  rw [fuzzyMax_crisp _ _ _ (fun h _ => by rw [membW_crisp IM ag G hc]; split_ifs <;> simp)
    (fun h _ => shortW_nonneg IM ag G ε τ h r p y a)]
  unfold pastsE
  congr 1
  refine List.filter_congr fun h _ => ?_
  rw [membW_crisp IM ag G hc]
  by_cases he : cellE IM ag G T τ h r p = [] <;> simp [he]

theorem riskZ_eodksuw_eq_of_crisp {p : Path T} (hc : CrispAt IM ag G p) (τ : Profile S) (r : Res T)
    (s : Step p.subtree) : riskZ_eodksuw IM ag G ε T τ r p s = riskZ_eodpsuw IM ag G ε T τ r p s := by
  unfold riskZ_eodksuw riskZ_eodpsuw
  rcases s.actAt with _ | ⟨y, a⟩
  · rfl
  · exact riskZ_eodksuw_Dec_eq_of_crisp IM ag G ε hc τ r y a

theorem Rf_eodksuw_eq_of_crisp {p : Path T} (hc : CrispAt IM ag G p) :
    Rf_eodksuw IM ag G ε T p = Rf_eodpsuw IM ag G ε T p :=
  lmax_congr _ fun s _ => pmax_congr fun τ => rmax_congr fun r =>
    riskZ_eodksuw_eq_of_crisp IM ag G ε hc τ r s

theorem Rb_eodksuw_eq_of_crisp (hc : ∀ q : Path T, q.subtree.isGdec ag G = true → CrispAt IM ag G q)
    (p : Path T) : Rb_eodksuw IM ag G ε T p = Rb_eodpsuw IM ag G ε T p := by
  unfold Rb_eodksuw Rb_eodpsuw
  exact pmax_congr fun τ => rmax_congr fun r => pathSum_congr ag G (fun q s hq =>
    riskZ_eodksuw_eq_of_crisp IM ag G ε (hc q hq) τ r s) p

/-- cells with at most one member, all of the same probability, give crisp memberships -/
theorem crispAt_of_single {p : Path T} (c : K)
    (hs : ∀ (τ h : Profile S) (r : Res T), ∀ q ∈ cellE IM ag G T τ h r p,
      ∀ q' ∈ cellE IM ag G T τ h r p, q = q')
    (hpr : ∀ (τ h : Profile S) (r : Res T), ∀ q ∈ cellE IM ag G T τ h r p, q.prob = c) :
    CrispAt IM ag G p := by
  have hm : ∀ (τ h : Profile S) (r : Res T), cellE IM ag G T τ h r p ≠ [] →
      cellMass IM ag G T τ h r p = c := by
    intro τ h r he
    obtain ⟨q, hq⟩ := List.eq_singleton_of_nodup_of_subsingleton (cellE_nodup IM ag G τ h r p)
      (hs τ h r) he
    unfold cellMass
    rw [hq, List.map_singleton, List.sum_singleton]
    exact hpr τ h r q (hq ▸ List.mem_singleton_self q)
  intro τ h r he
  have hc0 : 0 ≤ c := (hm τ h r he) ▸ cellMass_nonneg IM ag G τ h r p
  refine le_antisymm (cellMass_le_zStar IM ag G τ h r p) ?_
  rw [hm τ h r he]
  refine pmax_le fun τ' => rmax_le fun r' => pmax_le fun h' => ?_
  by_cases he' : cellE IM ag G T τ' h' r' p = []
  · simp [cellMass, he', hc0]
  · exact (hm τ' h' r' he').le

omit [DecidableEq I] in
theorem Path.prob_eq_one_of_noChance : ∀ {t : GTree S O K}, t.hasChance = false → ∀ q : Path t,
    q.prob = 1
  | _, _, .here => rfl
  | .decision _ _, hc, .cons (.dec a) q => Path.prob_eq_one_of_noChance (GTree.hasChance_decision hc a) q
  | .ambiguity _ _, hc, .cons (.amb i) q =>
      Path.prob_eq_one_of_noChance (GTree.hasChance_ambiguity hc i) q
  | .chance _ _ _, hc, .cons (.chn _) _ => by simp [GTree.hasChance] at hc

/-- chance-free trees have crisp memberships everywhere -/
theorem crispAt_of_noChance (hT : T.WF) (hc : T.hasChance = false) (p : Path T) :
    CrispAt ownerInfo ag G p :=
  crispAt_of_single ownerInfo ag G 1 (fun τ h r => cellE_single_of_noChance ag G hT hc τ h r p)
    fun _ _ _ q _ => Path.prob_eq_one_of_noChance hc q

/-- so do decision nodes whose label occurs at most once (complete information) -/
theorem crispAt_of_ci {p : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (h1 : T.countLabel y ≤ 1) : CrispAt ownerInfo ag G p :=
  crispAt_of_single ownerInfo ag G p.prob
    (fun τ h r => cell_single_of_cls_single ownerInfo ag G p (ownerInfo_cls_single ag G hp h1) τ h r)
    fun τ h r q hq => by
      rw [ownerInfo_cls_single ag G hp h1 q ((mem_cellE ownerInfo ag G).1 hq).1]

end agree

/-- **PLW is eodpsuw on chance-free trees** -/
theorem eodksuw_eq_eodpsuw_of_noChance {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (hT : T.WF) (hc : T.hasChance = false) (ε : Event O) [DecidablePred ε]
    (G : Group I) (p : Path T) :
    (eodksuw (ownerInfos K)).Rb S ag T ε G p = (eodpsuw (ownerInfos K)).Rb S ag T ε G p ∧
      (eodksuw (ownerInfos K)).Rf S ag T ε G p = (eodpsuw (ownerInfos K)).Rf S ag T ε G p :=
  ⟨Rb_eodksuw_eq_of_crisp ownerInfo ag G ε (fun q _ => crispAt_of_noChance ag G hT hc q) p,
    Rf_eodksuw_eq_of_crisp ownerInfo ag G ε (crispAt_of_noChance ag G hT hc p)⟩

/-- and PLW.t is eodpsuw.t there -/
theorem eodksuw_t_eq_eodpsuw_t_of_noChance {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (hT : T.WF) (hc : T.hasChance = false) (ε : Event O) [DecidablePred ε]
    (G : Group I) (p : Path T) :
    (eodksuw_t K).Rb S ag T ε G p = (eodpsuw_t K).Rb S ag T ε G p ∧ (eodksuw_t K).Rf S ag T ε G p = (eodpsuw_t K).Rf S ag T ε G p := by
  refine ⟨Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T G⟩ rfl fun M _ => ?_,
    Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T G⟩ rfl fun M _ => ?_⟩
  · exact (eodksuw_eq_eodpsuw_of_noChance S (agFict ag M) T hT hc ε {none} p).1
  · exact (eodksuw_eq_eodpsuw_of_noChance S (agFict ag M) T hT hc ε {none} p).2

/-- under complete information of the group, PLW is eodpsuw (hence variant 6) -/
theorem eodksuw_eq_eodpsuw_of_ci {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I)
    (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1) (p : Path T) :
    (eodksuw (ownerInfos K)).Rb S ag T ε G p = (eodpsuw (ownerInfos K)).Rb S ag T ε G p := by
  refine Rb_eodksuw_eq_of_crisp ownerInfo ag G ε (fun q hq => ?_) p
  obtain ⟨y, _, hpy, hy⟩ := (GTree.isGdec_eq_true_iff ag G _).mp hq
  exact crispAt_of_ci ag G (by rw [hpy]; rfl) (hci y hy)

/-- (NSR): inherited from eodpsuw -/
theorem eodksuw_NSR : (eodksuw (ownerInfos K)).NSR := by
  intro I O _ S ag T hT ε _ G hci σ hsafe q hq hf
  rw [eodksuw_eq_eodpsuw_of_ci S ag T ε G hci q]
  exact eodpsuw_NSR S ag T hT ε G hci σ hsafe q hq hf

theorem eodksuw_DomZero : (eodksuw (ownerInfos K)).DomZero := by
  intro I O _ S ag T hT ε _ G hci σ q hq hf hd
  rw [eodksuw_eq_eodpsuw_of_ci S ag T ε G hci q]
  exact eodpsuw_DomZero S ag T hT ε G hci σ q hq hf hd

theorem eodksuw_NSRdom : (eodksuw (ownerInfos K)).NSRdom := (eodksuw (ownerInfos K)).NSR_NSRdom eodksuw_NSR
theorem eodksuw_t_NSRdom : (eodksuw_t K).NSRdom := RF.atomClosure_NSRdom _ eodksuw_DomZero

/-- (NRV) for PLW: on trees without uncertainty it is eodpsuw -/
theorem eodksuw_NRV : (eodksuw (ownerInfos K)).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨G, hG, hpos⟩ := eodpsuw_NRV S ag T hT ε hnu hε q hq
  refine ⟨G, hG, ?_⟩
  rw [(eodksuw_eq_eodpsuw_of_noChance S ag T hT (GTree.hasChance_of_noUncertainty hnu) ε G q).1]
  exact hpos

/-- (NRV) for PLW.t, which lies above PLW -/
theorem eodksuw_t_NRV : (eodksuw_t K).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨G, hG, hpos⟩ := eodksuw_NRV S ag T hT ε hnu hε q hq
  exact ⟨G, hG, hpos.trans_le (eodksuw_le_eodksuw_t S ag T ε G q).1⟩

/-! ### The prototype's examples (kernel computations) -/

namespace Examples.PastW

/-- one label (`0`, of agent `i`) with two actions -/
abbrev Sg1 : Sig := { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 1 }

def ag1 : Sg1.Y → Fin 1 := fun _ => 0
def G1 : Finset (Fin 1) := {0}
def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-! #### The (AMF) example: `w` ambiguity, `A → q1` (both actions harmless), `B →` chance
(`p → q2`: `x` harmful, `y` safe; `1 − p →` safe), `q1 ∼ q2` -/

def q1 : GTree Sg1 Bool K := .decision 0 ![.outcome false, .outcome false]
def q2 : GTree Sg1 Bool K := .decision 0 ![.outcome true, .outcome false]
def cB (p : K) : GTree Sg1 Bool K := .chance (.fin 1) ![p, 1 - p] ![q2, .outcome false]
def amfChild (p : K) : (Ix.opt (.fin 0)).T → GTree Sg1 Bool K := fun j => Option.elim j q1 fun _ => cB p
/-- the (AMF) example -/
def amfT (p : K) : GTree Sg1 Bool K := .ambiguity (.opt (.fin 0)) (amfChild p)
/-- the possibility `A` removed -/
def amfT' (p : K) : GTree Sg1 Bool K := .ambiguity (.fin 0) fun i => amfChild p (some i)

def pq1 (p : K) : Path (amfT p) := .cons (.amb none) .here
def pq2 (p : K) : Path (amfT p) := .cons (.amb (some 0)) (.cons (.chn 0) .here)
def pq2' (p : K) : Path (amfT' p) := .cons (.amb 0) (.cons (.chn 0) .here)
/-- the outcome "`q1`, `x`" -/
def po1 (p : K) : Path (amfT p) := .cons (.amb none) (.cons (.dec 0) .here)

theorem amf_Rf_eodksuw_q1 : (Rf_eodksuw (K := ℚ)) ownerInfo ag1 G1 ε (amfT (1/4)) (pq1 _) = 1/4 := by decide +kernel

theorem amf_Rf_eodksuw_q2 : (Rf_eodksuw (K := ℚ)) ownerInfo ag1 G1 ε (amfT (1/4)) (pq2 _) = 1/4 := by decide +kernel
theorem amf_Rf_eodksuw_q2' : (Rf_eodksuw (K := ℚ)) ownerInfo ag1 G1 ε (amfT' (1/4)) (pq2' _) = 1 := by decide +kernel
theorem amf_Rb_eodksuw_o1 : (Rb_eodksuw (K := ℚ)) ownerInfo ag1 G1 ε (amfT (1/4)) (po1 _) = 1/4 := by decide +kernel
theorem amf_Rf_eodpsuw_q1 : (Rf_eodpsuw (K := ℚ)) ownerInfo ag1 G1 ε (amfT (1/4)) (pq1 _) = 1 := by decide +kernel
theorem amf_Rf_eodpsuw_q2' : (Rf_eodpsuw (K := ℚ)) ownerInfo ag1 G1 ε (amfT' (1/4)) (pq2' _) = 1 := by decide +kernel

/-! #### The (PAM) example (8 nodes, group `{i, j}`): the complete-information node `d1` of
`j` (label `1`): `x → q1` (label `0` of `i`, both actions harmless), `y →` chance (`p → q2`:
`x` harmful, `y` safe; `1 − p →` safe) -/

/-- labels: `0` of `i`, `1` of `j` -/
abbrev Sg2 : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag2 : Sg2.Y → Fin 2 := id

def r1 : GTree Sg2 Bool K := .decision 0 ![.outcome false, .outcome false]
def r2 : GTree Sg2 Bool K := .decision 0 ![.outcome true, .outcome false]
def cR (p : K) : GTree Sg2 Bool K := .chance (.fin 1) ![p, 1 - p] ![r2, .outcome false]
def childD (p : K) : Sg2.Act 1 → GTree Sg2 Bool K := ![r1, cR p]

/-- action `0` (`x`) is the removed one -/
def eD : Sg2.Act 1 ≃ (Ix.opt (Ix.fin 0)).T where
  toFun := ![none, some 0]
  invFun j := j.elim 0 fun _ => 1
  left_inv a := by fin_cases a <;> rfl
  right_inv j := by
    cases j with
    | none => rfl
    | some k => fin_cases k; rfl

/-- the (PAM) example -/
def pamT (p : K) : GTree Sg2 Bool K := .decision 1 (childD p)
/-- the action `x` at `d1` removed -/
def pamT' (p : K) : GTree (Sg2.addLabel (.fin 0)) Bool K :=
  .decision none fun i => (childD p (eD.symm (some i))).relabel (Sg2.addLabelHom (.fin 0))

def pamH (p : K) : Ctx (Sg2.addLabelHom (.fin 0)) (Responsibility.CAM (.fin 0)) (pamT p) (pamT' p) :=
  Ctx.here (CAM.remove (S := Sg2) (1 : Fin 2) eD (childD p))

/-- the outcome "`y`, `q2`, `x`" (all first actions and branches) below the root of the new
tree -/
def po3 (p : K) : Path (Path.here : Path (pamT' p)).subtree :=
  Path.followTo (Sg2.addLabel (.fin 0)).defaultProfile (pamT' p)

theorem pam_Rb_eodksuw_after :
    (Rb_eodksuw (K := ℚ)) ownerInfo (fun z : Option Sg2.Y => z.elim (ag2 1) ag2) Finset.univ ε (pamT' (1/4))
      (Path.here.append ((po3 (K := ℚ)) _)) = 1 := by decide +kernel

theorem pam_Rb_eodksuw_before :
    (Rb_eodksuw (K := ℚ)) ownerInfo ag2 Finset.univ ε (pamT (1/4)) ((pamH _).back CAM.bk (Path.here.append (po3 _))) =
      1/4 := by decide +kernel

theorem pam_Rb_eodpsuw_before :
    (Rb_eodpsuw (K := ℚ)) ownerInfo ag2 Finset.univ ε (pamT (1/4)) ((pamH _).back CAM.bk (Path.here.append (po3 _))) =
      1 := by decide +kernel

/-! #### The residual-jump tree `ZeroReach.T p` (`Results/NoPContIZP.lean`) -/

/-- the outcome "*in*, `u2`, `x`" -/
def zo3 (p : K) : Path (ZeroReach.T p) := .cons (.chn (some 0)) (.cons (.dec none) (.cons (.dec 1) .here))

theorem zr_Rf_eodksuw : Rf_eodksuw ownerInfo ZeroReach.ag ZeroReach.G MinProb.ε (ZeroReach.T (1/4 : ℚ))
    (ZeroReach.vu2 _) = 1/4 := by decide +kernel
theorem zr_Rb_eodksuw : Rb_eodksuw ownerInfo ZeroReach.ag ZeroReach.G MinProb.ε (ZeroReach.T (1/4 : ℚ))
    (zo3 _) = 1/4 := by decide +kernel
theorem zr_Rf_eodpsuw : Rf_eodpsuw ownerInfo ZeroReach.ag ZeroReach.G MinProb.ε (ZeroReach.T (1/4 : ℚ))
    (ZeroReach.vu2 _) = 1 := by decide +kernel
/-- with `j` a member: `2p − p²` -/
theorem zr_Rf_eodksuw_ij : Rf_eodksuw ownerInfo ZeroReach.ag Finset.univ MinProb.ε (ZeroReach.T (1/4 : ℚ))
    (ZeroReach.vu2 _) = 7/16 := by decide +kernel
theorem zr_Rb_eodksuw_ij : Rb_eodksuw ownerInfo ZeroReach.ag Finset.univ MinProb.ε (ZeroReach.T (1/4 : ℚ))
    (zo3 _) = 7/16 := by decide +kernel


theorem pam_Rb_eodksuw_t_after :
    (eodksuw_t ℚ).Rb _ (fun z : Option Sg2.Y => z.elim (ag2 1) ag2) (pamT' (1/4)) ε Finset.univ
      (Path.here.append (po3 _)) = 1 := by decide +kernel

theorem pam_Rb_eodksuw_t_before :
    (eodksuw_t ℚ).Rb Sg2 ag2 (pamT (1/4)) ε Finset.univ ((pamH _).back CAM.bk (Path.here.append (po3 _))) =
      1/4 := by decide +kernel

theorem wf_amfT : ((amfT (K := ℚ)) (1/4)).WF := by decide +kernel
theorem wf_amfT' : ((amfT' (K := ℚ)) (1/4)).WF := by decide +kernel
theorem wf_pamT : ((pamT (K := ℚ)) (1/4)).WF := by decide +kernel
theorem wf_pamT' : ((pamT' (K := ℚ)) (1/4)).WF := by decide +kernel

/-- the removal of the possibility `A` -/
def amfH (p : K) : Ctx (SigHom.id Sg1) Responsibility.AMF (amfT p) (amfT' p) :=
  Ctx.here (AMF.remove (S := Sg1) (O := Bool) (.fin 0) (amfChild p))

theorem back_amfH (p : K) : (amfH p).back AMF.bk (pq2' p) = pq2 p := rfl

theorem amf_Rf_eodksuw_t_q2 : (eodksuw_t ℚ).Rf Sg1 ag1 (amfT (1/4)) ε G1 (pq2 _) = 1/4 := by decide +kernel
theorem amf_Rf_eodksuw_t_q2' : (eodksuw_t ℚ).Rf Sg1 ag1 (amfT' (1/4)) ε G1 (pq2' _) = 1 := by decide +kernel

end Examples.PastW

/-! ### The paradigmatic situations (eodpsuw's values) -/

namespace Examples

namespace Shoot
theorem Rf_eodksuw_v1 : Rf_eodksuw ownerInfo ag G ε T v1 = 1 := by decide +kernel
theorem Rf_eodksuw_v2 : Rf_eodksuw ownerInfo ag G ε T v2 = 1 := by decide +kernel
theorem Rb_eodksuw_v4 : Rb_eodksuw ownerInfo ag G ε T v4 = 1 := by decide +kernel
theorem Rb_eodksuw_v6 : Rb_eodksuw ownerInfo ag G ε T v6 = 1 := by decide +kernel
end Shoot

namespace Throw
theorem Rf_eodksuw_v1 : Rf_eodksuw ownerInfo ag Gi ε T v1 = 1 := by decide +kernel
theorem Rf_eodksuw_v2 : Rf_eodksuw ownerInfo ag Gi ε T v2 = 1 := by decide +kernel
theorem Rb_eodksuw_v6 : Rb_eodksuw ownerInfo ag Gi ε T v6 = 1 := by decide +kernel
theorem Rb_eodksuw_v6_ij : Rb_eodksuw ownerInfo ag Gij ε T v6 = 2 := by decide +kernel
end Throw

namespace MinProb
theorem norm_Rf_eodksuw : Rf_eodksuw ownerInfo ag G ε (T 0 1) (v1 0 1) = 1 := by decide +kernel
theorem norm_Rb_eodksuw : Rb_eodksuw ownerInfo ag G ε (T 0 1) (v5 0 1) = 1 := by decide +kernel
theorem norm_Rb_eodksuw' : Rb_eodksuw ownerInfo ag G ε (T 0 1) (v2 0 1) = 0 := by decide +kernel
theorem Rf_eodksuw_quarter : Rf_eodksuw ownerInfo ag G ε (T (1/4) (3/4)) (v1 _ _) = 1/2 := by decide +kernel
theorem Rb_eodksuw_quarter : Rb_eodksuw ownerInfo ag G ε (T (1/4) (3/4)) (v5 _ _) = 1/2 := by decide +kernel
end MinProb

namespace Climate
theorem Rb_eodksuw_v10 : (Rb_eodksuw (K := ℚ)) ownerInfo ag G ε T v10 = 1 := by decide +kernel
theorem Rb_eodksuw_v11 : (Rb_eodksuw (K := ℚ)) ownerInfo ag G ε T v11 = 1 := by decide +kernel
end Climate

namespace GSMfail
theorem Rb_eodksuw_i : (Rb_eodksuw (K := ℚ)) ownerInfo ag Gi ε T (o1 (K := ℚ)) = 1 := by decide +kernel
theorem Rb_eodksuw_ij : (Rb_eodksuw (K := ℚ)) ownerInfo ag Gij ε T (o1 (K := ℚ)) = 0 := by decide +kernel
end GSMfail

end Examples

open Examples in
theorem eodksuw_NWT : (eodksuw (ownerInfos ℚ)).NWT := Shoot.Rf_eodksuw_v2
open Examples in
theorem eodksuw_NUT : (eodksuw (ownerInfos ℚ)).NUT := Shoot.Rf_eodksuw_v1
open Examples in
theorem eodksuw_UFR : (eodksuw (ownerInfos ℚ)).UFR := Shoot.Rb_eodksuw_v6
open Examples in
theorem eodksuw_CFR : (eodksuw (ownerInfos ℚ)).CFR := Shoot.Rb_eodksuw_v4
open Examples in
theorem eodksuw_NFT : (eodksuw (ownerInfos ℚ)).NFT := Throw.Rf_eodksuw_v1
open Examples in
theorem eodksuw_NUD : (eodksuw (ownerInfos ℚ)).NUD := Throw.Rf_eodksuw_v2
open Examples in
theorem eodksuw_MFR : (eodksuw (ownerInfos ℚ)).MFR := Throw.Rb_eodksuw_v6
open Examples in
theorem eodksuw_Norm : (eodksuw (ownerInfos ℚ)).Norm := ⟨MinProb.norm_Rf_eodksuw, MinProb.norm_Rb_eodksuw, MinProb.norm_Rb_eodksuw'⟩

theorem eodksuw_t_Norm : (eodksuw_t ℚ).Norm := (RF.atomClosure_Norm_iff _ eodksuw_ownOnly (eodksuw_tame _)).2 eodksuw_Norm
theorem eodksuw_t_NWT : (eodksuw_t ℚ).NWT := (RF.atomClosure_NWT_iff _ eodksuw_ownOnly (eodksuw_tame _)).2 eodksuw_NWT
theorem eodksuw_t_NUT : (eodksuw_t ℚ).NUT := (RF.atomClosure_NUT_iff _ eodksuw_ownOnly (eodksuw_tame _)).2 eodksuw_NUT
theorem eodksuw_t_NFT : (eodksuw_t ℚ).NFT := (RF.atomClosure_NFT_iff _ eodksuw_ownOnly (eodksuw_tame _)).2 eodksuw_NFT
theorem eodksuw_t_NUD : (eodksuw_t ℚ).NUD := (RF.atomClosure_NUD_iff _ eodksuw_ownOnly (eodksuw_tame _)).2 eodksuw_NUD
theorem eodksuw_t_UFR : (eodksuw_t ℚ).UFR := (RF.atomClosure_UFR_iff _ eodksuw_ownOnly (eodksuw_tame _)).2 eodksuw_UFR
theorem eodksuw_t_MFR : (eodksuw_t ℚ).MFR := (RF.atomClosure_MFR_iff _ eodksuw_ownOnly (eodksuw_tame _)).2 eodksuw_MFR
theorem eodksuw_t_CFR : (eodksuw_t ℚ).CFR := (RF.atomClosure_CFR_iff _ eodksuw_ownOnly (eodksuw_tame _)).2 eodksuw_CFR

/-- PLW fails (GSM), as eodpsuw does (the hand-over tree) -/
theorem eodksuw_not_GSM : ¬ (eodksuw (ownerInfos ℚ)).GSM := by
  intro h
  have := (h Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T Examples.GSMfail.wf
    Examples.GSMfail.ε Examples.GSMfail.Gi Examples.GSMfail.Gij Examples.GSMfail.Gi_subset
    Examples.GSMfail.o1).1
  have h1 : (1 : ℚ) ≤ 0 := by
    simpa [eodksuw, ownerInfos, Examples.GSMfail.Rb_eodksuw_i, Examples.GSMfail.Rb_eodksuw_ij] using this
  norm_num at h1

/-- PLW fails (NUR), as eodpsuw does (Climate) -/
theorem eodksuw_not_NUR : ¬ (eodksuw (ownerInfos ℚ)).NUR := by
  intro h
  obtain ⟨σ, hσ⟩ := h Examples.Climate.Sg Examples.Climate.ag Examples.Climate.T Examples.Climate.wf
    Examples.Climate.ε Examples.Climate.G
  exact climate_no_avoiding (fun q => Rb_eodksuw ownerInfo Examples.Climate.ag Examples.Climate.G
    Examples.Climate.ε Examples.Climate.T q) Examples.Climate.Rb_eodksuw_v10 Examples.Climate.Rb_eodksuw_v11 σ hσ

/-- PLW fails (JFR): the pair in Rock throwing gets `2` -/
theorem eodksuw_not_JFR : ¬ (eodksuw (ownerInfos ℚ)).JFR := by
  unfold RF.JFR
  rw [show (eodksuw (ownerInfos ℚ)).Rb Examples.Throw.Sg Examples.Throw.ag Examples.Throw.T
    Examples.Throw.ε Examples.Throw.Gij Examples.Throw.v6 = 2 from Examples.Throw.Rb_eodksuw_v6_ij]
  norm_num

theorem eodksuw_t_not_JFR : ¬ (eodksuw_t ℚ).JFR := by
  unfold RF.JFR
  intro h
  have h2 := (eodksuw_le_eodksuw_t Examples.Throw.Sg Examples.Throw.ag Examples.Throw.T Examples.Throw.ε
    Examples.Throw.Gij Examples.Throw.v6).1
  rw [h, show (eodksuw (ownerInfos ℚ)).Rb Examples.Throw.Sg Examples.Throw.ag Examples.Throw.T
    Examples.Throw.ε Examples.Throw.Gij Examples.Throw.v6 = 2 from Examples.Throw.Rb_eodksuw_v6_ij] at h2
  norm_num at h2

/-! ### Failures of (AMF) and (PAM) (prototype p✗) -/

open Examples.PastW in
/-- **PLW violates (AMF)**: removing the possibility `A` (both actions harmless) above the
information set raises forward responsibility at `q2` from `1/4` to `1` -/
theorem eodksuw_not_AMF : ¬ (eodksuw (ownerInfos ℚ)).AMF := by
  intro h
  have := h Sg1 ag1 wf_amfT wf_amfT' (amfH _) ε G1 (pq2' _) rfl
  change (Rf_eodksuw (K := ℚ)) ownerInfo ag1 G1 ε (amfT' (1/4)) (pq2' _) ≤
    (Rf_eodksuw (K := ℚ)) ownerInfo ag1 G1 ε (amfT (1/4)) ((amfH _).back AMF.bk (pq2' _)) at this
  rw [back_amfH, amf_Rf_eodksuw_q2', amf_Rf_eodksuw_q2] at this
  norm_num at this

open Examples.PastW in
/-- so does PLW.t (one label, so it agrees with PLW) -/
theorem eodksuw_t_not_AMF : ¬ (eodksuw_t ℚ).AMF := by
  intro h
  have := h Sg1 ag1 wf_amfT wf_amfT' (amfH _) ε G1 (pq2' _) rfl
  rw [back_amfH, amf_Rf_eodksuw_t_q2', amf_Rf_eodksuw_t_q2] at this
  norm_num at this

open Examples.PastW in
/-- **PLW violates (PAM)**: removing the non-taken action `x` of `j`'s past node `d1` raises
backward responsibility at "`y`, `q2`, `x`" from `1/4` to `1` -/
theorem eodksuw_not_PAM : ¬ (eodksuw (ownerInfos ℚ)).PAM := by
  intro hR
  have e := hR Sg2 (.fin 0) ag2 1 wf_pamT wf_pamT' (pamH _) ε Finset.univ .here rfl rfl
    (Finset.mem_univ _) (by decide +kernel) (po3 _) (Path.followTo_isOutcome _ _)
  change Rb_eodksuw ownerInfo (fun z : Option Sg2.Y => z.elim (ag2 1) ag2) Finset.univ ε (pamT' (1/4))
      (Path.here.append (po3 _)) ≤
    Rb_eodksuw ownerInfo ag2 Finset.univ ε (pamT (1/4)) ((pamH _).back CAM.bk (Path.here.append (po3 _)))
    at e
  rw [pam_Rb_eodksuw_after, pam_Rb_eodksuw_before] at e
  norm_num at e

open Examples.PastW in
/-- so does PLW.t -/
theorem eodksuw_t_not_PAM : ¬ (eodksuw_t ℚ).PAM := by
  intro hR
  have e := hR Sg2 (.fin 0) ag2 1 wf_pamT wf_pamT' (pamH _) ε Finset.univ .here rfl rfl
    (Finset.mem_univ _) (by decide +kernel) (po3 _) (Path.followTo_isOutcome _ _)
  rw [pam_Rb_eodksuw_t_after, pam_Rb_eodksuw_t_before] at e
  norm_num at e

end Responsibility

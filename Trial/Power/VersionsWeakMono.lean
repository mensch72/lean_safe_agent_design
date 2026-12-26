import SafeAgents.Power.WholeLowCore
import Trial.Power.VersionsTwoEnds

/-!
# What is left of the certainty equivalents if more is only never worse

A certainty equivalent gives each law on numbers one number. With the four axioms of
`CertEquiv.lean` it is the plain mean or an exponential mean. The second axiom there says that a
better possible end makes the law better. Here it says only that the law does not become worse.

**Result** (`isWeakEquiv_iff`). Two more ways to sum up chance appear, and nothing else: the least
number that has a positive probability (the worst end), and the greatest one (the best end).

The file also gives an induction principle for finite laws (`isProb_induction`): a law is one sure
outcome, or it draws first whether a certain outcome comes or another law goes on.
-/

namespace SafeAgents

namespace WholeLow

open Set

/-! ### Finite laws, one outcome after the other -/

/-- the outcomes of a mixture of two laws are the outcomes of either.

* `α`: the outcomes (implicit)
* `d`, `d'`: the two laws (implicit)
* `h`, `h'`: they are probabilities
* `q`: the weight of the first (implicit)
* `hq`: it lies strictly between 0 and 1

The result is the equation of the two sets of outcomes. -/
theorem support_mixture {α : Type} {d d' : Meas ℝ α} (h : Meas.IsProb d) (h' : Meas.IsProb d')
    {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    {a | a ∈ (q • d + (1 - q) • d').support} = {a | a ∈ d.support} ∪ {a | a ∈ d'.support} := by
  ext a
  have h1 : 0 ≤ q * d a := mul_nonneg hq.1.le (h.1 a)
  have h2 : 0 ≤ (1 - q) * d' a := mul_nonneg (sub_nonneg.2 hq.2.le) (h'.1 a)
  simp only [mem_ofPred_eq, mem_union, Finsupp.mem_support_iff, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul]
  rw [ne_eq, add_eq_zero_iff_of_nonneg h1 h2, mul_eq_zero, mul_eq_zero, not_and_or]
  simp only [hq.1.ne', (sub_pos.2 hq.2).ne', false_or, ne_eq]

/-- **Induction on finite laws**: what holds for each sure outcome, and passes from a law to every
law that draws first between one outcome and it, holds for all finite probabilities.

* `α`: the outcomes (implicit)
* `P`: the property of laws (implicit)
* `pure`: it holds for the sure outcomes
* `mix`: it passes to a first draw between an outcome `x` with the chance `q` and the law `ρ`
* `ℓ`: a law
* `hℓ`: it is a probability

The result is that the law has the property. -/
theorem isProb_induction {α : Type} {P : Meas ℝ α → Prop} (pure : ∀ x, P (Meas.pure x))
    (mix : ∀ (x : α) (ρ : Meas ℝ α) (q : ℝ), q ∈ Ioo (0 : ℝ) 1 → ρ.IsProb → P ρ →
      P (q • Meas.pure x + (1 - q) • ρ)) (ℓ : Meas ℝ α) (hℓ : ℓ.IsProb) : P ℓ := by
  classical
  induction hn : ℓ.support.card using Nat.strong_induction_on generalizing ℓ with
  | _ n ih =>
    have hne : ℓ.support.Nonempty := by
      refine Finset.nonempty_iff_ne_empty.2 fun h0 => ?_
      have e := hℓ.2
      rw [Finsupp.support_eq_empty.1 h0, Meas.mass_eq_expect, Meas.expect,
        Finsupp.sum_zero_index] at e
      exact zero_ne_one e
    obtain ⟨x, hx⟩ := hne
    obtain ⟨q, hq⟩ : ∃ q, q = ℓ x := ⟨_, rfl⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : Meas ℝ α, σ = ℓ.erase x := ⟨_, rfl⟩
    have h0 : 0 < q := hq ▸ lt_of_le_of_ne (hℓ.1 x) (Finsupp.mem_support_iff.1 hx).symm
    have split : ℓ = q • Meas.pure x + σ := by
      rw [Meas.pure, Finsupp.smul_single, smul_eq_mul, mul_one, hq, hσ]
      exact (Finsupp.single_add_erase x ℓ).symm
    have hσ0 : ∀ a, 0 ≤ σ a := fun a => by
      rw [hσ, Finsupp.erase_apply]
      split_ifs
      · exact le_rfl
      · exact hℓ.1 a
    have hm : Meas.mass σ = 1 - q := by
      have e := hℓ.2
      rw [split, Meas.mass_eq_expect, Meas.expect_add, Meas.expect_smul, ← Meas.mass_eq_expect,
        ← Meas.mass_eq_expect, Meas.mass_pure, smul_eq_mul, mul_one] at e
      linarith
    have hs : ∑ a ∈ σ.support, σ a = 1 - q := hm
    have h1 : q ≤ 1 := by
      have := Finset.sum_nonneg fun a (_ : a ∈ σ.support) => hσ0 a
      linarith
    rcases h1.eq_or_lt with h1 | h1
    · have h2 : σ = 0 := by
        rw [h1, sub_self, Finset.sum_eq_zero_iff_of_nonneg fun a _ => hσ0 a] at hs
        refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
        exact Finsupp.mem_support_iff.1 ha (hs a ha)
      rw [split, h1, h2, one_smul, add_zero]
      exact pure x
    · have h2 : (1 - q) ≠ 0 := (sub_pos.2 h1).ne'
      have h3 : ((1 - q)⁻¹ • σ).IsProb := by
        refine ⟨fun a => ?_, ?_⟩
        · exact mul_nonneg (inv_nonneg.2 (sub_pos.2 h1).le) (hσ0 a)
        · rw [Meas.mass_eq_expect, Meas.expect_smul, ← Meas.mass_eq_expect, hm, smul_eq_mul,
            inv_mul_cancel₀ h2]
      have h4 : ((1 - q)⁻¹ • σ).support.card < n := by
        rw [← hn]
        refine (Finset.card_le_card Finsupp.support_smul).trans_lt ?_
        rw [hσ, Finsupp.support_erase]
        exact Finset.card_erase_lt_of_mem hx
      have h5 := mix x _ q ⟨h0, h1⟩ h3 (ih _ h4 _ h3 rfl)
      rwa [smul_smul, mul_inv_cancel₀ h2, one_smul, ← split] at h5

/-! ### The axioms -/

/-- **(M2) in the weak form**: if one possible end is replaced by a better one, the law does not
become worse.

* `m`: the certainty equivalent

The result is a proposition. -/
def AxiomEndsNeverWorse (m : Meas ℝ ℝ → ℝ) : Prop :=
  ∀ ρ : Meas ℝ ℝ, ρ.IsProb → ∀ x y : ℝ, x < y → ∀ α ∈ Ioo (0 : ℝ) 1,
    m (α • Meas.pure x + (1 - α) • ρ) ≤ m (α • Meas.pure y + (1 - α) • ρ)

/-- A **weak certainty equivalent**: `IsCertEquiv` with the weak form of (M2).

* `m`: a function of laws of numbers

The result is a proposition, the conjunction of the fields. -/
structure IsWeakEquiv (m : Meas ℝ ℝ → ℝ) : Prop where
  /-- (M1): a sure value is its own equivalent -/
  sure : AxiomM1 m
  /-- (M2) in the weak form: a better possible end is never worse -/
  mono : AxiomEndsNeverWorse m
  /-- (M3): a part can be replaced by a law that is as good -/
  subst : AxiomM3 m
  /-- (M4): a shift of the numbers shifts the equivalent -/
  shift : AxiomM4 m

variable {m : Meas ℝ ℝ → ℝ}

/-- the strict axioms give the weak ones.

* `m`: the certainty equivalent (implicit)
* `h`: (M1) to (M4)

The result is `IsWeakEquiv m`. -/
theorem _root_.SafeAgents.IsCertEquiv.weak (h : IsCertEquiv m) : IsWeakEquiv m :=
  ⟨h.sure, fun ρ hρ x y hxy α hα => (h.mono ρ hρ x y hxy α hα).le, h.subst, h.shift⟩

/-- the value of the law that gives `t` the chance `p` and 0 the rest.

* `m`: the certainty equivalent
* `p`: the chance of the end `t`
* `t`: this end

The result is a number. -/
noncomputable def twoEndsOf (m : Meas ℝ ℝ → ℝ) (p t : ℝ) : ℝ :=
  m (p • Meas.pure t + (1 - p) • Meas.pure 0)

/-- a law on the two ends is a probability.

* `p`: the chance of the first (implicit)
* `hp`: it lies strictly between 0 and 1
* `s`, `t`: the two ends

The result is that statement. -/
theorem isProb_twoEnds {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (s t : ℝ) :
    (p • Meas.pure s + (1 - p) • Meas.pure t : Meas ℝ ℝ).IsProb :=
  isProb_mixture (Meas.isProb_pure s) (Meas.isProb_pure t) ⟨hp.1.le, hp.2.le⟩

namespace IsWeakEquiv

/-- **A mixture is decided by the two equivalents and one law with two ends**.

* `m`: the certainty equivalent (implicit)
* `h`: the weak axioms
* `ℓ`, `ρ`: the two parts (implicit)
* `hℓ`, `hρ`: they are probabilities
* `α`: the weight of the first (implicit)
* `hα`: it lies strictly between 0 and 1

The result is `m (α ℓ + (1 − α) ρ) = m ρ + b(α, m ℓ − m ρ)`. -/
theorem part (h : IsWeakEquiv m) {ℓ ρ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) (hρ : ρ.IsProb) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    m (α • ℓ + (1 - α) • ρ) = m ρ + twoEndsOf m α (m ℓ - m ρ) := by
  have e1 := h.subst ℓ (Meas.pure (m ℓ)) ρ hℓ (Meas.isProb_pure _) hρ α hα (h.sure _).symm
  have e2 := h.subst ρ (Meas.pure (m ρ)) (Meas.pure (m ℓ)) hρ (Meas.isProb_pure _)
    (Meas.isProb_pure _) (1 - α) (other_mem hα) (h.sure _).symm
  rw [sub_sub_cancel, add_comm, add_comm ((1 - α) • Meas.pure (m ρ))] at e2
  have e3 := h.shift _ (isProb_twoEnds hα (m ℓ - m ρ) 0) (m ρ)
  rw [map_mixture, map_pure, map_pure, sub_add_cancel, zero_add] at e3
  rw [e1, e2, e3, twoEndsOf, add_comm]

/-- the laws with two ends have the four properties of `TwoEnds`.

* `m`: the certainty equivalent (implicit)
* `h`: the weak axioms

The result is `TwoEnds (twoEndsOf m)`. -/
theorem twoEnds (h : IsWeakEquiv m) : TwoEnds (twoEndsOf m) where
  zero p _ := by
    rw [twoEndsOf, ← add_smul, add_sub_cancel, one_smul]
    exact h.sure 0
  mono p hp x y hxy := by
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    · exact h.mono _ (Meas.isProb_pure 0) x y hxy p hp
  comp p hp q hq t := by
    have e := h.subst (q • Meas.pure t + (1 - q) • Meas.pure 0) (Meas.pure (twoEndsOf m q t))
      (Meas.pure 0) (isProb_twoEnds hq t 0) (Meas.isProb_pure _) (Meas.isProb_pure _) p hp
      (h.sure _).symm
    rw [twoEndsOf, ← e, twoEndsOf]
    congr 1
    module
  turn p hp t := by
    have e := h.shift _ (isProb_twoEnds (other_mem hp) (-t) 0) t
    rw [map_mixture, map_pure, map_pure, neg_add_cancel, zero_add, sub_sub_cancel,
      add_comm] at e
    rw [twoEndsOf, e, twoEndsOf, add_comm, sub_sub_cancel]

/-- **A law may be drawn in two stages**: the outcomes of the first draw may be replaced by the
equivalents of the laws that they draw.

* `m`: the certainty equivalent (implicit)
* `h`: the weak axioms
* `ι`: the outcomes of the first draw (implicit)
* `k`: the laws that they draw (implicit)
* `M`: the first draw
* `hM`: it is a probability
* `hk`: the laws that can be drawn are probabilities

The result is that equation. -/
theorem tower (h : IsWeakEquiv m) {ι : Type} {k : ι → Meas ℝ ℝ} (M : Meas ℝ ι) (hM : M.IsProb)
    (hk : ∀ i ∈ M.support, (k i).IsProb) :
    m (M.bind k) = m (M.map fun i => m (k i)) := by
  refine isProb_induction (P := fun M => (∀ i ∈ M.support, (k i).IsProb) →
    m (M.bind k) = m (M.map fun i => m (k i))) (fun x _ => ?_) (fun x ρ q hq hρ ih hk => ?_) M hM hk
  · rw [Meas.pure_bind, map_pure, h.sure]
  · have hs := support_mixture (Meas.isProb_pure x) hρ hq
    have h1 : (k x).IsProb := hk x (by
      have : x ∈ {a | a ∈ (Meas.pure x : Meas ℝ ι).support} ∪ {a | a ∈ ρ.support} :=
        Or.inl (by simp [Meas.pure])
      rwa [← hs] at this)
    have h2 : ∀ i ∈ ρ.support, (k i).IsProb := fun i hi => hk i (by
      have : i ∈ {a | a ∈ (Meas.pure x : Meas ℝ ι).support} ∪ {a | a ∈ ρ.support} := Or.inr hi
      rwa [← hs] at this)
    have e : Meas.bind (q • Meas.pure x + (1 - q) • ρ) k = q • k x + (1 - q) • Meas.bind ρ k := by
      rw [Meas.bind_eq_expect, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
        Meas.expect_pure, ← Meas.bind_eq_expect]
    rw [e, h.part h1 (hρ.bind h2) hq, map_mixture, map_pure,
      h.part (Meas.isProb_pure _) (hρ.map _) hq, h.sure, ih h2]

end IsWeakEquiv

/-! ### The five kinds -/

/-- a function that gives the sure values and the mixtures as an increasing operation, and that
follows shifts, is a weak certainty equivalent.

* `m`: the function (implicit)
* `f`: the operation (implicit)
* `hf`: it is increasing in its first entry
* `h1`: a sure value is its own equivalent
* `h2`: the equivalent of a mixture is the operation on the two equivalents
* `h3`: shifts

The result is `IsWeakEquiv m`. -/
theorem isWeakEquiv_of_op {f : ℝ → ℝ → ℝ} (hf : ∀ c, Monotone fun x => f x c) (h1 : AxiomM1 m)
    (h2 : ∀ ℓ ρ : Meas ℝ ℝ, ℓ.IsProb → ρ.IsProb → ∀ α ∈ Ioo (0 : ℝ) 1,
      m (α • ℓ + (1 - α) • ρ) = f (m ℓ) (m ρ)) (h3 : AxiomM4 m) : IsWeakEquiv m where
  sure := h1
  mono ρ hρ x y hxy α hα := by
    rw [h2 _ ρ (Meas.isProb_pure x) hρ α hα, h2 _ ρ (Meas.isProb_pure y) hρ α hα, h1, h1]
    exact hf _ hxy.le
  subst ℓ₁ ℓ₂ ρ k₁ k₂ hρ α hα e := by rw [h2 _ ρ k₁ hρ α hα, h2 _ ρ k₂ hρ α hα, e]
  shift := h3

/-- the outcomes of a sure law.

* `x`: the outcome

The result is that it is the only one. -/
theorem support_sure (x : ℝ) : {a | a ∈ (Meas.pure x : Meas ℝ ℝ).support} = {x} := by
  ext a
  simp [Meas.pure, eq_comm]

/-- the outcomes after a shift.

* `ℓ`: the law
* `t`: the shift

The result is that they are the shifted outcomes. -/
theorem support_shift (ℓ : Meas ℝ ℝ) (t : ℝ) :
    {a | a ∈ (ℓ.map fun x => x + t).support} = (fun x => x + t) '' {a | a ∈ ℓ.support} := by
  ext a
  constructor
  · intro ha
    obtain ⟨x, hx, e⟩ := exists_of_mem_support_map ha
    exact ⟨x, hx, e⟩
  · rintro ⟨x, hx, rfl⟩
    classical
    rw [Set.mem_ofPred_eq, Meas.map, Finsupp.mapDomain_support_of_injective (add_left_injective t)]
    exact Finset.mem_image_of_mem _ hx

/-- **The weak certainty equivalents**: with "a better possible end is never worse", chance is
summed up by the plain mean or an exponential mean, by the worst end, or by the best end, and by
nothing else.

* `m`: a function of laws of numbers

The result is the equivalence. -/
theorem isWeakEquiv_iff (m : Meas ℝ ℝ → ℝ) : IsWeakEquiv m ↔
    (∃ lam : ℝ, ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → m ℓ = certEquiv lam ℓ) ∨
    (∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsLeast {x | x ∈ ℓ.support} (m ℓ)) ∨
    ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → IsGreatest {x | x ∈ ℓ.support} (m ℓ) := by
  constructor
  · intro h
    by_cases hs : ∀ α ∈ Ioo (0 : ℝ) 1, StrictMono (twoEndsOf m α)
    · refine Or.inl ((certEquiv_iff m).1 ⟨h.sure, fun ρ hρ x y hxy α hα => ?_, h.subst, h.shift⟩)
      rw [h.part (Meas.isProb_pure x) hρ hα, h.part (Meas.isProb_pure y) hρ hα, h.sure, h.sure]
      linarith [hs α hα (sub_lt_sub_right hxy (m ρ))]
    · right
      push Not at hs
      obtain ⟨α, hα, hs⟩ := hs
      obtain ⟨x, y, hxy, hle⟩ : ∃ x y, x < y ∧ twoEndsOf m α y ≤ twoEndsOf m α x := by
        simpa [StrictMono] using hs
      rcases h.twoEnds.const_cases hα hxy (le_antisymm (h.twoEnds.mono α hα hxy.le) hle) with
        e | e
      · refine Or.inr (isProb_induction (fun x => ?_) fun x ρ q hq hρ ih => ?_)
        · rw [support_sure, h.sure]
          exact isGreatest_singleton
        · rw [support_mixture (Meas.isProb_pure x) hρ hq, h.part (Meas.isProb_pure x) hρ hq,
            h.sure, e q hq, ← max_add_add_left, add_sub_cancel, add_zero, support_sure]
          exact isGreatest_singleton.union ih
      · refine Or.inl (isProb_induction (fun x => ?_) fun x ρ q hq hρ ih => ?_)
        · rw [support_sure, h.sure]
          exact isLeast_singleton
        · rw [support_mixture (Meas.isProb_pure x) hρ hq, h.part (Meas.isProb_pure x) hρ hq,
            h.sure, e q hq, ← min_add_add_left, add_sub_cancel, add_zero, support_sure]
          exact isLeast_singleton.union ih
  · rintro (h | h | h)
    · exact ((certEquiv_iff m).2 h).weak
    · refine isWeakEquiv_of_op (f := min) (fun c x y hxy => min_le_min_right c hxy) (fun x => ?_)
        (fun ℓ ρ hℓ hρ α hα => ?_) fun ℓ hℓ t => ?_
      · have := h _ (Meas.isProb_pure x)
        rw [support_sure] at this
        exact this.unique isLeast_singleton
      · have := h _ (isProb_mixture hℓ hρ ⟨hα.1.le, hα.2.le⟩)
        rw [support_mixture hℓ hρ hα] at this
        exact this.unique ((h ℓ hℓ).union (h ρ hρ))
      · have := h _ (hℓ.map fun x => x + t)
        rw [support_shift] at this
        exact this.unique ((monotone_id.add_const t).map_isLeast (h ℓ hℓ))
    · refine isWeakEquiv_of_op (f := max) (fun c x y hxy => max_le_max_right c hxy) (fun x => ?_)
        (fun ℓ ρ hℓ hρ α hα => ?_) fun ℓ hℓ t => ?_
      · have := h _ (Meas.isProb_pure x)
        rw [support_sure] at this
        exact this.unique isGreatest_singleton
      · have := h _ (isProb_mixture hℓ hρ ⟨hα.1.le, hα.2.le⟩)
        rw [support_mixture hℓ hρ hα] at this
        exact this.unique ((h ℓ hℓ).union (h ρ hρ))
      · have := h _ (hℓ.map fun x => x + t)
        rw [support_shift] at this
        exact this.unique ((monotone_id.add_const t).map_isGreatest (h ℓ hℓ))

end WholeLow

end SafeAgents

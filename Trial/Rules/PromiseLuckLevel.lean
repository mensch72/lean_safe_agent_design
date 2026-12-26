import Trial.Rules.PromiseLuck
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Handing a promised level on after luck: the same level, or the same shortfall

Setting and first list of properties: `Trial/Rules/PromiseLuck.lean`. A level `y` was promised,
chance decides between branches, `B_i` is the best chance that is left in branch `i`, `B̄` their
mean, `y_i` the level there. Two further ways to hand the level on:

* **the same level wherever it is possible** (`sameLevelRule`): `y_i = min(B_i, λ)`, with the `λ`
  for which the mean is `y`;
* **the same shortfall wherever something is promised** (`sameLossRule`): `y_i = max(0, B_i − μ)`,
  with the `μ` for which the mean is `y`.

Their properties, next to `AxiomKeeps`, `AxiomPossible` and `AxiomAlike`:

* `AxiomUnused`: if a branch gets less than is possible there, then it does not matter how much is
  possible there, as long as the level stays possible.
* `AxiomUnusedLoss`: the same for the shortfalls `B_i − y_i`. If a branch gets something, let more
  or less be possible in it, and let the level before the lot change by the mean of this change.
  Then all shortfalls stay the same, as long as the shortfall of the branch stays possible.

**The theorems.** With the three common properties, `AxiomUnused` holds iff the rule is
`sameLevelRule` (`level_iff`), and `AxiomUnusedLoss` iff it is `sameLossRule` (`loss_iff`). The
second follows from the first by looking at the shortfalls in place of the levels (`dual`).

| | same fraction | same level | same shortfall |
|---|---|---|---|
| kept on average, possible, alike | yes | yes | yes |
| own branch only (`AxiomOwnBranch`) | yes | no | no |
| luck in stages (`AxiomStages`) | yes | no | no |
| unused room does not matter (`AxiomUnused`) | no | yes | no |
| unused loss does not matter (`AxiomUnusedLoss`) | no | no | yes |

One example gives every "no" (`example_values`): two branches, equally likely, with best chances 1
and 1/2, and the level 1/2. The same fraction gives 2/3 and 1/3, the same level 1/2 and 1/2, the
same shortfall 3/4 and 1/4.
-/

namespace SafeAgents.Constrained

open Luck

/-! ### Two further properties -/

/-- **Unused room does not matter.** If a branch gets less than is possible there, then the levels
stay the same when more or less is possible in this branch, as long as its level stays possible.

* `R`: the rule for handing a level on

The result is a proposition. -/
def AxiomUnused (R : HandOn) : Prop :=
  ∀ (ι : Type) [Fintype ι] (L L' : Luck ι) (y : ℝ) (i : ι), L.Fits y → L'.Ok → L'.prob = L.prob →
    (∀ j, j ≠ i → L'.best j = L.best j) → R ι L y i < L.best i → R ι L y i ≤ L'.best i →
      ∀ j, R ι L' y j = R ι L y j

/-- **Unused loss does not matter.** If a branch gets something, and in this branch more or less is
possible, and the level before the lot changes by the mean of that, then all shortfalls stay the
same, as long as the shortfall of this branch stays possible.

* `R`: the rule for handing a level on

The result is a proposition. -/
def AxiomUnusedLoss (R : HandOn) : Prop :=
  ∀ (ι : Type) [Fintype ι] (L L' : Luck ι) (y : ℝ) (i : ι), L.Fits y → L'.Ok → L'.prob = L.prob →
    (∀ j, j ≠ i → L'.best j = L.best j) → 0 < R ι L y i → L.best i - R ι L y i ≤ L'.best i →
      ∀ j, L'.best j - R ι L' (y + L.prob i * (L'.best i - L.best i)) j = L.best j - R ι L y j

/-! ### The same level wherever it is possible -/

section

variable {ι : Type} [Fintype ι]

/-- **The mean of the levels, if every branch gets the level `t` or what is possible there.**

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`: the lot
* `t`: the level

The result is `Σ_i p_i·min(B_i, t)`. -/
def Luck.capped (L : Luck ι) (t : ℝ) : ℝ := ∑ i, L.prob i * min (L.best i) t

/-- **The common level**: the number `λ ≥ 0` for which the mean of `min(B_i, λ)` is `y`. If there is
none, any number.

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`: the lot
* `y`: the level before the lot

The result is a real number. -/
noncomputable def Luck.commonLevel (L : Luck ι) (y : ℝ) : ℝ :=
  Classical.epsilon fun t => 0 ≤ t ∧ L.capped t = y

/-- a common level exists.

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`, `y`, `h`: a lot and a level that fit

The result: the common level is not negative, and the mean is `y`. -/
theorem Luck.Fits.commonLevel_spec {L : Luck ι} {y : ℝ} (h : L.Fits y) :
    0 ≤ L.commonLevel y ∧ L.capped (L.commonLevel y) = y := by
  refine Classical.epsilon_spec (p := fun t => 0 ≤ t ∧ L.capped t = y) ?_
  have hc : ContinuousOn L.capped (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    unfold Luck.capped
    fun_prop
  have h0 : L.capped 0 = 0 := by
    rw [Luck.capped]
    exact Finset.sum_eq_zero fun i _ => by rw [min_eq_right (h.ok.best_nonneg i), mul_zero]
  have h1 : L.capped 1 = L.mean := by
    rw [Luck.capped, mean]
    exact Finset.sum_congr rfl fun i _ => by rw [min_eq_left (h.ok.best_le_one i)]
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hc
    (show y ∈ Set.Icc (L.capped 0) (L.capped 1) from ⟨h0.symm ▸ h.nonneg, h1.symm ▸ h.le_mean⟩)
  exact ⟨t, ht.1, e⟩

/-- two common levels with the same mean give every branch the same.

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`, `h`: a lot that obeys its laws
* `t`, `u`, `e`: two levels with the same mean
* `i`: the branch

The result is `min(B_i, t) = min(B_i, u)`. -/
theorem Luck.Ok.capped_unique {L : Luck ι} (h : L.Ok) {t u : ℝ} (e : L.capped t = L.capped u)
    (i : ι) : min (L.best i) t = min (L.best i) u := by
  have key : ∀ t u : ℝ, t ≤ u → L.capped t = L.capped u →
      min (L.best i) t = min (L.best i) u := fun t u htu e => by
    have h1 := (Finset.sum_eq_sum_iff_of_le fun i _ => mul_le_mul_of_nonneg_left
      (min_le_min_left (L.best i) htu) (h.prob_pos i).le).1 e i (Finset.mem_univ i)
    exact mul_left_cancel₀ (h.prob_pos i).ne' h1
  rcases le_total t u with htu | htu
  · exact key t u htu e
  · exact (key u t htu e.symm).symm

end

/-- **The same level wherever it is possible**: `y_i = min(B_i, λ)`.

The result is a rule for handing a level on. -/
noncomputable def sameLevelRule : HandOn := fun _ _ L y i => min (L.best i) (L.commonLevel y)

/-- if the levels are `min(B_i, t)` for one number `t` and their mean is `y`, they are those of
`sameLevelRule`.

* `ι`, `[Fintype ι]`: the branches
* `L`, `y`, `h`: a lot and a level that fit
* `t`, `ht`: a number for which the mean is `y`
* `i`: the branch

The result is the equation. -/
theorem sameLevelRule_eq {ι : Type} [Fintype ι] {L : Luck ι} {y : ℝ} (h : L.Fits y) {t : ℝ}
    (ht : L.capped t = y) (i : ι) : sameLevelRule ι L y i = min (L.best i) t :=
  h.ok.capped_unique (h.commonLevel_spec.2.trans ht.symm) i

/-- the same level has the four properties.

The result is their conjunction for `sameLevelRule`. -/
theorem level_axioms : AxiomKeeps sameLevelRule ∧ AxiomPossible sameLevelRule ∧
    AxiomAlike sameLevelRule ∧
    AxiomUnused sameLevelRule := by
  refine ⟨fun _ _ _ _ h => h.commonLevel_spec.2, fun _ _ _ _ h i =>
    ⟨le_min (h.ok.best_nonneg i) h.commonLevel_spec.1, min_le_left _ _⟩,
    fun _ _ _ _ _ _ _ e => congrArg (min · _) e, ?_⟩
  intro ι _ L L' y i h h' hp hj hlt hle j
  -- the common level lies below what was and what is possible in this branch
  have h1 : L.commonLevel y < L.best i := by
    rcases min_choice (L.best i) (L.commonLevel y) with e | e
    · exact absurd hlt (by rw [sameLevelRule, e]; exact lt_irrefl _)
    · rw [sameLevelRule, e] at hlt
      exact hlt
  have h2 : L.commonLevel y ≤ L'.best i := by
    rw [sameLevelRule, min_eq_right h1.le] at hle
    exact hle
  have h3 : ∀ j, min (L'.best j) (L.commonLevel y) = min (L.best j) (L.commonLevel y) := fun j => by
    rcases eq_or_ne j i with rfl | hne
    · rw [min_eq_right h1.le, min_eq_right h2]
    · rw [hj j hne]
  have h4 : L'.capped (L.commonLevel y) = y := by
    rw [Luck.capped, Finset.sum_congr rfl fun j _ => by rw [h3 j, hp]]
    exact h.commonLevel_spec.2
  have h5 : L'.Fits y := h'.fits (fun j => ⟨le_min (h'.best_nonneg j) h.commonLevel_spec.1,
    min_le_left _ _⟩) h4
  rw [sameLevelRule_eq h5 h4 j, h3 j]
  rfl

/-- **The same level wherever it is possible, characterised.** The level is kept on average, only
what is possible is promised, branches with the same best chance get the same level, and unused room
does not matter, iff the levels are those of `sameLevelRule`.

* `R`: a rule for handing a level on

The result is the equivalence; the equation is claimed for lots and levels that fit. -/
theorem level_iff (R : HandOn) :
    (AxiomKeeps R ∧ AxiomPossible R ∧ AxiomAlike R ∧ AxiomUnused R) ↔
      ∀ (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ), L.Fits y → ∀ i,
        R ι L y i = sameLevelRule ι L y i := by
  constructor
  · rintro ⟨hK, hP, hA, hU⟩ ι _ L y h i
    classical
    -- who gets less than is possible gets the greatest level
    have key : ∀ i j, R ι L y i < L.best i → R ι L y j ≤ R ι L y i := by
      intro i j hi
      by_contra hc
      rw [not_le] at hc
      have hij : i ≠ j := fun e => hc.ne (congrArg _ e)
      have hx : 0 ≤ R ι L y j ∧ R ι L y j ≤ 1 :=
        ⟨(hP ι L y h j).1, (hP ι L y h j).2.trans (h.ok.best_le_one j)⟩
      -- let as much be possible in branch `i` as branch `j` gets
      have ok1 : ∀ M : Luck ι, M.Ok → ∀ k, (⟨M.prob, Function.update M.best k (R ι L y j)⟩ :
          Luck ι).Ok := fun M hM k => ⟨hM.prob_pos, hM.prob_sum, fun l => by
        show 0 ≤ Function.update M.best k (R ι L y j) l
        by_cases e : l = k
        · subst e; rw [Function.update_self]; exact hx.1
        · rw [Function.update_of_ne e]; exact hM.best_nonneg l, fun l => by
        show Function.update M.best k (R ι L y j) l ≤ 1
        by_cases e : l = k
        · subst e; rw [Function.update_self]; exact hx.2
        · rw [Function.update_of_ne e]; exact hM.best_le_one l⟩
      set L₁ : Luck ι := ⟨L.prob, Function.update L.best i (R ι L y j)⟩ with hL1
      have hb1i : L₁.best i = R ι L y j := Function.update_self _ _ _
      have hb1 : ∀ k, k ≠ i → L₁.best k = L.best k := fun k hk => Function.update_of_ne hk _ _
      have h1 := hU ι L L₁ y i h (ok1 L h.ok i) rfl hb1 hi (hb1i ▸ hc.le)
      have hf1 : L₁.Fits y := (ok1 L h.ok i).fits (x := R ι L y) (fun k => by
        refine ⟨(hP ι L y h k).1, ?_⟩
        rcases eq_or_ne k i with rfl | hk
        · rw [hb1i]; exact hc.le
        · rw [hb1 k hk]; exact (hP ι L y h k).2) (hK ι L y h)
      rcases (hP ι L y h j).2.eq_or_lt with e | hlt
      · -- branch `j` gets all that is possible: now both branches are alike
        have h2 := hA ι L₁ y hf1 i j (by rw [hb1i, hb1 j hij.symm, e])
        rw [h1 i, h1 j] at h2
        exact hc.ne h2
      · -- otherwise let no more be possible in branch `j` than it gets
        set L₂ : Luck ι := ⟨L₁.prob, Function.update L₁.best j (R ι L y j)⟩ with hL2
        have hb2j : L₂.best j = R ι L y j := Function.update_self _ _ _
        have hb2 : ∀ k, k ≠ j → L₂.best k = L₁.best k := fun k hk => Function.update_of_ne hk _ _
        have hlt1 : R ι L₁ y j < L₁.best j := by
          rw [h1 j, hb1 j hij.symm]
          exact hlt
        have h3 := hU ι L₁ L₂ y j hf1 (ok1 L₁ hf1.ok j) rfl hb2 hlt1 (by rw [h1 j, hb2j])
        have hf2 : L₂.Fits y := (ok1 L₁ hf1.ok j).fits (x := R ι L y) (fun k => by
          refine ⟨(hP ι L y h k).1, ?_⟩
          rcases eq_or_ne k j with rfl | hk
          · rw [hb2j]
          · rw [hb2 k hk, ← h1 k]; exact (hP ι L₁ y hf1 k).2) (hK ι L y h)
        have h2 := hA ι L₂ y hf2 i j (by rw [hb2j, hb2 i hij, hb1i])
        rw [h3 i, h3 j, h1 i, h1 j] at h2
        exact hc.ne h2
    -- so one number gives all levels
    obtain ⟨t, ht⟩ : ∃ t, ∀ i, R ι L y i = min (L.best i) t := by
      by_cases hall : ∃ i, R ι L y i < L.best i
      · obtain ⟨i, hi⟩ := hall
        refine ⟨R ι L y i, fun j => ?_⟩
        rcases (hP ι L y h j).2.eq_or_lt with e | hlt
        · rw [← e]
          exact (min_eq_left (key i j hi)).symm
        · have e := le_antisymm (key i j hi) (key j i hlt)
          rw [e] at hlt ⊢
          exact (min_eq_right hlt.le).symm
      · refine ⟨1, fun j => ?_⟩
        rw [min_eq_left (h.ok.best_le_one j)]
        exact le_antisymm (hP ι L y h j).2 (not_lt.1 fun hlt => hall ⟨j, hlt⟩)
    have h1 : L.capped t = y := by
      rw [Luck.capped, ← hK ι L y h]
      exact Finset.sum_congr rfl fun j _ => by rw [ht j]
    rw [sameLevelRule_eq h h1 i, ht i]
  · intro hR
    obtain ⟨h1, h2, h3, h4⟩ := level_axioms
    refine ⟨fun ι _ L y h => ?_, fun ι _ L y h i => ?_, fun ι _ L y h i j e => ?_,
      fun ι _ L L' y i h h' hp hj hlt hle j => ?_⟩
    · rw [Finset.sum_congr rfl fun i _ => by rw [hR ι L y h i]]
      exact h1 ι L y h
    · rw [hR ι L y h i]
      exact h2 ι L y h i
    · rw [hR ι L y h i, hR ι L y h j]
      exact h3 ι L y h i j e
    · rw [hR ι L y h i] at hlt hle
      have h5 := h4 ι L L' y i h h' hp hj hlt hle
      have h6 : L'.Fits y := h'.fits (x := sameLevelRule ι L y) (fun k => by
        refine ⟨(h2 ι L y h k).1, ?_⟩
        rcases eq_or_ne k i with rfl | hk
        · exact hle
        · rw [hj k hk]; exact (h2 ι L y h k).2) (by rw [hp]; exact h1 ι L y h)
      rw [hR ι L' y h6 j, hR ι L y h j]
      exact h5 j

/-! ### The same shortfall wherever something is promised -/

/-- **The rule for the shortfalls**: what `R` leaves out, if the shortfall `z` before the lot is
handed on in place of the level.

* `R`: a rule for handing a level on

The result is the rule `(L, z, i) ↦ B_i − R(L, B̄ − z)_i`. -/
def dual (R : HandOn) : HandOn := fun ι _ L z i => L.best i - R ι L (L.mean - z) i

/-- the shortfalls of the shortfalls are the levels.

* `R`: a rule for handing a level on
* `ι`, `[Fintype ι]`, `L`, `y`, `i`: the branches, the lot, the level and the branch

The result is the equation. -/
theorem dual_dual (R : HandOn) (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ) (i : ι) :
    dual (dual R) ι L y i = R ι L y i := by
  rw [dual, dual, sub_sub_cancel, sub_sub_cancel]

/-- a level fits iff its shortfall fits.

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`, `y`, `h`: a lot and a level that fit

The result is the proposition for the shortfall `B̄ − y`. -/
theorem Luck.Fits.dual {ι : Type} [Fintype ι] {L : Luck ι} {y : ℝ} (h : L.Fits y) :
    L.Fits (L.mean - y) :=
  ⟨h.ok, sub_nonneg.2 h.le_mean, sub_le_self _ h.nonneg⟩

/-- the three common properties and unused loss, for the levels, are the three common properties and
unused room, for the shortfalls.

* `R`: a rule for handing a level on
* `h`: the four properties of the rule for the levels

The result is the four properties of the rule for the shortfalls. -/
theorem dual_axioms {R : HandOn}
    (h : AxiomKeeps R ∧ AxiomPossible R ∧ AxiomAlike R ∧ AxiomUnusedLoss R) :
    AxiomKeeps (dual R) ∧ AxiomPossible (dual R) ∧ AxiomAlike (dual R) ∧ AxiomUnused (dual R) := by
  obtain ⟨hK, hP, hA, hU⟩ := h
  refine ⟨fun ι _ L z h => ?_, fun ι _ L z h i => ?_, fun ι _ L z h i j e => ?_,
    fun ι _ L L' z i h h' hp hj hlt hle j => ?_⟩
  · have h1 := hK ι L _ h.dual
    simp only [dual, mul_sub, Finset.sum_sub_distrib]
    rw [h1, ← mean, sub_sub_cancel]
  · have h1 := hP ι L _ h.dual i
    exact ⟨sub_nonneg.2 h1.2, sub_le_self _ h1.1⟩
  · show L.best i - _ = L.best j - _
    rw [hA ι L _ h.dual i j e, e]
  · have hm : L'.mean - z = L.mean - z + L.prob i * (L'.best i - L.best i) := by
      have h1 : L'.mean - L.mean = L.prob i * (L'.best i - L.best i) := by
        rw [mean, mean, ← Finset.sum_sub_distrib]
        refine (Finset.sum_eq_single i (fun k _ hk => ?_) fun hi =>
          absurd (Finset.mem_univ i) hi).trans ?_
        · rw [hp, hj k hk, sub_self]
        · rw [hp, ← mul_sub]
      linear_combination h1
    show L'.best j - R ι L' (L'.mean - z) j = _
    rw [hm]
    refine hU ι L L' _ i h.dual h' hp hj ?_ hle j
    have h2 : L.best i - R ι L (L.mean - z) i < L.best i := hlt
    linarith

/-- the same the other way: from the shortfalls to the levels.

* `R`: a rule for handing a level on
* `h`: the four properties, with unused room, of the rule for the levels

The result is the four properties, with unused loss, of the rule for the shortfalls. -/
theorem dual_axioms' {R : HandOn}
    (h : AxiomKeeps R ∧ AxiomPossible R ∧ AxiomAlike R ∧ AxiomUnused R) :
    AxiomKeeps (dual R) ∧ AxiomPossible (dual R) ∧ AxiomAlike (dual R) ∧
      AxiomUnusedLoss (dual R) := by
  obtain ⟨hK, hP, hA, hU⟩ := h
  refine ⟨fun ι _ L z h => ?_, fun ι _ L z h i => ?_, fun ι _ L z h i j e => ?_,
    fun ι _ L L' z i h h' hp hj hlt hle j => ?_⟩
  · have h1 := hK ι L _ h.dual
    simp only [dual, mul_sub, Finset.sum_sub_distrib]
    rw [h1, ← mean, sub_sub_cancel]
  · have h1 := hP ι L _ h.dual i
    exact ⟨sub_nonneg.2 h1.2, sub_le_self _ h1.1⟩
  · show L.best i - _ = L.best j - _
    rw [hA ι L _ h.dual i j e, e]
  · have hm : L'.mean - (z + L.prob i * (L'.best i - L.best i)) = L.mean - z := by
      have h1 : L'.mean - L.mean = L.prob i * (L'.best i - L.best i) := by
        rw [mean, mean, ← Finset.sum_sub_distrib]
        refine (Finset.sum_eq_single i (fun k _ hk => ?_) fun hi =>
          absurd (Finset.mem_univ i) hi).trans ?_
        · rw [hp, hj k hk, sub_self]
        · rw [hp, ← mul_sub]
      linear_combination h1
    have h2 : 0 < L.best i - R ι L (L.mean - z) i := hlt
    have h3 : L.best i - (L.best i - R ι L (L.mean - z) i) ≤ L'.best i := hle
    show L'.best j - (L'.best j - R ι L' _ j) = L.best j - (L.best j - R ι L (L.mean - z) j)
    rw [hm, sub_sub_cancel, sub_sub_cancel]
    exact hU ι L L' _ i h.dual h' hp hj (sub_pos.1 h2) (by linarith) j

/-- **The same shortfall wherever something is promised**: `y_i = max(0, B_i − μ)`.

The result is a rule for handing a level on. -/
noncomputable def sameLossRule : HandOn := dual sameLevelRule

/-- the formula of the rule.

* `ι`, `[Fintype ι]`, `L`, `y`, `i`: the branches, the lot, the level and the branch

The result is `y_i = max(0, B_i − μ)`, with `μ` the common level of the shortfall `B̄ − y`. -/
theorem sameLossRule_eq (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ) (i : ι) :
    sameLossRule ι L y i = max 0 (L.best i - L.commonLevel (L.mean - y)) := by
  rw [sameLossRule, dual, sameLevelRule]
  rcases le_total (L.best i) (L.commonLevel (L.mean - y)) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.2 h), sub_self]
  · rw [min_eq_right h, max_eq_right (sub_nonneg.2 h)]

/-- **The same shortfall wherever something is promised, characterised.** The level is kept on
average, only what is possible is promised, branches with the same best chance get the same level,
and unused loss does not matter, iff the levels are those of `sameLossRule`.

* `R`: a rule for handing a level on

The result is the equivalence; the equation is claimed for lots and levels that fit. -/
theorem loss_iff (R : HandOn) :
    (AxiomKeeps R ∧ AxiomPossible R ∧ AxiomAlike R ∧ AxiomUnusedLoss R) ↔
      ∀ (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ), L.Fits y → ∀ i,
        R ι L y i = sameLossRule ι L y i := by
  constructor
  · intro h ι _ L y hf i
    have h1 := (level_iff (dual R)).1 (dual_axioms h) ι L _ hf.dual i
    rw [← dual_dual R ι L y i]
    show L.best i - dual R ι L (L.mean - y) i = _
    rw [h1]
    rfl
  · intro hR
    have h1 : AxiomKeeps (dual R) ∧ AxiomPossible (dual R) ∧ AxiomAlike (dual R) ∧
        AxiomUnused (dual R) := by
      refine (level_iff (dual R)).2 fun ι _ L z hf i => ?_
      show L.best i - R ι L (L.mean - z) i = _
      rw [hR ι L _ hf.dual i]
      exact dual_dual sameLevelRule ι L z i
    have h2 := dual_axioms' h1
    have e : dual (dual R) = R := by
      funext ι _ L y i
      exact dual_dual R ι L y i
    rw [e] at h2
    exact h2

/-! ### The table -/

/-- **The example**: two branches, equally likely, with best chances 1 and 1/2, and the level 1/2.

The result: the lot and the level fit; and what the three rules give the first branch. -/
theorem example_values : (two (1 / 2) 1 (1 / 2)).Fits (1 / 2) ∧
    fractionRule Bool (two (1 / 2) 1 (1 / 2)) (1 / 2) true = 2 / 3 ∧
    sameLevelRule Bool (two (1 / 2) 1 (1 / 2)) (1 / 2) true = 1 / 2 ∧
    sameLossRule Bool (two (1 / 2) 1 (1 / 2)) (1 / 2) true = 3 / 4 := by
  have hm : (two (1 / 2) 1 (1 / 2)).mean = 3 / 4 := by
    rw [two_mean]
    norm_num
  have hf : (two (1 / 2) 1 (1 / 2)).Fits (1 / 2) :=
    ⟨two_ok (by norm_num) (by norm_num) ⟨zero_le_one, le_rfl⟩ ⟨by norm_num, by norm_num⟩,
      by norm_num, by rw [hm]; norm_num⟩
  have hcap : ∀ t : ℝ, (two (1 / 2) 1 (1 / 2)).capped t =
      1 / 2 * min 1 t + (1 - 1 / 2) * min (1 / 2) t := fun t => by
    rw [Luck.capped, Fintype.sum_bool]
    rfl
  refine ⟨hf, ?_, ?_, ?_⟩
  · show 1 / 2 / (two (1 / 2) 1 (1 / 2)).mean * 1 = 2 / 3
    rw [hm]
    norm_num
  · rw [sameLevelRule_eq hf (t := 1 / 2) (by rw [hcap]; norm_num) true]
    show min 1 (1 / 2 : ℝ) = 1 / 2
    norm_num
  · have hf' := hf.dual
    rw [sameLossRule, dual, sameLevelRule_eq hf' (t := 1 / 4) (by rw [hcap, hm]; norm_num) true]
    show 1 - min 1 (1 / 4 : ℝ) = 3 / 4
    norm_num

/-- **The same fraction has neither of the two properties of this file.**

The result is both negations for `fractionRule`. -/
theorem fraction_not : ¬ AxiomUnused fractionRule ∧ ¬ AxiomUnusedLoss fractionRule := by
  obtain ⟨hf, h1, h2, h3⟩ := example_values
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h4 := (level_iff fractionRule).1 ⟨fraction_keeps, fraction_possible, fraction_alike, h⟩
      Bool _ _ hf true
    rw [h1, h2] at h4
    norm_num at h4
  · have h4 := (loss_iff fractionRule).1 ⟨fraction_keeps, fraction_possible, fraction_alike, h⟩
      Bool _ _ hf true
    rw [h1, h3] at h4
    norm_num at h4

/-- **The same level reads more than the own branch, depends on stages, and unused loss matters.**

The result is the three negations for `sameLevelRule`. -/
theorem level_not : ¬ AxiomOwnBranch sameLevelRule ∧ ¬ AxiomStages sameLevelRule ∧
    ¬ AxiomUnusedLoss sameLevelRule := by
  obtain ⟨hf, h1, h2, h3⟩ := example_values
  obtain ⟨hK, hP, hA, -⟩ := level_axioms
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h4 : sameLevelRule Bool _ _ true = fractionRule Bool _ _ true :=
      (fraction_iff_own sameLevelRule).1 ⟨hK, hP, h⟩ Bool _ _ hf true
    rw [h1, h2] at h4
    norm_num at h4
  · have h4 : sameLevelRule Bool _ _ true = fractionRule Bool _ _ true :=
      (fraction_iff_stages sameLevelRule).1 ⟨hK, hP, hA, h⟩ Bool _ _ hf true
    rw [h1, h2] at h4
    norm_num at h4
  · have h4 := (loss_iff sameLevelRule).1 ⟨hK, hP, hA, h⟩ Bool _ _ hf true
    rw [h2, h3] at h4
    norm_num at h4

/-- **The same shortfall reads more than the own branch, depends on stages, and unused room
matters.**

The result is the three negations for `sameLossRule`. -/
theorem loss_not : ¬ AxiomOwnBranch sameLossRule ∧ ¬ AxiomStages sameLossRule ∧
    ¬ AxiomUnused sameLossRule := by
  obtain ⟨hf, h1, h2, h3⟩ := example_values
  obtain ⟨hK, hP, hA, -⟩ := (loss_iff sameLossRule).2 fun _ _ _ _ _ _ => rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h4 : sameLossRule Bool _ _ true = fractionRule Bool _ _ true :=
      (fraction_iff_own sameLossRule).1 ⟨hK, hP, h⟩ Bool _ _ hf true
    rw [h1, h3] at h4
    norm_num at h4
  · have h4 : sameLossRule Bool _ _ true = fractionRule Bool _ _ true :=
      (fraction_iff_stages sameLossRule).1 ⟨hK, hP, hA, h⟩ Bool _ _ hf true
    rw [h1, h3] at h4
    norm_num at h4
  · have h4 := (level_iff sameLossRule).1 ⟨hK, hP, hA, h⟩ Bool _ _ hf true
    rw [h2, h3] at h4
    norm_num at h4

end SafeAgents.Constrained

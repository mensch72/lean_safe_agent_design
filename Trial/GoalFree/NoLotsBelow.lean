import Trial.GoalFree.NoLotsNumbers

/-!
# Prospects without the axiom on seen lots: a bound from below by a random code book

How much power is there at least in a prospect with finitely many plans and outcomes and fixed
times? The bound of this file holds for every metric with the numbers `c`, `χ`, `ρ` (`PointForm`,
`NoLotsNumbers.lean`) and needs no axiom on seen lots.

The idea is that of a random code. A book of `M` words is drawn and shown; each word is a plan,
drawn by the law `p`. The person picks a word. Its outcome `y` shows which word was picked if this
word is the only one in the book that fits `y` (`OnlyFits`). So the prospect is at least as good as
a choice between `M` words, each of which is read rightly with a certain chance. The lot of the book
does not matter (`NoLotAxioms.timed_le_lot`), and `PointForm.pool` gives the power of the choice.

* `sum_onlyFits`: the chance that a given word is the only one that fits.
* **`PointForm.book_le`**: the bound for a given size of the book.
* **`PointForm.type_le`**: the bound without this size, with `β = 1 / (χ - c)`.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

open Prospect

variable {X : Prospect → ℝ} {c χ ρ : ℝ} {A Ω : Type} [Fintype A] [Nonempty A] [Fintype Ω]
  {q : A → Ω → ℝ} {v d : Ω → ℝ}

/-- The word `m` is the only one in the book `k` that fits the outcome `y`, and `y` is one of the
outcomes that are read.

* `A`, `Ω`: the plans and the outcomes (implicit)
* `M`: the number of words (implicit)
* `E`: which plan fits which outcome
* `Y`: the outcomes that are read
* `k`: the book, which has a plan for each word
* `m`: the word
* `y`: the outcome

The result is a proposition. -/
def OnlyFits {M : ℕ} (E : A → Ω → Prop) (Y : Finset Ω) (k : Fin M → A) (m : Fin M) (y : Ω) :
    Prop :=
  y ∈ Y ∧ E (k m) y ∧ ∀ m', m' ≠ m → ¬ E (k m') y

omit [Nonempty A] [Fintype Ω] in
open Classical in
/-- the chance that a given word of a random book is the only one that fits an outcome.

* `A`, `Ω`, `[Fintype A]`: the plans (implicit), finitely many; the outcomes (implicit)
* `p`, `hp`: a law on the plans (implicit)
* `M`: the number of words (implicit)
* `E`, `Y`: which plan fits which outcome, and the outcomes that are read (implicit)
* `y`, `hy`: the outcome (implicit), which is read
* `κ`, `hκ`: the chance that a plan drawn by `p` fits it (implicit)
* `m`: the word

The result is the equation: the chance is `κ (1 - κ)^(M - 1)`. -/
theorem sum_onlyFits {M : ℕ} {p : A → ℝ} (hp : IsLaw p) {E : A → Ω → Prop} {Y : Finset Ω} {κ : ℝ}
    {y : Ω} (hy : y ∈ Y) (hκ : ∑ a, (if E a y then p a else 0) = κ) (m : Fin M) :
    ∑ k : Fin M → A, (∏ i, p (k i)) * (if OnlyFits E Y k m y then 1 else 0) =
      κ * (1 - κ) ^ (M - 1) := by
  have h2 : ∑ a, (if E a y then 0 else p a) = 1 - κ := by
    rw [← hκ, ← hp.2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have e : ∀ k : Fin M → A, (∏ i, p (k i)) * (if OnlyFits E Y k m y then 1 else 0) =
      ∏ i, if i = m then (if E (k i) y then p (k i) else 0)
        else if E (k i) y then 0 else p (k i) := fun k => by
    split_ifs with h
    · rw [mul_one]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i = m
      · rw [ite_eq_left hi, hi, ite_eq_left h.2.1]
      · rw [ite_eq_right hi, ite_eq_right (h.2.2 i hi)]
    · rw [mul_zero]
      symm
      by_contra hn
      have hn' := Finset.prod_ne_zero_iff.1 hn
      refine h ⟨hy, ?_, fun i hi => ?_⟩
      · by_contra h3
        exact hn' m (Finset.mem_univ _) (by rw [ite_eq_left rfl, ite_eq_right h3])
      · intro h3
        exact hn' i (Finset.mem_univ _) (by rw [ite_eq_right hi, ite_eq_left h3])
  rw [Finset.sum_congr rfl fun k _ => e k, ← Fintype.prod_sum fun (i : Fin M) (a : A) =>
    if i = m then (if E a y then p a else 0) else if E a y then 0 else p a]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
  congr 1
  · simpa using hκ
  · rw [Finset.prod_congr rfl (g := fun _ => 1 - κ) fun i hi => ?_, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
    rw [← h2]
    exact Finset.sum_congr rfl fun a _ => ite_eq_right (Finset.ne_of_mem_erase hi)

open Classical in
/-- **A bound from below by a random code book of a given size.**

* `X`: the metric, in bits (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `A`, `Ω`, `[Fintype A]`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), finitely many and at
  least one; the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `p`, `hp`: a law on the plans (implicit)
* `E`, `Y`, `hY`: which plan fits which outcome, and the outcomes that are read (implicit), at least
  one
* `w`, `w0`, `hw`: a positive number (implicit): under a plan that fits an outcome, this outcome has
  at least the chance `w`
* `v₀`, `v00`, `hv`: a positive bound on the volumes of the outcomes that are read (implicit)
* `δ₀`, `δ0`, `hd`: a bound on their times (implicit), not negative
* `κ`, `κ0`, `hκ`: the chance that a plan drawn by `p` fits an outcome (implicit), positive and the
  same for all outcomes that are read
* `M`, `hM`: the number of words (implicit), at least one
* `κ1`: a word can be the only one that fits

The result is the inequality. Its left side is the number of options of a choice between `M` words,
each of which is read rightly with the chance `w |Y| κ (1 - κ)^(M - 1)`. -/
theorem PointForm.book_le (h : PointForm X c χ ρ) (h' : TimedOk q v d) {p : A → ℝ} (hp : IsLaw p)
    {E : A → Ω → Prop} {Y : Finset Ω} {w v₀ δ₀ κ : ℝ} (w0 : 0 < w) (v00 : 0 < v₀) (δ0 : 0 ≤ δ₀)
    (hw : ∀ a, ∀ y ∈ Y, E a y → w ≤ q a y) (hv : ∀ y ∈ Y, v y ≤ v₀) (hd : ∀ y ∈ Y, d y ≤ δ₀)
    (hκ : ∀ y ∈ Y, ∑ a, (if E a y then p a else 0) = κ) (hY : Y.Nonempty) (κ0 : 0 < κ)
    {M : ℕ} (hM : 0 < M) (κ1 : 0 < (1 - κ) ^ (M - 1)) :
    M * ((w * (Y.card * (κ * (1 - κ) ^ (M - 1)))) ^ χ *
      sureCount c ρ (v₀ * (Y.card * (κ * (1 - κ) ^ (M - 1)))) δ₀) ≤ 2 ^ X (timed q v d) := by
  obtain ⟨l, hl⟩ : ∃ l, l = (Y.card : ℝ) * (κ * (1 - κ) ^ (M - 1)) := ⟨_, rfl⟩
  have l0 : 0 < l := hl ▸ mul_pos (Nat.cast_pos.2 hY.card_pos)
    (mul_pos κ0 κ1)
  rw [← hl]
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  -- the law of the book, and how it is read
  obtain ⟨γ, hγ⟩ : ∃ γ : (Fin M → A) → ℝ, ∀ k, γ k = ∏ i, p (k i) := ⟨_, fun _ => rfl⟩
  have lγ : IsLaw γ := by
    refine ⟨fun k => hγ k ▸ Finset.prod_nonneg fun i _ => hp.1 _, ?_⟩
    rw [Finset.sum_congr rfl fun k _ => hγ k, ← Fintype.prod_sum fun (_ : Fin M) (a : A) => p a,
      Finset.prod_eq_one fun _ _ => hp.2]
  have uniq : ∀ {k : Fin M → A} {m m' : Fin M} {y : Ω}, OnlyFits E Y k m y →
      OnlyFits E Y k m' y → m = m' := fun {k m m' y} h1 h2 => by
    by_contra hn
    exact h2.2.2 m hn h1.2.1
  obtain ⟨f, hf⟩ : ∃ f : (Fin M → A) → Ω → Option (Fin M),
      ∀ k y m, f k y = some m ↔ OnlyFits E Y k m y := by
    refine ⟨fun k y => if h : ∃ m, OnlyFits E Y k m y then some h.choose else none,
      fun k y m => ?_⟩
    by_cases h1 : ∃ m, OnlyFits E Y k m y
    · simp only [dite_eq_left h1, Option.some.injEq]
      exact ⟨fun h2 => h2 ▸ h1.choose_spec, fun h2 => uniq h1.choose_spec h2⟩
    · simp only [dite_eq_right h1]
      exact ⟨fun h2 => (Option.some_ne_none m h2.symm).elim, fun h2 => (h1 ⟨m, h2⟩).elim⟩
  have cnt : ∀ m, ∑ k, γ k * ∑ y, (if f k y = some m then (1 : ℝ) else 0) = l := fun m => by
    have e : ∀ k, γ k * ∑ y, (if f k y = some m then (1 : ℝ) else 0) =
        ∑ y, (∏ i, p (k i)) * (if OnlyFits E Y k m y then 1 else 0) := fun k => by
      rw [hγ, Finset.mul_sum]
      simp only [hf]
    rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_comm,
      ← Finset.sum_subset (Finset.subset_univ Y) fun y _ hy => ?_,
      Finset.sum_congr rfl fun y hy => sum_onlyFits hp hy (hκ y hy) m, Finset.sum_const,
      nsmul_eq_mul, hl]
    exact Finset.sum_eq_zero fun k _ => by rw [ite_eq_right fun h1 => hy h1.1, mul_zero]
  have low : ∀ m, w * l ≤ ∑ k, γ k * ∑ y, (if f k y = some m then q (k m) y else 0) := fun m => by
    rw [← cnt m, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (lγ.1 k)
    split_ifs with h1
    · have h2 := (hf k y m).1 h1
      rw [mul_one]
      exact hw _ y h2.1 h2.2.1
    · rw [mul_zero]
  have wl1 : w * l ≤ 1 := by
    refine (low ⟨0, hM⟩).trans ?_
    rw [← lγ.2]
    refine Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (lγ.1 k) ?_
    refine (Finset.sum_le_sum fun y _ => ?_).trans (h'.total (k ⟨0, hM⟩))
    split_ifs
    exacts [le_rfl, h'.nonneg _ _]
  have o := timedOk_pool (ι := Fin M) (p := fun _ => w * l) (v := fun _ => v₀ * l)
    (t := fun _ => δ₀) (fun _ => mul_pos w0 l0) (fun _ => wl1) (fun _ => mul_pos v00 l0) fun _ => δ0
  have e := h.pool (Fin M) (fun _ => w * l) (fun _ => v₀ * l) (fun _ => δ₀)
    (fun _ => mul_pos w0 l0) (fun _ => wl1) (fun _ => mul_pos v00 l0) fun _ => δ0
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e
  rw [← e]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  refine h.ax.timed_le_lot lγ o h' f (fun m => ?_) (fun k y m h1 => hd y ((hf k y m).1 h1).1)
    fun m => ⟨Unit, inferInstance, fun _ _ => 1, fun k _ => k m,
      fun _ => ⟨fun _ => zero_le_one, by simp⟩, fun m' => ?_⟩
  · rw [← cnt m, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_left_comm v₀]
    refine mul_le_mul_of_nonneg_left ?_ (lγ.1 k)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    split_ifs with h1
    · rw [mul_one]
      exact hv y ((hf k y m).1 h1).1
    · rw [mul_zero]
  · simp only [Fintype.sum_unique, one_mul]
    split_ifs with h1
    · exact h1 ▸ low m
    · exact Finset.sum_nonneg fun k _ => mul_nonneg (lγ.1 k) (Finset.sum_nonneg fun y _ => by
        split_ifs
        exacts [h'.nonneg _ _, le_rfl])

open Classical in
/-- **The bound without the size of the book**: a book of about `1/κ` words is taken.

* `X`: the metric, in bits (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `A`, `Ω`, `[Fintype A]`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), finitely many and at
  least one; the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `p`, `hp`: a law on the plans (implicit)
* `β`, `hβ`: the number `1 / (χ - c)` (implicit)
* `E`, `Y`: which plan fits which outcome, and the outcomes that are read (implicit)
* `w`, `w0`, `hw`: a positive number (implicit): under a plan that fits an outcome, this outcome has
  at least the chance `w`
* `v₀`, `v00`, `hv`: a positive bound on the volumes of the outcomes that are read (implicit)
* `δ₀`, `δ0`, `hd`: a bound on their times (implicit), not negative
* `κ`, `κ0`, `hκ`: the chance that a plan drawn by `p` fits an outcome (implicit), positive and the
  same for all outcomes that are read

The result is the inequality `|Y| κ^(1 - β) u^β w^(β χ) ≤ 4 (2^X)^β`, where `u = v₀^(-c) 2^(-ρ δ₀)`
is the number of options of one sure outcome with the greatest volume and the latest time. -/
theorem PointForm.type_le (h : PointForm X c χ ρ) (h' : TimedOk q v d) {p : A → ℝ} (hp : IsLaw p)
    {E : A → Ω → Prop} {Y : Finset Ω} {w v₀ δ₀ κ : ℝ} (w0 : 0 < w)
    (v00 : 0 < v₀) (δ0 : 0 ≤ δ₀) (hw : ∀ a, ∀ y ∈ Y, E a y → w ≤ q a y) (hv : ∀ y ∈ Y, v y ≤ v₀)
    (hd : ∀ y ∈ Y, d y ≤ δ₀) (hκ : ∀ y ∈ Y, ∑ a, (if E a y then p a else 0) = κ) (κ0 : 0 < κ)
    {β : ℝ} (hβ : β * (χ - c) = 1) :
    Y.card * (κ ^ (1 - β) * (sureCount c ρ v₀ δ₀ ^ β * w ^ (β * χ))) ≤
      4 * (2 ^ X (timed q v d)) ^ β := by
  have F0 : (0 : ℝ) < 2 ^ X (timed q v d) := Real.rpow_pos_of_pos two_pos _
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · rw [Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity
  have g1 : 1 ≤ χ - c := by linarith [h.chance]
  have β0 : 0 < β := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (zero_le_one.trans g1)
    linarith
  have β1 : β ≤ 1 := hβ ▸ le_mul_of_one_le_right β0.le g1
  have κ1 : κ ≤ 1 := by
    obtain ⟨y₀, hy₀⟩ := hY
    rw [← hκ y₀ hy₀, ← hp.2]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs
    exacts [le_rfl, hp.1 a]
  -- the size of the book
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈1 / (2 * κ)⌉₊ := ⟨_, rfl⟩
  have k0 : 0 < 1 / (2 * κ) := by positivity
  have M0 : 0 < M := hM ▸ Nat.ceil_pos.2 k0
  have M1 : 1 / (2 * κ) ≤ M := hM ▸ Nat.le_ceil _
  have M2 : ((M - 1 : ℕ) : ℝ) ≤ 1 / (2 * κ) := by
    rw [Nat.cast_pred M0, hM]
    linarith [Nat.ceil_lt_add_one k0.le]
  have b1 : 1 / 2 ≤ (1 - κ) ^ (M - 1) := by
    have e := one_add_mul_le_pow (show (-2 : ℝ) ≤ -κ by linarith) (M - 1)
    rw [← sub_eq_add_neg] at e
    refine le_trans ?_ e
    have := mul_le_mul_of_nonneg_right M2 κ0.le
    rw [show 1 / (2 * κ) * κ = 1 / 2 by field_simp] at this
    linarith
  have key := h.book_le h' hp w0 v00 δ0 hw hv hd hκ hY κ0 M0 (one_half_pos.trans_le b1)
  obtain ⟨l, hl⟩ : ∃ l, l = (Y.card : ℝ) * (κ * (1 - κ) ^ (M - 1)) := ⟨_, rfl⟩
  have Y0 : (0 : ℝ) < Y.card := Nat.cast_pos.2 hY.card_pos
  have l1 : (Y.card : ℝ) * (κ * (1 / 2)) ≤ l :=
    hl ▸ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b1 κ0.le) Y0.le
  have l0 : 0 < l := (by positivity : 0 < (Y.card : ℝ) * (κ * (1 / 2))).trans_le l1
  rw [← hl] at key
  have s0 : 0 < sureCount c ρ v₀ δ₀ := sureCount_pos v00 _
  have M0' : (0 : ℝ) < M := Nat.cast_pos.2 M0
  have e1 : (w * l) ^ χ * sureCount c ρ (v₀ * l) δ₀ =
      w ^ χ * sureCount c ρ v₀ δ₀ * l ^ (χ - c) := by
    rw [sureCount, sureCount, Real.mul_rpow w0.le l0.le, Real.mul_rpow v00.le l0.le,
      sub_eq_add_neg, Real.rpow_add l0]
    ring
  rw [e1] at key
  have key2 := Real.rpow_le_rpow (by positivity) key β0.le
  have e2 : ((M : ℝ) * (w ^ χ * sureCount c ρ v₀ δ₀ * l ^ (χ - c))) ^ β =
      (M : ℝ) ^ β * l * (sureCount c ρ v₀ δ₀ ^ β * w ^ (β * χ)) := by
    rw [Real.mul_rpow M0'.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) s0.le, ← Real.rpow_mul w0.le, ← Real.rpow_mul l0.le,
      mul_comm (χ - c) β, hβ, Real.rpow_one, mul_comm χ β]
    ring
  rw [e2] at key2
  have m1 : κ ^ (-β) * (1 / 2) ≤ (M : ℝ) ^ β := by
    refine le_trans ?_ (Real.rpow_le_rpow k0.le M1 β0.le)
    have : 1 / (2 * κ) = κ⁻¹ * (1 / 2) := by field_simp
    rw [this, Real.mul_rpow (inv_nonneg.2 κ0.le) one_half_pos.le, Real.inv_rpow κ0.le,
      ← Real.rpow_neg κ0.le]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg κ0.le _)
    calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2) ^ β := Real.rpow_le_rpow_of_exponent_ge one_half_pos one_half_lt_one.le β1
  have m2 : κ ^ (1 - β) = κ ^ (-β) * κ := by
    rw [sub_eq_add_neg, add_comm, Real.rpow_add κ0, Real.rpow_one]
  have m3 : (Y.card : ℝ) * κ ^ (1 - β) ≤ 4 * ((M : ℝ) ^ β * l) := by
    have := mul_le_mul m1 l1 (by positivity) (by positivity)
    rw [m2]
    linarith
  calc (Y.card : ℝ) * (κ ^ (1 - β) * (sureCount c ρ v₀ δ₀ ^ β * w ^ (β * χ)))
      = (Y.card : ℝ) * κ ^ (1 - β) * (sureCount c ρ v₀ δ₀ ^ β * w ^ (β * χ)) := by ring
    _ ≤ 4 * ((M : ℝ) ^ β * l) * (sureCount c ρ v₀ δ₀ ^ β * w ^ (β * χ)) :=
        mul_le_mul_of_nonneg_right m3 (by positivity)
    _ = 4 * ((M : ℝ) ^ β * l * (sureCount c ρ v₀ δ₀ ^ β * w ^ (β * χ))) := by ring
    _ ≤ 4 * (2 ^ X (timed q v d)) ^ β := mul_le_mul_of_nonneg_left key2 (by norm_num)

end GoalFree

end SafeAgents

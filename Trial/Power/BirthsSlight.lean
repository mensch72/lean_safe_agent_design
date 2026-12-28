import Trial.Power.BirthsEvery

/-!
# Arrhenius's theorem with slight differences only

Two of the five conditions in `arrhenius_every` (`Trial/Power/BirthsEvery.lean`) speak about small
steps. In Arrhenius's paper they are asked for slight differences of welfare only. Here a difference
counts as slight if it is at most `δ`, for any `δ > 0`.

* `SlightNonElitism`: one person at `x` together with enough persons at `z` is no better than all of
  them at `y`, if `x` is only slightly above `y`. **`SlightNonElitism.every`**: then the same holds
  for every `x > y > z`. One goes down from `x` to `y` in slight steps, and in each step more
  persons at `z` are lifted (`share_each`).
* `SlightNonExtreme`: a slight loss of one person can be outweighed by enough others.
  **`SlightNonExtreme.every`**: then every loss can.
* **`arrhenius_slight`**: so no reflexive and transitive way to compare groups has all five
  conditions, if these two are asked for slight differences only.

What this needs is that finitely many slight steps lead from each power to each other one. This is
so for real numbers. Arrhenius assumes it for levels of welfare.
-/

namespace SafeAgents

namespace Births

open Multiset (replicate)

variable {R : Multiset ℝ → Multiset ℝ → Prop} {b δ : ℝ}

/-- **Many share the gain of one, for slight steps** (non-elitism): let `x` be slightly above `y`,
and `z` below `y`. Then one person at `x` together with enough persons at `z` is no better than all
of them at `y`, whoever else lives.

* `δ`: the greatest difference that counts as slight
* `R`: `R m n` says that the group `n` is at least as good as the group `m`; a group is given by the
  powers of its members

The result is a condition on the comparison of groups. -/
def SlightNonElitism (δ : ℝ) (R : Multiset ℝ → Multiset ℝ → Prop) : Prop :=
  ∀ x y z : ℝ, 0 ≤ z → z < y → y < x → x ≤ y + δ → ∃ k : ℕ, ∀ m, Powers m →
    R (x ::ₘ (replicate k z + m)) (replicate (k + 1) y + m)

/-- **A slight loss of one person can be outweighed** (non-extreme priority): for `v < u` and a
slight loss `ε` there is a number `n` such that `n` persons who rise from `v` to `u` outweigh the
loss `ε` of one person, whoever else lives.

* `δ`: the greatest difference that counts as slight
* `R`: `R m n` says that the group `n` is at least as good as the group `m`; a group is given by the
  powers of its members

The result is a condition on the comparison of groups. -/
def SlightNonExtreme (δ : ℝ) (R : Multiset ℝ → Multiset ℝ → Prop) : Prop :=
  ∀ u v ε : ℝ, 0 ≤ v → v < u → 0 < ε → ε ≤ δ → ∃ n : ℕ, 0 < n ∧ ∀ x m, 0 ≤ x → Powers m →
    R ((x + ε) ::ₘ (replicate n v + m)) (x ::ₘ (replicate n u + m))

/-- If the gain of one person can be shared by enough others, the gains of several persons can be
shared, too, one after the other.

* `R`: `R m n` says that the group `n` is at least as good as the group `m`; a group is given by the
  powers of its members (implicit)
* `hR`: `R` is reflexive and transitive
* `x`, `y`, `z`, `hx`, `hy`, `hz`: three powers, not negative
* `k`, `h`: one person at `x` together with `k` persons at `z` is no better than `k + 1` persons at
  `y`
* `j`: how many persons at `x` there are
* `m`: the powers of everybody else

The result is an instance of the comparison. -/
theorem share_each (hR : Compares R) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) {k : ℕ}
    (h : ∀ m, Powers m → R (x ::ₘ (replicate k z + m)) (replicate (k + 1) y + m)) (j : ℕ) :
    ∀ m, Powers m →
      R (replicate j x + (replicate (j * k) z + m)) (replicate (j * (k + 1)) y + m) := by
  induction j with
  | zero =>
    intro m _
    have e : replicate 0 x + (replicate (0 * k) z + m) = replicate (0 * (k + 1)) y + m := by
      simp only [Nat.zero_mul, Multiset.replicate_zero, zero_add]
    exact e ▸ hR.refl _
  | succ j ih =>
    intro m hm
    have h1 := ih (x ::ₘ (replicate k z + m))
        (powers_cons hx (powers_add (powers_replicate _ hz) hm))
    have h2 := h (replicate (j * (k + 1)) y + m) (powers_add (powers_replicate _ hy) hm)
    have e1 : replicate (j + 1) x + (replicate ((j + 1) * k) z + m)
        = replicate j x + (replicate (j * k) z + x ::ₘ (replicate k z + m)) := by
      simp only [Nat.add_mul, one_mul, ← Multiset.singleton_add, Multiset.replicate_add,
        Multiset.replicate_one]
      abel
    have e2 : replicate (j * (k + 1)) y + x ::ₘ (replicate k z + m)
        = x ::ₘ (replicate k z + (replicate (j * (k + 1)) y + m)) := by
      simp only [← Multiset.singleton_add]
      abel
    have e3 : replicate (k + 1) y + (replicate (j * (k + 1)) y + m)
        = replicate ((j + 1) * (k + 1)) y + m := by
      rw [← add_assoc, ← Multiset.replicate_add]
      congr 2
      ring
    rw [e1, ← e3]
    exact hR.trans h1 (e2 ▸ h2)

/-- **Slight steps are enough**: who has non-elitism for slight differences has it for all.

* `R`: `R m n` says that the group `n` is at least as good as the group `m`; a group is given by the
  powers of its members (implicit)
* `δ`: the greatest difference that counts as slight (implicit)
* `hR`: `R` is reflexive and transitive
* `hδ`: it is positive
* `h`: the condition for slight differences

The result is the condition for all differences. -/
theorem SlightNonElitism.every (hR : Compares R) (hδ : 0 < δ) (h : SlightNonElitism δ R) :
    PersonNonElitism R := by
  intro x y z hz hzy hyx
  -- a chain of slight steps from `y` up to `x`
  obtain ⟨r, hr⟩ := exists_nat_gt ((x - y) / δ)
  have hr0 : (0 : ℝ) < r := (div_pos (sub_pos.2 hyx) hδ).trans hr
  obtain ⟨e, he⟩ : ∃ e, e = (x - y) / r := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ div_pos (sub_pos.2 hyx) hr0
  have heδ : e ≤ δ := by
    rw [he, div_le_iff₀ hr0]
    exact ((div_lt_iff₀ hδ).1 hr).le.trans (mul_comm _ _).le
  have hre : r * e = x - y := by rw [he]; field_simp
  have hy : 0 ≤ y := hz.trans hzy.le
  have step : ∀ i : ℕ, ∃ k : ℕ, ∀ m, Powers m →
      R ((y + (i + 1 : ℕ) * e) ::ₘ (replicate k z + m)) (replicate (k + 1) y + m) := by
    intro i
    induction i with
    | zero =>
      have e0 : y + ((0 : ℕ) + 1 : ℕ) * e = y + e := by push_cast; ring
      rw [e0]
      exact h (y + e) y z hz hzy (lt_add_of_pos_right y he0) (add_le_add_right heδ y)
    | succ i ih =>
      obtain ⟨k, hk⟩ := ih
      have hi : 0 ≤ (i + 1 : ℕ) * e := mul_nonneg (Nat.cast_nonneg _) he0.le
      obtain ⟨k', hk'⟩ := h (y + (i + 1 + 1 : ℕ) * e) (y + (i + 1 : ℕ) * e) z hz
        (hzy.trans_le (le_add_of_nonneg_right hi)) (by push_cast; linarith)
        (by push_cast; linarith)
      refine ⟨k' + (k' + 1) * k, fun m hm => ?_⟩
      have h1 := hk' (replicate ((k' + 1) * k) z + m) (powers_add (powers_replicate _ hz) hm)
      have h2 := share_each hR (add_nonneg hy hi) hy hz hk (k' + 1) m hm
      have e1 : replicate (k' + (k' + 1) * k) z + m
          = replicate k' z + (replicate ((k' + 1) * k) z + m) := by
        rw [Multiset.replicate_add, add_assoc]
      have e2 : k' + (k' + 1) * k + 1 = (k' + 1) * (k + 1) := by ring
      rw [e1, e2]
      exact hR.trans h1 h2
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 :=
    Nat.exists_eq_succ_of_ne_zero fun h0 => by rw [h0, Nat.cast_zero] at hr0; exact hr0.false
  obtain ⟨k, hk⟩ := step r'
  refine ⟨k, fun m hm => ?_⟩
  have := hk m hm
  rwa [hre, add_sub_cancel] at this

/-- **Slight losses are enough**: who has non-extreme priority for slight losses has it for all.

* `R`, `δ`, `hR`, `hδ`: as in `SlightNonElitism.every`
* `h`: the condition for slight differences

The result is the condition for all differences. -/
theorem SlightNonExtreme.every (hR : Compares R) (hδ : 0 < δ) (h : SlightNonExtreme δ R) :
    PersonNonExtreme R := by
  intro u v ε hv hvu hε
  obtain ⟨r, hr⟩ := exists_nat_gt (ε / δ)
  have hr0 : (0 : ℝ) < r := (div_pos hε hδ).trans hr
  obtain ⟨e, he⟩ : ∃ e, e = ε / r := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ div_pos hε hr0
  have heδ : e ≤ δ := by
    rw [he, div_le_iff₀ hr0]
    exact ((div_lt_iff₀ hδ).1 hr).le.trans (mul_comm _ _).le
  have hre : r * e = ε := by rw [he]; field_simp
  have hu : 0 ≤ u := hv.trans hvu.le
  obtain ⟨n, hn, hn'⟩ := h u v e hv hvu he0 heδ
  have step : ∀ (i : ℕ) (x : ℝ) (m : Multiset ℝ), 0 ≤ x → Powers m →
      R ((x + i * e) ::ₘ (replicate (i * n) v + m)) (x ::ₘ (replicate (i * n) u + m)) := by
    intro i
    induction i with
    | zero =>
      intro x m _ _
      have e0 : (x + (0 : ℕ) * e) ::ₘ (replicate (0 * n) v + m)
          = x ::ₘ (replicate (0 * n) u + m) := by
        simp only [Nat.cast_zero, zero_mul, add_zero, Multiset.replicate_zero]
      exact e0 ▸ hR.refl _
    | succ i ih =>
      intro x m hx hm
      have h1 := hn' (x + i * e) (replicate (i * n) v + m)
        (add_nonneg hx (mul_nonneg (Nat.cast_nonneg _) he0.le))
        (powers_add (powers_replicate _ hv) hm)
      have h2 := ih x (replicate n u + m) hx (powers_add (powers_replicate _ hu) hm)
      have e1 : (x + (i + 1 : ℕ) * e) ::ₘ (replicate ((i + 1) * n) v + m)
          = (x + i * e + e) ::ₘ (replicate n v + (replicate (i * n) v + m)) := by
        rw [Nat.add_mul, one_mul, Multiset.replicate_add]
        congr 1
        · push_cast; ring
        · abel
      have e2 : (x + i * e) ::ₘ (replicate n u + (replicate (i * n) v + m))
          = (x + i * e) ::ₘ (replicate (i * n) v + (replicate n u + m)) := by
        rw [add_left_comm]
      have e3 : x ::ₘ (replicate ((i + 1) * n) u + m)
          = x ::ₘ (replicate (i * n) u + (replicate n u + m)) := by
        rw [Nat.add_mul, one_mul, Multiset.replicate_add, add_assoc]
      rw [e1, e3]
      exact hR.trans h1 (e2 ▸ h2)
  refine ⟨r * n, Nat.mul_pos (Nat.cast_pos.1 hr0) hn, fun x m hx hm => ?_⟩
  have := step r x m hx hm
  rwa [hre] at this

/-- **Arrhenius's theorem with slight differences only**: no way to compare groups has all five
conditions, also if non-elitism and non-extreme priority are asked for slight differences only.

* `R`: `R m n` says that the group `n` is at least as good as the group `m`; a group is given by the
  powers of its members (implicit)
* `hR`: `R` is reflexive and transitive
* `b`: the power above which a life counts as good
* `δ`, `δ'`, `hδ`, `hδ'`: what counts as slight in the two conditions, two positive numbers

The result says that the five conditions exclude each other. -/
theorem arrhenius_slight (hR : Compares R) (b : ℝ) {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') :
    ¬ (PersonDominance R ∧ SlightNonElitism δ R ∧ SlightNonExtreme δ' R ∧ PersonNonSadism b R ∧
      PersonQuality b R) :=
  fun ⟨h1, h2, h3, h4, h5⟩ =>
    arrhenius_every hR b ⟨h1, h2.every hR hδ, h3.every hR hδ', h4, h5⟩

end Births

end SafeAgents

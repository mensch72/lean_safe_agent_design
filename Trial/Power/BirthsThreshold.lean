import Trial.Power.BirthsEvery
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Views with a threshold

Some views avoid the repugnant conclusion by a threshold `T`: enough persons who have at least `T`
outrank any number of persons who have less. The simplest one (`Threshold`) counts the persons above
the threshold first, and only if this number is the same in both groups it looks at the loss against
a critical power `c` (`personLoss`). Although it puts one thing before another, it is given by a
real number (`threshold_number`).

* **`threshold_holds`**: with a critical power `b > 0` and a threshold above it, this view meets
  dominance of equality, weak non-sadism and weak quality addition, and it has neither the repugnant
  conclusion above `b` nor the sadistic conclusion for `b`.
* **`threshold_fails`**: it does not meet no elitism, no extreme priority, and that a common gain
  changes no comparison.
* **`threshold_sacrifice`**: any number of persons below the threshold may lose any part of their
  power for one person who crosses it, and the view calls this better.
* **`threshold_price`**: this is no fault of the simplest version. If a reflexive and transitive way
  to compare groups says that beside every group some number of equals is at least as good as any
  number of persons below `T > b`, then it fails dominance of equality, no elitism, no extreme
  priority or weak non-sadism. (A critical level `c ≥ T` is of this kind, too. It fails weak
  non-sadism.)

The conditions are those of `Trial/Power/BirthsEvery.lean`, person by person.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Births

open Multiset (replicate)

variable {T ξ c b : ℝ}

/-- The number of persons who have at least the power `T`.

* `T`: the threshold
* `m`: the group

The result is a number. -/
noncomputable def upper (T : ℝ) (m : Multiset ℝ) : ℕ := m.countP fun x => T ≤ x

/-- The persons above the threshold in two groups together.

* `T`: the threshold
* `m`, `n`: the two groups

The result is an equation. -/
theorem upper_add (T : ℝ) (m n : Multiset ℝ) : upper T (m + n) = upper T m + upper T n :=
  Multiset.countP_add _ _ _

/-- One more person counts if they have at least `T`.

* `T`: the threshold
* `x`, `m`: the power of one more person, and the others

The result is an equation. -/
theorem upper_cons (T x : ℝ) (m : Multiset ℝ) : upper T (x ::ₘ m) =
    upper T m + if T ≤ x then 1 else 0 := Multiset.countP_cons _ _ _

/-- In the empty group nobody is above the threshold.

* `T`: the threshold

The result is an equation. -/
theorem upper_zero (T : ℝ) : upper T 0 = 0 := Multiset.countP_zero _

/-- Among equals either all or none are above the threshold.

* `T`: the threshold
* `x`, `n`: their power, and how many they are

The result is an equation. -/
theorem upper_replicate (T x : ℝ) (n : ℕ) :
    upper T (replicate n x) = if T ≤ x then n else 0 := by
  induction n with
  | zero => rw [Multiset.replicate_zero, upper_zero, ite_self]
  | succ n ih =>
    rw [Multiset.replicate_succ, upper_cons, ih]
    split_ifs <;> rfl

/-- If all have less than the threshold, nobody is above it.

* `T`: the threshold (implicit)
* `m`: the group (implicit)
* `h`: all have less than the threshold

The result is an equation. -/
theorem upper_eq_zero {m : Multiset ℝ} (h : ∀ x ∈ m, x < T) : upper T m = 0 :=
  Multiset.countP_eq_zero.2 fun x hx => not_le.2 (h x hx)

/-- Not more persons are above the threshold than there are.

* `T`: the threshold
* `m`: the group

The result is an inequality. -/
theorem upper_le_card (T : ℝ) (m : Multiset ℝ) : upper T m ≤ m.card :=
  Multiset.countP_le_card _ m

/-- **The loss of a group against the critical power `c`**: the sum of `2^(−ξ x) − 2^(−ξ c)` over
its persons. Without a threshold, less loss is better by the version with a critical level.

* `ξ`: the exponent of the metric over persons
* `c`: the critical power
* `m`: the group

The result is a number. -/
noncomputable def personLoss (ξ c : ℝ) (m : Multiset ℝ) : ℝ :=
  (m.map fun x => lowOf ξ x - lowOf ξ c).sum

/-- The losses of two groups add up.

* `ξ`: the exponent of the metric over persons
* `c`: the critical power
* `m`, `n`: the two groups

The result is an equation. -/
theorem personLoss_add (ξ c : ℝ) (m n : Multiset ℝ) :
    personLoss ξ c (m + n) = personLoss ξ c m + personLoss ξ c n := by
  rw [personLoss, Multiset.map_add, Multiset.sum_add, personLoss, personLoss]

/-- The loss of equally powerful persons.

* `ξ`: the exponent of the metric over persons
* `c`: the critical power
* `x`, `n`: their power, and how many they are

The result is an equation. -/
theorem personLoss_replicate (ξ c x : ℝ) (n : ℕ) :
    personLoss ξ c (replicate n x) = n * (lowOf ξ x - lowOf ξ c) := by
  rw [personLoss, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

/-- If nobody has more than the critical power, the loss is not negative.

* `ξ`, `hξ`: the exponent of the metric over persons
* `c`: the critical power (implicit)
* `m`: the group (implicit)
* `h`: nobody has more than the critical power

The result is an inequality. -/
theorem personLoss_nonneg (hξ : 0 < ξ) {m : Multiset ℝ} (h : ∀ x ∈ m, x ≤ c) :
    0 ≤ personLoss ξ c m := Multiset.sum_nonneg fun y hy => by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  exact sub_nonneg.2 ((lowOf_le_iff hξ).2 (h x hx))

/-- If nobody has less than the critical power, the loss is not positive.

* `ξ`, `c`, `hξ`, `m`: as in `personLoss_nonneg`
* `h`: nobody has less than the critical power

The result is an inequality. -/
theorem personLoss_nonpos (hξ : 0 < ξ) {m : Multiset ℝ} (h : ∀ x ∈ m, c ≤ x) :
    personLoss ξ c m ≤ 0 := by
  have : 0 ≤ (m.map fun x => lowOf ξ c - lowOf ξ x).sum := Multiset.sum_nonneg fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    exact sub_nonneg.2 ((lowOf_le_iff hξ).2 (h x hx))
  have e : (m.map fun x => lowOf ξ c - lowOf ξ x).sum = -personLoss ξ c m := by
    rw [personLoss, ← Multiset.sum_map_neg]
    exact congrArg _ (Multiset.map_congr rfl fun x _ => (neg_sub _ _).symm)
  linarith

/-- **A view with a threshold**: first the number of persons with at least the power `T` decides,
and only if it is the same in both groups, the loss against the critical power `c`.

* `T`: the threshold
* `ξ`: the exponent of the metric over persons
* `c`: the critical power
* `m`, `m'`: the two groups

The result is a proposition. -/
def Threshold (T ξ c : ℝ) (m m' : Multiset ℝ) : Prop :=
  upper T m < upper T m' ∨ upper T m = upper T m' ∧ personLoss ξ c m' ≤ personLoss ξ c m

/-- A view with a threshold is reflexive and transitive.

* `T`: the threshold
* `ξ`: the exponent of the metric over persons
* `c`: the critical power

The result says that it is a way to compare groups. -/
theorem threshold_compares (T ξ c : ℝ) : Compares (Threshold T ξ c) where
  refl m := Or.inr ⟨rfl, le_rfl⟩
  trans := by
    rintro m n o (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
    · exact Or.inl (h.trans k)
    · exact Or.inl (k ▸ h)
    · exact Or.inl (h ▸ k)
    · exact Or.inr ⟨h.trans k, k'.trans h'⟩

/-- A view with a threshold compares any two groups.

* `T`, `ξ`, `c`, `m`, `m'`: as in `Threshold`

The result says that one of two groups is at least as good as the other. -/
theorem threshold_total (T ξ c : ℝ) (m m' : Multiset ℝ) :
    Threshold T ξ c m m' ∨ Threshold T ξ c m' m := by
  rcases lt_trichotomy (upper T m) (upper T m') with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total (personLoss ξ c m') (personLoss ξ c m) with h' | h'
    · exact Or.inl (Or.inr ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
  · exact Or.inr (Or.inl h)

/-- **A view with a threshold is given by a number**: the number of persons above the threshold,
plus a number between 0 and 1 that is the smaller, the larger the loss is.

* `T`: the threshold
* `ξ`: the exponent of the metric over persons
* `c`: the critical power
* `m`, `m'`: the two groups

The result is an equivalence. -/
theorem threshold_number (T ξ c : ℝ) (m m' : Multiset ℝ) : Threshold T ξ c m m' ↔
    (upper T m : ℝ) + Real.sigmoid (-personLoss ξ c m)
      ≤ upper T m' + Real.sigmoid (-personLoss ξ c m') := by
  have h0 := fun m => Real.sigmoid_pos (-personLoss ξ c m)
  have h1 := fun m => Real.sigmoid_lt_one (-personLoss ξ c m)
  constructor
  · rintro (h | ⟨h, h'⟩)
    · have : (upper T m : ℝ) + 1 ≤ upper T m' := by exact_mod_cast h
      linarith [h0 m', h1 m]
    · rw [h]
      exact add_le_add_right (Real.sigmoid_le (neg_le_neg h')) _
  · intro h
    rcases lt_trichotomy (upper T m) (upper T m') with k | k | k
    · exact Or.inl k
    · rw [k] at h
      exact Or.inr ⟨k, neg_le_neg_iff.1 (Real.sigmoid_le_iff.1 (le_of_add_le_add_left h))⟩
    · have : (upper T m' : ℝ) + 1 ≤ upper T m := by exact_mod_cast k
      exact absurd h (not_le.2 (by linarith [h0 m, h1 m']))

/-- A view with a threshold meets dominance of equality.

* `ξ`, `hξ`: the exponent of the metric over persons
* `T`: the threshold
* `c`: the critical power

The result is the condition. -/
theorem threshold_dominance (T c : ℝ) (hξ : 0 < ξ) : PersonDominance (Threshold T ξ c) := by
  rintro m x hm - h (k | ⟨k, k'⟩)
  · rw [upper_replicate] at k
    split_ifs at k with hx
    · exact absurd (upper_le_card T m) (not_le.2 k)
    · rw [upper_eq_zero fun y hy => (h y hy).trans (not_le.1 hx)] at k
      exact lt_irrefl _ k
  · rw [personLoss_replicate] at k'
    have : (m.card : ℝ) * (lowOf ξ x - lowOf ξ c) < personLoss ξ c m := by
      have e : (m.card : ℝ) * (lowOf ξ x - lowOf ξ c)
          = (m.map fun _ => lowOf ξ x - lowOf ξ c).sum := by
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
      rw [e, personLoss]
      exact Multiset.sum_lt_sum_of_nonempty hm fun y hy =>
        sub_lt_sub_right ((lowOf_lt_iff hξ).2 (h y hy)) _
    exact absurd k' (not_le.2 this)

/-- **Any number of persons may lose any part of their power for one person who crosses the
threshold**, and the view with a threshold calls this better.

* `T`: the threshold (implicit)
* `ξ`: the exponent of the metric over persons
* `c`: the critical power
* `x`, `x'`, `hx`, `hx'`: the power of the one person before and after, below and above the
  threshold
* `y`, `z`, `hy`: the powers of the others before and after; the first is below the threshold
* `N`: how many others there are
* `m`: those who are the same in both groups

The result says that the second group is at least as good as the first, and the first not at least
as good as the second. -/
theorem threshold_sacrifice (ξ c : ℝ) {x x' y z : ℝ} (hx : x < T) (hx' : T ≤ x') (hy : y < T)
    (N : ℕ) (m : Multiset ℝ) : Threshold T ξ c (x ::ₘ (replicate N y + m))
      (x' ::ₘ (replicate N z + m)) ∧ ¬ Threshold T ξ c (x' ::ₘ (replicate N z + m))
        (x ::ₘ (replicate N y + m)) := by
  have h : upper T (x ::ₘ (replicate N y + m)) < upper T (x' ::ₘ (replicate N z + m)) := by
    rw [upper_cons, upper_cons, upper_add, upper_add, upper_replicate, upper_replicate,
      ite_eq_right (not_le.2 hx), ite_eq_left hx', ite_eq_right (not_le.2 hy)]
    omega
  exact ⟨Or.inl h, fun k => k.elim (fun k => lt_asymm h k) fun k => h.ne' k.1⟩

/-- **No sadistic conclusion for `b`**, person by person: to add persons who all have more than `b`
is at least as good as to add persons who all have less.

* `b`: the power up to which a power is called small
* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m`

The result is a proposition. -/
def PersonNoSadistic (b : ℝ) (R : Multiset ℝ → Multiset ℝ → Prop) : Prop :=
  ∀ m a d : Multiset ℝ, Powers m → Powers a → Powers d → (∀ x ∈ a, x < b) → (∀ x ∈ d, b < x) →
    R (m + a) (m + d)

/-- **A common gain changes no comparison** of two groups of the same number of persons.

* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m`

The result is a proposition. -/
def PersonShift (R : Multiset ℝ → Multiset ℝ → Prop) : Prop :=
  ∀ (t : ℝ) (m m' : Multiset ℝ), 0 ≤ t → Powers m → Powers m' → m.card = m'.card →
    (R (m.map (· + t)) (m'.map (· + t)) ↔ R m m')

/-- **What a view with a threshold keeps**, for the critical power `b > 0` and a threshold above it:
dominance of equality, weak non-sadism, weak quality addition, no repugnant conclusion above `b`,
and no sadistic conclusion for `b`.

* `T`: the threshold (implicit)
* `ξ`, `hξ`: the exponent of the metric over persons
* `b`, `hb`: the critical power, positive
* `hT`: the threshold is above it

The result is the five conditions. -/
theorem threshold_holds (hξ : 0 < ξ) (hb : 0 < b) (hT : b < T) :
    PersonDominance (Threshold T ξ b) ∧ PersonNonSadism b (Threshold T ξ b) ∧
      PersonQuality b (Threshold T ξ b) ∧ PersonNoRepugnant b (Threshold T ξ b) ∧
        PersonNoSadistic b (Threshold T ξ b) := by
  have hT0 : 0 < T := hb.trans hT
  have key : ∀ m a d : Multiset ℝ, (∀ x ∈ a, x < b) → (∀ x ∈ d, b < x) →
      Threshold T ξ b (m + a) (m + d) := fun m a d ha hd => by
    rcases Nat.eq_zero_or_pos (upper T d) with h | h
    · refine Or.inr ⟨?_, ?_⟩
      · rw [upper_add, upper_add, h, upper_eq_zero fun x hx => (ha x hx).trans hT]
      · rw [personLoss_add, personLoss_add]
        exact add_le_add_right ((personLoss_nonpos hξ fun x hx => (hd x hx).le).trans
          (personLoss_nonneg hξ fun x hx => (ha x hx).le)) _
    · refine Or.inl ?_
      rw [upper_add, upper_add, upper_eq_zero fun x hx => (ha x hx).trans hT]
      omega
  obtain ⟨y, hy, hy'⟩ := exists_between hT
  refine ⟨threshold_dominance T b hξ, ⟨1, 0, one_pos, le_rfl, hb, fun k y m hy _ => ?_⟩,
    fun m _ => ⟨1, T, 1, 0, y, hT0.le, le_rfl, hb, hy, fun k x _ hx => Or.inl ?_⟩, fun h => ?_,
    fun m a d _ _ _ ha hd => key m a d ha hd⟩
  · rw [add_comm, add_comm (replicate k y)]
    exact key m _ _ (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact hb)
      fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact hy
  · rw [upper_add, upper_add, upper_add, upper_replicate, upper_replicate, upper_replicate,
      ite_eq_right (not_le.2 (hx.trans_lt hy')), ite_eq_right (not_le.2 hT0),
      ite_eq_left le_rfl]
    omega
  · obtain ⟨k, -, hk⟩ := h 1 T y one_pos hT0.le hy
    refine hk (Or.inl ?_)
    rw [upper_replicate, upper_replicate, ite_eq_right (not_le.2 hy'), ite_eq_left le_rfl]
    exact one_pos

/-- **What a view with a threshold gives up**, whatever its critical power is: no elitism, no
extreme priority, and that a common gain changes no comparison.

* `T`: the threshold (implicit)
* `ξ`: the exponent of the metric over persons
* `c`: the critical power
* `hT`: the threshold is positive

The result is that the three conditions fail. -/
theorem threshold_fails (ξ c : ℝ) (hT : 0 < T) : ¬ PersonNonElitism (Threshold T ξ c) ∧
    ¬ PersonNonExtreme (Threshold T ξ c) ∧ ¬ PersonShift (Threshold T ξ c) := by
  obtain ⟨y, hy, hy'⟩ := exists_between hT
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ := h T y 0 le_rfl hy hy'
    have h1 := hk 0 fun _ h => absurd h (Multiset.notMem_zero _)
    refine (threshold_sacrifice (z := 0) ξ c hy' le_rfl hy' k 0).2 ?_
    rwa [Multiset.replicate_succ, Multiset.cons_add] at h1
  · obtain ⟨n, -, hn⟩ := h y 0 (T - y) le_rfl hy (sub_pos.2 hy')
    have h1 := hn y 0 hy.le fun _ h => absurd h (Multiset.notMem_zero _)
    rw [add_sub_cancel] at h1
    exact (threshold_sacrifice ξ c hy' le_rfl hy' n 0).2 h1
  · have h1 := h (T / 2) {T / 2, T / 2} {T, 0} (half_pos hT).le
      (fun x hx => by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton,
          or_self] at hx
        rw [hx]
        exact (half_pos hT).le)
      (fun x hx => by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hT.le
        · exact le_rfl) rfl
    have h2 : Threshold T ξ c {T / 2, T / 2} {T, 0} := by
      refine Or.inl ?_
      simp only [Multiset.insert_eq_cons, ← Multiset.replicate_one, upper_cons, upper_replicate]
      rw [ite_eq_right (not_le.2 (half_lt_self hT)), ite_eq_right (not_le.2 hT),
        ite_eq_left le_rfl]
      exact one_pos
    have h3 := h1.2 h2
    have h4 : upper T (({T, 0} : Multiset ℝ).map (· + T / 2))
        < upper T (({T / 2, T / 2} : Multiset ℝ).map (· + T / 2)) := by
      have a1 : ¬ T ≤ 0 + T / 2 := not_le.2 (by linarith)
      have a2 : T ≤ T / 2 + T / 2 := (add_halves T).ge
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      rw [upper_cons, upper_cons, ← Multiset.replicate_one, ← Multiset.replicate_one,
        upper_replicate, upper_replicate, ite_eq_right a1, ite_eq_left a2]
      split_ifs <;> omega
    exact h3.elim (fun k => lt_asymm h4 k) fun k => h4.ne' k.1

/-- **Every view with a threshold pays**: if a reflexive and transitive comparison says that beside
every group some number of equals is at least as good as any number of persons who have less than
`T > b`, then it fails dominance of equality, no elitism, no extreme priority or weak non-sadism.

* `T`: the threshold (implicit)
* `b`, `hb`: the power up to which a power is called small, positive
* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m` (implicit)
* `hR`: it is reflexive and transitive
* `hT`: the threshold is above it
* `h`: beside every group some number of equals is at least as good as any number of persons below
  the threshold

The result says that the four conditions do not hold together. -/
theorem threshold_price {R : Multiset ℝ → Multiset ℝ → Prop} (hR : Compares R) (hb : 0 < b)
    (hT : b < T) (h : ∀ m, Powers m → ∃ (n : ℕ) (x : ℝ), 0 ≤ x ∧ ∀ Q : Multiset ℝ, Powers Q →
      (∀ q ∈ Q, q < T) → R (Q + m) (replicate n x + m)) :
    ¬ (PersonDominance R ∧ PersonNonElitism R ∧ PersonNonExtreme R ∧ PersonNonSadism b R) := by
  rintro ⟨h1, h2, h3, h4⟩
  refine arrhenius_every hR b ⟨h1, h2, h3, h4, fun m hm => ?_⟩
  obtain ⟨n, x, hx, h⟩ := h m hm
  obtain ⟨y, hy, hy'⟩ := exists_between hT
  refine ⟨n, x, 0, 0, y, hx, le_rfl, hb, hy, fun k z hz hz' => ?_⟩
  rw [Multiset.replicate_zero, zero_add]
  exact h _ (powers_replicate _ (hb.le.trans hz.le)) fun q hq => by
    rw [Multiset.eq_of_mem_replicate hq]
    exact hz'.trans_lt hy'

end Births

end SafeAgents

import Trial.Power.BirthsRange

/-!
# The conflicts for every way to compare groups, numbers or not

`Trial/Power/BirthsConflicts.lean` proves the conflicts of population ethics for rankings by a
number that meet the axioms on groups of equal number. Here a group is given person by person, as
the multiset of the powers of its members, and the groups are compared by any relation `R` that is
reflexive and transitive (`Compares`; `R m m'` says that `m'` is at least as good as `m`). It need
not come from numbers, and some groups may be impossible to compare.

* **`arrhenius_every`** (after Arrhenius 2000, 2011): no such relation meets the five conditions
  `PersonDominance`, `PersonNonElitism`, `PersonNonExtreme`, `PersonNonSadism` and `PersonQuality`.
  They are asked for all differences of power. Arrhenius asks some of them for slight differences
  only, and assumes that finitely many slight steps lead from each level to each other one.
* **`neighbours_outrank`**: let the relation be complete, and let the power `x` outrank a smaller
  power `x'`: some number of persons with `x` is at least as good as any larger number with `x'`
  (`PersonOutranks`). Then for every `ε > 0` there are two powers between them, not more than `ε`
  apart, of which the higher one outranks the lower one.
* **`PersonNoRepugnant.neighbours_outrank`**: so a complete relation with dominance of equality that
  avoids the repugnant conclusion above `b` has two such neighbours above `b`, however close
  together one asks them to be. This can have two reasons. Either more persons with the lower power
  are no gain, as under a critical level above it. Or they are a gain, but no number of them makes
  up for the small difference: a jump, as under a threshold (`Trial/Power/BirthsThreshold.lean`).

*Reason for the first.* Take the group `X` of weak non-sadism (some persons with a power `a < b`)
and the groups that weak quality addition names for `X`: some persons with a high power `x`, and
some with a power `a' < b` who may be joined by any number of persons just above `b`. No elitism
lets the persons with `x` come down to a power near `b` if enough others rise a little
(`PersonNonElitism.level_out`), and no extreme priority lets the persons with `a` and `a'` stay low
if enough others rise (`PersonNonExtreme.lose_all`). So the two groups can be led to groups of equal
number, where dominance decides, and it decides against the first two conditions.

*Reason for the second.* Divide the way from `x'` to `x` into steps of at most `ε`. If no step had
the property, then enough persons with the lower power of each step would be better than any given
number with the higher one, and these comparisons could be put one after the other.

A view with a jump can escape Arrhenius's theorem by denying his assumption on slight steps. Here
powers are real numbers and the conditions are asked for all differences, so this way out is not
open.

The same if two of the conditions are asked for slight differences only:
`Trial/Power/BirthsSlight.lean`.
-/

namespace SafeAgents

namespace Births

open Multiset (replicate)

/-- **No power is negative**, for a group given person by person, as the multiset of the powers.

* `m`: the powers of the persons

The result is a proposition. -/
def Powers (m : Multiset ℝ) : Prop := ∀ x ∈ m, 0 ≤ x

/-- Two groups without negative powers, together.

* `m`, `n`: the two groups (implicit)
* `hm`, `hn`: no power in them is negative

The result says that no power of this group is negative. -/
theorem powers_add {m n : Multiset ℝ} (hm : Powers m) (hn : Powers n) : Powers (m + n) :=
  fun x hx => (Multiset.mem_add.1 hx).elim (hm x) (hn x)

/-- One more person whose power is not negative.

* `x`, `hx`: the power of one more person, not negative
* `m`, `hm`: the others, without negative powers

The result says that no power of this group is negative. -/
theorem powers_cons {x : ℝ} {m : Multiset ℝ} (hx : 0 ≤ x) (hm : Powers m) : Powers (x ::ₘ m) :=
  fun y hy => (Multiset.mem_cons.1 hy).elim (fun e => e ▸ hx) (hm y)

/-- Equally powerful persons whose power is not negative.

* `x`, `hx`: their power, not negative
* `n`: how many persons there are

The result says that no power of this group is negative. -/
theorem powers_replicate {x : ℝ} (n : ℕ) (hx : 0 ≤ x) : Powers (replicate n x) :=
  fun _ hy => (Multiset.eq_of_mem_replicate hy) ▸ hx

/-- **A way to compare groups**: `R m m'` says that the group `m'` is at least as good as the group
`m`. The relation is reflexive and transitive. It need not come from numbers, and it need not be
complete.

* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m`

The result is a structure of propositions. -/
structure Compares (R : Multiset ℝ → Multiset ℝ → Prop) : Prop where
  /-- a group is at least as good as itself -/
  refl : ∀ m, R m m
  /-- what is at least as good as something at least as good is at least as good -/
  trans : ∀ {m n o}, R m n → R n o → R m o

variable {R : Multiset ℝ → Multiset ℝ → Prop} {b : ℝ}

/-- **Dominance of equality**, person by person (Arrhenius 2011): a group in which everybody has
less than `x` is not at least as good as equally many persons who all have `x`.

* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m`

The result is a proposition. -/
def PersonDominance (R : Multiset ℝ → Multiset ℝ → Prop) : Prop :=
  ∀ (m : Multiset ℝ) (x : ℝ), m ≠ 0 → Powers m → (∀ y ∈ m, y < x) → ¬ R (replicate m.card x) m

/-- **No elitism**, person by person (after Arrhenius 2011): to lower one person from `x` to a
smaller `y` is no loss if enough persons rise from `z` to `y` by it.

* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m`

The result is a proposition. -/
def PersonNonElitism (R : Multiset ℝ → Multiset ℝ → Prop) : Prop :=
  ∀ x y z : ℝ, 0 ≤ z → z < y → y < x → ∃ k : ℕ, ∀ m, Powers m →
    R (x ::ₘ (replicate k z + m)) (replicate (k + 1) y + m)

/-- **No extreme priority**, person by person (after Arrhenius 2011): to lift enough persons from
`v` to `u` makes up for a loss of `ε` by one person, however much power this person has.

* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m`

The result is a proposition. -/
def PersonNonExtreme (R : Multiset ℝ → Multiset ℝ → Prop) : Prop :=
  ∀ u v ε : ℝ, 0 ≤ v → v < u → 0 < ε → ∃ n : ℕ, 0 < n ∧ ∀ x m, 0 ≤ x → Powers m →
    R ((x + ε) ::ₘ (replicate n v + m)) (x ::ₘ (replicate n u + m))

/-- **Weak non-sadism**, person by person (Arrhenius 2011): there are a number of persons and a
power below `b` such that to add any number of persons with any power above `b` is always at least
as good as to add these.

* `b`: the power up to which a power is called small
* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m`

The result is a proposition. -/
def PersonNonSadism (b : ℝ) (R : Multiset ℝ → Multiset ℝ → Prop) : Prop :=
  ∃ (n : ℕ) (a : ℝ), 0 < n ∧ 0 ≤ a ∧ a < b ∧ ∀ (k : ℕ) (y : ℝ) (m : Multiset ℝ), b < y →
    Powers m → R (replicate n a + m) (replicate k y + m)

/-- **Weak quality addition**, person by person (Arrhenius 2011): for every group there are `n`
persons with a power `x`, `j` persons with a power below `b`, and a power `y₀` above `b`, such that
to add the `n` persons is at least as good as to add the `j` persons together with any number of
persons with any power above `b` and up to `y₀`.

* `b`: the power up to which a power is called small
* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m`

The result is a proposition. -/
def PersonQuality (b : ℝ) (R : Multiset ℝ → Multiset ℝ → Prop) : Prop :=
  ∀ m, Powers m → ∃ (n : ℕ) (x : ℝ) (j : ℕ) (a y₀ : ℝ), 0 ≤ x ∧ 0 ≤ a ∧ a < b ∧ b < y₀ ∧
    ∀ (k : ℕ) (y : ℝ), b < y → y ≤ y₀ →
      R (replicate k y + (replicate j a + m)) (replicate n x + m)

/-- **One person may fall if enough others rise**: with no extreme priority, `k` persons with `u`
and one person with `q < v` are at least as good as `k + 1` persons with `v < u`, beside any others,
for some `k ≥ r`.

* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m` (implicit)
* `hR`: it is reflexive and transitive
* `h`: the relation meets no extreme priority
* `u`, `v`, `hvu`: the higher and the lower of the two powers
* `q`, `hq`, `hqv`: the power of the one person: below `v`, not negative
* `r`, `hr`: a positive number that the number of the others shall reach

The result is a number `k ≥ r` of others that suffices beside every group. -/
theorem PersonNonExtreme.lose_one (hR : Compares R) (h : PersonNonExtreme R) {u v q : ℝ}
    (hq : 0 ≤ q) (hqv : q < v) (hvu : v < u) {r : ℕ} (hr : 0 < r) :
    ∃ k, r ≤ k ∧ ∀ m, Powers m →
      R (replicate (k + 1) v + m) (q ::ₘ (replicate k u + m)) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hv : 0 ≤ v := hq.trans hqv.le
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (v - q) / r := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ div_pos (sub_pos.2 hqv) hr'
  have hrδ : r * δ = v - q := by rw [hδ]; field_simp
  obtain ⟨n, hn, h⟩ := h u v δ hv hvu hδ0
  have step : ∀ i : ℕ, i ≤ r → ∀ m, Powers m →
      R (replicate (i * n + 1) v + m) ((v - i * δ) ::ₘ (replicate (i * n) u + m)) := by
    intro i
    induction i with
    | zero =>
      intro _ m _
      have e : replicate (0 * n + 1) v + m = (v - (0 : ℕ) * δ) ::ₘ (replicate (0 * n) u + m) := by
        rw [Nat.zero_mul, zero_add, Multiset.replicate_one, Multiset.replicate_zero, zero_add,
          Nat.cast_zero, zero_mul, sub_zero, Multiset.singleton_add]
      exact e ▸ hR.refl _
    | succ i ih =>
      intro hi m hm
      have hx : 0 ≤ v - (i + 1 : ℕ) * δ := by
        have : ((i + 1 : ℕ) : ℝ) * δ ≤ r * δ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) hδ0.le
        linarith
      have h1 := ih (by omega) (replicate n v + m) (powers_add (powers_replicate n hv) hm)
      have h2 := h (v - (i + 1 : ℕ) * δ) (replicate (i * n) u + m) hx
        (powers_add (powers_replicate _ (hv.trans hvu.le)) hm)
      have e1 : replicate ((i + 1) * n + 1) v + m
          = replicate (i * n + 1) v + (replicate n v + m) := by
        rw [← add_assoc, ← Multiset.replicate_add]
        congr 2
        ring
      have e2 : (v - i * δ) ::ₘ (replicate (i * n) u + (replicate n v + m))
          = (v - (i + 1 : ℕ) * δ + δ) ::ₘ (replicate n v + (replicate (i * n) u + m)) := by
        rw [add_left_comm]
        congr 1
        push_cast
        ring
      have e3 : (v - (i + 1 : ℕ) * δ) ::ₘ (replicate n u + (replicate (i * n) u + m))
          = (v - (i + 1 : ℕ) * δ) ::ₘ (replicate ((i + 1) * n) u + m) := by
        rw [← add_assoc, ← Multiset.replicate_add]
        congr 3
        ring
      rw [e1, ← e3]
      exact hR.trans h1 (e2 ▸ h2)
  refine ⟨r * n, Nat.le_mul_of_pos_right r hn, fun m hm => ?_⟩
  have h1 := step r le_rfl m hm
  rwa [hrδ, sub_sub_cancel] at h1

/-- **A whole group may fall if enough others rise**: the step of `lose_one`, once for each person
of the group `Q`.

* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m` (implicit)
* `hR`: it is reflexive and transitive
* `h`: the relation meets no extreme priority
* `u`, `v`, `hv`, `hvu`: the higher and the lower of the two powers, neither negative
* `B`: a number that the number of the others shall reach
* `Q`: the powers of the persons who may fall

The result is a number `k` of others that suffices beside every group; it is at least `B` if
somebody falls. -/
theorem PersonNonExtreme.lose_all (hR : Compares R) (h : PersonNonExtreme R) {u v : ℝ}
    (hv : 0 ≤ v) (hvu : v < u) (B : ℕ) (Q : Multiset ℝ) : (∀ q ∈ Q, 0 ≤ q ∧ q < v) →
    ∃ k, (Q ≠ 0 → B ≤ k) ∧ ∀ m, Powers m →
      R (replicate (k + Q.card) v + m) (replicate k u + (Q + m)) := by
  induction Q using Multiset.induction_on with
  | empty =>
    intro _
    refine ⟨0, fun h => absurd rfl h, fun m _ => ?_⟩
    have e : replicate (0 + Multiset.card (0 : Multiset ℝ)) v + m
        = replicate 0 u + ((0 : Multiset ℝ) + m) := by
      simp only [Multiset.card_zero, add_zero, Multiset.replicate_zero, zero_add]
    exact e ▸ hR.refl _
  | cons q Q ih =>
    intro hQ
    obtain ⟨k', -, h'⟩ := ih fun x hx => hQ x (Multiset.mem_cons_of_mem hx)
    obtain ⟨hq, hqv⟩ := hQ q (Multiset.mem_cons_self q Q)
    obtain ⟨k₁, hk₁, h₁⟩ := h.lose_one hR hq hqv hvu (Nat.succ_pos B)
    refine ⟨k₁ + k', fun _ => by omega, fun m hm => ?_⟩
    have s1 := h₁ (replicate (k' + Q.card) v + m) (powers_add (powers_replicate _ hv) hm)
    have s2 := h' (q ::ₘ (replicate k₁ u + m))
      (powers_cons hq (powers_add (powers_replicate _ (hv.trans hvu.le)) hm))
    have e1 : replicate (k₁ + k' + Multiset.card (q ::ₘ Q)) v + m
        = replicate (k₁ + 1) v + (replicate (k' + Q.card) v + m) := by
      rw [Multiset.card_cons]
      simp only [Multiset.replicate_add]
      abel
    have e2 : q ::ₘ (replicate k₁ u + (replicate (k' + Q.card) v + m))
        = replicate (k' + Q.card) v + q ::ₘ (replicate k₁ u + m) := by
      simp only [← Multiset.singleton_add]
      abel
    have e3 : replicate k' u + (Q + q ::ₘ (replicate k₁ u + m))
        = replicate (k₁ + k') u + (q ::ₘ Q + m) := by
      simp only [← Multiset.singleton_add, Multiset.replicate_add]
      abel
    rw [e1, ← e3]
    exact hR.trans s1 (e2 ▸ s2)

/-- **Enough persons with a low power take in any group**: with no elitism, `k` persons with the
power `y` and the group `M` can be replaced, without a loss, by equally many persons who all have
less than `y' > y`.

* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m` (implicit)
* `hR`: it is reflexive and transitive
* `h`: the relation meets no elitism
* `y`, `y'`, `hy`, `hyy`: the low power, not negative, and a power above it
* `M`: the group that is taken in

The result is a number `K` from which on `k` suffices, and the group that comes out. -/
theorem PersonNonElitism.level_out (hR : Compares R) (h : PersonNonElitism R) {y y' : ℝ}
    (hy : 0 ≤ y) (hyy : y < y') (M : Multiset ℝ) : Powers M → ∃ K, ∀ k, K ≤ k → ∀ m, Powers m →
      ∃ S, Multiset.card S = k + M.card ∧ (∀ s ∈ S, 0 ≤ s ∧ s < y') ∧
        R (replicate k y + (M + m)) (S + m) := by
  induction M using Multiset.induction_on with
  | empty =>
    intro _
    refine ⟨0, fun k _ m _ => ⟨replicate k y, ?_, fun s hs => ?_, ?_⟩⟩
    · rw [Multiset.card_replicate, Multiset.card_zero, add_zero]
    · rw [Multiset.eq_of_mem_replicate hs]
      exact ⟨hy, hyy⟩
    · rw [zero_add]
      exact hR.refl _
  | cons x M ih =>
    intro hM
    obtain ⟨K, hK⟩ := ih fun z hz => hM z (Multiset.mem_cons_of_mem hz)
    have hx := hM x (Multiset.mem_cons_self x M)
    rcases lt_or_ge x y' with hx' | hx'
    · refine ⟨K, fun k hk m hm => ?_⟩
      obtain ⟨S, hS, hS', h1⟩ := hK k hk (x ::ₘ m) (powers_cons hx hm)
      refine ⟨x ::ₘ S, ?_, fun s hs => ?_, ?_⟩
      · rw [Multiset.card_cons, hS, Multiset.card_cons]
        omega
      · rcases Multiset.mem_cons.1 hs with rfl | hs
        · exact ⟨hx, hx'⟩
        · exact hS' s hs
      · have e1 : replicate k y + (x ::ₘ M + m) = replicate k y + (M + x ::ₘ m) := by
          simp only [← Multiset.singleton_add]
          abel
        have e2 : x ::ₘ S + m = S + x ::ₘ m := by
          simp only [← Multiset.singleton_add]
          abel
        rw [e1, e2]
        exact h1
    · obtain ⟨z, hz, hz'⟩ := exists_between hyy
      obtain ⟨k₀, hk₀⟩ := h x z y hy hz (hz'.trans_le hx')
      refine ⟨K + k₀, fun k hk m hm => ?_⟩
      obtain ⟨S, hS, hS', h1⟩ := hK (k - k₀) (by omega) (x ::ₘ (replicate k₀ y + m))
        (powers_cons hx (powers_add (powers_replicate _ hy) hm))
      have h2 := hk₀ (S + m) (powers_add (fun s hs => (hS' s hs).1) hm)
      refine ⟨replicate (k₀ + 1) z + S, ?_, fun s hs => ?_, ?_⟩
      · rw [Multiset.card_add, hS, Multiset.card_replicate, Multiset.card_cons]
        omega
      · rcases Multiset.mem_add.1 hs with hs | hs
        · rw [Multiset.eq_of_mem_replicate hs]
          exact ⟨hy.trans hz.le, hz'⟩
        · exact hS' s hs
      · have e1 : replicate k y + (x ::ₘ M + m)
            = replicate (k - k₀) y + (M + x ::ₘ (replicate k₀ y + m)) := by
          conv_lhs => rw [show k = (k - k₀) + k₀ by omega, Multiset.replicate_add]
          simp only [← Multiset.singleton_add]
          abel
        have e2 : S + x ::ₘ (replicate k₀ y + m) = x ::ₘ (replicate k₀ y + (S + m)) := by
          simp only [← Multiset.singleton_add]
          abel
        rw [e1, add_assoc]
        exact hR.trans h1 (e2 ▸ h2)

/-- **Arrhenius's impossibility theorem for every way to compare groups**, person by person: no
reflexive and transitive relation meets dominance of equality, no elitism, no extreme priority, weak
non-sadism and weak quality addition. The relation need not be complete, and it need not come from
numbers.

* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m` (implicit)
* `hR`: it is reflexive and transitive
* `b`: the power up to which a power is called small

The result says that the five conditions do not hold together. -/
theorem arrhenius_every (hR : Compares R) (b : ℝ) :
    ¬ (PersonDominance R ∧ PersonNonElitism R ∧ PersonNonExtreme R ∧ PersonNonSadism b R ∧
      PersonQuality b R) := by
  rintro ⟨hD, hE, hN, ⟨n₀, a, hn₀, ha, hab, hS⟩, hQ⟩
  have hb : 0 ≤ b := ha.trans hab.le
  -- `n₀` persons fall from `b` to `a`, enough others rise from `b` to `b + 1`
  obtain ⟨k₀, -, h1⟩ := hN.lose_all hR hb (lt_add_one b) 0 (replicate n₀ a) fun q hq => by
    rw [Multiset.eq_of_mem_replicate hq]
    exact ⟨ha, hab⟩
  rw [Multiset.card_replicate] at h1
  obtain ⟨n, x, j, a', y₀, hx, ha', hab', hy₀, h2⟩ := hQ (replicate (k₀ + n₀) b)
    (powers_replicate _ hb)
  obtain ⟨y, hy, hyy⟩ := exists_between hy₀
  obtain ⟨z, hz, hzy⟩ := exists_between hy
  have hz0 : 0 ≤ z := hb.trans hz.le
  -- many at `z` and the few high ones are level below `y`
  obtain ⟨K, hK⟩ := hE.level_out hR hz0 hzy (replicate n x + replicate k₀ (b + 1))
    (powers_add (powers_replicate _ hx) (powers_replicate _ (by linarith)))
  -- many at `y` give way for the target
  obtain ⟨k, hk, h3⟩ := hN.lose_all hR (hz0.trans hzy.le) hyy (K + n)
    (replicate j a' + replicate (k₀ + n₀) b) fun q hq => by
      rcases Multiset.mem_add.1 hq with hq | hq
      · rw [Multiset.eq_of_mem_replicate hq]
        exact ⟨ha', hab'.trans hy⟩
      · rw [Multiset.eq_of_mem_replicate hq]
        exact ⟨hb, hy⟩
  have hk' := hk fun h0 => by
    have := congrArg Multiset.card h0
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate,
      Multiset.card_zero] at this
    omega
  obtain ⟨S, hS1, hS2, h4⟩ := hK (k + j + n₀ - n) (by omega) 0 fun _ h => absurd h
    (Multiset.notMem_zero _)
  have c1 : R (replicate (k + (j + (k₀ + n₀))) y)
      (replicate k y₀ + (replicate j a' + replicate (k₀ + n₀) b)) := by
    have := h3 0 fun _ h => absurd h (Multiset.notMem_zero _)
    rwa [add_zero, add_zero, Multiset.card_add, Multiset.card_replicate,
      Multiset.card_replicate] at this
  have c2 := h2 k y₀ hy₀ le_rfl
  have c3 := h1 (replicate n x) (powers_replicate _ hx)
  have c4 := hS (k + j + n₀ - n) z (replicate n x + replicate k₀ (b + 1)) hz
    (powers_add (powers_replicate _ hx) (powers_replicate _ (by linarith)))
  have e1 : replicate n x + replicate (k₀ + n₀) b = replicate (k₀ + n₀) b + replicate n x :=
    add_comm _ _
  have e2 : replicate k₀ (b + 1) + (replicate n₀ a + replicate n x)
      = replicate n₀ a + (replicate n x + replicate k₀ (b + 1)) := by abel
  rw [add_zero, add_zero] at h4
  have c5 := hR.trans (hR.trans c1 (e1 ▸ c2)) (hR.trans (e2 ▸ c3) (hR.trans c4 h4))
  have hcard : Multiset.card S = k + (j + (k₀ + n₀)) := by
    rw [hS1, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]
    omega
  refine hD S y (fun h0 => ?_) (fun s hs => (hS2 s hs).1) (fun s hs => (hS2 s hs).2) ?_
  · rw [h0, Multiset.card_zero] at hcard
    omega
  · rw [hcard]
    exact c5

/-! ### Neighbouring powers -/

/-- **Persons with the power `x` outrank any number with `x'`**: some number `n` of persons with `x`
is at least as good as `n` or more persons with `x'`, however many they are.

* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m`
* `x`, `x'`: the two powers

The result is a proposition. -/
def PersonOutranks (R : Multiset ℝ → Multiset ℝ → Prop) (x x' : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ k, n ≤ k → R (replicate k x') (replicate n x)

/-- **Where one power outranks another, two neighbours do**: if the comparison is complete and `x`
outranks `x' < x`, then between them there are two powers that differ by at most `ε`, however small
it is, of which the higher one outranks the lower one.

* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m` (implicit)
* `hR`: it is reflexive and transitive
* `ht`: it compares any two groups
* `x`, `x'`, `hx`: the higher and the lower of the two powers
* `h`: the higher one outranks the lower one
* `ε`, `hε`: how far apart the two neighbours may be at most, a positive number

The result is the two neighbouring powers. -/
theorem neighbours_outrank (hR : Compares R) (ht : ∀ m n, R m n ∨ R n m) {x x' : ℝ} (hx : x' < x)
    (h : PersonOutranks R x x') {ε : ℝ} (hε : 0 < ε) :
    ∃ y y', x' ≤ y ∧ y < y' ∧ y' ≤ x ∧ y' ≤ y + ε ∧ PersonOutranks R y' y := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨r, hr⟩ := exists_nat_gt ((x - x') / ε)
  have hr0 : (0 : ℝ) < r := (div_pos (sub_pos.2 hx) hε).trans hr
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (x - x') / r := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδ ▸ div_pos (sub_pos.2 hx) hr0
  have hδε : δ ≤ ε := by
    rw [hδ, div_le_iff₀ hr0]
    exact ((div_lt_iff₀ hε).1 hr).le.trans_eq (mul_comm _ _)
  have hrδ : r * δ = x - x' := by rw [hδ]; field_simp
  by_contra H
  have step : ∀ i : ℕ, i ≤ r → ∃ k, n ≤ k ∧ R (replicate n x) (replicate k (x - i * δ)) ∧
      (0 < i → ¬ R (replicate k (x - i * δ)) (replicate n x)) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨n, le_rfl, ?_, fun h => absurd h (lt_irrefl 0)⟩
      rw [Nat.cast_zero, zero_mul, sub_zero]
      exact hR.refl _
    | succ i ih =>
      intro hi
      obtain ⟨k, hk, h1, -⟩ := ih (by omega)
      have hiδ : ((i + 1 : ℕ) : ℝ) * δ ≤ r * δ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) hδ0.le
      have e : ((i + 1 : ℕ) : ℝ) * δ = i * δ + δ := by push_cast; ring
      have hi0 : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg i) hδ0.le
      have h2 : ¬ PersonOutranks R (x - i * δ) (x - (i + 1 : ℕ) * δ) := fun h2 =>
        H ⟨x - (i + 1 : ℕ) * δ, x - i * δ, by linarith, by linarith, by linarith, by linarith, h2⟩
      have h3 : ∃ k', k ≤ k' ∧
          ¬ R (replicate k' (x - (i + 1 : ℕ) * δ)) (replicate k (x - i * δ)) := by
        by_contra h3
        exact h2 ⟨k, hn.trans_le hk, fun k' hk' => by_contra fun h4 => h3 ⟨k', hk', h4⟩⟩
      obtain ⟨k', hk', h4⟩ := h3
      exact ⟨k', hk.trans hk', hR.trans h1 ((ht _ _).resolve_right h4),
        fun _ h5 => h4 (hR.trans h5 h1)⟩
  obtain ⟨k, hk, -, h1⟩ := step r le_rfl
  rw [hrδ, sub_sub_cancel] at h1
  exact h1 (Nat.cast_pos.1 hr0) (h k hk)

/-- **No repugnant conclusion above `b`**, person by person: some number `n` of persons with some
power is at least as good as `n` or more persons with some power `x' > b`, however many they are.

* `b`: the power up to which a power is called small
* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m`

The result is a proposition. -/
def PersonNoRepugnant (b : ℝ) (R : Multiset ℝ → Multiset ℝ → Prop) : Prop :=
  ¬ ∀ (n : ℕ) (x x' : ℝ), 0 < n → 0 ≤ x → b < x' →
    ∃ k, n ≤ k ∧ ¬ R (replicate k x') (replicate n x)

/-- **Without the repugnant conclusion numbers do not make up for a small difference of power**: if
the comparison is complete, meets dominance of equality and avoids the repugnant conclusion above
`b`, then there are two powers above `b` that differ by at most `ε`, however small it is, of which
the higher one outranks the lower one.

* `R`: the way to compare groups; `R m m'` says that `m'` is at least as good as `m` (implicit)
* `b`: the power up to which a power is called small (implicit)
* `hR`: it is reflexive and transitive
* `ht`: it compares any two groups
* `hD`: the relation meets dominance of equality
* `h`: it avoids the repugnant conclusion above `b`
* `ε`, `hε`: how far apart the two neighbours may be at most, a positive number

The result is the two neighbouring powers. -/
theorem PersonNoRepugnant.neighbours_outrank (hR : Compares R) (ht : ∀ m n, R m n ∨ R n m)
    (hD : PersonDominance R) (h : PersonNoRepugnant b R) {ε : ℝ} (hε : 0 < ε) :
    ∃ y y', b < y ∧ y < y' ∧ y' ≤ y + ε ∧ PersonOutranks R y' y := by
  have h' : ∃ (n : ℕ) (x x' : ℝ), 0 < n ∧ 0 ≤ x ∧ b < x' ∧
      ∀ k, n ≤ k → R (replicate k x') (replicate n x) := by
    by_contra H
    refine h fun n x x' hn hx hx' => ?_
    by_contra H'
    exact H ⟨n, x, x', hn, hx, hx', fun k hk => by_contra fun h4 => H' ⟨k, hk, h4⟩⟩
  obtain ⟨n, x, x', hn, hx, hx', h1⟩ := h'
  obtain ⟨z, hz, hz'⟩ : ∃ z, x < z ∧ x' < z :=
    ⟨max x x' + 1, (le_max_left _ _).trans_lt (lt_add_one _),
      (le_max_right _ _).trans_lt (lt_add_one _)⟩
  have h2 : R (replicate n x) (replicate n z) := by
    have h3 := hD (replicate n x) z (fun h0 => by
      have := congrArg Multiset.card h0
      rw [Multiset.card_replicate, Multiset.card_zero] at this
      omega) (powers_replicate _ hx) fun y hy => by
        rw [Multiset.eq_of_mem_replicate hy]
        exact hz
    rw [Multiset.card_replicate] at h3
    exact (ht _ _).resolve_right h3
  obtain ⟨y, y', h3, h4, -, h5, h6⟩ := Births.neighbours_outrank hR ht hz'
    ⟨n, hn, fun k hk => hR.trans (h1 k hk) h2⟩ hε
  exact ⟨y, y', hx'.trans_le h3, h4, h5, h6⟩

end Births

end SafeAgents

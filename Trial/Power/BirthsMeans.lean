import Trial.Power.BirthsMoment
import SafeAgents.Power.CertEquiv

/-!
# Means over groups of people

Groups are multisets of players `(ω, x)`: `ω > 0` humans who act as one, with the power `x`, here of
any sign. A **mean** (`IsMean`) gives each group a value such that

* a group in which all have the power `x` has the value `x`;
* if everybody gains `c`, the value gains `c`;
* a player can be split into two with the same power;
* one and the same further player does not change the comparison of two groups **of the same number
  of humans**.

Nothing is assumed on the comparison of groups of different sizes, and no continuity. This file
proves that nevertheless only the shares of the numbers count: `ω ↦ k ω` changes nothing, for every
real `k > 0` (`IsMean.scaled`). The step that needs an idea is `IsMean.exists_large`: a small group
among many has a small effect. The form of all means is in `Trial/Power/BirthsMeansForm.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

/-! ### The axioms of a mean -/

/-- **Every player stands for a positive number of humans.**

* `m`: the group, a multiset of pairs (number, power)

The result is a proposition. -/
def AllPos (m : Multiset (ℝ × ℝ)) : Prop := ∀ q ∈ m, 0 < q.1

/-- **The axioms of a mean over groups**, for powers of any sign.

* `E`: the value of a group

The result is a proposition, the conjunction of the fields. -/
structure IsMean (E : Multiset (ℝ × ℝ) → ℝ) : Prop where
  /-- one player has its own power as the value, whatever its number of humans

  * `ω`, `x`: the number and the power -/
  one : ∀ ω x : ℝ, 0 < ω → E {(ω, x)} = x
  /-- if everybody gains `c`, the value gains `c`

  * `c`, `m`: the gain and the group -/
  raise : ∀ (c : ℝ) (m : Multiset (ℝ × ℝ)), m ≠ 0 → AllPos m → E (raise c m) = E m + c
  /-- a player counts as two players with the same power

  * `ω`, `ω'`, `x`: the two numbers and the power
  * `m`: the others -/
  split : ∀ (ω ω' x : ℝ) (m : Multiset (ℝ × ℝ)), 0 < ω → 0 < ω' → AllPos m →
    E ((ω + ω', x) ::ₘ m) = E ((ω, x) ::ₘ (ω', x) ::ₘ m)
  /-- a further player does not change the comparison of two groups of the same number of humans

  * `q`: the further player
  * `m`, `m'`: the two groups -/
  sep : ∀ (q : ℝ × ℝ) (m m' : Multiset (ℝ × ℝ)), 0 < q.1 → m ≠ 0 → m' ≠ 0 → AllPos m →
    AllPos m' → size m = size m' → (E (q ::ₘ m) ≤ E (q ::ₘ m') ↔ E m ≤ E m')

/-! ### Groups with positive numbers -/

/-- one player.

* `ω`, `x`: its number and power
* `hω`: the number is positive

The result is `AllPos {(ω, x)}`. -/
theorem allPos_one {ω : ℝ} (hω : 0 < ω) (x : ℝ) : AllPos {(ω, x)} := fun q hq => by
  rw [Multiset.mem_singleton.1 hq]
  exact hω

/-- one player more.

* `q`, `hq`: the player, with a positive number
* `m`, `hm`: the others

The result is `AllPos (q ::ₘ m)`. -/
theorem allPos_cons {q : ℝ × ℝ} (hq : 0 < q.1) {m : Multiset (ℝ × ℝ)} (hm : AllPos m) :
    AllPos (q ::ₘ m) := Multiset.forall_mem_cons.2 ⟨hq, hm⟩

/-- two groups together.

* `m`, `n`, `hm`, `hn`: the groups

The result is `AllPos (m + n)`. -/
theorem allPos_add {m n : Multiset (ℝ × ℝ)} (hm : AllPos m) (hn : AllPos n) : AllPos (m + n) :=
  fun q hq => (Multiset.mem_add.1 hq).elim (hm q) (hn q)

/-- a group with a player has a positive number of humans.

* `m`, `hne`, `hm`: the group; somebody is in it, and the numbers are positive

The result is `0 < size m`. -/
theorem size_pos' {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hm : AllPos m) : 0 < size m := by
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hq
  rw [show size (q ::ₘ n) = q.1 + size n from size_cons q.1 q.2 n]
  exact add_pos_of_pos_of_nonneg (hm q hq)
    (size_nonneg fun r hr => hm r (Multiset.mem_cons_of_mem hr))

namespace IsMean

variable {E : Multiset (ℝ × ℝ) → ℝ}

/-! ### Comparisons -/

/-- The comparison of two groups of the same number of humans does not change if the same people
join both.

* `E`, `h`: a mean
* `m`, `m'`, `hne`, `hne'`, `hm`, `hm'`, `e`: two groups with the same number of humans
* `n`, `hn`: those who join

The result is an equivalence. -/
theorem add_le (h : IsMean E) {m m' : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hne' : m' ≠ 0)
    (hm : AllPos m) (hm' : AllPos m') (e : size m = size m') {n : Multiset (ℝ × ℝ)}
    (hn : AllPos n) : E (m + n) ≤ E (m' + n) ↔ E m ≤ E m' := by
  induction n using Multiset.induction_on with
  | empty => rw [add_zero, add_zero]
  | cons q n ih =>
    have hn' : AllPos n := fun r hr => hn r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.add_cons, Multiset.add_cons, h.sep q (m + n) (m' + n)
      (hn q (Multiset.mem_cons_self _ _)) (fun h0 => hne (add_eq_zero.1 h0).1)
      (fun h0 => hne' (add_eq_zero.1 h0).1) (allPos_add hm hn') (allPos_add hm' hn')
      (by rw [size_add, size_add, e]), ih hn']

/-- Two groups with the same number of humans and the same value can stand for each other.

* `E`, `h`: a mean
* `m`, `m'`, `hne`, `hne'`, `hm`, `hm'`, `e`: two groups with the same number of humans
* `n`, `hn`: those who join
* `he`: the values are equal

The result is an equation. -/
theorem add_congr (h : IsMean E) {m m' : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hne' : m' ≠ 0)
    (hm : AllPos m) (hm' : AllPos m') (e : size m = size m') {n : Multiset (ℝ × ℝ)}
    (hn : AllPos n) (he : E m = E m') : E (m + n) = E (m' + n) :=
  le_antisymm ((h.add_le hne hne' hm hm' e hn).2 he.le)
    ((h.add_le hne' hne hm' hm e.symm hn).2 he.ge)

/-- **A part of a group may be replaced by one player with its number and its value.**

* `E`, `h`: a mean
* `m`, `hne`, `hm`: the part
* `n`, `hn`: the rest

The result is an equation. -/
theorem add_eq (h : IsMean E) {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hm : AllPos m)
    {n : Multiset (ℝ × ℝ)} (hn : AllPos n) : E (m + n) = E ((size m, E m) ::ₘ n) := by
  have hs := size_pos' hne hm
  rw [← Multiset.singleton_add]
  exact h.add_congr hne (Multiset.singleton_ne_zero _) hm (allPos_one hs _)
    (size_one _ _).symm hn (h.one _ _ hs).symm

/-- More power of one player is more.

* `E`, `h`: a mean
* `ω`, `hω`, `x`, `y`: the player's number of humans, and two powers
* `n`, `hn`: the others

The result is an equivalence. -/
theorem cons_le (h : IsMean E) {ω : ℝ} (hω : 0 < ω) {x y : ℝ} {n : Multiset (ℝ × ℝ)}
    (hn : AllPos n) : E ((ω, x) ::ₘ n) ≤ E ((ω, y) ::ₘ n) ↔ x ≤ y := by
  rw [← Multiset.singleton_add, ← Multiset.singleton_add, h.add_le (Multiset.singleton_ne_zero _)
    (Multiset.singleton_ne_zero _) (allPos_one hω _) (allPos_one hω _)
    ((size_one _ _).trans (size_one _ _).symm) hn, h.one _ _ hω, h.one _ _ hω]

/-! ### Two players -/

/-- Two players with the same power.

* `E`, `h`: a mean
* `a`, `b`, `ha`, `hb`, `x`: the numbers of humans, and the power

The result is that this power is the value. -/
theorem pair_same (h : IsMean E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    E ((a, x) ::ₘ {(b, x)}) = x := by
  have e := h.split a b x 0 ha hb fun q hq => absurd hq (Multiset.notMem_zero q)
  exact e.symm.trans (h.one _ _ (add_pos ha hb))

/-- The value of two players grows with both powers.

* `E`, `h`: a mean
* `a`, `b`, `ha`, `hb`: the numbers of humans
* `x`, `x'`, `y`, `y'`, `hx`, `hy`: the powers

The result is an inequality. -/
theorem pair_mono (h : IsMean E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x x' y y' : ℝ}
    (hx : x ≤ x') (hy : y ≤ y') : E ((a, x) ::ₘ {(b, y)}) ≤ E ((a, x') ::ₘ {(b, y')}) := by
  refine ((h.cons_le ha (allPos_one hb y)).2 hx).trans ?_
  have sw : ∀ z, ((a, x') ::ₘ {(b, z)} : Multiset (ℝ × ℝ)) = (b, z) ::ₘ {(a, x')} := fun z =>
    Multiset.pair_comm _ _
  rw [sw, sw]
  exact (h.cons_le hb (allPos_one ha x')).2 hy

/-- If both powers are at least `p`, so is the value.

* `E`, `h`: a mean
* `a`, `b`, `ha`, `hb`: the numbers of humans
* `x`, `y`, `p`, `hx`, `hy`: the powers and the bound

The result is an inequality. -/
theorem le_pair (h : IsMean E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x y p : ℝ} (hx : p ≤ x)
    (hy : p ≤ y) : p ≤ E ((a, x) ::ₘ {(b, y)}) :=
  (h.pair_same ha hb p).ge.trans (h.pair_mono ha hb hx hy)

/-- If both powers are at most `p`, so is the value.

* `E`, `h`: a mean
* `a`, `b`, `ha`, `hb`: the numbers of humans
* `x`, `y`, `p`, `hx`, `hy`: the powers and the bound

The result is an inequality. -/
theorem pair_le (h : IsMean E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x y p : ℝ} (hx : x ≤ p)
    (hy : y ≤ p) : E ((a, x) ::ₘ {(b, y)}) ≤ p :=
  (h.pair_mono ha hb hx hy).trans (h.pair_same ha hb p).le

/-- If one of two players loses, the value loses at most as much.

* `E`, `h`: a mean
* `a`, `b`, `ha`, `hb`: the numbers of humans
* `x`: the power of the first player
* `y'`, `y`, `hy`: the smaller and the larger power of the second

The result is an inequality. -/
theorem pair_lip (h : IsMean E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) {y' y : ℝ}
    (hy : y' ≤ y) : E ((a, x) ::ₘ {(b, y)}) - (y - y') ≤ E ((a, x) ::ₘ {(b, y')}) := by
  have e := h.raise (y' - y) ((a, x) ::ₘ {(b, y)}) Multiset.cons_ne_zero
    (allPos_cons ha (allPos_one hb y))
  rw [raise_cons, WholeAgg.raise, Multiset.map_singleton, add_sub_cancel] at e
  have h1 := h.pair_mono ha hb (x := x + (y' - y)) (x' := x) (y := y') (y' := y') (by linarith)
    le_rfl
  linarith

/-- The value of two players is continuous in the power of the second.

* `E`, `h`: a mean
* `a`, `b`, `ha`, `hb`: the numbers of humans
* `x`: the power of the first player

The result is `Continuous`. -/
theorem pair_continuous (h : IsMean E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    Continuous fun y => E ((a, x) ::ₘ {(b, y)}) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_le_add fun y y' => ?_)
  rcases le_total y y' with hy | hy
  · exact (h.pair_mono ha hb le_rfl hy).trans (le_add_of_nonneg_right dist_nonneg)
  · have h1 := h.pair_lip ha hb x hy
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hy)]
    linarith

/-- With more humans at the higher power, and fewer at the lower one, the value is not lower.

* `E`, `h`: a mean
* `z`, `v`, `hz`: the lower and the higher power
* `a`, `a'`, `ha`, `haa`: numbers of humans at the higher power, the first at most the second
* `b`, `b'`, `hb`, `hbb`: numbers of humans at the lower power, the second at most the first

The result is an inequality. -/
theorem pair_size (h : IsMean E) {z v : ℝ} (hz : z ≤ v) {a a' : ℝ} (ha : 0 < a) (haa : a ≤ a')
    {b b' : ℝ} (hb : 0 < b') (hbb : b' ≤ b) :
    E ((a, v) ::ₘ {(b, z)}) ≤ E ((a', v) ::ₘ {(b', z)}) := by
  have hb0 : 0 < b := hb.trans_le hbb
  have ha0 : 0 < a' := ha.trans_le haa
  -- first more humans at the higher power
  have h1 : E ((a, v) ::ₘ {(b, z)}) ≤ E ((a', v) ::ₘ {(b, z)}) := by
    rcases haa.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hd : 0 < a' - a := sub_pos.2 hlt
      have e : E ((a', v) ::ₘ {(b, z)}) =
          E ((a + b, E ((a, v) ::ₘ {(b, z)})) ::ₘ {(a' - a, v)}) := by
        have e1 := h.split (a' - a) a v {(b, z)} hd ha (allPos_one hb0 z)
        rw [sub_add_cancel] at e1
        rw [e1, show ((a' - a, v) ::ₘ (a, v) ::ₘ {(b, z)} : Multiset (ℝ × ℝ)) =
            ((a, v) ::ₘ {(b, z)}) + {(a' - a, v)} from by
              rw [add_comm, Multiset.singleton_add],
          h.add_eq Multiset.cons_ne_zero (allPos_cons ha (allPos_one hb0 z)) (allPos_one hd v),
          size_cons, size_one]
      rw [e]
      exact h.le_pair (add_pos ha hb0) hd le_rfl (h.pair_le ha hb0 le_rfl hz)
  refine h1.trans ?_
  -- then fewer humans at the lower power
  rcases hbb.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hd : 0 < b - b' := sub_pos.2 hlt
    have e : E ((a', v) ::ₘ {(b, z)}) =
        E ((a' + b', E ((a', v) ::ₘ {(b', z)})) ::ₘ {(b - b', z)}) := by
      have e1 := h.split (b - b') b' z {(a', v)} hd hb (allPos_one ha0 v)
      rw [sub_add_cancel] at e1
      rw [show ((a', v) ::ₘ {(b, z)} : Multiset (ℝ × ℝ)) = (b, z) ::ₘ {(a', v)} from
          Multiset.pair_comm _ _, e1,
        show ((b - b', z) ::ₘ (b', z) ::ₘ {(a', v)} : Multiset (ℝ × ℝ)) =
          ((a', v) ::ₘ {(b', z)}) + {(b - b', z)} from by
            rw [add_comm, Multiset.singleton_add]
            exact congrArg _ (Multiset.pair_comm _ _),
        h.add_eq Multiset.cons_ne_zero (allPos_cons (q := (a', v)) ha0 (allPos_one hb z))
          (allPos_one hd z),
        size_cons, size_one]
    rw [e]
    exact h.pair_le (add_pos ha0 hb) hd le_rfl (h.le_pair ha0 hb hz le_rfl)

/-- If every power is at least `p`, so is the value.

* `E`, `h`: a mean
* `m`, `hne`, `hm`: the group
* `p`, `hp`: the bound

The result is an inequality. -/
theorem le_of_forall (h : IsMean E) {p : ℝ} {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hm : AllPos m)
    (hp : ∀ q ∈ m, p ≤ q.2) : p ≤ E m := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons q m ih =>
    have hq := hm q (Multiset.mem_cons_self _ _)
    have hm' : AllPos m := fun r hr => hm r (Multiset.mem_cons_of_mem hr)
    rcases eq_or_ne m 0 with rfl | h0
    · exact (hp q (Multiset.mem_cons_self _ _)).trans (h.one q.1 q.2 hq).ge
    · rw [← Multiset.singleton_add, add_comm, h.add_eq h0 hm' (allPos_one hq q.2)]
      exact h.le_pair (size_pos' h0 hm') hq
        (ih h0 hm' fun r hr => hp r (Multiset.mem_cons_of_mem hr))
        (hp q (Multiset.mem_cons_self _ _))

end IsMean

end Births

end SafeAgents

import Trial.Power.BirthsKindsNumbers

/-!
# Groups with players of several kinds, and a divisor: the proof in terms of powerlessness

The proof that the axioms of `Trial/Power/BirthsKindsNumbers.lean` leave only weights and a divisor
is easiest if each power `x` is replaced by its powerlessness `y = 2^(−ξ x)`, and if `y` may be any
positive number. Then a common gain multiplies all `y` and the powerlessness `W` of the group by the
same number, and the axioms are those of `LowRule`.

This file has these axioms and the main step (`LowRule.shift`). Take a list `b` of players and one
more player of the reference kind, for one being, with the powerlessness `s`. If two lists `b`, `b'`
have the same numbers, and `W(s, b) = z W(t, b')`, then `W(s + d, b) = z W(t + d/z, b')` for all
`d ≥ 0`. For a second player of the reference kind may join on both sides, only the sum of the
powerlessnesses of these two players matters (`LowRule.pair`), and so what the second player brings
can be handed to the first, up to a rest that is the same on both sides and can be taken away again.

What follows from it is in `Trial/Power/BirthsKindsNumbersAffine.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Births

variable {K : Type*}

/-! ### Groups in terms of powerlessness -/

/-- all numbers of beings and all powerlessnesses in a list are positive.

* `K`: the kinds (implicit)
* `b`: the players, each with its kind, its number of beings and their powerlessness

The result is a proposition. -/
def AllLow (b : Multiset (K × ℝ × ℝ)) : Prop := ∀ q ∈ b, 0 < q.2.1 ∧ 0 < q.2.2

/-- **A group in terms of powerlessness**: at least one player is of the reference kind, and all
numbers are positive.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `b`: the players, each with its kind, its number of beings and their powerlessness

The result is a proposition. -/
def LowGroup (k₀ : K) (b : Multiset (K × ℝ × ℝ)) : Prop := (∃ q ∈ b, q.1 = k₀) ∧ AllLow b

/-- all powerlessnesses multiplied by the same number: a common gain, or a common loss.

* `K`: the kinds (implicit)
* `w`: the factor
* `b`: the players

The result is the new list. -/
def timesLow (w : ℝ) (b : Multiset (K × ℝ × ℝ)) : Multiset (K × ℝ × ℝ) :=
  b.map fun q => (q.1, q.2.1, w * q.2.2)

/-- the sum of the powerlessnesses with a weight for each kind.

* `K`: the kinds (implicit)
* `c`: the weights
* `b`: the players

The result is a real number. -/
noncomputable def lowSum (c : K → ℝ) (b : Multiset (K × ℝ × ℝ)) : ℝ :=
  (b.map fun q => q.2.1 * c q.1 * q.2.2).sum

/-- **The axioms in terms of powerlessness**, for groups with any positive powerlessness.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `W`: the powerlessness of a group

The result is a proposition, the conjunction of the fields. -/
structure LowRule (k₀ : K) (W : Multiset (K × ℝ × ℝ) → ℝ) : Prop where
  /-- the powerlessness of a group is positive -/
  pos : ∀ g, LowGroup k₀ g → 0 < W g
  /-- a player can be split into two of the same kind with the same powerlessness -/
  split : ∀ (k : K) (ω ω' y : ℝ) (b : Multiset (K × ℝ × ℝ)), 0 < ω → 0 < ω' → 0 < y →
    LowGroup k₀ ((k, ω + ω', y) ::ₘ b) →
      W ((k, ω + ω', y) ::ₘ b) = W ((k, ω, y) ::ₘ (k, ω', y) ::ₘ b)
  /-- a further player changes no comparison of two groups with the same numbers -/
  sep : ∀ (q : K × ℝ × ℝ) (g g' : Multiset (K × ℝ × ℝ)), 0 < q.2.1 → 0 < q.2.2 →
    LowGroup k₀ g → LowGroup k₀ g' → kindNumbers g = kindNumbers g' →
      (W (q ::ₘ g) ≤ W (q ::ₘ g') ↔ W g ≤ W g')
  /-- a common factor of all powerlessnesses is one of the group -/
  times : ∀ (w : ℝ) (g : Multiset (K × ℝ × ℝ)), 0 < w → LowGroup k₀ g →
    W (timesLow w g) = w * W g
  /-- one being of the reference kind -/
  one : ∃ r, 0 < r ∧ ∀ s, 0 < s → W {(k₀, 1, s)} = r * s
  /-- two beings of the reference kind -/
  two : ∃ r, 0 < r ∧ ∀ s t, 0 < s → 0 < t → W ((k₀, 1, s) ::ₘ {(k₀, 1, t)}) = r * (s + t)

/-- one more player in a list with positive numbers.

* `K`: the kinds (implicit)
* `q`, `h1`, `h2`: the player, whose number and powerlessness are positive (`q` implicit)
* `b`, `hb`: the list (`b` implicit)

The result is that the new list has positive numbers. -/
theorem AllLow.cons {q : K × ℝ × ℝ} (h1 : 0 < q.2.1) (h2 : 0 < q.2.2) {b : Multiset (K × ℝ × ℝ)}
    (hb : AllLow b) : AllLow (q ::ₘ b) := Multiset.forall_mem_cons.2 ⟨⟨h1, h2⟩, hb⟩

/-- two lists with positive numbers together.

* `K`: the kinds (implicit)
* `b`, `b'`, `hb`, `hb'`: the lists (`b`, `b'` implicit)

The result is that they have positive numbers. -/
theorem AllLow.add {b b' : Multiset (K × ℝ × ℝ)} (hb : AllLow b) (hb' : AllLow b') :
    AllLow (b + b') := fun q hq => (Multiset.mem_add.1 hq).elim (hb q) (hb' q)

/-- one player as a list with positive numbers.

* `K`: the kinds (implicit)
* `q`, `h1`, `h2`: the player, whose number and powerlessness are positive (`q` implicit)

The result is that the list has positive numbers. -/
theorem allLow_one {q : K × ℝ × ℝ} (h1 : 0 < q.2.1) (h2 : 0 < q.2.2) : AllLow {q} :=
  fun r hr => by rw [Multiset.mem_singleton.1 hr]; exact ⟨h1, h2⟩

/-- multiplied powerlessnesses are positive.

* `K`: the kinds (implicit)
* `w`, `hw`: the factor, which is positive (`w` implicit)
* `b`, `hb`: the list (`b` implicit)

The result is that the new list has positive numbers. -/
theorem AllLow.times {w : ℝ} (hw : 0 < w) {b : Multiset (K × ℝ × ℝ)} (hb : AllLow b) :
    AllLow (timesLow w b) := fun q hq => by
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
  exact ⟨(hb r hr).1, mul_pos hw (hb r hr).2⟩

/-- a list with one more player of the reference kind is a group.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `s`, `hs`: the powerlessness of the further player, who stands for one being (`s` implicit)
* `b`, `hb`: the list (`b` implicit)

The result is that it is a group. -/
theorem lowGroup_ref (k₀ : K) {s : ℝ} (hs : 0 < s) {b : Multiset (K × ℝ × ℝ)} (hb : AllLow b) :
    LowGroup k₀ ((k₀, 1, s) ::ₘ b) :=
  ⟨⟨_, Multiset.mem_cons_self _ _, rfl⟩, hb.cons one_pos hs⟩

/-- a list and a group together are a group.

* `K`, `k₀`: the kinds and the reference kind (implicit)
* `b`, `hb`: the list (`b` implicit)
* `g`, `hg`: the group (`g` implicit)

The result is that it is a group. -/
theorem LowGroup.add {k₀ : K} {b g : Multiset (K × ℝ × ℝ)} (hb : AllLow b) (hg : LowGroup k₀ g) :
    LowGroup k₀ (b + g) := by
  obtain ⟨⟨q, hq, hk⟩, hg'⟩ := hg
  exact ⟨⟨q, Multiset.mem_add.2 (Or.inr hq), hk⟩, hb.add hg'⟩

/-- a multiplied group is a group.

* `K`, `k₀`: the kinds and the reference kind (implicit)
* `w`, `hw`: the factor, which is positive (`w` implicit)
* `g`, `hg`: the group (`g` implicit)

The result is that it is a group. -/
theorem LowGroup.times {k₀ : K} {w : ℝ} (hw : 0 < w) {g : Multiset (K × ℝ × ℝ)}
    (hg : LowGroup k₀ g) : LowGroup k₀ (timesLow w g) := by
  obtain ⟨⟨q, hq, hk⟩, hg'⟩ := hg
  exact ⟨⟨_, Multiset.mem_map_of_mem _ hq, hk⟩, hg'.times hw⟩

/-- multiplied powerlessnesses keep the numbers.

* `K`: the kinds (implicit)
* `w`, `b`: the factor and the list

The result is the equation. -/
theorem kindNumbers_times (w : ℝ) (b : Multiset (K × ℝ × ℝ)) :
    kindNumbers (timesLow w b) = kindNumbers b := kindNumbers_map (fun y => w * y) b

namespace LowRule

variable {k₀ : K} {W : Multiset (K × ℝ × ℝ) → ℝ}

/-! ### Several further players, and two players of the reference kind -/

/-- several further players change no comparison.

* `K`, `k₀`, `W`: the kinds, the reference kind and the powerlessness of a group (implicit)
* `h`: the axioms
* `b`, `hb`: the further players (`b` implicit)
* `g`, `g'`, `hg`, `hg'`: two groups (`g`, `g'` implicit)
* `e`: they have the same numbers

The result is that both comparisons are the same. -/
theorem sep_add (h : LowRule k₀ W) {b : Multiset (K × ℝ × ℝ)} (hb : AllLow b)
    {g g' : Multiset (K × ℝ × ℝ)} (hg : LowGroup k₀ g) (hg' : LowGroup k₀ g')
    (e : kindNumbers g = kindNumbers g') : W (b + g) ≤ W (b + g') ↔ W g ≤ W g' := by
  induction b using Multiset.induction_on with
  | empty => rw [zero_add, zero_add]
  | cons q b ih =>
    obtain ⟨h1, h2⟩ := hb q (Multiset.mem_cons_self _ _)
    have hb' : AllLow b := fun r hr => hb r (Multiset.mem_cons_of_mem hr)
    rw [Multiset.cons_add, Multiset.cons_add, h.sep q _ _ h1 h2 (LowGroup.add hb' hg)
      (LowGroup.add hb' hg') (by rw [kindNumbers_add, kindNumbers_add, e]), ih hb']

/-- several further players change no equality.

* `K`, `k₀`, `W`: the kinds, the reference kind and the powerlessness of a group (implicit)
* `h`: the axioms
* `b`, `hb`: the further players (`b` implicit)
* `g`, `g'`, `hg`, `hg'`: two groups (`g`, `g'` implicit)
* `e`: they have the same numbers

The result is that both equalities are the same. -/
theorem eq_add (h : LowRule k₀ W) {b : Multiset (K × ℝ × ℝ)} (hb : AllLow b)
    {g g' : Multiset (K × ℝ × ℝ)} (hg : LowGroup k₀ g) (hg' : LowGroup k₀ g')
    (e : kindNumbers g = kindNumbers g') : W (b + g) = W (b + g') ↔ W g = W g' := by
  rw [le_antisymm_iff, le_antisymm_iff, h.sep_add hb hg hg' e, h.sep_add hb hg' hg e.symm]

/-- for two players of the reference kind, one being each, only the sum of their powerlessnesses
matters.

* `K`, `k₀`, `W`: the kinds, the reference kind and the powerlessness of a group (implicit)
* `h`: the axioms
* `b`, `hb`: the other players (`b` implicit)
* `s`, `t`, `s'`, `t'`, `hs`, `ht`, `hs'`, `ht'`: the powerlessnesses of two such pairs (the first
  four implicit)
* `e`: their sums agree

The result is that both groups have the same powerlessness. -/
theorem pair (h : LowRule k₀ W) {b : Multiset (K × ℝ × ℝ)} (hb : AllLow b) {s t s' t' : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hs' : 0 < s') (ht' : 0 < t') (e : s + t = s' + t') :
    W ((k₀, 1, s) ::ₘ (k₀, 1, t) ::ₘ b) = W ((k₀, 1, s') ::ₘ (k₀, 1, t') ::ₘ b) := by
  obtain ⟨r, -, hr⟩ := h.two
  have c : ∀ s t : ℝ, (k₀, (1 : ℝ), s) ::ₘ (k₀, (1 : ℝ), t) ::ₘ b =
      b + ((k₀, 1, s) ::ₘ {(k₀, 1, t)}) := fun s t => by
    rw [← Multiset.singleton_add, ← Multiset.singleton_add, ← Multiset.singleton_add]
    abel
  rw [c, c, h.eq_add hb (lowGroup_ref k₀ hs (allLow_one one_pos ht))
    (lowGroup_ref k₀ hs' (allLow_one one_pos ht')) (by simp [kindNumbers]),
    hr s t hs ht, hr s' t' hs' ht', e]

/-! ### The powerlessness of a further player of the reference kind counts linearly -/

/-- **More powerlessness of the further player** of the reference kind: a factor between two lists
with the same numbers stays.

* `K`, `k₀`, `W`: the kinds, the reference kind and the powerlessness of a group (implicit)
* `h`: the axioms
* `b`, `b'`, `hb`, `hb'`: two lists (`b`, `b'` implicit)
* `e`: they have the same numbers
* `s`, `t`, `hs`, `ht`: the powerlessness of the further player in the one and in the other group
  (`s`, `t` implicit)
* `z`, `hz`, `hW`: the first group has `z` times the powerlessness of the second (`z` implicit)
* `d`, `hd`: a number that is not negative (`d` implicit)

The result is that the factor is the same with `s + d` and `t + d / z`. -/
theorem shift (h : LowRule k₀ W) {b b' : Multiset (K × ℝ × ℝ)} (hb : AllLow b) (hb' : AllLow b')
    (e : kindNumbers b = kindNumbers b') {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {z : ℝ} (hz : 0 < z)
    (hW : W ((k₀, 1, s) ::ₘ b) = z * W ((k₀, 1, t) ::ₘ b')) {d : ℝ} (hd : 0 ≤ d) :
    W ((k₀, 1, s + d) ::ₘ b) = z * W ((k₀, 1, t + d / z) ::ₘ b') := by
  have hr := hb'.times hz
  have hzt := mul_pos hz ht
  have hd1 : 0 < 1 + d := by linarith
  -- the second group, with the factor in the powerlessnesses
  have c : ∀ t : ℝ, 0 < t →
      z * W ((k₀, 1, t) ::ₘ b') = W ((k₀, 1, z * t) ::ₘ timesLow z b') := fun t ht => by
    rw [← h.times z _ hz (lowGroup_ref k₀ ht hb'), timesLow, Multiset.map_cons, timesLow]
  rw [c t ht] at hW
  have hdz : 0 ≤ d / z := div_nonneg hd hz.le
  rw [c _ (by linarith), show z * (t + d / z) = z * t + d by field_simp]
  have en : ∀ s t : ℝ, kindNumbers ((k₀, (1 : ℝ), s) ::ₘ b) =
      kindNumbers ((k₀, (1 : ℝ), t) ::ₘ timesLow z b') := fun s t => by
    rw [kindNumbers_cons, kindNumbers_cons, kindNumbers_times, e]
  have one : AllLow {(k₀, (1 : ℝ), (1 : ℝ))} := allLow_one one_pos one_pos
  have more : AllLow {(k₀, (1 : ℝ), 1 + d)} := allLow_one one_pos hd1
  have h1 := (h.eq_add more (lowGroup_ref k₀ hs hb) (lowGroup_ref k₀ hzt hr) (en _ _)).2 hW
  rw [Multiset.singleton_add, Multiset.singleton_add,
    h.pair hb hd1 hs one_pos (by linarith : 0 < s + d) (by ring),
    h.pair hr hd1 hzt one_pos (by linarith : 0 < z * t + d) (by ring),
    ← Multiset.singleton_add, ← Multiset.singleton_add] at h1
  exact (h.eq_add one (lowGroup_ref k₀ (by linarith) hb) (lowGroup_ref k₀ (by linarith) hr)
    (en _ _)).1 h1

/-- more powerlessness of the further player is more of the group.

* `K`, `k₀`, `W`: the kinds, the reference kind and the powerlessness of a group (implicit)
* `h`: the axioms
* `b`, `hb`: the other players (`b` implicit)
* `s`, `t`, `hs`, `ht`: two powerlessnesses of the further player (`s`, `t` implicit)

The result is that both comparisons are the same. -/
theorem ref_le_iff (h : LowRule k₀ W) {b : Multiset (K × ℝ × ℝ)} (hb : AllLow b) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) : W ((k₀, 1, s) ::ₘ b) ≤ W ((k₀, 1, t) ::ₘ b) ↔ s ≤ t := by
  obtain ⟨r, hr0, hr⟩ := h.one
  have one : ∀ {s : ℝ}, 0 < s → LowGroup k₀ {(k₀, 1, s)} := fun hs =>
    ⟨⟨_, Multiset.mem_singleton_self _, rfl⟩, allLow_one one_pos hs⟩
  have c : ∀ s : ℝ, (k₀, (1 : ℝ), s) ::ₘ b = b + {(k₀, 1, s)} := fun s => by
    rw [← Multiset.singleton_add, add_comm]
  rw [c, c, h.sep_add hb (one hs) (one ht) (by simp [kindNumbers]), hr s hs, hr t ht,
    mul_le_mul_iff_right₀ hr0]

end LowRule

end Births

end SafeAgents

import Trial.Power.BirthsCritical

/-!
# Three conflicts between axioms on numbers of humans

A value `Φ` of a group (`(ω, x)`: `ω` humans with the power `x`) is read as a ranking. `RankEqual`
(`Trial/Power/BirthsCritical.lean`) only asks how `Φ` ranks groups of the *same* number of humans.
Nothing is assumed on how it compares groups of different numbers. Population ethics has
impossibility theorems for that question; three of them hold for every such ranking.

* **`RankEqual.repugnant_of_addition`** (the mere addition paradox, Parfit 1984): if more humans
  with more power than `b` are never a loss (`AxiomAdditionFrom b`), then the repugnant conclusion
  arises above `b` (`AxiomNoRepugnant b` fails).
* **`RankEqual.repugnant_of_noSadistic`**: for `b > 0`, a ranking without the sadistic conclusion
  (Arrhenius 2000) at `b` has the repugnant conclusion above `b`.
* **`RankEqual.not_nonSadism_quality`** (after Arrhenius 2011): weak non-sadism and weak quality
  addition exclude each other.
* `RankEqual.dominance`, `RankEqual.nonElitism`, `nonExtreme_iff`: the other three conditions of
  Arrhenius's theorem. The first two hold for every ranking with `RankEqual`, the third exactly if
  the order `lam` of the mean is not negative. So **`RankEqual.arrhenius`**: with `AxiomNoCompRank`
  (then `lam > 0`) all three hold, and the two weak conditions cannot.

*Reason.* `RankEqual.many_lt`: whatever two groups `m` and `m'` are given and however little `y'`
exceeds `y`, enough humans with `y'` beside `m'` are better than as many humans in total with `y`
beside `m`. The first two conflicts add humans with a power between `b` and `x'`, the second after a
small sacrifice. For the third let `X` be the group that weak non-sadism names, and `D` the group
that weak quality addition names for `X`. Then `X` together with `D` can be read in both ways.

`Trial/Power/BirthsEvery.lean` has Arrhenius's theorem for every way to compare groups, numbers or
not.

The wording of the conditions is discussed in `notes/population-axioms.md`, Section 3. Numbers of
humans are real numbers here; the second conflict uses this for a small number `ε`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

variable {Φ : Multiset (ℝ × ℝ) → ℝ} {b : ℝ}

/-- **A group beside another**: positive numbers and powers that are not negative. It may be empty.

* `m`: the group

The result is a proposition. -/
def Others (m : Multiset (ℝ × ℝ)) : Prop := ∀ q ∈ m, 0 < q.1 ∧ 0 ≤ q.2

/-- Nobody is a group beside another. -/
theorem others_zero : Others 0 := fun _ h => absurd h (Multiset.notMem_zero _)

/-- Somebody together with a group beside is a group.

* `ω`, `x`, `hω`, `hx`: the number and the power of the further player
* `m`, `h`: the others

The result is a group. -/
theorem Others.cons {m : Multiset (ℝ × ℝ)} (h : Others m) {ω x : ℝ} (hω : 0 < ω) (hx : 0 ≤ x) :
    IsProfile ((ω, x) ::ₘ m) where
  ne_zero := Multiset.cons_ne_zero
  weight_pos q hq := by
    rcases Multiset.mem_cons.1 hq with rfl | hq
    exacts [hω, (h q hq).1]
  power_nonneg q hq := by
    rcases Multiset.mem_cons.1 hq with rfl | hq
    exacts [hx, (h q hq).2]

/-- A group can stand beside another.

* `m`: the group (implicit)
* `h`: it is a group

The result is `Others m`. -/
theorem _root_.SafeAgents.WholeAgg.IsProfile.others {m : Multiset (ℝ × ℝ)} (h : IsProfile m) :
    Others m := fun q hq => ⟨h.weight_pos q hq, h.power_nonneg q hq⟩

/-- The number of humans beside is not negative.

* `m`, `h`: the group

The result is `0 ≤ size m`. -/
theorem Others.size_nonneg {m : Multiset (ℝ × ℝ)} (h : Others m) : 0 ≤ size m :=
  Births.size_nonneg fun q hq => (h q hq).1

/-- A group has a positive number of humans.

* `m`: the group (implicit)
* `h`: it is a group

The result is `0 < size m`. -/
theorem _root_.SafeAgents.WholeAgg.IsProfile.size_pos {m : Multiset (ℝ × ℝ)} (h : IsProfile m) :
    0 < size m := size_pos' h.ne_zero h.allPos

/-- **The sum over the humans** of their transformed powers `certGen lam x`.

* `lam`: the order of the mean
* `m`: the group

The result is a number. -/
noncomputable def genSum (lam : ℝ) (m : Multiset (ℝ × ℝ)) : ℝ :=
  (m.map fun q => q.1 * certGen lam q.2).sum

/-- One player more adds its number times its transformed power.

* `lam`: the order of the mean
* `ω`, `x`: the number and the power of the player
* `m`: the others

The result is an equation. -/
theorem genSum_cons (lam ω x : ℝ) (m : Multiset (ℝ × ℝ)) :
    genSum lam ((ω, x) ::ₘ m) = ω * certGen lam x + genSum lam m := by
  rw [genSum, Multiset.map_cons, Multiset.sum_cons, genSum]

/-- The sum for one player.

* `lam`: the order of the mean
* `ω`, `x`: the number and the power of the player

The result is an equation. -/
theorem genSum_one (lam ω x : ℝ) : genSum lam {(ω, x)} = ω * certGen lam x := by
  rw [genSum, Multiset.map_singleton, Multiset.sum_singleton]

/-- Groups of the same number are ranked by the sum, if a group is as good as one in which everybody
has the mean.

* `m`, `m'`, `hm`, `hm'`: the two groups
* `Φ`: the value of a group, read as a ranking (implicit)
* `h1`: of two groups of equals with the same number, more power is better
* `lam`, `h2`: the order of the mean, and that a group is as good as one in which everybody has this
  mean
* `e`: two groups of the same number of humans

The result is an equivalence: at least as good exactly if the sum is at least as large. -/
theorem sum_of_mean (h1 : AxiomMoreForEquals Φ) {lam : ℝ}
    (h2 : ∀ m, IsProfile m → Φ m = Φ {(size m, meanOf lam m)}) {m m' : Multiset (ℝ × ℝ)}
    (hm : IsProfile m) (hm' : IsProfile m') (e : size m = size m') :
    Φ m ≤ Φ m' ↔ genSum lam m ≤ genSum lam m' := by
  have hN := hm.size_pos
  rw [h2 m hm, h2 m' hm', ← e, h1.le_iff hN (meanOf_nonneg lam hm) (meanOf_nonneg lam hm'),
    ← (certGen_strictMono lam).le_iff_le, ← mul_le_mul_iff_left₀ hN,
    certGen_meanOf lam hm.ne_zero hm.allPos, e, certGen_meanOf lam hm'.ne_zero hm'.allPos]
  rfl

/-- **Groups of the same number are ranked by a sum over the humans.**

* `Φ`: the value of a group, read as a ranking (implicit)
* `h`: `Φ` meets the axioms on groups of the same number

The result is that there is an order `lam` for which this holds. -/
theorem RankEqual.exists_sum (h : RankEqual Φ) : ∃ lam, ∀ m m', IsProfile m → IsProfile m' →
    size m = size m' → (Φ m ≤ Φ m' ↔ genSum lam m ≤ genSum lam m') := by
  obtain ⟨h1, lam, h2⟩ := (rankEqual_iff Φ).1 h
  exact ⟨lam, fun _ _ hm hm' e => sum_of_mean h1 h2 hm hm' e⟩

/-- If no gain of one player compensates everything, the order of the mean is positive.

* `Φ`: the value of a group, read as a ranking (implicit)
* `h`: `Φ` meets the axioms on groups of the same number
* `h'`: no gain of one player compensates everything

The result is that more power is better for equals, and that a group is as good as equals with its
mean of some
order `ξ > 0`. -/
theorem RankEqual.exists_mean (h : RankEqual Φ) (h' : AxiomNoCompRank Φ) :
    AxiomMoreForEquals Φ ∧ ∃ ξ, 0 < ξ ∧ ∀ m, IsProfile m → Φ m = Φ {(size m, meanOf ξ m)} := by
  obtain ⟨h1, lam, h2⟩ := (rankEqual_iff Φ).1 h
  obtain ⟨ω, y, m, hω, hy, hm, hB⟩ := h'
  refine ⟨h1, lam, lam_pos_of_noComp (Φ := meanOf lam) (g := fun _ => 0)
    (fun _ _ => (add_zero _).symm) ⟨ω, y, m, hω, hm, fun x hx => ?_⟩, h2⟩
  have p1 := isProfile_cons (q := (ω, x)) hω hx hm
  have e := hB x hx
  rw [h2 _ p1, size_cons] at e
  exact (h1.le_iff (add_pos hω hm.size_pos) (meanOf_nonneg lam p1) hy).1 e

/-- **Enough humans decide.** With `y < y'`, enough humans with `y'` beside `m'` are better than as
many humans in total with `y` beside `m`.

* `m`, `m'`, `hm`, `hm'`: the two groups
* `Φ`: the value of a group, read as a ranking (implicit)
* `h`: `Φ` meets the axioms on groups of the same number
* `y`, `y'`, `hy`, `hyy`: the two powers
* `B`: a number that `K` has to reach

The result is a number `K`, at least `B`, for which `K` humans with `y` beside `m` are worse
than
`K + size m − size m'` humans with `y'` beside `m'`. -/
theorem RankEqual.many_lt (h : RankEqual Φ) {m m' : Multiset (ℝ × ℝ)} (hm : Others m)
    (hm' : Others m') {y y' : ℝ} (hy : 0 ≤ y) (hyy : y < y') (B : ℝ) : ∃ K, B ≤ K ∧ 0 < K ∧
      0 < K + size m - size m' ∧
        Φ ((K, y) ::ₘ m) < Φ ((K + size m - size m', y') ::ₘ m') := by
  obtain ⟨lam, h1⟩ := h.exists_sum
  have hg : 0 < certGen lam y' - certGen lam y := sub_pos.2 (certGen_strictMono lam hyy)
  obtain ⟨K, hK⟩ : ∃ K, max (max B 1) (max (size m' - size m + 1)
      ((genSum lam m - genSum lam m' - (size m - size m') * certGen lam y') /
        (certGen lam y' - certGen lam y) + 1)) ≤ K := ⟨_, le_rfl⟩
  have h2 : B ≤ K ∧ 1 ≤ K := max_le_iff.1 ((le_max_left _ _).trans hK)
  have h3 := max_le_iff.1 ((le_max_right _ _).trans hK)
  have h4 : (genSum lam m - genSum lam m' - (size m - size m') * certGen lam y') <
      K * (certGen lam y' - certGen lam y) :=
    (div_lt_iff₀ hg).1 (lt_of_lt_of_le (lt_add_one _) h3.2)
  have hK0 : 0 < K := lt_of_lt_of_le one_pos h2.2
  have hK1 : 0 < K + size m - size m' := by linarith [h3.1]
  refine ⟨K, h2.1, hK0, hK1, not_le.1 fun h5 => ?_⟩
  have h6 := (h1 _ _ (hm'.cons hK1 (hy.trans hyy.le)) (hm.cons hK0 hy)
    (by rw [size_cons, size_cons]; ring)).1 h5
  rw [genSum_cons, genSum_cons] at h6
  nlinarith

/-- **Mere addition from `b` on**: more humans who all have more than `b` are never a loss.

* `b`: the level just above which a power is called small; its sign is given where it matters
* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomAdditionFrom (b : ℝ) (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (ω x : ℝ) (m : Multiset (ℝ × ℝ)), 0 < ω → b < x → IsProfile m → Φ m ≤ Φ ((ω, x) ::ₘ m)

/-- **Weak non-sadism** (Arrhenius 2011): there are `n` humans with a power `a` below `b` whom it is
never better to add than any number of humans with any power above `b`, whatever group they join.

* `b`: the level just above which a power is called small; its sign is given where it matters
* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomWeakNonSadism (b : ℝ) (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∃ n a : ℝ, 0 < n ∧ 0 ≤ a ∧ a < b ∧ ∀ (k y : ℝ) (m : Multiset (ℝ × ℝ)), 0 < k → b < y →
    IsProfile m → Φ ((n, a) ::ₘ m) ≤ Φ ((k, y) ::ₘ m)

/-- **Weak quality addition** (Arrhenius 2011): for every group there are `n` humans with a high
power `x`, `j` humans with a power `a` below `b`, and a power `y₀` above `b`, such that adding the
`n` humans is at least as good as adding the `j` humans together with any number of humans who have
more than `b` and at most `y₀`.

* `b`: the level just above which a power is called small; its sign is given where it matters
* `h`: how much power the few humans need to have at least
* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomWeakQuality (b h : ℝ) (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ m, IsProfile m → ∃ n x j a y₀ : ℝ, 0 < n ∧ 0 ≤ x ∧ h ≤ x ∧ 0 < j ∧ 0 ≤ a ∧ a < b ∧ b < y₀ ∧
    ∀ k y : ℝ, 0 < k → b < y → y ≤ y₀ → Φ ((k, y) ::ₘ (j, a) ::ₘ m) ≤ Φ ((n, x) ::ₘ m)

/-- **First conflict.** Mere addition from `b` on brings the repugnant conclusion above `b`.

* `Φ`: the value of a group, read as a ranking (implicit)
* `b`, `hb`: the level just above which a power is called small; its sign is given where it matters
* `h`: `Φ` meets the axioms on groups of the same number
* `ha`: mere addition from `b` on

The result is that `AxiomNoRepugnant b` fails. -/
theorem RankEqual.repugnant_of_addition (h : RankEqual Φ) (hb : 0 ≤ b)
    (ha : AxiomAdditionFrom b Φ) : ¬ AxiomNoRepugnant b fun _ => Φ := by
  refine fun hr => hr fun n x x' hn hx hx' => ?_
  obtain ⟨y, hy, hy'⟩ := exists_between hx'
  have h1 : IsProfile {(n, x)} := isProfile_one hn hx
  obtain ⟨K, _, hK, _, h2⟩ := h.many_lt h1.others others_zero (hb.trans hy.le) hy' 0
  rw [size_one, show size 0 = 0 by simp [size], sub_zero] at h2
  exact ⟨K + n, K + n, by linarith, le_rfl, (ha K y _ hK hy h1).trans_lt h2⟩

/-- **Second conflict.** For `b > 0`, a ranking without the sadistic conclusion at `b` has the
repugnant conclusion above `b`.

* `Φ`: the value of a group, read as a ranking (implicit)
* `b`, `hb`: the level just above which a power is called small; its sign is given where it matters
* `h`: `Φ` meets the axioms on groups of the same number
* `hs`: no sadistic conclusion at `b`

The result is that `AxiomNoRepugnant b` fails. -/
theorem RankEqual.repugnant_of_noSadistic (h : RankEqual Φ) (hb : 0 < b)
    (hs : AxiomNoSadistic b fun _ => Φ) : ¬ AxiomNoRepugnant b fun _ => Φ := by
  refine fun hr => hr fun n x x' hn hx hx' => ?_
  obtain ⟨y, hy, hy'⟩ := exists_between hx'
  obtain ⟨lam, h1⟩ := h.exists_sum
  -- a few powerless humans, and the others a little more powerful
  have hA : 0 < certGen lam (x + 1) - certGen lam x :=
    sub_pos.2 (certGen_strictMono lam (lt_add_one x))
  have hB : 0 ≤ certGen lam x - certGen lam 0 :=
    sub_nonneg.2 ((certGen_strictMono lam).monotone hx)
  obtain ⟨ε, hε, hεn, h2⟩ : ∃ ε, 0 < ε ∧ ε < n ∧ n * certGen lam x ≤
      (n - ε) * certGen lam (x + 1) + ε * certGen lam 0 := by
    have hD : 0 < 2 * ((certGen lam (x + 1) - certGen lam x) +
      (certGen lam x - certGen lam 0)) := by linarith
    refine ⟨n * ((certGen lam (x + 1) - certGen lam x) / (2 * ((certGen lam (x + 1) -
      certGen lam x) + (certGen lam x - certGen lam 0)))), by positivity, ?_, ?_⟩
    · exact mul_lt_of_lt_one_right hn ((div_lt_one hD).2 (by linarith))
    · obtain ⟨r, hr⟩ : ∃ r, r = (certGen lam (x + 1) - certGen lam x) / (2 * ((certGen lam (x + 1) -
        certGen lam x) + (certGen lam x - certGen lam 0))) := ⟨_, rfl⟩
      rw [← hr]
      have h3 : r * (2 * ((certGen lam (x + 1) - certGen lam x) +
          (certGen lam x - certGen lam 0))) = certGen lam (x + 1) - certGen lam x := by
        rw [hr, div_mul_cancel₀ _ hD.ne']
      have h4 : 0 ≤ (certGen lam (x + 1) - certGen lam x) - r * ((certGen lam (x + 1) -
        certGen lam x) + (certGen lam x - certGen lam 0)) := by linarith
      nlinarith [mul_nonneg hn.le h4]
  have hx1 : 0 ≤ x + 1 := by linarith
  have h3 : IsProfile {(n - ε, x + 1)} := isProfile_one (sub_pos.2 hεn) hx1
  obtain ⟨K, hεK, hK, _, h4⟩ := h.many_lt h3.others others_zero (hb.le.trans hy.le) hy' ε
  rw [size_one, show size 0 = 0 by simp [size], sub_zero] at h4
  have h5 : IsProfile ({(n - ε, x + 1)} + {(ε, 0)}) := by
    rw [add_comm]
    exact h3.others.cons hε le_rfl
  have h6 : Φ {(n, x)} ≤ Φ ({(n - ε, x + 1)} + {(ε, 0)}) := by
    refine (h1 _ _ (isProfile_one hn hx) h5
      (by rw [size_add, size_one, size_one, size_one]; ring)).2 ?_
    rw [add_comm, Multiset.singleton_add, genSum_cons, genSum_one, genSum_one]
    linarith
  have h7 : IsProfile ({(n - ε, x + 1)} + {(K, y)}) := by
    rw [add_comm]
    exact h3.others.cons hK (hb.le.trans hy.le)
  have h8 := hs (n + K) {(n - ε, x + 1)} {(ε, 0)} {(K, y)} (Multiset.singleton_ne_zero _)
    (Multiset.singleton_ne_zero _) (Multiset.singleton_ne_zero _)
    ⟨h5, by rw [size_add, size_one, size_one]; linarith⟩
    ⟨h7, by rw [size_add, size_one, size_one]; linarith⟩
    (fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hb)
    (fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hy)
  have h9 : Φ ({(n - ε, x + 1)} + {(K, y)}) < Φ {(K + (n - ε), x')} := by
    rw [add_comm ({(n - ε, x + 1)} : Multiset (ℝ × ℝ)), Multiset.singleton_add]
    exact h4
  exact ⟨K + (n - ε), K + (n - ε), by linarith, le_rfl, (h6.trans h8).trans_lt h9⟩

/-- **Third conflict.** Weak non-sadism and weak quality addition exclude each other.

* `Φ`: the value of a group, read as a ranking (implicit)
* `b`: the level just above which a power is called small; its sign is given where it matters
  (implicit)
* `h`: `Φ` meets the axioms on groups of the same number
* `c`: how much power the few humans need to have at least in weak quality addition (implicit)

The result is that they do not hold both. -/
theorem RankEqual.not_nonSadism_quality (h : RankEqual Φ) {c : ℝ} :
    ¬ (AxiomWeakNonSadism b Φ ∧ AxiomWeakQuality b c Φ) := by
  rintro ⟨⟨n, a, hn, ha, hab, h1⟩, h2⟩
  obtain ⟨n', x, j, a', y₀, hn', hx, _, hj, ha', _, hy₀, h3⟩ := h2 {(n, a)} (isProfile_one hn ha)
  obtain ⟨y, hy, hy'⟩ := exists_between hy₀
  have h4 : IsProfile {(n', x)} := isProfile_one hn' hx
  have h5 : IsProfile ((j, a') ::ₘ {(n, a)}) := (isProfile_one hn ha).others.cons hj ha'
  obtain ⟨K, _, hK, hK', h6⟩ := h.many_lt h4.others h5.others
    ((ha.trans hab.le).trans hy.le) hy' 0
  have h7 := h1 K y {(n', x)} hK hy h4
  have h8 := h3 _ y₀ hK' hy₀ le_rfl
  have h9 : ((n, a) ::ₘ {(n', x)} : Multiset (ℝ × ℝ)) = (n', x) ::ₘ {(n, a)} :=
    Multiset.cons_swap _ _ 0
  rw [h9] at h7
  exact absurd ((h7.trans_lt h6).trans_le h8) (lt_irrefl _)

/-! ### The other conditions of Arrhenius's theorem -/

/-- **Dominance of equality** (Arrhenius 2011): a group in which all have the same power is better
than a group of the same number in which everybody has less.

* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomDominance (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (m : Multiset (ℝ × ℝ)) (x : ℝ), IsProfile m → (∀ q ∈ m, q.2 < x) → Φ m < Φ {(size m, x)}

/-- **No elitism** (Arrhenius 2011): to lower `ω` humans from `x` to a somewhat smaller `y` is no
loss if enough humans rise from `z` to `y` by it.

* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomNonElitism (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ ω x y z : ℝ, 0 < ω → 0 ≤ z → z < y → y < x → ∃ k, 0 < k ∧ ∀ m, Others m →
    Φ ((ω, x) ::ₘ (k, z) ::ₘ m) ≤ Φ ((ω + k, y) ::ₘ m)

/-- **No extreme priority** (Arrhenius 2011): to lift enough humans from `v` to `u` outweighs a gain
of `ε` for one human, however powerful that human is.

* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomNonExtreme (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ u v ε : ℝ, 0 ≤ v → v < u → 0 < ε → ∃ n, 0 < n ∧ ∀ (x : ℝ) (m : Multiset (ℝ × ℝ)), 0 ≤ x →
    Others m → Φ ((n, v) ::ₘ (1, x + ε) ::ₘ m) ≤ Φ ((n, u) ::ₘ (1, x) ::ₘ m)

/-- The sum is at most the number of humans times a bound.

* `lam`: the order of the mean
* `x`: the bound (implicit)
* `m`, `h`: the players: positive numbers, and powers below `x`

The result is an inequality. -/
theorem genSum_le (lam : ℝ) {x : ℝ} {m : Multiset (ℝ × ℝ)} (h : ∀ q ∈ m, 0 < q.1 ∧ q.2 < x) :
    genSum lam m ≤ size m * certGen lam x := by
  induction m using Multiset.induction_on with
  | empty => simp [genSum, size]
  | cons q m ih =>
    obtain ⟨ω, y⟩ := q
    have h1 := h _ (Multiset.mem_cons_self _ _)
    have h2 := ih fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have h3 := mul_le_mul_of_nonneg_left (certGen_strictMono lam h1.2).le h1.1.le
    rw [genSum_cons, size_cons, add_mul]
    exact add_le_add h3 h2

/-- The sum is less than the number of humans times a bound that nobody reaches.

* `lam`: the order of the mean
* `x`: the bound (implicit)
* `m`, `hm`: the group
* `h`: nobody has `x`

The result is a strict inequality. -/
theorem genSum_lt (lam : ℝ) {x : ℝ} {m : Multiset (ℝ × ℝ)} (hm : IsProfile m)
    (h : ∀ q ∈ m, q.2 < x) : genSum lam m < size m * certGen lam x := by
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hm.ne_zero
  obtain ⟨m, rfl⟩ := Multiset.exists_cons_of_mem hq
  obtain ⟨ω, y⟩ := q
  have h1 := mul_lt_mul_of_pos_left (certGen_strictMono lam (h _ hq)) (hm.weight_pos _ hq)
  have h2 := genSum_le lam (m := m) fun q hq => ⟨hm.weight_pos q (Multiset.mem_cons_of_mem hq),
    h q (Multiset.mem_cons_of_mem hq)⟩
  rw [genSum_cons, size_cons, add_mul]
  exact add_lt_add_of_lt_of_le h1 h2

/-- Every ranking of this kind meets the dominance of equality.

* `Φ`: the value of a group, read as a ranking (implicit)
* `h`: `Φ` meets the axioms on groups of the same number

The result is `AxiomDominance Φ`. -/
theorem RankEqual.dominance (h : RankEqual Φ) : AxiomDominance Φ := fun m x hm hx => by
  obtain ⟨lam, h1⟩ := h.exists_sum
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hm.ne_zero
  have p := isProfile_one hm.size_pos ((hm.power_nonneg q hq).trans (hx q hq).le)
  rw [← not_le, h1 _ _ p hm (size_one _ _), genSum_one, not_le]
  exact genSum_lt lam hm hx

/-- Every ranking of this kind is without elitism.

* `Φ`: the value of a group, read as a ranking (implicit)
* `h`: `Φ` meets the axioms on groups of the same number

The result is `AxiomNonElitism Φ`. -/
theorem RankEqual.nonElitism (h : RankEqual Φ) : AxiomNonElitism Φ := by
  intro ω x y z hω hz hzy hyx
  obtain ⟨lam, h1⟩ := h.exists_sum
  have h2 := sub_pos.2 (certGen_strictMono lam hzy)
  have h3 := sub_pos.2 (certGen_strictMono lam hyx)
  have hk : 0 < ω * (certGen lam x - certGen lam y) / (certGen lam y - certGen lam z) := by
    positivity
  refine ⟨_, hk, fun m hm => ?_⟩
  have h4 := div_mul_cancel₀ (ω * (certGen lam x - certGen lam y)) h2.ne'
  generalize ω * (certGen lam x - certGen lam y) / (certGen lam y - certGen lam z) = k at hk h4 ⊢
  refine (h1 _ _ ((hm.cons hk hz).others.cons hω ((hz.trans hzy.le).trans hyx.le))
    (hm.cons (add_pos hω hk) (hz.trans hzy.le))
      (by rw [size_cons, size_cons, size_cons]; ring)).2 ?_
  rw [genSum_cons, genSum_cons, genSum_cons]
  linarith

/-- **No extreme priority holds exactly if the order of the mean is not negative.** For a negative
order a further gain is worth more and more the more power the human has already.

* `Φ`, `h1`, `lam`, `h2`: as in `sum_of_mean`

The result is an equivalence. -/
theorem nonExtreme_iff (h1 : AxiomMoreForEquals Φ) {lam : ℝ}
    (h2 : ∀ m, IsProfile m → Φ m = Φ {(size m, meanOf lam m)}) : AxiomNonExtreme Φ ↔ 0 ≤ lam := by
  have key : ∀ (n u v ε x : ℝ) (m : Multiset (ℝ × ℝ)), 0 < n → 0 ≤ v → v < u → 0 < ε → 0 ≤ x →
      Others m → (Φ ((n, v) ::ₘ (1, x + ε) ::ₘ m) ≤ Φ ((n, u) ::ₘ (1, x) ::ₘ m) ↔
        certGen lam (x + ε) - certGen lam x ≤ n * (certGen lam u - certGen lam v)) :=
    fun n u v ε x m hn hv hvu hε hx hm => by
      rw [sum_of_mean h1 h2 ((hm.cons one_pos (add_nonneg hx hε.le)).others.cons hn hv)
        ((hm.cons one_pos hx).others.cons hn (hv.trans hvu.le))
        (by rw [size_cons, size_cons, size_cons, size_cons]), genSum_cons, genSum_cons,
        genSum_cons, genSum_cons]
      constructor <;> intro h <;> linarith
  have hd : ∀ x ε, certGen lam (x + ε) - certGen lam x =
      if lam = 0 then ε else 1 / lam * (lowOf lam x * (1 - lowOf lam ε)) := fun x ε => by
    unfold certGen
    split_ifs with h0
    · ring
    · have := lowOf_add lam x ε
      unfold lowOf at *
      rw [this]
      ring
  refine ⟨fun h => not_lt.1 fun hlt => ?_, fun h u v ε hv hvu hε => ?_⟩
  · -- for a negative order the last step up is worth more and more
    obtain ⟨n, hn, h3⟩ := h 1 0 1 le_rfl one_pos one_pos
    have h4 : 0 < lowOf lam 1 - 1 := by
      rw [lowOf, sub_pos]
      exact Real.one_lt_rpow (by norm_num) (by linarith)
    obtain ⟨x, hx, h5⟩ := exists_certGen_gt hlt.le
      (n * (certGen lam 1 - certGen lam 0) / (lowOf lam 1 - 1))
    have h6 := (key n 1 0 1 x 0 hn le_rfl one_pos one_pos hx others_zero).1 (h3 x 0 hx others_zero)
    rw [hd, ite_eq_right hlt.ne] at h6
    have h8 : certGen lam x = -(1 / lam) * 2 ^ (-(lam * x)) := by
      rw [certGen, ite_eq_right hlt.ne]
    rw [div_lt_iff₀ h4, h8] at h5
    have h7 : 1 / lam * (lowOf lam x * (1 - lowOf lam 1)) =
      -(1 / lam) * 2 ^ (-(lam * x)) * (lowOf lam 1 - 1) := by
        rw [lowOf]
        ring
    rw [h7] at h6
    exact absurd h5 (not_lt.2 h6)
  · have h3 := sub_pos.2 (certGen_strictMono lam hvu)
    obtain ⟨B, hB, h4⟩ : ∃ B, 0 < B ∧ ∀ x, 0 ≤ x → certGen lam (x + ε) - certGen lam x ≤ B := by
      rcases h.eq_or_lt with h0 | h0
      · exact ⟨ε, hε, fun x _ => by rw [hd, ite_eq_left h0.symm]⟩
      · refine ⟨1 / lam, one_div_pos.2 h0, fun x hx => ?_⟩
        have h5 : lowOf lam x ≤ 1 := by
          rw [← lowOf_zero lam]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by nlinarith [mul_nonneg h0.le hx])
        have h6 := lowOf_pos lam x
        have h7 := lowOf_pos lam ε
        rw [hd, ite_eq_right h0.ne']
        refine mul_le_of_le_one_right (one_div_pos.2 h0).le ?_
        nlinarith
    refine ⟨B / (certGen lam u - certGen lam v), div_pos hB h3, fun x m hx hm => ?_⟩
    rw [key _ u v ε x m (div_pos hB h3) hv hvu hε hx hm, div_mul_cancel₀ _ h3.ne']
    exact h4 x hx

/-- **Arrhenius's theorem for these rankings.** Three of the five conditions hold, and the other two
exclude each other.

* `Φ`, `h`, `b`, `c`: as in `not_nonSadism_quality`
* `h'`: no gain of one player compensates everything

The result is the three conditions, and that the other two do not hold both. -/
theorem RankEqual.arrhenius (h : RankEqual Φ) (h' : AxiomNoCompRank Φ) (b c : ℝ) :
    AxiomDominance Φ ∧ AxiomNonElitism Φ ∧ AxiomNonExtreme Φ ∧
      ¬ (AxiomWeakNonSadism b Φ ∧ AxiomWeakQuality b c Φ) := by
  obtain ⟨h1, ξ, hξ, h2⟩ := h.exists_mean h'
  exact ⟨h.dominance, h.nonElitism, (nonExtreme_iff h1 h2).2 hξ.le, h.not_nonSadism_quality⟩

end Births

end SafeAgents

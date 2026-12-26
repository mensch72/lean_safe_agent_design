import Trial.Power.BirthsNumbersLists

/-!
# The versions with a critical level, by axioms on a ranking

A version with a critical level breaks (P3), "a common gain counts in full"
(`Trial/Power/BirthsMoment.lean`, `not_level`). So here the value `Φ` only ranks groups, and the
axioms speak of comparisons.

* `RankEqual`: five axioms on groups of the same number of humans: a player can be split; a further
  player, or a common gain, does not change a comparison; equals with more power are better; for
  every group some group of equals of the same number is as good.
* `rankEqual_iff`: they hold exactly if each group is as good as equally many equals who all have
  its mean `meanOf lam`. So a ranking can still decide freely how groups of equals of different
  numbers compare, and nothing else.
* `critical_iff`: with no compensation and a **critical level** `c` (people born with the power `c`
  change nothing, whoever lives) the ranking is that of `∑ ω (2^(−ξ c) − 2^(−ξ x))` for some
  `ξ > 0`: the version `vLevel ξ c`.
* `critical_unique`: the ranking determines `ξ` and `c`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

/-! ### The axioms on a ranking -/

/-- **A common gain does not change the comparison** of two groups of the same number of humans.

* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomShiftEqual (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (t : ℝ) (m m' : Multiset (ℝ × ℝ)), 0 ≤ t → IsProfile m → IsProfile m' → size m = size m' →
    (Φ (raise t m) ≤ Φ (raise t m') ↔ Φ m ≤ Φ m')

/-- **Equals with more power are better**, for the same number of humans.

* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomMoreForEquals (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ N x y : ℝ, 0 < N → 0 ≤ x → x < y → Φ {(N, x)} < Φ {(N, y)}

/-- **Every group has an equal power**: some power is such that equally many humans who all have it
are as good as the group.

* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomEqualPower (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ m, IsProfile m → ∃ x, 0 ≤ x ∧ Φ {(size m, x)} = Φ m

/-- **The axioms on a ranking that say nothing on births and deaths.**

* `Φ`: the value of a group, read as a ranking

The result is a proposition, the conjunction of the fields. -/
structure RankEqual (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop where
  /-- a player counts as two players with the same power -/
  split : AxiomSplit Φ
  /-- a further player does not change a comparison for equal numbers -/
  sep : AxiomSepEqual Φ
  /-- a common gain does not change a comparison for equal numbers -/
  shift : AxiomShiftEqual Φ
  /-- equals with more power are better -/
  more : AxiomMoreForEquals Φ
  /-- every group has an equal power -/
  equal : AxiomEqualPower Φ

/-- **No compensation, for a ranking**: for some group and some further player, the gain of this
player alone is never worth more than one fixed power for all.

* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomNoCompRank (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∃ (ω y : ℝ) (m : Multiset (ℝ × ℝ)), 0 < ω ∧ 0 ≤ y ∧ IsProfile m ∧
    ∀ x : ℝ, 0 ≤ x → Φ ((ω, x) ::ₘ m) ≤ Φ {(ω + size m, y)}

/-- **`c` is a critical level**: people born with the power `c` change nothing, whoever lives.

* `c`: the level
* `Φ`: the value of a group, read as a ranking

The result is a proposition; it is `IsLevel` without the number of all humans. -/
def IsCritical (c : ℝ) (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (ω : ℝ) (m : Multiset (ℝ × ℝ)), 0 < ω → IsProfile m → Φ ((ω, c) ::ₘ m) = Φ m

/-! ### The equal power -/

/-- The mean of a profile is at least 0.

* `lam`: the parameter
* `m`, `hm`: the profile

The result is an inequality. -/
theorem meanOf_nonneg (lam : ℝ) {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) : 0 ≤ meanOf lam m :=
  (isMean_meanOf lam).le_of_forall hm.ne_zero hm.allPos hm.power_nonneg

/-- **The equal power of a group**: the power that equally many equals would have to have to be as
good as the group.

* `Φ`: the value of a group, read as a ranking
* `m`: the group

The result is a power; 0 if there is none, which the axioms exclude for profiles. -/
noncomputable def equalPower (Φ : Multiset (ℝ × ℝ) → ℝ) (m : Multiset (ℝ × ℝ)) : ℝ :=
  open Classical in
  if h : ∃ x, 0 ≤ x ∧ Φ {(size m, x)} = Φ m then Classical.choose h else 0

/-- Among equals of the same number, more power and a higher rank are the same.

* `Φ`, `h`: a ranking in which equals with more power are better
* `N`, `hN`: the number
* `x`, `y`, `hx`, `hy`: two powers of at least 0

The result is an equivalence. -/
theorem AxiomMoreForEquals.le_iff {Φ : Multiset (ℝ × ℝ) → ℝ} (h : AxiomMoreForEquals Φ) {N : ℝ}
    (hN : 0 < N) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : Φ {(N, x)} ≤ Φ {(N, y)} ↔ x ≤ y := by
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · by_contra hlt
    exact absurd hle (not_le.2 (h N y x hN hy (not_le.1 hlt)))
  · rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (h N x y hN hx hlt).le

namespace RankEqual

variable {Φ : Multiset (ℝ × ℝ) → ℝ}

/-- What the equal power is.

* `Φ`, `h`: a ranking with the five axioms
* `m`, `hm`: a group

The result is that it is at least 0, and that equally many equals who have it are as good. -/
theorem equalPower_spec (h : RankEqual Φ) {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) :
    0 ≤ equalPower Φ m ∧ Φ {(size m, equalPower Φ m)} = Φ m := by
  classical
  have hx := h.equal m hm
  rw [equalPower, dite_eq_left hx]
  exact Classical.choose_spec hx

/-- For equal numbers, the equal power ranks as `Φ` does.

* `Φ`, `h`: a ranking with the five axioms
* `m`, `m'`, `hm`, `hm'`, `e`: two groups of the same number of humans

The result is an equivalence. -/
theorem equalPower_le_iff (h : RankEqual Φ) {m m' : Multiset (ℝ × ℝ)} (hm : IsProfile m)
    (hm' : IsProfile m') (e : size m = size m') :
    equalPower Φ m ≤ equalPower Φ m' ↔ Φ m ≤ Φ m' := by
  obtain ⟨h1, h2⟩ := h.equalPower_spec hm
  obtain ⟨h3, h4⟩ := h.equalPower_spec hm'
  rw [← h.more.le_iff (size_pos' hm.ne_zero hm.allPos) h1 h3, h2, e, h4]

/-- The equal power is determined by the rank.

* `Φ`, `h`: a ranking with the five axioms
* `m`, `hm`: a group
* `x`, `hx`: a power of at least 0
* `e`: equally many equals who have it are as good

The result is `equalPower Φ m = x`. -/
theorem equalPower_eq (h : RankEqual Φ) {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) {x : ℝ}
    (hx : 0 ≤ x) (e : Φ {(size m, x)} = Φ m) : equalPower Φ m = x := by
  obtain ⟨h1, h2⟩ := h.equalPower_spec hm
  have hN := size_pos' hm.ne_zero hm.allPos
  exact le_antisymm ((h.more.le_iff hN h1 hx).1 (h2.trans e.symm).le)
    ((h.more.le_iff hN hx h1).1 (e.trans h2.symm).le)

/-- **The equal power is a value with the three axioms of `equalNumbers_iff`.**

* `Φ`, `h`: a ranking with the five axioms

The result is `EqualNumbers (equalPower Φ)`. -/
theorem equalNumbers (h : RankEqual Φ) : EqualNumbers (equalPower Φ) := by
  refine ⟨fun ω ω' x m hm => ?_, fun q m m' hq hq' hm hm' e => ?_, fun c m hc hm => ?_⟩
  · have hω : 0 < ω := hm.weight_pos (ω, x) (Multiset.mem_cons_self _ _)
    have hω' : 0 < ω' := hm.weight_pos (ω', x)
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have hx : 0 ≤ x := hm.power_nonneg (ω, x) (Multiset.mem_cons_self _ _)
    have hp : IsProfile ((ω + ω', x) ::ₘ m) :=
      ⟨Multiset.cons_ne_zero, Multiset.forall_mem_cons.2 ⟨add_pos hω hω', fun r hr =>
          hm.weight_pos r (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))⟩,
        Multiset.forall_mem_cons.2 ⟨hx, fun r hr =>
          hm.power_nonneg r (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))⟩⟩
    obtain ⟨h1, h2⟩ := h.equalPower_spec hm
    refine h.equalPower_eq hp h1 ?_
    rw [h.split ω ω' x m hm, ← h2, size_cons, size_cons, size_cons, add_assoc]
  · rw [h.equalPower_le_iff (isProfile_cons hq hq' hm) (isProfile_cons hq hq' hm')
        (by rw [show size (q ::ₘ m) = q.1 + size m from size_cons q.1 q.2 m,
          show size (q ::ₘ m') = q.1 + size m' from size_cons q.1 q.2 m', e]),
      h.equalPower_le_iff hm hm' e]
    exact h.sep q m m' hq hq' hm hm' e
  · obtain ⟨h1, h2⟩ := h.equalPower_spec hm
    have hN := size_pos' hm.ne_zero hm.allPos
    have p1 := isProfile_one hN h1
    have hp : IsProfile (raise c m) := isProfile_raise hm.ne_zero hm.weight_pos fun q hq =>
      add_nonneg (hm.power_nonneg q hq) hc
    refine h.equalPower_eq hp (add_nonneg h1 hc) ?_
    have e1 : ({(size m, equalPower Φ m + c)} : Multiset (ℝ × ℝ)) =
        raise c {(size m, equalPower Φ m)} := by rw [raise, Multiset.map_singleton]
    rw [size_raise, e1]
    exact le_antisymm ((h.shift c _ _ hc p1 hm (size_one _ _)).2 h2.le)
      ((h.shift c _ _ hc hm p1 (size_one _ _).symm).2 h2.ge)

end RankEqual

/-- **What a ranking can still decide about births and deaths**: how groups of equals of different
numbers compare, and nothing else.

* `Φ`: the value of a group, read as a ranking

The result is the equivalence: the five axioms hold exactly if equals with more power are better,
and if, for some `lam`, every group is as good as equally many equals with its mean. -/
theorem rankEqual_iff (Φ : Multiset (ℝ × ℝ) → ℝ) :
    RankEqual Φ ↔ AxiomMoreForEquals Φ ∧
      ∃ lam, ∀ m, IsProfile m → Φ m = Φ {(size m, meanOf lam m)} := by
  constructor
  · intro h
    obtain ⟨lam, g, hg⟩ := (equalNumbers_iff _).1 h.equalNumbers
    refine ⟨h.more, lam, fun m hm => ?_⟩
    have hN := size_pos' hm.ne_zero hm.allPos
    have p0 := isProfile_one hN le_rfl
    have e0 := hg _ p0
    rw [h.equalPower_eq p0 le_rfl (by rw [size_one]), (isMean_meanOf lam).one _ _ hN, size_one,
      zero_add] at e0
    have e1 := hg m hm
    rw [← e0, add_zero] at e1
    rw [← e1, (h.equalPower_spec hm).2]
  · rintro ⟨hmore, lam, h⟩
    have hM := isMean_meanOf lam
    -- for equal numbers the ranking is that of the mean
    have key : ∀ {m m' : Multiset (ℝ × ℝ)}, IsProfile m → IsProfile m' → size m = size m' →
        (Φ m ≤ Φ m' ↔ meanOf lam m ≤ meanOf lam m') := fun {m m'} hm hm' e => by
      rw [h m hm, h m' hm', e, hmore.le_iff (size_pos' hm'.ne_zero hm'.allPos)
        (meanOf_nonneg lam hm) (meanOf_nonneg lam hm')]
    refine ⟨fun ω ω' x m hm => ?_, fun q m m' hq hq' hm hm' e => ?_,
      fun t m m' ht hm hm' e => ?_, hmore, fun m hm => ⟨_, meanOf_nonneg lam hm, (h m hm).symm⟩⟩
    · have hω : 0 < ω := hm.weight_pos (ω, x) (Multiset.mem_cons_self _ _)
      have hω' : 0 < ω' := hm.weight_pos (ω', x)
        (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hx : 0 ≤ x := hm.power_nonneg (ω, x) (Multiset.mem_cons_self _ _)
      have hw : AllPos m := fun r hr =>
        hm.weight_pos r (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))
      have hp : IsProfile ((ω + ω', x) ::ₘ m) :=
        ⟨Multiset.cons_ne_zero, allPos_cons (q := (ω + ω', x)) (add_pos hω hω') hw,
          Multiset.forall_mem_cons.2 ⟨hx, fun r hr =>
            hm.power_nonneg r (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))⟩⟩
      rw [h _ hp, h _ hm, hM.split _ _ _ _ hω hω' hw, size_cons, size_cons, size_cons, add_assoc]
    · rw [key (isProfile_cons hq hq' hm) (isProfile_cons hq hq' hm')
        (by rw [show size (q ::ₘ m) = q.1 + size m from size_cons q.1 q.2 m,
          show size (q ::ₘ m') = q.1 + size m' from size_cons q.1 q.2 m', e]), key hm hm' e]
      exact hM.sep _ _ _ hq hm.ne_zero hm'.ne_zero hm.allPos hm'.allPos e
    · have p : ∀ {n : Multiset (ℝ × ℝ)}, IsProfile n → IsProfile (raise t n) := fun {n} hn =>
        isProfile_raise hn.ne_zero hn.weight_pos fun q hq => add_nonneg (hn.power_nonneg q hq) ht
      rw [key (p hm) (p hm') (by rw [size_raise, size_raise, e]), key hm hm' e,
        hM.raise _ _ hm.ne_zero hm.allPos, hM.raise _ _ hm'.ne_zero hm'.allPos,
        add_le_add_iff_right]

/-! ### The critical level -/

/-- **The sum above the level `c`**: `∑_h ω_h (f(x_h) − f(c))`, with the generator `f` of the mean,
`f(x) = x` for `lam = 0` and `f(x) = −(1/lam) 2^(−lam x)` otherwise.

* `lam`, `c`: the parameter and the level
* `m`: the group

The result is a real number. -/
noncomputable def aboveLevel (lam c : ℝ) (m : Multiset (ℝ × ℝ)) : ℝ :=
  (m.map fun q => q.1 * (certGen lam q.2 - certGen lam c)).sum

/-- The sum above the level, by the mean.

* `lam`, `c`: the parameter and the level
* `m`, `hne`, `hm`: the group

The result is an equation. -/
theorem aboveLevel_eq (lam c : ℝ) {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hm : AllPos m) :
    aboveLevel lam c m = (certGen lam (meanOf lam m) - certGen lam c) * size m := by
  rw [sub_mul, certGen_meanOf lam hne hm, aboveLevel]
  clear hne hm
  induction m using Multiset.induction_on with
  | empty => simp [size]
  | cons q m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons,
      show size (q ::ₘ m) = q.1 + size m from size_cons q.1 q.2 m]
    ring

/-- **A ranking with a critical level is that of the sum above the level.**

* `Φ`: the value of a group, read as a ranking
* `c`, `hc`: the level, at least 0

The result is the equivalence: the five axioms and "people born with the power `c` change nothing"
hold exactly if, for some `lam`, groups of all sizes are ranked by `aboveLevel lam c`. -/
theorem level_iff (Φ : Multiset (ℝ × ℝ) → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (RankEqual Φ ∧ IsCritical c Φ) ↔ ∃ lam, ∀ m m', IsProfile m → IsProfile m' →
      (Φ m ≤ Φ m' ↔ aboveLevel lam c m ≤ aboveLevel lam c m') := by
  -- people with the power `c` do not count in the sum
  have none : ∀ (lam ω : ℝ) (m : Multiset (ℝ × ℝ)),
      aboveLevel lam c ((ω, c) ::ₘ m) = aboveLevel lam c m := fun lam ω m => by
    rw [aboveLevel, Multiset.map_cons, Multiset.sum_cons, sub_self, mul_zero, zero_add, aboveLevel]
  constructor
  · rintro ⟨h, hL⟩
    obtain ⟨hmore, lam, hΦ⟩ := (rankEqual_iff Φ).1 h
    -- groups of the same number of humans
    have key : ∀ {m m' : Multiset (ℝ × ℝ)}, IsProfile m → IsProfile m' → size m = size m' →
        (Φ m ≤ Φ m' ↔ aboveLevel lam c m ≤ aboveLevel lam c m') := fun {m m'} hm hm' e => by
      have hN := size_pos' hm'.ne_zero hm'.allPos
      rw [hΦ m hm, hΦ m' hm', e, hmore.le_iff hN (meanOf_nonneg lam hm) (meanOf_nonneg lam hm'),
        aboveLevel_eq lam c hm.ne_zero hm.allPos, aboveLevel_eq lam c hm'.ne_zero hm'.allPos, e,
        mul_le_mul_iff_left₀ hN, sub_le_sub_iff_right, (certGen_strictMono lam).le_iff_le]
    refine ⟨lam, fun m m' hm hm' => ?_⟩
    -- the smaller group is filled up with people at the level
    rcases lt_trichotomy (size m) (size m') with h1 | h1 | h1
    · have hd := sub_pos.2 h1
      have p := isProfile_cons (q := (size m' - size m, c)) hd hc hm
      rw [← hL _ m hd hm, key p hm' (by rw [size_cons, sub_add_cancel]), none]
    · exact key hm hm' h1
    · have hd := sub_pos.2 h1
      have p := isProfile_cons (q := (size m - size m', c)) hd hc hm'
      rw [← hL _ m' hd hm', key hm p (by rw [size_cons, sub_add_cancel]), none]
  · rintro ⟨lam, h⟩
    have heq : ∀ {m m' : Multiset (ℝ × ℝ)}, IsProfile m → IsProfile m' →
        aboveLevel lam c m = aboveLevel lam c m' → Φ m = Φ m' := fun {m m'} hm hm' e =>
      le_antisymm ((h m m' hm hm').2 e.le) ((h m' m hm' hm).2 e.ge)
    refine ⟨(rankEqual_iff Φ).2 ⟨fun N x y hN hx hxy => ?_, lam, fun m hm => ?_⟩,
      fun ω m hω hm => heq (isProfile_cons (q := (ω, c)) hω hc hm) hm (none lam ω m)⟩
    · rw [← not_le, h _ _ (isProfile_one hN (hx.trans hxy.le)) (isProfile_one hN hx), aboveLevel,
        aboveLevel, Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_singleton,
        Multiset.sum_singleton, mul_le_mul_iff_right₀ hN, sub_le_sub_iff_right,
        (certGen_strictMono lam).le_iff_le, not_le]
      exact hxy
    · have hN := size_pos' hm.ne_zero hm.allPos
      have p := isProfile_one hN (meanOf_nonneg lam hm)
      refine heq hm p ?_
      rw [aboveLevel_eq lam c hm.ne_zero hm.allPos, aboveLevel, Multiset.map_singleton,
        Multiset.sum_singleton, mul_comm]

/-- For `ξ > 0` the sum above the level is the negative loss, divided by `ξ`.

* `ξ`, `hξ`: the exponent
* `c`: the level
* `m`: the group

The result is an equation; `loss ξ (lowOf ξ c) m = ∑ ω (2^(−ξ x) − 2^(−ξ c))`. -/
theorem aboveLevel_loss {ξ : ℝ} (hξ : 0 < ξ) (c : ℝ) (m : Multiset (ℝ × ℝ)) :
    aboveLevel ξ c m = -(1 / ξ) * loss ξ (lowOf ξ c) m := by
  rw [aboveLevel, loss, ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
  rw [certGen, certGen, ite_eq_right hξ.ne', ite_eq_right hξ.ne', lowOf, lowOf]
  ring

/-- **The versions with a critical level, by axioms.** The five axioms on groups of the same number
of humans, no compensation, and the critical level `c`.

* `Φ`: the value of a group, read as a ranking
* `c`, `hc`: the level, at least 0

The result is the equivalence: they hold exactly if, for some `ξ > 0`, groups of all sizes are
ranked by `∑ ω (2^(−ξ x) − 2^(−ξ c))`, less being more; this is the ranking of `vLevel ξ c`. -/
theorem critical_iff (Φ : Multiset (ℝ × ℝ) → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (RankEqual Φ ∧ AxiomNoCompRank Φ ∧ IsCritical c Φ) ↔ ∃ ξ, 0 < ξ ∧
      ∀ m m', IsProfile m → IsProfile m' →
        (Φ m ≤ Φ m' ↔ loss ξ (lowOf ξ c) m' ≤ loss ξ (lowOf ξ c) m) := by
  have turn : ∀ {ξ : ℝ}, 0 < ξ → ∀ m m' : Multiset (ℝ × ℝ),
      (aboveLevel ξ c m ≤ aboveLevel ξ c m' ↔ loss ξ (lowOf ξ c) m' ≤ loss ξ (lowOf ξ c) m) :=
    fun {ξ} hξ m m' => by
      rw [aboveLevel_loss hξ, aboveLevel_loss hξ,
        mul_le_mul_left_of_neg (neg_neg_of_pos (one_div_pos.2 hξ))]
  constructor
  · rintro ⟨h, ⟨ω, y, m, hω, hy, hm, hB⟩, hL⟩
    obtain ⟨lam, hl⟩ := (level_iff Φ hc).1 ⟨h, hL⟩
    -- the gain of one player alone moves the mean only up to `y`
    have hpos : 0 < lam := by
      refine lam_pos_of_noComp (Φ := meanOf lam) (g := fun _ => 0) (fun _ _ => (add_zero _).symm)
        ⟨ω, y, m, hω, hm, fun x hx => ?_⟩
      have p1 := isProfile_cons (q := (ω, x)) hω hx hm
      have hN : 0 < ω + size m := add_pos hω (size_pos' hm.ne_zero hm.allPos)
      have p2 := isProfile_one hN hy
      have e := (hl _ _ p1 p2).1 (hB x hx)
      rw [aboveLevel_eq lam c p1.ne_zero p1.allPos, aboveLevel_eq lam c p2.ne_zero p2.allPos,
        (isMean_meanOf lam).one _ _ hN, size_one, size_cons, mul_le_mul_iff_left₀ hN,
        sub_le_sub_iff_right, (certGen_strictMono lam).le_iff_le] at e
      exact e
    exact ⟨lam, hpos, fun m m' hm hm' => (hl m m' hm hm').trans (turn hpos m m')⟩
  · rintro ⟨ξ, hξ, h⟩
    have hl : ∀ m m', IsProfile m → IsProfile m' →
        (Φ m ≤ Φ m' ↔ aboveLevel ξ c m ≤ aboveLevel ξ c m') := fun m m' hm hm' =>
      (h m m' hm hm').trans (turn hξ m m').symm
    obtain ⟨h1, h2⟩ := (level_iff Φ hc).2 ⟨ξ, hl⟩
    have p0 := isProfile_one one_pos (le_refl (0 : ℝ))
    refine ⟨h1, ⟨1, 1 / ξ, {(1, 0)}, one_pos, (one_div_pos.2 hξ).le, p0, fun x hx => ?_⟩, h2⟩
    have p1 := isProfile_cons (q := (1, x)) one_pos hx p0
    have p2 := isProfile_one (N := 1 + 1) (by norm_num) (one_div_pos.2 hξ).le
    rw [size_one, h _ _ p1 p2, loss_eq, loss_eq, size_one, size_cons, size_one, aggLow_singleton,
      aggLow_cons, aggLow_singleton, lowOf_zero]
    have e5 : lowOf ξ (1 / ξ) = 1 / 2 := by
      rw [lowOf, mul_one_div_cancel hξ.ne', Real.rpow_neg_one, one_div]
    rw [e5]
    have := lowOf_pos ξ x
    simp only
    linarith

/-- **The ranking determines the exponent and the level.**

* `Φ`: the value of a group, read as a ranking
* `ξ`, `c`, `hξ`, `hc`, `h`: one exponent and one level that give this ranking
* `ξ'`, `c'`, `hξ'`, `hc'`, `h'`: another exponent and another level that give it

The result is that they agree. -/
theorem critical_unique {Φ : Multiset (ℝ × ℝ) → ℝ} {ξ ξ' c c' : ℝ} (hξ : 0 < ξ) (hξ' : 0 < ξ')
    (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (h : ∀ m m', IsProfile m → IsProfile m' →
      (Φ m ≤ Φ m' ↔ loss ξ (lowOf ξ c) m' ≤ loss ξ (lowOf ξ c) m))
    (h' : ∀ m m', IsProfile m → IsProfile m' →
      (Φ m ≤ Φ m' ↔ loss ξ' (lowOf ξ' c') m' ≤ loss ξ' (lowOf ξ' c') m)) : ξ = ξ' ∧ c = c' := by
  -- the equal power of a group is its mean, for each exponent that gives the ranking
  have key : ∀ {ξ c : ℝ}, 0 < ξ → 0 ≤ c → (∀ m m', IsProfile m → IsProfile m' →
      (Φ m ≤ Φ m' ↔ loss ξ (lowOf ξ c) m' ≤ loss ξ (lowOf ξ c) m)) → RankEqual Φ ∧ IsCritical c Φ ∧
        ∀ m, IsProfile m → equalPower Φ m = meanOf ξ m := fun {ξ c} hξ hc h => by
    obtain ⟨h1, -, h2⟩ := (critical_iff Φ hc).2 ⟨ξ, hξ, h⟩
    refine ⟨h1, h2, fun m hm => h1.equalPower_eq hm (meanOf_nonneg ξ hm) ?_⟩
    have hN := size_pos' hm.ne_zero hm.allPos
    have p := isProfile_one hN (meanOf_nonneg ξ hm)
    have e : loss ξ (lowOf ξ c) {(size m, meanOf ξ m)} = loss ξ (lowOf ξ c) m := by
      have e1 := aboveLevel_eq ξ c hm.ne_zero hm.allPos
      have e2 := aboveLevel_eq ξ c p.ne_zero p.allPos
      rw [(isMean_meanOf ξ).one _ _ hN, size_one, ← e1, aboveLevel_loss hξ,
        aboveLevel_loss hξ] at e2
      exact mul_left_cancel₀ (neg_ne_zero.2 (one_div_pos.2 hξ).ne') e2
    exact le_antisymm ((h _ _ p hm).2 e.ge) ((h _ _ hm p).2 e.le)
  obtain ⟨h1, h2, h3⟩ := key hξ hc h
  obtain ⟨-, h4, h5⟩ := key hξ' hc' h'
  refine ⟨meanOf_unique fun m hm => by rw [← h3 m hm, h5 m hm], ?_⟩
  -- people born with either level are as good
  have p0 := isProfile_one one_pos (le_refl (0 : ℝ))
  have pc := isProfile_cons (q := (1, c)) one_pos hc p0
  have pc' := isProfile_cons (q := (1, c')) one_pos hc' p0
  have e1 := h1.equalPower_le_iff pc pc' (by rw [size_cons, size_cons])
  have e2 := h1.equalPower_le_iff pc' pc (by rw [size_cons, size_cons])
  have hM := isMean_meanOf ξ
  rw [h3 _ pc, h3 _ pc', hM.cons_le one_pos (allPos_one one_pos 0), h2 1 _ one_pos p0,
    h4 1 _ one_pos p0] at e1
  rw [h3 _ pc, h3 _ pc', hM.cons_le one_pos (allPos_one one_pos 0), h2 1 _ one_pos p0,
    h4 1 _ one_pos p0] at e2
  exact le_antisymm (e1.2 le_rfl) (e2.2 le_rfl)

end Births

end SafeAgents

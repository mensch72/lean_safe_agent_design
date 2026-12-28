import Trial.Power.BirthsConflicts

/-!
# More demands on numbers of humans, and the verdicts for a level

`AxiomNoRepugnant b` and `AxiomNoSadistic b` (`Trial/Power/BirthsMoment.lean`) compare two groups
that stand alone or beside the same others. The literature has further demands of this kind:

* `AxiomNoRepugnantBeside b` (Spears and Budolfson 2021): no repugnant conclusion above `b`, where
  the same group stands beside both sides and may be chosen last.
* `AxiomNoVeryRepugnant b` (Arrhenius 2003): the same, where also any given number of powerless
  humans joins the many.
* `AxiomNoStrongSadistic b`: it is not so that for every group of powerless humans some group, at
  least as large, of humans who all have more than `b` is worse. This is the mirror image of the
  repugnant conclusion.
* `AxiomAdditionFrom b`, `AxiomWeakNonSadism b`, `AxiomWeakQuality b h`
  (`Trial/Power/BirthsConflicts.lean`).

Here are the verdicts for the rankings with a level (`RanksBy ξ k`: by
`∑_h ω_h 2^(−(ξ I_h)) − k N`, where less ranks higher; `k = 2^(−(ξ c))` for the critical level `c`,
and `k = 0` for the total of the humans). **`RanksBy.demands`** (`b ≥ 0`): the first two hold
exactly if `b < c`, the next two exactly if `b ≥ c`. **`RanksBy.weakDemands`** (`b > 0`): weak
non-sadism holds exactly if `b ≥ c` (and `k ≤ 1`), weak quality addition exactly if `b < c`.

The verdicts for the mean and for powers of the number as the divisor are in
`Trial/Power/BirthsDemandsPower.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Filter Topology

namespace Births

variable {Φ : Multiset (ℝ × ℝ) → ℝ} {ξ k θ b : ℝ}

/-! ### The demands -/

/-- **No repugnant conclusion beside others** (Spears and Budolfson 2021): it is not so that for all
`n` humans with a power `x` and every power `x'` above `b` some number `k ≥ n` of humans with `x'`
is better, if a suitable group stands beside both.

* `b`: the level just above which a power is called small; its sign is given where it matters
* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomNoRepugnantBeside (b : ℝ) (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ¬ ∀ n x x' : ℝ, 0 < n → 0 ≤ x → b < x' → ∃ (k : ℝ) (m : Multiset (ℝ × ℝ)), n ≤ k ∧ Others m ∧
    Φ ((n, x) ::ₘ m) < Φ ((k, x') ::ₘ m)

/-- **No very repugnant conclusion** (Arrhenius 2003): the same, where any given number `j` of
powerless humans joins the `k` humans.

* `b`: the level just above which a power is called small; its sign is given where it matters
* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomNoVeryRepugnant (b : ℝ) (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ¬ ∀ n x x' j : ℝ, 0 < n → 0 ≤ x → b < x' → 0 < j → ∃ (k : ℝ) (m : Multiset (ℝ × ℝ)), n ≤ k ∧
    Others m ∧ Φ ((n, x) ::ₘ m) < Φ ((k, x') ::ₘ (j, 0) ::ₘ m)

/-- **No strong sadistic conclusion for `b`**: it is not so that for every group of `n` powerless
humans some group of at least `n` humans who all have more than `b` is worse.

* `b`: the level just above which a power is called small; its sign is given where it matters
* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomNoStrongSadistic (b : ℝ) (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ¬ ∀ n : ℝ, 0 < n → ∃ m : Multiset (ℝ × ℝ), IsProfile m ∧ n ≤ size m ∧ (∀ q ∈ m, b < q.2) ∧
    Φ m < Φ {(n, 0)}

/-- A ranking without the repugnant conclusion beside others is without it if both groups stand
alone.

* `Φ`: the value of a group, read as a ranking (implicit)
* `b`: the level just above which a power is called small; its sign is given where it matters
  (implicit)
* `h`: no repugnant conclusion beside others

The result is `AxiomNoRepugnant b` for `Φ`. -/
theorem AxiomNoRepugnantBeside.alone (h : AxiomNoRepugnantBeside b Φ) :
    AxiomNoRepugnant b fun _ => Φ := fun h1 => h fun n x x' hn hx hx' => by
  obtain ⟨k, _, hk, _, h2⟩ := h1 n x x' hn hx hx'
  exact ⟨k, 0, hk, others_zero, h2⟩

/-! ### Small facts on powerlessness -/

/-- Powerlessness is at most 1.

* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `x`, `hx`: a power that is not negative

The result is an inequality. -/
theorem lowOf_le_one (hξ : 0 < ξ) {x : ℝ} (hx : 0 ≤ x) : lowOf ξ x ≤ 1 := by
  rw [← lowOf_zero ξ]
  exact (lowOf_le_iff hξ).2 hx

/-- Slightly more power than `b` keeps powerlessness above a smaller number.

* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `b`: the level just above which a power is called small; its sign is given where it matters
  (implicit)
* `s`, `hs`: a number below the powerlessness at `b`

The result is a power above `b` whose powerlessness is still above `s`. -/
theorem exists_above (hξ : 0 < ξ) {s : ℝ} (hs : s < lowOf ξ b) :
    ∃ x, b < x ∧ s < lowOf ξ x := by
  obtain ⟨y, hy, hy'⟩ := exists_between (max_lt hs (lowOf_pos ξ b))
  have hy0 : 0 < y := (le_max_right _ _).trans_lt hy
  refine ⟨levelL ξ y, (lowOf_lt_iff hξ).1 ?_, ?_⟩
  · rw [lowOf_levelL hξ.ne' hy0]
    exact hy'
  · rw [lowOf_levelL hξ.ne' hy0]
    exact (le_max_left _ _).trans_lt hy

/-- One player more adds its number times its powerlessness.

* `ξ`: the exponent for the players; it is positive where this is needed
* `ω`, `x`: the number and the power of the player
* `m`: the others

The result is an equation. -/
theorem aggLow_cons' (ξ ω x : ℝ) (m : Multiset (ℝ × ℝ)) :
    aggLow ξ ((ω, x) ::ₘ m) = ω * lowOf ξ x + aggLow ξ m := by
  rw [aggLow, Multiset.map_cons, Multiset.sum_cons, aggLow]

/-- The powerlessness of one player.

* `ξ`: the exponent for the players; it is positive where this is needed
* `ω`, `x`: the number and the power of the player

The result is an equation. -/
theorem aggLow_one' (ξ ω x : ℝ) : aggLow ξ {(ω, x)} = ω * lowOf ξ x := by
  rw [aggLow, Multiset.map_singleton, Multiset.sum_singleton]

/-- The powerlessness of a group beside lies between 0 and its number of humans.

* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `m`, `hm`: the group

The result is two inequalities. -/
theorem Others.aggLow_mem (hξ : 0 < ξ) {m : Multiset (ℝ × ℝ)} (hm : Others m) :
    0 ≤ aggLow ξ m ∧ aggLow ξ m ≤ size m := by
  induction m using Multiset.induction_on with
  | empty => simp [aggLow, size]
  | cons q m ih =>
    obtain ⟨ω, x⟩ := q
    have h1 := hm (ω, x) (Multiset.mem_cons_self _ _)
    have h2 := ih fun q hq => hm q (Multiset.mem_cons_of_mem hq)
    have h3 := lowOf_pos ξ x
    have h4 := lowOf_le_one hξ h1.2
    rw [aggLow_cons', size_cons]
    exact ⟨add_nonneg (mul_nonneg h1.1.le h3.le) h2.1,
      add_le_add (mul_le_of_le_one_right h1.1.le h4) h2.2⟩

/-- The powerlessness of a group is positive.

* `ξ`: the exponent for the players; it is positive where this is needed (implicit)
* `m`, `hm`: the group

The result is a strict inequality. -/
theorem aggLow_pos' {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) : 0 < aggLow ξ m := by
  obtain ⟨q, m, rfl⟩ : ∃ q m', m = q ::ₘ m' := by
    obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hm.ne_zero
    exact ⟨q, m.erase q, (Multiset.cons_erase hq).symm⟩
  obtain ⟨ω, x⟩ := q
  rw [aggLow_cons']
  refine add_pos_of_pos_of_nonneg (mul_pos (hm.weight_pos _ (Multiset.mem_cons_self _ _))
    (lowOf_pos ξ x)) (Multiset.sum_nonneg fun y hy => ?_)
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hy
  exact mul_nonneg (hm.weight_pos q (Multiset.mem_cons_of_mem hq)).le (lowOf_pos ξ _).le

/-! ### The family with a level -/

/-- How a ranking with a level compares two groups.

* `m`, `m'`, `hm`, `hm'`: the two groups
* `Φ`: the value of a group, read as a ranking (implicit)
* `ξ`: the exponent for the players; it is positive where this is needed (implicit)
* `k`, `h`: the level term, and that `Φ` ranks by the sum of `ω (2^(−(ξ x)) − k)`, where less ranks
  higher

The result is an equivalence. -/
theorem RanksBy.iff (h : RanksBy ξ k fun _ => Φ) {m m' : Multiset (ℝ × ℝ)} (hm : IsProfile m)
    (hm' : IsProfile m') : Φ m ≤ Φ m' ↔ loss ξ k m' ≤ loss ξ k m :=
  h (max (size m) (size m')) m m' ⟨hm, le_max_left _ _⟩ ⟨hm', le_max_right _ _⟩

/-- How a ranking with a level compares two groups strictly.

* `m`, `m'`, `hm`, `hm'`: the two groups
* `Φ`, `ξ`, `k`, `h`: as in `iff`

The result is an equivalence. -/
theorem RanksBy.lt (h : RanksBy ξ k fun _ => Φ) {m m' : Multiset (ℝ × ℝ)} (hm : IsProfile m)
    (hm' : IsProfile m') : Φ m < Φ m' ↔ loss ξ k m' < loss ξ k m := by
  rw [← not_le, h.iff hm' hm, not_le]

/-- Enough humans with more power than the level outweigh anything.

* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `k`, `hk`: the level term; it is at least the powerlessness at `b`
* `b`: the level just above which a power is called small; its sign is given where it matters
  (implicit)
* `x'`, `hx'`: a power above `b`
* `n`, `x`: the humans on the other side, and their power
* `j`: how many powerless humans join

The result is a number `K`, at least `n`, for which the `K` humans with `x'` and the `j` powerless
humans have less
than the `n` humans with `x`. -/
theorem exists_many (hξ : 0 < ξ) (hk : lowOf ξ b ≤ k) {x' : ℝ} (hx' : b < x') (n x j : ℝ) :
    ∃ K, n ≤ K ∧ K * (lowOf ξ x' - k) + j * (1 - k) < n * (lowOf ξ x - k) := by
  have h1 : 0 < k - lowOf ξ x' := sub_pos.2 (((lowOf_lt_iff hξ).2 hx').trans_le hk)
  refine ⟨max n ((j * (1 - k) - n * (lowOf ξ x - k)) / (k - lowOf ξ x') + 1), le_max_left _ _, ?_⟩
  have h2 := (div_lt_iff₀ h1).1 ((lt_add_one _).trans_le (le_max_right n
    ((j * (1 - k) - n * (lowOf ξ x - k)) / (k - lowOf ξ x') + 1)))
  linarith

/-- **The verdicts for a level**, first part. With `k = 2^(−(ξ c))` the condition `k < 2^(−(ξ b))`
says `b < c`.

* `Φ`, `ξ`, `k`, `h`: as in `iff`
* `b`, `hb`: the level just above which a power is called small; its sign is given where it matters
* `hξ`: the exponent for the players; it is positive where this is needed

The result is four equivalences: no repugnant conclusion beside others, no very repugnant one, no
strong sadistic
one, mere addition from `b` on. -/
theorem RanksBy.demands (hξ : 0 < ξ) (h : RanksBy ξ k fun _ => Φ) (hb : 0 ≤ b) :
    (AxiomNoRepugnantBeside b Φ ↔ k < lowOf ξ b) ∧ (AxiomNoVeryRepugnant b Φ ↔ k < lowOf ξ b) ∧
      (AxiomNoStrongSadistic b Φ ↔ lowOf ξ b ≤ k) ∧ (AxiomAdditionFrom b Φ ↔ lowOf ξ b ≤ k) := by
  have hβ := lowOf_le_one hξ hb
  refine ⟨⟨fun h1 => not_le.1 fun hk => h1 fun n x x' hn hx hx' => ?_, fun hk h1 => ?_⟩,
    ⟨fun h1 => not_le.1 fun hk => h1 fun n x x' j hn hx hx' hj => ?_, fun hk h1 => ?_⟩,
    ⟨fun h1 => not_lt.1 fun hk => h1 fun n hn => ?_, fun hk h1 => ?_⟩,
    ⟨fun h1 => not_lt.1 fun hk => ?_, fun hk ω x m hω hx hm => ?_⟩⟩
  · obtain ⟨K, hK, h2⟩ := exists_many hξ hk hx' n x 0
    refine ⟨K, 0, hK, others_zero, (h.lt (isProfile_one hn hx)
      (isProfile_one (hn.trans_le hK) (hb.trans hx'.le))).2 ?_⟩
    rw [loss_one, loss_one]
    linarith
  · obtain ⟨x, hx, hk'⟩ := exists_above hξ hk
    have hx0 := hb.trans hx.le
    obtain ⟨K, m, hK, hm, h2⟩ := h1 1 x x one_pos hx0 hx
    have h3 := (h.lt (hm.cons one_pos hx0) (hm.cons (one_pos.trans_le hK) hx0)).1 h2
    rw [loss_cons, loss_cons] at h3
    nlinarith
  · obtain ⟨K, hK, h2⟩ := exists_many hξ hk hx' n x j
    refine ⟨K, 0, hK, others_zero, (h.lt (isProfile_one hn hx)
      ((others_zero.cons hj le_rfl).others.cons (hn.trans_le hK) (hb.trans hx'.le))).2 ?_⟩
    rw [loss_cons, loss_one, Multiset.cons_zero, loss_one, lowOf_zero]
    exact h2
  · obtain ⟨x, hx, hk'⟩ := exists_above hξ hk
    have hx0 := hb.trans hx.le
    obtain ⟨K, m, hK, hm, h2⟩ := h1 1 x x 1 one_pos hx0 hx one_pos
    have h3 := (h.lt (hm.cons one_pos hx0)
      ((hm.cons one_pos le_rfl).others.cons (one_pos.trans_le hK) hx0)).1 h2
    rw [loss_cons, loss_cons, loss_cons, lowOf_zero] at h3
    nlinarith
  · obtain ⟨x, hx, hk'⟩ := exists_above hξ hk
    have hx0 := hb.trans hx.le
    have h2 : 0 < lowOf ξ x - k := sub_pos.2 hk'
    obtain ⟨K, hK⟩ : ∃ K, max n (n * (1 - k) / (lowOf ξ x - k) + 1) ≤ K := ⟨_, le_rfl⟩
    have h3 := (div_lt_iff₀ h2).1 ((lt_add_one _).trans_le ((le_max_right _ _).trans hK))
    have hnK := (le_max_left _ _).trans hK
    have hm : IsProfile {(K, x)} := isProfile_one (hn.trans_le hnK) hx0
    refine ⟨{(K, x)}, hm, by rw [size_one]; exact hnK, fun q hq => ?_,
      (h.lt hm (isProfile_one hn le_rfl)).2 ?_⟩
    · rw [Multiset.mem_singleton.1 hq]
      exact hx
    · rw [loss_one, loss_one, lowOf_zero]
      exact h3
  · obtain ⟨m, hm, hs, hq, h2⟩ := h1 1 one_pos
    have h3 := (h.lt hm (isProfile_one one_pos le_rfl)).1 h2
    rw [loss_one, lowOf_zero, one_mul] at h3
    have h4 : ∀ q ∈ m, lowOf ξ q.2 ≤ min k 1 := fun q hqm =>
      le_min (((lowOf_lt_iff hξ).2 (hq q hqm)).le.trans hk)
        (((lowOf_lt_iff hξ).2 (hq q hqm)).le.trans hβ)
    have h5 := loss_nonpos (ξ := ξ) (k := min k 1) hm.weight_pos h4
    rw [loss_eq] at h3 h5
    rcases le_total k 1 with hk1 | hk1
    · rw [min_eq_left hk1] at h5
      linarith
    · rw [min_eq_right hk1] at h5
      nlinarith
  · obtain ⟨x, hx, hk'⟩ := exists_above hξ hk
    have hx0 := hb.trans hx.le
    have hm : IsProfile {((1 : ℝ), (0 : ℝ))} := isProfile_one one_pos le_rfl
    have h2 := (h.iff hm (hm.others.cons one_pos hx0)).1 (h1 1 x _ one_pos hx hm)
    rw [loss_cons] at h2
    linarith
  · rw [h.iff hm (hm.others.cons hω (hb.trans hx.le)), loss_cons]
    have h2 := ((lowOf_lt_iff hξ).2 hx).le.trans hk
    nlinarith

/-- **The verdicts for a level**, second part: the two weak conditions of Arrhenius.

* `Φ`, `ξ`, `k`, `h`: as in `iff`
* `b`, `hb`: the level just above which a power is called small; its sign is given where it matters
* `hξ`: the exponent for the players; it is positive where this is needed
* `c`: how much power the few humans need to have at least in weak quality addition

The result is two equivalences: weak non-sadism, weak quality addition. -/
theorem RanksBy.weakDemands (hξ : 0 < ξ) (h : RanksBy ξ k fun _ => Φ) (hb : 0 < b) (c : ℝ) :
    (AxiomWeakNonSadism b Φ ↔ lowOf ξ b ≤ k ∧ k ≤ 1) ∧
      (AxiomWeakQuality b c Φ ↔ k < lowOf ξ b) := by
  have hβ := lowOf_le_one hξ hb.le
  have hm : IsProfile {((1 : ℝ), (0 : ℝ))} := isProfile_one one_pos le_rfl
  refine ⟨⟨fun ⟨n, a, hn, ha, hab, h1⟩ => ⟨not_lt.1 fun hk => ?_, not_lt.1 fun hk => ?_⟩,
    fun hk => ⟨1, 0, one_pos, le_rfl, hb, fun K y m hK hy hm => ?_⟩⟩,
    ⟨fun h1 => not_le.1 fun hk => ?_, fun hk m hm => ?_⟩⟩
  · obtain ⟨y, hy, hk'⟩ := exists_above hξ hk
    have h2 : 0 < lowOf ξ y - k := sub_pos.2 hk'
    obtain ⟨K, hK⟩ : ∃ K, max 1 (n * (lowOf ξ a - k) / (lowOf ξ y - k) + 1) ≤ K := ⟨_, le_rfl⟩
    have h3 := (div_lt_iff₀ h2).1 ((lt_add_one _).trans_le ((le_max_right _ _).trans hK))
    have hK0 : 0 < K := one_pos.trans_le ((le_max_left _ _).trans hK)
    have h4 := (h.iff (hm.others.cons hn ha) (hm.others.cons hK0 (hb.le.trans hy.le))).1
      (h1 K y _ hK0 hy hm)
    rw [loss_cons, loss_cons] at h4
    linarith
  · have h2 : 0 < k - lowOf ξ a := by linarith [lowOf_le_one hξ ha]
    have hy0 : 0 ≤ b + 1 := by linarith
    have h3 : 0 < k - lowOf ξ (b + 1) := by linarith [lowOf_le_one hξ hy0]
    have hK0 : 0 < n * (k - lowOf ξ a) / (2 * (k - lowOf ξ (b + 1))) := by positivity
    have h4 := (h.iff (hm.others.cons hn ha) (hm.others.cons hK0 hy0)).1
      (h1 _ (b + 1) _ hK0 (lt_add_one b) hm)
    rw [loss_cons, loss_cons] at h4
    have h5 : n * (k - lowOf ξ a) / (2 * (k - lowOf ξ (b + 1))) * (lowOf ξ (b + 1) - k) =
        -(n * (k - lowOf ξ a) / 2) := by
      field_simp
      ring
    rw [h5] at h4
    nlinarith [mul_pos hn h2]
  · rw [h.iff (hm.others.cons one_pos le_rfl) (hm.others.cons hK (hb.le.trans hy.le)), loss_cons,
      loss_cons, lowOf_zero]
    have h2 := ((lowOf_lt_iff hξ).2 hy).le.trans hk.1
    nlinarith [hk.2]
  · obtain ⟨n, x, j, a, y₀, hn, hx, _, hj, ha, _, hy₀, h2⟩ := h1 _ hm
    have h3 : 0 < k - lowOf ξ y₀ := sub_pos.2 (((lowOf_lt_iff hξ).2 hy₀).trans_le hk)
    obtain ⟨K, hK⟩ : ∃ K, max 1 ((j * (lowOf ξ a - k) - n * (lowOf ξ x - k)) /
      (k - lowOf ξ y₀) + 1) ≤ K := ⟨_, le_rfl⟩
    have h4 := (div_lt_iff₀ h3).1 ((lt_add_one _).trans_le ((le_max_right _ _).trans hK))
    have hK0 : 0 < K := one_pos.trans_le ((le_max_left _ _).trans hK)
    have h5 := (h.iff ((hm.others.cons hj ha).others.cons hK0 (hb.le.trans hy₀.le))
      (hm.others.cons hn hx)).1 (h2 K y₀ hK0 hy₀ le_rfl)
    rw [loss_cons, loss_cons, loss_cons] at h5
    linarith
  · obtain ⟨y₀, hy₀, hk'⟩ := exists_above hξ hk
    have hx0 : 0 ≤ max 0 c := le_max_left _ _
    refine ⟨1, max 0 c, 1, 0, y₀, one_pos, hx0, le_max_right _ _, one_pos, le_rfl, hb, hy₀,
      fun K y hK hy hy' => ?_⟩
    rw [h.iff ((hm.others.cons one_pos le_rfl).others.cons hK (hb.le.trans hy.le))
      (hm.others.cons one_pos hx0), loss_cons, loss_cons, loss_cons, lowOf_zero]
    have h2 := lowOf_le_one hξ hx0
    have h3 := (lowOf_le_iff hξ).2 hy'
    nlinarith

end Births

end SafeAgents

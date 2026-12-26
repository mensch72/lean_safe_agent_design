import Trial.Power.BirthsKindsNumbersWeights
import Trial.Power.BirthsNumbersLists

/-!
# Groups with players of several kinds, and a divisor: what the axioms leave

**Theorem** (`kindsNumbers_iff`). The axioms of `Trial/Power/BirthsKindsNumbers.lean`,

* a player can be split into two of the same kind with the same power,
* a further player, of any kind, changes no comparison of two groups that have the same number of
  beings of each kind,
* if all powers rise by `c ≥ 0`, the power of the group rises by `c`,
* for groups of the reference kind alone: the power of one player does not make up for the rest,

hold exactly for the values

`Φ = −(1/ξ) log₂ (∑ ω c(k) 2^(−ξ x) / u(numbers of each kind))`

with some `ξ > 0`, a weight `c(k) ≥ 0` for each kind, 1 for the reference kind, and a divisor
`u > 0`. The value determines `ξ`, all weights, and the divisor at the numbers of every group
(`kindsNumbers_unique`). No continuity is assumed.

So the weights do not depend on how many beings of each kind there are, and all that depends on it
is one divisor for the whole sum. The two theorems that are put together are its cases: with one
kind only, a divisor that reads one number (`numbers_iff`); and with comparisons of all groups, the
divisor 1 (`kinds_iff`).

The proof passes to powerlessness (`lowForm`), where the powers of a group are raised until none is
negative, and uses `LowRule.form` of `Trial/Power/BirthsKindsNumbersWeights.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Births

variable {K : Type*}

/-! ### From powers to powerlessness -/

/-- the group with the powers that belong to given powerlessnesses.

* `K`: the kinds (implicit)
* `ξ`: the exponent
* `b`: the players, each with its kind, its number of beings and their powerlessness

The result is the group with powers. -/
noncomputable def powersOf (ξ : ℝ) (b : Multiset (K × ℝ × ℝ)) : Multiset (K × ℝ × ℝ) :=
  b.map fun q => (q.1, q.2.1, levelL ξ q.2.2)

/-- a factor that makes all powerlessnesses at most 1, so that no power is negative.

* `K`: the kinds (implicit)
* `b`: the players

The result is a real number. -/
noncomputable def capOf (b : Multiset (K × ℝ × ℝ)) : ℝ := 1 / (1 + (b.map fun q => |q.2.2|).sum)

/-- **The powerlessness of a group that is given by powerlessnesses**, also where powers are
negative: all powers are raised until none is, and the gain is taken off again.

* `K`: the kinds (implicit)
* `ξ`: the exponent
* `Φ`: the power of a group
* `b`: the group

The result is a real number. -/
noncomputable def lowForm (ξ : ℝ) (Φ : Multiset (K × ℝ × ℝ) → ℝ) (b : Multiset (K × ℝ × ℝ)) : ℝ :=
  lowOf ξ (Φ (powersOf ξ (timesLow (capOf b) b))) / capOf b

/-- the factor is positive and does what it should.

* `K`: the kinds (implicit)
* `b`: the players

The result is the conjunction of the two facts. -/
theorem capOf_spec (b : Multiset (K × ℝ × ℝ)) : 0 < capOf b ∧ ∀ q ∈ b, capOf b * q.2.2 ≤ 1 := by
  have h0 : ∀ x ∈ b.map fun q => |q.2.2|, 0 ≤ x := fun x hx => by
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hx
    exact abs_nonneg _
  have hS := Multiset.sum_nonneg h0
  have h1 : 0 < 1 + (b.map fun q => |q.2.2|).sum := by linarith
  refine ⟨one_div_pos.2 h1, fun q hq => ?_⟩
  have h2 := Multiset.single_le_sum h0 _ (Multiset.mem_map_of_mem _ hq)
  rw [capOf, one_div_mul_eq_div, div_le_one h1]
  linarith [le_abs_self q.2.2]

variable {k₀ : K} {Φ : Multiset (K × ℝ × ℝ) → ℝ} {ξ : ℝ}

/-- a powerlessness of at most 1 belongs to a power that is not negative.

* `ξ`, `hξ`: the exponent, which is positive (`ξ` implicit)
* `y`, `hy`, `h1`: a positive powerlessness of at most 1 (`y` implicit)

The result is the inequality. -/
theorem level_nonneg (hξ : 0 < ξ) {y : ℝ} (hy : 0 < y) (h1 : y ≤ 1) : 0 ≤ levelL ξ y := by
  have e : levelL ξ 1 = 0 := by rw [levelL, Real.logb_one, mul_zero]
  rwa [← e, levelL_le_iff hξ one_pos hy]

/-- with powerlessnesses of at most 1 no power is negative.

* `K`, `k₀`: the kinds and the reference kind (implicit)
* `ξ`, `hξ`: the exponent, which is positive (`ξ` implicit)
* `b`, `hb`: a group in terms of powerlessness (`b` implicit)
* `w`, `hw`, `h1`: a positive factor that makes all powerlessnesses at most 1 (`w` implicit)

The result is that the group with powers is one. -/
theorem isKindGroup_powersOf (hξ : 0 < ξ) {b : Multiset (K × ℝ × ℝ)} (hb : LowGroup k₀ b) {w : ℝ}
    (hw : 0 < w) (h1 : ∀ q ∈ b, w * q.2.2 ≤ 1) : IsKindGroup k₀ (powersOf ξ (timesLow w b)) := by
  rw [powersOf, timesLow, Multiset.map_map]
  obtain ⟨⟨q, hq, hk⟩, hb'⟩ := hb
  refine ⟨⟨_, Multiset.mem_map_of_mem _ hq, hk⟩, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hr
    exact (hb' p hp).1
  · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hr
    exact level_nonneg hξ (mul_pos hw (hb' p hp).2) (h1 p hp)

/-- **The powerlessness can be computed with any factor** that makes all powerlessnesses at most 1.

* `K`, `k₀`, `Φ`: the kinds, the reference kind and the power of a group (implicit)
* `ξ`, `hξ`: the exponent, which is positive (`ξ` implicit)
* `hG`: a common gain counts in full
* `b`, `hb`: a group in terms of powerlessness (`b` implicit)
* `w`, `hw`, `h1`: a positive factor that makes all powerlessnesses at most 1 (`w` implicit)

The result is the equation. -/
theorem lowForm_eq (hξ : 0 < ξ) (hG : CommonGain k₀ Φ) {b : Multiset (K × ℝ × ℝ)}
    (hb : LowGroup k₀ b) {w : ℝ} (hw : 0 < w) (h1 : ∀ q ∈ b, w * q.2.2 ≤ 1) :
    lowForm ξ Φ b = lowOf ξ (Φ (powersOf ξ (timesLow w b))) / w := by
  -- a smaller factor gives the same
  have step : ∀ v w : ℝ, 0 < v → v ≤ w → (∀ q ∈ b, w * q.2.2 ≤ 1) →
      lowOf ξ (Φ (powersOf ξ (timesLow v b))) / v =
        lowOf ξ (Φ (powersOf ξ (timesLow w b))) / w := fun v w hv hvw h1 => by
    have hw := hv.trans_le hvw
    have hr := div_pos hv hw
    have e : powersOf ξ (timesLow v b) =
        raiseAll (levelL ξ (v / w)) (powersOf ξ (timesLow w b)) := by
      rw [powersOf, timesLow, powersOf, timesLow, raiseAll, Multiset.map_map, Multiset.map_map,
        Multiset.map_map]
      refine Multiset.map_congr rfl fun q hq => ?_
      show (q.1, q.2.1, levelL ξ (v * q.2.2)) =
        (q.1, q.2.1, levelL ξ (w * q.2.2) + levelL ξ (v / w))
      rw [← levelL_mul ξ (mul_pos hw (hb.2 q hq).2) hr]
      congr 3
      field_simp
    have ht : 0 ≤ levelL ξ (v / w) := level_nonneg hξ hr ((div_le_one hw).2 hvw)
    rw [e, hG _ _ ht (isKindGroup_powersOf hξ hb hw h1), lowOf_add, lowOf_levelL hξ.ne' hr]
    field_simp
  obtain ⟨hc, hc1⟩ := capOf_spec b
  have hm := lt_min hc hw
  rw [lowForm, ← step _ _ hm (min_le_left _ _) hc1, step _ _ hm (min_le_right _ _) h1]

/-- **The axioms in terms of powerlessness.**

* `K`, `k₀`, `Φ`: the kinds, the reference kind and the power of a group (implicit)
* `h`: the axioms

The result is that for some exponent `ξ > 0` the powerlessness meets `LowRule`. -/
theorem KindNumbersAxioms.exists_lowRule (h : KindNumbersAxioms k₀ Φ) :
    ∃ ξ, 0 < ξ ∧ LowRule k₀ (lowForm ξ Φ) := by
  obtain ⟨ξ, u, hξ, hu, hf⟩ := (numbers_iff _).1 h.oneKind
  have hd : HasDivisor ξ u (atOnce k₀ Φ) := ⟨hξ, hu, hf⟩
  have hG := h.ratio
  refine ⟨ξ, hξ, ⟨fun g _ => div_pos (lowOf_pos _ _) (capOf_spec g).1,
    fun k ω ω' y b hω hω' hy hb => ?_, fun q g g' hω hy hg hg' e => ?_, fun w g hw hg => ?_,
    ⟨1 / u 1, one_div_pos.2 (hu 1 one_pos), fun s hs => ?_⟩,
    ⟨1 / u (1 + 1), one_div_pos.2 (hu _ (by norm_num)), fun s t hs ht => ?_⟩⟩⟩
  · -- the split
    obtain ⟨hw, h1⟩ := capOf_spec ((k, ω + ω', y) ::ₘ b)
    obtain ⟨hy1, hb1⟩ := Multiset.forall_mem_cons.1 h1
    have hb' : AllLow b := fun r hr => hb.2 r (Multiset.mem_cons_of_mem hr)
    have hb2 : LowGroup k₀ ((k, ω, y) ::ₘ (k, ω', y) ::ₘ b) := by
      refine ⟨?_, (hb'.cons (q := (k, ω', y)) hω' hy).cons (q := (k, ω, y)) hω hy⟩
      obtain ⟨r, hr, hk⟩ := hb.1
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact ⟨_, Multiset.mem_cons_self _ _, hk⟩
      · exact ⟨r, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr), hk⟩
    have hg := isKindGroup_powersOf hξ hb hw h1
    rw [lowForm_eq hξ hG hb hw h1, lowForm_eq hξ hG hb2 hw (Multiset.forall_mem_cons.2
      ⟨hy1, Multiset.forall_mem_cons.2 ⟨hy1, hb1⟩⟩)]
    simp only [powersOf, timesLow, Multiset.map_cons, Multiset.map_map] at hg ⊢
    rw [h.split k ω ω' _ _ hω hω' (hg.nonneg _ (Multiset.mem_cons_self _ _)) hg]
  · -- a further player
    obtain ⟨hw, h1⟩ := capOf_spec (q ::ₘ (g + g'))
    generalize capOf (q ::ₘ (g + g')) = w at hw h1
    obtain ⟨hq1, h2⟩ := Multiset.forall_mem_cons.1 h1
    have hg1 : ∀ r ∈ g, w * r.2.2 ≤ 1 := fun r hr => h2 r (Multiset.mem_add.2 (Or.inl hr))
    have hg1' : ∀ r ∈ g', w * r.2.2 ≤ 1 := fun r hr => h2 r (Multiset.mem_add.2 (Or.inr hr))
    have hcons : ∀ {g : Multiset (K × ℝ × ℝ)}, LowGroup k₀ g → LowGroup k₀ (q ::ₘ g) := fun hg => by
      obtain ⟨⟨r, hr, hk⟩, hg'⟩ := hg
      exact ⟨⟨r, Multiset.mem_cons_of_mem hr, hk⟩, hg'.cons hω hy⟩
    have hs : ∀ x y : ℝ, lowOf ξ x / w ≤ lowOf ξ y / w ↔ y ≤ x := fun x y => by
      rw [div_le_div_iff_of_pos_right hw, lowOf_le_iff hξ]
    rw [lowForm_eq hξ hG (hcons hg) hw (Multiset.forall_mem_cons.2 ⟨hq1, hg1⟩),
      lowForm_eq hξ hG (hcons hg') hw (Multiset.forall_mem_cons.2 ⟨hq1, hg1'⟩),
      lowForm_eq hξ hG hg hw hg1, lowForm_eq hξ hG hg' hw hg1', hs, hs]
    have p := isKindGroup_powersOf hξ hg hw hg1
    have p' := isKindGroup_powersOf hξ hg' hw hg1'
    have pq := isKindGroup_powersOf hξ (hcons hg) hw (Multiset.forall_mem_cons.2 ⟨hq1, hg1⟩)
    have en : ∀ g : Multiset (K × ℝ × ℝ), kindNumbers (powersOf ξ (timesLow w g)) = kindNumbers g :=
      fun g => (kindNumbers_map (levelL ξ) _).trans (kindNumbers_times w g)
    have c : ∀ g : Multiset (K × ℝ × ℝ), powersOf ξ (timesLow w (q ::ₘ g)) =
        (q.1, q.2.1, levelL ξ (w * q.2.2)) ::ₘ powersOf ξ (timesLow w g) := fun g => by
      rw [powersOf, timesLow, Multiset.map_cons, Multiset.map_cons, powersOf, timesLow]
    rw [c] at pq
    rw [c, c]
    exact h.separable _ _ _ hω (pq.nonneg _ (Multiset.mem_cons_self _ _)) p' p
      (by rw [en, en, e])
  · -- a common factor
    obtain ⟨hv, h1⟩ := capOf_spec (timesLow w g)
    generalize capOf (timesLow w g) = v at hv h1
    have h2 : ∀ q ∈ g, v * w * q.2.2 ≤ 1 := fun q hq => by
      have := h1 _ (Multiset.mem_map_of_mem _ hq)
      rwa [← mul_assoc] at this
    rw [lowForm_eq hξ hG (hg.times hw) hv h1, lowForm_eq hξ hG hg (mul_pos hv hw) h2,
      show timesLow v (timesLow w g) = timesLow (v * w) g by
        rw [timesLow, timesLow, timesLow, Multiset.map_map]
        exact Multiset.map_congr rfl fun q _ => by simp only [Function.comp_apply, mul_assoc]]
    field_simp
  · -- one being
    obtain ⟨hw, h1⟩ := capOf_spec {(k₀, (1 : ℝ), s)}
    generalize hv : capOf {(k₀, (1 : ℝ), s)} = w at hw h1
    have hs1 := h1 _ (Multiset.mem_singleton_self _)
    have e := hd.low (isProfile_one one_pos (level_nonneg hξ (mul_pos hw hs) hs1))
    rw [aggLow_singleton, size_one, lowOf_levelL hξ.ne' (mul_pos hw hs), one_mul] at e
    have e' : lowOf ξ (Φ (powersOf ξ (timesLow w {(k₀, (1 : ℝ), s)}))) * u 1 = w * s := e
    have hu1 := hu 1 one_pos
    rw [lowForm, hv, div_eq_iff hw.ne']
    field_simp
    linarith
  · -- two beings
    obtain ⟨hw, h1⟩ := capOf_spec ((k₀, (1 : ℝ), s) ::ₘ {(k₀, (1 : ℝ), t)})
    generalize hv : capOf ((k₀, (1 : ℝ), s) ::ₘ {(k₀, (1 : ℝ), t)}) = w at hw h1
    have hs1 := h1 _ (Multiset.mem_cons_self _ _)
    have ht1 := h1 _ (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))
    have e := hd.low (isProfile_cons (q := (1, levelL ξ (w * s))) one_pos
      (level_nonneg hξ (mul_pos hw hs) hs1)
      (isProfile_one one_pos (level_nonneg hξ (mul_pos hw ht) ht1)))
    rw [aggLow_cons, aggLow_singleton, size_cons, size_one, lowOf_levelL hξ.ne' (mul_pos hw hs),
      lowOf_levelL hξ.ne' (mul_pos hw ht), one_mul, one_mul] at e
    have e' : lowOf ξ (Φ (powersOf ξ (timesLow w ((k₀, (1 : ℝ), s) ::ₘ {(k₀, (1 : ℝ), t)})))) *
        u (1 + 1) = w * s + w * t := e
    have hu1 := hu (1 + 1) (by norm_num)
    rw [lowForm, hv, div_eq_iff hw.ne']
    field_simp
    linarith

/-! ### The theorem -/

/-- **Kinds of players and groups of the same numbers: weights and one divisor are all that is left
open.** The axioms hold exactly for `−(1/ξ) log₂ (∑ ω c(k) 2^(−ξ x) / u(numbers of each kind))`, for
some `ξ > 0`, weights `c(k) ≥ 0`, 1 for the reference kind, and a divisor `u > 0`.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `Φ`: the power of a group

The result is the equivalence. -/
theorem kindsNumbers_iff (k₀ : K) (Φ : Multiset (K × ℝ × ℝ) → ℝ) :
    KindNumbersAxioms k₀ Φ ↔ ∃ ξ c u, HasKindDivisor k₀ ξ c u Φ := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, h⟩ => h.axioms⟩
  obtain ⟨ξ, hξ, hW⟩ := h.exists_lowRule
  obtain ⟨c, u, h1, hc, hu, hf⟩ := hW.form
  refine ⟨ξ, c, u, hξ, h1, hc, hu, fun m hm => ?_⟩
  -- the group in terms of powerlessness
  obtain ⟨b, hb⟩ : ∃ b, b = m.map fun q => (q.1, q.2.1, lowOf ξ q.2.2) := ⟨_, rfl⟩
  have hg : LowGroup k₀ b := by
    obtain ⟨r, hr, hk⟩ := hm.some
    rw [hb]
    refine ⟨⟨_, Multiset.mem_map_of_mem _ hr, hk⟩, fun q hq => ?_⟩
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    exact ⟨hm.pos p hp, lowOf_pos _ _⟩
  have h2 : ∀ q ∈ b, 1 * q.2.2 ≤ 1 := fun q hq => by
    rw [hb] at hq
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    show 1 * lowOf ξ p.2.2 ≤ 1
    rw [one_mul, ← lowOf_zero ξ, lowOf_le_iff hξ]
    exact hm.nonneg p hp
  have hback : powersOf ξ (timesLow 1 b) = m := by
    rw [hb, timesLow, powersOf, Multiset.map_map, Multiset.map_map]
    refine (Multiset.map_congr rfl fun q _ => ?_).trans (Multiset.map_id m)
    show (q.1, q.2.1, levelL ξ (1 * lowOf ξ q.2.2)) = q
    rw [one_mul, levelL_lowOf hξ.ne']
  have e := hf b hg
  rw [lowForm_eq hξ h.ratio hg one_pos h2, hback, div_one] at e
  have e1 : lowSum c b = kindLow ξ c m := by
    rw [hb, lowSum, kindLow, Multiset.map_map]
    rfl
  have e2 : kindNumbers b = kindNumbers m := by rw [hb, kindNumbers_map (lowOf ξ)]
  rw [kindDivided, ← e1, ← e2, ← e, levelL_lowOf hξ.ne']

/-- **The power of groups determines the exponent, all weights and the divisor.**

* `K`: the kinds (implicit)
* `k₀`, `Φ`: the reference kind and the power of a group (implicit)
* `ξ`, `c`, `u`, `h`: an exponent, weights and a divisor for `Φ` (the first three implicit)
* `ξ'`, `c'`, `u'`, `h'`: another exponent, other weights and another divisor for `Φ` (the first
  three implicit)

The result is that they agree, the divisors at the numbers of every group. -/
theorem kindsNumbers_unique {ξ ξ' : ℝ} {c c' : K → ℝ} {u u' : (K →₀ ℝ) → ℝ}
    (h : HasKindDivisor k₀ ξ c u Φ) (h' : HasKindDivisor k₀ ξ' c' u' Φ) :
    ξ = ξ' ∧ c = c' ∧ ∀ m, IsKindGroup k₀ m → u (kindNumbers m) = u' (kindNumbers m) := by
  have one : ∀ {ξ : ℝ} {c : K → ℝ} {u : (K →₀ ℝ) → ℝ}, HasKindDivisor k₀ ξ c u Φ →
      HasDivisor ξ (fun N => u (Finsupp.single k₀ N)) (atOnce k₀ Φ) := fun {ξ c u} h =>
    ⟨h.pos, fun N _ => h.num_pos _, fun m hm => by
      rw [atOnce, h.form _ (isKindGroup_ofKind k₀ hm), kindDivided_ofKind ξ u h.one]⟩
  obtain rfl := ((one h).unique (one h')).1
  have hξ := h.pos
  -- a group with one more player, and the same after a common gain of the others
  have hc : ∀ k, c k = c' k := fun k => by
    have p : ∀ x : ℝ, 0 ≤ x → IsKindGroup k₀ ((k, 1, 0) ::ₘ {(k₀, 1, x)}) := fun x hx => by
      have e := isKindGroup_ofKind k₀ (isProfile_one one_pos hx)
      rw [ofKind, Multiset.map_singleton] at e
      exact e.cons (q := (k, 1, 0)) one_pos le_rfl
    have v : ∀ x : ℝ, 0 ≤ x →
        (c k + lowOf ξ x) / u (Finsupp.single k 1 + Finsupp.single k₀ 1) =
          (c' k + lowOf ξ x) / u' (Finsupp.single k 1 + Finsupp.single k₀ 1) := fun x hx => by
      have e := (h.low (p x hx)).symm.trans (h'.low (p x hx))
      have hs : ∀ c : K → ℝ, c k₀ = 1 →
          kindLow ξ c ((k, 1, 0) ::ₘ {(k₀, 1, x)}) = c k + lowOf ξ x := fun c h1 => by
        rw [kindLow_cons, kindLow, Multiset.map_singleton, Multiset.sum_singleton, h1, lowOf_zero]
        ring
      have hn : kindNumbers ((k, (1 : ℝ), (0 : ℝ)) ::ₘ {(k₀, (1 : ℝ), x)}) =
          Finsupp.single k 1 + Finsupp.single k₀ 1 := by
        rw [kindNumbers_cons, kindNumbers, Multiset.map_singleton, Multiset.sum_singleton]
      rwa [hs c h.one, hs c' h'.one, hn] at e
    have hU := h.num_pos (Finsupp.single k 1 + Finsupp.single k₀ 1)
    have hU' := h'.num_pos (Finsupp.single k 1 + Finsupp.single k₀ 1)
    generalize u (Finsupp.single k 1 + Finsupp.single k₀ 1) = U at v hU
    generalize u' (Finsupp.single k 1 + Finsupp.single k₀ 1) = U' at v hU'
    have e0 := v 0 le_rfl
    have e1 := v 1 zero_le_one
    have hl : lowOf ξ 1 < lowOf ξ 0 := (lowOf_lt_iff hξ).2 one_pos
    rw [div_eq_div_iff hU.ne' hU'.ne'] at e0 e1
    have hUU : U' = U := by
      have : (lowOf ξ 0 - lowOf ξ 1) * U' = (lowOf ξ 0 - lowOf ξ 1) * U := by
        linear_combination e0 - e1
      exact mul_left_cancel₀ (sub_pos.2 hl).ne' this
    rw [hUU] at e0
    linarith [mul_right_cancel₀ hU.ne' e0]
  obtain rfl : c = c' := funext hc
  refine ⟨rfl, rfl, fun m hm => ?_⟩
  have e := (h.low hm).symm.trans (h'.low hm)
  rw [div_eq_div_iff (h.num_pos _).ne' (h'.num_pos _).ne'] at e
  exact (mul_left_cancel₀ (kindLow_pos ξ h.nonneg h.one hm).ne' e).symm

end Births

end SafeAgents

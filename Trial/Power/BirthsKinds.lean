import Trial.Power.BirthsNumbersTable

/-!
# Groups with players of several kinds

A group is a list of players. A player stands for a number `ω > 0` of beings who have the same power
`x ≥ 0`, and here it also has a **kind** `k`. The kinds may be anything that a metric could treat
differently: those who live now and those who are dead or not yet born, or humans and other animals.
One kind `k₀` is the reference: groups that have only players of this kind meet the axioms (P1) to
(P5) of the published metric, and every group considered here has at least one player of this kind.

**Theorem** (`kinds_iff`). The axioms

* a player can be split into two of the same kind with the same power,
* one and the same further player, of any kind, changes no comparison of two groups,
* if all powers rise by `c ≥ 0`, the power of the group rises by `c`,
* for groups of the kind `k₀` alone: no compensation, and one player for one being has its own power

hold exactly for `−(1/ξ) log₂ ∑ ω c(k) 2^(−ξ x)`, with some `ξ > 0` and a weight `c(k) ≥ 0` for each
kind, where `c(k₀) = 1`. So one number for each kind is all that is left open. The metric
determines `ξ` and all weights (`kinds_unique`).

A kind with the weight 0 does not count. Nothing is assumed about how much a being of another kind
counts, not even that it counts at all, nor that more power of it is more.

In `Trial/Power/BirthsSeen.lean` the kinds are "lives now or not" and "lives there or not"; there
the axioms on births and deaths over time become conditions on four such weights. In
`Trial/Power/BirthsWhole.lean` the kind of a player is its whole life. For a given exponent the
theorem is `kinds_living_iff`.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Births

variable {K : Type*}

/-! ### Groups with kinds -/

/-- **A group whose players have kinds**, with at least one player of the reference kind.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `m`: the players, each with its kind, its number of beings and their power

The result is a proposition, the conjunction of the fields. -/
structure IsKindGroup (k₀ : K) (m : Multiset (K × ℝ × ℝ)) : Prop where
  /-- at least one player is of the reference kind -/
  some : ∃ q ∈ m, q.1 = k₀
  /-- every player stands for a positive number of beings -/
  pos : ∀ q ∈ m, 0 < q.2.1
  /-- no power is negative -/
  nonneg : ∀ q ∈ m, 0 ≤ q.2.2

/-- a group without kinds, read as one whose players are all of the same kind.

* `K`: the kinds (implicit)
* `k`: the kind
* `m`: the players, each with a number and a power

The result is the group with kinds. -/
def ofKind (k : K) (m : Multiset (ℝ × ℝ)) : Multiset (K × ℝ × ℝ) := m.map fun q => (k, q)

/-- all powers of a group rise by the same amount.

* `K`: the kinds (implicit)
* `c`: the amount
* `m`: the players

The result is the new group. -/
def raiseAll (c : ℝ) (m : Multiset (K × ℝ × ℝ)) : Multiset (K × ℝ × ℝ) :=
  m.map fun q => (q.1, q.2.1, q.2.2 + c)

/-- **The axioms on the power of a group whose players have kinds.**

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `Φ`: the power of a group

The result is a proposition, the conjunction of the fields. -/
structure KindGroupAxioms (k₀ : K) (Φ : Multiset (K × ℝ × ℝ) → ℝ) : Prop where
  /-- a player can be split into two of the same kind with the same power -/
  split : ∀ (k : K) (ω ω' x : ℝ) (m : Multiset (K × ℝ × ℝ)), 0 < ω → 0 < ω' → 0 ≤ x →
    IsKindGroup k₀ ((k, ω + ω', x) ::ₘ m) →
      Φ ((k, ω + ω', x) ::ₘ m) = Φ ((k, ω, x) ::ₘ (k, ω', x) ::ₘ m)
  /-- one and the same further player, of any kind, changes no comparison -/
  separable : ∀ (q : K × ℝ × ℝ) (m m' : Multiset (K × ℝ × ℝ)), 0 < q.2.1 → 0 ≤ q.2.2 →
    IsKindGroup k₀ m → IsKindGroup k₀ m' → (Φ (q ::ₘ m) ≤ Φ (q ::ₘ m') ↔ Φ m ≤ Φ m')
  /-- a common gain counts in full -/
  ratio : ∀ (c : ℝ) (m : Multiset (K × ℝ × ℝ)), 0 ≤ c → IsKindGroup k₀ m →
    Φ (raiseAll c m) = Φ m + c
  /-- no power of one player of the reference kind makes up for the rest -/
  noComp : AxiomNoComp fun m => Φ (ofKind k₀ m)
  /-- one being of the reference kind alone has its own power -/
  unit : AxiomUnit fun m => Φ (ofKind k₀ m)

/-- **The powerlessness of a group whose kinds have weights**: `∑ ω c(k) 2^(−ξ x)`.

* `K`: the kinds (implicit)
* `ξ`: the exponent
* `c`: the weight of each kind
* `m`: the players

The result is a real number; less is more power. -/
noncomputable def kindLow (ξ : ℝ) (c : K → ℝ) (m : Multiset (K × ℝ × ℝ)) : ℝ :=
  (m.map fun q => q.2.1 * c q.1 * lowOf ξ q.2.2).sum

/-! ### First facts -/

/-- one more player adds its term.

* `K`: the kinds (implicit)
* `ξ`, `c`: the exponent and the weights
* `q`, `m`: the further player and the group

The result is the equation. -/
theorem kindLow_cons (ξ : ℝ) (c : K → ℝ) (q : K × ℝ × ℝ) (m : Multiset (K × ℝ × ℝ)) :
    kindLow ξ c (q ::ₘ m) = q.2.1 * c q.1 * lowOf ξ q.2.2 + kindLow ξ c m := by
  rw [kindLow, Multiset.map_cons, Multiset.sum_cons, kindLow]

/-- a group of the reference kind alone has the powerlessness of the published metric.

* `K`: the kinds (implicit)
* `ξ`, `c`: the exponent and the weights
* `k₀`, `h1`: the reference kind, which has the weight 1
* `m`: the players

The result is the equation. -/
theorem kindLow_ofKind (ξ : ℝ) {c : K → ℝ} {k₀ : K} (h1 : c k₀ = 1) (m : Multiset (ℝ × ℝ)) :
    kindLow ξ c (ofKind k₀ m) = aggLow ξ m := by
  rw [kindLow, ofKind, Multiset.map_map, aggLow]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
  rw [Function.comp_apply, h1, mul_one]

/-- a common gain multiplies the powerlessness by one factor.

* `K`: the kinds (implicit)
* `ξ`, `c`: the exponent and the weights
* `t`: the gain
* `m`: the players

The result is the equation. -/
theorem kindLow_raise (ξ : ℝ) (c : K → ℝ) (t : ℝ) (m : Multiset (K × ℝ × ℝ)) :
    kindLow ξ c (raiseAll t m) = lowOf ξ t * kindLow ξ c m := by
  rw [kindLow, raiseAll, Multiset.map_map, kindLow, ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
  rw [Function.comp_apply, lowOf_add]
  ring

/-- the powerlessness of a group with a player of the reference kind is positive.

* `K`: the kinds (implicit)
* `ξ`, `c`, `hc`: the exponent and the weights, which are not negative
* `k₀`, `h1`: the reference kind, which has the weight 1
* `m`, `hm`: the group

The result is the inequality. -/
theorem kindLow_pos (ξ : ℝ) {c : K → ℝ} (hc : ∀ k, 0 ≤ c k) {k₀ : K} (h1 : c k₀ = 1)
    {m : Multiset (K × ℝ × ℝ)} (hm : IsKindGroup k₀ m) : 0 < kindLow ξ c m := by
  obtain ⟨q, hq, hk⟩ := hm.some
  obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hq
  rw [kindLow_cons, hk, h1, mul_one]
  refine add_pos_of_pos_of_nonneg (mul_pos (hm.pos q hq) (lowOf_pos _ _)) ?_
  refine Multiset.sum_nonneg fun x hx => ?_
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
  exact mul_nonneg (mul_nonneg (hm.pos r (Multiset.mem_cons_of_mem hr)).le (hc _))
    (lowOf_pos _ _).le

/-- a group with one more player.

* `K`: the kinds (implicit)
* `k₀`: the reference kind (implicit)
* `q`, `hω`, `hx`: the further player, for a positive number of beings, with a power that is not
  negative
* `m`, `hm`: the group

The result is that the new list is a group. -/
theorem IsKindGroup.cons {k₀ : K} {q : K × ℝ × ℝ} (hω : 0 < q.2.1) (hx : 0 ≤ q.2.2)
    {m : Multiset (K × ℝ × ℝ)} (hm : IsKindGroup k₀ m) : IsKindGroup k₀ (q ::ₘ m) := by
  obtain ⟨r, hr, hk⟩ := hm.some
  refine ⟨⟨r, Multiset.mem_cons_of_mem hr, hk⟩, fun s hs => ?_, fun s hs => ?_⟩
  · rcases Multiset.mem_cons.1 hs with rfl | hs
    exacts [hω, hm.pos s hs]
  · rcases Multiset.mem_cons.1 hs with rfl | hs
    exacts [hx, hm.nonneg s hs]

/-- a group without kinds is a group of the reference kind.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `m`, `hm`: the group without kinds

The result is that it is a group with kinds. -/
theorem isKindGroup_ofKind (k₀ : K) {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) :
    IsKindGroup k₀ (ofKind k₀ m) := by
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hm.ne_zero
  refine ⟨⟨(k₀, q), Multiset.mem_map_of_mem _ hq, rfl⟩, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hr
    exact hm.weight_pos p hp
  · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hr
    exact hm.power_nonneg p hp

/-- groups of the reference kind alone meet the axioms (P1) to (P5).

* `K`: the kinds (implicit)
* `k₀`, `Φ`, `h`: the reference kind, and a power of groups that meets the axioms

The result is the list of axioms without kinds. -/
theorem KindGroupAxioms.agg {k₀ : K} {Φ : Multiset (K × ℝ × ℝ) → ℝ} (h : KindGroupAxioms k₀ Φ) :
    AggAxioms fun m => Φ (ofKind k₀ m) where
  split ω ω' x m hm := by
    have h1 := hm.weight_pos (ω, x) (Multiset.mem_cons_self _ _)
    have h2 := hm.weight_pos (ω', x) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have hx := hm.power_nonneg (ω, x) (Multiset.mem_cons_self _ _)
    have hg : IsProfile ((ω + ω', x) ::ₘ m) := ⟨Multiset.cons_ne_zero, fun q hq => by
      rcases Multiset.mem_cons.1 hq with rfl | hq
      exacts [add_pos h1 h2, hm.weight_pos q
        (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hq))], fun q hq => by
      rcases Multiset.mem_cons.1 hq with rfl | hq
      exacts [hx, hm.power_nonneg q (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hq))]⟩
    have e := isKindGroup_ofKind k₀ hg
    simp only [ofKind, Multiset.map_cons] at e ⊢
    exact h.split k₀ ω ω' x _ h1 h2 hx e
  separable q m m' hω hx hm hm' := by
    have e := h.separable (k₀, q) _ _ hω hx (isKindGroup_ofKind k₀ hm) (isKindGroup_ofKind k₀ hm')
    simpa only [ofKind, Multiset.map_cons] using e
  ratio c m hc hm := by
    have e := h.ratio c _ hc (isKindGroup_ofKind k₀ hm)
    have e2 : raiseAll c (ofKind k₀ m) = ofKind k₀ (raise c m) := by
      rw [raiseAll, ofKind, ofKind, raise, Multiset.map_map, Multiset.map_map]
      rfl
    rw [e2] at e
    exact e
  noComp := h.noComp
  unit := h.unit

/-! ### A further player adds a fixed amount of powerlessness -/

/-- one player of the reference kind for `v` beings with the power 0 has the powerlessness `v`.

* `K`: the kinds (implicit)
* `k₀`, `Φ`: the reference kind and the power of groups (implicit)
* `ξ`, `hf`: the exponent, for which groups of the reference kind have the formula
* `v`, `hv`: the number of beings

The result is the value of the group. -/
theorem value_lone {k₀ : K} {Φ : Multiset (K × ℝ × ℝ) → ℝ} {ξ : ℝ}
    (hf : ∀ m, IsProfile m → Φ (ofKind k₀ m) = aggOf ξ m) {v : ℝ} (hv : 0 < v) :
    Φ {(k₀, v, 0)} = levelL ξ v := by
  have e := hf {(v, 0)} (isProfile_one hv le_rfl)
  rw [ofKind, Multiset.map_singleton] at e
  rw [e, aggOf, aggLow_singleton, lowOf_zero, mul_one]

/-- **A further player adds a fixed amount.** Whatever the group, the powerlessness `2^(−ξ Φ)` rises
by the same number `a ≥ 0` when the player joins.

* `K`: the kinds (implicit)
* `k₀`, `Φ`: the reference kind and the power of groups (implicit)
* `hs`: what two groups share does not matter for their comparison
* `ξ`, `hξ`, `hf`: the exponent, for which groups of the reference kind have the formula
* `q`, `hω`, `hx`: the further player

The result is that there is such a number. -/
theorem exists_add_of_separable {k₀ : K} {Φ : Multiset (K × ℝ × ℝ) → ℝ}
    (hs : ∀ (q : K × ℝ × ℝ) (m m' : Multiset (K × ℝ × ℝ)), 0 < q.2.1 → 0 ≤ q.2.2 →
      IsKindGroup k₀ m → IsKindGroup k₀ m' → (Φ (q ::ₘ m) ≤ Φ (q ::ₘ m') ↔ Φ m ≤ Φ m'))
    {ξ : ℝ} (hξ : 0 < ξ)
    (hf : ∀ m, IsProfile m → Φ (ofKind k₀ m) = aggOf ξ m) (q : K × ℝ × ℝ)
    (hω : 0 < q.2.1) (hx : 0 ≤ q.2.2) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ m, IsKindGroup k₀ m → lowOf ξ (Φ (q ::ₘ m)) = lowOf ξ (Φ m) + a := by
  have hlone : ∀ {v : ℝ}, 0 < v → IsKindGroup k₀ {(k₀, v, 0)} := fun {v} hv => by
    have e := isKindGroup_ofKind k₀ (isProfile_one hv le_rfl)
    rwa [ofKind, Multiset.map_singleton] at e
  -- a group may be replaced by one player of the reference kind with the same value
  have hrep : ∀ (r : K × ℝ × ℝ), 0 < r.2.1 → 0 ≤ r.2.2 → ∀ m, IsKindGroup k₀ m →
      Φ (r ::ₘ m) = Φ (r ::ₘ {(k₀, lowOf ξ (Φ m), 0)}) := fun r hr hr' m hm => by
    have hv := lowOf_pos ξ (Φ m)
    have e : Φ m = Φ {(k₀, lowOf ξ (Φ m), 0)} := by
      rw [value_lone hf hv, levelL_lowOf hξ.ne']
    exact le_antisymm ((hs r _ _ hr hr' hm (hlone hv)).2 e.le)
      ((hs r _ _ hr hr' (hlone hv) hm).2 e.ge)
  -- the new value as a function of the old one
  set g : ℝ → ℝ := fun v => lowOf ξ (Φ (q ::ₘ {(k₀, v, 0)})) with hg
  have hgpos : ∀ v, 0 < g v := fun v => lowOf_pos _ _
  have hshift : ∀ v w : ℝ, 0 < v → 0 < w → g (v + w) = g v + w := fun v w hv hw => by
    have hq : IsKindGroup k₀ (q ::ₘ {(k₀, v, 0)}) := (hlone hv).cons hω hx
    have e1 : Φ ((k₀, w, 0) ::ₘ q ::ₘ {(k₀, v, 0)}) = levelL ξ (g v + w) := by
      rw [hrep (k₀, w, 0) hw le_rfl _ hq]
      have e := hf ((w, 0) ::ₘ {(g v, 0)}) (isProfile_cons (q := (w, 0)) hw le_rfl
        (isProfile_one (hgpos v) le_rfl))
      rw [ofKind, Multiset.map_cons, Multiset.map_singleton] at e
      rw [e, aggOf, aggLow_cons, aggLow_singleton, lowOf_zero, mul_one, mul_one, add_comm]
    have hw' : IsKindGroup k₀ ((k₀, w, 0) ::ₘ {(k₀, v, 0)}) := (hlone hv).cons hw le_rfl
    have e2 : Φ ((k₀, w, 0) ::ₘ {(k₀, v, 0)}) = levelL ξ (v + w) := by
      have e := hf ((w, 0) ::ₘ {(v, 0)}) (isProfile_cons (q := (w, 0)) hw le_rfl
        (isProfile_one hv le_rfl))
      rw [ofKind, Multiset.map_cons, Multiset.map_singleton] at e
      rw [e, aggOf, aggLow_cons, aggLow_singleton, lowOf_zero, mul_one, mul_one, add_comm]
    have e3 := hrep q hω hx _ hw'
    rw [e2, lowOf_levelL hξ.ne' (add_pos hv hw), Multiset.cons_swap, e1] at e3
    rw [hg]
    show lowOf ξ (Φ (q ::ₘ {(k₀, v + w, 0)})) = _
    rw [← e3, lowOf_levelL hξ.ne' (add_pos (hgpos v) hw)]
  have hlin : ∀ v, 0 < v → g v = v + (g 1 - 1) := fun v hv => by
    have e1 := hshift v 1 hv one_pos
    have e2 := hshift 1 v one_pos hv
    rw [add_comm 1 v] at e2
    linarith
  refine ⟨g 1 - 1, ?_, fun m hm => ?_⟩
  · by_contra hneg
    have hneg : 0 < -(g 1 - 1) := by linarith [not_le.1 hneg]
    have e := hlin _ hneg
    have := hgpos (-(g 1 - 1))
    linarith
  · rw [hrep q hω hx m hm]
    exact hlin _ (lowOf_pos _ _)

/-! ### The theorem -/

/-- the formula from the amounts that single players add.

* `K`: the kinds (implicit)
* `k₀`, `Φ`: the reference kind and the power of groups
* `ξ`, `hξ`: the exponent
* `c`, `h1`: the weights, 1 for the reference kind
* `hf`: groups of the reference kind have the formula without kinds
* `ha`: each further player adds its term
* `m`, `hm`: a group

The result is the formula for the group. -/
theorem kinds_formula {k₀ : K} {Φ : Multiset (K × ℝ × ℝ) → ℝ} {ξ : ℝ} (hξ : 0 < ξ) {c : K → ℝ}
    (h1 : c k₀ = 1) (hf : ∀ m, IsProfile m → Φ (ofKind k₀ m) = aggOf ξ m)
    (ha : ∀ (q : K × ℝ × ℝ) (m : Multiset (K × ℝ × ℝ)), 0 < q.2.1 → 0 ≤ q.2.2 → IsKindGroup k₀ m →
      lowOf ξ (Φ (q ::ₘ m)) = lowOf ξ (Φ m) + q.2.1 * c q.1 * lowOf ξ q.2.2)
    {m : Multiset (K × ℝ × ℝ)} (hm : IsKindGroup k₀ m) : Φ m = levelL ξ (kindLow ξ c m) := by
  obtain ⟨r, hr, hk⟩ := hm.some
  obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hr
  obtain ⟨k, ω, x⟩ := r
  obtain rfl : k = k₀ := hk
  have hω := hm.pos _ (Multiset.mem_cons_self _ _)
  have hx := hm.nonneg _ (Multiset.mem_cons_self _ _)
  have key : ∀ n : Multiset (K × ℝ × ℝ), IsKindGroup k ((k, ω, x) ::ₘ n) →
      lowOf ξ (Φ ((k, ω, x) ::ₘ n)) = kindLow ξ c ((k, ω, x) ::ₘ n) := by
    intro n
    induction n using Multiset.induction_on with
    | empty =>
      intro _
      have e := hf {(ω, x)} (isProfile_one hω hx)
      rw [ofKind, Multiset.map_singleton] at e
      have hpos : 0 < aggLow ξ {(ω, x)} := by
        rw [aggLow_singleton]; exact mul_pos hω (lowOf_pos _ _)
      show lowOf ξ (Φ {(k, ω, x)}) = _
      rw [e, aggOf, lowOf_levelL hξ.ne' hpos, aggLow_singleton, kindLow_cons, h1, mul_one, kindLow,
        Multiset.map_zero, Multiset.sum_zero, add_zero]
    | cons q n ih =>
      intro hn
      have hq : q ∈ (k, ω, x) ::ₘ q ::ₘ n :=
        Multiset.mem_cons_of_mem (Multiset.mem_cons_self q n)
      have hn' : IsKindGroup k ((k, ω, x) ::ₘ n) :=
        ⟨⟨_, Multiset.mem_cons_self _ _, rfl⟩, fun s hs => hn.pos s (by
          rcases Multiset.mem_cons.1 hs with rfl | hs
          exacts [Multiset.mem_cons_self _ _,
            Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs)]), fun s hs => hn.nonneg s (by
          rcases Multiset.mem_cons.1 hs with rfl | hs
          exacts [Multiset.mem_cons_self _ _,
            Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs)])⟩
      rw [Multiset.cons_swap, ha q _ (hn.pos q hq) (hn.nonneg q hq) hn', ih hn', kindLow_cons _ _ q]
      ring
  rw [← key n hm, levelL_lowOf hξ.ne']

/-- **Kinds of players: one weight for each kind is all that is left open.** The axioms on groups
whose players have kinds hold exactly for `−(1/ξ) log₂ ∑ ω c(k) 2^(−ξ x)`, for some `ξ > 0` and
weights `c(k) ≥ 0`, 1 for the reference kind.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `Φ`: the power of a group

The result is the equivalence. -/
theorem kinds_iff (k₀ : K) (Φ : Multiset (K × ℝ × ℝ) → ℝ) :
    KindGroupAxioms k₀ Φ ↔ ∃ (ξ : ℝ) (c : K → ℝ), 0 < ξ ∧ c k₀ = 1 ∧ (∀ k, 0 ≤ c k) ∧
      ∀ m, IsKindGroup k₀ m → Φ m = levelL ξ (kindLow ξ c m) := by
  constructor
  · intro h
    obtain ⟨ξ, hξ, hf⟩ := (aggAxioms_iff _).1 h.agg
    have hex : ∀ (k : K) (ω x : ℝ), ∃ a : ℝ, 0 < ω → 0 ≤ x → 0 ≤ a ∧
        ∀ m, IsKindGroup k₀ m → lowOf ξ (Φ ((k, ω, x) ::ₘ m)) = lowOf ξ (Φ m) + a := by
      intro k ω x
      by_cases hω : 0 < ω
      · by_cases hx : 0 ≤ x
        · obtain ⟨a, h0, ha⟩ := exists_add_of_separable h.separable hξ hf (k, ω, x) hω hx
          exact ⟨a, fun _ _ => ⟨h0, ha⟩⟩
        · exact ⟨0, fun _ h' => absurd h' hx⟩
      · exact ⟨0, fun h' => absurd h' hω⟩
    choose A hA using hex
    have hlone : IsKindGroup k₀ (ofKind k₀ {(1, 0)}) :=
      isKindGroup_ofKind k₀ (isProfile_one one_pos le_rfl)
    -- the amount is proportional to the number of beings
    have hadd : ∀ (k : K) (x : ℝ), 0 ≤ x → ∀ M N, 0 < M → 0 < N →
        A k (M + N) x = A k M x + A k N x :=
      fun k x hx M N hM hN => by
        have e := h.split k M N x _ hM hN hx (hlone.cons (q := (k, M + N, x)) (add_pos hM hN) hx)
        have e1 := (hA k (M + N) x (add_pos hM hN) hx).2 _ hlone
        have e2 := (hA k M x hM hx).2 _ (hlone.cons (q := (k, N, x)) hN hx)
        have e3 := (hA k N x hN hx).2 _ hlone
        rw [e, e2, e3] at e1
        linarith
    have hnum : ∀ (k : K) (ω x : ℝ), 0 < ω → 0 ≤ x → A k ω x = ω * A k 1 x := fun k ω x hω hx => by
      have e := linear_of_additive (u := fun N => A k N x + N)
        (fun N hN => add_pos_of_nonneg_of_pos (hA k N x hN hx).1 hN)
        (fun M N hM hN => by show _ = _; rw [hadd k x hx M N hM hN]; ring) hω
      have e' : A k ω x + ω = (A k 1 x + 1) * ω := e
      linarith
    -- the amount falls with the power like the powerlessness
    have hpow : ∀ (k : K) (x : ℝ), 0 ≤ x → A k 1 x = lowOf ξ x * A k 1 0 := fun k x hx => by
      have e := h.ratio x _ hx (hlone.cons (q := (k, 1, 0)) one_pos le_rfl)
      have e0 := h.ratio x _ hx hlone
      have hr : raiseAll x ((k, 1, 0) ::ₘ ofKind k₀ {(1, 0)}) =
          (k, 1, x) ::ₘ raiseAll x (ofKind k₀ {(1, 0)}) := by
        rw [raiseAll, Multiset.map_cons, raiseAll, zero_add]
      have hg : IsKindGroup k₀ (raiseAll x (ofKind k₀ {(1, 0)})) := by
        have e : raiseAll x (ofKind k₀ {((1 : ℝ), (0 : ℝ))}) = ofKind k₀ {(1, x)} := by
          rw [raiseAll, ofKind, ofKind, Multiset.map_singleton, Multiset.map_singleton,
            Multiset.map_singleton, zero_add]
        rw [e]
        exact isKindGroup_ofKind k₀ (isProfile_one one_pos hx)
      have e1 := (hA k 1 x one_pos hx).2 _ hg
      have e2 := (hA k 1 0 one_pos le_rfl).2 _ hlone
      rw [← hr, e, e0, lowOf_add, lowOf_add, e2] at e1
      linarith
    have h1 : A k₀ 1 0 = 1 := by
      have e := (hA k₀ 1 0 one_pos le_rfl).2 _ hlone
      have e2 := hf ((1, 0) ::ₘ {(1, 0)}) (isProfile_cons (q := (1, 0)) one_pos le_rfl
        (isProfile_one one_pos le_rfl))
      have e3 := hf {(1, 0)} (isProfile_one one_pos le_rfl)
      have hs : aggLow ξ {((1 : ℝ), (0 : ℝ))} = 1 := by
        rw [aggLow_singleton, lowOf_zero, mul_one]
      have ht : aggLow ξ (((1 : ℝ), (0 : ℝ)) ::ₘ {((1 : ℝ), (0 : ℝ))}) = 2 := by
        rw [aggLow_cons, hs, lowOf_zero, mul_one]; norm_num
      rw [aggOf, ht] at e2
      rw [aggOf, hs] at e3
      have e4 : ofKind k₀ (((1 : ℝ), (0 : ℝ)) ::ₘ {((1 : ℝ), (0 : ℝ))}) =
          (k₀, 1, 0) ::ₘ ofKind k₀ {(1, 0)} := by rw [ofKind, Multiset.map_cons, ofKind]
      rw [← e4, e2, e3, lowOf_levelL hξ.ne' two_pos, lowOf_levelL hξ.ne' one_pos] at e
      linarith
    refine ⟨ξ, fun k => A k 1 0, hξ, h1, fun k => (hA k 1 0 one_pos le_rfl).1, fun m hm => ?_⟩
    refine kinds_formula (k₀ := k₀) (c := fun k => A k 1 0) hξ h1 hf (fun q m hω hx hm => ?_) hm
    obtain ⟨k, ω, x⟩ := q
    rw [(hA k ω x hω hx).2 m hm, hnum k ω x hω hx, hpow k x hx]
    ring
  · rintro ⟨ξ, c, hξ, h1, hc, hf⟩
    have hP : ∀ m, IsProfile m → Φ (ofKind k₀ m) = aggOf ξ m := fun m hm => by
      rw [hf _ (isKindGroup_ofKind k₀ hm), kindLow_ofKind ξ h1, aggOf]
    have hagg := (aggAxioms_iff _).2 ⟨ξ, hξ, hP⟩
    refine ⟨fun k ω ω' x m hω hω' hx hm => ?_, fun q m m' hω hx hm hm' => ?_, fun t m ht hm => ?_,
      hagg.noComp, hagg.unit⟩
    · have hm2 : IsKindGroup k₀ ((k, ω, x) ::ₘ (k, ω', x) ::ₘ m) := by
        obtain ⟨r, hr, hk⟩ := hm.some
        refine ⟨?_, fun s hs => ?_, fun s hs => ?_⟩
        · rcases Multiset.mem_cons.1 hr with rfl | hr
          · exact ⟨_, Multiset.mem_cons_self _ _, hk⟩
          · exact ⟨r, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr), hk⟩
        · rcases Multiset.mem_cons.1 hs with rfl | hs
          · exact hω
          rcases Multiset.mem_cons.1 hs with rfl | hs
          exacts [hω', hm.pos s (Multiset.mem_cons_of_mem hs)]
        · rcases Multiset.mem_cons.1 hs with rfl | hs
          · exact hx
          rcases Multiset.mem_cons.1 hs with rfl | hs
          exacts [hx, hm.nonneg s (Multiset.mem_cons_of_mem hs)]
      rw [hf _ hm, hf _ hm2, kindLow_cons, kindLow_cons, kindLow_cons]
      refine congrArg (levelL ξ) ?_
      ring
    · have hq := hm.cons hω hx
      have hq' := hm'.cons hω hx
      rw [hf _ hq, hf _ hq', hf _ hm, hf _ hm', levelL_le_iff hξ (kindLow_pos ξ hc h1 hq)
        (kindLow_pos ξ hc h1 hq'), levelL_le_iff hξ (kindLow_pos ξ hc h1 hm)
        (kindLow_pos ξ hc h1 hm'), kindLow_cons, kindLow_cons, add_le_add_iff_left]
    · have hg : IsKindGroup k₀ (raiseAll t m) := by
        obtain ⟨r, hr, hk⟩ := hm.some
        refine ⟨⟨_, Multiset.mem_map_of_mem _ hr, hk⟩, fun s hs => ?_, fun s hs => ?_⟩
        · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hs
          exact hm.pos p hp
        · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hs
          exact add_nonneg (hm.nonneg p hp) ht
      rw [hf _ hg, hf _ hm, kindLow_raise, levelL_mul ξ (lowOf_pos _ _) (kindLow_pos ξ hc h1 hm),
        levelL_lowOf hξ.ne', add_comm]

/-- the power of two beings with the power 0 determines the exponent.

* `ξ`, `ξ'`: two exponents (implicit)
* `h`: two beings with the power 0 have the same power as a group for both

The result is that the exponents are the same. -/
theorem exponent_inj {ξ ξ' : ℝ} (h : levelL ξ 2 = levelL ξ' 2) : ξ = ξ' := by
  have hlog : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  rwa [levelL, levelL, hlog, mul_one, mul_one, neg_inj, one_div, one_div, inv_inj] at h

/-- **The metric determines the exponent and the weights of all kinds.**

* `K`: the kinds (implicit)
* `k₀`: the reference kind (implicit)
* `Φ`: the power of a group (implicit)
* `ξ`, `ξ'`, `hξ`, `hξ'`: two exponents
* `c`, `c'`, `h1`, `h1'`, `hc`, `hc'`: two lists of weights, 1 for the reference kind, none negative
* `h`, `h'`: the metric has the formula with the first and with the second numbers

The result is that they are the same. -/
theorem kinds_unique {k₀ : K} {Φ : Multiset (K × ℝ × ℝ) → ℝ} {ξ ξ' : ℝ} {c c' : K → ℝ}
    (hξ : 0 < ξ) (hξ' : 0 < ξ') (h1 : c k₀ = 1) (h1' : c' k₀ = 1) (hc : ∀ k, 0 ≤ c k)
    (hc' : ∀ k, 0 ≤ c' k) (h : ∀ m, IsKindGroup k₀ m → Φ m = levelL ξ (kindLow ξ c m))
    (h' : ∀ m, IsKindGroup k₀ m → Φ m = levelL ξ' (kindLow ξ' c' m)) : ξ = ξ' ∧ c = c' := by
  -- two beings of the reference kind with the power 0 have the value `−1/ξ`
  have hlone : ∀ {v : ℝ}, 0 < v → IsKindGroup k₀ {(k₀, v, 0)} := fun {v} hv => by
    have e := isKindGroup_ofKind k₀ (isProfile_one hv le_rfl)
    rwa [ofKind, Multiset.map_singleton] at e
  have hv : ∀ (ξ : ℝ) (c : K → ℝ), c k₀ = 1 → ∀ v : ℝ, kindLow ξ c {(k₀, v, 0)} = v :=
    fun ξ c h1 v => by
      show kindLow ξ c ((k₀, v, 0) ::ₘ 0) = v
      rw [kindLow_cons, h1, lowOf_zero, mul_one, mul_one, kindLow, Multiset.map_zero,
        Multiset.sum_zero, add_zero]
  have e : levelL ξ 2 = levelL ξ' 2 := by
    have e1 := h _ (hlone two_pos)
    have e2 := h' _ (hlone two_pos)
    rw [hv ξ c h1] at e1
    rw [hv ξ' c' h1'] at e2
    exact e1.symm.trans e2
  obtain rfl := exponent_inj e
  refine ⟨rfl, funext fun k => ?_⟩
  have hg : IsKindGroup k₀ ((k, 1, 0) ::ₘ {(k₀, 1, 0)}) :=
    (hlone one_pos).cons (q := (k, 1, 0)) one_pos le_rfl
  have e := (h _ hg).symm.trans (h' _ hg)
  have e2 := congrArg (lowOf ξ) e
  rw [lowOf_levelL hξ.ne' (kindLow_pos ξ hc h1 hg), lowOf_levelL hξ.ne' (kindLow_pos ξ hc' h1' hg),
    kindLow_cons, kindLow_cons, hv ξ c h1, hv ξ c' h1', lowOf_zero, one_mul, one_mul, mul_one,
    mul_one] at e2
  linarith

/-! ### The same for a given exponent -/

/-- **The metric with given weights of the kinds**: `Φ = −(1/ξ) log₂ ∑ ω c(k) 2^(−ξ x)`.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `ξ`: the exponent
* `c`: the weight of each kind
* `Φ`: the power of a group

The result is a proposition, the conjunction of the fields. -/
structure HasKindWeights (k₀ : K) (ξ : ℝ) (c : K → ℝ) (Φ : Multiset (K × ℝ × ℝ) → ℝ) : Prop where
  /-- no weight is negative -/
  nonneg : ∀ k, 0 ≤ c k
  /-- the reference kind counts in full -/
  one : c k₀ = 1
  /-- the formula -/
  eq : ∀ m, IsKindGroup k₀ m → Φ m = levelL ξ (kindLow ξ c m)

/-- **The theorem on kinds for a given exponent**: if groups of the reference kind have the
published power with the exponent `ξ`, the axioms leave exactly one weight for each kind.

* `K`: the kinds (implicit)
* `ξ`, `hξ`: the exponent, which is positive (`ξ` implicit)
* `k₀`: the reference kind
* `Φ`: the power of a group

The result is the equivalence. -/
theorem kinds_living_iff {ξ : ℝ} (hξ : 0 < ξ) (k₀ : K) (Φ : Multiset (K × ℝ × ℝ) → ℝ) :
    (KindGroupAxioms k₀ Φ ∧ ∀ m, IsProfile m → Φ (ofKind k₀ m) = aggOf ξ m) ↔
      ∃ c, HasKindWeights k₀ ξ c Φ := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨ξ', c, hξ', hc1, hc, hf⟩ := (kinds_iff _ Φ).1 h1
    have hp : IsProfile {((2 : ℝ), (0 : ℝ))} := isProfile_one two_pos le_rfl
    have e := (hf _ (isKindGroup_ofKind _ hp)).symm.trans (h2 _ hp)
    rw [kindLow_ofKind ξ' hc1, aggOf, aggLow_singleton, aggLow_singleton, lowOf_zero, lowOf_zero,
      mul_one] at e
    obtain rfl := exponent_inj e
    exact ⟨c, hc, hc1, hf⟩
  · rintro ⟨c, h⟩
    exact ⟨(kinds_iff _ Φ).2 ⟨ξ, c, hξ, h.one, h.nonneg, h.eq⟩, fun m hm => by
      rw [h.eq _ (isKindGroup_ofKind _ hm), kindLow_ofKind ξ h.one, aggOf]⟩

/-- less powerlessness of the group is more power.

* `K`: the kinds (implicit)
* `k₀`, `ξ`, `c`, `Φ`: the reference kind, the exponent, the weights and the power (implicit)
* `h`: the power has these weights
* `η`, `hη`, `hξ`: an exponent over time; both exponents are positive (`η` implicit)
* `g`, `g'`, `hg`, `hg'`: two groups (`g`, `g'` implicit)

The result is that the two orders are the same. -/
theorem HasKindWeights.low_le_iff {k₀ : K} {ξ : ℝ} {c : K → ℝ} {Φ : Multiset (K × ℝ × ℝ) → ℝ}
    (h : HasKindWeights k₀ ξ c Φ) {η : ℝ} (hη : 0 < η) (hξ : 0 < ξ) {g g' : Multiset (K × ℝ × ℝ)}
    (hg : IsKindGroup k₀ g) (hg' : IsKindGroup k₀ g') :
    lowOf η (Φ g) ≤ lowOf η (Φ g') ↔ kindLow ξ c g ≤ kindLow ξ c g' := by
  rw [← not_lt, lowOf_lt_iff hη, not_lt, h.eq g hg, h.eq g' hg',
    levelL_le_iff hξ (kindLow_pos _ h.nonneg h.one hg') (kindLow_pos _ h.nonneg h.one hg)]

/-- equal powerlessness of the groups is equal power.

* `K`: the kinds (implicit)
* `k₀`, `ξ`, `c`, `Φ`: the reference kind, the exponent, the weights and the power (implicit)
* `h`: the power has these weights
* `η`, `hη`, `hξ`: an exponent over time; both exponents are positive (`η` implicit)
* `g`, `g'`, `hg`, `hg'`: two groups (`g`, `g'` implicit)

The result is the equivalence. -/
theorem HasKindWeights.low_eq_iff {k₀ : K} {ξ : ℝ} {c : K → ℝ} {Φ : Multiset (K × ℝ × ℝ) → ℝ}
    (h : HasKindWeights k₀ ξ c Φ) {η : ℝ} (hη : 0 < η) (hξ : 0 < ξ) {g g' : Multiset (K × ℝ × ℝ)}
    (hg : IsKindGroup k₀ g) (hg' : IsKindGroup k₀ g') :
    lowOf η (Φ g) = lowOf η (Φ g') ↔ kindLow ξ c g = kindLow ξ c g' := by
  rw [le_antisymm_iff, le_antisymm_iff, h.low_le_iff hη hξ hg hg', h.low_le_iff hη hξ hg' hg]

end Births

end SafeAgents

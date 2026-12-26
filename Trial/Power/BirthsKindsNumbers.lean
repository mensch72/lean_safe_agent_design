import Trial.Power.BirthsAnyKinds
import Trial.Power.BirthsKinds

/-!
# Groups with players of several kinds, and a divisor: the axioms

A group is a list of players. A player is of a **kind**, stands for a number `ω > 0` of beings and
has a power `x ≥ 0`; at least one player is of the reference kind (`IsKindGroup`). In
`Trial/Power/BirthsKinds.lean` a further player changes no comparison of any two groups, and one
weight for each kind is left. In `Trial/Power/BirthsNumbers.lean` there are no kinds, a further
player changes no comparison of two groups **of the same number** of humans, and a divisor that
reads this number is left. Here both are put together (`KindNumbersAxioms`):

* a player can be split into two of the same kind with the same power,
* a further player changes no comparison of two groups with the same number of beings **of each
  kind** (`kindNumbers`),
* if all powers rise by `c ≥ 0`, the power of the group rises by `c`,
* for groups of the reference kind alone: the power of one player does not make up for the rest.

What is left are the values (`kindDivided`)

`Φ = −(1/ξ) log₂ (∑ ω c(k) 2^(−ξ x) / u(numbers of each kind))`,

with one weight `c(k) ≥ 0` for each kind, 1 for the reference kind, and one divisor `u > 0` that may
read the numbers of all kinds. This file has the definitions and shows that these values meet the
axioms (`HasKindDivisor.axioms`). That there are no others is in
`Trial/Power/BirthsKindsNumbersForm.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Births

variable {K : Type*}

/-! ### The numbers of each kind -/

/-- **How many beings of each kind there are in a group.**

* `K`: the kinds (implicit)
* `m`: the players, each with its kind, its number of beings and their power

The result is a function that is 0 for all but finitely many kinds. -/
noncomputable def kindNumbers (m : Multiset (K × ℝ × ℝ)) : K →₀ ℝ :=
  (m.map fun q => Finsupp.single q.1 q.2.1).sum

/-- one more player adds its beings to its kind.

* `K`: the kinds (implicit)
* `q`, `m`: the further player and the group

The result is the equation. -/
theorem kindNumbers_cons (q : K × ℝ × ℝ) (m : Multiset (K × ℝ × ℝ)) :
    kindNumbers (q ::ₘ m) = Finsupp.single q.1 q.2.1 + kindNumbers m := by
  rw [kindNumbers, Multiset.map_cons, Multiset.sum_cons, kindNumbers]

/-- the numbers of two groups together.

* `K`: the kinds (implicit)
* `m`, `n`: the groups

The result is the equation. -/
theorem kindNumbers_add (m n : Multiset (K × ℝ × ℝ)) :
    kindNumbers (m + n) = kindNumbers m + kindNumbers n := by
  rw [kindNumbers, Multiset.map_add, Multiset.sum_add, kindNumbers, kindNumbers]

/-- the numbers do not depend on the powers.

* `K`: the kinds (implicit)
* `f`: a change of the powers
* `m`: the group

The result is the equation. -/
theorem kindNumbers_map (f : ℝ → ℝ) (m : Multiset (K × ℝ × ℝ)) :
    kindNumbers (m.map fun q => (q.1, q.2.1, f q.2.2)) = kindNumbers m := by
  rw [kindNumbers, Multiset.map_map, kindNumbers]
  rfl

/-- in a group of one kind the number of this kind is the number of all.

* `K`: the kinds (implicit)
* `k`: the kind
* `m`: the group without kinds

The result is the equation. -/
theorem kindNumbers_ofKind (k : K) (m : Multiset (ℝ × ℝ)) :
    kindNumbers (ofKind k m) = Finsupp.single k (size m) := by
  induction m using Multiset.induction_on with
  | empty => simp [kindNumbers, ofKind, size]
  | cons q m ih =>
    rw [show size (q ::ₘ m) = q.1 + size m from size_cons q.1 q.2 m, Finsupp.single_add, ← ih,
      ofKind, Multiset.map_cons, kindNumbers_cons, ofKind]

/-! ### The axioms -/

/-- **The axioms on the power of a group with players of several kinds, where only groups with the
same numbers are compared**: (P1), (P3), (P2) for groups with the same number of beings of each
kind, and (P4) for groups of the reference kind.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `Φ`: the power of a group

The result is a proposition, the conjunction of the fields. -/
structure KindNumbersAxioms (k₀ : K) (Φ : Multiset (K × ℝ × ℝ) → ℝ) : Prop where
  /-- a player can be split into two of the same kind with the same power -/
  split : ∀ (k : K) (ω ω' x : ℝ) (m : Multiset (K × ℝ × ℝ)), 0 < ω → 0 < ω' → 0 ≤ x →
    IsKindGroup k₀ ((k, ω + ω', x) ::ₘ m) →
      Φ ((k, ω + ω', x) ::ₘ m) = Φ ((k, ω, x) ::ₘ (k, ω', x) ::ₘ m)
  /-- one and the same further player, of any kind, changes no comparison of two groups that have
  the same number of beings of each kind -/
  separable : ∀ (q : K × ℝ × ℝ) (m m' : Multiset (K × ℝ × ℝ)), 0 < q.2.1 → 0 ≤ q.2.2 →
    IsKindGroup k₀ m → IsKindGroup k₀ m' → kindNumbers m = kindNumbers m' →
      (Φ (q ::ₘ m) ≤ Φ (q ::ₘ m') ↔ Φ m ≤ Φ m')
  /-- a common gain counts in full -/
  ratio : CommonGain k₀ Φ
  /-- no power of one player of the reference kind makes up for the rest -/
  noComp : AxiomNoComp fun m => Φ (ofKind k₀ m)

/-- the axioms of `Trial/Power/BirthsKinds.lean`, where a further player changes no comparison of
any two groups, imply the axioms here.

* `K`: the kinds (implicit)
* `k₀`, `Φ`: the reference kind and the power of a group (implicit)
* `h`: the axioms for all groups

The result is that the axioms here hold. -/
theorem KindGroupAxioms.numbers {k₀ : K} {Φ : Multiset (K × ℝ × ℝ) → ℝ}
    (h : KindGroupAxioms k₀ Φ) : KindNumbersAxioms k₀ Φ where
  split := h.split
  separable q m m' hω hx hm hm' _ := h.separable q m m' hω hx hm hm'
  ratio := h.ratio
  noComp := h.noComp

/-- groups of the reference kind alone meet the axioms of `Trial/Power/BirthsNumbers.lean`.

* `K`: the kinds (implicit)
* `k₀`, `Φ`: the reference kind and the power of a group (implicit)
* `h`: the axioms

The result is the list of axioms without kinds. -/
theorem KindNumbersAxioms.oneKind {k₀ : K} {Φ : Multiset (K × ℝ × ℝ) → ℝ}
    (h : KindNumbersAxioms k₀ Φ) :
    EqualNumbers (atOnce k₀ Φ) ∧ AxiomNoComp (atOnce k₀ Φ) := by
  refine ⟨⟨fun ω ω' x m hm => ?_, fun q m m' hω hx hm hm' e => ?_, fun c m hc hm => ?_⟩, h.noComp⟩
  · have h1 := hm.weight_pos (ω, x) (Multiset.mem_cons_self _ _)
    have h2 := hm.weight_pos (ω', x) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have hx := hm.power_nonneg (ω, x) (Multiset.mem_cons_self _ _)
    have hg : IsProfile ((ω + ω', x) ::ₘ m) := ⟨Multiset.cons_ne_zero, fun q hq => by
      rcases Multiset.mem_cons.1 hq with rfl | hq
      exacts [add_pos h1 h2, hm.weight_pos q
        (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hq))], fun q hq => by
      rcases Multiset.mem_cons.1 hq with rfl | hq
      exacts [hx, hm.power_nonneg q (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hq))]⟩
    have e := isKindGroup_ofKind k₀ hg
    simp only [atOnce, ofKind, Multiset.map_cons] at e ⊢
    exact h.split k₀ ω ω' x _ h1 h2 hx e
  · have e := h.separable (k₀, q) _ _ hω hx (isKindGroup_ofKind k₀ hm) (isKindGroup_ofKind k₀ hm')
      (by rw [kindNumbers_ofKind, kindNumbers_ofKind, e])
    simpa only [atOnce, ofKind, Multiset.map_cons] using e
  · have e := h.ratio c _ hc (isKindGroup_ofKind k₀ hm)
    have e2 : raiseAll c (ofKind k₀ m) = ofKind k₀ (raise c m) := by
      rw [raiseAll, ofKind, ofKind, raise, Multiset.map_map, Multiset.map_map]
      rfl
    rw [e2] at e
    exact e

/-! ### The values with weights and a divisor -/

/-- **The value with a weight for each kind and a divisor**:
`−(1/ξ) log₂ (∑ ω c(k) 2^(−ξ x) / u(numbers of each kind))`.

* `K`: the kinds (implicit)
* `ξ`: the exponent, positive in all statements
* `c`: the weight of each kind
* `u`: the number by which the sum is divided, as a function of the numbers of all kinds
* `m`: the group

The result is a power. -/
noncomputable def kindDivided (ξ : ℝ) (c : K → ℝ) (u : (K →₀ ℝ) → ℝ) (m : Multiset (K × ℝ × ℝ)) :
    ℝ := levelL ξ (kindLow ξ c m / u (kindNumbers m))

/-- with the divisor 1 it is the value of `Trial/Power/BirthsKinds.lean`.

* `K`: the kinds (implicit)
* `ξ`, `c`: the exponent and the weights
* `m`: the group

The result is the equation. -/
theorem kindDivided_one (ξ : ℝ) (c : K → ℝ) (m : Multiset (K × ℝ × ℝ)) :
    kindDivided ξ c (fun _ => 1) m = levelL ξ (kindLow ξ c m) := by
  rw [kindDivided, div_one]

/-- groups of the reference kind have the value of `Trial/Power/BirthsNumbers.lean`.

* `K`: the kinds (implicit)
* `ξ`, `c`, `u`: the exponent, the weights and the divisor (`c` implicit)
* `k₀`, `h1`: the reference kind, which has the weight 1 (`k₀` implicit)
* `m`: the group without kinds

The result is the equation. -/
theorem kindDivided_ofKind (ξ : ℝ) {c : K → ℝ} (u : (K →₀ ℝ) → ℝ) {k₀ : K} (h1 : c k₀ = 1)
    (m : Multiset (ℝ × ℝ)) :
    kindDivided ξ c u (ofKind k₀ m) = dividedBy ξ (fun N => u (Finsupp.single k₀ N)) m := by
  rw [kindDivided, kindLow_ofKind ξ h1, kindNumbers_ofKind, dividedBy]

/-- **A power of groups has weights for the kinds and a divisor**: `Φ = kindDivided ξ c u`.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `ξ`: the exponent
* `c`: the weight of each kind
* `u`: the divisor, a function of the numbers of all kinds
* `Φ`: the power of a group

The result is a proposition, the conjunction of the fields. -/
structure HasKindDivisor (k₀ : K) (ξ : ℝ) (c : K → ℝ) (u : (K →₀ ℝ) → ℝ)
    (Φ : Multiset (K × ℝ × ℝ) → ℝ) : Prop where
  /-- the exponent is positive -/
  pos : 0 < ξ
  /-- the reference kind counts in full -/
  one : c k₀ = 1
  /-- no weight is negative -/
  nonneg : ∀ k, 0 ≤ c k
  /-- the divisor is positive -/
  num_pos : ∀ N, 0 < u N
  /-- the formula -/
  form : ∀ m, IsKindGroup k₀ m → Φ m = kindDivided ξ c u m

/-- the powerlessness of a group with weights and a divisor.

* `K`: the kinds (implicit)
* `k₀`, `ξ`, `c`, `u`, `Φ`: the reference kind, the exponent, the weights, the divisor and the power
  of a group (implicit)
* `h`: the power has these weights and this divisor
* `m`, `hm`: the group (`m` implicit)

The result is the equation `2^(−ξ Φ) = ∑ ω c(k) 2^(−ξ x) / u`. -/
theorem HasKindDivisor.low {k₀ : K} {ξ : ℝ} {c : K → ℝ} {u : (K →₀ ℝ) → ℝ}
    {Φ : Multiset (K × ℝ × ℝ) → ℝ} (h : HasKindDivisor k₀ ξ c u Φ) {m : Multiset (K × ℝ × ℝ)}
    (hm : IsKindGroup k₀ m) : lowOf ξ (Φ m) = kindLow ξ c m / u (kindNumbers m) := by
  rw [h.form m hm, kindDivided,
    lowOf_levelL h.pos.ne' (div_pos (kindLow_pos ξ h.nonneg h.one hm) (h.num_pos _))]

/-- a player split into two is still a group.

* `K`: the kinds (implicit)
* `k₀`: the reference kind (implicit)
* `k`, `ω`, `ω'`, `x`, `hω`, `hω'`, `hx`: the player, for two positive numbers of beings together,
  with a power that is not negative (the first four implicit)
* `m`, `hm`: the other players, and that the whole is a group (`m` implicit)

The result is that the group with the two players is one. -/
theorem IsKindGroup.split {k₀ k : K} {ω ω' x : ℝ} (hω : 0 < ω) (hω' : 0 < ω') (hx : 0 ≤ x)
    {m : Multiset (K × ℝ × ℝ)} (hm : IsKindGroup k₀ ((k, ω + ω', x) ::ₘ m)) :
    IsKindGroup k₀ ((k, ω, x) ::ₘ (k, ω', x) ::ₘ m) := by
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

/-- **The values with weights and a divisor meet the axioms.**

* `K`: the kinds (implicit)
* `k₀`, `ξ`, `c`, `u`, `Φ`: the reference kind, the exponent, the weights, the divisor and the power
  of a group (implicit)
* `h`: the power has these weights and this divisor

The result is that the axioms hold. -/
theorem HasKindDivisor.axioms {k₀ : K} {ξ : ℝ} {c : K → ℝ} {u : (K →₀ ℝ) → ℝ}
    {Φ : Multiset (K × ℝ × ℝ) → ℝ} (h : HasKindDivisor k₀ ξ c u Φ) : KindNumbersAxioms k₀ Φ := by
  obtain ⟨hξ, h1, hc, hu, h⟩ := h
  refine ⟨fun k ω ω' x m hω hω' hx hm => ?_, fun q m m' hω hx hm hm' e => ?_, fun t m ht hm => ?_,
    ?_⟩
  · rw [h _ hm, h _ (hm.split hω hω' hx), kindDivided, kindDivided, kindLow_cons, kindLow_cons,
      kindLow_cons, kindNumbers_cons, kindNumbers_cons, kindNumbers_cons, Finsupp.single_add,
      add_assoc]
    refine congrArg (fun y => levelL ξ (y / _)) ?_
    ring
  · have hq := hm.cons hω hx
    have hq' := hm'.cons hω hx
    have hd : ∀ {g : Multiset (K × ℝ × ℝ)}, IsKindGroup k₀ g →
        0 < kindLow ξ c g / u (kindNumbers g) := fun hg => div_pos (kindLow_pos ξ hc h1 hg) (hu _)
    rw [h _ hq, h _ hq', h _ hm, h _ hm', kindDivided, kindDivided, kindDivided, kindDivided,
      levelL_le_iff hξ (hd hq) (hd hq'), levelL_le_iff hξ (hd hm) (hd hm'), kindNumbers_cons,
      kindNumbers_cons, e, div_le_div_iff_of_pos_right (hu _), div_le_div_iff_of_pos_right (hu _),
      kindLow_cons, kindLow_cons, add_le_add_iff_left]
  · have hn : kindNumbers (raiseAll t m) = kindNumbers m := kindNumbers_map (fun x => x + t) m
    rw [h _ (isKindGroup_raiseAll ht hm), h _ hm, kindDivided, kindDivided, kindLow_raise, hn,
      mul_div_assoc, levelL_mul ξ (lowOf_pos _ _) (div_pos (kindLow_pos ξ hc h1 hm) (hu _)),
      levelL_lowOf hξ.ne', add_comm]
  · exact ((numbers_iff _).2 ⟨ξ, fun N => u (Finsupp.single k₀ N), hξ, fun N _ => hu _,
      fun m hm => by rw [h _ (isKindGroup_ofKind k₀ hm), kindDivided_ofKind ξ u h1]⟩).2

end Births

end SafeAgents

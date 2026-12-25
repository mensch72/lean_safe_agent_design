import Trial.Power.WholeAggCore

/-!
# Trial: the axioms on aggregate power characterise the note's level P, on profiles

For the definitions of `WholeAggRule.lean`; the reduction to real numbers is in
`WholeAggCore.lean`.

* **`aggForms_iff`**: a function on profiles is split, separable and has the ratio property, (P1) to
  (P3), if and only if it is `−(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h) + c` on every profile, for some `ξ ≠ 0`
  of either sign and some constant `c`.
* **`aggAxioms_iff`**: with (P4) and (P5) in addition, if and only if it is the note's aggregate
  with some `ξ > 0`. So no compensation fixes the sign of `ξ`, and the unit fixes the constant.
* `aggOf_unique`: the number `ξ` is determined by the aggregate. Which `ξ` it is, the axioms do not
  say.
* `aggOf_strictMono`, `aggOf_cons_le`: the note's aggregate increases strictly with each power, and
  for `ξ > 0` a further player, however powerful, never raises it. So (P4) holds for every group.

All weights `ω_h > 0` are allowed, not only whole numbers, and no continuity is assumed.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeAgg

open WholeLow

/-! ### The powerlessness of a group -/

/-- the powerlessness of a group with one more player.

* `ξ`: the exponent
* `q`: the player
* `m`: the group

The result is `aggLow ξ (q ::ₘ m) = q.1 * lowOf ξ q.2 + aggLow ξ m`. -/
theorem aggLow_cons (ξ : ℝ) (q : ℝ × ℝ) (m : Multiset (ℝ × ℝ)) :
    aggLow ξ (q ::ₘ m) = q.1 * lowOf ξ q.2 + aggLow ξ m := by
  rw [aggLow, Multiset.map_cons, Multiset.sum_cons, aggLow]

/-- the powerlessness of one player.

* `ξ`: the exponent
* `q`: the player

The result is `aggLow ξ {q} = q.1 * lowOf ξ q.2`. -/
theorem aggLow_singleton (ξ : ℝ) (q : ℝ × ℝ) : aggLow ξ {q} = q.1 * lowOf ξ q.2 := by
  rw [aggLow, Multiset.map_singleton, Multiset.sum_singleton]

/-- the powerlessness of a group is not negative.

* `ξ`: the exponent
* `m`: the group (implicit)
* `hw`: its weights are positive

The result is `0 ≤ aggLow ξ m`. -/
theorem aggLow_nonneg (ξ : ℝ) {m : Multiset (ℝ × ℝ)} (hw : ∀ q ∈ m, 0 < q.1) :
    0 ≤ aggLow ξ m :=
  Multiset.sum_nonneg fun x hx => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hx
    exact (mul_pos (hw q hq) (lowOf_pos ξ q.2)).le

/-- the powerlessness of a group with a player is positive.

* `ξ`: the exponent
* `m`: the group (implicit)
* `hne`: it has a player
* `hw`: its weights are positive

The result is `0 < aggLow ξ m`. -/
theorem aggLow_pos (ξ : ℝ) {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hw : ∀ q ∈ m, 0 < q.1) :
    0 < aggLow ξ m := by
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hq
  rw [aggLow_cons]
  exact add_pos_of_pos_of_nonneg (mul_pos (hw q hq) (lowOf_pos ξ q.2))
    (aggLow_nonneg ξ fun r hr => hw r (Multiset.mem_cons_of_mem hr))

/-- raising all powers multiplies the powerlessness.

* `ξ`: the exponent
* `c`: the amount
* `m`: the group

The result is `aggLow ξ (raise c m) = lowOf ξ c * aggLow ξ m`. -/
theorem aggLow_raise (ξ c : ℝ) (m : Multiset (ℝ × ℝ)) :
    aggLow ξ (raise c m) = lowOf ξ c * aggLow ξ m := by
  rw [aggLow, raise, Multiset.map_map, aggLow, ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
  simp only [Function.comp, lowOf_add]
  ring

/-! ### The level of a powerlessness -/

/-- the level of a product is the sum of the levels.

* `ξ`: the exponent
* `x`, `y`: the two factors (implicit)
* `hx`, `hy`: they are positive

The result is `levelL ξ (x * y) = levelL ξ x + levelL ξ y`. -/
theorem levelL_mul (ξ : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    levelL ξ (x * y) = levelL ξ x + levelL ξ y := by
  rw [levelL, levelL, levelL, Real.logb_mul hx.ne' hy.ne']
  ring

/-- for a positive exponent the level falls when powerlessness grows.

* `ξ`: the exponent (implicit)
* `hξ`: it is positive
* `x`, `y`: two positive numbers (implicit)
* `hx`, `hy`: they are positive

The result is `levelL ξ x ≤ levelL ξ y ↔ y ≤ x`. -/
theorem levelL_le_iff {ξ : ℝ} (hξ : 0 < ξ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    levelL ξ x ≤ levelL ξ y ↔ y ≤ x := by
  rw [levelL, levelL, mul_le_mul_left_of_neg (neg_neg_of_pos (one_div_pos.2 hξ)),
    Real.logb_le_logb one_lt_two hy hx]

/-- for a negative exponent the level grows with the number.

* `ξ`: the exponent (implicit)
* `hξ`: it is negative
* `x`, `y`: two positive numbers (implicit)
* `hx`, `hy`: they are positive

The result is `levelL ξ x ≤ levelL ξ y ↔ x ≤ y`. -/
theorem levelL_le_iff_neg {ξ : ℝ} (hξ : ξ < 0) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    levelL ξ x ≤ levelL ξ y ↔ x ≤ y := by
  rw [levelL, levelL, mul_le_mul_iff_right₀ (neg_pos.2 (one_div_neg.2 hξ)),
    Real.logb_le_logb one_lt_two hx hy]

/-! ### From the axioms to the form -/

/-- **From the axioms (P1) to (P3) to the form**, with powers of any sign, for an aggregate that is
0 at one player of weight 1 and power 0.

* `Φ`: the aggregate on profiles (implicit)
* `hsp`: the split axiom
* `hs`: separability
* `h`: the ratio axiom
* `h1`: a player of weight 1 and power 0 has the aggregate 0

The result is a number `ξ ≠ 0` with `ext Φ m = aggOf ξ m` for every group `m` that has a player
and positive weights. -/
theorem ext_eq_aggOf {Φ : Multiset (ℝ × ℝ) → ℝ} (hsp : AxiomSplit Φ) (hs : AxiomSeparable Φ)
    (h : AxiomRatio Φ) (h1 : Φ {(1, 0)} = 0) : ∃ ξ : ℝ, ξ ≠ 0 ∧
      ∀ m : Multiset (ℝ × ℝ), m ≠ 0 → (∀ q ∈ m, 0 < q.1) → ext Φ m = aggOf ξ m := by
  have J := joinLaws hsp hs h h1
  have h2 := J.two_ne_zero
  have hsing : ∀ {q : ℝ × ℝ}, 0 < q.1 → ∀ r ∈ ({q} : Multiset (ℝ × ℝ)), 0 < r.1 :=
    fun {q} hq r hr => by
      rw [Multiset.mem_singleton.1 hr]
      exact hq
  obtain ⟨ξ, hξdef⟩ : ∃ ξ, ξ = -(1 / ext Φ {(2, 0)}) := ⟨_, rfl⟩
  have hξ : ξ ≠ 0 := by
    rw [hξdef]
    exact neg_ne_zero.2 (one_div_ne_zero h2)
  -- one player with the power 0
  have hW : ∀ {ω : ℝ}, 0 < ω → ext Φ {(ω, 0)} = levelL ξ ω := fun {ω} hω => by
    have e : ext Φ {(ω, 0)} = ext Φ {(2, 0)} * Real.logb 2 ω := J.eq_log hω
    rw [e, levelL, hξdef, one_div_neg_eq_neg_one_div, neg_neg, one_div_one_div]
  -- one player
  have hone : ∀ {q : ℝ × ℝ}, 0 < q.1 → ext Φ {q} = levelL ξ (q.1 * lowOf ξ q.2) :=
    fun {q} hq => by
      have e := ext_raise h (m := {(q.1, 0)}) (Multiset.singleton_ne_zero _) (hsing hq) q.2
      rw [raise, Multiset.map_singleton, zero_add, hW hq] at e
      rw [levelL_mul ξ hq (lowOf_pos ξ q.2), levelL_lowOf hξ]
      exact e
  refine ⟨ξ, hξ, fun m => ?_⟩
  induction m using Multiset.induction_on with
  | empty => exact fun hne => absurd rfl hne
  | cons q m ih =>
    intro _ hw
    have hq : 0 < q.1 := hw q (Multiset.mem_cons_self _ _)
    have hm : ∀ r ∈ m, 0 < r.1 := fun r hr => hw r (Multiset.mem_cons_of_mem hr)
    rcases eq_or_ne m 0 with rfl | hne
    · rw [aggOf, show q ::ₘ (0 : Multiset (ℝ × ℝ)) = {q} from rfl, aggLow_singleton]
      exact hone hq
    · have hp := mul_pos hq (lowOf_pos ξ q.2)
      have hp' := aggLow_pos ξ hne hm
      rw [ext_cons h hs h1 hq hne hm, ih hne hm, hone hq, aggOf, ← hW hp, ← hW hp', aggOf,
        aggLow_cons, ← hW (add_pos hp hp')]
      exact (J.add _ _ hp hp').symm

/-! ### The form meets the axioms -/

/-- the form is split.

* `ξ`: the exponent

The result is `AxiomSplit (aggOf ξ)`. -/
theorem aggOf_split (ξ : ℝ) : AxiomSplit (aggOf ξ) := fun ω ω' x m _ => by
  rw [aggOf, aggOf, aggLow_cons, aggLow_cons, aggLow_cons]
  refine congrArg (levelL ξ) ?_
  ring

/-- the form is separable, for an exponent of either sign.

* `ξ`: the exponent (implicit)
* `hξ`: it is not 0

The result is `AxiomSeparable (aggOf ξ)`. -/
theorem aggOf_separable {ξ : ℝ} (hξ : ξ ≠ 0) : AxiomSeparable (aggOf ξ) :=
  fun q m m' hq _ hm hm' => by
    have hp := mul_pos hq (lowOf_pos ξ q.2)
    have h1 := aggLow_pos ξ hm.ne_zero hm.weight_pos
    have h2 := aggLow_pos ξ hm'.ne_zero hm'.weight_pos
    rw [aggOf, aggOf, aggOf, aggOf, aggLow_cons, aggLow_cons]
    rcases lt_or_gt_of_ne hξ with h | h
    · rw [levelL_le_iff_neg h (add_pos hp h1) (add_pos hp h2), levelL_le_iff_neg h h1 h2,
        add_le_add_iff_left]
    · rw [levelL_le_iff h (add_pos hp h1) (add_pos hp h2), levelL_le_iff h h1 h2,
        add_le_add_iff_left]

/-- the form has the ratio property.

* `ξ`: the exponent (implicit)
* `hξ`: it is not 0

The result is `AxiomRatio (aggOf ξ)`. -/
theorem aggOf_ratio {ξ : ℝ} (hξ : ξ ≠ 0) : AxiomRatio (aggOf ξ) := fun c m _ hm => by
  rw [aggOf, aggLow_raise, levelL_mul ξ (lowOf_pos ξ c) (aggLow_pos ξ hm.ne_zero hm.weight_pos),
    levelL_lowOf hξ, aggOf, add_comm]

/-- the form at one player of weight 1.

* `ξ`: the exponent (implicit)
* `hξ`: it is not 0
* `x`: the power

The result is `aggOf ξ {(1, x)} = x`. -/
theorem aggOf_one {ξ : ℝ} (hξ : ξ ≠ 0) (x : ℝ) : aggOf ξ {(1, x)} = x := by
  rw [aggOf, aggLow_singleton, one_mul, levelL_lowOf hξ]

/-- **For `ξ > 0` a further player never raises the aggregate**, however powerful it is. So (P4)
holds for every group and every weight.

* `ξ`: the exponent (implicit)
* `hξ`: it is positive
* `q`: the further player (implicit)
* `hq`: its weight is positive
* `m`: the group (implicit)
* `hne`: it has a player
* `hw`: its weights are positive

The result is `aggOf ξ (q ::ₘ m) ≤ aggOf ξ m`. -/
theorem aggOf_cons_le {ξ : ℝ} (hξ : 0 < ξ) {q : ℝ × ℝ} (hq : 0 < q.1) {m : Multiset (ℝ × ℝ)}
    (hne : m ≠ 0) (hw : ∀ r ∈ m, 0 < r.1) : aggOf ξ (q ::ₘ m) ≤ aggOf ξ m := by
  have hp := mul_pos hq (lowOf_pos ξ q.2)
  have hm := aggLow_pos ξ hne hw
  rw [aggOf, aggOf, aggLow_cons, levelL_le_iff hξ (add_pos hp hm) hm]
  linarith

/-- for `ξ < 0` one player can make up for any group: the aggregate is at least the value of that
player alone.

* `ξ`: the exponent (implicit)
* `hξ`: it is negative
* `ω`: the weight of the player (implicit)
* `hω`: it is positive
* `x`: its power
* `m`: the group (implicit)
* `hw`: its weights are positive

The result is `levelL ξ ω + x ≤ aggOf ξ ((ω, x) ::ₘ m)`. -/
theorem le_aggOf_cons_of_neg {ξ : ℝ} (hξ : ξ < 0) {ω : ℝ} (hω : 0 < ω) (x : ℝ)
    {m : Multiset (ℝ × ℝ)} (hw : ∀ r ∈ m, 0 < r.1) :
    levelL ξ ω + x ≤ aggOf ξ ((ω, x) ::ₘ m) := by
  have hp := mul_pos hω (lowOf_pos ξ x)
  have hm := aggLow_nonneg ξ hw
  rw [aggOf, aggLow_cons, ← levelL_lowOf hξ.ne x, ← levelL_mul ξ hω (lowOf_pos ξ x),
    levelL_lowOf hξ.ne, levelL_le_iff_neg hξ hp (add_pos_of_pos_of_nonneg hp hm)]
  exact le_add_of_nonneg_right hm

/-- **The form increases strictly with the power of each player**, for an exponent of either sign.

* `ξ`: the exponent (implicit)
* `hξ`: it is not 0
* `ω`: the weight of the player (implicit)
* `hω`: it is positive
* `m`: the other players (implicit)
* `hw`: their weights are positive

The result is `StrictMono fun x => aggOf ξ ((ω, x) ::ₘ m)`. -/
theorem aggOf_strictMono {ξ : ℝ} (hξ : ξ ≠ 0) {ω : ℝ} (hω : 0 < ω) {m : Multiset (ℝ × ℝ)}
    (hw : ∀ r ∈ m, 0 < r.1) : StrictMono fun x => aggOf ξ ((ω, x) ::ₘ m) := by
  intro x y hxy
  have hm := aggLow_nonneg ξ hw
  have hp : ∀ z, 0 < ω * lowOf ξ z + aggLow ξ m := fun z =>
    add_pos_of_pos_of_nonneg (mul_pos hω (lowOf_pos ξ z)) hm
  show aggOf ξ ((ω, x) ::ₘ m) < aggOf ξ ((ω, y) ::ₘ m)
  rw [aggOf, aggOf, aggLow_cons, aggLow_cons]
  refine not_le.1 fun hle => ?_
  rcases lt_or_gt_of_ne hξ with h | h
  · rw [levelL_le_iff_neg h (hp y) (hp x), add_le_add_iff_right,
      mul_le_mul_iff_right₀ hω] at hle
    exact absurd hle (not_le.2 ((lowOf_lt_iff_neg h).2 hxy))
  · rw [levelL_le_iff h (hp y) (hp x), add_le_add_iff_right, mul_le_mul_iff_right₀ hω] at hle
    exact absurd hle (not_le.2 ((lowOf_lt_iff h).2 hxy))

/-! ### The characterisations -/

/-- **What split, separable and ratio force**: a function on profiles meets (P1) to (P3) if and only
if, on every profile, it is `−(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h) + c` for some `ξ ≠ 0`, of either sign,
and some constant `c`.

* `Φ`: the aggregate on profiles

The result is the equivalence. -/
theorem aggForms_iff (Φ : Multiset (ℝ × ℝ) → ℝ) :
    (AxiomSplit Φ ∧ AxiomSeparable Φ ∧ AxiomRatio Φ) ↔ ∃ ξ c : ℝ, ξ ≠ 0 ∧
      ∀ m : Multiset (ℝ × ℝ), IsProfile m → Φ m = aggOf ξ m + c := by
  constructor
  · rintro ⟨hsp, hs, h⟩
    obtain ⟨c, hc⟩ : ∃ c, c = Φ {(1, 0)} := ⟨_, rfl⟩
    have h' : AxiomRatio fun m => Φ m - c := fun t m ht hm => by
      show Φ (raise t m) - c = Φ m - c + t
      rw [h t m ht hm]
      ring
    obtain ⟨ξ, hξ, e⟩ := ext_eq_aggOf (Φ := fun m => Φ m - c)
      (fun ω ω' x m hm => by
        show Φ _ - c = Φ _ - c
        rw [hsp ω ω' x m hm])
      (fun q m m' hq hq' hm hm' => by
        show Φ _ - c ≤ Φ _ - c ↔ Φ _ - c ≤ Φ _ - c
        rw [sub_le_sub_iff_right, sub_le_sub_iff_right]
        exact hs q m m' hq hq' hm hm') h' (by
        show Φ _ - c = 0
        rw [hc, sub_self])
    refine ⟨ξ, c, hξ, fun m hm => ?_⟩
    have e1 := e m hm.ne_zero hm.weight_pos
    rw [ext_of_profile h' hm] at e1
    linarith
  · rintro ⟨ξ, c, hξ, e⟩
    have hcons : ∀ {q : ℝ × ℝ} {m : Multiset (ℝ × ℝ)}, 0 < q.1 → 0 ≤ q.2 → IsProfile m →
        IsProfile (q ::ₘ m) := fun {q m} hq hq' hm => ⟨Multiset.cons_ne_zero, fun r hr => by
          rcases Multiset.mem_cons.1 hr with rfl | hr
          · exact hq
          · exact hm.weight_pos r hr, fun r hr => by
          rcases Multiset.mem_cons.1 hr with rfl | hr
          · exact hq'
          · exact hm.power_nonneg r hr⟩
    refine ⟨fun ω ω' x m hm => ?_, fun q m m' hq hq' hm hm' => ?_, fun t m ht hm => ?_⟩
    · have hω := hm.weight_pos _ (Multiset.mem_cons_self _ _)
      have hω' := hm.weight_pos (ω', x)
        (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hx := hm.power_nonneg _ (Multiset.mem_cons_self _ _)
      have hm' : IsProfile ((ω + ω', x) ::ₘ m) := ⟨Multiset.cons_ne_zero, fun r hr => by
          rcases Multiset.mem_cons.1 hr with rfl | hr
          · exact add_pos hω hω'
          · exact hm.weight_pos r (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr)),
        fun r hr => by
          rcases Multiset.mem_cons.1 hr with rfl | hr
          · exact hx
          · exact hm.power_nonneg r (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hr))⟩
      rw [e _ hm, e _ hm', aggOf_split ξ ω ω' x m hm]
    · rw [e _ (hcons hq hq' hm), e _ (hcons hq hq' hm'), e _ hm, e _ hm', add_le_add_iff_right,
        add_le_add_iff_right]
      exact aggOf_separable hξ q m m' hq hq' hm hm'
    · have hm' : IsProfile (raise t m) := isProfile_raise hm.ne_zero hm.weight_pos fun q hq =>
        add_nonneg (hm.power_nonneg q hq) ht
      rw [e _ hm, e _ hm', aggOf_ratio hξ t m ht hm]
      ring

/-- **The characterisation of the note's level P, on profiles**: a function on profiles meets the
axioms (P1) to (P5) if and only if, on every profile, it is
`P = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h)` for some `ξ > 0`.

* `Φ`: the aggregate on profiles

The result is the equivalence. -/
theorem aggAxioms_iff (Φ : Multiset (ℝ × ℝ) → ℝ) :
    AggAxioms Φ ↔ ∃ ξ : ℝ, 0 < ξ ∧ ∀ m : Multiset (ℝ × ℝ), IsProfile m → Φ m = aggOf ξ m := by
  have hone : ∀ x : ℝ, 0 ≤ x → IsProfile {((1 : ℝ), x)} := fun x hx =>
    ⟨Multiset.singleton_ne_zero _, fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact one_pos,
      fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hx⟩
  have hcons : ∀ {ω x : ℝ} {m : Multiset (ℝ × ℝ)}, 0 < ω → 0 ≤ x → IsProfile m →
      IsProfile ((ω, x) ::ₘ m) := fun {ω x m} hω hx hm => ⟨Multiset.cons_ne_zero, fun r hr => by
        rcases Multiset.mem_cons.1 hr with rfl | hr
        · exact hω
        · exact hm.weight_pos r hr, fun r hr => by
        rcases Multiset.mem_cons.1 hr with rfl | hr
        · exact hx
        · exact hm.power_nonneg r hr⟩
  constructor
  · intro h
    obtain ⟨ξ, c, hξ, e⟩ := (aggForms_iff Φ).1 ⟨h.split, h.separable, h.ratio⟩
    have hc : c = 0 := by
      have e1 := e _ (hone 0 le_rfl)
      rw [h.unit 0 le_rfl, aggOf_one hξ, zero_add] at e1
      exact e1.symm
    subst hc
    refine ⟨ξ, ?_, fun m hm => by rw [e m hm, add_zero]⟩
    rcases lt_or_gt_of_ne hξ with hneg | hpos
    · -- for `ξ < 0` one player makes up for any group
      obtain ⟨ω, B, m, hω, hm, hB⟩ := h.noComp
      have hx : 0 ≤ |B - levelL ξ ω| + 1 := by positivity
      have e1 := hB _ hx
      rw [e _ (hcons hω hx hm), add_zero] at e1
      have e2 := le_aggOf_cons_of_neg hneg hω (|B - levelL ξ ω| + 1) hm.weight_pos
      linarith [le_abs_self (B - levelL ξ ω)]
    · exact hpos
  · rintro ⟨ξ, hξ, e⟩
    obtain ⟨h1, h2, h3⟩ := (aggForms_iff Φ).2
      ⟨ξ, 0, hξ.ne', fun m hm => by rw [e m hm, add_zero]⟩
    exact ⟨h1, h2, h3, ⟨1, aggOf ξ {(1, 0)}, {(1, 0)}, one_pos, hone 0 le_rfl, fun x hx => by
      rw [e _ (hcons one_pos hx (hone 0 le_rfl))]
      exact aggOf_cons_le hξ one_pos (Multiset.singleton_ne_zero _)
        (hone 0 le_rfl).weight_pos⟩, fun x hx => by rw [e _ (hone x hx), aggOf_one hξ.ne']⟩

/-- **The exponent is determined by the aggregate**: one player of weight 2 tells any two exponents
apart.

* `ξ`, `ξ'`: two exponents (implicit)
* `h`: the two aggregates agree on every profile

The result is `ξ = ξ'`. -/
theorem aggOf_unique {ξ ξ' : ℝ}
    (h : ∀ m : Multiset (ℝ × ℝ), IsProfile m → aggOf ξ m = aggOf ξ' m) : ξ = ξ' := by
  have e := h {(2, 0)} ⟨Multiset.singleton_ne_zero _,
    fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact two_pos,
    fun q hq => by rw [Multiset.mem_singleton.1 hq]⟩
  have hl : ∀ {ζ : ℝ}, aggOf ζ {(2, 0)} = -(1 / ζ) := fun {ζ} => by
    rw [aggOf, aggLow_singleton, lowOf_zero, mul_one, levelL,
      Real.logb_self_eq_one one_lt_two, mul_one]
  rw [hl, hl, neg_inj, one_div, one_div, inv_inj] at e
  exact e

end WholeAgg

end SafeAgents

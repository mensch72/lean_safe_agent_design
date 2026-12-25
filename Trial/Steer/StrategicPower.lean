import Trial.Steer.StrategicKinds

/-!
# Trial: weights by power (plan task 4.5, part (A))

Proposition 15 of the steerability note weights each robot by its power `I_r`:
`F = −(1/ξ′) log₂ ∑_r 2^(−ξ′ (S_r − κ′ I_r))` with `κ′ ≥ 0`.  The steerability and the power of a
robot both add up in independent product models, by (sI7) and (I7).

* **The monotone Cauchy equation** (`monotone_additive_linear`): on any set of reals closed under
  addition, a nondecreasing additive function is `x ↦ κ′ x` with `κ′ ≥ 0`.  The note uses this on
  the range of `I_r` and says that this range is the real line; the lemma needs only that sums of
  possible powers are possible.  Without monotonicity it fails, e.g. for `a + b √2 ↦ a` on the
  integers `a`, `b` [by hand].
* **Proposition 15 as stated** (`prop15_requirement`): from the form with a nondecreasing
  requirement `ω(I_r)`.
* **Proposition 15 from axioms on the functional** (`powerWeight_iff`), in both directions: the
  axioms for robots of several kinds, with the power as the kind; more power at the same
  steerability does not raise the aggregate of a single robot; and (sP8) in products, where both
  steerability and power add up.
* **The standard steerability** (`steer_union`, `fleet_steer_not_sP8`): the note's remark after the
  proposition.  With the union of the prevention goals of two independent models, `S_r` is
  superadditive, and additive only at `ζ′ = ∞` or if all goals of one model are sure.  So F over the
  standard steerability violates (sP8) for every finite `ζ′`.

Status [proved in Lean, standard axioms only].
-/

namespace SafeAgents

namespace Steerability

open Set

/-! ### The monotone Cauchy equation on a set closed under addition -/

/-- the multiples of an element of a set closed under addition.

* `P`: the set of reals closed under addition
* `ω`: a function on it (implicit)
* `ha`: it is additive
* `x`: an element
* `n`: the number of copies

The result is: for `n ≥ 1` the number `n x` lies in `P`, and `ω (n x) = n ω x`. -/
theorem additive_nat_mul (P : AddSubsemigroup ℝ) {ω : P → ℝ}
    (ha : ∀ x y, ω (x + y) = ω x + ω y) (x : P) :
    ∀ n : ℕ, 1 ≤ n → ∃ z : P, (z : ℝ) = n * x ∧ ω z = n * ω x := by
  refine Nat.le_induction ⟨x, by simp, by simp⟩ fun n _ ⟨z, hz, hω⟩ => ⟨z + x, ?_, ?_⟩
  · push_cast
    rw [hz]
    ring
  · push_cast
    rw [ha, hω]
    ring

/-- a nondecreasing additive function keeps the sign of integer combinations.

* `P`: the set of reals closed under addition
* `ω`: a function on it (implicit)
* `hm`, `ha`: it is nondecreasing and additive
* `x`, `y`: two elements
* `a`, `b`: two integers
* `h`: `0 ≤ a x + b y`

The result is `0 ≤ a ω x + b ω y`. -/
theorem additive_int_nonneg (P : AddSubsemigroup ℝ) {ω : P → ℝ} (hm : Monotone ω)
    (ha : ∀ x y, ω (x + y) = ω x + ω y) (x y : P) (a b : ℤ)
    (h : 0 ≤ (a : ℝ) * x + b * y) : 0 ≤ (a : ℝ) * ω x + b * ω y := by
  set M : ℕ := a.natAbs + b.natAbs + 1 with hM
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (M : ℤ) + a by omega)
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (M : ℤ) + b by omega)
  obtain ⟨z₁, e₁, f₁⟩ := additive_nat_mul P ha x M (by omega)
  obtain ⟨z₂, e₂, f₂⟩ := additive_nat_mul P ha y M (by omega)
  obtain ⟨z₃, e₃, f₃⟩ := additive_nat_mul P ha x p (by omega)
  obtain ⟨z₄, e₄, f₄⟩ := additive_nat_mul P ha y q (by omega)
  have hp' : (p : ℝ) = M + a := by exact_mod_cast hp.symm
  have hq' : (q : ℝ) = M + b := by exact_mod_cast hq.symm
  have hle : z₁ + z₂ ≤ z₃ + z₄ := by
    rw [← Subtype.coe_le_coe]
    push_cast
    rw [e₁, e₂, e₃, e₄, hp', hq']
    linarith
  have := hm hle
  rw [ha, ha, f₁, f₂, f₃, f₄, hp', hq'] at this
  linarith

/-- **The monotone Cauchy equation on a set closed under addition** (the last step of Proposition 15
of the note): a nondecreasing additive function on a set of reals that is closed under addition is
the multiplication by a constant `≥ 0`.  This covers the reals, the numbers `≥ 0`, and the
logarithms of the positive integers.

* `P`: the set of reals closed under addition
* `ω`: a function on it (implicit)
* `hm`: it is nondecreasing
* `ha`: it is additive

The result is the existence of `k ≥ 0` with `ω x = k x` for every `x` in `P`. -/
theorem monotone_additive_linear (P : AddSubsemigroup ℝ) {ω : P → ℝ} (hm : Monotone ω)
    (ha : ∀ x y, ω (x + y) = ω x + ω y) : ∃ k : ℝ, 0 ≤ k ∧ ∀ x : P, ω x = k * x := by
  by_cases h₀ : ∀ x : P, (x : ℝ) = 0
  · refine ⟨0, le_rfl, fun x => ?_⟩
    have e : x + x = x := Subtype.ext (by simp [h₀ x])
    have := ha x x
    rw [e] at this
    rw [zero_mul]
    linarith
  obtain ⟨x₀, hx₀⟩ := not_forall.1 h₀
  have hpos := additive_int_nonneg P hm ha
  set k := ω x₀ / x₀ with hk
  have hkx : ω x₀ = k * x₀ := (div_mul_cancel₀ _ hx₀).symm
  have hk₀ : 0 ≤ k := by
    rcases lt_or_gt_of_ne hx₀ with h | h
    · have := hpos x₀ x₀ (-1) 0 (by push_cast; linarith)
      push_cast at this
      exact div_nonneg_of_nonpos (by linarith) h.le
    · have := hpos x₀ x₀ 1 0 (by push_cast; linarith)
      push_cast at this
      exact div_nonneg (by linarith) h.le
  refine ⟨k, hk₀, fun y => ?_⟩
  have hc : 0 < |(x₀ : ℝ)| := abs_pos.2 hx₀
  -- every integer multiple of the gap is bounded by one number
  have hb : ∀ n : ℤ, (n : ℝ) * (k * y - ω y) ≤ k * |(x₀ : ℝ)| := by
    intro n
    set m := ⌊(n : ℝ) * y / |(x₀ : ℝ)|⌋ with hm'
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (s : ℝ) * x₀ = -(m : ℝ) * |(x₀ : ℝ)| := by
      rcases lt_or_gt_of_ne hx₀ with h | h
      · exact ⟨m, by rw [abs_of_neg h]; ring⟩
      · exact ⟨-m, by rw [abs_of_pos h]; push_cast; ring⟩
    have h₁ : 0 ≤ (n : ℝ) * y - m * |(x₀ : ℝ)| := Int.sub_floor_div_mul_nonneg _ hc
    have h₂ : (n : ℝ) * y - m * |(x₀ : ℝ)| < |(x₀ : ℝ)| := Int.sub_floor_div_mul_lt _ hc
    have h₃ := hpos x₀ y s n (by rw [hs]; linarith)
    rw [hkx, show (s : ℝ) * (k * x₀) = k * (s * x₀) by ring, hs] at h₃
    have h₄ := mul_le_mul_of_nonneg_left h₂.le hk₀
    linarith
  by_contra hne
  have hz : k * y - ω y ≠ 0 := fun e => hne (by linarith)
  obtain ⟨n, hn⟩ := exists_nat_gt (k * |(x₀ : ℝ)| / |k * y - ω y|)
  rw [div_lt_iff₀ (abs_pos.2 hz)] at hn
  rcases lt_or_gt_of_ne hz with h | h
  · have := hb (-(n : ℤ))
    rw [abs_of_neg h] at hn
    push_cast at this
    linarith
  · have := hb n
    rw [abs_of_pos h] at hn
    push_cast at this
    linarith

/-! ### Proposition 15 -/

/-- **Proposition 15 of the note, as stated**: if the aggregate has the form with a nondecreasing
requirement `ω(I_r)`, and the aggregate of a single robot is additive over products, in which its
steerability and its power add up, then `ω(x) = κ′ x` with `κ′ ≥ 0` for every possible power `x`,
and the aggregate is `−(1/ξ) log₂ ∑_r 2^(−ξ (S_r − κ′ I_r))`.  Status [proved in Lean, standard
axioms only].

* `P`: the set of possible powers, closed under addition
* `ω`: the requirement as a function of the power (implicit)
* `hm`: it is nondecreasing, the note's (sP1′)
* `ξ`: the rate (implicit)
* `hξ`: `0 < ξ`
* `h8`: (sP8) for the products of two models with one robot of power `p`, `p'` and steerability
  `v`, `v'`

The result is the existence of `κ' ≥ 0` with `ω p = κ' p` for every `p` in `P` and that equation for
every fleet. -/
theorem prop15_requirement (P : AddSubsemigroup ℝ) {ω : P → ℝ} (hm : Monotone ω) {ξ : ℝ}
    (hξ : 0 < ξ) (h8 : ∀ (p p' : P) (v v' : ℝ),
      fleet ξ [v + v' - ω (p + p')] = fleet ξ [v - ω p] + fleet ξ [v' - ω p']) :
    ∃ κ' : ℝ, 0 ≤ κ' ∧ (∀ p : P, ω p = κ' * p) ∧ ∀ l : List (P × ℝ),
      fleet ξ (l.map fun p => p.2 - ω p.1) = fleet ξ (l.map fun p => p.2 - κ' * p.1) := by
  obtain ⟨k, hk, h⟩ := monotone_additive_linear P hm fun p p' => by
    have := h8 p p' 0 0
    rw [fleet_singleton hξ.ne', fleet_singleton hξ.ne', fleet_singleton hξ.ne'] at this
    linarith
  exact ⟨k, hk, h, fun l => by simp only [h]⟩

/-- **Proposition 15 from axioms, in both directions**: a functional on fleets of robots with a
power in `P` and a real steerability is `−(κ/ξ) log₂ ∑_r 2^(−ξ (S_r − κ′ I_r))` with `κ, ξ > 0` and
`κ′ ≥ 0` iff it satisfies the fleet axioms with the power as the kind (`KindAxioms`), a single robot
of more power and the same steerability does not have a higher aggregate, and the aggregate of a
single robot is additive over products, (sP8).  Status [proved in Lean, standard axioms only].

* `P`: the set of possible powers, closed under addition
* `Φ`: the fleet functional (implicit)

The result is that equivalence. -/
theorem powerWeight_iff (P : AddSubsemigroup ℝ) {Φ : List (P × ℝ) → ℝ} :
    (∃ κ ξ κ' : ℝ, 0 < κ ∧ 0 < ξ ∧ 0 ≤ κ' ∧ ∀ l : List (P × ℝ), l ≠ [] →
      Φ l = κ * fleet ξ (l.map fun p => p.2 - κ' * p.1)) ↔
      KindAxioms Φ ∧ (∀ (p p' : P) (v : ℝ), p ≤ p' → Φ [(p', v)] ≤ Φ [(p, v)]) ∧
        ∀ (p p' : P) (v v' : ℝ), Φ [(p + p', v + v')] = Φ [(p, v)] + Φ [(p', v')] := by
  constructor
  · rintro ⟨κ, ξ, κ', hκ, hξ, hκ', h⟩
    have e : ∀ (p : P) (v : ℝ), Φ [(p, v)] = κ * (v - κ' * p) := fun p v => by
      rw [h _ (List.cons_ne_nil _ _), List.map_singleton, fleet_singleton hξ.ne']
    refine ⟨(kindAxioms_of_kindForm ⟨κ, ξ, fun p : P => κ' * p, hκ, hξ, h⟩).1, fun p p' v hp => ?_,
      fun p p' v v' => ?_⟩
    · rw [e, e]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.2 hp) hκ') _) hκ.le
    · rw [e, e, e]
      push_cast
      ring
  · rintro ⟨h, h1, h8⟩
    obtain ⟨κ, ξ, ω, hκ, hξ, hf⟩ := kindForm_of_axioms h fun p x y => by
      have h₁ := h8 p p x y
      have h₂ := h8 p p (x + y) 0
      rw [add_zero] at h₂
      linarith
    have e : ∀ (p : P) (v : ℝ), Φ [(p, v)] = κ * (v - ω p) := fun p v => by
      rw [hf _ (List.cons_ne_nil _ _), List.map_singleton, fleet_singleton hξ.ne']
    obtain ⟨κ', hκ', hω⟩ := monotone_additive_linear P (ω := ω)
      (fun p p' hp => by
        have := h1 p p' 0 hp
        rw [e, e] at this
        linarith [le_of_mul_le_mul_left this hκ])
      (fun p p' => by
        have := h8 p p' 0 0
        rw [e, e, e, ← mul_add] at this
        linarith [mul_left_cancel₀ hκ.ne' this])
    exact ⟨κ, ξ, κ', hκ, hξ, hκ', fun l hl => by rw [hf l hl]; simp only [hω]⟩

/-! ### The standard steerability and (sP8) -/

/-- the deficits `C^(−1/ζ′) − 1` of capabilities in `(0, 1]` have a sum of at least 0, and it is 0
only if all capabilities are 1.

* `ζ'`: the parameter (implicit)
* `hζ`: `0 < ζ'`
* `l`: the capabilities (implicit)
* `hl`: they lie in `(0, 1]`

The result is the conjunction of the two statements. -/
theorem deficit_sum_nonneg {ζ' : ℝ} (hζ : 0 < ζ') {l : List ℝ} (hl : ValuesIn (Ioc 0 1) l) :
    0 ≤ (l.map fun x => x ^ (-1 / ζ') - 1).sum ∧
      ((l.map fun x => x ^ (-1 / ζ') - 1).sum = 0 ↔ ∀ x ∈ l, x = 1) := by
  have hneg : -1 / ζ' < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hζ
  have h₀ : ∀ y ∈ l.map (fun x => x ^ (-1 / ζ') - 1), 0 ≤ y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact sub_nonneg.2
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hl x hx).1 (hl x hx).2 hneg.le)
  refine ⟨List.sum_nonneg h₀, fun h x hx => ?_, fun h => ?_⟩
  · have h₁ := List.single_le_sum h₀ _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [h] at h₁
    by_contra hne
    linarith [Real.one_lt_rpow_of_pos_of_lt_one_of_neg (hl x hx).1
      (lt_of_le_of_ne (hl x hx).2 hne) hneg]
  · refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [h x hx, Real.one_rpow, sub_self]

/-- **The standard steerability of two independent models with the union of the prevention goals**
is at least the sum of the two steerabilities, with equality only if all goals of one model have
capability 1.  In the product model a prevention goal of one component keeps its capability, so the
list of the capabilities is `l ++ l'`.  Status [proved in Lean, standard axioms only].

* `ζ'`: the parameter (implicit)
* `hζ`: `0 < ζ'`
* `l`, `l'`: the capabilities in the two models (implicit)
* `hl`, `hl'`: they lie in `(0, 1]`

The result is the conjunction of the inequality and the condition for equality. -/
theorem steer_union {ζ' : ℝ} (hζ : 0 < ζ') {l l' : List ℝ} (hl : ValuesIn (Ioc 0 1) l)
    (hl' : ValuesIn (Ioc 0 1) l') :
    steer ζ' l + steer ζ' l' ≤ steer ζ' (l ++ l') ∧
      (steer ζ' (l ++ l') = steer ζ' l + steer ζ' l' ↔ (∀ x ∈ l, x = 1) ∨ ∀ x ∈ l', x = 1) := by
  obtain ⟨ha, ha'⟩ := deficit_sum_nonneg hζ hl
  obtain ⟨hb, hb'⟩ := deficit_sum_nonneg hζ hl'
  rw [steer, steer, steer, List.map_append, List.sum_append, ← ha', ← hb', ← mul_eq_zero]
  set a := (l.map fun x => x ^ (-1 / ζ') - 1).sum
  set b := (l'.map fun x => x ^ (-1 / ζ') - 1).sum
  have h₁ : 0 < 1 + a := by linarith
  have h₂ : 0 < 1 + b := by linarith
  have h₃ : 0 < 1 + (a + b) := by linarith
  have e : -ζ' * Real.logb 2 (1 + a) + -ζ' * Real.logb 2 (1 + b)
      = -ζ' * Real.logb 2 ((1 + a) * (1 + b)) := by
    rw [Real.logb_mul h₁.ne' h₂.ne']
    ring
  rw [e]
  have hle : 1 + (a + b) ≤ (1 + a) * (1 + b) := by nlinarith [mul_nonneg ha hb]
  refine ⟨mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le one_lt_two h₃ hle)
    (neg_nonpos.2 hζ.le), fun h => ?_, fun h => ?_⟩
  · have := Real.logb_injOn_pos one_lt_two (mem_Ioi.2 h₃) (mem_Ioi.2 (mul_pos h₁ h₂))
      (mul_left_cancel₀ (neg_ne_zero.2 hζ.ne') h)
    linear_combination -this
  · rw [show (1 + a) * (1 + b) = 1 + (a + b) by linear_combination h]

/-- at `ζ′ = ∞` the standard steerability is additive over the union of the prevention goals of two
independent models.

* `l`, `l'`: the capabilities in the two models

The result is `steerInf (l ++ l') = steerInf l + steerInf l'`. -/
theorem steerInf_union (l l' : List ℝ) : steerInf (l ++ l') = steerInf l + steerInf l' := by
  rw [steerInf, steerInf, steerInf, List.map_append, List.sum_append]

/-- **F over the standard steerability violates (sP8) at every finite `ζ′`**: for one robot and two
independent models with one prevention goal of capability `1/2` each, F of the product model with
both goals is not the sum of the two values.

* `ζ'`, `ξ'`: the parameters of the steerability and of F (implicit)
* `hζ`, `hξ`: they are positive

The result is that inequality. -/
theorem fleet_steer_not_sP8 {ζ' ξ' : ℝ} (hζ : 0 < ζ') (hξ : 0 < ξ') :
    fleet ξ' [steer ζ' ([1 / 2] ++ [1 / 2])]
      ≠ fleet ξ' [steer ζ' [1 / 2]] + fleet ξ' [steer ζ' [1 / 2]] := by
  have h : ValuesIn (Ioc 0 1) [(1 / 2 : ℝ)] := fun x hx => by
    rw [List.mem_singleton.1 hx]
    constructor <;> norm_num
  rw [fleet_singleton hξ.ne', fleet_singleton hξ.ne']
  refine (steer_union hζ h h).2.not.2 ?_
  rw [or_self]
  exact fun H => by
    have := H (1 / 2) (List.mem_singleton_self _)
    norm_num at this

end Steerability

end SafeAgents

import Trial.GoalFree.BitsBasics

/-!
# Power without goals, in bits: free choices among sure outcomes (trial, for review)

For a metric that meets the axioms `BitsAxioms`:

* `freeChoice_prod`: the free choice of a pair gives the sum of the powers.
* `freeChoice_two_pow`: the free choice among `2^k` sure outcomes gives `k` bits.
* `bare_le`: with at most `2^k` outcomes there are at most `k` bits, whatever the menu is.
* `le_freeChoice`: a free choice among at least `2^k` sure outcomes gives at least `k` bits.

That the free choice among `n` sure outcomes gives `log₂ n` bits for every `n` follows from the main
theorem (`Bits.lean`); its proof needs only the powers of 2.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ}

/-- a mean under the law of a sure outcome.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `B`: the outcomes, finitely many and at least one (implicit)
* `b`: the sure outcome
* `g`: the numbers

The result is the equation. -/
theorem sum_pickOne {B : Type} [Fintype B] [Nonempty B] (b : B) (g : B → ℝ) :
    ∑ y, (pickOne B).law b y * g y = g b := by
  rw [Fintype.sum_eq_single b fun y hy => by rw [pickOne_law_ne hy, zero_mul], pickOne_law_self,
    one_mul]

/-- every law is a mixture of sure outcomes.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `B`: the outcomes, finitely many and at least one (implicit)
* `g`: the numbers of the law
* `y`: the outcome

The result is the equation. -/
theorem mix_pickOne {B : Type} [Fintype B] [Nonempty B] (g : B → ℝ) (y : B) :
    ∑ b : B, g b * (pickOne B).law b y = g y := by
  rw [Fintype.sum_eq_single y fun b hb => by rw [pickOne_law_ne hb.symm, mul_zero],
    pickOne_law_self, mul_one]

/-- a free choice among fewer sure outcomes does not give more power.

* `[Fintype B]`, `[Nonempty B]`, `[Fintype B']`, `[Nonempty B']`: `B` is finite; `B` is not empty;
  `B'` is finite; `B'` is not empty
* `hX`: `GoalFree.BitsAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `B`, `B'`: the outcomes of the two choices, finitely many and at least one (implicit)
* `h`: `B'` has at most as many

The result is the inequality. -/
theorem freeChoice_le_of_card (hX : BitsAxioms X) {B B' : Type} [Fintype B] [Nonempty B]
    [Fintype B'] [Nonempty B'] (h : Fintype.card B' ≤ Fintype.card B) :
    X (freeChoice B') ≤ X (freeChoice B) := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le h
  have hs : Function.Surjective (Function.invFun g) := Function.invFun_surjective g.injective
  refine bare_merge hX (pickOne_ok B).1 (pickOne_ok B').1 (Function.invFun g) hs
    fun (b' : B') => ?_
  obtain ⟨b, rfl⟩ := hs b'
  refine ⟨b, fun z => ?_⟩
  rw [sum_pickOne b fun y => mergeBy (Function.invFun g) y z]
  by_cases hz : z = Function.invFun g b
  · rw [hz, pickOne_law_self]
    simp [mergeBy]
  · rw [pickOne_law_ne hz]
    simp [mergeBy, Ne.symm hz]

/-- **the free choice of a pair gives the sum of the powers.**

* `[Fintype B]`, `[Nonempty B]`, `[Fintype B']`, `[Nonempty B']`: `B` is finite; `B` is not empty;
  `B'` is finite; `B'` is not empty
* `hX`: `GoalFree.BitsAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `B`, `B'`: the outcomes of the two choices, finitely many and at least one

The result is the equation. -/
theorem freeChoice_prod (hX : BitsAxioms X) (B B' : Type) [Fintype B] [Nonempty B] [Fintype B']
    [Nonempty B'] : X (freeChoice (B × B')) = X (freeChoice B) + X (freeChoice B') := by
  have o := (ok_freeChoice B).andThen (ok_freeChoice B')
  have key : ∀ (b : B) (g : B → B'), (pickOne (B × B')).law (b, g b)
      = ((freeChoice B).andThen (freeChoice B')).menu.law (b, g) := fun b g => by
    funext z
    show _ = (pickOne B).law b z.1 * (pickOne B').law (g z.1) z.2
    by_cases h1 : z.1 = b
    · by_cases h2 : z.2 = g b
      · rw [show z = (b, g b) from Prod.ext h1 h2, pickOne_law_self, pickOne_law_self,
          pickOne_law_self, one_mul]
      · rw [h1, pickOne_law_ne h2, mul_zero, pickOne_law_ne fun h => h2 (congrArg Prod.snd h)]
    · rw [pickOne_law_ne h1, zero_mul, pickOne_law_ne fun h => h1 (congrArg Prod.fst h)]
  rw [← hX.oneAfterOther _ _ (ok_freeChoice B) (ok_freeChoice B'), hX.eq_bare o]
  refine le_antisymm (bare_within hX (pickOne_ok (B × B')).1 o.menu (Menu.Sub.within ?_))
    (bare_within hX o.menu (pickOne_ok (B × B')).1 (Menu.Sub.within ?_))
  · rintro ⟨b, b'⟩
    exact ⟨(b, fun _ => b'), (key b fun _ => b').symm⟩
  · rintro ⟨b, g⟩
    exact ⟨(b, g b), key b g⟩

/-- **the free choice among `2^k` sure outcomes gives `k` bits.**

* `B`: the outcomes, finitely many and at least one
* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `hX`: `GoalFree.BitsAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `k`: the number of bits

The result is the equation for any set `B` of `2^k` outcomes. -/
theorem freeChoice_two_pow (hX : BitsAxioms X) (k : ℕ) : ∀ (B : Type) [Fintype B] [Nonempty B],
    Fintype.card B = 2 ^ k → X (freeChoice B) = k := by
  induction k with
  | zero =>
    intro B _ _ hB
    have h0 : X (bare (sure 1 0).menu) = 0 := sureWorld_of hX.shared
    have h1 : X (freeChoice Unit) ≤ X (bare (sure 1 0).menu) :=
      bare_within hX (pickOne_ok Unit).1 (ok_sure one_pos le_rfl : (sure 1 0).Ok).menu
        (Menu.Sub.within fun i => ⟨(), funext fun z => (pickOne_law_self (B := Unit) z).symm⟩)
    have h2 : X (freeChoice B) ≤ X (freeChoice Unit) :=
      freeChoice_le_of_card hX (by rw [hB, Fintype.card_unit, pow_zero])
    have h3 : 0 ≤ X (freeChoice B) := bare_nonneg hX (pickOne_ok B).1
    rw [Nat.cast_zero]
    linarith
  | succ k ih =>
    intro B _ _ hB
    have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, by positivity⟩⟩
    have hc : Fintype.card (Fin (2 ^ k) × Bool) = Fintype.card B := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hB, pow_succ]
    have h1 : X (freeChoice B) = X (freeChoice (Fin (2 ^ k) × Bool)) :=
      le_antisymm (freeChoice_le_of_card hX hc.ge) (freeChoice_le_of_card hX hc.le)
    rw [h1, freeChoice_prod hX, ih _ (Fintype.card_fin _), show X (freeChoice Bool) = 1 from
      hX.oneBit, Nat.cast_succ]

/-- **with at most `2^k` outcomes there are at most `k` bits.**

* `[Fintype Ω]`: `Ω` is finite
* `hX`, `hM`, `hk`: `GoalFree.BitsAxioms X`; `M.Ok`; `Fintype.card Ω ≤ 2 ^ k`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws
* `k`: the number of bits (implicit), with `hk`: there are at most `2^k` outcomes

The result is the inequality. -/
theorem bare_le (hX : BitsAxioms X) {Ω : Type} [Fintype Ω] {M : Menu Ω} (hM : M.Ok) {k : ℕ}
    (hk : Fintype.card Ω ≤ 2 ^ k) : X (bare M) ≤ k := by
  have := nonempty_out hM
  have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, by positivity⟩⟩
  have h1 : X (bare M) ≤ X (freeChoice Ω) := bare_within hX hM (pickOne_ok Ω).1 fun i =>
    ⟨M.law i, (hM i).1, (hM i).2, fun y => (mix_pickOne (M.law i) y).symm⟩
  have h2 : X (freeChoice Ω) ≤ X (freeChoice (Fin (2 ^ k))) :=
    freeChoice_le_of_card hX (by rwa [Fintype.card_fin])
  exact h1.trans (h2.trans (freeChoice_two_pow hX k _ (Fintype.card_fin _)).le)

/-- **a free choice among at least `2^k` sure outcomes gives at least `k` bits.**

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `hX`, `hk`: `GoalFree.BitsAxioms X`; `2 ^ k ≤ Fintype.card B`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `B`: the outcomes, finitely many and at least one (implicit)
* `k`: the number of bits (implicit), with `hk`: there are at least `2^k` outcomes

The result is the inequality. -/
theorem le_freeChoice (hX : BitsAxioms X) {B : Type} [Fintype B] [Nonempty B] {k : ℕ}
    (hk : 2 ^ k ≤ Fintype.card B) : (k : ℝ) ≤ X (freeChoice B) := by
  have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, by positivity⟩⟩
  rw [← freeChoice_two_pow hX k _ (Fintype.card_fin _)]
  exact freeChoice_le_of_card hX (by rwa [Fintype.card_fin])

end GoalFree

end SafeAgents

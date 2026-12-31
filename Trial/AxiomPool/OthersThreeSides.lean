import Trial.AxiomPool.OthersPlay

/-!
# Three independent sides in one move

The existing two-sided `sureHidden_spec` says that a table has a saddle lot:
some own lot guarantees `sureHidden M`, and some opponent lot prevents every
own action from exceeding it. Its proof uses convexity of the opponent's
simplex. This file splits the opponent into two independent sides, each with
its own law, on a `2 × 2 × 2` table.

* `independent_greatest_guarantee`: the primal greatest-guarantee theorem
  still holds and has value `1/2`.
* `independent_minimax_eq_three_quarters`: the independent dual bound is
  exactly `3/4`.
* `no_independent_prevention`: no product law of the two independent sides
  can play the preventing role of the single opponent law in
  `sureHidden_spec`.
* `no_three_sided_value`: consequently no number is both a primal guarantee
  and an independent dual bound: the one-move game has no saddle value.
* `sureHidden_pair_eq_half` and `corrPair`: if the pair `(b,c)` is treated as
  one opponent allowed a correlated joint law, the usual two-sided value
  `1/2` is recovered. Thus the failure comes from the non-convex product
  requirement, not from the table having three entries.

Everything is finite (`Fin 2`) and uses the repository's `IsLaw`, `point_law`,
`sureHidden`, `otherMix` and `ownMix` without new axioms.
-/

namespace SafeAgents.Others.ThreeSides

open Finset

/-- A two-option table for three participants: the payoff is `0` if all three
actions agree, and `1` otherwise. -/
noncomputable def diagTable (a b c : Fin 2) : ℝ :=
  if a = b ∧ b = c then 0 else 1

/-- Expected payoff with independent laws `x`, `y`, `z` for the three sides. -/
noncomputable def mix3 (x y z : Fin 2 → ℝ) : ℝ :=
  ∑ a, x a * ∑ b, y b * ∑ c, z c * diagTable a b c

/-- The same table viewed as a two-sided table with the pair `(b,c)` as the
single opponent's action. -/
noncomputable def pairTable : Fin 2 → Fin 2 × Fin 2 → ℝ :=
  fun a k => diagTable a k.1 k.2

lemma mix3_eq_of_law {x y z : Fin 2 → ℝ} (hx : IsLaw x) (hy : IsLaw y)
    (hz : IsLaw z) :
    mix3 x y z = 1 - x 0 * y 0 * z 0 - x 1 * y 1 * z 1 := by
  unfold mix3 diagTable
  simp only [Fin.sum_univ_two]
  norm_num
  have hxsum : x 0 + x 1 = 1 := by simpa using hx.2
  have hysum : y 0 + y 1 = 1 := by simpa using hy.2
  have hzsum : z 0 + z 1 = 1 := by simpa using hz.2
  have hx1 : x 1 = 1 - x 0 := by linarith
  have hy1 : y 1 = 1 - y 0 := by linarith
  have hz1 : z 1 = 1 - z 0 := by linarith
  rw [hx1, hy1, hz1]
  ring

lemma mix3_pure_zero {y z : Fin 2 → ℝ} (hy : IsLaw y) (hz : IsLaw z) :
    mix3 (Pi.single (0 : Fin 2) (1 : ℝ)) y z = 1 - y 0 * z 0 := by
  rw [mix3_eq_of_law (point_law 0) hy hz]
  simp

lemma mix3_pure_one {y z : Fin 2 → ℝ} (hy : IsLaw y) (hz : IsLaw z) :
    mix3 (Pi.single (1 : Fin 2) (1 : ℝ)) y z = 1 - y 1 * z 1 := by
  rw [mix3_eq_of_law (point_law 1) hy hz]
  simp


lemma mix3_diag_zero {x : Fin 2 → ℝ} (hx : IsLaw x) :
    mix3 x (Pi.single (0 : Fin 2) (1 : ℝ)) (Pi.single (0 : Fin 2) (1 : ℝ)) =
      x 1 := by
  rw [mix3_eq_of_law hx (point_law 0) (point_law 0)]
  have hxsum : x 0 + x 1 = 1 := by simpa using hx.2
  simp
  linarith

lemma mix3_diag_one {x : Fin 2 → ℝ} (hx : IsLaw x) :
    mix3 x (Pi.single (1 : Fin 2) (1 : ℝ)) (Pi.single (1 : Fin 2) (1 : ℝ)) =
      x 0 := by
  rw [mix3_eq_of_law hx (point_law 1) (point_law 1)]
  have hxsum : x 0 + x 1 = 1 := by simpa using hx.2
  simp
  linarith

lemma pure_reply_ge_three_quarters {y z : Fin 2 → ℝ} (hy : IsLaw y) (hz : IsLaw z) :
    (3 / 4 : ℝ) ≤ mix3 (Pi.single (0 : Fin 2) (1 : ℝ)) y z ∨
    (3 / 4 : ℝ) ≤ mix3 (Pi.single (1 : Fin 2) (1 : ℝ)) y z := by
  have hysum : y 0 + y 1 = 1 := by simpa using hy.2
  have hzsum : z 0 + z 1 = 1 := by simpa using hz.2
  have hyprod : y 0 * y 1 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (y 0 - y 1), hy.1 0, hy.1 1, hysum]
  have hzprod : z 0 * z 1 ≤ 1 / 4 := by
    nlinarith [sq_nonneg (z 0 - z 1), hz.1 0, hz.1 1, hzsum]
  have hprod : (y 0 * z 0) * (y 1 * z 1) ≤ 1 / 16 := by
    calc
      (y 0 * z 0) * (y 1 * z 1) = (y 0 * y 1) * (z 0 * z 1) := by ring
      _ ≤ (1 / 4) * (1 / 4) := by
        exact mul_le_mul hyprod hzprod
          (mul_nonneg (hz.1 0) (hz.1 1)) (by norm_num)
      _ = 1 / 16 := by norm_num
  by_cases hA : y 0 * z 0 ≤ 1 / 4
  · left
    rw [mix3_pure_zero hy hz]
    linarith
  · right
    have hA' : 1 / 4 < y 0 * z 0 := lt_of_not_ge hA
    have hB : y 1 * z 1 ≤ 1 / 4 := by
      by_contra hB
      have hB' : 1 / 4 < y 1 * z 1 := lt_of_not_ge hB
      have hBpos : 0 < y 1 * z 1 := by linarith
      have hApos : 0 < y 0 * z 0 := by linarith
      have h1 : (1 / 4) * (y 1 * z 1) < (y 0 * z 0) * (y 1 * z 1) :=
        mul_lt_mul_of_pos_right hA' hBpos
      have h2 : (1 / 4) * (1 / 4) < (1 / 4) * (y 1 * z 1) :=
        mul_lt_mul_of_pos_left hB' (by norm_num)
      linarith
    rw [mix3_pure_one hy hz]
    linarith

lemma guarantee_le_half {x : Fin 2 → ℝ} (hx : IsLaw x) {v : ℝ}
    (h : ∀ y z : Fin 2 → ℝ, IsLaw y → IsLaw z → v ≤ mix3 x y z) :
    v ≤ 1 / 2 := by
  have h00 := h (Pi.single (0 : Fin 2) (1 : ℝ)) (Pi.single (0 : Fin 2) (1 : ℝ))
    (point_law 0) (point_law 0)
  have h11 := h (Pi.single (1 : Fin 2) (1 : ℝ)) (Pi.single (1 : Fin 2) (1 : ℝ))
    (point_law 1) (point_law 1)
  rw [mix3_diag_zero hx] at h00
  rw [mix3_diag_one hx] at h11
  have hxsum : x 0 + x 1 = 1 := by simpa using hx.2
  linarith

lemma half_law : IsLaw (fun _ : Fin 2 => (1 / 2 : ℝ)) := by
  refine ⟨fun _ => by norm_num, ?_⟩
  simp

lemma half_guarantees {y z : Fin 2 → ℝ} (hy : IsLaw y) (hz : IsLaw z) :
    (1 / 2 : ℝ) ≤ mix3 (fun _ : Fin 2 => (1 / 2 : ℝ)) y z := by
  rw [mix3_eq_of_law half_law hy hz]
  have hysum : y 0 + y 1 = 1 := by simpa using hy.2
  have hzsum : z 0 + z 1 = 1 := by simpa using hz.2
  have h1 : y 0 * z 0 ≤ z 0 := by
    nlinarith [mul_nonneg (hy.1 1) (hz.1 0), hysum, hz.1 0]
  have h2 : y 1 * z 1 ≤ z 1 := by
    nlinarith [mul_nonneg (hy.1 0) (hz.1 1), hysum, hz.1 1]
  have hle : y 0 * z 0 + y 1 * z 1 ≤ 1 := by linarith
  norm_num
  linarith


/-- A correlated joint law on the two opponents: half on `(0,0)` and half on
`(1,1)`. This is a law on pairs, but it is not a product of two independent
laws. -/
noncomputable def corrPair : Fin 2 × Fin 2 → ℝ :=
  fun k => if k = ((0 : Fin 2), (0 : Fin 2)) then (1 / 2 : ℝ)
    else if k = ((1 : Fin 2), (1 : Fin 2)) then (1 / 2 : ℝ) else 0

lemma corrPair_law : IsLaw corrPair := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, c⟩
    fin_cases b <;> fin_cases c <;> norm_num [corrPair]
  · rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two]
    norm_num [corrPair]

lemma corrPair_otherMix (a : Fin 2) : otherMix corrPair pairTable a = 1 / 2 := by
  fin_cases a <;>
    simp [otherMix, pairTable, diagTable, corrPair, Fintype.sum_prod_type,
      Fin.sum_univ_two]

lemma half_le_sureHidden_pair : (1 / 2 : ℝ) ≤ sureHidden pairTable := by
  refine le_sureHidden half_law ?_
  rintro ⟨b, c⟩
  fin_cases b <;> fin_cases c <;>
    norm_num [ownMix, pairTable, diagTable, Fin.sum_univ_two]

lemma sureHidden_pair_le_half : sureHidden pairTable ≤ (1 / 2 : ℝ) := by
  refine sureHidden_le corrPair_law ?_
  intro a
  rw [corrPair_otherMix]

lemma sureHidden_pair_eq_half : sureHidden pairTable = (1 / 2 : ℝ) :=
  le_antisymm sureHidden_pair_le_half half_le_sureHidden_pair

/-- The correlated pair law restores the usual preventing lot at the value
`sureHidden pairTable = 1/2`, unlike any product of two independent laws. -/
theorem correlated_prevents_at_sureHidden :
    IsLaw corrPair ∧ ∀ a : Fin 2, otherMix corrPair pairTable a ≤ sureHidden pairTable := by
  refine ⟨corrPair_law, fun a => ?_⟩
  rw [corrPair_otherMix, sureHidden_pair_eq_half]


/-- The expected value with a product law `y ⊗ z` against a pure own action
`a` is the three-side independent expectation. -/
lemma independent_otherMix_eq (a : Fin 2) (y z : Fin 2 → ℝ) :
    otherMix (fun k : Fin 2 × Fin 2 => y k.1 * z k.2) pairTable a =
      mix3 (Pi.single a (1 : ℝ)) y z := by
  fin_cases a <;>
    simp [otherMix, mix3, pairTable, diagTable, Fintype.sum_prod_type,
      Fin.sum_univ_two] <;>
    ring

/-- **The two-sided prevention half does not survive independent opponents.**
For every pair of independent laws `y,z` on the two other sides, some pure
own action gets at least `3/4`; but `sureHidden pairTable = 1/2`. So no
independent pair can play the role of the single preventing law in
`sureHidden_spec`. -/
theorem no_independent_prevention :
    ¬ ∃ y z : Fin 2 → ℝ, IsLaw y ∧ IsLaw z ∧
      ∀ a : Fin 2,
        otherMix (fun k : Fin 2 × Fin 2 => y k.1 * z k.2) pairTable a ≤
          sureHidden pairTable := by
  rintro ⟨y, z, hy, hz, h⟩
  rcases pure_reply_ge_three_quarters hy hz with h0 | h1
  · have hle := h 0
    rw [independent_otherMix_eq, sureHidden_pair_eq_half] at hle
    linarith
  · have hle := h 1
    rw [independent_otherMix_eq, sureHidden_pair_eq_half] at hle
    linarith

/-- **The primal greatest-guarantee theorem survives.** With independent laws
for the two other sides, the greatest number that one own law guarantees is
still attained, and equals `1/2`. -/
theorem independent_greatest_guarantee :
    IsGreatest
      {v : ℝ | ∃ x : Fin 2 → ℝ, IsLaw x ∧
        ∀ y z : Fin 2 → ℝ, IsLaw y → IsLaw z → v ≤ mix3 x y z}
      (1 / 2) := by
  refine ⟨⟨fun _ => (1 / 2 : ℝ), half_law, fun y z hy hz => half_guarantees hy hz⟩, ?_⟩
  rintro v ⟨x, hx, h⟩
  exact guarantee_le_half hx h

/-- A saddle value for the one-move three-sided game with independent lots:
some own law guarantees at least `v`, and some pair of independent opponent
laws holds every own law to at most `v`. -/
def IsThreeSidedValue (v : ℝ) : Prop :=
  (∃ x : Fin 2 → ℝ, IsLaw x ∧
    ∀ y z : Fin 2 → ℝ, IsLaw y → IsLaw z → v ≤ mix3 x y z) ∧
  (∃ y z : Fin 2 → ℝ, IsLaw y ∧ IsLaw z ∧
    ∀ x : Fin 2 → ℝ, IsLaw x → mix3 x y z ≤ v)

/-- **No three-sided value exists under the independent-lot reading.**
The greatest guarantee is `1/2`, while every independent pair of opponent
laws permits a pure own reply of at least `3/4`. Thus the primal value and
the dual independent bound leave a gap `1/2 < 3/4`, and no number is both. -/
theorem no_three_sided_value : ¬ ∃ v : ℝ, IsThreeSidedValue v := by
  rintro ⟨v, ⟨x, hx, hguar⟩, ⟨y, z, hy, hz, hprev⟩⟩
  have hvle : v ≤ 1 / 2 := guarantee_le_half hx hguar
  rcases pure_reply_ge_three_quarters hy hz with h0 | h1
  · have hle := hprev (Pi.single (0 : Fin 2) (1 : ℝ)) (point_law 0)
    linarith
  · have hle := hprev (Pi.single (1 : Fin 2) (1 : ℝ)) (point_law 1)
    linarith


/-- If both other sides use the fair coin, every own law gets exactly `3/4`. -/
lemma fair_fair_mix3 {x : Fin 2 → ℝ} (hx : IsLaw x) :
    mix3 x (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ)) = 3 / 4 := by
  rw [mix3_eq_of_law hx half_law half_law]
  have hxsum : x 0 + x 1 = 1 := by simpa using hx.2
  norm_num
  linarith

/-- The independent dual bound is exactly `3/4`: every independent pair leaves
some pure own reply at least `3/4`, and the fair pair leaves every own law
exactly `3/4`. -/
theorem independent_minimax_eq_three_quarters :
    (∀ y z : Fin 2 → ℝ, IsLaw y → IsLaw z →
      ∃ a : Fin 2, (3 / 4 : ℝ) ≤ mix3 (Pi.single a (1 : ℝ)) y z) ∧
    (∃ y z : Fin 2 → ℝ, IsLaw y ∧ IsLaw z ∧
      ∀ x : Fin 2 → ℝ, IsLaw x → mix3 x y z = 3 / 4) := by
  constructor
  · intro y z hy hz
    rcases pure_reply_ge_three_quarters hy hz with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  · exact ⟨fun _ => (1 / 2 : ℝ), fun _ => (1 / 2 : ℝ), half_law, half_law,
      fun x hx => fair_fair_mix3 hx⟩

end SafeAgents.Others.ThreeSides

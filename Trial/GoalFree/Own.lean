import Trial.GoalFree.SituationsOk

/-!
# Power without goals: the note's metric and the five axioms (trial, for review)

The metric of the published note, `power ζ r`, is `(1/ζ) log₂` of a count, `value ζ r`. Each
construction of `Situations.lean` does something simple to this count (`ζ > 0`):

| Construction | The count |
|---|---|
| one sure outcome, `sure a δ` | is `a^(1−ζ) (e^(−r δ))^ζ` (`value_sure`) |
| further outcomes out of reach, `idle` | stays (`value_idle`) |
| two situations one after the other, `andThen` | is the product (`value_andThen`) |
| a lot that is seen, `lot` | is the mean (`value_lot`) |
| the choice between two situations, `choice` | is the sum (`value_choice`) |
| a fair lot in the place of this choice, `coin` | is the sum times `2^(−ζ)` (`value_coin`) |
| a menu within another | is at most that of the other (`value_within_le`) |
| to be told which of two cases occurred | rises at most by the factor `2^ζ` (`value_told_le`) |
| a change that nobody steers, `noise` | does not rise, if `ζ ≥ 1`, `r ≥ 0` (`value_noise_le`) |

**Verdicts**, for every `ζ > 0` and every real `r`:

* `unsteered_iff`: the first axiom holds exactly for `ζ ≥ 1` and `r ≥ 0`.
* `power_rest`: the other four hold.
* `power_axioms`, `power_axioms_iff`: so all five hold exactly for `ζ ≥ 1` and `r ≥ 0`.
* `power_outOfReach`, `power_sureWorld`, `power_oneBitTold`: the three further axioms, which follow
  from the list, hold.
* `smallTarget_iff`: a sure outcome of smaller volume gives more power exactly for `ζ > 1`.
* `sooner_iff`: a sure outcome that comes later gives less power exactly for `r > 0`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `AxiomSmallTarget`, `AxiomSooner`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### The count of each construction -/

/-- the discounted greatest chance of an outcome is not negative.

* `hS`: `S.Ok`
* `r`: the rate at which later outcomes count less
* `S`: the situation, with `hS`: its laws
* `y`: the outcome

The result is the inequality. -/
theorem chance_nonneg (r : ℝ) {S : Situation} (hS : S.Ok) (y : S.Out) :
    0 ≤ Real.exp (-(r * S.delay y)) * S.menu.reach y :=
  mul_nonneg (Real.exp_pos _).le (Menu.reach_nonneg hS.menu y)

/-- **the count is positive**, since each plan brings about some outcome.

* `hS`: `S.Ok`
* `ζ`, `r`: the exponent and the rate, any reals
* `S`: the situation, with `hS`: its laws

The result is the inequality. -/
theorem value_pos (ζ r : ℝ) {S : Situation} (hS : S.Ok) : 0 < value ζ r S := by
  obtain ⟨i⟩ := S.menu.ne
  have h : ∃ y, 0 < S.menu.law i y := by
    by_contra! h
    have h1 := Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) => h y
    rw [(hS.menu i).2] at h1
    linarith
  obtain ⟨y, hy⟩ := h
  refine Finset.sum_pos' (fun y _ => mul_nonneg (Real.rpow_nonneg (hS.vol y).le _)
    (Real.rpow_nonneg (chance_nonneg r hS y) _)) ⟨y, Finset.mem_univ y, ?_⟩
  exact mul_pos (Real.rpow_pos_of_pos (hS.vol y) _) (Real.rpow_pos_of_pos
    (mul_pos (Real.exp_pos _) (hy.trans_le (S.menu.le_reach y i))) _)

/-- **the count of one sure outcome.**

* `ζ`, `r`: the exponent and the rate
* `a`, `δ`: the volume and the delay of the outcome

The result is the equation. -/
theorem value_sure (ζ r a δ : ℝ) :
    value ζ r (sure a δ) = a ^ (1 - ζ) * Real.exp (-(r * δ)) ^ ζ := by
  have h : (sure a δ).menu.reach () = 1 := by
    obtain ⟨_, hi⟩ := (sure a δ).menu.exists_reach ()
    exact hi
  show ∑ y : Unit, a ^ (1 - ζ) * (Real.exp (-(r * δ)) * (sure a δ).menu.reach y) ^ ζ = _
  rw [Finset.univ_unique, Finset.sum_singleton]
  show a ^ (1 - ζ) * (Real.exp (-(r * δ)) * (sure a δ).menu.reach ()) ^ ζ = _
  rw [h, mul_one]

/-- **outcomes that no plan can bring about do not change the count.**

* `[Fintype Ω]`: `Ω` is finite
* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate
* `S`: the situation
* `Ω`: the further outcomes, finitely many (implicit)
* `v`, `d`: their volumes and delays

The result is the equation. -/
theorem value_idle {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) (S : Situation) {Ω : Type} [Fintype Ω]
    (v d : Ω → ℝ) : value ζ r (S.idle v d) = value ζ r S := by
  have h : ∀ z, (S.idle v d).menu.reach (Sum.inr z) = 0 := fun z =>
    le_antisymm (Menu.reach_le fun _ => le_rfl)
      ((S.idle v d).menu.le_reach (Sum.inr z) (Classical.choice S.menu.ne))
  have e : value ζ r (S.idle v d) = value ζ r S
      + ∑ z, v z ^ (1 - ζ)
        * (Real.exp (-(r * d z)) * (S.idle v d).menu.reach (Sum.inr z)) ^ ζ :=
    Fintype.sum_sum_type _
  rw [e]
  simp only [h, mul_zero, Real.zero_rpow hζ.ne', Finset.sum_const_zero, add_zero]

/-- the greatest chance of a pair of outcomes is the product of the two greatest chances.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the situations, with `hS`, `hT`: their laws
* `y`, `z`: an outcome of the first and one of the second

The result is the equation. -/
theorem reach_andThen {S T : Situation} (hS : S.Ok) (hT : T.Ok) (y : S.Out) (z : T.Out) :
    (S.andThen T).menu.reach (y, z) = S.menu.reach y * T.menu.reach z := by
  refine le_antisymm (Menu.reach_le fun (i : S.menu.Opt × (S.Out → T.menu.Opt)) => ?_) ?_
  · exact mul_le_mul (S.menu.le_reach y i.1) (T.menu.le_reach z (i.2 y))
      ((hT.menu (i.2 y)).1 z) (Menu.reach_nonneg hS.menu y)
  · obtain ⟨i, hi⟩ := S.menu.exists_reach y
    obtain ⟨j, hj⟩ := T.menu.exists_reach z
    rw [hi, hj]
    exact (S.andThen T).menu.le_reach (y, z) (i, fun _ => j)

/-- **the count of two situations, one after the other, is the product of the counts.**

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `ζ`, `r`: the exponent and the rate
* `S`, `T`: the situations, with `hS`, `hT`: their laws

The result is the equation. -/
theorem value_andThen (ζ r : ℝ) {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    value ζ r (S.andThen T) = value ζ r S * value ζ r T := by
  unfold value
  rw [Finset.sum_mul_sum]
  refine (Fintype.sum_prod_type _).trans
    (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_)
  show (S.vol y * T.vol z) ^ (1 - ζ) * (Real.exp (-(r * (S.delay y + T.delay z)))
    * (S.andThen T).menu.reach (y, z)) ^ ζ = _
  have e : Real.exp (-(r * (S.delay y + T.delay z))) * (S.menu.reach y * T.menu.reach z)
      = Real.exp (-(r * S.delay y)) * S.menu.reach y
        * (Real.exp (-(r * T.delay z)) * T.menu.reach z) := by
    rw [show -(r * (S.delay y + T.delay z)) = -(r * S.delay y) + -(r * T.delay z) by ring,
      Real.exp_add]
    ring
  rw [reach_andThen hS hT, e, Real.mul_rpow (hS.vol y).le (hT.vol z).le,
    Real.mul_rpow (chance_nonneg r hS y) (chance_nonneg r hT z)]
  ring

/-- the greatest chance of an outcome after a lot is the chance of the result of the lot times the
greatest chance in the situation that it brings.

* `[Fintype C]`: `C` is finite
* `h0`: `∀ (c : C), 0 ≤ γ c`
* `C`: the results of the lot, finitely many (implicit)
* `γ`: the chance of each result, with `h0`: not negative
* `S`: the situation after each result
* `c`, `y`: a result and an outcome after it

The result is the equation. -/
theorem reach_lot {C : Type} [Fintype C] {γ : C → ℝ} (h0 : ∀ c, 0 ≤ γ c) (S : C → Situation)
    (c : C) (y : (S c).Out) : (lot γ S).menu.reach ⟨c, y⟩ = γ c * (S c).menu.reach y := by
  classical
  refine le_antisymm (Menu.reach_le fun (f : ∀ c, (S c).menu.Opt) =>
    mul_le_mul_of_nonneg_left ((S c).menu.le_reach y (f c)) (h0 c)) ?_
  obtain ⟨i, hi⟩ := (S c).menu.exists_reach y
  obtain ⟨f, hf⟩ : ∃ f : ∀ c, (S c).menu.Opt, f c = i :=
    ⟨Function.update (fun c => Classical.choice (S c).menu.ne) c i,
      Function.update_self (β := fun c => (S c).menu.Opt) c i _⟩
  have h : γ c * (S c).menu.law (f c) y ≤ (lot γ S).menu.reach ⟨c, y⟩ :=
    (lot γ S).menu.le_reach ⟨c, y⟩ f
  rwa [hf, ← hi] at h

/-- **the count after a lot that is seen is the mean of the counts.**

* `[Fintype C]`: `C` is finite
* `h0`, `hS`: `∀ (c : C), 0 < γ c`; `∀ (c : C), (S c).Ok`
* `ζ`, `r`: the exponent and the rate
* `C`: the results of the lot, finitely many (implicit)
* `γ`: the chance of each result, with `h0`: positive
* `S`: the situation after each result, with `hS`: their laws

The result is the equation. -/
theorem value_lot (ζ r : ℝ) {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Situation}
    (h0 : ∀ c, 0 < γ c) (hS : ∀ c, (S c).Ok) :
    value ζ r (lot γ S) = ∑ c, γ c * value ζ r (S c) := by
  unfold value
  refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  show (γ c * (S c).vol y) ^ (1 - ζ)
    * (Real.exp (-(r * (S c).delay y)) * (lot γ S).menu.reach ⟨c, y⟩) ^ ζ = _
  have e : γ c ^ (1 - ζ) * γ c ^ ζ = γ c := by
    rw [← Real.rpow_add (h0 c), sub_add_cancel, Real.rpow_one]
  rw [reach_lot (fun c => (h0 c).le), Real.mul_rpow (h0 c).le ((hS c).vol y).le,
    show Real.exp (-(r * (S c).delay y)) * (γ c * (S c).menu.reach y)
      = γ c * (Real.exp (-(r * (S c).delay y)) * (S c).menu.reach y) by ring,
    Real.mul_rpow (h0 c).le (chance_nonneg r (hS c) y)]
  linear_combination ((S c).vol y ^ (1 - ζ)
    * (Real.exp (-(r * (S c).delay y)) * (S c).menu.reach y) ^ ζ) * e

/-- **the count of the choice between two separate situations is the sum of the counts.**

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `ζ`, `r`: the exponent and the rate
* `S`, `T`: the situations, with `hS`, `hT`: their laws

The result is the equation. -/
theorem value_choice (ζ r : ℝ) {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    value ζ r (S.choice T) = value ζ r S + value ζ r T := by
  obtain ⟨-, h1, h2⟩ := apart_ok hS.menu hT.menu
  have e : value ζ r (S.choice T) = ∑ y, S.vol y ^ (1 - ζ)
        * (Real.exp (-(r * S.delay y)) * (S.menu.apart T.menu).reach (Sum.inl y)) ^ ζ
      + ∑ z, T.vol z ^ (1 - ζ)
        * (Real.exp (-(r * T.delay z)) * (S.menu.apart T.menu).reach (Sum.inr z)) ^ ζ :=
    Fintype.sum_sum_type _
  rw [e]
  simp only [h1, h2]
  rfl

/-- with a fair lot in the place of the choice each greatest chance is halved.

* `S`, `T`: the situations (implicit)

The result is the pair of the equations, for the outcomes of the first and of the second. -/
theorem reach_coin {S T : Situation} :
    (∀ y, (S.coin T).menu.reach (Sum.inl y) = S.menu.reach y / 2) ∧
      ∀ z, (S.coin T).menu.reach (Sum.inr z) = T.menu.reach z / 2 := by
  refine ⟨fun y => ?_, fun z => ?_⟩
  · refine le_antisymm (Menu.reach_le fun (i : S.menu.Opt × T.menu.Opt) =>
      div_le_div_of_nonneg_right (S.menu.le_reach y i.1) zero_le_two) ?_
    obtain ⟨i, hi⟩ := S.menu.exists_reach y
    rw [hi]
    exact (S.coin T).menu.le_reach (Sum.inl y) (i, Classical.choice T.menu.ne)
  · refine le_antisymm (Menu.reach_le fun (i : S.menu.Opt × T.menu.Opt) =>
      div_le_div_of_nonneg_right (T.menu.le_reach z i.2) zero_le_two) ?_
    obtain ⟨j, hj⟩ := T.menu.exists_reach z
    rw [hj]
    exact (S.coin T).menu.le_reach (Sum.inr z) (Classical.choice S.menu.ne, j)

/-- **the count with a fair lot in the place of the choice is `2^(−ζ)` times the sum**: each
greatest chance is halved, and no volume changes.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `ζ`, `r`: the exponent and the rate
* `S`, `T`: the situations, with `hS`, `hT`: their laws

The result is the equation. -/
theorem value_coin (ζ r : ℝ) {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    value ζ r (S.coin T) = 2 ^ (-ζ) * (value ζ r S + value ζ r T) := by
  obtain ⟨h1, h2⟩ := reach_coin (S := S) (T := T)
  have half : ∀ v e c : ℝ, 0 ≤ e → 0 ≤ c →
      v ^ (1 - ζ) * (e * (c / 2)) ^ ζ = 2 ^ (-ζ) * (v ^ (1 - ζ) * (e * c) ^ ζ) :=
    fun v e c he hc => by
      rw [← mul_div_assoc, Real.div_rpow (mul_nonneg he hc) zero_le_two,
        Real.rpow_neg zero_le_two]
      ring
  have e : value ζ r (S.coin T) = ∑ y, S.vol y ^ (1 - ζ)
        * (Real.exp (-(r * S.delay y)) * (S.coin T).menu.reach (Sum.inl y)) ^ ζ
      + ∑ z, T.vol z ^ (1 - ζ)
        * (Real.exp (-(r * T.delay z)) * (S.coin T).menu.reach (Sum.inr z)) ^ ζ :=
    Fintype.sum_sum_type _
  rw [e, mul_add, value, value, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ => ?_)
    (Finset.sum_congr rfl fun z _ => ?_)
  · rw [h1]
    exact half _ _ _ (Real.exp_pos _).le (Menu.reach_nonneg hS.menu y)
  · rw [h2]
    exact half _ _ _ (Real.exp_pos _).le (Menu.reach_nonneg hT.menu z)

/-- if each plan of a menu is a mixture of plans of another, no greatest chance is above the other.

* `h`: `M.Within L`
* `Ω`: the outcomes (implicit)
* `M`, `L`: the menus, with `h`: each plan of `M` is a mixture of plans of `L`
* `y`: the outcome

The result is the inequality. -/
theorem reach_within_le {Ω : Type} {M L : Menu Ω} (h : M.Within L) (y : Ω) :
    M.reach y ≤ L.reach y := Menu.reach_le fun i => by
  obtain ⟨s, hs, hs1, hl⟩ := h i
  rw [hl]
  calc ∑ j, s j * L.law j y ≤ ∑ j, s j * L.reach y :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (L.le_reach y j) (hs j)
    _ = L.reach y := by rw [← Finset.sum_mul, hs1, one_mul]

/-- **if each plan of a menu is a mixture of plans of another, its count is at most the other.**

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hv`, `hM`, `h`: `0 ≤ ζ`; `∀ (y : Ω), 0 < v y`; `M.Ok`; `M.Within L`
* `ζ`: the exponent, with `hζ`: not negative
* `r`: the rate
* `Ω`: the outcomes, finitely many (implicit)
* `v`, `d`: their volumes and delays, with `hv`: volumes are positive
* `M`, `L`: the menus, with `hM`: the laws of the first are probability laws, and `h`: each plan of
  `M` is a mixture of plans of `L`

The result is the inequality. -/
theorem value_within_le {ζ : ℝ} (hζ : 0 ≤ ζ) (r : ℝ) {Ω : Type} [Fintype Ω] {v : Ω → ℝ}
    (d : Ω → ℝ) (hv : ∀ y, 0 < v y) {M L : Menu Ω} (hM : M.Ok) (h : M.Within L) :
    value ζ r ⟨Ω, M, v, d⟩ ≤ value ζ r ⟨Ω, L, v, d⟩ :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (mul_nonneg (Real.exp_pos _).le (Menu.reach_nonneg hM y))
    (mul_le_mul_of_nonneg_left (reach_within_le h y) (Real.exp_pos _).le) hζ)
    (Real.rpow_nonneg (hv y).le _)

/-- the greatest chance of an outcome together with a case is at most that of the outcome.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu on the outcomes together with the case, with `hM`: its laws are probability laws
* `y`, `b`: the outcome and the case

The result is the inequality. -/
theorem reach_told_le {Ω : Type} [Fintype Ω] {M : Menu (Ω × Bool)} (hM : M.Ok) (y : Ω) (b : Bool) :
    M.reach (y, b) ≤ (forget M).reach y := Menu.reach_le fun i =>
  (Finset.single_le_sum (f := fun b => M.law i (y, b)) (fun b _ => (hM i).1 (y, b))
    (Finset.mem_univ b)).trans ((forget M).le_reach y i)

/-- **to be told in addition which of two cases occurred raises the count at most by the factor
`2^ζ`**, if the cases halve the volumes.

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hv`, `hM`: `0 ≤ ζ`; `∀ (y : Ω), 0 < v y`; `M.Ok`
* `ζ`: the exponent, with `hζ`: not negative
* `r`: the rate
* `Ω`: the outcomes, finitely many (implicit)
* `v`, `d`: their volumes and delays, with `hv`: volumes are positive
* `M`: the menu on the outcomes together with the case, with `hM`: its laws are probability laws

The result is the inequality. -/
theorem value_told_le {ζ : ℝ} (hζ : 0 ≤ ζ) (r : ℝ) {Ω : Type} [Fintype Ω] {v : Ω → ℝ}
    (d : Ω → ℝ) (hv : ∀ y, 0 < v y) {M : Menu (Ω × Bool)} (hM : M.Ok) :
    value ζ r ⟨Ω × Bool, M, fun z => v z.1 / 2, fun z => d z.1⟩
      ≤ 2 ^ ζ * value ζ r ⟨Ω, forget M, v, d⟩ := by
  have e : value ζ r ⟨Ω × Bool, M, fun z => v z.1 / 2, fun z => d z.1⟩
      = ∑ y, ∑ b, (v y / 2) ^ (1 - ζ) * (Real.exp (-(r * d y)) * M.reach (y, b)) ^ ζ :=
    Fintype.sum_prod_type _
  have e2 : (2 : ℝ) / 2 ^ (1 - ζ) = 2 ^ ζ := by
    rw [div_eq_iff (Real.rpow_pos_of_pos two_pos _).ne', ← Real.rpow_add two_pos,
      add_sub_cancel, Real.rpow_one]
  rw [e, value, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  refine (Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (mul_nonneg (Real.exp_pos _).le (Menu.reach_nonneg hM _))
    (mul_le_mul_of_nonneg_left (reach_told_le hM y b) (Real.exp_pos _).le) hζ)
    (Real.rpow_nonneg (half_pos (hv y)).le _)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
    Real.div_rpow (hv y).le zero_le_two, ← e2]
  push_cast
  ring

/-- after a change that nobody steers, the discounted greatest chance of a new outcome is at most
the sum of those of the old outcomes, each times the chance that it leads there.

* `hr`, `hS`, `h0`, `hd`: `0 ≤ r`; `S.Ok`; `∀ (y : S.Out) (z : Ω), 0 ≤ κ y z`; `∀ (y : S.Out) (z :
  Ω), κ y z ≠ 0 → S.delay y ≤ d z`
* `r`: the rate, with `hr`: not negative
* `S`: the situation, with `hS`: its laws
* `Ω`: the new outcomes, finitely many (implicit)
* `κ`: the chance of each new outcome after each old one, with `h0`: not negative
* `d`: the new delays, with `hd`: a new outcome comes no earlier than the old ones that lead to it
* `z`: the new outcome

The result is the inequality. -/
theorem chance_noise_le {r : ℝ} (hr : 0 ≤ r) {S : Situation} (hS : S.Ok) {Ω : Type}
    {κ : S.Out → Ω → ℝ} {d : Ω → ℝ} (h0 : ∀ y z, 0 ≤ κ y z)
    (hd : ∀ y z, κ y z ≠ 0 → S.delay y ≤ d z) (z : Ω) :
    Real.exp (-(r * d z)) * (S.menu.garble κ).reach z
      ≤ ∑ y, κ y z * (Real.exp (-(r * S.delay y)) * S.menu.reach y) := by
  obtain ⟨i, hi⟩ := (S.menu.garble κ).exists_reach z
  rw [hi]
  show Real.exp (-(r * d z)) * ∑ y, S.menu.law i y * κ y z ≤ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hk : κ y z = 0
  · simp only [hk, mul_zero, zero_mul, le_refl]
  · have h2 : Real.exp (-(r * d z)) ≤ Real.exp (-(r * S.delay y)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hd y z hk) hr))
    have h3 := mul_le_mul h2 (S.menu.le_reach y i) ((hS.menu i).1 y) (Real.exp_pos _).le
    calc _ = κ y z * (Real.exp (-(r * d z)) * S.menu.law i y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (h0 y z)

/-- **a change of the outcome that nobody steers does not raise the count**, if `ζ ≥ 1`, `r ≥ 0`,
and nothing comes earlier after it.

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hr`, `hS`, `hκ`: `1 ≤ ζ`; `0 ≤ r`; `S.Ok`; `Pool.IsChannel κ`
* `hd`: `∀ (y : S.Out) (z : Ω), κ y z ≠ 0 → S.delay y ≤ d z`
* `ζ`: the exponent, with `hζ`: at least 1
* `r`: the rate, with `hr`: not negative
* `S`: the situation, with `hS`: its laws
* `Ω`: the new outcomes, finitely many (implicit)
* `κ`: the chance of each new outcome after each old one, with `hκ`: probability laws
* `d`: the new delays, with `hd`: a new outcome comes no earlier than the old ones that lead to it

The result is the inequality. -/
theorem value_noise_le {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S : Situation} (hS : S.Ok)
    {Ω : Type} [Fintype Ω] {κ : S.Out → Ω → ℝ} {d : Ω → ℝ} (hκ : IsChannel κ)
    (hd : ∀ y z, κ y z ≠ 0 → S.delay y ≤ d z) : value ζ r (S.noise κ d) ≤ value ζ r S := by
  have h4 : ∀ z, through κ S.vol z ^ (1 - ζ)
        * (Real.exp (-(r * d z)) * (S.menu.garble κ).reach z) ^ ζ
      ≤ ∑ y, κ y z * (S.vol y ^ (1 - ζ)
        * (Real.exp (-(r * S.delay y)) * S.menu.reach y) ^ ζ) := fun z => by
    have h5 := volume_jensen Finset.univ hζ (a := fun y => κ y z) (v := S.vol)
      (c := fun y => Real.exp (-(r * S.delay y)) * S.menu.reach y) (fun y _ => hκ.1 y z)
      (fun y _ => hS.vol y) fun y _ => chance_nonneg r hS y
    have h6 : through κ S.vol z = ∑ y, κ y z * S.vol y :=
      Finset.sum_congr rfl fun y _ => mul_comm _ _
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le
      (Menu.reach_nonneg (hS.menu.garble hκ.1 hκ.2) z)) (chance_noise_le hr hS hκ.1 hd z)
      (zero_le_one.trans hζ))
      (Real.rpow_nonneg (through_nonneg hκ.1 hS.vol z) _)).trans ?_
    rw [h6]
    exact h5
  show ∑ z, through κ S.vol z ^ (1 - ζ)
    * (Real.exp (-(r * d z)) * (S.menu.garble κ).reach z) ^ ζ ≤ _
  refine (Finset.sum_le_sum fun z _ => h4 z).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, hκ.2, one_mul]

/-- **the count after all outcomes are merged into one.**

* `hS`: `S.Ok`
* `ζ`, `r`: the exponent and the rate
* `S`: the situation, with `hS`: its laws
* `δ`: the delay of the merged outcome

The result is the equation: the volumes add up, and the chance is 1. -/
theorem value_merge (ζ r : ℝ) {S : Situation} (hS : S.Ok) (δ : ℝ) :
    value ζ r (S.noise (fun _ (_ : Unit) => 1) fun _ => δ)
      = (∑ y, S.vol y) ^ (1 - ζ) * Real.exp (-(r * δ)) ^ ζ := by
  have h : (S.menu.garble fun _ (_ : Unit) => (1 : ℝ)).reach () = 1 := by
    obtain ⟨i, hi⟩ := (S.menu.garble fun _ (_ : Unit) => (1 : ℝ)).exists_reach ()
    rw [hi]
    show ∑ y, S.menu.law i y * 1 = 1
    simp only [mul_one, (hS.menu i).2]
  show ∑ z : Unit, (∑ y, S.vol y * 1) ^ (1 - ζ) * (Real.exp (-(r * δ))
    * (S.menu.garble fun _ (_ : Unit) => (1 : ℝ)).reach z) ^ ζ = _
  rw [Finset.univ_unique, Finset.sum_singleton]
  show (∑ y, S.vol y * 1) ^ (1 - ζ) * (Real.exp (-(r * δ))
    * (S.menu.garble fun _ (_ : Unit) => (1 : ℝ)).reach ()) ^ ζ = _
  simp only [h, mul_one]

/-! ### The metric -/

/-- **on the scale `x ↦ 2^(ζ x)` power is the count.**

* `hζ`, `hS`: `0 < ζ`; `S.Ok`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate
* `S`: the situation, with `hS`: its laws

The result is the equation. -/
theorem two_rpow_power {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {S : Situation} (hS : S.Ok) :
    (2 : ℝ) ^ (ζ * power ζ r S) = value ζ r S := by
  rw [power, ← mul_assoc, mul_one_div_cancel hζ.ne', one_mul,
    Real.rpow_logb two_pos (by norm_num) (value_pos ζ r hS)]

/-- power compares two situations as the counts do.

* `hζ`, `hS`, `hT`: `0 < ζ`; `S.Ok`; `T.Ok`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate
* `S`, `T`: the situations, with `hS`, `hT`: their laws

The result is the equivalence. -/
theorem power_le_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    power ζ r S ≤ power ζ r T ↔ value ζ r S ≤ value ζ r T := by
  rw [power, power, mul_le_mul_iff_right₀ (one_div_pos.2 hζ),
    Real.logb_le_logb one_lt_two (value_pos ζ r hS) (value_pos ζ r hT)]

/-- **the power of one sure outcome.**

* `hζ`, `ha`: `0 < ζ`; `0 < a`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate
* `a`: the volume, with `ha`: positive
* `δ`: the delay

The result is the equation. -/
theorem power_sure {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    power ζ r (sure a δ) = (1 - ζ) / ζ * Real.logb 2 a - r * δ / Real.log 2 := by
  have h : Real.logb 2 (Real.exp (-(r * δ))) = -(r * δ) / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  rw [power, value_sure, Real.logb_mul (Real.rpow_pos_of_pos ha _).ne'
      (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne', Real.logb_rpow_eq_mul_logb_of_pos ha,
    Real.logb_rpow_eq_mul_logb_of_pos (Real.exp_pos _), h]
  linear_combination (-(r * δ) / Real.log 2) * one_div_mul_cancel hζ.ne'

/-! ### The verdicts -/

/-- **the first axiom holds for `ζ ≥ 1` and `r ≥ 0`.**

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`: the exponent, with `hζ`: at least 1
* `r`: the rate, with `hr`: not negative

The result is the axiom for this metric. -/
theorem power_unsteered {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) : AxiomUnsteered (power ζ r) :=
  fun _ _ _ _ _ hS hκ hz hd => (power_le_iff (zero_lt_one.trans_le hζ) r (hS.noise hκ hz hd) hS).2
    (value_noise_le hζ hr hS hκ hd)

/-- **what no plan can bring about does not matter**, for every `ζ > 0` and every `r`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate, any real

The result is the axiom for this metric. -/
theorem power_outOfReach {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : AxiomOutOfReach (power ζ r) :=
  fun S Ω _ v d _ _ _ => by rw [power, power, value_idle hζ]

/-- **one sure outcome of volume 1 that comes at once gives the power 0**, for every `ζ > 0` and
every `r`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate, any real

The result is the axiom for this metric. -/
theorem power_sureWorld {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : AxiomSureWorld (power ζ r) := by
  show power ζ r (sure 1 0) = 0
  rw [power_sure hζ r one_pos, Real.logb_one, mul_zero, mul_zero, zero_div, sub_zero]

/-- **to be told which of two cases occurred adds at most one bit**, for every `ζ > 0` and every
`r`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate, any real

The result is the axiom for this metric. -/
theorem power_oneBitTold {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : AxiomOneBitTold (power ζ r) := by
  intro Ω _ v d M hv hd hM
  have h1 : Situation.Ok ⟨Ω × Bool, M, fun z => v z.1 / 2, fun z => d z.1⟩ :=
    ⟨hM, fun z => half_pos (hv z.1), fun z => hd z.1⟩
  have h2 : Situation.Ok ⟨Ω, forget M, v, d⟩ := ⟨ok_forget hM, hv, hd⟩
  have p := Real.rpow_pos_of_pos (two_pos (α := ℝ)) ζ
  have h3 := (Real.logb_le_logb one_lt_two (value_pos ζ r h1)
    (mul_pos p (value_pos ζ r h2))).2 (value_told_le hζ.le r d hv hM)
  rw [Real.logb_mul p.ne' (value_pos ζ r h2).ne', Real.logb_rpow two_pos (by norm_num)] at h3
  have h4 := mul_le_mul_of_nonneg_left h3 (one_div_pos.2 hζ).le
  rw [mul_add, one_div_mul_cancel hζ.ne'] at h4
  unfold power
  linarith

/-- **the other four axioms of the list hold for every `ζ > 0` and every `r`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate, any real

The result is the conjunction of the four axioms for this metric, in the order of the list. -/
theorem power_rest {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : AxiomMorePlans (power ζ r) ∧
    AxiomOneAfterOther (power ζ r) ∧ AxiomSeenLot (power ζ r) ∧ AxiomLotForChoice (power ζ r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ω _ v d M L hv hd hM hL h
    have h1 : Situation.Ok ⟨Ω, M, v, d⟩ := ⟨hM, hv, hd⟩
    have h2 : Situation.Ok ⟨Ω, L, v, d⟩ := ⟨hL, hv, hd⟩
    exact (power_le_iff hζ r h1 h2).2 (value_within_le hζ.le r d hv hM h)
  · intro S T hS hT
    rw [power, power, power, value_andThen ζ r hS hT,
      Real.logb_mul (value_pos ζ r hS).ne' (value_pos ζ r hT).ne', mul_add]
  · refine ⟨fun x => 2 ^ (ζ * x), scale_strict hζ, fun C _ γ S h0 h1 hS => ?_⟩
    show (2 : ℝ) ^ (ζ * power ζ r (lot γ S)) = ∑ c, γ c * 2 ^ (ζ * power ζ r (S c))
    rw [two_rpow_power hζ r (ok_lot h0 h1 hS), value_lot ζ r h0 hS]
    exact Finset.sum_congr rfl fun c _ => by rw [two_rpow_power hζ r (hS c)]
  · intro S T hS hT
    have h := value_pos ζ r (hS.choice hT)
    rw [value_choice ζ r hS hT] at h
    rw [power, power, value_coin ζ r hS hT, value_choice ζ r hS hT,
      Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' h.ne',
      Real.logb_rpow two_pos (by norm_num), mul_add, mul_neg, one_div_mul_cancel hζ.ne']
    ring

/-- **the first axiom holds exactly for `ζ ≥ 1` and `r ≥ 0`.** For `ζ < 1` power rises if a sure
outcome is merged with one out of reach; for `r < 0` it rises if a sure outcome is delayed.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate, any real

The result is the equivalence. -/
theorem unsteered_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomUnsteered (power ζ r) ↔ 1 ≤ ζ ∧ 0 ≤ r := by
  refine ⟨fun H => ?_, fun h => power_unsteered h.1 h.2⟩
  have key : ∀ S : Situation, S.Ok → S.Out → ∀ δ, (∀ y, S.delay y ≤ δ) →
      (∑ y, S.vol y) ^ (1 - ζ) * Real.exp (-(r * δ)) ^ ζ ≤ value ζ r S := fun S hS y₀ δ hδ => by
    have hκ : IsChannel fun (_ : S.Out) (_ : Unit) => (1 : ℝ) :=
      ⟨fun _ _ => zero_le_one, fun _ => by simp⟩
    have hz : ∀ _ : Unit, ∃ _ : S.Out, (1 : ℝ) ≠ 0 := fun _ => ⟨y₀, one_ne_zero⟩
    have h := H S Unit (fun _ _ => 1) (fun _ => δ) hS hκ hz fun y _ _ => hδ y
    rwa [power_le_iff hζ r (hS.noise hκ hz fun y _ _ => hδ y) hS, value_merge ζ r hS] at h
  have h1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
  constructor
  · have h := key ((sure 1 0).idle (fun _ : Unit => 1) fun _ => 0)
      (h1.idle (fun _ => one_pos) fun _ => le_rfl) (Sum.inl ()) 0
      (Sum.rec (fun _ => le_rfl) fun _ => le_rfl)
    have e : ∑ y, ((sure 1 0).idle (fun _ : Unit => 1) fun _ => 0).vol y = 2 := by
      show ∑ y : Unit ⊕ Unit, Sum.elim (fun _ => (1 : ℝ)) (fun _ => 1) y = 2
      rw [Fintype.sum_sum_type]
      norm_num
    rw [value_idle hζ, value_sure, e, mul_zero, neg_zero, Real.exp_zero, Real.one_rpow,
      Real.one_rpow, mul_one, mul_one] at h
    by_contra hn
    exact absurd h (Real.one_lt_rpow one_lt_two (by linarith)).not_ge
  · have h := key (sure 1 0) h1 () 1 fun _ => zero_le_one
    have e : ∑ y, (sure 1 0).vol y = 1 := by
      show ∑ _y : Unit, (1 : ℝ) = 1
      simp
    rw [value_sure, e, mul_zero, neg_zero, Real.exp_zero, Real.one_rpow, Real.one_rpow, one_mul,
      mul_one r, mul_one] at h
    by_contra hn
    have h2 : 0 < -r := by linarith [not_le.1 hn]
    exact absurd h (Real.one_lt_rpow (Real.one_lt_exp_iff.2 h2) hζ).not_ge

/-- **the individual power of the published note meets all five axioms** for `ζ ≥ 1`, `r ≥ 0`.

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`: the exponent, with `hζ`: at least 1
* `r`: the rate, with `hr`: not negative

The result is the list of the axioms for this metric. -/
theorem power_axioms {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) : GoalFreeAxioms (power ζ r) := by
  obtain ⟨h2, h3, h4, h5⟩ := power_rest (zero_lt_one.trans_le hζ) r
  exact ⟨⟨power_unsteered hζ hr, h2, h3, h4⟩, h5⟩

/-- **among the exponents `ζ > 0` and all rates, the five axioms hold exactly for `ζ ≥ 1`,
`r ≥ 0`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate, any real

The result is the equivalence. -/
theorem power_axioms_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    GoalFreeAxioms (power ζ r) ↔ 1 ≤ ζ ∧ 0 ≤ r :=
  ⟨fun h => (unsteered_iff hζ r).1 h.unsteered, fun h => power_axioms h.1 h.2⟩

/-! ### Two axioms that tell the parameters apart -/

/-- **Of two sure outcomes that come at the same time, the one of smaller volume gives more power**:
to hit a smaller target counts for more.

* `X`: the metric

The axiom quantifies over the two volumes `a < b` and the delay `δ`. The result is a proposition. -/
def AxiomSmallTarget (X : Situation → ℝ) : Prop :=
  ∀ a b δ : ℝ, 0 < a → a < b → 0 ≤ δ → X (sure b δ) < X (sure a δ)

/-- **Of two sure outcomes of the same volume, the one that comes later gives less power.**

* `X`: the metric

The axiom quantifies over the volume `a` and the two delays `δ < δ'`. The result is a
proposition. -/
def AxiomSooner (X : Situation → ℝ) : Prop :=
  ∀ a δ δ' : ℝ, 0 < a → 0 ≤ δ → δ < δ' → X (sure a δ') < X (sure a δ)

/-- **a smaller target gives more power exactly for `ζ > 1`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate, any real

The result is the equivalence. -/
theorem smallTarget_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomSmallTarget (power ζ r) ↔ 1 < ζ := by
  constructor
  · intro H
    have h := H 1 2 0 one_pos one_lt_two le_rfl
    rw [power_sure hζ r two_pos, power_sure hζ r one_pos, Real.logb_one,
      Real.logb_self_eq_one one_lt_two] at h
    by_contra h1
    have h2 : 0 ≤ (1 - ζ) / ζ := div_nonneg (by linarith) hζ.le
    linarith
  · intro h a b δ ha hab _
    rw [power_sure hζ r ha, power_sure hζ r (ha.trans hab)]
    have h2 : (1 - ζ) / ζ < 0 := div_neg_of_neg_of_pos (by linarith) hζ
    have h3 := mul_lt_mul_of_neg_left (Real.logb_lt_logb one_lt_two ha hab) h2
    linarith

/-- **a later outcome gives less power exactly for `r > 0`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate, any real

The result is the equivalence. -/
theorem sooner_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : AxiomSooner (power ζ r) ↔ 0 < r := by
  have l2 := log_two_pos
  constructor
  · intro H
    have h := H 1 0 1 one_pos le_rfl one_pos
    rw [power_sure hζ r one_pos, power_sure hζ r one_pos, mul_zero, mul_one, zero_div] at h
    by_contra h1
    have h2 : r / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) l2.le
    linarith
  · intro hr a δ δ' ha _ h
    rw [power_sure hζ r ha, power_sure hζ r ha]
    have := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h hr) l2
    linarith

end GoalFree

end SafeAgents

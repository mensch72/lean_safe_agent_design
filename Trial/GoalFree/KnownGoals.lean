import Trial.GoalFree.BitsNeededPlans

/-!
# Power without goals: the best chance, averaged over all goals

A goal is here a set of outcomes. For a given goal a person has a best chance, over all plans, that
the outcome lies in the set. `meanBest` is the mean of this best chance over all sets of outcomes,
all equally likely. In other words, each outcome belongs to the goal with the chance `1/2`,
independently of the others. It belongs to a kind of measures that is in use as a definition of
power: the best value that a person or a machine can reach, averaged over goals that are drawn at
random.

| Axiom | `meanBest` | Theorem |
|---|---|---|
| `AxiomUnsteered` | fails, on every scale | `meanBest_verdicts` |
| `AxiomMorePlans` | holds | `meanBest_morePlans` |
| `AxiomOneAfterOther` | fails, on every scale | `meanBest_verdicts` |
| `AxiomSeenLot` | holds, on the scale of `meanBest` itself | `meanBest_seenLot` |
| `AxiomLotForChoice` | fails, on every scale and in every unit | `meanBest_verdicts` |

**The example** that shows all three failures. A person without any choice has the value `1/2`,
whether the outcome is sure or a coin decides (`meanBest_const`). The choice between two sure
outcomes has the value `3/4` (`meanBest_two_sures`). The choice between two coins, each of which
decides between two outcomes of its own, has the value `11/16` (`meanBest_two_coins`): it is less
because a random goal often contains one of the two outcomes of a coin and not the other.

* To forget which way the coin fell makes the second choice the first one. So a coarser description,
  a change that nobody steers, raises the value from `11/16` to `3/4`.
* A sure outcome and a coin have the same value, but after a free choice they give `3/4` and
  `11/16`. So the value of two situations, one after the other, is no function of the two values.
* A fair lot in the place of the choice leaves `1/2` in both cases. So what it costs is not the
  same.

**Main result.** `meanBest_verdicts`.
The verdicts on other known measures are in `KnownMeasures.lean`.

Definitions: `meanBest`, `oneCoin`, `goalPair`, `whichCoin`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

open Classical in
/-- **The best chance, averaged over all goals**: a goal is a set of outcomes, given by its members;
the mean runs over all of them, with equal weights.

* `S`: the situation

The result is a real, a chance. -/
noncomputable def meanBest (S : Situation) : ℝ :=
  ∑ A : S.Out → Bool, 1 / (Fintype.card (S.Out → Bool) : ℝ) *
    S.menu.best fun y => cond (A y) 1 0

/-- the mean over all goals, written as a sum over another list of them.

* `[Fintype B]`: `B` is finite
* `S`: the situation (implicit)
* `B`: the names of the goals on the other list, finitely many (implicit)
* `e`: which name each goal has
* `F`: the best chance for each name (implicit)
* `h`: it is that of the goal

The result is the equation. -/
theorem meanBest_eq_sum {S : Situation} {B : Type} [Fintype B] (e : (S.Out → Bool) ≃ B)
    {F : B → ℝ} (h : ∀ A : S.Out → Bool, (S.menu.best fun y => cond (A y) 1 0) = F (e A)) :
    meanBest S = ∑ b, 1 / (Fintype.card B : ℝ) * F b := by
  classical
  rw [meanBest, Fintype.card_congr e]
  exact Fintype.sum_equiv e _ _ fun A => by rw [h]

/-! ### The two axioms that hold -/

/-- **a further plan does not lower the mean best chance, and mixtures of plans add nothing.**

The result is the axiom for this measure. -/
theorem meanBest_morePlans : AxiomMorePlans meanBest := fun _ _ _ _ _ _ _ _ _ _ h =>
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h.best_le _)
    (one_div_nonneg.2 (Nat.cast_nonneg _))

/-- after a lot that is seen the best mean of a goal is the mean of the best ones, since the plan is
made for each result on its own.

* `[Fintype C]`: `C` is finite
* `C`: the results of the lot, finitely many (implicit)
* `γ`: the chance of each result (implicit)
* `h0`: it is not negative
* `S`: the situation after each result
* `u`: the goal

The result is the equation. -/
theorem best_seenLot {C : Type} [Fintype C] {γ : C → ℝ} (h0 : ∀ c, 0 ≤ γ c) (S : C → Situation)
    (u : (lot γ S).Out → ℝ) : (lot γ S).menu.best u
      = ∑ c, γ c * (S c).menu.best fun y => u ⟨c, y⟩ := by
  have split : ∀ f : ∀ c, (S c).menu.Opt, ∑ z, (lot γ S).menu.law f z * u z
      = ∑ c, γ c * ∑ y, (S c).menu.law (f c) y * u ⟨c, y⟩ := fun f => by
    refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun c _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
  refine le_antisymm (Menu.best_le fun f => (split f).trans_le ?_) ?_
  · exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ((S c).menu.le_best _ _) (h0 c)
  · choose f hf using fun c => (S c).menu.exists_best fun y => u ⟨c, y⟩
    simp only [hf]
    exact (split f).symm.trans_le ((lot γ S).menu.le_best u f)

/-- **after a lot that is seen the mean best chance is the mean of its values.**

* `[Fintype C]`: `C` is finite
* `C`: the results of the lot, finitely many (implicit)
* `γ`: the chance of each result (implicit)
* `h0`: it is not negative
* `S`: the situation after each result

The result is the equation. -/
theorem meanBest_lot {C : Type} [Fintype C] {γ : C → ℝ} (h0 : ∀ c, 0 ≤ γ c) (S : C → Situation) :
    meanBest (lot γ S) = ∑ c, γ c * meanBest (S c) := by
  classical
  rw [meanBest_eq_sum (S := lot γ S) (Equiv.piCurry fun (c : C) (_ : (S c).Out) => Bool)
    (F := fun f : ∀ c, (S c).Out → Bool => ∑ c, γ c * (S c).menu.best fun y => cond (f c y) 1 0)
    fun A => best_seenLot h0 S fun z => cond (A z) 1 0]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Eq.trans ?_ (congrArg (γ c * ·) (even_table (O := fun c => (S c).Out → Bool) c
    fun A => (S c).menu.best fun y => cond (A y) 1 0))
  show _ = γ c * ∑ f : ∀ c, (S c).Out → Bool, 1 / (Fintype.card (∀ c, (S c).Out → Bool) : ℝ)
    * (S c).menu.best fun y => cond (f c y) 1 0
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => mul_left_comm _ _ _

/-- **after a lot that is seen the mean best chance is a mean**, on its own scale.

The result is the axiom for this measure. -/
theorem meanBest_seenLot : AxiomSeenLot meanBest :=
  ⟨id, strictMono_id, fun _ _ _ S h0 _ _ => meanBest_lot (fun c => (h0 c).le) S⟩

/-! ### Without a choice -/

/-- **without a choice the mean best chance is `1/2`**, whatever is left to luck.

* `S`: the situation (implicit)
* `hS`: its laws hold
* `h`: they are all equal

The result is the equation. -/
theorem meanBest_const {S : Situation} (hS : S.Ok) (h : ∀ i j, S.menu.law i = S.menu.law j) :
    meanBest S = 1 / 2 := by
  classical
  let i : S.menu.Opt := Classical.arbitrary _
  have b : ∀ u : S.Out → ℝ, S.menu.best u = ∑ y, S.menu.law i y * u y := fun u =>
    le_antisymm (Menu.best_le fun j => by rw [h j i]) (S.menu.le_best u i)
  have half : ∀ y : S.Out, ∑ A : S.Out → Bool, 1 / (Fintype.card (S.Out → Bool) : ℝ)
      * cond (A y) 1 0 = 1 / 2 := fun y => by
    rw [even_table (O := fun _ : S.Out => Bool) y fun b => cond b (1 : ℝ) 0]
    simp
  rw [meanBest]
  simp only [b, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm _ (S.menu.law i _), ← Finset.mul_sum, half]
  rw [← Finset.sum_mul, (hS.menu i).2, one_mul]

/-! ### The example -/

/-- **One coin**: a situation with a single plan; a fair coin decides between two outcomes.

The result is a situation with volumes 1 and delays 0. -/
noncomputable def oneCoin : Situation := bare (Menu.single fun _ : Bool => (1 : ℝ) / 2)

/-- one coin is a situation.

The result is the property. -/
theorem ok_oneCoin : oneCoin.Ok :=
  ok_bare (Menu.ok_single (fun _ => one_half_pos.le) (by rw [Fintype.sum_bool]; norm_num))

/-- where each plan has the law of one of two plans, the best mean is the greater of two numbers.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit)
* `i`, `j`: the two plans (implicit)
* `h`: there are no other laws
* `u`: the goal

The result is the equation. -/
theorem best_of_two {Ω : Type} [Fintype Ω] {M : Menu Ω} {i j : M.Opt}
    (h : ∀ k, M.law k = M.law i ∨ M.law k = M.law j) (u : Ω → ℝ) :
    M.best u = max (∑ y, M.law i y * u y) (∑ y, M.law j y * u y) := by
  refine le_antisymm (Menu.best_le fun k => ?_) (max_le (M.le_best u i) (M.le_best u j))
  rcases h k with hk | hk <;> rw [hk]
  exacts [le_max_left _ _, le_max_right _ _]

/-- **a choice between two sure outcomes**: the mean best chance is `3/4`, since only one goal of
four, the empty one, is out of reach.

* `S`: the situation (implicit)
* `e`: a goal, written as the pair of what it says on the two outcomes
* `h`: the person reaches the goal if it contains one of the two outcomes

The result is the value. -/
theorem meanBest_two_sures {S : Situation} (e : (S.Out → Bool) ≃ Bool × Bool)
    (h : ∀ A : S.Out → Bool, (S.menu.best fun y => cond (A y) 1 0)
      = max (cond (e A).1 1 0) (cond (e A).2 1 0)) : meanBest S = 3 / 4 := by
  rw [meanBest_eq_sum e (F := fun p => max (cond p.1 1 0) (cond p.2 1 0)) h]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
    Fintype.card_prod, Fintype.card_bool]
  norm_num

/-- **a choice between two coins, each of which decides between two outcomes of its own**: the mean
best chance is `11/16`.

* `S`: the situation (implicit)
* `e`: a goal, written as what it says on the two outcomes of the first coin and on those of the
  second one
* `h`: the person picks the coin with more outcomes in the goal

The result is the value. -/
theorem meanBest_two_coins {S : Situation} (e : (S.Out → Bool) ≃ (Bool × Bool) × (Bool × Bool))
    (h : ∀ A : S.Out → Bool, (S.menu.best fun y => cond (A y) 1 0)
      = max (1 / 2 * cond (e A).1.1 1 0 + 1 / 2 * cond (e A).1.2 1 0)
        (1 / 2 * cond (e A).2.1 1 0 + 1 / 2 * cond (e A).2.2 1 0)) : meanBest S = 11 / 16 := by
  rw [meanBest_eq_sum e (F := fun p => max (1 / 2 * cond p.1.1 1 0 + 1 / 2 * cond p.1.2 1 0)
    (1 / 2 * cond p.2.1 1 0 + 1 / 2 * cond p.2.2 1 0)) h]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
    Fintype.card_prod, Fintype.card_bool]
  norm_num

/-- a goal on two outcomes that stand side by side, as a pair.

The result is the one-to-one relation. -/
def goalPair : (Unit ⊕ Unit → Bool) ≃ Bool × Bool where
  toFun A := (A (Sum.inl ()), A (Sum.inr ()))
  invFun p := Sum.elim (fun _ => p.1) fun _ => p.2
  left_inv A := by funext y; rcases y with _ | _ <;> rfl
  right_inv _ := rfl

/-- **To forget how the coin fell**: of two coins with two outcomes each only this is left, which
coin it was.

* `y`: the outcome of one of the two coins
* `z`: which coin it was

The result is a chance: 1 if the coin fits, otherwise 0. -/
def whichCoin (y : Bool ⊕ Bool) (z : Unit ⊕ Unit) : ℝ := cond (y.isLeft == z.isLeft) 1 0

/-- **Three choices with one plan each on both sides**: the choice between two sure outcomes, the
choice between two coins, and the second one if it is forgotten how the coin fell.

The result is the triple of the values. -/
theorem meanBest_choices : meanBest ((sure 1 0).choice (sure 1 0)) = 3 / 4 ∧
    meanBest (oneCoin.choice oneCoin) = 11 / 16 ∧
      meanBest ((oneCoin.choice oneCoin).noise whichCoin fun _ => 0) = 3 / 4 := by
  have s : ∀ (a b : ℝ) (u : Unit ⊕ Unit → ℝ), ∑ y, Sum.elim (fun _ => a) (fun _ => b) y * u y
      = a * u (Sum.inl ()) + b * u (Sum.inr ()) := fun a b u => by
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    rfl
  have s' : ∀ (a b : ℝ) (u : Bool ⊕ Bool → ℝ), ∑ y, Sum.elim (fun _ => a) (fun _ => b) y * u y
      = a * u (Sum.inl true) + a * u (Sum.inl false)
        + (b * u (Sum.inr true) + b * u (Sum.inr false)) := fun a b u => by
    rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_bool]
    rfl
  refine ⟨meanBest_two_sures goalPair fun A => ?_, meanBest_two_coins ⟨fun A =>
    ((A (Sum.inl true), A (Sum.inl false)), (A (Sum.inr true), A (Sum.inr false))),
    fun p => Sum.elim (fun b => cond b p.1.1 p.1.2) fun b => cond b p.2.1 p.2.2,
    fun A => ?_, fun p => rfl⟩ fun A => ?_, meanBest_two_sures goalPair fun A => ?_⟩
  · rw [best_of_two (M := ((sure 1 0).choice (sure 1 0)).menu) (i := Sum.inl ()) (j := Sum.inr ())
      (by rintro (_ | _); exacts [Or.inl rfl, Or.inr rfl])]
    refine congrArg₂ max ((s 1 0 fun y => cond (A y) 1 0).trans ?_)
      ((s 0 1 fun y => cond (A y) 1 0).trans ?_)
    · rw [one_mul, zero_mul, add_zero]; rfl
    · rw [one_mul, zero_mul, zero_add]; rfl
  · funext y
    rcases y with (_ | _) | (_ | _) <;> rfl
  · rw [best_of_two (M := (oneCoin.choice oneCoin).menu) (i := Sum.inl ()) (j := Sum.inr ())
      (by rintro (_ | _); exacts [Or.inl rfl, Or.inr rfl])]
    refine congrArg₂ max ((s' (1 / 2) 0 fun y => cond (A y) 1 0).trans ?_)
      ((s' 0 (1 / 2) fun y => cond (A y) 1 0).trans ?_)
    · rw [zero_mul, zero_mul, add_zero, add_zero]; rfl
    · rw [zero_mul, zero_mul, add_zero, zero_add]; rfl
  · -- the laws after the coin is forgotten are those of two sure outcomes
    have l : ∀ z, ((oneCoin.choice oneCoin).noise whichCoin fun _ => 0).menu.law (Sum.inl ()) z
        = Sum.elim (fun _ => (1 : ℝ)) (fun _ => 0) z := fun z => by
      refine (s' (1 / 2) 0 fun y => whichCoin y z).trans ?_
      rcases z with _ | _
      · show (1 : ℝ) / 2 * 1 + 1 / 2 * 1 + (0 * 0 + 0 * 0) = 1
        norm_num
      · show (1 : ℝ) / 2 * 0 + 1 / 2 * 0 + (0 * 1 + 0 * 1) = 0
        norm_num
    have r : ∀ z, ((oneCoin.choice oneCoin).noise whichCoin fun _ => 0).menu.law (Sum.inr ()) z
        = Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1) z := fun z => by
      refine (s' 0 (1 / 2) fun y => whichCoin y z).trans ?_
      rcases z with _ | _
      · show (0 : ℝ) * 1 + 0 * 1 + (1 / 2 * 0 + 1 / 2 * 0) = 0
        norm_num
      · show (0 : ℝ) * 0 + 0 * 0 + (1 / 2 * 1 + 1 / 2 * 1) = 1
        norm_num
    rw [best_of_two (M := ((oneCoin.choice oneCoin).noise whichCoin fun _ => 0).menu)
      (i := Sum.inl ()) (j := Sum.inr ()) (by rintro (_ | _); exacts [Or.inl rfl, Or.inr rfl]),
      funext l, funext r]
    refine congrArg₂ max ((s 1 0 fun y => cond (A y) 1 0).trans ?_)
      ((s 0 1 fun y => cond (A y) 1 0).trans ?_)
    · rw [one_mul, zero_mul, add_zero]; rfl
    · rw [one_mul, zero_mul, zero_add]; rfl

/-- **After a free choice between two sure outcomes** comes a sure outcome, or a coin.

The result is the pair of the values. -/
theorem meanBest_after : meanBest ((freeChoice Bool).andThen (sure 1 0)) = 3 / 4 ∧
    meanBest ((freeChoice Bool).andThen oneCoin) = 11 / 16 := by
  have tt := pickOne_law_self true
  have ff := pickOne_law_self false
  have tf := pickOne_law_ne (show false ≠ true by decide)
  have ft := pickOne_law_ne (show true ≠ false by decide)
  constructor
  · refine meanBest_two_sures ⟨fun A => (A (true, ()), A (false, ())),
      fun p y => cond y.1 p.1 p.2, fun A => ?_, fun p => rfl⟩ fun A => ?_
    · funext ⟨y, _⟩
      rcases y with _ | _ <;> rfl
    · have s : ∀ b : Bool, ∑ y : Bool × Unit, (pickOne Bool).law b y.1 * 1 * cond (A y) 1 0
          = cond (A (b, ())) (1 : ℝ) 0 := fun b => by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_unique]
        rcases b with _ | _
        · simp only [ff, ft, zero_mul, one_mul, zero_add]; rfl
        · simp only [tt, tf, zero_mul, one_mul, add_zero]; rfl
      rw [best_of_two (M := ((freeChoice Bool).andThen (sure 1 0)).menu)
        (i := (true, fun _ => ())) (j := (false, fun _ => ()))
        (by rintro ⟨_ | _, f⟩; exacts [Or.inr rfl, Or.inl rfl])]
      exact congrArg₂ max (s true) (s false)
  · refine meanBest_two_coins ⟨fun A => ((A (true, true), A (true, false)),
      (A (false, true), A (false, false))),
      fun p y => cond y.1 (cond y.2 p.1.1 p.1.2) (cond y.2 p.2.1 p.2.2), fun A => ?_,
      fun p => rfl⟩ fun A => ?_
    · funext ⟨y, z⟩
      rcases y with _ | _ <;> rcases z with _ | _ <;> rfl
    · have s : ∀ b : Bool, ∑ y : Bool × Bool, (pickOne Bool).law b y.1 * (1 / 2) * cond (A y) 1 0
          = 1 / 2 * cond (A (b, true)) (1 : ℝ) 0 + 1 / 2 * cond (A (b, false)) 1 0 := fun b => by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        rcases b with _ | _
        · simp only [ff, ft, zero_mul, one_mul, zero_add]; rfl
        · simp only [tt, tf, zero_mul, one_mul, add_zero]; rfl
      rw [best_of_two (M := ((freeChoice Bool).andThen oneCoin).menu)
        (i := (true, fun _ => ())) (j := (false, fun _ => ()))
        (by rintro ⟨_ | _, f⟩; exacts [Or.inr rfl, Or.inl rfl])]
      exact congrArg₂ max (s true) (s false)

/-! ### The verdicts -/

/-- **The best chance, averaged over all goals, and the five axioms**: it meets the axioms on
further plans and on a lot that is seen; it fails the other three on every scale, all of them by the
example of a coin in the place of a sure outcome.

The result is the conjunction of the verdicts. -/
theorem meanBest_verdicts : AxiomMorePlans meanBest ∧ AxiomSeenLot meanBest ∧
    ∀ g : ℝ → ℝ, StrictMono g → ¬ AxiomUnsteered (fun S => g (meanBest S)) ∧
      ¬ AxiomOneAfterOther (fun S => g (meanBest S)) ∧ ¬ AxiomLotLoss fun S => g (meanBest S) := by
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  have oC := ok_oneCoin
  have oF := ok_freeChoice Bool
  obtain ⟨v1, v2, v3⟩ := meanBest_choices
  obtain ⟨w1, w2⟩ := meanBest_after
  have lt : (11 : ℝ) / 16 < 3 / 4 := by norm_num
  have h1 : meanBest (sure 1 0) = 1 / 2 := meanBest_const o1 fun _ _ => rfl
  have hC : meanBest oneCoin = 1 / 2 := meanBest_const oC fun _ _ => rfl
  refine ⟨meanBest_morePlans, meanBest_seenLot, fun g hg => ⟨fun H => ?_, fun H => ?_, ?_⟩⟩
  · have ch : IsChannel whichCoin := by
      refine ⟨fun y z => ?_, fun y => ?_⟩
      · rcases y with _ | _ <;> rcases z with _ | _
        exacts [zero_le_one, le_rfl, le_rfl, zero_le_one]
      · rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
        rcases y with _ | _
        · exact add_zero (1 : ℝ)
        · exact zero_add (1 : ℝ)
    have h : g (meanBest ((oneCoin.choice oneCoin).noise whichCoin fun _ => 0))
        ≤ g (meanBest (oneCoin.choice oneCoin)) :=
      H (oneCoin.choice oneCoin) (Unit ⊕ Unit) whichCoin (fun _ => 0) (oC.choice oC) ch
        (by
          rintro (_ | _)
          exacts [⟨Sum.inl true, one_ne_zero⟩, ⟨Sum.inr true, one_ne_zero⟩])
        (by rintro (_ | _) _ _ <;> exact le_rfl)
    rw [v2, v3] at h
    exact absurd (hg lt) h.not_gt
  · have a1 : g (meanBest ((freeChoice Bool).andThen (sure 1 0)))
        = g (meanBest (freeChoice Bool)) + g (meanBest (sure 1 0)) := H _ _ oF o1
    have a2 : g (meanBest ((freeChoice Bool).andThen oneCoin))
        = g (meanBest (freeChoice Bool)) + g (meanBest oneCoin) := H _ _ oF oC
    rw [w1, h1] at a1
    rw [w2, hC, ← a1] at a2
    exact absurd (hg.injective a2) lt.ne
  · rintro ⟨c, -, H⟩
    have a1 : g (meanBest ((sure 1 0).coin (sure 1 0)))
        = g (meanBest ((sure 1 0).choice (sure 1 0))) - c := H _ _ o1 o1
    have a2 : g (meanBest (oneCoin.coin oneCoin))
        = g (meanBest (oneCoin.choice oneCoin)) - c := H _ _ oC oC
    rw [meanBest_const (o1.coin o1) fun _ _ => rfl, v1] at a1
    rw [meanBest_const (oC.coin oC) fun _ _ => rfl, v2] at a2
    have h := hg lt
    linarith

end GoalFree

end SafeAgents

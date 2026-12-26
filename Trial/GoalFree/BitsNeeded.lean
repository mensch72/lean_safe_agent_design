import Trial.GoalFree.Bits

/-!
# Power without goals, in bits: which axioms cannot be left out (trial, for review)

An axiom of the list `BitsAxioms` cannot be left out if some metric meets the other five and not
this one. The examples:

| Left out | A metric that meets the other five and not this one | Theorem |
|---|---|---|
| `AxiomOneAfterOther` | `planGap`, the greatest distance between two plans | `bits_after_needed` |
| `AxiomSeenLotBits` | `power 1 0`, that is `log₂ ∑_y m_y` | `bits_seenLot_needed` |
| `AxiomMenuOnly` | `klyubin` minus the least mean delay of a plan | `bits_menuOnly_needed` |
| `AxiomOneBit` | `2 * klyubin` | `bits_oneBit_needed` |

Here `m_y` is the greatest chance of the outcome `y` over all plans, and the distance of two plans
is the total variation distance of their laws. For `AxiomUnsteered` and `AxiomMorePlans` this file
has no example.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `planGap`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### Two examples from the main theorems -/

/-- **`AxiomSeenLotBits` cannot be left out**: the note's metric with `ζ = 1` and without a discount
meets the other five axioms and not this one.

The result is the negation of the axiom and the conjunction of the other five. -/
theorem bits_seenLot_needed : ¬ AxiomSeenLotBits (power 1 0) ∧ AxiomUnsteered (power 1 0) ∧
    AxiomMorePlans (power 1 0) ∧ AxiomOneAfterOther (power 1 0) ∧ AxiomMenuOnly (power 1 0) ∧
      AxiomOneBit (power 1 0) := by
  have form : ∀ S : Situation, power 1 0 S = Real.logb 2 (∑ y, S.menu.reach y) := fun S => by
    simp [power, value]
  obtain ⟨h, hm⟩ := (goalFree_menuOnly_iff (power 1 0)).2 fun S _ => form S
  refine ⟨not_seenLotBits_power one_pos 0, h.unsteered, h.morePlans, h.oneAfterOther, hm, ?_⟩
  have r : ∀ y, (pickOne Bool).reach y = 1 := fun y => le_antisymm
    (Menu.reach_le_one (pickOne_ok Bool).1 y)
    ((pickOne_law_self y).ge.trans ((pickOne Bool).le_reach y y))
  have e : ∑ y, (pickOne Bool).reach y = 2 := by
    rw [Fintype.sum_bool, r, r]
    norm_num
  exact (form _).trans ((congrArg (Real.logb 2) e).trans (Real.logb_self_eq_one one_lt_two))

/-- **`AxiomOneBit` cannot be left out**: twice Klyubin's empowerment meets the other five axioms
and not this one.

The result is the negation of the axiom and the conjunction of the other five. -/
theorem bits_oneBit_needed : ¬ AxiomOneBit (fun S => 2 * klyubin S) ∧
    AxiomUnsteered (fun S => 2 * klyubin S) ∧ AxiomMorePlans (fun S => 2 * klyubin S) ∧
      AxiomOneAfterOther (fun S => 2 * klyubin S) ∧ AxiomSeenLotBits (fun S => 2 * klyubin S) ∧
        AxiomMenuOnly fun S => 2 * klyubin S := by
  refine ⟨fun h => ?_, (klyubin_multiple_iff _).2 ⟨2, zero_le_two, fun _ _ => rfl⟩⟩
  have e : klyubin (freeChoice Bool) = 1 := klyubin_bits.oneBit
  have h' : 2 * klyubin (freeChoice Bool) = 1 := h
  rw [e] at h'
  norm_num at h'

/-! ### Delays -/

/-- **`AxiomMenuOnly` cannot be left out**: Klyubin's empowerment minus the least mean delay of a
plan meets the other five axioms and not this one.

The result is the negation of the axiom and the conjunction of the other five. The least mean delay
is written as minus the greatest mean of minus the delay. -/
theorem bits_menuOnly_needed :
    ¬ AxiomMenuOnly (fun S => klyubin S + S.menu.best fun y => -S.delay y) ∧
      AxiomUnsteered (fun S => klyubin S + S.menu.best fun y => -S.delay y) ∧
        AxiomMorePlans (fun S => klyubin S + S.menu.best fun y => -S.delay y) ∧
          AxiomOneAfterOther (fun S => klyubin S + S.menu.best fun y => -S.delay y) ∧
            AxiomSeenLotBits (fun S => klyubin S + S.menu.best fun y => -S.delay y) ∧
              AxiomOneBit fun S => klyubin S + S.menu.best fun y => -S.delay y := by
  have hK := klyubin_bits
  refine ⟨fun H => ?_, fun S Ω _ κ d hS hκ hr hd => ?_, fun Ω _ v d M L hv hd hM hL h =>
    add_le_add (hK.morePlans Ω v d M L hv hd hM hL h) (h.best_le _), fun S T hS hT => ?_,
    fun C _ γ S h0 h1 hS => ?_, ?_⟩
  · have o := ok_sure one_pos (le_refl 0)
    have a : klyubin (sure 1 1) + (sure 1 1).menu.best (fun _ => -1)
        = klyubin (sure 1 0) + (sure 1 0).menu.best (fun _ => -0) := H Unit _ _ _ _ _ o.menu
      (fun _ => one_pos) (fun _ => zero_le_one) (fun _ => one_pos) fun _ => le_rfl
    rw [klyubin_sure, klyubin_sure, Menu.best_const (ok_sure one_pos zero_le_one).menu,
      Menu.best_const o.menu] at a
    norm_num at a
  · refine add_le_add (hK.unsteered S Ω κ d hS hκ hr hd) (Menu.best_le fun i => ?_)
    refine le_trans (le_of_eq ?_) (S.menu.le_best _ i |>.trans' (Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (show ∑ z, κ y z * -d z ≤ -S.delay y from ?_) ((hS.menu i).1 y)))
    · show ∑ z, (∑ y, S.menu.law i y * κ y z) * -d z = _
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => mul_assoc _ _ _
    · calc ∑ z, κ y z * -d z ≤ ∑ z, κ y z * -S.delay y := Finset.sum_le_sum fun z _ => by
            by_cases hz : κ y z = 0
            · rw [hz, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (neg_le_neg (hd y z hz)) (hκ.1 y z)
        _ = -S.delay y := by rw [← Finset.sum_mul, hκ.2, one_mul]
  · have e : ∀ i (f : S.Out → T.menu.Opt), ∑ z, (S.andThen T).menu.law (i, f) z
        * -(S.andThen T).delay z = ∑ y, S.menu.law i y * -S.delay y
          + ∑ y, S.menu.law i y * ∑ z, T.menu.law (f y) z * -T.delay z := fun i f => by
      refine (Fintype.sum_prod_type _).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      show ∑ z, S.menu.law i y * T.menu.law (f y) z * -(S.delay y + T.delay z) = _
      have one := (hT.menu (f y)).2
      calc _ = S.menu.law i y * -S.delay y * ∑ z, T.menu.law (f y) z
            + S.menu.law i y * ∑ z, T.menu.law (f y) z * -T.delay z := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun z _ => by ring
        _ = _ := by rw [one, mul_one]
    have b : (S.andThen T).menu.best (fun z => -(S.andThen T).delay z)
        = S.menu.best (fun y => -S.delay y) + T.menu.best fun z => -T.delay z := by
      refine le_antisymm (Menu.best_le ?_) ?_
      · rintro ⟨i, f⟩
        rw [e i f]
        refine add_le_add (S.menu.le_best (fun y => -S.delay y) i) ?_
        calc _ ≤ ∑ y, S.menu.law i y * T.menu.best fun z => -T.delay z :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
                (T.menu.le_best (fun z => -T.delay z) (f y)) ((hS.menu i).1 y)
          _ = _ := by rw [← Finset.sum_mul, (hS.menu i).2, one_mul]
      · obtain ⟨i, hi⟩ := S.menu.exists_best fun y => -S.delay y
        obtain ⟨j, hj⟩ := T.menu.exists_best fun z => -T.delay z
        have l := (S.andThen T).menu.le_best (fun z => -(S.andThen T).delay z) (i, fun _ => j)
        rw [e i fun _ => j, ← Finset.sum_mul, (hS.menu i).2, one_mul, ← hi, ← hj] at l
        exact l
    show klyubin (S.andThen T) + (S.andThen T).menu.best (fun z => -(S.andThen T).delay z) = _
    rw [hK.oneAfterOther S T hS hT, b]
    ring
  · have e : ∀ f : ∀ c, (S c).menu.Opt, ∑ z, (lot γ S).menu.law f z * -(lot γ S).delay z
        = ∑ c, γ c * ∑ y, (S c).menu.law (f c) y * -(S c).delay y := fun f => by
      refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun c _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
    have b : (lot γ S).menu.best (fun z => -(lot γ S).delay z)
        = ∑ c, γ c * (S c).menu.best fun y => -(S c).delay y := by
      refine le_antisymm (Menu.best_le fun f => (e f).trans_le (Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left ((S c).menu.le_best (fun y => -(S c).delay y) (f c))
          (h0 c).le)) ?_
      choose f hf using fun c => (S c).menu.exists_best fun y => -(S c).delay y
      exact (Finset.sum_congr rfl fun c _ => by rw [hf c]).trans_le
        ((e f).ge.trans ((lot γ S).menu.le_best (fun z => -(lot γ S).delay z) f))
    show klyubin (lot γ S) + (lot γ S).menu.best (fun z => -(lot γ S).delay z)
      = ∑ c, γ c * (klyubin (S c) + (S c).menu.best fun y => -(S c).delay y)
    rw [hK.seenLotBits C γ S h0 h1 hS, b, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => (mul_add _ _ _).symm
  · show klyubin (freeChoice Bool) + (freeChoice Bool).menu.best (fun _ => -0) = 1
    rw [Menu.best_const (ok_freeChoice Bool).menu, neg_zero, add_zero]
    exact hK.oneBit

/-! ### The greatest distance between two plans -/

/-- **The greatest distance between two plans**: half the sum over the outcomes of the difference of
their chances, in absolute value, for the two plans for which it is greatest.

* `S`: the situation

The result is a real number. -/
noncomputable def planGap (S : Situation) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun z : S.menu.Opt × S.menu.Opt =>
    (∑ y, |S.menu.law z.1 y - S.menu.law z.2 y|) / 2

/-- the distance between two plans is at most the greatest one.

* `S`: the situation
* `i`, `j`: the plans

The result is the inequality. -/
theorem le_planGap (S : Situation) (i j : S.menu.Opt) :
    (∑ y, |S.menu.law i y - S.menu.law j y|) / 2 ≤ planGap S :=
  Finset.le_sup' (fun z : S.menu.Opt × S.menu.Opt =>
    (∑ y, |S.menu.law z.1 y - S.menu.law z.2 y|) / 2) (Finset.mem_univ (i, j))

/-- two plans have the greatest distance.

* `S`: the situation

The result is the existence of the plans. -/
theorem exists_planGap (S : Situation) : ∃ i j : S.menu.Opt,
    planGap S = (∑ y, |S.menu.law i y - S.menu.law j y|) / 2 := by
  obtain ⟨z, -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun z : S.menu.Opt × S.menu.Opt => (∑ y, |S.menu.law z.1 y - S.menu.law z.2 y|) / 2
  exact ⟨z.1, z.2, h⟩

/-- the greatest distance is at most 1.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem planGap_le_one {S : Situation} (hS : S.Ok) : planGap S ≤ 1 := by
  obtain ⟨i, j, h⟩ := exists_planGap S
  have b : ∑ y, |S.menu.law i y - S.menu.law j y| ≤ ∑ y, (S.menu.law i y + S.menu.law j y) :=
    Finset.sum_le_sum fun y _ => abs_le.2
      ⟨by linarith [(hS.menu i).1 y], by linarith [(hS.menu j).1 y]⟩
  rw [Finset.sum_add_distrib, (hS.menu i).2, (hS.menu j).2] at b
  linarith

/-- a mixture of plans is not farther from a law than the farthest of these plans.

* `[Fintype Ω]`: `Ω` is finite
* `r0`, `r1`, `h`: `∀ (j : L.Opt), 0 ≤ r j`; `∑ j, r j = 1`; `∀ (j : L.Opt), ∑ y, |L.law j y - q y|
  ≤ c`
* `Ω`: the outcomes, finitely many (implicit)
* `L`: the menu (implicit)
* `r`: the shares of the plans (implicit), with `r0`: not negative, `r1`: of sum 1
* `q`: the law, any numbers (implicit)
* `c`: the bound (implicit), with `h`: no plan is farther from `q`

The result is the inequality. -/
theorem mixture_dist_le {Ω : Type} [Fintype Ω] {L : Menu Ω} {r : L.Opt → ℝ} (r0 : ∀ j, 0 ≤ r j)
    (r1 : ∑ j, r j = 1) {q : Ω → ℝ} {c : ℝ} (h : ∀ j, ∑ y, |L.law j y - q y| ≤ c) :
    ∑ y, |∑ j, r j * L.law j y - q y| ≤ c := by
  calc ∑ y, |∑ j, r j * L.law j y - q y| ≤ ∑ y, ∑ j, r j * |L.law j y - q y| := by
        refine Finset.sum_le_sum fun y _ => ?_
        have e : ∑ j, r j * L.law j y - q y = ∑ j, r j * (L.law j y - q y) := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, r1, one_mul]
        rw [e]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
        rw [abs_mul, abs_of_nonneg (r0 j)]
    _ = ∑ j, r j * ∑ y, |L.law j y - q y| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j, r j * c := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (r0 j)
    _ = c := by rw [← Finset.sum_mul, r1, one_mul]

/-- **`AxiomOneAfterOther` cannot be left out**: the greatest distance between two plans meets the
other five axioms and not this one.

The result is the negation of the axiom and the conjunction of the other five. -/
theorem bits_after_needed : ¬ AxiomOneAfterOther planGap ∧ AxiomUnsteered planGap ∧
    AxiomMorePlans planGap ∧ AxiomSeenLotBits planGap ∧ AxiomMenuOnly planGap ∧
      AxiomOneBit planGap := by
  have one : planGap (freeChoice Bool) = 1 := by
    refine le_antisymm (planGap_le_one (ok_freeChoice Bool)) ?_
    have h : (∑ y, |(pickOne Bool).law true y - (pickOne Bool).law false y|) / 2
        ≤ planGap (freeChoice Bool) := le_planGap (freeChoice Bool) true false
    rw [Fintype.sum_bool, pickOne_law_self, pickOne_law_self, pickOne_law_ne Bool.false_ne_true,
      pickOne_law_ne Bool.false_ne_true.symm] at h
    norm_num at h
    exact h
  have o := ok_freeChoice Bool
  refine ⟨fun H => ?_, fun S Ω _ κ d hS hκ _ _ => ?_, fun Ω _ v d M L _ _ _ _ h => ?_,
    fun C _ γ S h0 _ _ => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl, one⟩
  · have a := H _ _ o o
    rw [one] at a
    linarith [planGap_le_one (o.andThen o)]
  · obtain ⟨i, j, e⟩ := exists_planGap (S.noise κ d)
    rw [e]
    refine le_trans (div_le_div_of_nonneg_right ?_ two_pos.le) (le_planGap S i j)
    show ∑ z, |∑ y, S.menu.law i y * κ y z - ∑ y, S.menu.law j y * κ y z| ≤ _
    calc _ ≤ ∑ z, ∑ y, |S.menu.law i y - S.menu.law j y| * κ y z := by
          refine Finset.sum_le_sum fun z _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
          rw [← sub_mul, abs_mul, abs_of_nonneg (hκ.1 y z)]
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, hκ.2, mul_one]
  · obtain ⟨i, j, e⟩ := exists_planGap ⟨Ω, M, v, d⟩
    obtain ⟨r, r0, r1, hr⟩ := h i
    obtain ⟨s, s0, s1, hs⟩ := h j
    have b : ∀ k l, ∑ y, |L.law k y - L.law l y| ≤ 2 * planGap ⟨Ω, L, v, d⟩ := fun k l => by
      have : (∑ y, |L.law k y - L.law l y|) / 2 ≤ _ := le_planGap ⟨Ω, L, v, d⟩ k l
      linarith
    have b' : ∀ l, ∑ y, |L.law l y - M.law i y| ≤ 2 * planGap ⟨Ω, L, v, d⟩ := fun l => by
      have := mixture_dist_le r0 r1 (q := L.law l) fun k => b k l
      simp only [← hr] at this
      simpa only [abs_sub_comm] using this
    have c := mixture_dist_le s0 s1 b'
    simp only [← hs] at c
    have e' : planGap ⟨Ω, M, v, d⟩ = (∑ y, |M.law i y - M.law j y|) / 2 := e
    simp only [abs_sub_comm (M.law j _)] at c
    linarith
  · have e : ∀ f g : ∀ c, (S c).menu.Opt,
        (∑ z, |(lot γ S).menu.law f z - (lot γ S).menu.law g z|) / 2
          = ∑ c, γ c * ((∑ y, |(S c).menu.law (f c) y - (S c).menu.law (g c) y|) / 2) :=
      fun f g => by
        rw [Finset.sum_congr rfl fun c _ => mul_div_assoc' (γ c) _ (2 : ℝ), ← Finset.sum_div]
        refine congrArg (· / 2) ((Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun c _ => ?_))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        show |γ c * _ - γ c * _| = _
        rw [← mul_sub, abs_mul, abs_of_pos (h0 c)]
    refine le_antisymm ?_ ?_
    · obtain ⟨f, g, h⟩ := exists_planGap (lot γ S)
      rw [h, e f g]
      exact Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (le_planGap (S c) (f c) (g c)) (h0 c).le
    · choose f g h using fun c => exists_planGap (S c)
      exact (Finset.sum_congr rfl fun c _ => by rw [h c]).trans_le
        ((e f g).ge.trans (le_planGap (lot γ S) f g))

end GoalFree

end SafeAgents

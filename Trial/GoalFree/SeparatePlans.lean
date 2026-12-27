import SafeAgents.GoalFree.Options
import SafeAgents.GoalFree.OrderMeans
import SafeAgents.GoalFree.SituationsOk

/-!
# Plans whose outcomes do not overlap: five axioms that do not imply the one on seen lots

Shannon's zero-error capacity with feedback counts how many messages can be sent without any error.
For a person it is the logarithm of a number of plans, `separate`: the plans get weights, such that
no outcome is possible under plans with a total weight above 1, and the number is the greatest total
weight. By the theorem on linear programmes it is the greatest value over the laws `p` of the plans
of `min_y 1/p({a : q_a(y) > 0})`.

On situations, where every plan has an outcome, this metric (`separateBits`) meets the five axioms
`OptionAxioms` (`separateBits_axioms`): power does not rise by changes that nobody steers or by
mixtures of plans, unreachable outcomes do not matter, it adds up over separate matters, and over a
choice the numbers of options add up. After a lot whose result is seen it takes the least value
(`separate_lot`). So it does not meet the axiom on seen lots, and this axiom does not follow from
the five (`seenLot_not_implied`).

If plans may fail, it breaks the axiom on further plans (`separate_not_better`): two plans that lead
to one of two outcomes each, with the chance 1/2 only, count as two, and the one plan that leads to
either of them with the chance 1/2 counts as one, although it is at least as good as each of the
two.
-/

namespace SafeAgents

open Pool Finset

namespace GoalFree

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-- **Weights of plans that do not overlap**: no outcome is possible under plans with a total weight
above 1.

* `Ω`: the outcomes (implicit)
* `M`: the plans
* `w`: the weight of each plan

The result is a proposition. -/
def Separate (M : Menu Ω) (w : M.Opt → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ y, ∑ i, (if M.law i y = 0 then 0 else w i) ≤ 1

/-- **The number of plans whose outcomes do not overlap**, where a plan may count in part.

* `Ω`: the outcomes (implicit)
* `M`: the plans

The result is the greatest total weight. -/
noncomputable def separate (M : Menu Ω) : ℝ := sSup {x | ∃ w, Separate M w ∧ ∑ i, w i = x}

/-- **Zero-error power**: the logarithm of this number, in bits. An example only.

* `S`: the situation

The result is a real number. -/
noncomputable def separateBits (S : Situation) : ℝ :=
  letI := S.fin
  Real.logb 2 (separate S.menu)

namespace Separate

/-- a plan of a menu has a possible outcome.

* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (`Ω` implicit)
* `M`, `hM`: the plans, each of them a law (`M` implicit)
* `i`: a plan

The result: an outcome with a chance that is not 0. -/
theorem exists_outcome {M : Menu Ω} (hM : M.Ok) (i : M.Opt) : ∃ y, M.law i y ≠ 0 := by
  by_contra h
  push Not at h
  have := (hM i).2
  simp [h] at this

/-- the total weight is at most the number of outcomes.

* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (`Ω` implicit)
* `M`, `hM`: the plans, each of them a law (`M` implicit)
* `w`, `hw`: weights that do not overlap (`w` implicit)

The result is the bound. -/
theorem total_le {M : Menu Ω} (hM : M.Ok) {w : M.Opt → ℝ} (hw : Separate M w) :
    ∑ i, w i ≤ Fintype.card Ω := by
  classical
  calc ∑ i, w i ≤ ∑ i, ∑ y, (if M.law i y = 0 then 0 else w i) := sum_le_sum fun i _ => by
        obtain ⟨y, hy⟩ := exists_outcome hM i
        refine (le_of_eq (ite_eq_right hy).symm).trans (single_le_sum (f := fun y =>
          if M.law i y = 0 then 0 else w i) (fun y _ => ?_) (mem_univ y))
        split_ifs
        exacts [le_rfl, hw.1 i]
    _ = ∑ y, ∑ i, (if M.law i y = 0 then 0 else w i) := sum_comm
    _ ≤ ∑ _y : Ω, 1 := sum_le_sum fun y _ => hw.2 y
    _ = _ := by simp

/-- each total weight is at most the number.

* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (`Ω` implicit)
* `M`, `hM`: the plans, each of them a law (`M` implicit)
* `w`, `hw`: weights that do not overlap (`w` implicit)

The result is the bound. -/
theorem le_separate {M : Menu Ω} (hM : M.Ok) {w : M.Opt → ℝ} (hw : Separate M w) :
    ∑ i, w i ≤ separate M :=
  le_csSup ⟨Fintype.card Ω, by rintro _ ⟨w', hw', rfl⟩; exact total_le hM hw'⟩ ⟨w, hw, rfl⟩

omit [Fintype Ω] in
/-- a bound for all total weights is a bound for the number.

* `Ω`: the outcomes (implicit)
* `M`: the plans (implicit)
* `c`: the bound (implicit)
* `h`: each total weight is at most `c`

The result is the bound. -/
theorem separate_le {M : Menu Ω} {c : ℝ} (h : ∀ w, Separate M w → ∑ i, w i ≤ c) :
    separate M ≤ c := by
  refine csSup_le ⟨_, fun _ => 0, ⟨fun _ => le_rfl, fun y => by simp⟩, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  exact h w hw

/-- the number is at least 1.

* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (`Ω` implicit)
* `M`, `hM`: the plans, each of them a law (`M` implicit)

The result is the bound. -/
theorem one_le {M : Menu Ω} (hM : M.Ok) : 1 ≤ separate M := by
  classical
  obtain ⟨i₀⟩ : Nonempty M.Opt := M.ne
  have h : Separate M (Pi.single i₀ 1) := by
    refine ⟨fun i => ?_, fun y => ?_⟩
    · by_cases h : i = i₀ <;> simp [h]
    · refine (sum_le_sum (g := Pi.single i₀ (1 : ℝ)) fun i _ => ?_).trans (by simp)
      split_ifs
      · by_cases h : i = i₀ <;> simp [h]
      · exact le_rfl
  simpa using le_separate hM h

omit [Fintype Ω] in
/-- **Weights can be carried over from one menu to another one**: if each plan has a counterpart,
and for each outcome there is another one that a plan can have if its counterpart can have the
first.

* `Ω`, `Ω'`, `[Fintype Ω']`: the outcomes of the two menus, finitely many in the second one (`Ω`,
  `Ω'` implicit)
* `M`, `L`, `hL`: the plans, and the plans of the other menu, each of them a law (`M`, `L` implicit)
* `f`: the counterpart of each plan
* `h`: the condition on the outcomes

The result: the number of the other menu is at least that of the first. -/
theorem separate_le_of {M : Menu Ω} {L : Menu Ω'} (hL : L.Ok) (f : M.Opt → L.Opt)
    (h : ∀ z, ∃ y, ∀ i, L.law (f i) z ≠ 0 → M.law i y ≠ 0) : separate M ≤ separate L := by
  classical
  refine separate_le fun w hw => ?_
  have hw' : Separate L fun j => ∑ i, if f i = j then w i else 0 := by
    refine ⟨fun j => sum_nonneg fun i _ => ?_, fun z => ?_⟩
    · split_ifs
      exacts [hw.1 i, le_rfl]
    · obtain ⟨y, hy⟩ := h z
      refine le_trans ?_ (hw.2 y)
      have e : ∀ j, (if L.law j z = 0 then 0 else ∑ i, if f i = j then w i else 0) =
          ∑ i, if f i = j then (if L.law j z = 0 then 0 else w i) else 0 := fun j => by
        split_ifs <;> simp
      rw [sum_congr rfl fun j _ => e j, sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [sum_ite_eq univ (f i), ite_eq_left (mem_univ _)]
      by_cases h1 : L.law (f i) z = 0
      · rw [ite_eq_left h1]
        split_ifs
        exacts [le_rfl, hw.1 i]
      · rw [ite_eq_right h1, ite_eq_right (hy i h1)]
  refine le_trans (le_of_eq ?_) (le_separate hL hw')
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_ite_eq univ (f i), ite_eq_left (mem_univ _)]

/-- the greatest total weight is reached.

* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (`Ω` implicit)
* `M`, `hM`: the plans, each of them a law (`M` implicit)

The result: weights that do not overlap and whose total is the number. -/
theorem exists_weights {M : Menu Ω} (hM : M.Ok) : ∃ w, Separate M w ∧ ∑ i, w i = separate M := by
  have hc : IsCompact {w | Separate M w} := by
    refine (isCompact_Icc (a := (0 : M.Opt → ℝ)) (b := 1)).of_isClosed_subset ?_ fun w hw =>
      ⟨hw.1, fun i => ?_⟩
    · have e : {w | Separate M w} = (⋂ i, {w : M.Opt → ℝ | 0 ≤ w i}) ∩
          ⋂ y, {w | ∑ i, (if M.law i y = 0 then 0 else w i) ≤ 1} := by
        ext w
        simp [Separate]
      rw [e]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_iInter fun y => isClosed_le (continuous_finsetSum _ fun i _ => ?_)
          continuous_const)
      split_ifs
      exacts [continuous_const, continuous_apply i]
    · obtain ⟨y, hy⟩ := exists_outcome hM i
      refine le_trans ?_ (hw.2 y)
      refine (le_of_eq (ite_eq_right hy).symm).trans (single_le_sum (f := fun i =>
        if M.law i y = 0 then 0 else w i) (fun i _ => ?_) (mem_univ i))
      split_ifs
      exacts [le_rfl, hw.1 i]
  obtain ⟨w, hw, h⟩ := hc.exists_isMaxOn ⟨fun _ => 0, fun _ => le_rfl, fun y => by simp⟩
    (continuous_finsetSum univ fun i _ => continuous_apply i).continuousOn
  exact ⟨w, hw, le_antisymm (le_separate hM hw) (separate_le fun w' hw' => h hw')⟩

/-! ### Two matters, one after the other; a choice; a lot that is seen -/

/-- **Over two separate matters, one after the other, the numbers multiply.**

* `S`, `T`, `hS`, `hT`: two situations with data in their ranges (`S`, `T` implicit)

The result is the equation. -/
theorem separate_andThen {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    letI := S.fin; letI := T.fin
    separate (S.andThen T).menu = separate S.menu * separate T.menu := by
  classical
  let := S.fin
  let := T.fin
  have hU : (S.andThen T).menu.Ok := (hS.andThen hT).menu
  have v0 : 0 < separate T.menu := one_pos.trans_le (one_le hT.menu)
  apply le_antisymm
  · refine separate_le fun w hw => ?_
    -- the weights of the first plans, divided by the number for the second matter
    have h1 : Separate S.menu fun a => (∑ f, w (a, f)) / separate T.menu := by
      refine ⟨fun a => div_nonneg (sum_nonneg fun f _ => hw.1 _) v0.le, fun y => ?_⟩
      have h2 : Separate T.menu fun b => ∑ i : S.menu.Opt × (S.Out → T.menu.Opt),
          if S.menu.law i.1 y = 0 then 0 else if i.2 y = b then w i else 0 := by
        refine ⟨fun b => sum_nonneg fun i _ => ?_, fun z => le_trans ?_ (hw.2 (y, z))⟩
        · split_ifs
          exacts [le_rfl, hw.1 i, le_rfl]
        · have e : ∀ b, (if T.menu.law b z = 0 then 0 else ∑ i : S.menu.Opt × (S.Out → T.menu.Opt),
              if S.menu.law i.1 y = 0 then 0 else if i.2 y = b then w i else 0) =
              ∑ i : S.menu.Opt × (S.Out → T.menu.Opt), if i.2 y = b then
                (if S.menu.law i.1 y * T.menu.law b z = 0 then 0 else w i) else 0 := fun b => by
            split_ifs with h
            · simp [h]
            · exact sum_congr rfl fun i _ => by
                by_cases h3 : S.menu.law i.1 y = 0 <;> simp [h3, h]
          rw [sum_congr rfl fun b _ => e b, sum_comm]
          refine le_of_eq (sum_congr rfl fun i _ => ?_)
          rw [sum_ite_eq univ (i.2 y), ite_eq_left (mem_univ _)]
          rfl
      have h3 := le_separate hT.menu h2
      rw [sum_comm] at h3
      have e : ∀ a, (if S.menu.law a y = 0 then 0 else (∑ f, w (a, f)) / separate T.menu) =
          (if S.menu.law a y = 0 then 0 else ∑ f, w (a, f)) / separate T.menu := fun a => by
        split_ifs <;> simp
      rw [sum_congr rfl fun a _ => e a, ← sum_div, div_le_one v0]
      refine le_trans (le_of_eq ?_) h3
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun a _ => ?_
      split_ifs with h
      · simp
      · refine sum_congr rfl fun f _ => ?_
        simp
    have h4 := le_separate hS.menu h1
    rw [← sum_div, div_le_iff₀ v0] at h4
    refine le_trans (le_of_eq ?_) h4
    exact Fintype.sum_prod_type _
  · obtain ⟨w₁, h1, e1⟩ := exists_weights hS.menu
    obtain ⟨w₂, h2, e2⟩ := exists_weights hT.menu
    have h3 : Separate (S.menu.prod T.menu) fun i => w₁ i.1 * w₂ i.2 := by
      refine ⟨fun i => mul_nonneg (h1.1 _) (h2.1 _), fun z => ?_⟩
      have e : ∀ i : S.menu.Opt × T.menu.Opt,
          (if S.menu.law i.1 z.1 * T.menu.law i.2 z.2 = 0 then 0 else w₁ i.1 * w₂ i.2) =
            (if S.menu.law i.1 z.1 = 0 then 0 else w₁ i.1) *
              if T.menu.law i.2 z.2 = 0 then 0 else w₂ i.2 := fun i => by
        by_cases h : S.menu.law i.1 z.1 = 0 <;> by_cases h' : T.menu.law i.2 z.2 = 0 <;>
          simp [h, h']
      show (∑ i : S.menu.Opt × T.menu.Opt, if S.menu.law i.1 z.1 * T.menu.law i.2 z.2 = 0 then 0
        else w₁ i.1 * w₂ i.2) ≤ 1
      rw [sum_congr rfl fun i _ => e i, Fintype.sum_prod_type]
      show ∑ a, ∑ b, (if S.menu.law a z.1 = 0 then 0 else w₁ a) *
        (if T.menu.law b z.2 = 0 then 0 else w₂ b) ≤ 1
      rw [← Fintype.sum_mul_sum]
      have h5 : 0 ≤ ∑ b, if T.menu.law b z.2 = 0 then 0 else w₂ b := sum_nonneg fun b _ => by
        split_ifs
        exacts [le_rfl, h2.1 b]
      exact (mul_le_mul_of_nonneg_right (h1.2 z.1) h5).trans ((one_mul _).trans_le (h2.2 z.2))
    have h4 : ∑ i : S.menu.Opt × T.menu.Opt, w₁ i.1 * w₂ i.2 ≤ _ :=
      le_separate (Menu.Ok.prod hS.menu hT.menu) h3
    rw [Fintype.sum_prod_type] at h4
    refine le_trans (le_of_eq ?_) (h4.trans (separate_le_of hU (fun i => (i.1, fun _ => i.2))
      fun z => ⟨z, fun _ h => h⟩))
    rw [← e1, ← e2, Fintype.sum_mul_sum]

/-- **Over a choice between two situations the numbers add up.**

* `S`, `T`, `hS`, `hT`: two situations with data in their ranges (`S`, `T` implicit)

The result is the equation. -/
theorem separate_choice {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    letI := S.fin; letI := T.fin
    separate (S.choice T).menu = separate S.menu + separate T.menu := by
  classical
  let := S.fin
  let := T.fin
  have hU : (S.choice T).menu.Ok := (hS.choice hT).menu
  apply le_antisymm
  · refine separate_le fun w hw => ?_
    have h1 : Separate S.menu fun a => w (.inl a) := by
      refine ⟨fun a => hw.1 _, fun y => ?_⟩
      have h := (Fintype.sum_sum_type _).symm.trans_le (hw.2 (.inl y))
      exact (add_eq_left.2 (sum_eq_zero fun b _ => ite_eq_left rfl)).symm.trans_le h
    have h2 : Separate T.menu fun b => w (.inr b) := by
      refine ⟨fun a => hw.1 _, fun y => ?_⟩
      have h := (Fintype.sum_sum_type _).symm.trans_le (hw.2 (.inr y))
      exact (add_eq_right.2 (sum_eq_zero fun b _ => ite_eq_left rfl)).symm.trans_le h
    exact (Fintype.sum_sum_type _).trans_le (add_le_add (le_separate hS.menu h1)
      (le_separate hT.menu h2))
  · obtain ⟨w₁, h1, e1⟩ := exists_weights hS.menu
    obtain ⟨w₂, h2, e2⟩ := exists_weights hT.menu
    have h3 : Separate (S.choice T).menu (Sum.elim w₁ w₂) := by
      refine ⟨fun i => ?_, fun y => (Fintype.sum_sum_type _).trans_le ?_⟩
      · cases i
        exacts [h1.1 _, h2.1 _]
      · cases y with
        | inl y => exact (add_eq_left.2 (sum_eq_zero fun b _ => ite_eq_left rfl)).trans_le (h1.2 y)
        | inr y => exact (add_eq_right.2 (sum_eq_zero fun b _ => ite_eq_left rfl)).trans_le (h2.2 y)
    rw [← e1, ← e2]
    exact (Fintype.sum_sum_type (Sum.elim w₁ w₂)).symm.trans_le (le_separate hU h3)

/-- **After a lot whose result is seen the number is the least one.**

* `C`, `[Fintype C]`, `[Nonempty C]`: the results of the lot, finitely many, at least one (`C`
  implicit)
* `γ`, `h0`, `h1`: their chances, positive, with the sum 1 (`γ` implicit)
* `S`, `hS`: the situation after each result, with data in their ranges (`S` implicit)

The result is the equation. -/
theorem separate_lot {C : Type} [Fintype C] [Nonempty C] {γ : C → ℝ} {S : C → Situation}
    (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) :
    letI := fun c => (S c).fin
    separate (lot γ S).menu = univ.inf' univ_nonempty fun c => separate (S c).menu := by
  classical
  let := fun c => (S c).fin
  have hU : (lot γ S).menu.Ok := (ok_lot h0 h1 hS).menu
  apply le_antisymm
  · exact le_inf' _ _ fun c _ => separate_le_of (hS c).menu (fun f => f c)
      fun z => ⟨⟨c, z⟩, fun f h => mul_ne_zero (h0 c).ne' h⟩
  · choose w hw e using fun c => exists_weights (hS c).menu
    have pos : ∀ c, 0 < separate (S c).menu := fun c => one_pos.trans_le (one_le (hS c).menu)
    obtain ⟨P, hP, hP1⟩ := exists_table (p := fun c i => w c i / separate (S c).menu) fun c =>
      ⟨fun i => div_nonneg ((hw c).1 i) (pos c).le, by
        rw [← sum_div, e c, div_self (pos c).ne']⟩
    set m := univ.inf' univ_nonempty fun c => separate (S c).menu with hm
    have m0 : 0 < m := (lt_inf'_iff _).2 fun c _ => pos c
    have h2 : Separate (lot γ S).menu fun f => m * P f := by
      refine ⟨fun f => mul_nonneg m0.le (hP.1 f), fun ⟨c, y⟩ => ?_⟩
      have h3 := hP1 c fun i => if (S c).menu.law i y = 0 then 0 else 1
      have e1 : ∀ f : ∀ c, (S c).menu.Opt,
          (if (lot γ S).menu.law f ⟨c, y⟩ = 0 then 0 else m * P f) =
            m * (P f * if (S c).menu.law (f c) y = 0 then 0 else 1) := fun f => by
        have e2 : (lot γ S).menu.law f ⟨c, y⟩ = 0 ↔ (S c).menu.law (f c) y = 0 :=
          mul_eq_zero_iff_left (h0 c).ne'
        by_cases h : (S c).menu.law (f c) y = 0
        · rw [ite_eq_left (e2.2 h), ite_eq_left h, mul_zero, mul_zero]
        · rw [ite_eq_right (mt e2.1 h), ite_eq_right h, mul_one]
      refine (le_of_eq ((sum_congr rfl fun f _ => e1 f).trans (mul_sum _ _ _).symm)).trans ?_
      refine (congrArg (m * ·) h3).trans_le ?_
      have e3 : ∑ i, w c i / separate (S c).menu * (if (S c).menu.law i y = 0 then 0 else 1) =
          (∑ i, if (S c).menu.law i y = 0 then 0 else w c i) / separate (S c).menu := by
        rw [sum_div]
        exact sum_congr rfl fun i _ => by split_ifs <;> simp
      show m * ∑ i, w c i / separate (S c).menu * (if (S c).menu.law i y = 0 then 0 else 1) ≤ 1
      rw [e3, ← mul_div_assoc, div_le_one (pos c)]
      exact (mul_le_of_le_one_right m0.le ((hw c).2 y)).trans (inf'_le _ (mem_univ c))
    refine le_trans (le_of_eq ?_) (le_separate hU h2)
    exact ((mul_sum _ _ _).symm.trans ((congrArg (m * ·) hP.2).trans (mul_one m))).symm

end Separate

open Separate

/-! ### The five axioms, and not the one on seen lots -/

/-- **The metric meets the five axioms**: it does not rise by changes that nobody steers or by
mixtures of plans, unreachable outcomes do not matter, it adds up over separate matters, and over a
choice the numbers of options add up.

The result is `OptionAxioms`. -/
theorem separateBits_axioms : OptionAxioms separateBits where
  unsteered S Ω _ κ d hS hκ h _ := by
    let := S.fin
    have hN : (S.menu.garble κ).Ok := Menu.Ok.garble hκ.1 hκ.2 hS.menu
    refine Real.logb_le_logb_of_le one_lt_two (one_pos.trans_le (Separate.one_le hN))
      (separate_le_of hS.menu id fun y => ?_)
    -- some new outcome is possible after `y`, and it is possible under each plan that can have `y`
    have hy : ∃ z, κ y z ≠ 0 := by
      by_contra h
      push Not at h
      have := hκ.2 y
      simp [h] at this
    obtain ⟨z, hz⟩ := hy
    refine ⟨z, fun i hi => (lt_of_lt_of_le ?_ (single_le_sum (f := fun y => S.menu.law i y * κ y z)
      (fun y _ => mul_nonneg ((hS.menu i).1 y) (hκ.1 y z)) (mem_univ y))).ne'⟩
    exact mul_pos (lt_of_le_of_ne ((hS.menu i).1 y) (Ne.symm hi))
      (lt_of_le_of_ne (hκ.1 y z) (Ne.symm hz))
  morePlans Ω _ v d M L hv hd hM hL h := by
    refine Real.logb_le_logb_of_le one_lt_two (one_pos.trans_le (Separate.one_le hM)) ?_
    -- each plan is a mixture; one plan in the mixture serves as its counterpart
    have h1 : ∀ i, ∃ j, ∀ y, L.law j y ≠ 0 → M.law i y ≠ 0 := fun i => by
      obtain ⟨r, hr, hr1, hl⟩ := h i
      have : ∃ j, r j ≠ 0 := by
        by_contra h
        push Not at h
        simp [h] at hr1
      obtain ⟨j, hj⟩ := this
      refine ⟨j, fun y hy => ?_⟩
      rw [hl y]
      exact (lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (hr j) (Ne.symm hj))
        (lt_of_le_of_ne ((hL j).1 y) (Ne.symm hy))) (single_le_sum (f := fun j => r j * L.law j y)
          (fun j _ => mul_nonneg (hr j) ((hL j).1 y)) (mem_univ j))).ne'
    choose f hf using h1
    exact separate_le_of hL f fun y => ⟨y, fun i => hf i y⟩
  outOfReach S Ω _ v d hS hv hd := by
    let := S.fin
    refine congrArg (Real.logb 2) (le_antisymm (separate_le_of hS.menu id fun y => ⟨.inl y,
      fun i h => h⟩) (separate_le_of (hS.idle hv hd).menu id fun z => ?_))
    cases z with
    | inl y => exact ⟨y, fun i h => h⟩
    | inr z =>
      obtain ⟨y, -⟩ := exists_outcome hS.menu (Classical.choice S.menu.ne)
      exact ⟨y, fun i h => absurd rfl h⟩
  oneAfterOther S T hS hT := by
    let := S.fin
    let := T.fin
    refine (congrArg (Real.logb 2) (separate_andThen hS hT)).trans (Real.logb_mul ?_ ?_)
    exacts [(one_pos.trans_le (Separate.one_le hS.menu)).ne',
      (one_pos.trans_le (Separate.one_le hT.menu)).ne']
  optionsAdd S T hS hT := by
    let := S.fin
    let := T.fin
    have p : ∀ {U : Situation}, U.Ok → (2 : ℝ) ^ separateBits U = letI := U.fin; separate U.menu :=
      fun {U} hU => by
        let := U.fin
        exact Real.rpow_logb two_pos (by norm_num) (one_pos.trans_le (Separate.one_le hU.menu))
    rw [p (hS.choice hT), p hS, p hT]
    exact separate_choice hS hT

/-- **The axiom on seen lots does not follow from the five.** Take a fair lot between a sure
outcome, with power 0, and a choice between two sure outcomes, with one bit. After it is seen this
metric takes the least value, 0, and no strictly increasing scale has the number at 0 as the mean of
those at 0 and at 1.

The result: a metric that meets the five axioms and not the one on seen lots. -/
theorem seenLot_not_implied : ∃ X : Situation → ℝ, OptionAxioms X ∧ ¬ AxiomSeenLot X := by
  refine ⟨separateBits, separateBits_axioms, ?_⟩
  rintro ⟨φ, hφ, h⟩
  have h1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
  let U : Bool → Situation := fun b => if b then (sure 1 0).choice (sure 1 0) else sure 1 0
  have hU : ∀ b, (U b).Ok := fun b => by
    cases b
    exacts [h1, h1.choice h1]
  let := fun b => (U b).fin
  have n1 : separate (sure 1 0).menu = 1 := by
    let := (sure 1 0).fin
    refine le_antisymm (separate_le fun w hw => le_trans (le_of_eq ?_) (hw.2 ())) (Separate.one_le
      h1.menu)
    exact sum_congr rfl fun i _ => (ite_eq_right one_ne_zero).symm
  have n2 : separate (U true).menu = 2 := by
    refine (separate_choice h1 h1).trans ?_
    rw [n1, one_add_one_eq_two]
  have g0 : ∀ c : Bool, (0 : ℝ) < (fun _ => 1 / 2 : Bool → ℝ) c := fun _ => by norm_num
  have g1 : ∑ c, (fun _ => 1 / 2 : Bool → ℝ) c = 1 := by norm_num
  have e := h Bool (fun _ => 1 / 2) U g0 g1 hU
  have v0 : separateBits (U false) = 0 := (congrArg (Real.logb 2) n1).trans Real.logb_one
  have v1 : separateBits (U true) = 1 :=
    (congrArg (Real.logb 2) n2).trans (Real.logb_self_eq_one one_lt_two)
  have v2 : separateBits (lot (fun _ => 1 / 2) U) = 0 := by
    refine (congrArg (Real.logb 2) ((separate_lot g0 g1 hU).trans ?_)).trans Real.logb_one
    refine le_antisymm ((inf'_le _ (mem_univ false)).trans_eq n1) (le_inf' _ _ fun b _ => ?_)
    exact Separate.one_le (hU b).menu
  rw [Fintype.sum_bool, v2, v0, v1] at e
  linarith [hφ one_pos]

/-- **If plans may fail, the number breaks the axiom on further plans.** Of two outcomes, `P` has a
plan for each, which leads there with the chance 1/2 and fails otherwise; `Q` has the one plan that
leads to either of them with the chance 1/2.

The result: `Q`'s plan is at least as good as each of `P`'s, for every outcome, but the number is 1
for `Q` and 2 for `P`. -/
theorem separate_not_better :
    let P : Menu Bool := ⟨Bool, fun i y => if y = i then 1 / 2 else 0⟩
    let Q : Menu Bool := ⟨Unit, fun _ _ => 1 / 2⟩
    (∀ i y, P.law i y ≤ Q.law () y) ∧ separate P = 2 ∧ separate Q = 1 := by
  intro P Q
  have hP : ∀ w, Separate P w → ∑ i, w i ≤ 2 := fun w hw => by
    have h1 := hw.2 true
    have h2 := hw.2 false
    have e : ∑ i, w i = w true + w false := Fintype.sum_bool w
    simp [P] at h1 h2
    linarith
  have hQ : ∀ w, Separate Q w → ∑ i, w i ≤ 1 := fun w hw => by
    have h1 := hw.2 true
    simpa [Q] using h1
  refine ⟨fun i y => ?_, le_antisymm (separate_le hP) (le_csSup ⟨2, ?_⟩
    ⟨fun _ => 1, ⟨fun _ => zero_le_one, fun y => ?_⟩, ?_⟩), le_antisymm (separate_le hQ)
    (le_csSup ⟨1, ?_⟩ ⟨fun _ => 1, ⟨fun _ => zero_le_one, fun y => ?_⟩, ?_⟩)⟩
  · show (if y = i then 1 / 2 else 0 : ℝ) ≤ 1 / 2
    split_ifs <;> norm_num
  · rintro _ ⟨w, hw, rfl⟩
    exact hP w hw
  · cases y <;> simp [P]
  · simp [P]
  · rintro _ ⟨w, hw, rfl⟩
    exact hQ w hw
  · simp [Q]
  · simp [Q]

end GoalFree

end SafeAgents

import Trial.GoalFree.ProspectsFamily

/-!
# The sums of the metrics between Klyubin's empowerment and individual power (trial, for review)

`ProspectsFamily.lean` has for each order `β` between 0 and 1 a metric on prospects, where delays
are random and plans may fail. This file shows how its sums `Prospect.bestSum` behave for two
prospects one after the other (`Prospect.bestSum_andThen`), after a lot that is seen
(`Prospect.bestSum_lot`) and over a choice (`Prospect.bestSum_choice`).

**Status**: proved with the standard axioms only; no `sorry`. No new definition.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

namespace Prospect

variable {S T : Prospect} {α z s : ℝ}

/-! ### One after the other -/

/-- for two prospects one after the other the discounted chances multiply.

* `hT`: `T.Ok`
* `S`, `T`: the two prospects (the second one implicit), with `hT`: the laws of the second one
* `s`: the rate
* `a`: a plan for both
* `y`, `t`: an outcome of each

The result is the equation. -/
theorem disc_andThen (S : Prospect) (hT : T.Ok) (s : ℝ) (a : (S.andThen T).Opt) (y : S.Out)
    (t : T.Out) : (S.andThen T).disc s a (y, t) = S.disc s a.1 y * T.disc s (a.2 y) t := by
  have := hT.finite (a.2 y) t
  show (meanDisc s (S.law a.1 y ∗ T.law (a.2 y) t)).toReal = _
  rw [meanDisc_conv, ENNReal.toReal_mul]
  rfl

/-- **for two prospects one after the other the greatest sums multiply.**

* `S`, `T`: a prospect (implicit)
* `α`, `z`: a number (implicit)
* `s`: the rate (implicit)
* `hS`, `hT`, `hs`, `hα`: `S.Ok`; `T.Ok`; `0 ≤ s`; `0 < α`
* `hz`: `0 ≤ z`
* `S`, `T` (implicit), with `hS`, `hT`: their laws
* `α`, `z`, `s` (implicit), with `hs`: a rate that is not negative, `hα`: a positive order, `hz`: an
  exponent that is not negative

The result is the equation. -/
theorem bestSum_andThen (hS : S.Ok) (hT : T.Ok) (hs : 0 ≤ s) (hα : 0 < α) (hz : 0 ≤ z) :
    (S.andThen T).bestSum α z s = S.bestSum α z s * T.bestSum α z s := by
  have e : ∀ {J : Type} [Fintype J] (a : J → S.Opt) (b : J → S.Out → T.Opt) (w : J → ℝ),
      rowSum α z (S.andThen T).vol (fun j => (S.andThen T).disc s (a j, b j)) w
        = rowSum α z (fun p : S.Out × T.Out => S.vol p.1 * T.vol p.2)
          (fun j p => S.disc s (a j) p.1 * T.disc s (b j p.1) p.2) w := fun a b w =>
    Finset.sum_congr rfl fun p _ => congrArg (fun m => (S.vol p.1 * T.vol p.2) ^ (1 - z) * m ^ z)
      (congrArg (meanOrder α w) (funext fun j => disc_andThen S hT s (a j, b j) p.1 p.2))
  apply le_antisymm
  · refine bestSum_le fun n h w hw => ?_
    refine (e (fun i => (h i).1) (fun i => (h i).2) w).le.trans ?_
    refine (rowSum_andThen hS.vol (fun i y => S.disc_nonneg s (h i).1 y) hw hT.vol
      (x' := fun i y t => T.disc s ((h i).2 y) t) (fun i y t => T.disc_nonneg s _ t)
      fun y q hq => hT.rowSum_le hs hα hz (fun i => (h i).2 y) hq).trans ?_
    exact mul_le_mul_of_nonneg_right (hS.rowSum_le hs hα hz _ hw) (hT.bestSum_pos hs hα hz).le
  · rw [mul_comm]
    refine mul_bestSum_le (hT.bestSum_pos hs hα hz).le fun n h w hw => ?_
    rw [mul_comm]
    refine mul_bestSum_le (rowSum_nonneg hS.vol (fun i y => S.disc_nonneg s _ y) hw.1)
      fun m k u hu => ?_
    rw [← rowSum_prod hS.vol (fun i y => S.disc_nonneg s _ y) hw.1 hT.vol
      (fun i y => T.disc_nonneg s _ y) hu.1]
    have hP : IsLaw fun i : Fin n × Fin m => w i.1 * u i.2 :=
      ⟨fun i => mul_nonneg (hw.1 _) (hu.1 _), by
        rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, hu.2, hw.2, mul_one]⟩
    exact (e (fun i : Fin n × Fin m => h i.1) (fun i _ => k i.2) _).ge.trans
      ((hS.andThen hT).rowSum_le hs hα hz _ hP)

/-! ### A lot that is seen -/

/-- after a lot the discounted chance is that after the result, times the chance of the result.

* `[Fintype C]`: `C` is finite
* `h0`: `∀ (c : C), 0 ≤ γ c`
* `C`: the results, finitely many (implicit)
* `γ`: their chances (implicit), with `h0`: not negative
* `S`: the prospect after each result
* `s`: the rate
* `a`: a plan for each result
* `c`, `y`: a result and an outcome after it

The result is the equation. -/
theorem disc_lot {C : Type} [Fintype C] {γ : C → ℝ} (h0 : ∀ c, 0 ≤ γ c) (S : C → Prospect) (s : ℝ)
    (a : (lot γ S).Opt) (c : C) (y : (S c).Out) :
    (lot γ S).disc s a ⟨c, y⟩ = γ c * (S c).disc s (a c) y := by
  show (meanDisc s (ENNReal.ofReal (γ c) • (S c).law (a c) y)).toReal = _
  rw [meanDisc_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 c)]
  rfl

/-- **after a lot that is seen the greatest sum is the mean of the greatest sums.**

* `[Fintype C]`: `C` is finite
* `α`, `z`: a number (implicit)
* `s`: the rate (implicit)
* `h0`, `h1`, `hS`, `hs`: `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C), (S c).Ok`; `0 ≤ s`
* `hα`, `hz`: `0 < α`; `0 ≤ z`
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `h0`: positive, `h1`: of sum 1
* `S`: the prospect after each result (implicit), with `hS`: their laws
* `α`, `z`, `s` (implicit), with `hs`, `hα`, `hz` as in `bestSum_andThen`

The result is the equation. -/
theorem bestSum_lot {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Prospect} (h0 : ∀ c, 0 < γ c)
    (h1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) (hs : 0 ≤ s) (hα : 0 < α) (hz : 0 ≤ z) :
    (lot γ S).bestSum α z s = ∑ c, γ c * (S c).bestSum α z s := by
  classical
  have hr : ∀ {J : Type} [Fintype J] (h : J → (lot γ S).Opt) {w : J → ℝ}, (∀ j, 0 ≤ w j) →
      rowSum α z (lot γ S).vol (fun j => (lot γ S).disc s (h j)) w
        = ∑ c, γ c * rowSum α z (S c).vol (fun j => (S c).disc s (h j c)) w := fun h w hw => by
    refine Eq.trans ?_ (rowSum_lot hα hw h0 (fun c => (hS c).vol)
      (t := fun j c y => (S c).disc s (h j c) y) fun j c y => (S c).disc_nonneg s _ y)
    exact congrArg (fun x => rowSum α z (fun p : Σ c, (S c).Out => γ p.1 * (S p.1).vol p.2) x w)
      (funext fun j => funext fun p => disc_lot (fun c => (h0 c).le) S s (h j) p.1 p.2)
  apply le_antisymm
  · refine bestSum_le fun n h w hw => ?_
    rw [hr h hw.1]
    exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
      ((hS c).rowSum_le hs hα hz _ hw) (h0 c).le
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    choose n h w hw hlt using fun c => exists_lt_rowSum (sub_lt_self ((S c).bestSum α z s) hε)
    obtain ⟨P, hP, hF⟩ := exists_table hw
    have key := (hr (J := ∀ c, Fin (n c)) (fun f c => h c (f c)) hP.1).ge.trans
      ((ok_lot h0 h1 hS).rowSum_le hs hα hz _ hP)
    have e : ∀ c, rowSum α z (S c).vol (fun f : ∀ c, Fin (n c) => (S c).disc s (h c (f c))) P
        = rowSum α z (S c).vol (fun i => (S c).disc s (h c i)) (w c) := fun c =>
      Finset.sum_congr rfl fun y _ => congrArg (fun m => (S c).vol y ^ (1 - z) * m ^ z)
        (congrArg (· ^ (1 / α)) (hF c fun i => (S c).disc s (h c i) y ^ α))
    have h2 : ∑ c, γ c * ((S c).bestSum α z s - ε) ≤ (lot γ S).bestSum α z s :=
      le_trans (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        ((hlt c).le.trans (e c).ge) (h0 c).le) key
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul] at h2
    exact sub_le_iff_le_add.1 h2

/-! ### A choice -/

/-- weights that need not add up to 1.

* `[Fintype J]`, `[Nonempty J]`: `J` is finite; `J` is not empty
* `S`: a prospect (implicit)
* `α`, `z`: a number (implicit)
* `s`: the rate (implicit)
* `k`: an element of `J → S.Opt`
* `hS`, `hs`, `hα`, `hz`: `S.Ok`; `0 ≤ s`; `0 < α`; `0 ≤ z`
* `hu`: `∀ (j : J), 0 ≤ u j`
* `S` (implicit), with `hS`: its laws
* `α`, `z`, `s` (implicit), with `hs`, `hα`, `hz` as in `bestSum_andThen`
* `J`: names of the plans, finitely many and at least one (implicit), `k`: the plans
* `u`: their weights (implicit), with `hu`: not negative

The result is the inequality. -/
theorem Ok.rowSum_weights_le (hS : S.Ok) (hs : 0 ≤ s) (hα : 0 < α) (hz : 0 ≤ z) {J : Type}
    [Fintype J] [Nonempty J] (k : J → S.Opt) {u : J → ℝ} (hu : ∀ j, 0 ≤ u j) :
    rowSum α z S.vol (fun j => S.disc s (k j)) u ≤ (∑ j, u j) ^ (z / α) * S.bestSum α z s := by
  obtain ⟨q, hq, e⟩ := exists_share hu
  have h0 : 0 ≤ ∑ j, u j := Finset.sum_nonneg fun j _ => hu j
  have h := rowSum_weights (α := α) (z := z) (v := S.vol) (fun j y => S.disc_nonneg s (k j) y)
    hq.1 h0
  rw [← funext e] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left (hS.rowSum_le hs hα hz k hq) (Real.rpow_nonneg h0 _)

/-- over a choice the sums for the two prospects add up.

* `[Fintype J]`: `J` is finite
* `h`: an element of `J → S.Opt ⊕ T.Opt`
* `w`: an element of `J → ℝ`
* `S`, `T`: the two prospects
* `α`, `z`, `s`: the order, the exponent and the rate
* `J`: names of the plans, finitely many (implicit), `h`: the plans, `w`: their chances

The result is the equation; a plan of the one prospect counts 0 for the other. -/
theorem rowSum_choice (S T : Prospect) (α z s : ℝ) {J : Type} [Fintype J] (h : J → S.Opt ⊕ T.Opt)
    (w : J → ℝ) : rowSum α z (S.choice T).vol (fun j => (S.choice T).disc s (h j)) w
      = rowSum α z S.vol (fun j y => Sum.elim (fun a => S.disc s a y) (fun _ => 0) (h j)) w
        + rowSum α z T.vol (fun j y => Sum.elim (fun _ => 0) (fun b => T.disc s b y) (h j)) w := by
  have dS : ∀ (o : S.Opt ⊕ T.Opt) (y : S.Out), (S.choice T).disc s o (Sum.inl y)
      = Sum.elim (fun a => S.disc s a y) (fun _ => 0) o := fun o y => by
    cases o with
    | inl a => rfl
    | inr b => exact congrArg ENNReal.toReal ((meanDisc_eq_zero_iff s _).2 rfl)
  have dT : ∀ (o : S.Opt ⊕ T.Opt) (y : T.Out), (S.choice T).disc s o (Sum.inr y)
      = Sum.elim (fun _ => 0) (fun b => T.disc s b y) o := fun o y => by
    cases o with
    | inl a => exact congrArg ENNReal.toReal ((meanDisc_eq_zero_iff s _).2 rfl)
    | inr b => rfl
  refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) ?_ ?_)
  · exact Finset.sum_congr rfl fun y _ => congrArg (fun m => S.vol y ^ (1 - z) * m ^ z)
      (congrArg (meanOrder α w) (funext fun j => dS (h j) y))
  · exact Finset.sum_congr rfl fun y _ => congrArg (fun m => T.vol y ^ (1 - z) * m ^ z)
      (congrArg (meanOrder α w) (funext fun j => dT (h j) y))

/-- **over a choice between two prospects a power of the greatest sums adds up.**

* `S`, `T`: a prospect (implicit)
* `α`, `z`: a number (implicit)
* `s`: the rate (implicit)
* `hS`, `hT`, `hs`, `hz`: `S.Ok`; `T.Ok`; `0 ≤ s`; `0 < z`
* `hα`: `z < α`
* `S`, `T` (implicit), with `hS`, `hT`: their laws
* `α`, `z`, `s` (implicit), with `hs`: a rate that is not negative, `hz`: a positive exponent, `hα`:
  smaller than the order

The result is the equation. -/
theorem bestSum_choice (hS : S.Ok) (hT : T.Ok) (hs : 0 ≤ s) (hz : 0 < z) (hα : z < α) :
    (S.choice T).bestSum α z s ^ (α / (α - z))
      = S.bestSum α z s ^ (α / (α - z)) + T.bestSum α z s ^ (α / (α - z)) := by
  have h0 : 0 < α := hz.trans hα
  have hd : 0 < α - z := sub_pos.2 hα
  have hA := hS.bestSum_pos hs h0 hz.le
  have hB := hT.bestSum_pos hs h0 hz.le
  have he : α / (α - z) = 1 / (1 - z / α) := by
    field_simp
  obtain ⟨hle, heq⟩ := share_max (div_pos hz h0) ((div_lt_one h0).2 hα) he hA hB
  have s0 : 0 < α / (α - z) := div_pos h0 hd
  have hAs := Real.rpow_pos_of_pos hA (α / (α - z))
  have hBs := Real.rpow_pos_of_pos hB (α / (α - z))
  have hD := add_pos hAs hBs
  have key : (S.choice T).bestSum α z s = (S.bestSum α z s ^ (α / (α - z))
      + T.bestSum α z s ^ (α / (α - z))) ^ (1 / (α / (α - z))) := by
    apply le_antisymm
    · refine bestSum_le fun n (h : Fin n → S.Opt ⊕ T.Opt) w hw => ?_
      have : Nonempty (Fin n) := by
        by_contra hn
        rw [not_nonempty_iff] at hn
        exact zero_ne_one ((Finset.sum_of_isEmpty (f := w) Finset.univ).symm.trans hw.2)
      have uS : ∀ j, 0 ≤ Sum.elim (fun _ : S.Opt => w j) (fun _ : T.Opt => 0) (h j) := fun j => by
        cases h j; exacts [hw.1 j, le_rfl]
      have uT : ∀ j, 0 ≤ Sum.elim (fun _ : S.Opt => 0) (fun _ : T.Opt => w j) (h j) := fun j => by
        cases h j; exacts [le_rfl, hw.1 j]
      rw [rowSum_choice S T α z s h w]
      refine le_trans (add_le_add ?_ ?_)
        (hle (∑ j, Sum.elim (fun _ : S.Opt => w j) (fun _ : T.Opt => 0) (h j))
          (∑ j, Sum.elim (fun _ : S.Opt => 0) (fun _ : T.Opt => w j) (h j))
          (Finset.sum_nonneg fun j _ => uS j) (Finset.sum_nonneg fun j _ => uT j) ?_)
      · refine le_trans (rowSum_le_of h0 hz.le hS.vol (fun j y => ?_) hw.1 fun y =>
          Finset.sum_le_sum fun j _ => ?_) (hS.rowSum_weights_le hs h0 hz.le
            (fun j => Sum.elim id (fun _ => Classical.arbitrary S.Opt) (h j)) uS)
        · cases h j; exacts [S.disc_nonneg s _ y, le_rfl]
        · cases h j with
          | inl a => exact le_rfl
          | inr b =>
            show w j * (0 : ℝ) ^ α ≤ 0 * _
            rw [Real.zero_rpow h0.ne', mul_zero, zero_mul]
      · refine le_trans (rowSum_le_of h0 hz.le hT.vol (fun j y => ?_) hw.1 fun y =>
          Finset.sum_le_sum fun j _ => ?_) (hT.rowSum_weights_le hs h0 hz.le
            (fun j => Sum.elim (fun _ => Classical.arbitrary T.Opt) id (h j)) uT)
        · cases h j; exacts [le_rfl, T.disc_nonneg s _ y]
        · cases h j with
          | inl a =>
            show w j * (0 : ℝ) ^ α ≤ 0 * _
            rw [Real.zero_rpow h0.ne', mul_zero, zero_mul]
          | inr b => exact le_rfl
      · rw [← Finset.sum_add_distrib, ← hw.2]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases h j; exacts [add_zero _, zero_add _]
    · obtain ⟨l, hl⟩ : ∃ l, l = S.bestSum α z s ^ (α / (α - z)) / (S.bestSum α z s ^ (α / (α - z))
        + T.bestSum α z s ^ (α / (α - z))) := ⟨_, rfl⟩
      obtain ⟨m, hm⟩ : ∃ m, m = T.bestSum α z s ^ (α / (α - z)) / (S.bestSum α z s ^ (α / (α - z))
        + T.bestSum α z s ^ (α / (α - z))) := ⟨_, rfl⟩
      have l0 : 0 ≤ l := by rw [hl]; positivity
      have m0 : 0 ≤ m := by rw [hm]; positivity
      have h1 : l + m = 1 := by rw [hl, hm, ← add_div, div_self hD.ne']
      rw [← hl, ← hm] at heq
      rw [← heq, ← le_sub_iff_add_le]
      refine mul_bestSum_le (Real.rpow_nonneg l0 _) fun n h w hw => ?_
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
      refine mul_bestSum_le (Real.rpow_nonneg m0 _) fun k g u hu => ?_
      rw [le_sub_iff_add_le, add_comm]
      have hP : IsLaw (Sum.elim (fun i => l * w i) fun j => m * u j) :=
        ⟨fun x => by
          rcases x with i | j
          · exact mul_nonneg l0 (hw.1 i)
          · exact mul_nonneg m0 (hu.1 j), by
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hw.2, hu.2, mul_one, h1]⟩
      refine le_trans (le_of_eq ?_) ((hS.choice hT).rowSum_le hs h0 hz.le
        (Sum.elim (fun i => Sum.inl (h i)) fun j => Sum.inr (g j) : Fin n ⊕ Fin k → S.Opt ⊕ T.Opt)
        hP)
      rw [rowSum_choice, ← rowSum_weights (fun i y => S.disc_nonneg s (h i) y) hw.1 l0,
        ← rowSum_weights (fun i y => T.disc_nonneg s (g i) y) hu.1 m0]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun y _ => congrArg (fun m => S.vol y ^ (1 - z) * m ^ z)
          (congrArg (· ^ (1 / α)) ?_)
        refine Eq.symm ((Fintype.sum_sum_type _).trans ?_)
        refine (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)
        show m * u j * (0 : ℝ) ^ α = 0
        rw [Real.zero_rpow h0.ne', mul_zero]
      · refine Finset.sum_congr rfl fun y _ => congrArg (fun m => T.vol y ^ (1 - z) * m ^ z)
          (congrArg (· ^ (1 / α)) ?_)
        refine Eq.symm ((Fintype.sum_sum_type _).trans ?_)
        refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun j _ => ?_) rfl).trans (zero_add _)
        show l * w j * (0 : ℝ) ^ α = 0
        rw [Real.zero_rpow h0.ne', mul_zero]
  rw [key, ← Real.rpow_mul hD.le, one_div_mul_cancel s0.ne', Real.rpow_one]

end Prospect

end GoalFree

end SafeAgents

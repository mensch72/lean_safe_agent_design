import Trial.GoalFree.RegLots

/-!
# The regularised version: a menu imitated by draws (trial, for review)

First part of the upper bound of `RegAbove.lean`: a bound of the power of a situation from a measure
`g` on the outcomes that no plan exceeds (`RegForm.below_measure`).

1. **Imitation.** Draw `N` outcomes from a law `q`; this lot is seen. Each plan then names the first
   draw that it accepts, or tells that there is none (`exists_countedDraws`). In the mean over the
   lots the outcome `y` is offered `N q_y` times. So the volume of `y` can be shared among these
   offers, and the situation has at most the options that the offers have as sure outcomes
   (`RegForm.drawn_le`, with Jensen's inequality `sum_logb_le`).
2. **Choice of the numbers.** With `q = g / ∑ g` and `N` about `2 s ∑ g` all draws fail with a
   chance of at most `1 / (1 + s)` (`RegForm.below_measure`).

The imitation itself uses no mean after a seen lot, so it is proved for each metric of the form
`SureForm X b ρ` (`SureForm.exists_offers`, `SureForm.exists_offers_below`).

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {b ρ : ℝ}

/-- **Jensen's inequality for the logarithm.**

* `[Fintype C]`: `C` is finite
* `h0`, `h1`, `hx`: `∀ (c : C), 0 ≤ γ c`; `∑ c, γ c = 1`; `∀ (c : C), 0 < x c`
* `C`: the cases, finitely many (implicit)
* `γ`: their chances (implicit), with `h0`: not negative, `h1`: of sum 1
* `x`: the numbers (implicit), with `hx`: positive

The result is the inequality. -/
theorem sum_logb_le {C : Type} [Fintype C] {γ x : C → ℝ} (h0 : ∀ c, 0 ≤ γ c)
    (h1 : ∑ c, γ c = 1) (hx : ∀ c, 0 < x c) :
    ∑ c, γ c * Real.logb 2 (x c) ≤ Real.logb 2 (∑ c, γ c * x c) := by
  have j := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ) (w := γ) (p := x)
    (fun c _ => h0 c) h1 fun c _ => hx c
  simp only [smul_eq_mul] at j
  simp only [Real.logb, ← mul_div_assoc]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right j log_two_pos.le

/-! ### Draws, of which the first accepted one is named -/

/-- **a menu imitated by draws, with the number of the offers**: after `N` draws from the law `q`
each plan names the first one that it accepts, or tells that there is none.

* `[Fintype Ω]`: `Ω` is finite
* `hA`, `q0`, `q1`, `r0`: `A.Ok`; `∀ (y : Ω), 0 < q y`; `∑ y, q y = 1`; `0 ≤ α`
* `h`: `∀ (i : A.Opt) (y : Ω), α * A.law i y ≤ q y`
* `Ω`: the outcomes, finitely many (implicit)
* `A`: the menu (implicit), with `hA`: probability laws
* `q`: the law of the draws (implicit), with `q0`: nowhere 0, `q1`: of sum 1
* `α`: the chance that a draw is accepted (implicit), with `r0`: not negative, `h`: no plan makes an
  outcome more likely than `q_y / α`
* `N`: the number of the draws

The result: there are the lots `C` with their chances `γ`, the messages `B`, the chance `s i c b`
with which the plan `i` sends the message `b` after the lot `c`, and what lot and message stand for,
`g c b`: an outcome, or that no draw was accepted. The last two clauses give, for any number `F` of
what they stand for, the mean of its sum over the messages, and its mean under the plan `i`. -/
theorem exists_countedDraws {Ω : Type} [Fintype Ω] {A : Menu Ω} (hA : A.Ok) {q : Ω → ℝ}
    (q0 : ∀ y, 0 < q y) (q1 : ∑ y, q y = 1) {α : ℝ} (r0 : 0 ≤ α)
    (h : ∀ i y, α * A.law i y ≤ q y) (N : ℕ) :
    ∃ (C B : Type) (_ : Fintype C) (_ : Fintype B) (γ : C → ℝ) (s : A.Opt → C → B → ℝ)
      (g : C → B → Ω ⊕ Unit), (∀ c, 0 < γ c) ∧ ∑ c, γ c = 1 ∧ (∀ i c, IsLaw (s i c)) ∧
        (∀ F : Ω ⊕ Unit → ℝ, ∑ c, γ c * ∑ b, F (g c b)
          = N * ∑ y, q y * F (Sum.inl y) + F (Sum.inr ())) ∧
          ∀ i (F : Ω ⊕ Unit → ℝ), ∑ c, ∑ b, γ c * s i c b * F (g c b)
            = (1 - (1 - α) ^ N) * ∑ y, A.law i y * F (Sum.inl y)
              + (1 - α) ^ N * F (Sum.inr ()) := by
  induction N with
  | zero =>
    exact ⟨Unit, Unit, inferInstance, inferInstance, fun _ => 1, fun _ _ _ => 1,
      fun _ _ => Sum.inr (), fun _ => one_pos, by simp,
      fun _ _ => ⟨fun _ => zero_le_one, by simp⟩, fun F => by simp, fun i F => by simp⟩
  | succ N ih =>
    obtain ⟨C, B, _, _, γ, s, g, γ0, γ1, hs, cnt, law⟩ := ih
    obtain ⟨a, a0, a1, qa⟩ : ∃ a : A.Opt → Ω → ℝ, (∀ i y, 0 ≤ a i y) ∧ (∀ i y, a i y ≤ 1) ∧
        ∀ i y, q y * a i y = α * A.law i y :=
      ⟨fun i y => α * A.law i y / q y,
        fun i y => div_nonneg (mul_nonneg r0 ((hA i).1 y)) (q0 y).le,
        fun i y => (div_le_one (q0 y)).2 (h i y), fun i y => mul_div_cancel₀ _ (q0 y).ne'⟩
    refine ⟨Ω × C, Option B, inferInstance, inferInstance, fun z => q z.1 * γ z.2,
      fun i z b => b.elim (a i z.1) fun b => (1 - a i z.1) * s i z.2 b,
      fun z b => b.elim (Sum.inl z.1) (g z.2), fun z => mul_pos (q0 _) (γ0 _), ?_,
      fun i z => ⟨?_, ?_⟩, fun F => ?_, fun i F => ?_⟩
    · rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, γ1, mul_one, q1]
    · rintro (_ | b)
      · exact a0 i z.1
      · exact mul_nonneg (sub_nonneg.2 (a1 i z.1)) ((hs i z.2).1 b)
    · rw [Fintype.sum_option]
      show a i z.1 + ∑ b, (1 - a i z.1) * s i z.2 b = 1
      rw [← Finset.mul_sum, (hs i z.2).2]
      ring
    · obtain ⟨V, hV⟩ : ∃ V, (N : ℝ) * ∑ y, q y * F (Sum.inl y) + F (Sum.inr ()) = V := ⟨_, rfl⟩
      have inner : ∀ y c, q y * γ c * ∑ b : Option B, F (b.elim (Sum.inl y) (g c))
          = q y * F (Sum.inl y) * γ c + q y * (γ c * ∑ b, F (g c b)) := fun y c => by
        rw [Fintype.sum_option]
        show q y * γ c * (F (Sum.inl y) + ∑ b, F (g c b)) = _
        ring
      have outer : ∀ y, ∑ c, (q y * F (Sum.inl y) * γ c + q y * (γ c * ∑ b, F (g c b)))
          = q y * F (Sum.inl y) + q y * V := fun y => by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, γ1, (cnt F).trans hV,
          mul_one]
      refine (Fintype.sum_prod_type _).trans ?_
      refine (Finset.sum_congr rfl fun y _ =>
        (Finset.sum_congr rfl fun c _ => inner y c).trans (outer y)).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, q1, ← hV]
      push_cast
      ring
    · obtain ⟨V, hV⟩ : ∃ V, (1 - (1 - α) ^ N) * ∑ y, A.law i y * F (Sum.inl y)
        + (1 - α) ^ N * F (Sum.inr ()) = V := ⟨_, rfl⟩
      have inner : ∀ y c, ∑ b : Option B, q y * γ c
          * (b.elim (a i y) fun b => (1 - a i y) * s i c b) * F (b.elim (Sum.inl y) (g c))
            = q y * a i y * F (Sum.inl y) * γ c
              + q y * (1 - a i y) * ∑ b, γ c * s i c b * F (g c b) := fun y c => by
        rw [Fintype.sum_option, Finset.mul_sum]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun b _ => ?_)
        · show q y * γ c * a i y * F (Sum.inl y) = _
          ring
        · show q y * γ c * ((1 - a i y) * s i c b) * F (g c b) = _
          ring
      have outer : ∀ y, ∑ c, (q y * a i y * F (Sum.inl y) * γ c
          + q y * (1 - a i y) * ∑ b, γ c * s i c b * F (g c b))
            = α * (A.law i y * F (Sum.inl y)) + (q y - α * A.law i y) * V := fun y => by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, γ1, (law i F).trans hV]
        linear_combination (F (Sum.inl y) - V) * qa i y
      refine (Fintype.sum_prod_type _).trans ?_
      refine (Finset.sum_congr rfl fun y _ =>
        (Finset.sum_congr rfl fun c _ => inner y c).trans (outer y)).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, q1,
        ← Finset.mul_sum, (hA i).2, ← hV, pow_succ]
      ring

/-- **the offers that imitate a situation**, as a lot over the draws, which is seen. This uses no
mean after a seen lot.

* `h`, `hS`, `q0`, `q1`: `GoalFree.SureForm X b ρ`; `S.Ok`; `∀ (y : S.Out), 0 < q y`; `∑ y, q y = 1`
* `r0`, `r1`, `hα`, `hN`: `0 < α`; `α < 1`; `∀ (i : S.menu.Opt) (y : S.Out), α * S.menu.law i y ≤ q
  y`; `N ≠ 0`
* `hf`: `(1 - α) ^ N = f`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form
* `S`: the situation (implicit), with `hS`: its laws
* `q`: the law of the draws (implicit), with `q0`: nowhere 0, `q1`: of sum 1
* `α`: the chance that a draw is accepted (implicit), with `r0`, `r1`: strictly between 0 and 1,
  `hα`: no plan makes an outcome more likely than `q_y / α`
* `N`: the number of the draws (implicit), with `hN`: not 0
* `f`: the chance that all draws fail (implicit), with `hf`: its value

The result: there are the cases `C` of a lot with their chances `γ` and a situation `T c` for each.
Clause 4 gives the mean over the cases of the number of options that the outcomes of `T c` have
together. The last clause says that this lot has at least the power of the seen lot which yields `S`
with the chance `1 − f`, and else one sure outcome of volume `1 / f`. -/
theorem SureForm.exists_offers (h : SureForm X b ρ) {S : Situation} (hS : S.Ok) {q : S.Out → ℝ}
    (q0 : ∀ y, 0 < q y) (q1 : ∑ y, q y = 1) {α : ℝ} (r0 : 0 < α) (r1 : α < 1)
    (hα : ∀ i y, α * S.menu.law i y ≤ q y) {N : ℕ} (hN : N ≠ 0) {f : ℝ} (hf : (1 - α) ^ N = f) :
    ∃ (C : Type) (_ : Fintype C) (γ : C → ℝ) (T : C → Situation), (∀ c, 0 < γ c) ∧
      ∑ c, γ c = 1 ∧ (∀ c, (T c).Ok) ∧
      ∑ c, γ c * ∑ y, sureCount b ρ ((T c).vol y) ((T c).delay y) = 1 + (1 - f) ^ (-b)
        * ∑ y, (N * q y) ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y) ∧
      X (S.either (1 - f) (GoalFree.sure (1 / f) 0)) ≤ X (lot γ T) := by
  have p0 : 0 < f := hf ▸ pow_pos (sub_pos.2 r1) N
  have p1 : f < 1 := hf ▸ pow_lt_one₀ (sub_pos.2 r1).le (by linarith) hN
  have p2 : 0 < 1 - f := sub_pos.2 p1
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have m0 : ∀ y, 0 < N * q y := fun y => mul_pos N0 (q0 y)
  obtain ⟨C, B, _, _, γ, s, g, γ0, γ1, hs, cnt, law⟩ :=
    exists_countedDraws hS.menu q0 q1 r0.le hα N
  -- what is offered: a share of the volume of the outcome, or the volume 1 for the failure
  obtain ⟨a, ha, ha'⟩ : ∃ a : S.Out ⊕ Unit → ℝ,
      (∀ y, a (Sum.inl y) = (1 - f) * S.vol y / (N * q y)) ∧ a (Sum.inr ()) = 1 :=
    ⟨Sum.elim (fun y => (1 - f) * S.vol y / (N * q y)) fun _ => 1, fun _ => rfl, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : S.Out ⊕ Unit → ℝ, δ = Sum.elim S.delay fun _ => 0 := ⟨_, rfl⟩
  have a0 : ∀ w, 0 < a w := by
    rintro (y | _)
    · rw [ha]
      exact div_pos (mul_pos p2 (hS.vol y)) (m0 y)
    · rw [ha']
      exact one_pos
  have δ0 : ∀ w, 0 ≤ δ w := by
    rw [hδ]
    rintro (y | _)
    exacts [hS.delay y, le_rfl]
  have okT : ∀ c, (⟨B, ⟨S.menu.Opt, fun i => s i c⟩, fun b => a (g c b), fun b => δ (g c b)⟩ :
      Situation).Ok := fun c => ⟨fun i => hs i c, fun b => a0 _, fun b => δ0 _⟩
  have okL := ok_lot γ0 γ1 okT
  have e1 : ∀ y z : S.Out, mergeBy (Equiv.refl (S.Out ⊕ Unit)) (Sum.inl y) (Sum.inl z)
      = mergeBy (Equiv.refl S.Out) y z := fun y z => by by_cases hy : y = z <;> simp [mergeBy, hy]
  have e2 : ∀ z : S.Out, mergeBy (Equiv.refl (S.Out ⊕ Unit)) (Sum.inr ()) (Sum.inl z) = 0 :=
    fun z => by simp [mergeBy]
  have e3 : ∀ y : S.Out, mergeBy (Equiv.refl (S.Out ⊕ Unit)) (Sum.inl y) (Sum.inr ()) = 0 :=
    fun y => by simp [mergeBy]
  have e4 : mergeBy (Equiv.refl (S.Out ⊕ Unit)) (Sum.inr ()) (Sum.inr ()) = 1 := by simp [mergeBy]
  have vols : ∀ w, ∑ z : Σ _ : C, B, γ z.1 * a (g z.1 z.2)
      * mergeBy (fun z : Σ _ : C, B => g z.1 z.2) z w
        = N * ∑ y, q y * (a (Sum.inl y) * mergeBy (Equiv.refl (S.Out ⊕ Unit)) (Sum.inl y) w)
          + a (Sum.inr ()) * mergeBy (Equiv.refl (S.Out ⊕ Unit)) (Sum.inr ()) w := fun w => by
    refine Eq.trans ?_ (cnt fun v => a v * mergeBy (Equiv.refl (S.Out ⊕ Unit)) v w)
    refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun c _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
  have le1 := either_le h.shared okL hS (c := 1 - f) (a := 1 / f) (D := 0) p2 (by linarith)
    (one_div_pos.2 p0) le_rfl (fun z => g z.1 z.2) (fun z => by
      refine Eq.trans ?_ (vols (Sum.inl z)).symm
      simp only [e1, e2, mul_zero, add_zero, ← mul_assoc, sum_mergeBy]
      show _ = N * q z * a (Sum.inl z)
      rw [ha, mul_div_cancel₀ _ (m0 z).ne']) (by
      refine Eq.trans ?_ (vols (Sum.inr ())).symm
      simp only [e3, e4, mul_zero, Finset.sum_const_zero, zero_add, ha', mul_one]
      rw [sub_sub_cancel, mul_one_div_cancel p0.ne'])
    (fun z => by
      show δ (g z.1 z.2) ≤ _
      rw [hδ]) fun i => ⟨fun _ => i, fun z => by
      refine (Fintype.sum_sigma _).trans ?_
      refine (law i fun w => mergeBy (Equiv.refl (S.Out ⊕ Unit)) w (Sum.inl z)).trans ?_
      simp only [e1, e2, sum_mergeBy, mul_zero, add_zero, hf]
      rfl⟩
  refine ⟨C, inferInstance, γ, _, γ0, γ1, okT, ?_, le1⟩
  refine (cnt fun w => sureCount b ρ (a w) (δ w)).trans ?_
  have u : sureCount b ρ (a (Sum.inr ())) (δ (Sum.inr ())) = 1 := by
    rw [ha', hδ]
    show sureCount b ρ 1 0 = 1
    rw [sureCount, Real.one_rpow, mul_zero, neg_zero, Real.rpow_zero, one_mul]
  rw [u, add_comm, Finset.mul_sum, Finset.mul_sum]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_)
  rw [← mul_assoc, ha, hδ]
  show N * q y * sureCount b ρ ((1 - f) * S.vol y / (N * q y)) (S.delay y) = _
  rw [sureCount_div (mul_pos p2 (hS.vol y)) (m0 y), sureCount_smul (hS.vol y) p2]
  ring

/-- **a seen lot has at most the options of the outcomes in the mean over its cases**, for a metric
on the list.

* `[Fintype C]`: `C` is finite
* `h`, `g0`, `g1`, `hT`: `GoalFree.RegForm X b ρ`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C),
  (T c).Ok`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `C`: the cases, finitely many (implicit)
* `γ`: their chances (implicit), with `g0`: positive, `g1`: of sum 1
* `T`: the situation of each case (implicit), with `hT`: their laws

The result is the inequality. -/
theorem RegForm.lot_le (h : RegForm X b ρ) {C : Type} [Fintype C] {γ : C → ℝ}
    {T : C → Situation} (g0 : ∀ c, 0 < γ c) (g1 : ∑ c, γ c = 1) (hT : ∀ c, (T c).Ok) :
    X (lot γ T) ≤ Real.logb 2 (∑ c, γ c * ∑ y, sureCount b ρ ((T c).vol y) ((T c).delay y)) := by
  rw [h.onList.seenLotBits C γ _ g0 g1 hT]
  refine (Finset.sum_le_sum fun c _ =>
    mul_le_mul_of_nonneg_left (h.le_logb (hT c)) (g0 c).le).trans ?_
  refine sum_logb_le (fun c => (g0 c).le) g1 fun c => ?_
  have := nonempty_out (hT c).menu
  exact Finset.sum_pos (fun y _ => sureCount_pos ((hT c).vol y) _) Finset.univ_nonempty

/-- **a situation that can be imitated by draws has at most the options of the offers.**

* `h`, `hS`, `q0`, `q1`: `GoalFree.RegForm X b ρ`; `S.Ok`; `∀ (y : S.Out), 0 < q y`; `∑ y, q y = 1`
* `r0`, `r1`, `hα`, `hN`: `0 < α`; `α < 1`; `∀ (i : S.menu.Opt) (y : S.Out), α * S.menu.law i y ≤ q
  y`; `N ≠ 0`
* `hf`: `(1 - α) ^ N = f`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `S`: the situation (implicit), with `hS`: its laws
* `q`: the law of the draws (implicit), with `q0`: nowhere 0, `q1`: of sum 1
* `α`: the chance that a draw is accepted (implicit), with `r0`, `r1`: strictly between 0 and 1,
  `hα`: no plan makes an outcome more likely than `q_y / α`
* `N`: the number of the draws (implicit), with `hN`: not 0
* `f`: the chance that all draws fail (implicit), with `hf`: its value

The result is the inequality; the second summand belongs to the failure. -/
theorem RegForm.drawn_le (h : RegForm X b ρ) {S : Situation} (hS : S.Ok) {q : S.Out → ℝ}
    (q0 : ∀ y, 0 < q y) (q1 : ∑ y, q y = 1) {α : ℝ} (r0 : 0 < α) (r1 : α < 1)
    (hα : ∀ i y, α * S.menu.law i y ≤ q y) {N : ℕ} (hN : N ≠ 0) {f : ℝ} (hf : (1 - α) ^ N = f) :
    (1 - f) * X S + f * X (GoalFree.sure (1 / f) 0) ≤ Real.logb 2 (1 + (1 - f) ^ (-b)
      * ∑ y, (N * q y) ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y)) := by
  have p0 : 0 < f := hf ▸ pow_pos (sub_pos.2 r1) N
  have p1 : f < 1 := hf ▸ pow_lt_one₀ (sub_pos.2 r1).le (by linarith) hN
  obtain ⟨C, _, γ, T, g0, g1, hT, e, le⟩ := h.sureForm.exists_offers hS q0 q1 r0 r1 hα hN hf
  rw [either_eq h.onList hS (ok_sure (one_div_pos.2 p0) le_rfl) (sub_pos.2 p1) (by linarith),
    sub_sub_cancel] at le
  exact e ▸ le.trans (h.lot_le g0 g1 hT)

/-! ### A bound from a measure -/

/-- **a situation whose plans all stay below a measure `g`**: the offers that imitate it. This uses
no mean after a seen lot.

* `h`, `hS`, `g0`, `hg`: `GoalFree.SureForm X b ρ`; `S.Ok`; `∀ (y : S.Out), 0 < g y`; `∀ (i :
  S.menu.Opt) (y : S.Out), S.menu.law i y ≤ g y`
* `hs`: `1 ≤ s`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form
* `S`: the situation (implicit), with `hS`: its laws
* `g`: the measure (implicit), with `g0`: nowhere 0, `hg`: no plan makes an outcome more likely
* `s`: a number (implicit), with `hs`: at least 1; the larger it is, the less often the imitation
  fails

The result is a chance `f ≤ 1 / (1 + s)`, that of the failure, with a lot over the cases `C` with
the chances `γ` between situations `T c`, as in `SureForm.exists_offers`. -/
theorem SureForm.exists_offers_below (h : SureForm X b ρ) {S : Situation} (hS : S.Ok)
    {g : S.Out → ℝ} (g0 : ∀ y, 0 < g y) (hg : ∀ i y, S.menu.law i y ≤ g y) {s : ℕ} (hs : 1 ≤ s) :
    ∃ f : ℝ, 0 < f ∧ f * (1 + s) ≤ 1 ∧ ∃ (C : Type) (_ : Fintype C) (γ : C → ℝ)
      (T : C → Situation), (∀ c, 0 < γ c) ∧ ∑ c, γ c = 1 ∧ (∀ c, (T c).Ok) ∧
      ∑ c, γ c * ∑ y, sureCount b ρ ((T c).vol y) ((T c).delay y) ≤ 1 + 2 ^ b
        * ∑ y, ((2 * s + 1) * g y) ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y) ∧
      X (S.either (1 - f) (GoalFree.sure (1 / f) 0)) ≤ X (lot γ T) := by
  obtain ⟨R, hR⟩ : ∃ R, ∑ y, g y = R := ⟨_, rfl⟩
  obtain ⟨i₀⟩ := S.menu.ne
  have R1 : 1 ≤ R := by
    rw [← hR, ← (hS.menu i₀).2]
    exact Finset.sum_le_sum fun y _ => hg i₀ y
  have R0 : 0 < R := one_pos.trans_le R1
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ⌈2 * R * s⌉₊ = N := ⟨_, rfl⟩
  have N1 : 2 * R * s ≤ N := hN ▸ Nat.le_ceil _
  have N2 : (N : ℝ) ≤ 2 * R * s + 1 := hN ▸ (Nat.ceil_lt_add_one (by positivity)).le
  have N0 : N ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at N1
    nlinarith
  have q0 : ∀ y, 0 < g y / R := fun y => div_pos (g0 y) R0
  have q1 : ∑ y, g y / R = 1 := by rw [← Finset.sum_div, hR, div_self R0.ne']
  obtain ⟨α, hα⟩ : ∃ α, 1 / (2 * R) = α := ⟨_, rfl⟩
  have α0 : 0 < α := hα ▸ by positivity
  have αR : α * (2 * R) = 1 := by rw [← hα, one_div_mul_cancel (by positivity)]
  have α1 : α < 1 := by nlinarith
  have αq : ∀ i y, α * S.menu.law i y ≤ g y / R := fun i y => by
    rw [le_div_iff₀ R0]
    have := hg i y
    have := (hS.menu i).1 y
    nlinarith
  have αN : (s : ℝ) ≤ N * α := by nlinarith
  obtain ⟨f, hf⟩ : ∃ f, (1 - α) ^ N = f := ⟨_, rfl⟩
  have f0 : 0 < f := hf ▸ pow_pos (sub_pos.2 α1) N
  have fs : f * (1 + s) ≤ 1 := by
    have l : 1 + (N : ℝ) * α ≤ (1 + α) ^ N := one_add_mul_le_pow (by linarith) N
    have c : ((1 - α) * (1 + α)) ^ N ≤ 1 :=
      pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
    rw [mul_pow, hf] at c
    exact (mul_le_mul_of_nonneg_left (by linarith) f0.le).trans c
  have f1 : f ≤ 1 / 2 := by nlinarith
  have f2 : 0 < 1 - f := by linarith
  have cp : ∀ y, 0 < sureCount b ρ (S.vol y) (S.delay y) := fun y => sureCount_pos (hS.vol y) _
  have k0 : ∀ y, 0 ≤ (N : ℝ) * (g y / R) := fun y => mul_nonneg N.cast_nonneg (q0 y).le
  have t0 : 0 ≤ ∑ y, (N * (g y / R)) ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y) :=
    Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (k0 y) _) (cp y).le
  obtain ⟨C, _, γ, T, γ0, γ1, hT, e, le⟩ := h.exists_offers hS q0 q1 α0 α1 αq N0 hf
  refine ⟨f, f0, fs, C, inferInstance, γ, T, γ0, γ1, hT, e.trans_le ?_, le⟩
  refine add_le_add_right (mul_le_mul ?_ (Finset.sum_le_sum fun y _ => ?_) t0
    (Real.rpow_nonneg two_pos.le _)) 1
  · have l := Real.rpow_le_rpow_of_nonpos (one_half_pos (α := ℝ)) (by linarith : 1 / 2 ≤ 1 - f)
      (neg_nonpos.2 h.vol)
    rwa [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv] at l
  · refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (k0 y) ?_ (by linarith [h.vol]))
      (cp y).le
    rw [← mul_div_assoc, div_le_iff₀ R0]
    nlinarith [mul_le_mul_of_nonneg_right N2 (g0 y).le,
      mul_le_mul_of_nonneg_right R1 (g0 y).le]

/-- **a situation whose plans all stay below a measure `g`**: a bound of its power.

* `h`, `hS`, `g0`, `hg`: `GoalFree.RegForm X b ρ`; `S.Ok`; `∀ (y : S.Out), 0 < g y`; `∀ (i :
  S.menu.Opt) (y : S.Out), S.menu.law i y ≤ g y`
* `hs`: `1 ≤ s`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `S`: the situation (implicit), with `hS`: its laws
* `g`: the measure (implicit), with `g0`: nowhere 0, `hg`: no plan makes an outcome more likely
* `s`: a number (implicit), with `hs`: at least 1; the larger it is, the less often the imitation
  fails

The result is a chance `f ≤ 1 / (1 + s)`, that of the failure, with the inequality. -/
theorem RegForm.below_measure (h : RegForm X b ρ) {S : Situation} (hS : S.Ok) {g : S.Out → ℝ}
    (g0 : ∀ y, 0 < g y) (hg : ∀ i y, S.menu.law i y ≤ g y) {s : ℕ} (hs : 1 ≤ s) :
    ∃ f : ℝ, 0 < f ∧ f * (1 + s) ≤ 1 ∧ (1 - f) * X S ≤ b / Real.log 2 + Real.logb 2 (1 + 2 ^ b
      * ∑ y, ((2 * s + 1) * g y) ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y)) := by
  obtain ⟨f, f0, fs, C, _, γ, T, γ0, γ1, hT, e, le⟩ := h.sureForm.exists_offers_below hS g0 hg hs
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have f1 : f < 1 := by nlinarith
  refine ⟨f, f0, fs, ?_⟩
  have u : -(b / Real.log 2) ≤ f * X (GoalFree.sure (1 / f) 0) := by
    have l := Real.log_le_sub_one_of_pos (one_div_pos.2 f0)
    have l' : f * Real.log (1 / f) ≤ 1 := by
      refine (mul_le_mul_of_nonneg_left l f0.le).trans ?_
      rw [mul_sub, mul_one_div_cancel f0.ne']
      linarith
    rw [h.sure (one_div_pos.2 f0) le_rfl, Real.logb, mul_zero, sub_zero,
      show f * -(b * (Real.log (1 / f) / Real.log 2))
        = -(b * (f * Real.log (1 / f)) / Real.log 2) by ring]
    exact neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right h.vol l') log_two_pos.le)
  rw [either_eq h.onList hS (ok_sure (one_div_pos.2 f0) le_rfl) (sub_pos.2 f1) (by linarith),
    sub_sub_cancel] at le
  have p : 0 < ∑ c, γ c * ∑ y, sureCount b ρ ((T c).vol y) ((T c).delay y) := by
    have : Nonempty C := by
      by_contra hC
      rw [not_nonempty_iff] at hC
      simp at γ1
    refine Finset.sum_pos (fun c _ => mul_pos (γ0 c) ?_) Finset.univ_nonempty
    have := nonempty_out (hT c).menu
    exact Finset.sum_pos (fun y _ => sureCount_pos ((hT c).vol y) _) Finset.univ_nonempty
  have m := (h.lot_le γ0 γ1 hT).trans (Real.logb_le_logb_of_le one_lt_two p e)
  linarith

end GoalFree

end SafeAgents

import Trial.GoalFree.VersionsBetterOnePlan

/-!
# The better of two situations: candidates that are drawn at random

A metric takes a seen lot as the mean, in bits, and the better one of two separate situations. How
much can a situation be worth if no plan gives an outcome a much greater chance than some measure
`g`? The idea: some candidates are drawn at random, for all to see, and the person takes one of
them. This brings about the law of every plan, up to a small chance of failure. Since only the best
candidate counts, their number costs nothing.

* `SureValues.trimmed_le`: The rare outcomes of each plan may be cut off.
* `SureValues.drawn_le`: A situation is worth at most the best candidate, up to the failures.
* `SureValues.below_measure`: So it is worth at most what the greatest ratio of `g` to the volumes
  allows, up to a fixed number of bits.

The steps are those for `regKlyubin` in `SafeAgents/GoalFree/RegDraws.lean` and
`SafeAgents/GoalFree/RegAbove.lean`, where the number of candidates counts, too.
-/

namespace SafeAgents.GoalFree

open Pool

variable {X : Situation → ℝ} {b ρ : ℝ}

/-- **the rare outcomes of each plan may be cut off.**

* `X`, `b`, `ρ`: the metric and its numbers (implicit)
* `h`: `SureValues` holds for them
* `S`: the situation (implicit)
* `hS`: its laws hold
* `g`: a measure (implicit)
* `g0`: it is not negative
* `ε`: a small number (implicit)
* `e0`, `e1`: it is positive and at most 1/2
* `hr`: under each plan, the outcomes whose chance exceeds `g` have the chance `ε` at most
* `c`: a bound (implicit)
* `hc`: all menus on these outcomes are worth between `-c` and `c`

The result is a menu below `2 g` that is worth nearly as much. -/
theorem SureValues.trimmed_le (h : SureValues X b ρ) {S : Situation} (hS : S.Ok) {g : S.Out → ℝ}
    (g0 : ∀ y, 0 ≤ g y) {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1 / 2)
    (hr : ∀ i, ∑ y, (if g y < S.menu.law i y then S.menu.law i y else 0) ≤ ε) {c : ℝ}
    (hc : ∀ M : Menu S.Out, M.Ok → |X (S.withMenu M)| ≤ c) :
    ∃ A : Menu S.Out, A.Ok ∧ (∀ i y, A.law i y ≤ 2 * g y) ∧
      X S ≤ X (S.withMenu A) + 2 * ε * c := by
  have hM := hS.menu
  obtain ⟨P, hP⟩ : ∃ P : S.menu.Opt → S.Out → ℝ, ∀ i y,
      P i y = if g y < S.menu.law i y then 0 else S.menu.law i y := ⟨_, fun _ _ => rfl⟩
  have P0 : ∀ i y, 0 ≤ P i y := fun i y => by
    rw [hP]
    split_ifs
    exacts [le_rfl, (hM i).1 y]
  have P1 : ∀ i y, P i y ≤ S.menu.law i y := fun i y => by
    rw [hP]
    split_ifs
    exacts [(hM i).1 y, le_rfl]
  have P2 : ∀ i y, P i y ≤ g y := fun i y => by
    rw [hP]
    split_ifs with hy
    exacts [g0 y, not_lt.1 hy]
  have G : ∀ i, 1 - ε ≤ ∑ y, P i y := fun i => by
    have e : ∑ y, P i y + ∑ y, (if g y < S.menu.law i y then S.menu.law i y else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← (hM i).2]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hP]
      split_ifs
      exacts [zero_add _, add_zero _]
    linarith [hr i]
  have G0 : ∀ i, 0 < ∑ y, P i y := fun i => lt_of_lt_of_le (by linarith) (G i)
  have hA : (⟨S.menu.Opt, fun i y => P i y / ∑ y, P i y⟩ : Menu S.Out).Ok :=
    fun (i : S.menu.Opt) => ⟨fun y => div_nonneg (P0 i y) (G0 i).le, by
      show ∑ y, P i y / ∑ y, P i y = 1
      rw [← Finset.sum_div, div_self (G0 i).ne']⟩
  have A1 : ∀ i y, (1 - ε) * (P i y / ∑ y, P i y) ≤ S.menu.law i y := fun i y => by
    refine le_trans ?_ (P1 i y)
    rw [mul_div_assoc', div_le_iff₀ (G0 i), mul_comm]
    exact mul_le_mul_of_nonneg_left (G i) (P0 i y)
  have hB : (⟨S.menu.Opt, fun i y => (S.menu.law i y - (1 - ε) * (P i y / ∑ y, P i y)) / ε⟩ :
      Menu S.Out).Ok :=
    fun (i : S.menu.Opt) => ⟨fun y => div_nonneg (sub_nonneg.2 (A1 i y)) e0.le, by
      show ∑ y, (S.menu.law i y - (1 - ε) * (P i y / ∑ y, P i y)) / ε = 1
      have s : ∑ y, P i y / ∑ y, P i y = 1 := (hA i).2
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, (hM i).2, s, mul_one,
        sub_sub_cancel, div_self e0.ne']⟩
  refine ⟨_, hA, fun (i : S.menu.Opt) y => ?_, ?_⟩
  · show P i y / ∑ y, P i y ≤ 2 * g y
    rw [div_le_iff₀ (G0 i)]
    nlinarith [P2 i y, G i, g0 y]
  · have c0 : 0 < 1 - ε := by linarith
    have c1 : 1 - ε < 1 := by linarith
    have okA := hS.withMenu hA
    have okB := hS.withMenu hB
    have two : ∀ (x x' : S.Out → ℝ) z, ∑ y : S.Out ⊕ S.Out, Sum.elim x x' y
        * mergeBy (Sum.elim id id) y z = x z + x' z := fun x x' z =>
      (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·)
        (sum_mergeBy (Equiv.refl S.Out) x z) (sum_mergeBy (Equiv.refl S.Out) x' z))
    have le1 := le_of_merge h.shared (ok_either okA okB c0 c1) hS (Sum.elim id id)
      (fun z => Eq.symm ((two _ _ z).trans (by
        show (1 - ε) * S.vol z + (1 - (1 - ε)) * S.vol z = S.vol z
        ring))) (by rintro (y | y) <;> exact le_rfl) fun (i : S.menu.Opt) => ⟨(i, i), fun z =>
        Eq.symm ((two _ _ z).trans (by
          show (1 - ε) * (P i z / ∑ y, P i y) + (1 - (1 - ε))
            * ((S.menu.law i z - (1 - ε) * (P i z / ∑ y, P i y)) / ε) = S.menu.law i z
          rw [sub_sub_cancel, mul_div_cancel₀ _ e0.ne']
          ring))⟩
    rw [h.either_eq okA okB c0 c1, sub_sub_cancel] at le1
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 (hc _ hA)).1 e0.le,
      mul_le_mul_of_nonneg_left (abs_le.1 (hc _ hB)).2 e0.le]

/-- **a situation is worth at most the best of the candidates that may be drawn**, up to the
failures.

* `X`, `b`, `ρ`: the metric and its numbers (implicit)
* `h`: `SureValues` holds for them
* `hb`: the better of two situations counts
* `S`: the situation (implicit)
* `hS`: its laws hold
* `q`: the law of the draws (implicit)
* `q0`, `q1`: they are positive and add up to 1
* `α`: how often a candidate is taken, at least (implicit)
* `r0`, `r1`: it lies strictly between 0 and 1
* `hα`: `α` times each law is at most `q`
* `N`: the number of draws (implicit)
* `hN`: it is not 0
* `f`: the chance that no candidate is taken (implicit)
* `hf`: the formula of `f`
* `m`: a number (implicit)
* `m0`: it is not negative
* `hm`: each candidate, with the volume that is left for it, is worth at most `m`

The result is the bound for the mean of the situation and of the failure. -/
theorem SureValues.drawn_le (h : SureValues X b ρ) (hb : AxiomBetterOne X) {S : Situation}
    (hS : S.Ok) {q : S.Out → ℝ} (q0 : ∀ y, 0 < q y) (q1 : ∑ y, q y = 1) {α : ℝ} (r0 : 0 < α)
    (r1 : α < 1) (hα : ∀ i y, α * S.menu.law i y ≤ q y) {N : ℕ} (hN : N ≠ 0) {f : ℝ}
    (hf : (1 - α) ^ N = f) {m : ℝ} (m0 : 0 ≤ m)
    (hm : ∀ y, X (GoalFree.sure ((1 - f) * S.vol y / (N * q y)) (S.delay y)) ≤ m) :
    (1 - f) * X S + f * X (GoalFree.sure (1 / f) 0) ≤ m := by
  have p0 : 0 < f := hf ▸ pow_pos (sub_pos.2 r1) N
  have p1 : f < 1 := hf ▸ pow_lt_one₀ (sub_pos.2 r1).le (by linarith) hN
  have p2 : 0 < 1 - f := sub_pos.2 p1
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  have n0 : ∀ y, 0 < N * q y := fun y => mul_pos N0 (q0 y)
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
      exact div_pos (mul_pos p2 (hS.vol y)) (n0 y)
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
      rw [ha, mul_div_cancel₀ _ (n0 z).ne']) (by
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
  rw [h.either_eq hS (ok_sure (one_div_pos.2 p0) le_rfl) p2 (by linarith), sub_sub_cancel,
    h.bits C γ _ γ0 γ1 okT] at le1
  refine le1.trans ?_
  have best : ∀ w, X (GoalFree.sure (a w) (δ w)) ≤ m := by
    rintro (y | _)
    · rw [ha, hδ]
      exact hm y
    · rw [ha', hδ]
      exact (sureWorld_of h.shared).le.trans m0
  calc _ ≤ ∑ c, γ c * m := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (le_of_outcomes h.shared hb (okT c) fun b => best (g c b)) (γ0 c).le
    _ = m := by rw [← Finset.sum_mul, γ1, one_mul]

/-- **a situation whose laws lie below a measure.**

* `X`, `b`, `ρ`: the metric and its numbers (implicit)
* `h`: `SureValues` holds for them
* `hb`: the better of two situations counts
* `S`: the situation (implicit)
* `hS`: its laws hold
* `g`: the measure (implicit)
* `g0`: it is positive
* `hg`: no plan gives an outcome more than `2 g`
* `m`: a number (implicit)
* `m0`: it is not negative
* `hm`: `b log₂ (g / v) - ρ d` is at most `m` for each outcome
* `s`: how rarely the imitation fails (implicit)
* `hs`: it is at least 1

The result is a chance `f` of failure, at most `1 / (1 + s)`, and the bound for the rest. -/
theorem SureValues.below_measure (h : SureValues X b ρ) (hb : AxiomBetterOne X) {S : Situation}
    (hS : S.Ok) {g : S.Out → ℝ} (g0 : ∀ y, 0 < g y) (hg : ∀ i y, S.menu.law i y ≤ 2 * g y) {m : ℝ}
    (m0 : 0 ≤ m) (hm : ∀ y, b * Real.logb 2 (g y / S.vol y) - ρ * S.delay y ≤ m) {s : ℕ}
    (hs : 1 ≤ s) : ∃ f : ℝ, 0 < f ∧ f * (1 + s) ≤ 1 ∧
      (1 - f) * X S ≤ b / Real.log 2 + (b * Real.logb 2 (4 * (2 * s + 1)) + m) := by
  obtain ⟨R, hR⟩ : ∃ R, ∑ y, 2 * g y = R := ⟨_, rfl⟩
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
  have N3 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero N0)
  have q0 : ∀ y, 0 < 2 * g y / R := fun y => div_pos (mul_pos two_pos (g0 y)) R0
  have q1 : ∑ y, 2 * g y / R = 1 := by rw [← Finset.sum_div, hR, div_self R0.ne']
  obtain ⟨α, hα⟩ : ∃ α, 1 / (2 * R) = α := ⟨_, rfl⟩
  have α0 : 0 < α := hα ▸ by positivity
  have αR : α * (2 * R) = 1 := by rw [← hα, one_div_mul_cancel (by positivity)]
  have α1 : α < 1 := by nlinarith
  have αq : ∀ i y, α * S.menu.law i y ≤ 2 * g y / R := fun i y => by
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
  have k1 : (1 : ℝ) ≤ 4 * (2 * s + 1) := by linarith
  have l0 : 0 ≤ b * Real.logb 2 (4 * (2 * s + 1)) :=
    mul_nonneg h.vol (Real.logb_nonneg one_lt_two k1)
  have le1 := h.drawn_le hb hS q0 q1 α0 α1 αq N0 hf (add_nonneg l0 m0) fun y => by
    have v0 := hS.vol y
    have w0 : 0 < (1 - f) * S.vol y / (N * (2 * g y / R)) :=
      div_pos (mul_pos f2 v0) (mul_pos N3 (q0 y))
    have w1 : S.vol y / g y ≤ 4 * (2 * s + 1) * ((1 - f) * S.vol y / (N * (2 * g y / R))) := by
      have e : 4 * (2 * s + 1) * ((1 - f) * S.vol y / (N * (2 * g y / R)))
          = S.vol y / g y * (2 * (1 - f) * ((2 * s + 1) * R) / N) := by
        have := (g0 y).ne'
        field_simp
        ring
      rw [e]
      refine le_mul_of_one_le_right (div_pos v0 (g0 y)).le ((one_le_div N3).2 ?_)
      have : (N : ℝ) ≤ (2 * s + 1) * R := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 2 * f)
        (by positivity : (0 : ℝ) ≤ (2 * s + 1) * R)]
    have l1 := Real.logb_le_logb_of_le one_lt_two (div_pos v0 (g0 y)) w1
    rw [Real.logb_mul (by positivity) w0.ne'] at l1
    have l2 : Real.logb 2 (g y / S.vol y) = -Real.logb 2 (S.vol y / g y) := by
      rw [← Real.logb_inv, inv_div]
    have l3 := hm y
    rw [l2] at l3
    rw [h.sure w0 (hS.delay y)]
    have := mul_le_mul_of_nonneg_left l1 h.vol
    linarith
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
  linarith

end SafeAgents.GoalFree

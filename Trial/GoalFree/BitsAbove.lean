import Trial.GoalFree.BitsChoice
import Trial.GoalFree.BitsRatio

/-!
# Power without goals, in bits: at most Klyubin's empowerment (trial, for review)

First half of the main theorem of `Bits.lean`: a metric that meets the axioms `BitsAxioms` is at
most `klyubin` (`le_klyubin`). In terms of information theory this is the converse of Shannon's
coding theorem, by simulation: few messages suffice to imitate the menu.

1. **Draws.** Let every plan of a menu `A` make each outcome `y` at most `2^k q_y` likely, with one
   law `q`. A seen lot draws `N` outcomes from `q`. Then the human names one of them or none: a
   choice among `N + 1` messages. The plan `a` accepts a drawn `y` with the chance
   `A_a(y) / (2^k q_y)` and names the first accepted one. Its law, if there is one, is `A_a`
   (`exists_draws`), and with `N = 2^k (2^s − 1)` there is none with a chance of at most `2^(−s)`
   (`all_fail_le`). So `A` has at most the power `(k + s) / (1 − 2^(−s))` (`below_law`).
2. **Cut.** If every plan exceeds `2^k q` only with a chance of at most `ε`, the menu is a lot
   whose result is forgotten: with the chance `1 − ε` a menu as in step 1, with `k + 1` for `k`,
   and else some menu, whose power is at most that of a free choice among all outcomes (`cut_le`).
   Both steps together are `above_once`.
3. **Many copies.** For the situation `n` times the ratio to a suitable law exceeds `2^(n (E + τ))`
   with a chance that tends to 0 (`copies_reference`), where `E` is Klyubin's empowerment. Divide by
   `n`, and let `n → ∞`, `s → ∞`, `τ → 0`.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {Ω : Type} [Fintype Ω]

/-! ### Draws, of which the first accepted one is named -/

/-- **a menu imitated by draws**: after `N` draws from the law `q` each plan names the first one
that it accepts, or tells that there is none.

* `[Fintype Ω]`: `Ω` is finite
* `hA`, `q0`, `q1`, `r0`: `A.Ok`; `∀ (y : Ω), 0 < q y`; `∑ y, q y = 1`; `0 ≤ ρ`
* `h`: `∀ (i : A.Opt) (y : Ω), ρ * A.law i y ≤ q y`
* `Ω`: the outcomes, finitely many (implicit)
* `A`: the menu (implicit), with `hA`: probability laws
* `q`: the law of the draws (implicit), with `q0`: nowhere 0, `q1`: of sum 1
* `ρ`: the chance that a draw is accepted (implicit), with `r0`: not negative, `h`: no plan makes an
  outcome more likely than `q_y / ρ`
* `N`: the number of the draws

The result: there are the lots `C` with their chances `γ`, the messages `B`, of which there are
`N + 1`, the chance `s i c b` with which the plan `i` sends the message `b` after the lot `c`, and
what lot and message stand for, `g c b`: an outcome, or that no draw was accepted. The last clause
gives the mean of any number `F` of what they stand for: this is `A_i` with the chance
`1 − (1 − ρ)^N`, and else "none". -/
theorem exists_draws {A : Menu Ω} (hA : A.Ok) {q : Ω → ℝ} (q0 : ∀ y, 0 < q y)
    (q1 : ∑ y, q y = 1) {ρ : ℝ} (r0 : 0 ≤ ρ) (h : ∀ i y, ρ * A.law i y ≤ q y) (N : ℕ) :
    ∃ (C B : Type) (_ : Fintype C) (_ : Fintype B) (γ : C → ℝ) (s : A.Opt → C → B → ℝ)
      (g : C → B → Ω ⊕ Unit), Fintype.card B = N + 1 ∧ (∀ c, 0 < γ c) ∧ ∑ c, γ c = 1 ∧
        (∀ i c, IsLaw (s i c)) ∧ (∃ c b, g c b = Sum.inr ()) ∧
          (N ≠ 0 → ∀ y, ∃ c b, g c b = Sum.inl y) ∧
            ∀ i (F : Ω ⊕ Unit → ℝ), ∑ c, ∑ b, γ c * s i c b * F (g c b)
              = (1 - (1 - ρ) ^ N) * ∑ y, A.law i y * F (Sum.inl y)
                + (1 - ρ) ^ N * F (Sum.inr ()) := by
  induction N with
  | zero =>
    exact ⟨Unit, Unit, inferInstance, inferInstance, fun _ => 1, fun _ _ _ => 1,
      fun _ _ => Sum.inr (), by simp, fun _ => one_pos, by simp,
      fun _ _ => ⟨fun _ => zero_le_one, by simp⟩, ⟨(), (), rfl⟩, fun h => absurd rfl h,
      fun i F => by simp⟩
  | succ N ih =>
    obtain ⟨C, B, _, _, γ, s, g, cB, γ0, γ1, hs, ⟨c₀, b₀, hn⟩, -, law⟩ := ih
    obtain ⟨a, a0, a1, qa⟩ : ∃ a : A.Opt → Ω → ℝ, (∀ i y, 0 ≤ a i y) ∧ (∀ i y, a i y ≤ 1) ∧
        ∀ i y, q y * a i y = ρ * A.law i y :=
      ⟨fun i y => ρ * A.law i y / q y,
        fun i y => div_nonneg (mul_nonneg r0 ((hA i).1 y)) (q0 y).le,
        fun i y => (div_le_one (q0 y)).2 (h i y), fun i y => mul_div_cancel₀ _ (q0 y).ne'⟩
    obtain ⟨y₀⟩ := nonempty_out hA
    refine ⟨Ω × C, Option B, inferInstance, inferInstance, fun z => q z.1 * γ z.2,
      fun i z b => b.elim (a i z.1) fun b => (1 - a i z.1) * s i z.2 b,
      fun z b => b.elim (Sum.inl z.1) (g z.2), ?_, fun z => mul_pos (q0 _) (γ0 _), ?_,
      fun i z => ⟨?_, ?_⟩, ⟨(y₀, c₀), some b₀, hn⟩, fun _ y => ⟨(y, c₀), none, rfl⟩, fun i F => ?_⟩
    · rw [Fintype.card_option, cB]
    · rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, γ1, mul_one, q1]
    · rintro (_ | b)
      · exact a0 i z.1
      · exact mul_nonneg (sub_nonneg.2 (a1 i z.1)) ((hs i z.2).1 b)
    · rw [Fintype.sum_option]
      show a i z.1 + ∑ b, (1 - a i z.1) * s i z.2 b = 1
      rw [← Finset.mul_sum, (hs i z.2).2]
      ring
    · obtain ⟨V, hV⟩ : ∃ V, (1 - (1 - ρ) ^ N) * ∑ y, A.law i y * F (Sum.inl y)
        + (1 - ρ) ^ N * F (Sum.inr ()) = V := ⟨_, rfl⟩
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
            = ρ * (A.law i y * F (Sum.inl y)) + (q y - ρ * A.law i y) * V := fun y => by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, γ1, (law i F).trans hV]
        linear_combination (F (Sum.inl y) - V) * qa i y
      refine (Fintype.sum_prod_type _).trans ?_
      refine (Finset.sum_congr rfl fun y _ =>
        (Finset.sum_congr rfl fun c _ => inner y c).trans (outer y)).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib, q1,
        ← Finset.mul_sum, (hA i).2, ← hV, pow_succ]
      ring

/-- **a menu that can be imitated by draws has at most the power of the messages.**

* `[Fintype Ω]`: `Ω` is finite
* `hX`, `hA`, `q0`, `q1`: `GoalFree.BitsAxioms X`; `A.Ok`; `∀ (y : Ω), 0 < q y`; `∑ y, q y = 1`
* `r0`, `r1`, `h`, `hN`: `0 < ρ`; `ρ < 1`; `∀ (i : A.Opt) (y : Ω), ρ * A.law i y ≤ q y`; `N ≠ 0`
* `hk`: `N + 1 ≤ 2 ^ k`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`: the outcomes, finitely many (implicit)
* `A`: the menu (implicit), with `hA`: probability laws
* `q`: the law of the draws (implicit), with `q0`: nowhere 0, `q1`: of sum 1
* `ρ`: the chance that a draw is accepted (implicit), with `r0`, `r1`: strictly between 0 and 1,
  `h`: no plan makes an outcome more likely than `q_y / ρ`
* `N`: the number of the draws (implicit), with `hN`: not 0
* `k`: a number of bits (implicit), with `hk`: they suffice for the `N + 1` messages

The result is the inequality; the factor is the chance that some draw is accepted. -/
theorem draws_le (hX : BitsAxioms X) {A : Menu Ω} (hA : A.Ok) {q : Ω → ℝ} (q0 : ∀ y, 0 < q y)
    (q1 : ∑ y, q y = 1) {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) (h : ∀ i y, ρ * A.law i y ≤ q y)
    {N k : ℕ} (hN : N ≠ 0) (hk : N + 1 ≤ 2 ^ k) : (1 - (1 - ρ) ^ N) * X (bare A) ≤ k := by
  classical
  obtain ⟨C, B, _, _, γ, s, g, cB, γ0, γ1, hs, gr, gl, law⟩ := exists_draws hA q0 q1 r0.le h N
  have okS : ∀ c, (bare (⟨A.Opt, fun i => s i c⟩ : Menu B)).Ok := fun c => ok_bare fun i => hs i c
  have okT := ok_lot γ0 γ1 okS
  have p0 : 0 < (1 - ρ) ^ N := pow_pos (sub_pos.2 r1) N
  have p1 : (1 - ρ) ^ N < 1 := pow_lt_one₀ (sub_pos.2 r1).le (by linarith) hN
  have le1 := bare_partly hX okT.menu hA (c := 1 - (1 - ρ) ^ N) (by linarith) (by linarith)
    (fun z => g z.1 z.2) (by
      rintro (y | u)
      · obtain ⟨c, b, e⟩ := gl hN y
        exact ⟨⟨c, b⟩, e⟩
      · obtain ⟨c, b, e⟩ := gr
        exact ⟨⟨c, b⟩, e⟩) fun i => ⟨fun _ => i, fun z => by
      refine (Fintype.sum_sigma _).trans ?_
      refine (law i fun w => mergeBy (Equiv.refl (Ω ⊕ Unit)) w (Sum.inl z)).trans ?_
      have e : ∀ y : Ω, mergeBy (Equiv.refl (Ω ⊕ Unit)) (Sum.inl y) (Sum.inl z)
          = mergeBy (Equiv.refl Ω) y z := fun y => by by_cases hy : y = z <;> simp [mergeBy, hy]
      have e2 : mergeBy (Equiv.refl (Ω ⊕ Unit)) (Sum.inr ()) (Sum.inl z) = 0 := by simp [mergeBy]
      simp only [e, e2, sum_mergeBy, mul_zero, add_zero]
      rfl⟩
  refine le1.trans ?_
  rw [← hX.eq_bare okT, hX.seenLotBits C γ _ γ0 γ1 okS]
  calc _ ≤ ∑ c, γ c * (k : ℝ) := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (bare_le hX (okS c).menu (cB.le.trans hk)) (γ0 c).le
    _ = k := by rw [← Finset.sum_mul, γ1, one_mul]

/-- **after `2^k (2^s − 1)` trials, each of which succeeds with the chance `2^(−k)`, all have failed
with a chance of at most `2^(−s)`.**

* `k`, `s`: the numbers

The result is the inequality. -/
theorem all_fail_le (k s : ℕ) :
    (1 - (1 / 2 : ℝ) ^ k) ^ (2 ^ k * (2 ^ s - 1)) ≤ (1 / 2) ^ s := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, (1 / 2) ^ k = ρ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 ^ k * (2 ^ s - 1) = N := ⟨_, rfl⟩
  have r0 : 0 ≤ ρ := hρ ▸ by positivity
  have r1 : ρ ≤ 1 := hρ ▸ pow_le_one₀ (by norm_num) (by norm_num)
  have e : 1 + (N : ℝ) * ρ = 2 ^ s := by
    rw [← hN, ← hρ, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow, one_div, inv_pow]
    push_cast
    field_simp
    ring
  have b : (2 : ℝ) ^ s ≤ (1 + ρ) ^ N := e ▸ one_add_mul_le_pow (by linarith) N
  have c : ((1 - ρ) * (1 + ρ)) ^ N ≤ 1 := pow_le_one₀
    (mul_nonneg (sub_nonneg.2 r1) (by linarith)) (by nlinarith)
  rw [mul_pow] at c
  have d := (mul_le_mul_of_nonneg_left b (pow_nonneg (sub_nonneg.2 r1) N)).trans c
  rw [hρ, hN, one_div, inv_pow, ← one_div]
  exact (le_div_iff₀ (by positivity)).2 d

/-- **a menu whose plans all stay below `2^k` times one law has hardly more than `k` bits.**

* `[Fintype Ω]`: `Ω` is finite
* `hX`, `hA`, `q0`, `q1`: `GoalFree.BitsAxioms X`; `A.Ok`; `∀ (y : Ω), 0 < q y`; `∑ y, q y = 1`
* `hk`, `h`, `hs`: `k ≠ 0`; `∀ (i : A.Opt) (y : Ω), A.law i y ≤ 2 ^ k * q y`; `s ≠ 0`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`: the outcomes, finitely many (implicit)
* `A`: the menu (implicit), with `hA`: probability laws
* `q`: the law (implicit), with `q0`: nowhere 0, `q1`: of sum 1
* `k`: the number of bits (implicit), with `hk`: not 0, `h`: no plan exceeds `2^k q`
* `s`: a number (implicit), with `hs`: not 0; `2^(−s)` is the chance that the imitation fails

The result is the inequality. -/
theorem below_law (hX : BitsAxioms X) {A : Menu Ω} (hA : A.Ok) {q : Ω → ℝ} (q0 : ∀ y, 0 < q y)
    (q1 : ∑ y, q y = 1) {k : ℕ} (hk : k ≠ 0) (h : ∀ i y, A.law i y ≤ 2 ^ k * q y) {s : ℕ}
    (hs : s ≠ 0) : (1 - (1 / 2) ^ s) * X (bare A) ≤ k + s := by
  have hN : 2 ^ k * (2 ^ s - 1) ≠ 0 :=
    mul_ne_zero (by positivity) (Nat.sub_ne_zero_of_lt (Nat.one_lt_two_pow hs))
  have hc : 2 ^ k * (2 ^ s - 1) + 1 ≤ 2 ^ (k + s) := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2 : 2 ^ k * 1 ≤ 2 ^ k * 2 ^ s := Nat.mul_le_mul_left _ Nat.one_le_two_pow
    rw [pow_add, Nat.mul_sub]
    omega
  have le1 := draws_le hX hA q0 q1 (ρ := (1 / 2) ^ k) (by positivity)
    (pow_lt_one₀ (by norm_num) (by norm_num) hk) (fun i y => by
      calc (1 / 2 : ℝ) ^ k * A.law i y ≤ (1 / 2) ^ k * (2 ^ k * q y) :=
            mul_le_mul_of_nonneg_left (h i y) (by positivity)
        _ = q y := by rw [← mul_assoc, ← mul_pow]; norm_num) hN hc
  rw [Nat.cast_add] at le1
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (all_fail_le k s) 1)
    (bare_nonneg hX hA)).trans le1

/-! ### The cut of unlikely ratios -/

/-- **a menu whose plans exceed a bound with a small chance only is a lot whose result is
forgotten**: over a menu that stays below twice the bound, and some other menu.

* `[Fintype Ω]`: `Ω` is finite
* `hX`, `hM`, `g0`, `e0`: `GoalFree.BitsAxioms X`; `M.Ok`; `∀ (y : Ω), 0 ≤ g y`; `0 < ε`
* `e1`, `hk`: `ε ≤ 1 / 2`; `Fintype.card Ω ≤ 2 ^ k`
* `h`: `∀ (i : M.Opt), (∑ y, if g y < M.law i y then M.law i y else 0) ≤ ε`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws
* `g`: the bound (implicit), with `g0`: not negative
* `ε`: the chance (implicit), with `e0`: positive, `e1`: at most 1/2, `h`: under every plan the
  bound is exceeded with at most this chance
* `k`: a number of bits (implicit), with `hk`: there are at most `2^k` outcomes

The result is a menu that stays below twice the bound, with the inequality for the powers. -/
theorem cut_le (hX : BitsAxioms X) {M : Menu Ω} (hM : M.Ok) {g : Ω → ℝ} (g0 : ∀ y, 0 ≤ g y)
    {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1 / 2)
    (h : ∀ i, ∑ y, (if g y < M.law i y then M.law i y else 0) ≤ ε) {k : ℕ}
    (hk : Fintype.card Ω ≤ 2 ^ k) :
    ∃ A : Menu Ω, A.Ok ∧ (∀ i y, A.law i y ≤ 2 * g y) ∧ X (bare M) ≤ X (bare A) + ε * k := by
  obtain ⟨P, hP⟩ : ∃ P : M.Opt → Ω → ℝ, ∀ i y,
      P i y = if g y < M.law i y then 0 else M.law i y := ⟨_, fun _ _ => rfl⟩
  have P0 : ∀ i y, 0 ≤ P i y := fun i y => by
    rw [hP]
    split_ifs
    exacts [le_rfl, (hM i).1 y]
  have P1 : ∀ i y, P i y ≤ M.law i y := fun i y => by
    rw [hP]
    split_ifs
    exacts [(hM i).1 y, le_rfl]
  have P2 : ∀ i y, P i y ≤ g y := fun i y => by
    rw [hP]
    split_ifs with hy
    exacts [g0 y, not_lt.1 hy]
  have G : ∀ i, 1 - ε ≤ ∑ y, P i y := fun i => by
    have e : ∑ y, P i y + ∑ y, (if g y < M.law i y then M.law i y else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← (hM i).2]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hP]
      split_ifs
      exacts [zero_add _, add_zero _]
    linarith [h i]
  have G0 : ∀ i, 0 < ∑ y, P i y := fun i => lt_of_lt_of_le (by linarith) (G i)
  have hA : (⟨M.Opt, fun i y => P i y / ∑ y, P i y⟩ : Menu Ω).Ok := fun (i : M.Opt) =>
    ⟨fun y => div_nonneg (P0 i y) (G0 i).le, by
      show ∑ y, P i y / ∑ y, P i y = 1
      rw [← Finset.sum_div, div_self (G0 i).ne']⟩
  have A1 : ∀ i y, (1 - ε) * (P i y / ∑ y, P i y) ≤ M.law i y := fun i y => by
    refine le_trans ?_ (P1 i y)
    rw [mul_div_assoc', div_le_iff₀ (G0 i), mul_comm]
    exact mul_le_mul_of_nonneg_left (G i) (P0 i y)
  have hB : (⟨M.Opt, fun i y => (M.law i y - (1 - ε) * (P i y / ∑ y, P i y)) / ε⟩ : Menu Ω).Ok :=
    fun (i : M.Opt) => ⟨fun y => div_nonneg (sub_nonneg.2 (A1 i y)) e0.le, by
      show ∑ y, (M.law i y - (1 - ε) * (P i y / ∑ y, P i y)) / ε = 1
      have s : ∑ y, P i y / ∑ y, P i y = 1 := (hA i).2
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, (hM i).2, s, mul_one,
        sub_sub_cancel, div_self e0.ne']⟩
  refine ⟨_, hA, fun (i : M.Opt) y => ?_, ?_⟩
  · show P i y / ∑ y, P i y ≤ 2 * g y
    rw [div_le_iff₀ (G0 i)]
    nlinarith [P2 i y, G i, g0 y]
  · have c0 : 0 < 1 - ε := by linarith
    have c1 : 1 - ε < 1 := by linarith
    have le1 := bare_merge hX (ok_eitherLot hA hB c0.le c1.le) hM (Sum.elim id id)
      (fun y => ⟨Sum.inl y, rfl⟩) fun (i : M.Opt) => ⟨(i, i), fun z => by
        refine Eq.symm ((Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·)
          (sum_mergeBy (Equiv.refl Ω) (fun y => (1 - ε) * (P i y / ∑ y, P i y)) z)
          (sum_mergeBy (Equiv.refl Ω) (fun y => (1 - (1 - ε))
            * ((M.law i y - (1 - ε) * (P i y / ∑ y, P i y)) / ε)) z)).trans ?_))
        show (1 - ε) * (P i z / ∑ y, P i y) + (1 - (1 - ε))
          * ((M.law i z - (1 - ε) * (P i z / ∑ y, P i y)) / ε) = M.law i z
        rw [sub_sub_cancel, mul_div_cancel₀ _ e0.ne']
        ring⟩
    rw [bare_eitherLot hX hA hB c0 c1, sub_sub_cancel] at le1
    nlinarith [mul_nonneg e0.le (bare_nonneg hX hA),
      mul_le_mul_of_nonneg_left (bare_le hX hB hk) e0.le]

/-- **both steps together**: an upper bound of power from the mean of a power of the ratio to one
law.

* `[Fintype Ω]`: `Ω` is finite
* `hX`, `hM`, `q0`, `q1`: `GoalFree.BitsAxioms X`; `M.Ok`; `∀ (y : Ω), 0 < q y`; `∑ y, q y = 1`
* `hθ`, `hs`, `hk`, `e0`: `0 < θ`; `s ≠ 0`; `Fintype.card Ω ≤ 2 ^ k`; `0 < ε`
* `e1`: `ε ≤ 1 / 2`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws
* `q`: the law (implicit), with `q0`: nowhere 0, `q1`: of sum 1
* `θ`: the exponent (implicit), with `hθ`: positive
* `l`, `s`, `k`: numbers of bits (implicit), with `hs`: `s` is not 0, `hk`: there are at most `2^k`
  outcomes
* `ε`: the chance of the cut (implicit), with `e0`: positive, `e1`: at most 1/2
* `h`: the bound of the means of the `θ`-th power of the ratios

The result is the inequality. -/
theorem above_once (hX : BitsAxioms X) {M : Menu Ω} (hM : M.Ok) {q : Ω → ℝ} (q0 : ∀ y, 0 < q y)
    (q1 : ∑ y, q y = 1) {θ : ℝ} (hθ : 0 < θ) {l s k : ℕ} (hs : s ≠ 0)
    (hk : Fintype.card Ω ≤ 2 ^ k) {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1 / 2)
    (h : ∀ i, ratioMean θ (M.law i) q ≤ ((2 : ℝ) ^ (l : ℝ)) ^ θ * ε) :
    (1 - (1 / 2) ^ s) * X (bare M) ≤ l + 1 + s + ε * k := by
  rw [Real.rpow_natCast] at h
  have p0 : (0 : ℝ) < 2 ^ l := by positivity
  obtain ⟨A, hA, A2, le⟩ := cut_le hX hM (g := fun y => 2 ^ l * q y)
    (fun y => (mul_pos p0 (q0 y)).le) e0 e1 (fun i => tail_le (hM i).1 q0 hθ p0 (h i)) hk
  have r := below_law hX hA q0 q1 (k := l + 1) (Nat.succ_ne_zero l)
    (fun i y => (A2 i y).trans_eq (by rw [pow_succ]; ring)) hs
  have s0 : (0 : ℝ) ≤ (1 / 2) ^ s := by positivity
  have s1 : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have m := mul_le_mul_of_nonneg_left le (sub_nonneg.2 s1)
  have c0 : 0 ≤ ε * k := mul_nonneg e0.le (Nat.cast_nonneg k)
  rw [Nat.cast_succ] at r
  nlinarith [mul_nonneg s0 c0]

/-! ### Many copies -/

/-- the number of outcomes of the situation `n` times.

* `hk`: `Fintype.card S.Out ≤ 2 ^ k`
* `S`: the situation (implicit)
* `k`: a number of bits (implicit), with `hk`: `S` has at most `2^k` outcomes
* `n`: how often

The result is the inequality. -/
theorem card_copies_le {S : Situation} {k : ℕ} (hk : Fintype.card S.Out ≤ 2 ^ k) (n : ℕ) :
    Fintype.card (copies S n).Out ≤ 2 ^ (k * n) := by
  induction n with
  | zero => exact Fintype.card_unit.le
  | succ n ih =>
    refine (Fintype.card_prod (copies S n).Out S.Out).le.trans ?_
    rw [Nat.mul_succ, pow_add]
    exact Nat.mul_le_mul ih hk

open Filter Topology in
/-- **a metric that meets the axioms is at most Klyubin's empowerment.**

* `hX`, `hS`: `GoalFree.BitsAxioms X`; `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem le_klyubin (hX : BitsAxioms X) {S : Situation} (hS : S.Ok) : X S ≤ klyubin S := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Fintype.card S.Out ≤ 2 ^ k :=
    ⟨Fintype.card S.Out, (Fintype.card S.Out).lt_two_pow_self.le⟩
  have C0 : 0 ≤ klyubin S := klyubin_nonneg hS.menu
  refine le_of_forall_pos_le_add fun τ hτ => ?_
  obtain ⟨q, q0, q1, θ, hθ, hq⟩ := exists_reference hS.menu (half_pos hτ)
  obtain ⟨e, he⟩ : ∃ e : ℝ, (2 : ℝ) ^ (-(θ * (τ / 2))) = e := ⟨_, rfl⟩
  have e0 : 0 < e := he ▸ Real.rpow_pos_of_pos two_pos _
  have e1 : e < 1 := he ▸ Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_neg_of_pos (mul_pos hθ (half_pos hτ)))
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one e0.le e1
  have step : ∀ s : ℕ, s ≠ 0 → (1 - (1 / 2) ^ s) * X S ≤ klyubin S + τ := fun s hs => by
    have key : ∀ᶠ n : ℕ in atTop, (1 - (1 / 2) ^ s) * X S
        ≤ klyubin S + τ + (2 + s) * (1 / (n : ℝ)) + e ^ n * k := by
      filter_upwards [eventually_ge_atTop 1,
        lim.eventually (Iic_mem_nhds (one_half_pos (α := ℝ)))] with n hn hen
      have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      obtain ⟨Q, Q0, Q1, hQ⟩ := copies_reference hS q0 q1 (Real.rpow_nonneg two_pos.le _) hq n
      have o := ok_copies hS n
      obtain ⟨l, hl⟩ : ∃ l, ⌈(n : ℝ) * (klyubin S + τ)⌉₊ = l := ⟨_, rfl⟩
      have l1 : (n : ℝ) * (klyubin S + τ) ≤ l := hl ▸ Nat.le_ceil _
      have l2 : (l : ℝ) < n * (klyubin S + τ) + 1 := hl ▸ Nat.ceil_lt_add_one (by positivity)
      have b := above_once hX o.menu Q0 Q1 hθ hs (card_copies_le hk n) (pow_pos e0 n) hen
        (l := l) fun i => (hQ i).trans (by
          rw [← he, two_rpow_pow, two_rpow_pow, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          show θ * (klyubin S + τ / 2) * n ≤ _
          nlinarith [mul_le_mul_of_nonneg_left l1 hθ.le])
      rw [← hX.eq_bare o, copies_power hX.shared hS n, Nat.cast_mul] at b
      refine le_of_mul_le_mul_left ?_ n0
      calc (n : ℝ) * ((1 - (1 / 2) ^ s) * X S) = (1 - (1 / 2) ^ s) * (n * X S) := by ring
        _ ≤ l + 1 + s + e ^ n * (k * n) := b
        _ ≤ n * (klyubin S + τ) + 1 + 1 + s + e ^ n * (k * n) := by linarith
        _ = _ := by
            field_simp
            ring
    have t := ((tendsto_const_nhds (x := klyubin S + τ)).add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 + (s : ℝ)))).add
        (lim.mul_const (k : ℝ))
    rw [mul_zero, zero_mul, add_zero, add_zero] at t
    exact ge_of_tendsto t key
  have t := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))).mul_const (X S)
  rw [sub_zero, one_mul] at t
  exact le_of_tendsto t ((eventually_ne_atTop 0).mono step)

end GoalFree

end SafeAgents

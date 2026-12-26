import Trial.GoalFree.RegCopies
import Trial.GoalFree.RegDraws

/-!
# The regularised version: an upper bound of power (trial, for review)

First half of the main theorem of `RegUnique.lean`. `X` is a metric on the list `RegAxioms`, with
its two numbers `b, ρ ≥ 0` (`RegForm X b ρ`); `W_i` is the law of the plan `i`, `v` the volumes, `d`
the delays. If there is a law `q` on the outcomes with

`relEnt W_i q + b relEnt W_i v − ρ ∑_y W_i(y) d_y ≤ m` for every plan `i`,

and `m ≥ 0`, then `X S ≤ m` (`RegForm.le_of_center`).

1. **Reference.** Up to a small `τ` one can take `q` nowhere 0 (`exists_mixed`). Put
   `g_y = (q_y v_y^b 2^(ρ d_y))^(1/(1+b))`. Then `(1 + b) relEnt W_i g ≤ m + τ`, and the numbers
   `g_y^(1+b) sureCount b ρ v_y d_y = q_y` have the sum 1 (`exists_regReference`).
2. **Cut.** A menu whose plans exceed a bound with a small chance only is a lot whose result is
   forgotten, over a menu that stays below twice the bound and some other menu (`trimmed_le`). So
   the bound from a measure applies (`RegForm.below_measure`; both in `RegForm.le_of_ratio`).
3. **Many copies.** For the situation `n` times the plans exceed `2^(n (x + τ))` times the product
   of the `g`, where `x = (m + τ) / (1 + b)`, with a chance that falls exponentially. Divide by `n`.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {b ρ : ℝ} {S : Situation}

/-! ### The reference -/

/-- **a law that is nowhere 0 and hardly worse.** It is the given one, mixed with a small part of
the uniform law.

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hq`, `hc`, `hτ`: `M.Ok`; `GoalFree.IsLaw q`; `∀ (i : M.Opt), GoalFree.Covers q (M.law i)`;
  `0 < τ`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws
* `q`: the given law (implicit), with `hq`: a probability law, `hc`: it covers every plan
* `τ`: how much worse (implicit), with `hτ`: positive

The result is a probability law, nowhere 0, to which the relative entropy of each plan is larger by
less than `τ`. -/
theorem exists_mixed {Ω : Type} [Fintype Ω] {M : Menu Ω} (hM : M.Ok) {q : Ω → ℝ} (hq : IsLaw q)
    (hc : ∀ i, Covers q (M.law i)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ q' : Ω → ℝ, (∀ y, 0 < q' y) ∧ ∑ y, q' y = 1 ∧
      ∀ i, relEnt (M.law i) q' < relEnt (M.law i) q + τ := by
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, (2 : ℝ) ^ (-(τ / 2)) = c := ⟨_, rfl⟩
  have c0 : 0 < c := hcd ▸ Real.rpow_pos_of_pos two_pos _
  have c1 : c < 1 := hcd ▸ Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have := nonempty_out hM
  have n0 : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  have u0 : 0 < (1 - c) / Fintype.card Ω := div_pos (sub_pos.2 c1) n0
  refine ⟨fun y => c * q y + (1 - c) / Fintype.card Ω, fun y =>
    add_pos_of_nonneg_of_pos (mul_nonneg c0.le (hq.1 y)) u0, ?_, fun i => ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq.2, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_div_cancel₀ _ n0.ne']
    ring
  · have h1 := relEnt_anti (q := fun y => c * q y) (hM i).1 (fun y => mul_nonneg c0.le (hq.1 y))
      (fun y h => hc i y ((mul_eq_zero.1 h).resolve_left c0.ne'))
      fun y => (le_add_of_nonneg_right u0.le : _ ≤ c * q y + (1 - c) / Fintype.card Ω)
    rw [relEnt_share (hM i).2 (hc i) c0.ne', ← hcd, Real.logb_rpow two_pos (by norm_num)] at h1
    rw [← hcd]
    linarith

/-- **a reference that takes volumes and delays into account.**

* `hb`, `hS`, `hq`, `hc`: `0 ≤ b`; `S.Ok`; `GoalFree.IsLaw q`; `∀ (i : S.menu.Opt), GoalFree.Covers
  q (S.menu.law i)`
* `hτ`: `0 < τ`
* `hm`: `∀ (i : S.menu.Opt), GoalFree.relEnt (S.menu.law i) q + (b * GoalFree.relEnt (S.menu.law i)
  S.vol - ρ * ∑ y, S.menu.law i y * S.delay y) ≤ m`
* `b`, `ρ`: the two numbers of the metric (implicit), with `hb`: `b` is not negative
* `S`: the situation (implicit), with `hS`: its laws
* `q`: a law on the outcomes (implicit), with `hq`: a probability law, `hc`: it covers every plan
* `m`: a number (implicit), with `hm`: the bound for every plan, as in the header
* `τ`: how much more (implicit), with `hτ`: positive

The result is a measure `g`, nowhere 0, with the sum 1 of `g^(1+b)` times the options of the sure
outcomes, and an exponent `θ > 0` with a bound for the mean of the `θ`-th power of the ratio. -/
theorem exists_regReference (hb : 0 ≤ b) (hS : S.Ok) {q : S.Out → ℝ} (hq : IsLaw q)
    (hc : ∀ i, Covers q (S.menu.law i)) {m : ℝ}
    (hm : ∀ i, relEnt (S.menu.law i) q + (b * relEnt (S.menu.law i) S.vol
      - ρ * ∑ y, S.menu.law i y * S.delay y) ≤ m) {τ : ℝ} (hτ : 0 < τ) :
    ∃ g : S.Out → ℝ, (∀ y, 0 < g y) ∧
      ∑ y, g y ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y) = 1 ∧
        ∃ θ : ℝ, 0 < θ ∧
          ∀ i, ratioMean θ (S.menu.law i) g ≤ 2 ^ (θ * ((m + τ) / (1 + b))) := by
  have b1 : 0 < 1 + b := by linarith
  obtain ⟨q', p0, p1, hp⟩ := exists_mixed hS.menu hq hc hτ
  obtain ⟨c, hcd⟩ : ∃ c : S.Out → ℝ, ∀ y, sureCount b ρ (S.vol y) (S.delay y) = c y :=
    ⟨_, fun _ => rfl⟩
  have c0 : ∀ y, 0 < c y := fun y => hcd y ▸ sureCount_pos (hS.vol y) _
  have lc : ∀ y, Real.logb 2 (c y) = -(b * Real.logb 2 (S.vol y)) - ρ * S.delay y := fun y =>
    hcd y ▸ logb_sureCount (hS.vol y) _
  have g0 : ∀ y, 0 < (q' y / c y) ^ (1 / (1 + b)) := fun y =>
    Real.rpow_pos_of_pos (div_pos (p0 y) (c0 y)) _
  have lt : ∀ i, relEnt (S.menu.law i) (fun y => (q' y / c y) ^ (1 / (1 + b)))
      < (m + τ) / (1 + b) := fun i => by
    have e : relEnt (S.menu.law i) (fun y => (q' y / c y) ^ (1 / (1 + b))) * (1 + b)
        = relEnt (S.menu.law i) q' + (b * relEnt (S.menu.law i) S.vol
          - ρ * ∑ y, S.menu.law i y * S.delay y) := by
      simp only [relEnt]
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rcases ((hS.menu i).1 y).eq_or_lt with h0 | h0
      · rw [← h0]
        ring
      · rw [Real.logb_div h0.ne' (g0 y).ne', Real.logb_div h0.ne' (p0 y).ne',
          Real.logb_div h0.ne' (hS.vol y).ne',
          Real.logb_rpow_eq_mul_logb_of_pos (div_pos (p0 y) (c0 y)),
          Real.logb_div (p0 y).ne' (c0 y).ne', lc]
        field_simp
        ring
    rw [lt_div_iff₀ b1, e]
    linarith [hp i, hm i]
  choose θ θ0 hθ using fun i => exists_ratioMean (hS.menu i) g0 (lt i)
  obtain ⟨i, hi⟩ := Finite.exists_min θ
  refine ⟨_, g0, Eq.trans (Finset.sum_congr rfl fun y _ => ?_) p1, θ i, θ0 i,
    fun j => hθ j (θ i) (θ0 i) (hi j)⟩
  rw [hcd, ← Real.rpow_mul (div_pos (p0 y) (c0 y)).le, one_div_mul_cancel b1.ne', Real.rpow_one,
    div_mul_cancel₀ _ (c0 y).ne']

/-! ### The cut of unlikely ratios -/

/-- **a situation whose plans exceed a bound with a small chance only is a lot whose result is
forgotten**: over a menu that stays below twice the bound, and some other menu.

* `hX`, `hS`, `g0`, `e0`: `GoalFree.RegAxioms X`; `S.Ok`; `∀ (y : S.Out), 0 ≤ g y`; `0 < ε`
* `e1`, `hc`: `ε ≤ 1 / 2`; `∀ (M : Pool.Menu S.Out), M.Ok → |X (S.withMenu M)| ≤ c`
* `h`: `∀ (i : S.menu.Opt), (∑ y, if g y < S.menu.law i y then S.menu.law i y else 0) ≤ ε`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `S`: the situation (implicit), with `hS`: its laws
* `g`: the bound (implicit), with `g0`: not negative
* `ε`: the chance (implicit), with `e0`: positive, `e1`: at most 1/2, `h`: under every plan the
  bound is exceeded with at most this chance
* `c`: a number (implicit), with `hc`: no menu on the same outcomes has more power, or less than
  its negative

The result is a menu that stays below twice the bound, with the inequality for the powers. -/
theorem trimmed_le (hX : RegAxioms X) {S : Situation} (hS : S.Ok) {g : S.Out → ℝ}
    (g0 : ∀ y, 0 ≤ g y) {ε : ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1 / 2)
    (h : ∀ i, ∑ y, (if g y < S.menu.law i y then S.menu.law i y else 0) ≤ ε) {c : ℝ}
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
    linarith [h i]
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
    have le1 := le_of_merge hX.shared (ok_either okA okB c0 c1) hS (Sum.elim id id)
      (fun z => Eq.symm ((two _ _ z).trans (by
        show (1 - ε) * S.vol z + (1 - (1 - ε)) * S.vol z = S.vol z
        ring))) (by rintro (y | y) <;> exact le_rfl) fun (i : S.menu.Opt) => ⟨(i, i), fun z =>
        Eq.symm ((two _ _ z).trans (by
          show (1 - ε) * (P i z / ∑ y, P i y) + (1 - (1 - ε))
            * ((S.menu.law i z - (1 - ε) * (P i z / ∑ y, P i y)) / ε) = S.menu.law i z
          rw [sub_sub_cancel, mul_div_cancel₀ _ e0.ne']
          ring))⟩
    rw [either_eq hX okA okB c0 c1, sub_sub_cancel] at le1
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.1 (hc _ hA)).1 e0.le,
      mul_le_mul_of_nonneg_left (abs_le.1 (hc _ hB)).2 e0.le]

/-! ### Many copies -/

/-- the logarithm of a number of options, as it comes out of the bound from a measure.

* `hb`, `hu`: `0 ≤ b`; `1 ≤ u`
* `b`: the number of the metric (implicit), with `hb`: not negative
* `u`: a number (implicit), with `hu`: at least 1

The result is the inequality. -/
theorem logb_one_add_le (hb : 0 ≤ b) {u : ℝ} (hu : 1 ≤ u) :
    Real.logb 2 (1 + 2 ^ b * u ^ (1 + b)) ≤ 1 + b + (1 + b) * Real.logb 2 u := by
  have u0 : 0 < u := one_pos.trans_le hu
  have t0 : (0 : ℝ) < 2 ^ b := Real.rpow_pos_of_pos two_pos _
  have t1 : (1 : ℝ) ≤ 2 ^ b := Real.one_le_rpow one_le_two hb
  have p1 : (1 : ℝ) ≤ u ^ (1 + b) := Real.one_le_rpow hu (by linarith)
  have p0 : 0 < u ^ (1 + b) := one_pos.trans_le p1
  calc Real.logb 2 (1 + 2 ^ b * u ^ (1 + b)) ≤ Real.logb 2 (2 * (2 ^ b * u ^ (1 + b))) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) (by nlinarith)
    _ = 1 + b + (1 + b) * Real.logb 2 u := by
        rw [Real.logb_mul two_ne_zero (mul_pos t0 p0).ne', Real.logb_mul t0.ne' p0.ne',
          Real.logb_self_eq_one one_lt_two, Real.logb_rpow two_pos (by norm_num),
          Real.logb_rpow_eq_mul_logb_of_pos u0]
        ring

/-- **the cut and the bound from a measure together**, for one situation.

* `h`, `hS`, `g0`, `hθ`: `GoalFree.RegForm X b ρ`; `S.Ok`; `∀ (y : S.Out), 0 < g y`; `0 < θ`
* `t1`, `e0`, `e1`, `hc`: `1 ≤ t`; `0 < ε`; `ε ≤ 1 / 2`; `∀ (M : Pool.Menu S.Out), M.Ok → |X
  (S.withMenu M)| ≤ c`
* `hs`: `1 ≤ s`
* `g1`: `∑ y, g y ^ (1 + b) * GoalFree.sureCount b ρ (S.vol y) (S.delay y) = 1`
* `hr`: `∀ (i : S.menu.Opt), GoalFree.ratioMean θ (S.menu.law i) g ≤ t ^ θ * ε`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `S`: the situation (implicit), with `hS`: its laws
* `g`: the reference (implicit), with `g0`: nowhere 0, `g1`: the sum of `g^(1+b)` times the options
  of the sure outcomes is 1
* `θ`: an exponent (implicit), with `hθ`: positive
* `t`: how far the plans may exceed the reference (implicit), with `t1`: at least 1
* `ε`: the chance of the cut (implicit), with `e0`: positive, `e1`: at most 1/2, `hr`: the bound for
  the mean of the `θ`-th power of the ratio
* `c`: a number (implicit), with `hc`: no menu on the same outcomes has more power, or less than its
  negative
* `s`: a number (implicit), with `hs`: at least 1; the larger it is, the less often the imitation
  fails

The result is the inequality; its main term is `(1 + b) log₂ t`. -/
theorem RegForm.le_of_ratio (h : RegForm X b ρ) (hS : S.Ok) {g : S.Out → ℝ} (g0 : ∀ y, 0 < g y)
    (g1 : ∑ y, g y ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y) = 1) {θ : ℝ} (hθ : 0 < θ)
    {t ε : ℝ} (t1 : 1 ≤ t) (e0 : 0 < ε) (e1 : ε ≤ 1 / 2)
    (hr : ∀ i, ratioMean θ (S.menu.law i) g ≤ t ^ θ * ε) {c : ℝ}
    (hc : ∀ M : Menu S.Out, M.Ok → |X (S.withMenu M)| ≤ c) {s : ℕ} (hs : 1 ≤ s) :
    X S ≤ b / Real.log 2 + (1 + b) * (Real.logb 2 (2 * s + 1) + Real.logb 2 t + 2)
      + c / (1 + s) + 2 * ε * c := by
  have s1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have t0 : 0 < t := one_pos.trans_le t1
  have w1 : (1 : ℝ) ≤ (2 * s + 1) * (2 * t) := by nlinarith
  obtain ⟨A, hA, A2, le1⟩ := trimmed_le h.onList hS (g := fun y => t * g y)
    (fun y => (mul_pos t0 (g0 y)).le) e0 e1 (fun i => tail_le (hS.menu i).1 g0 hθ t0 (hr i)) hc
  obtain ⟨f, f0, fs, le2⟩ := h.below_measure (hS.withMenu hA) (g := fun y => 2 * (t * g y))
    (fun y => mul_pos two_pos (mul_pos t0 (g0 y))) A2 hs
  have sum : ∑ y, ((2 * s + 1) * (2 * (t * g y))) ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y)
      = ((2 * s + 1) * (2 * t)) ^ (1 + b) := by
    have e : ∀ y, ((2 * s + 1) * (2 * (t * g y))) ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y)
        = ((2 * s + 1) * (2 * t)) ^ (1 + b)
          * (g y ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y)) := fun y => by
      rw [show (2 * s + 1) * (2 * (t * g y)) = (2 * s + 1) * (2 * t) * g y by ring,
        Real.mul_rpow (by linarith) (g0 y).le, mul_assoc]
    rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum, g1, mul_one]
  have le3 := le2.trans_eq
    (congrArg (fun u => b / Real.log 2 + Real.logb 2 (1 + 2 ^ b * u)) sum)
  have le4 := logb_one_add_le h.vol w1
  have lu : Real.logb 2 ((2 * s + 1) * (2 * t))
      = Real.logb 2 (2 * s + 1) + (1 + Real.logb 2 t) := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul two_ne_zero t0.ne',
      Real.logb_self_eq_one one_lt_two]
  have a := abs_le.1 (hc A hA)
  have c0 : 0 ≤ c := by linarith
  have le5 : f * X (S.withMenu A) ≤ c / (1 + s) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left a.2 f0.le, mul_le_mul_of_nonneg_right fs c0]
  rw [lu] at le4
  linarith

open Filter Topology in
/-- **an upper bound of power**: if no plan exceeds `m`, compared with one law and with volumes and
delays, power is at most `m`.

* `h`, `hS`, `hq`, `hc`: `GoalFree.RegForm X b ρ`; `S.Ok`; `GoalFree.IsLaw q`; `∀ (i : S.menu.Opt),
  GoalFree.Covers q (S.menu.law i)`
* `m0`: `0 ≤ m`
* `hm`: `∀ (i : S.menu.Opt), GoalFree.relEnt (S.menu.law i) q + (b * GoalFree.relEnt (S.menu.law i)
  S.vol - ρ * ∑ y, S.menu.law i y * S.delay y) ≤ m`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: it is on the list
* `S`: the situation (implicit), with `hS`: its laws
* `q`: a law on the outcomes (implicit), with `hq`: a probability law, `hc`: it covers every plan
* `m`: the bound (implicit), with `m0`: not negative, `hm`: it holds for every plan

The result is the inequality. -/
theorem RegForm.le_of_center (h : RegForm X b ρ) (hS : S.Ok) {q : S.Out → ℝ} (hq : IsLaw q)
    (hc : ∀ i, Covers q (S.menu.law i)) {m : ℝ} (m0 : 0 ≤ m)
    (hm : ∀ i, relEnt (S.menu.law i) q + (b * relEnt (S.menu.law i) S.vol
      - ρ * ∑ y, S.menu.law i y * S.delay y) ≤ m) : X S ≤ m := by
  have hb := h.vol
  have b1 : 0 < 1 + b := by linarith
  obtain ⟨c, c0, hcB⟩ := h.abs_copies_le hS
  refine le_of_forall_pos_le_add fun τ' hτ' => ?_
  obtain ⟨τ, hτ, hτ2⟩ : ∃ τ, 0 < τ ∧ (5 + b) * τ = τ' :=
    ⟨τ' / (5 + b), div_pos hτ' (by linarith), mul_div_cancel₀ _ (by linarith)⟩
  obtain ⟨g, g0, g1, θ, θ0, hθ⟩ := exists_regReference hb hS hq hc hm hτ
  obtain ⟨x, hx⟩ : ∃ x, (m + τ) / (1 + b) = x := ⟨_, rfl⟩
  have x0 : 0 ≤ x := hx ▸ div_nonneg (by linarith) b1.le
  have xb : (1 + b) * x = m + τ := by rw [← hx, mul_div_cancel₀ _ b1.ne']
  rw [hx] at hθ
  obtain ⟨e, he⟩ : ∃ e : ℝ, (2 : ℝ) ^ (-(θ * τ)) = e := ⟨_, rfl⟩
  have e0 : 0 < e := he ▸ Real.rpow_pos_of_pos two_pos _
  have e1 : e < 1 := he ▸ Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (neg_neg_of_pos (mul_pos θ0 hτ))
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one e0.le e1
  -- how rarely the imitation shall fail
  obtain ⟨s, hs, hsc⟩ : ∃ s : ℕ, 1 ≤ s ∧ c / (1 + s) ≤ τ := by
    obtain ⟨s, hs⟩ := exists_nat_ge (c / τ)
    refine ⟨s + 1, Nat.le_add_left 1 s, ?_⟩
    rw [div_le_iff₀ hτ] at hs
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  obtain ⟨K, hK⟩ : ∃ K, b / Real.log 2 + (1 + b) * (Real.logb 2 (2 * s + 1) + 2) = K := ⟨_, rfl⟩
  -- how many copies are enough
  obtain ⟨n, hn, hen, hen', hnK⟩ :
      ∃ n : ℕ, 1 ≤ n ∧ e ^ n ≤ 1 / 2 ∧ 2 * e ^ n * c ≤ τ ∧ K ≤ τ * n := by
    have l2 := lim.eventually (Iic_mem_nhds (div_pos hτ (by linarith : 0 < 2 * (c + 1))))
    obtain ⟨n, h1, h2, h3, h4⟩ := ((eventually_ge_atTop 1).and
      ((lim.eventually (Iic_mem_nhds (one_half_pos (α := ℝ)))).and
        (l2.and (eventually_ge_atTop ⌈K / τ⌉₊)))).exists
    refine ⟨n, h1, h2, ?_, ?_⟩
    · have h3' : e ^ n * (2 * (c + 1)) ≤ τ := (le_div_iff₀ (by linarith)).1 h3
      nlinarith [pow_pos e0 n]
    · rw [mul_comm]
      exact (div_le_iff₀ hτ).1 (Nat.ceil_le.1 h4)
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have sum : ∑ z, copiesProd S g n z ^ (1 + b)
      * sureCount b ρ ((copies S n).vol z) ((copies S n).delay z) = 1 := by
    have e : ∀ z, copiesProd S g n z ^ (1 + b)
        * sureCount b ρ ((copies S n).vol z) ((copies S n).delay z)
          = copiesProd S (fun y => g y ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y)) n z :=
      fun z => by rw [sureCount_copies hS n z, copiesProd_rpow g0, copiesProd_mul]
    rw [Finset.sum_congr rfl fun z _ => e z, sum_copiesProd, g1, one_pow]
  have le1 := h.le_of_ratio (ok_copies hS n) (copiesProd_pos g0 n) sum θ0
    (t := 2 ^ (n * (x + τ))) (Real.one_le_rpow one_le_two (by positivity)) (pow_pos e0 n) hen
    (fun i => by
      refine (ratioMean_copies hS g0 (Real.rpow_nonneg two_pos.le _) hθ n i).trans (le_of_eq ?_)
      rw [← he, two_rpow_pow, two_rpow_pow, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 1
      ring) (hcB n) hs
  rw [copies_power h.onList.shared hS n, Real.logb_rpow two_pos (by norm_num)] at le1
  refine le_of_mul_le_mul_left ?_ n0
  calc (n : ℝ) * X S ≤ _ := le1
    _ = K + n * (m + (2 + b) * τ) + n * (c / (1 + s)) + n * (2 * e ^ n * c) := by
        rw [← hK]
        linear_combination (n : ℝ) * xb
    _ ≤ n * τ + n * (m + (2 + b) * τ) + n * τ + n * τ := by
        have h1 := mul_le_mul_of_nonneg_left hsc n0.le
        have h2 := mul_le_mul_of_nonneg_left hen' n0.le
        linarith
    _ = n * (m + τ') := by
        rw [← hτ2]
        ring

end GoalFree

end SafeAgents

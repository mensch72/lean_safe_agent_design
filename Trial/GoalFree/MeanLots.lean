import Trial.GoalFree.Between
import Trial.GoalFree.RegDraws

/-!
# Seen lots under a mean of order β (trial, for review)

First part of the proof that the common axioms, together with the mean of order `β` after a seen lot
(`AxiomSeenLotMean β`), hold for no metric but `betweenPower β ζ r` (`MeanUnique.lean`).

* `either_mean`: the mean of order `β` for a seen lot between two situations.
* `SureForm.mean_below`: a bound of the power of a situation from a measure `g` on the outcomes that
  no plan exceeds. It rests on the draws of `RegDraws.lean`.
* `mean_levels`: each plan sorts the outcomes into finitely many levels. If the level is told
  beforehand, by a lot with the same chances for all plans, the situation splits into one situation
  for each level (`levelPart`), and `2^(β X)` is at most the sum of these numbers, each times the
  greatest chance of its level.
* `two_rpow_copies`, `le_of_pow_le_poly`: copies in a row, and the step from a comparison with a
  factor that grows only like a power of their number.

**Status**: proved with the standard axioms only; no `sorry`. New definition: `levelPart`, a device
of the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {β b ρ : ℝ}

/-- **the mean of order `β` after a seen lot between two situations.**

* `hX`, `hm`, `hS`, `hT`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomSeenLotMean β X`; `S.Ok`; `T.Ok`
* `c0`, `c1`: `0 < c`; `c < 1`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms, `hm`: after a seen lot it takes
  the mean of order `β`
* `β`: the order (implicit)
* `S`, `T`: the situations (implicit), with `hS`, `hT`: their laws
* `c`: the chance of the first (implicit), with `c0`, `c1`: strictly between 0 and 1

The result is the equation. -/
theorem either_mean (hX : AxiomsShared X) (hm : AxiomSeenLotMean β X) {S T : Situation} (hS : S.Ok)
    (hT : T.Ok) {c : ℝ} (c0 : 0 < c) (c1 : c < 1) :
    (2 : ℝ) ^ (β * X (S.either c T)) = c * 2 ^ (β * X S) + (1 - c) * 2 ^ (β * X T) := by
  obtain ⟨g0, g1, e⟩ := either_lot hX hS hT c0 c1
  rw [e, hm Bool _ _ g0 g1 (ok_cond hS hT), Fintype.sum_bool]
  rfl

/-- a situation has at most the options that its outcomes have together.

* `h`, `hS`: `GoalFree.SureForm X b ρ`; `S.Ok`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form
* `S`: the situation (implicit), with `hS`: its laws

The result: this number is positive, and it bounds `2^X`. -/
theorem SureForm.two_rpow_le (h : SureForm X b ρ) {S : Situation} (hS : S.Ok) :
    0 < ∑ y, sureCount b ρ (S.vol y) (S.delay y) ∧
      (2 : ℝ) ^ X S ≤ ∑ y, sureCount b ρ (S.vol y) (S.delay y) := by
  have := nonempty_out hS.menu
  have p : 0 < ∑ y, sureCount b ρ (S.vol y) (S.delay y) :=
    Finset.sum_pos (fun y _ => sureCount_pos (hS.vol y) _) Finset.univ_nonempty
  exact ⟨p, (Real.le_logb_iff_rpow_le one_lt_two p).1 (h.le_logb hS)⟩

/-- **a situation whose plans all stay below a measure `g`**: a bound of its power, up to a constant
factor.

* `h`, `hm`, `h0`, `h1`: `GoalFree.SureForm X b ρ`; `GoalFree.AxiomSeenLotMean β X`; `0 < β`; `β ≤
  1`
* `hS`, `g0`, `hg`: `S.Ok`; `∀ (y : S.Out), 0 < g y`; `∀ (i : S.menu.Opt) (y : S.Out), S.menu.law i
  y ≤ g y`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form, `hm`: after a seen
  lot the metric takes the mean of order `β`
* `β`: the order (implicit), with `h0`, `h1`: positive and at most 1
* `S`: the situation (implicit), with `hS`: its laws
* `g`: the measure (implicit), with `g0`: nowhere 0, `hg`: no plan makes an outcome more likely

The result is the inequality. -/
theorem SureForm.mean_below (h : SureForm X b ρ) (hm : AxiomSeenLotMean β X) (h0 : 0 < β)
    (h1 : β ≤ 1) {S : Situation} (hS : S.Ok) {g : S.Out → ℝ} (g0 : ∀ y, 0 < g y)
    (hg : ∀ i y, S.menu.law i y ≤ g y) :
    (2 : ℝ) ^ (β * X S) ≤ 2 * (1 + 2 ^ b
      * ∑ y, (3 * g y) ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y)) ^ β := by
  obtain ⟨f, f0, f1, C, _, γ, T, γ0, γ1, hT, e, le⟩ := h.exists_offers_below hS g0 hg le_rfl
  norm_num at f1 e
  have f2 : f < 1 := by linarith
  have z : ∀ c, 0 < ∑ y, sureCount b ρ ((T c).vol y) ((T c).delay y) := fun c =>
    (h.two_rpow_le (hT c)).1
  -- the mean over the offers
  have l1 : (2 : ℝ) ^ (β * X (S.either (1 - f) (GoalFree.sure (1 / f) 0)))
      ≤ (∑ c, γ c * ∑ y, sureCount b ρ ((T c).vol y) ((T c).delay y)) ^ β := by
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left le h0.le)).trans ?_
    rw [hm C γ T γ0 γ1 hT]
    refine (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (γ0 c).le).trans
      ((Real.concaveOn_rpow h0.le h1).le_map_sum (t := Finset.univ) (w := γ)
        (p := fun c => ∑ y, sureCount b ρ ((T c).vol y) ((T c).delay y)) (fun c _ => (γ0 c).le) γ1
        fun c _ => Set.mem_Ici.2 (z c).le)
    show (2 : ℝ) ^ (β * X (T c)) ≤ (∑ y, sureCount b ρ ((T c).vol y) ((T c).delay y)) ^ β
    rw [mul_comm, Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg two_pos.le _) (h.two_rpow_le (hT c)).2 h0.le
  rw [either_mean h.shared hm hS (ok_sure (one_div_pos.2 f0) le_rfl) (sub_pos.2 f2)
    (by linarith)] at l1
  have l2 : (∑ c, γ c * ∑ y, sureCount b ρ ((T c).vol y) ((T c).delay y)) ^ β ≤ (1 + 2 ^ b
      * ∑ y, (3 * g y) ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y)) ^ β :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun c _ => mul_nonneg (γ0 c).le (z c).le) e h0.le
  have p1 : 0 < (2 : ℝ) ^ (β * X S) := Real.rpow_pos_of_pos two_pos _
  have p2 : 0 < (2 : ℝ) ^ (β * X (GoalFree.sure (1 / f) 0)) := Real.rpow_pos_of_pos two_pos _
  nlinarith [mul_pos f0 p2, mul_nonneg (by linarith : 0 ≤ 1 / 2 - f) p1.le]

/-! ### The levels of the outcomes, told beforehand -/

section Levels

variable {K : Type} [Fintype K] [DecidableEq K]

/-- **the part of a situation at one level.** Each plan sorts the outcomes into levels. A plan of
the part imitates one plan of the situation on the outcomes of the level, and else yields a further
outcome of volume 1.

* `[Fintype K]`, `[DecidableEq K]`: `K` is finite; equality in `K` can be decided
* `K`: the levels, finitely many (implicit)
* `S`: the situation
* `l`: the level of each outcome under each plan
* `c`: a bound of the chance of each level
* `k`: the level

The result is a situation; the volume of an outcome is shared among the levels, each of which comes
with a chance in proportion to `c`. -/
noncomputable def levelPart (S : Situation) (l : S.menu.Opt → S.Out → K) (c : K → ℝ) (k : K) :
    Situation where
  Out := S.Out ⊕ Unit
  menu := ⟨S.menu.Opt, fun i => Sum.elim (fun y => if l i y = k then S.menu.law i y / c k else 0)
    fun _ => 1 - ∑ y, if l i y = k then S.menu.law i y / c k else 0⟩
  vol := Sum.elim (fun y => S.vol y / (Fintype.card K * c k)) fun _ => 1
  delay := Sum.elim S.delay fun _ => 0

/-- it is a situation with its laws.

* `[Fintype K]`, `[DecidableEq K]`: `K` is finite; equality in `K` can be decided
* `hS`, `c0`: `S.Ok`; `∀ (k : K), 0 < c k`
* `hc`: `∀ (i : S.menu.Opt) (k : K), (∑ y, if l i y = k then S.menu.law i y else 0) ≤ c k`
* `K`: the levels, finitely many (implicit)
* `S`: the situation (implicit), with `hS`: its laws
* `l`: the level of each outcome under each plan (implicit)
* `c`: a bound of the chance of each level (implicit), with `c0`: positive, `hc`: no plan yields a
  level more often
* `k`: the level

The result is the property. -/
theorem ok_levelPart {S : Situation} (hS : S.Ok) {l : S.menu.Opt → S.Out → K} {c : K → ℝ}
    (c0 : ∀ k, 0 < c k) (hc : ∀ i k, ∑ y, (if l i y = k then S.menu.law i y else 0) ≤ c k)
    (k : K) : (levelPart S l c k).Ok where
  menu := fun (i : S.menu.Opt) => by
    have e : ∑ y, (if l i y = k then S.menu.law i y / c k else 0)
        = (∑ y, if l i y = k then S.menu.law i y else 0) / c k := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
    refine ⟨?_, ?_⟩
    · rintro (y | _)
      · show 0 ≤ if l i y = k then S.menu.law i y / c k else 0
        split_ifs
        exacts [div_nonneg ((hS.menu i).1 y) (c0 k).le, le_rfl]
      · show 0 ≤ 1 - ∑ y, if l i y = k then S.menu.law i y / c k else 0
        rw [e, sub_nonneg, div_le_one (c0 k)]
        exact hc i k
    · refine (Fintype.sum_sum_type _).trans ?_
      exact (congrArg (_ + ·) (Fintype.sum_unique _)).trans (add_sub_cancel _ _)
  vol := by
    have : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨k⟩)
    rintro (y | _)
    exacts [div_pos (hS.vol y) (mul_pos this (c0 k)), one_pos]
  delay := by
    rintro (y | _)
    exacts [hS.delay y, le_rfl]

/-- **a situation has at most the sum of its parts at the levels**, in the numbers `2^(β X)` and
with the bounds of the chances as factors.

* `[Fintype K]`, `[DecidableEq K]`: `K` is finite; equality in `K` can be decided
* `hX`, `hm`, `h0`, `hS`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomSeenLotMean β X`; `0 < β`;
  `S.Ok`
* `c0`, `c1`: `∀ (k : K), 0 < c k`; `1 < ∑ k, c k`
* `hc`: `∀ (i : S.menu.Opt) (k : K), (∑ y, if l i y = k then S.menu.law i y else 0) ≤ c k`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms, `hm`: after a seen lot it takes
  the mean of order `β`
* `β`: the order (implicit), with `h0`: positive
* `K`: the levels, finitely many (implicit)
* `S`: the situation (implicit), with `hS`: its laws
* `l`: the level of each outcome under each plan (implicit)
* `c`: a bound of the chance of each level (implicit), with `c0`: positive, `c1`: of sum greater
  than 1, `hc`: no plan yields a level more often

The result is the inequality. -/
theorem mean_levels (hX : AxiomsShared X) (hm : AxiomSeenLotMean β X) (h0 : 0 < β)
    {S : Situation} (hS : S.Ok) {l : S.menu.Opt → S.Out → K} {c : K → ℝ} (c0 : ∀ k, 0 < c k)
    (c1 : 1 < ∑ k, c k)
    (hc : ∀ i k, ∑ y, (if l i y = k then S.menu.law i y else 0) ≤ c k) :
    (2 : ℝ) ^ (β * X S) ≤ ∑ k, c k * 2 ^ (β * X (levelPart S l c k)) := by
  obtain ⟨C, hC⟩ : ∃ C, ∑ k, c k = C := ⟨_, rfl⟩
  rw [hC] at c1
  have C0 : 0 < C := one_pos.trans c1
  have C1 : 0 < C - 1 := sub_pos.2 c1
  have K0 : (0 : ℝ) < Fintype.card K := by
    refine Nat.cast_pos.2 (Fintype.card_pos_iff.2 ?_)
    by_contra hK
    rw [not_nonempty_iff] at hK
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hC
    exact C0.ne hC
  have γ0 : ∀ k, 0 < c k / C := fun k => div_pos (c0 k) C0
  have γ1 : ∑ k, c k / C = 1 := by rw [← Finset.sum_div, hC, div_self C0.ne']
  have okT := ok_levelPart hS c0 hc
  have okL := ok_lot γ0 γ1 okT
  have m : ∀ (F : K → S.Out ⊕ Unit → ℝ) w, ∑ z : Σ _ : K, S.Out ⊕ Unit, F z.1 z.2
      * mergeBy (fun z : Σ _ : K, S.Out ⊕ Unit => z.2) z w = ∑ k, F k w := fun F w => by
    refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun k _ => ?_)
    refine (Finset.sum_eq_single w (fun v _ hv => ?_) fun hw => (hw (Finset.mem_univ w)).elim).trans
      ?_
    · simp [mergeBy, hv]
    · simp [mergeBy]
  have le := either_le hX okL hS (c := 1 / C) (a := C / (C - 1)) (D := 0) (one_div_pos.2 C0)
    ((div_lt_one C0).2 c1) (div_pos C0 C1) le_rfl (fun z => z.2) (fun z => by
      refine Eq.trans ?_ (m (fun k w => c k / C * (levelPart S l c k).vol w) (Sum.inl z)).symm
      show 1 / C * S.vol z = ∑ k, c k / C * (S.vol z / (Fintype.card K * c k))
      have e : ∀ k, c k / C * (S.vol z / (Fintype.card K * c k)) = S.vol z / (C * Fintype.card K) :=
        fun k => by
          have := (c0 k).ne'
          field_simp
      rw [Finset.sum_congr rfl fun k _ => e k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp) (by
      refine Eq.trans ?_ (m (fun k w => c k / C * (levelPart S l c k).vol w) (Sum.inr ())).symm
      show (1 - 1 / C) * (C / (C - 1)) = ∑ k, c k / C * 1
      simp only [mul_one, γ1]
      field_simp) (fun z => le_rfl) fun i => ⟨fun _ => i, fun z => by
      refine (m (fun k w => c k / C * (levelPart S l c k).menu.law i w) (Sum.inl z)).trans ?_
      show ∑ k, c k / C * (if l i z = k then S.menu.law i z / c k else 0) = 1 / C * S.menu.law i z
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have := (c0 (l i z)).ne'
      field_simp⟩
  have mean := either_mean hX hm hS (ok_sure (div_pos C0 C1) le_rfl) (one_div_pos.2 C0)
    ((div_lt_one C0).2 c1)
  have l := Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left le h0.le)
  rw [mean, hm K _ _ γ0 γ1 okT] at l
  have p : 0 ≤ (1 - 1 / C) * (2 : ℝ) ^ (β * X (GoalFree.sure (C / (C - 1)) 0)) :=
    mul_nonneg (sub_nonneg.2 ((div_le_one C0).2 c1.le)) (Real.rpow_nonneg two_pos.le _)
  have q := mul_le_mul_of_nonneg_left (le_of_add_le_of_nonneg_left l p) C0.le
  rw [← mul_assoc, mul_one_div_cancel C0.ne', one_mul, Finset.mul_sum] at q
  refine q.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [← mul_assoc, mul_div_cancel₀ _ C0.ne']

end Levels

/-! ### Copies in a row -/

/-- `n` copies in a row, in the numbers `2^(β X)`.

* `hX`, `hS`: `GoalFree.AxiomsShared X`; `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `β`: the order (implicit)
* `S`: the situation (implicit), with `hS`: its laws
* `n`: the number of copies

The result is the equation. -/
theorem two_rpow_copies (hX : AxiomsShared X) {S : Situation} (hS : S.Ok) (n : ℕ) :
    (2 : ℝ) ^ (β * X (copies S n)) = (2 ^ (β * X S)) ^ n := by
  rw [copies_power hX hS, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  congr 1
  ring

/-- **a factor that grows only like a power of `n` does not matter** in a comparison of `n`-th
powers for all `n`. (`le_of_pow_le` is the case of a factor that grows in proportion to `n`.)

* `a0`, `b0`, `h`: `0 < a`; `0 < b`; `∀ (n : ℕ), a ^ n ≤ c * (↑(n * J) + 1) ^ L * b ^ n`
* `a`, `b`: the two numbers (implicit), with `a0`, `b0`: positive
* `c`: a constant factor (implicit)
* `J`, `L`: the growth and its power (implicit), with `h`: the comparison for each `n`

The result is the inequality. -/
theorem le_of_pow_le_poly {a b c : ℝ} {J L : ℕ} (a0 : 0 < a) (b0 : 0 < b)
    (h : ∀ n : ℕ, a ^ n ≤ c * (((n * J : ℕ) : ℝ) + 1) ^ L * b ^ n) : a ≤ b := by
  by_contra hn
  push Not at hn
  have q1 : b / a < 1 := (div_lt_one a0).2 hn
  have q0 : 0 < b / a := div_pos b0 a0
  have t := (tendsto_pow_const_mul_const_pow_of_abs_lt_one L (r := b / a)
    (by rwa [abs_of_pos q0])).const_mul (|c| * ((J : ℝ) + 1) ^ L)
  rw [mul_zero] at t
  refine absurd (ge_of_tendsto t ((Filter.eventually_ge_atTop 1).mono fun n hn => ?_))
    (not_le.2 (one_pos (α := ℝ)))
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have l1 : 1 ≤ c * (((n * J : ℕ) : ℝ) + 1) ^ L * (b / a) ^ n := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos a0 n), one_mul]
    exact h n
  have l2 : (((n * J : ℕ) : ℝ) + 1) ^ L ≤ ((J : ℝ) + 1) ^ L * (n : ℝ) ^ L := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ L
    push_cast
    nlinarith
  calc (1 : ℝ) ≤ c * (((n * J : ℕ) : ℝ) + 1) ^ L * (b / a) ^ n := l1
    _ ≤ |c| * (((J : ℝ) + 1) ^ L * (n : ℝ) ^ L) * (b / a) ^ n := by
        gcongr
        exact le_abs_self c
    _ = _ := by ring

end GoalFree

end SafeAgents

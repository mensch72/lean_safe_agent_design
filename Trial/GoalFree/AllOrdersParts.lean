import Trial.GoalFree.AllOrdersBasics
import SafeAgents.GoalFree.RegDraws
import SafeAgents.GoalFree.MeanLots

/-!
# How much power a menu has whose laws contain parts that can be told in few words

Two bounds for a metric `X` that meets the list `MenuAxioms`.

* **Draws in public** (`MenuAxioms.draws_le`). Outcomes are drawn `N` times from one law `R`, for
  all to see. Each plan of a menu names the first draw that it accepts, or says that there is none.
  If no plan makes an outcome more than `1/r` times as likely as `R` does, a plan can accept each
  draw with the chance `r` and so reach its own law; there is no accepted draw with the chance `(1 −
  r)^N`. So the menu in which every plan fails with this chance has at most `log₂ (N + 1)` bits.
* **Parts** (`MenuAxioms.parts_le`). If with the chance `q_m` each plan of a situation follows a law
  that can be told in this way with `N_m` draws, then for a mean of the order `−ρ < 0` after a seen
  lot `∑_m q_m (N_m + 1)^(−ρ)` is at most `2^(−ρ X)`, up to the chance `f` of a failure. The rest of
  the laws may be anything.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {ρ : ℝ}

/-- **draws in public, of which each plan names one, are worth at most `log₂ (N + 1)` bits.**

* `[Fintype Ω]`: `Ω` is finite
* `hX`, `hA`, `R0`, `R1`, `r0`: `GoalFree.MenuAxioms X`; `A.Ok`; `∀ (y : Ω), 0 < R y`; `∑ y, R y =
  1`; `0 ≤ r`
* `h`: `∀ (i : A.Opt) (y : Ω), r * A.law i y ≤ R y`
* `hN`: `0 < N`
* `ok`: the menu of the result consists of laws, that is `Situation.Ok` for it
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`: the outcomes, finitely many (implicit)
* `A`: the menu (implicit), with `hA`: probability laws
* `R`: the law of the draws (implicit), with `R0`: nowhere 0, `R1`: of sum 1
* `r`: the chance that a draw is accepted (implicit), with `r0`: not negative, `h`: no plan makes an
  outcome more likely than `R_y / r`
* `N`: the number of the draws (implicit), with `hN`: at least one

The result is the bound for the menu in which every plan fails with the chance `(1 − r)^N`. -/
theorem MenuAxioms.draws_le (hX : MenuAxioms X) {Ω : Type} [Fintype Ω] {A : Menu Ω} (hA : A.Ok)
    {R : Ω → ℝ} (R0 : ∀ y, 0 < R y) (R1 : ∑ y, R y = 1) {r : ℝ} (r0 : 0 ≤ r)
    (h : ∀ i y, r * A.law i y ≤ R y) {N : ℕ} (hN : 0 < N)
    (ok : (bare ⟨A.Opt, fun i => Sum.elim (fun y => (1 - (1 - r) ^ N) * A.law i y)
      fun _ : Unit => (1 - r) ^ N⟩ : Situation).Ok) :
    X (bare ⟨A.Opt, fun i => Sum.elim (fun y => (1 - (1 - r) ^ N) * A.law i y)
      fun _ : Unit => (1 - r) ^ N⟩) ≤ Real.logb 2 (N + 1) := by
  classical
  obtain ⟨C, B, _, _, γ, s, g, γ0, γ1, hs, cnt, law⟩ := exists_countedDraws hA R0 R1 r0 h N
  have okB : ∀ c, (bare ⟨A.Opt, fun i => s i c⟩ : Situation).Ok := fun c => ok_bare fun i => hs i c
  have card : (Fintype.card B : ℝ) = N + 1 := by
    have e := cnt fun _ => 1
    simp only [mul_one, R1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e
    rwa [← Finset.sum_mul, γ1, one_mul] at e
  -- each outcome is offered
  have offered : ∀ z, ∃ c b, g c b = z := fun z => by
    by_contra hc
    push Not at hc
    have e := cnt fun w => if w = z then 1 else 0
    simp only [hc, ite_false, Finset.sum_const_zero, mul_zero] at e
    rcases z with y | u
    · simp only [Sum.inl.injEq, reduceCtorEq, ite_false, add_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
      exact (mul_pos (Nat.cast_pos.2 hN) (R0 y)).ne e
    · simp at e
  refine (hX.le_of_offers ok γ0 γ1 hs offered fun i F => ?_).trans
    (lot_le_of hX.toAxiomsShared γ0 γ1 okB fun c => (hX.le_card (okB c)).trans (le_of_eq ?_))
  · have e := law i F
    simp only [Finset.mul_sum, ← mul_assoc] at e ⊢
    rw [e]
    show ∑ z : Ω ⊕ Unit, Sum.elim (fun y => (1 - (1 - r) ^ N) * A.law i y)
      (fun _ : Unit => (1 - r) ^ N) z * F z = _
    rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
    rfl
  · show Real.logb 2 (Fintype.card B) = _
    rw [card]

/-- **parts that can be told in few words.**

* `[Fintype K]`: `K` is finite
* `hX`, `h0`, `hr`, `hS`, `f0`, `f1`: `GoalFree.MenuAxioms X`; `0 < ρ`; `GoalFree.AxiomSeenLotMean
  (-ρ) X`; `S.Ok`; `0 < f`; `f < 1`
* `q0`, `q1`, `hP`, `le`: `∀ (m : K), 0 < q m`; `∑ m, q m < 1`; `∀ (i : S.menu.Opt) (m : K),
  SafeAgents.IsLaw (P i m)`; `∀ (i : S.menu.Opt) (y : S.Out), ∑ m, q m * P i m y ≤ S.menu.law i y`
* `R0`, `R1`, `r0`, `hR`, `hN`, `hf`: `∀ (y : S.Out), 0 < R y`; `∑ y, R y = 1`; `∀ (m : K), 0 ≤ r
  m`; `∀ (i : S.menu.Opt) (m : K) (y : S.Out), r m * P i m y ≤ R y`; `∀ (m : K), 0 < N m`; `∀ (m :
  K), (1 - r m) ^ N m = f`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `hr`: after a seen lot it
  takes the mean of order `−ρ`
* `ρ`: the number (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `f`: the chance of a failure (implicit), with `f0`, `f1`: between 0 and 1
* `K`: the names of the parts, finitely many (implicit)
* `q`: the chance of each part (implicit), with `q0`: positive, `q1`: something is left over
* `P`: the law of the outcome in each part for each plan (implicit), with `hP`: laws, `le`: they are
  parts of the laws of `S`
* `R`: the law of the draws (implicit), with `R0`: nowhere 0, `R1`: of sum 1
* `r`: the chance that a draw is accepted in each part (implicit), with `r0`: not negative, `hR`: no
  plan makes an outcome more likely than `R_y / r_m`
* `N`: the number of the draws for each part (implicit), with `hN`: at least one, `hf`: they fail
  with the chance `f`

The result is the inequality. -/
theorem MenuAxioms.parts_le (hX : MenuAxioms X) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    {S : Situation} (hS : S.Ok) {f : ℝ} (f0 : 0 < f) (f1 : f < 1) {K : Type} [Fintype K]
    {q : K → ℝ} (q0 : ∀ m, 0 < q m) (q1 : ∑ m, q m < 1) {P : S.menu.Opt → K → S.Out → ℝ}
    (hP : ∀ i m, IsLaw (P i m)) (le : ∀ i y, ∑ m, q m * P i m y ≤ S.menu.law i y)
    {R : S.Out → ℝ} (R0 : ∀ y, 0 < R y) (R1 : ∑ y, R y = 1) {r : K → ℝ} (r0 : ∀ m, 0 ≤ r m)
    (hR : ∀ i m y, r m * P i m y ≤ R y) {N : K → ℕ} (hN : ∀ m, 0 < N m)
    (hf : ∀ m, (1 - r m) ^ N m = f) :
    ∑ m, q m * ((N m : ℝ) + 1) ^ (-ρ) ≤ (1 - f) * 2 ^ (-ρ * X S) + f := by
  have g0 : 0 < 1 - f := by linarith
  have ok1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
  have okD := ok_either hS ok1 g0 (by linarith)
  have e := either_mean hX.toAxiomsShared hr hS ok1 g0 (by linarith)
  rw [sureWorld_of hX.toAxiomsShared, mul_zero, Real.rpow_zero, mul_one, sub_sub_cancel] at e
  rw [← e]
  -- what is left over
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - ∑ m, q m := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; linarith
  let γ : Option K → ℝ := fun c => c.elim u q
  let s : S.menu.Opt × Unit → Option K → S.Out ⊕ Unit → ℝ := fun i c =>
    Sum.elim (fun y => (1 - f) * c.elim ((S.menu.law i.1 y - ∑ m, q m * P i.1 m y) / u)
      fun m => P i.1 m y) fun _ => f
  have γ0 : ∀ c, 0 < γ c := by
    rintro (_ | m)
    · exact u0
    · exact q0 m
  have γ1 : ∑ c, γ c = 1 := by
    rw [Fintype.sum_option]
    show u + ∑ m, q m = 1
    rw [hu, sub_add_cancel]
  have hs : ∀ i c, IsLaw (s i c) := by
    have of : ∀ p : S.Out → ℝ, IsLaw p →
        IsLaw (Sum.elim (fun y => (1 - f) * p y) fun _ : Unit => f) := fun p hp => by
      refine ⟨Sum.rec (fun y => mul_nonneg g0.le (hp.1 y)) fun _ => f0.le, ?_⟩
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hp.2, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_unit, one_smul, sub_add_cancel]
    rintro i (_ | m)
    · refine of _ ⟨fun y => div_nonneg (sub_nonneg.2 (le i.1 y)) u0.le, ?_⟩
      show ∑ y, (S.menu.law i.1 y - ∑ m, q m * P i.1 m y) / u = 1
      rw [← Finset.sum_div, Finset.sum_sub_distrib, (hS.menu i.1).2, Finset.sum_comm]
      simp only [← Finset.mul_sum, (hP i.1 _).2, mul_one]
      rw [← hu, div_self u0.ne']
    · exact of _ (hP i.1 m)
  have mix : X (S.either (1 - f) (sure 1 0))
      ≤ X (lot γ fun c => bare ⟨S.menu.Opt × Unit, fun i => s i c⟩) := by
    refine hX.le_of_mixed okD γ0 γ1 hs ?_
    rintro i (y | _)
    · show (1 - f) * S.menu.law i.1 y = ∑ c, γ c * s i c (Sum.inl y)
      rw [Fintype.sum_option]
      show _ = u * ((1 - f) * ((S.menu.law i.1 y - ∑ m, q m * P i.1 m y) / u))
        + ∑ m, q m * ((1 - f) * P i.1 m y)
      have e1 : ∑ m, q m * ((1 - f) * P i.1 m y) = (1 - f) * ∑ m, q m * P i.1 m y := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [e1]
      field_simp
      ring
    · show (1 - (1 - f)) * 1 = ∑ c, γ c * f
      rw [← Finset.sum_mul, γ1]
      ring
  have okP : ∀ c, (bare ⟨S.menu.Opt × Unit, fun i => s i c⟩ : Situation).Ok := fun c =>
    ok_bare fun i => hs i c
  have l := Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonpos_left mix (neg_nonpos.2 h0.le))
  rw [hr _ γ _ γ0 γ1 okP, Fintype.sum_option] at l
  refine le_trans ?_ l
  refine le_trans (Finset.sum_le_sum fun m _ => ?_) (le_add_of_nonneg_left
    (mul_nonneg u0.le (Real.rpow_nonneg two_pos.le _)))
  refine mul_le_mul_of_nonneg_left ?_ (q0 m).le
  -- one part
  have okA : (⟨S.menu.Opt × Unit, fun i => P i.1 m⟩ : Menu S.Out).Ok := fun i => hP i.1 m
  have d := hX.draws_le okA R0 R1 (r0 m) (fun i y => hR i.1 m y) (hN m) (by
    rw [hf m]
    exact okP (some m))
  rw [hf m] at d
  have N0 : (0 : ℝ) < (N m : ℝ) + 1 := by positivity
  rw [← two_rpow_mul_logb N0]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonpos_left d (neg_nonpos.2 h0.le))

end GoalFree

end SafeAgents

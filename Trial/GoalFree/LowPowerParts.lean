import Trial.GoalFree.LowPowerUnused
import SafeAgents.GoalFree.RegDraws

/-!
# A mean of negative order after a seen lot: parts of a situation, and menus with bounded chances

Two bounds of the loss `2^(−ρ X)` from below (`LowPowerUnused.lean` explains the setting).

* **Parts** (`sum_loss_parts`). If each plan of a situation is with the chance `q_m` a plan of the
  part `m`, while the rest of its chance may be anything, then the losses of the parts, weighted
  with the `q_m`, add up to at most the loss of the situation. Each part gets an equal share of the
  volumes (`partOf`).
* **Bounded chances** (`SureForm.drawn_loss`). If no plan gives an outcome `y` a larger chance than
  `g_y`, the situation has at most about `∑_y g_y^(1 + b) ω_y` options, where `ω_y` is the number of
  options of `y` as a sure outcome. The bound holds up to factors that depend on a number `F` of
  draws, and up to a term that is exponentially small in `F`.

Definition: `partOf`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {b s ρ : ℝ}

/-- the power `−ρ` of a mean is at most the mean of the powers `−ρ`.

* `[Fintype C]`: `C` is finite
* `h0`, `g0`, `g1`, `x0`: `0 < ρ`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C), 0 < x c`
* `ρ`: the number (implicit), with `h0`: positive
* `C`: the cases, finitely many (implicit)
* `γ`: their chances (implicit), with `g0`: positive, `g1`: of sum 1
* `x`: the numbers whose mean is taken (implicit), with `x0`: positive

The result is the inequality. -/
theorem rpow_neg_mean_le (h0 : 0 < ρ) {C : Type} [Fintype C] {γ x : C → ℝ} (g0 : ∀ c, 0 < γ c)
    (g1 : ∑ c, γ c = 1) (x0 : ∀ c, 0 < x c) :
    (∑ c, γ c * x c) ^ (-ρ) ≤ ∑ c, γ c * x c ^ (-ρ) := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ c, γ c * x c := ⟨_, rfl⟩
  have ne : (Finset.univ : Finset C).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty] at hc
    rw [hc, Finset.sum_empty] at g1
    exact zero_ne_one g1
  have m0 : 0 < m := hm ▸ Finset.sum_pos (fun c _ => mul_pos (g0 c) (x0 c)) ne
  rw [← hm]
  have one : ∀ c, m ^ (-ρ) * (1 - ρ * (x c / m - 1)) ≤ x c ^ (-ρ) := fun c => by
    have t0 : 0 < x c / m := div_pos (x0 c) m0
    have l := Real.log_le_sub_one_of_pos t0
    have e := Real.add_one_le_exp (Real.log (x c / m) * -ρ)
    rw [← Real.rpow_def_of_pos t0] at e
    have h : 1 - ρ * (x c / m - 1) ≤ (x c / m) ^ (-ρ) := by
      have := mul_le_mul_of_nonneg_left l h0.le
      linarith
    have r := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg m0.le (-ρ))
    rwa [← Real.mul_rpow m0.le t0.le, mul_div_cancel₀ _ m0.ne'] at r
  calc m ^ (-ρ) = ∑ c, γ c * (m ^ (-ρ) * (1 - ρ * (x c / m - 1))) := by
        have e : ∀ c, γ c * (m ^ (-ρ) * (1 - ρ * (x c / m - 1)))
            = m ^ (-ρ) * (1 + ρ) * γ c - m ^ (-ρ) * ρ / m * (γ c * x c) := fun c => by ring
        simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, g1, ← hm]
        field_simp
        ring
    _ ≤ _ := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (one c) (g0 c).le

/-- **one part of a situation**: the same outcomes and delays, other laws, and the volumes that
belong to the part when each part and the rest get equal shares of the volume.

* `S`: the situation
* `K`: the parts, finitely many (implicit)
* `[Fintype K]`: `K` is finite
* `q`: the chance of each part
* `P`: for each plan and each part the law on the outcomes
* `m`: the part that is taken

The result is a situation. The volume of an outcome is divided by the number of shares and by the
chance of the part, because a seen lot multiplies the volumes by its chances. -/
noncomputable def partOf (S : Situation) {K : Type} [Fintype K] (q : K → ℝ)
    (P : S.menu.Opt → K → S.Out → ℝ) (m : K) : Situation where
  Out := S.Out
  menu := ⟨S.menu.Opt, fun i => P i m⟩
  vol := fun y => S.vol y / ((Fintype.card K + 1) * q m)
  delay := S.delay

/-- the part is a situation with its laws.

* `[Fintype K]`: `K` is finite
* `hS`, `q0`, `hP`: `S.Ok`; `∀ (m : K), 0 < q m`; `∀ (i : S.menu.Opt) (m : K), SafeAgents.IsLaw (P i
  m)`
* `S`: the situation (implicit), with `hS`: its laws
* `K`: the parts (implicit)
* `q`: their chances (implicit), with `q0`: positive
* `P`: for each plan and each part the law on the outcomes (implicit), with `hP`: laws
* `m`: the part

The result: laws, positive volumes, and delays that are not negative. -/
theorem ok_partOf {S : Situation} (hS : S.Ok) {K : Type} [Fintype K] {q : K → ℝ}
    (q0 : ∀ m, 0 < q m) {P : S.menu.Opt → K → S.Out → ℝ} (hP : ∀ i m, IsLaw (P i m)) (m : K) :
    (partOf S q P m).Ok where
  menu := fun i => hP i m
  vol := fun y => div_pos (hS.vol y) (mul_pos (by positivity) (q0 m))
  delay := hS.delay

/-- **the losses of the parts, weighted with their chances, are together at most the loss of the
situation.**

* `[Fintype K]`: `K` is finite
* `hX`, `h0`, `hr`, `hS`, `q0`, `q1`: `GoalFree.AxiomsShared X`; `0 < ρ`; `GoalFree.AxiomSeenLotMean
  (-ρ) X`; `S.Ok`; `∀ (m : K), 0 < q m`; `∑ m, q m < 1`
* `hP`: `∀ (i : S.menu.Opt) (m : K), SafeAgents.IsLaw (P i m)`
* `le`: `∀ (i : S.menu.Opt) (y : S.Out), ∑ m, q m * P i m y ≤ S.menu.law i y`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms, `hr`: after a seen lot it takes
  the mean of order `−ρ`
* `ρ`: the number that fixes the order (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `K`: the parts (implicit)
* `q`: their chances (implicit), with `q0`: positive, `q1`: together less than 1
* `P`: for each plan and each part the law on the outcomes (implicit), with `hP`: laws, `le`:
  together with their chances they are a part of the law of the plan

The result is the inequality. -/
theorem sum_loss_parts (hX : AxiomsShared X) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    {S : Situation} (hS : S.Ok) {K : Type} [Fintype K] {q : K → ℝ} (q0 : ∀ m, 0 < q m)
    (q1 : ∑ m, q m < 1) {P : S.menu.Opt → K → S.Out → ℝ} (hP : ∀ i m, IsLaw (P i m))
    (le : ∀ i y, ∑ m, q m * P i m y ≤ S.menu.law i y) :
    ∑ m, q m * (2 : ℝ) ^ (-ρ * X (partOf S q P m)) ≤ 2 ^ (-ρ * X S) := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - ∑ m, q m := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; linarith
  let γ : Option K → ℝ := fun c => c.elim u q
  let s : S.menu.Opt → Option K → S.Out → ℝ := fun i c y =>
    c.elim ((S.menu.law i y - ∑ m, q m * P i m y) / u) fun m => P i m y
  have γ0 : ∀ c, 0 < γ c := by
    rintro (_ | m)
    exacts [u0, q0 m]
  have γ1 : ∑ c, γ c = 1 := by
    rw [Fintype.sum_option]
    show u + ∑ m, q m = 1
    rw [hu, sub_add_cancel]
  have hs : ∀ i c, IsLaw (s i c) := by
    rintro i (_ | m)
    · refine ⟨fun y => div_nonneg (sub_nonneg.2 (le i y)) u0.le, ?_⟩
      show ∑ y, (S.menu.law i y - ∑ m, q m * P i m y) / u = 1
      rw [← Finset.sum_div, Finset.sum_sub_distrib, (hS.menu i).2, Finset.sum_comm]
      simp only [← Finset.mul_sum, (hP i _).2, mul_one]
      rw [← hu, div_self u0.ne']
    · exact hP i m
  have n0 : (0 : ℝ) < Fintype.card K + 1 := by positivity
  let T : Option K → Situation := fun c =>
    ⟨S.Out, ⟨S.menu.Opt, fun i => s i c⟩, fun y => S.vol y / ((Fintype.card K + 1) * γ c), S.delay⟩
  have okT : ∀ c, (T c).Ok := fun c =>
    ⟨fun i => hs i c, fun y => div_pos (hS.vol y) (mul_pos n0 (γ0 c)), hS.delay⟩
  have okL := ok_lot γ0 γ1 okT
  have mix : X S ≤ X (lot γ T) := by
    have sums : ∀ (f : Option K → S.Out → ℝ) (y : S.Out),
        ∑ z : Σ _ : Option K, S.Out, f z.1 z.2 * (if z.2 = y then 1 else 0) = ∑ c, f c y :=
      fun f y => by
        rw [Fintype.sum_sigma]
        simp
    refine le_of_simulated hX okL hS (fun z y => if z.2 = y then 1 else 0)
      ⟨fun z y => ite_nonneg zero_le_one le_rfl, fun z => by simp⟩ (fun y => ?_) (fun z y hz => ?_)
      fun i => ⟨fun _ => i, fun y => ?_⟩
    · refine Eq.trans ?_ (sums (fun c y => γ c * (S.vol y / ((Fintype.card K + 1) * γ c))) y).symm
      have e : ∀ c, γ c * (S.vol y / ((Fintype.card K + 1) * γ c))
          = S.vol y / (Fintype.card K + 1) := fun c => by
        have := (γ0 c).ne'
        field_simp
      rw [Finset.sum_congr rfl fun c _ => e c, Finset.sum_const, Finset.card_univ,
        Fintype.card_option, nsmul_eq_mul]
      push_cast
      field_simp
    · have : z.2 = y := by
        by_contra hc
        exact hz (by simp [hc])
      rw [← this]
      exact le_rfl
    · refine Eq.trans ?_ (sums (fun c y => γ c * s i c y) y).symm
      rw [Fintype.sum_option]
      show _ = u * ((S.menu.law i y - ∑ m, q m * P i m y) / u) + ∑ m, q m * P i m y
      rw [mul_div_cancel₀ _ u0.ne', sub_add_cancel]
  have l := (loss_le_iff h0).2 mix
  rw [hr _ γ T γ0 γ1 okT, Fintype.sum_option] at l
  refine le_trans ?_ l
  exact le_add_of_nonneg_left (mul_nonneg u0.le (Real.rpow_nonneg two_pos.le _))

/-- **where all chances are bounded there are few options.** The outcomes are drawn from one law,
many times, for all to see; each plan names the draw that it accepts, and fails with a small chance.

* `h`, `h0`, `hr`, `hq`, `hS`, `g0`: `GoalFree.SureForm X b s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean
  (-ρ) X`; `b * ρ < 1`; `S.Ok`; `∀ (y : S.Out), 0 < g y`
* `hg`, `hF`: `∀ (i : S.menu.Opt) (y : S.Out), S.menu.law i y ≤ g y`; `0 < F`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and sure outcomes have the right
  number of options, `hr`: after a seen lot it takes the mean of order `−ρ`
* `b`, `s`: the exponent of the volumes and the rate of the delays (implicit), with `hq`: `b ρ < 1`
* `ρ`: the number that fixes the order `−ρ` (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `g`: the bounds of the chances (implicit), with `g0`: positive, `hg`: they hold for each plan
* `F`: the number that fixes how many draws there are (implicit), with `hF`: positive

The result is the inequality: a power of the number of options is at most the loss, up to a term
that is exponentially small in `F`. -/
theorem SureForm.drawn_loss (h : SureForm X b s) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    (hq : b * ρ < 1) {S : Situation} (hS : S.Ok) {g : S.Out → ℝ} (g0 : ∀ y, 0 < g y)
    (hg : ∀ i y, S.menu.law i y ≤ g y) {F : ℕ} (hF : 0 < F) :
    (1 + 2 ^ b * ∑ y, (3 * F * g y) ^ (1 + b) * sureCount b s (S.vol y) (S.delay y)) ^ (-ρ)
      ≤ 2 ^ (-ρ * X S) + (1 / 2 : ℝ) ^ (F * (1 - b * ρ)) := by
  obtain ⟨R, hR⟩ : ∃ R, ∑ y, g y = R := ⟨_, rfl⟩
  obtain ⟨i₀⟩ := S.menu.ne
  have R1 : 1 ≤ R := by
    rw [← hR, ← (hS.menu i₀).2]
    exact Finset.sum_le_sum fun y _ => hg i₀ y
  have R0 : 0 < R := one_pos.trans_le R1
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌈R + 1⌉₊ = n := ⟨_, rfl⟩
  have n1 : R + 1 ≤ n := hn ▸ Nat.le_ceil _
  have n2 : (n : ℝ) ≤ R + 1 + 1 := hn ▸ (Nat.ceil_lt_add_one (by positivity)).le
  have n0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at n1
    linarith
  have F1 : (1 : ℝ) ≤ F := by exact_mod_cast hF
  have q0 : ∀ y, 0 < g y / R := fun y => div_pos (g0 y) R0
  have q1 : ∑ y, g y / R = 1 := by rw [← Finset.sum_div, hR, div_self R0.ne']
  obtain ⟨α, hα⟩ : ∃ α, 1 / (R + 1) = α := ⟨_, rfl⟩
  have α0 : 0 < α := hα ▸ by positivity
  have αR : α * (R + 1) = 1 := by rw [← hα, one_div_mul_cancel (by positivity)]
  have α1 : α < 1 := by nlinarith
  have αq : ∀ i y, α * S.menu.law i y ≤ g y / R := fun i y => by
    rw [le_div_iff₀ R0]
    have := hg i y
    have := (hS.menu i).1 y
    nlinarith
  have half : (1 - α) ^ n ≤ 1 / 2 := by
    have l : 1 + (n : ℝ) * α ≤ (1 + α) ^ n := one_add_mul_le_pow (by linarith) n
    have c : ((1 - α) * (1 + α)) ^ n ≤ 1 :=
      pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
    have p : 0 ≤ (1 - α) ^ n := pow_nonneg (by linarith) n
    rw [mul_pow] at c
    have : 1 ≤ (n : ℝ) * α := by nlinarith
    nlinarith
  obtain ⟨f, hf⟩ : ∃ f, (1 - α) ^ (n * F) = f := ⟨_, rfl⟩
  have f0 : 0 < f := hf ▸ pow_pos (sub_pos.2 α1) _
  have fF : f ≤ (1 / 2) ^ F := by
    rw [← hf, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith) n) half F
  have f1 : f ≤ 1 / 2 := fF.trans (pow_le_of_le_one (by norm_num) (by norm_num) hF.ne')
  have f2 : 0 < 1 - f := by linarith
  have f3 : 1 - f < 1 := by linarith
  have cp : ∀ y, 0 < sureCount b s (S.vol y) (S.delay y) := fun y => sureCount_pos (hS.vol y) _
  have k0 : ∀ y, 0 ≤ ((n * F : ℕ) : ℝ) * (g y / R) := fun y =>
    mul_nonneg (Nat.cast_nonneg _) (q0 y).le
  obtain ⟨C, _, γ, T, γ0, γ1, hT, e, le⟩ :=
    h.exists_offers hS q0 q1 α0 α1 αq (Nat.mul_ne_zero n0 hF.ne') hf
  have ok1 : (GoalFree.sure (1 / f) 0).Ok := ok_sure (one_div_pos.2 f0) le_rfl
  have l := (loss_le_iff h0).2 le
  rw [hr _ γ T γ0 γ1 hT, either_mean h.shared hr hS ok1 f2 f3, sub_sub_cancel,
    two_rpow_neg_mul ρ (X (GoalFree.sure (1 / f) 0)), h.two_rpow_sure (one_div_pos.2 f0) le_rfl,
    sureCount_rpow (one_div_pos.2 f0), mul_zero, mul_zero, Real.rpow_zero, mul_one] at l
  have cnt := fun c => h.two_rpow_le (hT c)
  have mean := rpow_neg_mean_le h0 γ0 γ1 fun c => (cnt c).1
  have up : ∑ c, γ c * ∑ y, sureCount b s ((T c).vol y) ((T c).delay y)
      ≤ 1 + 2 ^ b * ∑ y, (3 * F * g y) ^ (1 + b) * sureCount b s (S.vol y) (S.delay y) := by
    refine e.trans_le (add_le_add_right (mul_le_mul ?_ (Finset.sum_le_sum fun y _ => ?_)
      (Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (k0 y) _) (cp y).le)
      (Real.rpow_nonneg two_pos.le _)) 1)
    · have l := Real.rpow_le_rpow_of_nonpos (one_half_pos (α := ℝ)) (by linarith : 1 / 2 ≤ 1 - f)
        (neg_nonpos.2 h.vol)
      rwa [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv] at l
    · refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (k0 y) ?_ (by linarith [h.vol]))
        (cp y).le
      rw [← mul_div_assoc, div_le_iff₀ R0]
      push_cast
      have h1 : (n : ℝ) ≤ 3 * R := by linarith
      have h2 : 0 ≤ (F : ℝ) * g y := mul_nonneg (Nat.cast_nonneg _) (g0 y).le
      calc (n : ℝ) * F * g y = n * (F * g y) := by ring
        _ ≤ 3 * R * (F * g y) := mul_le_mul_of_nonneg_right h1 h2
        _ = _ := by ring
  have m0 : 0 < ∑ c, γ c * ∑ y, sureCount b s ((T c).vol y) ((T c).delay y) := by
    rw [e]
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Real.rpow_nonneg f2.le _)
      (Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg (k0 y) _) (cp y).le))
  have fp : f * (1 / f) ^ (b * ρ) = f ^ (1 - b * ρ) := by
    rw [one_div, Real.inv_rpow f0.le, Real.rpow_sub f0, Real.rpow_one, div_eq_mul_inv]
  have fq : f ^ (1 - b * ρ) ≤ (1 / 2 : ℝ) ^ (F * (1 - b * ρ)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    exact Real.rpow_le_rpow f0.le fF (by linarith)
  calc _ ≤ (∑ c, γ c * ∑ y, sureCount b s ((T c).vol y) ((T c).delay y)) ^ (-ρ) :=
        Real.rpow_le_rpow_of_nonpos m0 up (by linarith)
    _ ≤ ∑ c, γ c * (∑ y, sureCount b s ((T c).vol y) ((T c).delay y)) ^ (-ρ) := mean
    _ ≤ ∑ c, γ c * 2 ^ (-ρ * X (T c)) := Finset.sum_le_sum fun c _ => by
        rw [two_rpow_neg_mul]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          (Real.rpow_pos_of_pos two_pos _) (cnt c).2 (by linarith)) (γ0 c).le
    _ ≤ _ := l
    _ ≤ _ := by
        rw [fp]
        exact add_le_add (mul_le_of_le_one_left (Real.rpow_nonneg two_pos.le _) f3.le) fq

end GoalFree

end SafeAgents

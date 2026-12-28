import Trial.Power.RampAhead
import Trial.Rules.HierPresent
import Trial.Rules.Budget

/-!
# A limit on the loss of power: in bits or in hours

The rule that assists within limits (`notes/proposed-rule.md`) can charge an action for the bits of
long-term power by which it falls below a reference. If most of the lack of power lies ahead in any
case, an action that matters only for a short time changes the level `L` by a small part of a bit,
however much it matters then.

* **`Present.bits_weak`**: if the lacks of power ahead of all actions lie between `W` and `W + s`,
  the robot chooses nearly as if the limit in bits did not exist, whatever the reference is: every
  chance is within a factor `exp (± b s/(W η ln 2))` of the one without the limit.
  `Present.soft_near` is the general step: charges that differ by at most `ε` change every chance at
  most by the factor `exp (± ε)`.
* **`Ramp.Street.corner_bits`**: at the corner of the example, with six or more mornings to come, no
  joint action of the two robots costs more than 0.0024 bits, not even the one that blocks the ramp
  (`Ramp.Street.VL_ratio`: the numbers `V_L` differ by a small share).
* `OpenHier.timeOver`: the loss in units of the present lack of power, `(E_a V_L − r)⁺/2^(−η P(s))`,
  which is a time. **`OpenHier.timeOver_promise`**: a robot with such a limit costs people, with one
  choice and on average, at most as much as `C/b` units of time of their present lack; `C` is the
  budget of one choice.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

namespace Present

variable {A : Type} {t : Finset A}

/-- **Charges that hardly differ hardly change a soft choice**: if they differ by at most `ε`, every
chance is within a factor `exp (± ε)` of the one without charges.

* `A`: the actions (implicit)
* `t`, `a`, `ha`: the available actions, and one of them
* `w`: what speaks for an action apart from this limit (implicit)
* `z`, `ε`, `hz`: the charges; those of two available actions differ by at most `ε`

The result has two parts, a lower and an upper bound. -/
theorem soft_near {w z : A → ℝ} {ε : ℝ} (hz : ∀ a ∈ t, ∀ a' ∈ t, z a - z a' ≤ ε) {a : A}
    (ha : a ∈ t) :
    Real.exp (-ε) * (Real.exp (w a) / ∑ k ∈ t, Real.exp (w k)) ≤
        Real.exp (w a - z a) / ∑ k ∈ t, Real.exp (w k - z k) ∧
      Real.exp (w a - z a) / ∑ k ∈ t, Real.exp (w k - z k) ≤
        Real.exp ε * (Real.exp (w a) / ∑ k ∈ t, Real.exp (w k)) := by
  have hZ : 0 < ∑ k ∈ t, Real.exp (w k) := sum_pos (fun _ _ => Real.exp_pos _) ⟨a, ha⟩
  have hZ' : 0 < ∑ k ∈ t, Real.exp (w k - z k) := sum_pos (fun _ _ => Real.exp_pos _) ⟨a, ha⟩
  have h1 : Real.exp (z a) * ∑ k ∈ t, Real.exp (w k - z k) ≤
      Real.exp ε * ∑ k ∈ t, Real.exp (w k) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hz a ha k hk])
  have h2 : Real.exp (-ε) * ∑ k ∈ t, Real.exp (w k) ≤
      Real.exp (z a) * ∑ k ∈ t, Real.exp (w k - z k) := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hz k hk a ha])
  have h3 : Real.exp (w a - z a) = Real.exp (w a) / Real.exp (z a) := Real.exp_sub _ _
  have h4 := Real.exp_pos (z a)
  have h5 := Real.exp_pos (w a)
  have h6 : Real.exp (-ε) * Real.exp ε = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [h3, div_div, ← mul_div_assoc, ← mul_div_assoc]
  constructor
  · rw [div_le_div_iff₀ hZ (mul_pos h4 hZ')]
    calc Real.exp (-ε) * Real.exp (w a) * (Real.exp (z a) * ∑ k ∈ t, Real.exp (w k - z k)) ≤
          Real.exp (-ε) * Real.exp (w a) * (Real.exp ε * ∑ k ∈ t, Real.exp (w k)) :=
          mul_le_mul_of_nonneg_left h1 (mul_pos (Real.exp_pos _) h5).le
      _ = Real.exp (w a) * (Real.exp (-ε) * Real.exp ε) * ∑ k ∈ t, Real.exp (w k) := by ring
      _ = Real.exp (w a) * ∑ k ∈ t, Real.exp (w k) := by rw [h6, mul_one]
  · rw [div_le_div_iff₀ (mul_pos h4 hZ') hZ]
    calc Real.exp (w a) * ∑ k ∈ t, Real.exp (w k) =
          Real.exp ε * Real.exp (w a) * (Real.exp (-ε) * ∑ k ∈ t, Real.exp (w k)) := by
          rw [show Real.exp ε * Real.exp (w a) * (Real.exp (-ε) * ∑ k ∈ t, Real.exp (w k)) =
            Real.exp (w a) * (Real.exp (-ε) * Real.exp ε) * ∑ k ∈ t, Real.exp (w k) by ring, h6,
            mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_pos (Real.exp_pos _) h5).le

/-- The loss of level in bits is at most the relative growth of the lack of power, divided by
`η ln 2`.

* `η`, `hη`: the exponent of the level L, positive
* `x`, `y`, `hx`, `hy`: two lacks of power, positive numbers

The result is an inequality. -/
theorem bits_le {η x y : ℝ} (hη : 0 < η) (hx : 0 < x) (hy : 0 < y) :
    levelL η x - levelL η y ≤ (y - x) / x / (η * Real.log 2) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h1
  have e : levelL η x - levelL η y = (Real.log y - Real.log x) / (η * Real.log 2) := by
    unfold levelL Real.logb
    field_simp
    ring
  rw [e]
  refine div_le_div_of_nonneg_right (h1.trans_eq ?_) (mul_pos hη hl).le
  rw [sub_div, div_self hx.ne']

/-- **A limit in bits is nearly no limit if much lies ahead in any case**: if the lacks of power
ahead of all actions lie between `W` and `W + s`, every chance is within a factor
`exp (± b s/(W η ln 2))` of the one without this limit, whatever the reference is.

* `A`: the actions (implicit)
* `t`, `a`, `ha`: the available actions, and one of them
* `w`: what speaks for an action apart from this limit (implicit)
* `V`, `W`, `s`, `hW`, `hV`: the lack of power ahead of each action; it lies between `W`, a positive
  number, and `W + s`
* `b`, `hb`: the strength of the limit, not negative
* `η`, `hη`: the exponent of the level L, positive
* `r`: the reference, in bits (implicit)

The result has two parts, a lower and an upper bound. -/
theorem bits_weak {w V : A → ℝ} {b η W s r : ℝ} (hb : 0 ≤ b) (hη : 0 < η) (hW : 0 < W)
    (hV : ∀ a ∈ t, W ≤ V a ∧ V a ≤ W + s) {a : A} (ha : a ∈ t) :
    Real.exp (-(b * (s / W / (η * Real.log 2)))) *
        (Real.exp (w a) / ∑ k ∈ t, Real.exp (w k)) ≤
        Real.exp (w a - b * max 0 (r - levelL η (V a))) /
          ∑ k ∈ t, Real.exp (w k - b * max 0 (r - levelL η (V k))) ∧
      Real.exp (w a - b * max 0 (r - levelL η (V a))) /
          ∑ k ∈ t, Real.exp (w k - b * max 0 (r - levelL η (V k))) ≤
        Real.exp (b * (s / W / (η * Real.log 2))) *
          (Real.exp (w a) / ∑ k ∈ t, Real.exp (w k)) := by
  have hl : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  refine soft_near (z := fun a => b * max 0 (r - levelL η (V a))) (fun a ha a' ha' => ?_) ha
  have h1 := (hV a ha)
  have h2 := (hV a' ha')
  have h3 := hW.trans_le h2.1
  have hs : 0 ≤ s := by linarith
  have h4 : levelL η (V a') - levelL η (V a) ≤ s / W / (η * Real.log 2) := by
    refine (bits_le hη h3 (hW.trans_le h1.1)).trans (div_le_div_of_nonneg_right ?_ hl.le)
    exact div_le_div₀ hs (by linarith) hW h2.1
  have h0 : 0 ≤ s / W / (η * Real.log 2) := div_nonneg (div_nonneg hs hW.le) hl.le
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hb
  rcases le_total 0 (r - levelL η (V a)) with h5 | h5
  · rw [max_eq_right h5]
    linarith [le_max_right 0 (r - levelL η (V a'))]
  · rw [max_eq_left h5]
    linarith [le_max_left 0 (r - levelL η (V a'))]

end Present

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- **The loss of power in units of the present lack**: by how much the lack ahead of an action
exceeds a reference, divided by the present lack per unit of time. It is a time: for so long the
present lack would have to go on to add up to as much.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the hierarchy of models, the parameters, and what persons aim at
* `r`: the reference: a lack of power ahead that costs nothing
* `p`: what the robot does; it chooses by lotteries over its menus where this is needed
* `s`: a situation; the robot chooses there where this is needed
* `a`: an action

The result is a time. -/
noncomputable def timeOver [Fintype H] (N : OpenHier H A Ar ι St) (r : ℝ) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) (a : Ar) : ℝ :=
  max 0 (N.aheadLack p s a - r) / N.nowLack p s

/-- **What a limit in units of the present lack promises for one choice**: on average the lack ahead
exceeds the reference by at most `C/b` times the present lack per unit of time, if some action does
not exceed it.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models, the parameters, and what persons aim at (implicit)
* `[Fintype H]`: finitely many humans
* `p`, `h`: what the robot does; in this situation it is a soft choice with this limit
* `s`: the situation (implicit)
* `w`: what speaks for an action apart from this limit (implicit)
* `b`, `hb`: the strength of the limit, a positive number
* `r`: the reference: a lack of power ahead that costs nothing (implicit)
* `U`, `hU`: no action is liked more than `a` by more than `U`
* `C`, `hC`: a budget for `U` and `n`
* `n`, `hn`: a bound on the number of available actions
* `a`, `ha`, `h0`: an available action that does not exceed the reference

The result is an inequality. -/
theorem timeOver_promise [Fintype H] {p : Sit ι St → Ar → ℝ} {s : Sit ι St} {w : Ar → ℝ}
    {b r U C : ℝ} {n : ℕ} (hC : IsBudget U n C) (hb : 0 < b)
    (h : ∀ a ∈ N.base.menuAt s, p s a = Real.exp (w a - b * N.timeOver r p s a) /
      ∑ k ∈ N.base.menuAt s, Real.exp (w k - b * N.timeOver r p s k))
    {a : Ar} (ha : a ∈ N.base.menuAt s) (h0 : N.aheadLack p s a ≤ r)
    (hU : ∀ k ∈ N.base.menuAt s, w k - w a ≤ U) (hn : (N.base.menuAt s).card ≤ n) :
    ∑ k ∈ N.base.menuAt s, p s k * max 0 (N.aheadLack p s k - r) ≤ C / b * N.nowLack p s := by
  have hu := nowLack_pos (N := N) p s
  have h1 := hC.charge_le hb h ha (by
    rw [timeOver, max_eq_left (sub_nonpos.2 h0), zero_div]) hU hn
  calc ∑ k ∈ N.base.menuAt s, p s k * max 0 (N.aheadLack p s k - r) =
        (∑ k ∈ N.base.menuAt s, p s k * N.timeOver r p s k) * N.nowLack p s := by
        rw [sum_mul]
        refine sum_congr rfl fun k _ => ?_
        rw [timeOver, mul_assoc, div_mul_cancel₀ _ hu.ne']
    _ ≤ C / b * N.nowLack p s := mul_le_mul_of_nonneg_right h1 hu.le

end OpenHier

namespace Ramp

open OpenHier

namespace Street

variable {g : Street} {P : MetricPar}

/-- With `n` more mornings to come the numbers `V_L` after two joint actions differ by at most the
share `share P v n`, and they are positive.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `htown`: there is something to do in town
* `hquarter`: there is something to do in the quarter
* `hday`: the length of the day is not negative
* `v`, `hv`: the powerlessness that counts for the evening of the last day, positive
* `x`, `hx`: how far Ada is from the ramp on each morning, not negative
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `hin`: also with a blocked ramp Ada is always at the stop before the morning ends
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`: the number of the later mornings, and the number of this morning
* `m`, `m'`: two joint actions

The result has two parts: the second number is positive, and a bound for the first one. -/
theorem VL_ratio (hg : g.Ok) (hP : Fits P) (htown : 1 ≤ g.town)
    (hquarter : 1 ≤ g.quarter) (hday : 0 ≤ g.day) {v : ℝ} (hv : 0 < v) {x : ℕ → ℝ}
    (hx : ∀ k, 0 ≤ x k) (hfree : ∀ k i, g.chance true (x k) (turn i) = 1)
    (hin : ∀ k, g.arrive (true, true) (x k) ≤ g.morning) (who : ℕ → Bool) (n k : ℕ)
    (m m' : Bool × Bool) :
    0 < (g.playAll P (g.ahead P x who n (k + 1)) (g.aheadLow P v x who n (k + 1))).VL
        (keepTo (only (who k))) (placed true (x k) m') ∧
      (g.playAll P (g.ahead P x who n (k + 1)) (g.aheadLow P v x who n (k + 1))).VL
          (keepTo (only (who k))) (placed true (x k) m) ≤
        (1 + g.share P v n) *
          (g.playAll P (g.ahead P x who n (k + 1)) (g.aheadLow P v x who n (k + 1))).VL
            (keepTo (only (who k))) (placed true (x k) m') := by
  have hin' : ∀ k, g.arrive (false, false) (x k) ≤ g.morning := fun k =>
    (arrive_le hg (hx k)).2.trans (hin k)
  have h0 : ∀ o, 0 < g.ahead P x who n (k + 1) o := fun o =>
    zero_lt_one.trans_le (one_le_ahead hP hfree who n _ o)
  have hΓ : 0 < expFactor P.ωr (g.morning + g.day) := Real.exp_pos _
  have hw := aheadLow_ge hg hP htown hquarter hday v hx hfree hin' who n (k + 1)
  have hW' : 0 < expFactor P.ωr (g.morning + g.day) ^ (n + 1) * v := mul_pos (pow_pos hΓ _) hv
  have hW : expFactor P.ωr (g.morning + g.day) ^ (n + 1) * v ≤
      expFactor P.ωr (g.morning + g.day) * g.aheadLow P v x who n (k + 1) := by
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hw hΓ.le
  have harr : ∀ m, 0 ≤ g.arrive m (x k) ∧ g.arrive m (x k) ≤ g.morning := fun m => by
    obtain ⟨h1, h2⟩ := arrive_le hg (hx k)
    by_cases hm : m = (true, true)
    · rw [hm]
      exact ⟨h1.trans h2, hin k⟩
    · rw [arrive_free hg hm (hx k)]
      exact ⟨h1, hin' k⟩
  have h1 := (VL_ahead hg hP htown hquarter hday h0 (w := g.aheadLow P v x who n (k + 1))
    (only_laws P (who k)) (harr m).1 (harr m).2).2
  have h2 := (VL_ahead hg hP htown hquarter hday h0 (w := g.aheadLow P v x who n (k + 1))
    (only_laws P (who k)) (harr m').1 (harr m').2).1
  have hmorning : 0 ≤ g.morning := (harr m).1.trans (harr m).2
  have hstay : 0 ≤ stayExp P.ωr (g.morning + g.day) :=
    stayExp_zero P.ωr ▸ stayExp_le hP.ω_pos (add_nonneg hmorning hday)
  have hS : (0 : ℝ) < (g.town + g.quarter : ℕ) := by exact_mod_cast (by omega : 0 < _)
  have h3 : low2 P (g.ahead P x who n (k + 1) .ada) (g.ahead P x who n (k + 1) .ben) *
      stayExp P.ωr (g.morning + g.day) ≤
        g.share P v n * (expFactor P.ωr (g.morning + g.day) ^ (n + 1) * v) := by
    rw [share, div_mul_cancel₀ _ hW'.ne']
    exact mul_le_mul_of_nonneg_right (low2_le hP (pow_pos hS _) (pow_pos hS _)
      (pow_le_ahead hP hfree who n _ _) (pow_le_ahead hP hfree who n _ _)) hstay
  have h4 : 0 ≤ g.share P v n :=
    div_nonneg (mul_nonneg (low2_pos P (pow_pos hS _) (pow_pos hS _)).le hstay) hW'.le
  have h5 := mul_le_mul_of_nonneg_left (hW.trans h2) h4
  exact ⟨hW'.trans_le (hW.trans h2), by linarith⟩

/-- **At the corner of the example, with six or more mornings to come, no joint action costs more
than 0.0024 bits** of long-term power against any other one, not even the one that blocks the ramp.

* `n`, `hn`, `k`: the number of the later mornings, at least six, and the number of this morning
* `who`: which robot may wait on the ramp on each morning
* `m`, `m'`: two joint actions

The result is an inequality. -/
theorem corner_bits {n : ℕ} (hn : 6 ≤ n) (who : ℕ → Bool) (k : ℕ) (m m' : Bool × Bool) :
    levelL wishes.η ((corner.playAll wishes (corner.ahead wishes (fun _ => 12) who n (k + 1))
        (corner.aheadLow wishes 7200 (fun _ => 12) who n (k + 1))).VL
          (keepTo (only (who k))) (placed true 12 m')) -
      levelL wishes.η ((corner.playAll wishes (corner.ahead wishes (fun _ => 12) who n (k + 1))
        (corner.aheadLow wishes 7200 (fun _ => 12) who n (k + 1))).VL
          (keepTo (only (who k))) (placed true 12 m)) ≤ 24 / 10000 := by
  have hl : 6931 / 10000 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h : ∀ m m', _ := VL_ratio (v := 7200) (x := fun _ => 12) corner_ok wishes_fits (by decide)
    (by decide) (by norm_num [corner]) (by norm_num) (fun _ => by norm_num)
    (fun _ i => by
      rw [chance_sees, (twelve_corner _).2, ite_eq_right (by cases i <;> simp [turn, pair])])
    (fun _ => by
      rw [(twelve_corner _).1, ite_eq_left rfl]
      norm_num [corner]) who n k
  obtain ⟨h3, h4⟩ := corner_share hn
  obtain ⟨h6, h1⟩ := h m m'
  have h9 := (h m' m).1
  refine (Present.bits_le wishes_fits.η_pos h6 h9).trans ?_
  generalize (corner.playAll wishes (corner.ahead wishes (fun _ => 12) who n (k + 1))
      (corner.aheadLow wishes 7200 (fun _ => 12) who n (k + 1))).VL
        (keepTo (only (who k))) (placed true 12 m) = y at h1 h9
  generalize (corner.playAll wishes (corner.ahead wishes (fun _ => 12) who n (k + 1))
      (corner.aheadLow wishes 7200 (fun _ => 12) who n (k + 1))).VL
        (keepTo (only (who k))) (placed true 12 m') = x at h1 h6
  have h7 : (y - x) / x ≤ 32 / 10000 := by
    rw [div_le_iff₀ h6]
    nlinarith
  have h8 : wishes.η * Real.log 2 = 2 * Real.log 2 := by norm_num [wishes]
  rw [h8, div_le_iff₀ (by positivity)]
  linarith

end Street

end Ramp

end SafeAgents

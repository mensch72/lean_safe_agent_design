import Trial.Rules.RefAxiomsGate
import Trial.Rules.ReferenceRoundDoorThree
import Trial.Rules.ReferenceWholeVersions

/-!
# Trial: The bound on the total decline needs a term for how low the reference lies: an example

`Trial/Rules/RefAxiomsDecline.lean` bounds the total decline with any reference; the bound has a
term for the gap by which the reference lies below the present level. With the paper's metric, too,
a bound without this term is false for power only, for the soft mean and for the level that was set
earlier. In the model of the gate (`Trial/Rules/RefAxiomsGate.lean`) assistance speaks, by 4, for
the middle position, which leaves 3 of 4 places open. For all three versions the reference lies at
or below the level behind the middle position, so this position brings no penalty; the robot takes
it with a probability of at least 96 %, although the open gate would keep more long-term power.

* `gate_softMean`, `gate_powerOnly`: these references are at most that level (the level that was set
  earlier is 0 here);
* `gate_law`: the probability, for every reference between −1 and that level;
* **`gate_stays`**: a behaviour follows the version, and for every one that does, the mean level
  after the choice is at least 2/25 below the present level less the loss that the open gate brings
  (the forced loss), for every strength of the penalty.

**Status**: proved with the standard axioms only; no `sorry`. New definitions, an example:
`gateAssist`, `gatePoint`, `gateWhole`, `gatePar`.
-/

namespace SafeAgents.Constrained

/-! ### The situation -/

/-- The assistance values of the example: 4 for the middle position, 0 for the others. The argument
is the action; the result is the value. -/
def gateAssist : Fin 3 → ℝ := ![0, 4, 0]

/-- The choice at the start as a choice point; the level that was set earlier is 0, the level at a
place. It has no parameters; the result is the choice point. -/
noncomputable def gatePoint : ChoicePoint (Fin 3) :=
  roundPoint gateModel gateLP [0] gateLater gateAssist 0 .start

/-- The gate as a situation of a whole model; the level that was set earlier is 0. It has no
parameters; the result is the situation. -/
noncomputable def gateWhole : Whole 1 GateSt (Fin 3) (Fin 4) (Option (Fin 4)) where
  model := gateModel
  who := [0]
  assist := fun _ _ => gateAssist
  level := fun _ => 0

/-- The situation of the gate meets its laws. The result is `Whole.Ok`. -/
theorem gateWhole_ok : gateWhole.Ok :=
  ⟨gateModel_wf, List.nodup_singleton _, List.cons_ne_nil _ _, fun _ _ _ _ => rfl⟩

/-- The choice point of the example meets its laws. The result is `ChoicePoint.Ok`. -/
theorem gatePoint_ok : gatePoint.Ok :=
  gateLP_fits.ok gate_adm (List.nodup_singleton _) (List.cons_ne_nil _ _) _ _ rfl

/-- The numbers of the rule: `β = β_A = 1`, `β_P = 1/10`, `L_crit = −2`, and 1 for the band, the
least margin and the scale.

* `B`: the strength of the penalty

The result is the record of the numbers. -/
noncomputable def gatePar (B : ℝ) : Par where
  beta := 1
  betaA := 1
  betaL := B
  betaP := 1 / 10
  crit := -2
  band := 1
  floor := 1
  scale := 1

/-- These numbers have the signs of `Par.Ok`.

* `B`, `hB`: the strength of the penalty (implicit), positive

The result is `Par.Ok`. -/
theorem gatePar_ok {B : ℝ} (hB : 0 < B) : (gatePar B).Ok := by
  constructor <;> first | exact hB | norm_num [gatePar]

/-- The choice point at the start in the whole model is `gatePoint`, for every behaviour.

* `p`, `hp`: the behaviour (implicit)

The result is that the two are the same for a rule. -/
theorem gatePoint_same {p : GateSt → Fin 3 → ℝ} (hp : gateWhole.Behaviour p) :
    gatePoint.Same (gateWhole.point gateLP p .start) := by
  have hA : Adm (roundDomain ℝ) gateModel (gateWhole.policy p) :=
    Whole.policy_adm (W := gateWhole) gateModel_wf hp
  have hidle : ∀ s : GateSt, s ≠ .start → Idle gateModel s := fun s hs a _ a' _ => by
    cases s with
    | start => exact absurd rfl hs
    | room b => rfl
    | place i => rfl
  have htop : ∀ s : GateSt, ¬ gateModel.rank .start < gateModel.rank s := fun s => by
    cases s <;> simp [gateModel]
  refine ⟨rfl, fun a ha => ?_, fun _ _ => rfl, fun x hx => ?_, rfl⟩
  · refine FinDist.expect_congr _ _ _ fun y hy hy0 => ?_
    have hs := nextLaw_rank_lt gateModel_wf gateModel_wf.joint_joint rfl ha ⟨y.2, hy, hy0⟩
    exact paperLP_agree hA gate_adm _ _ _ (by norm_num) _ (List.nodup_singleton _)
      (List.cons_ne_nil _ _) _ fun s' hs' _ => Or.inr (hidle s' fun e => by
        subst e
        exact htop _ (hs'.elim id fun e => absurd hs (by rw [← e]; exact lt_irrefl _)))
  · refine paperLP_agree (choiceAt_adm hA .start hx) (choiceAt_adm gate_adm .start hx) _ _ _
      (by norm_num) _ (List.nodup_singleton _) (List.cons_ne_nil _ _) _ fun s' _ _ => ?_
    by_cases h : s' = .start
    · subst h
      have e : ∀ π, choiceAt gateModel π .start x .start =
          FinDist.ofFn (gateModel.robotMenu .start) x := fun π => Function.update_self _ _ _
      exact Or.inl ((e _).trans (e _).symm)
    · exact Or.inr (hidle s' h)

/-! ### The levels -/

/-- The levels after the three actions and the present function.

The result: `−log₂` of `gateSum` and of `gateStart`. -/
theorem gatePoint_levels : (∀ a, gatePoint.after a = -Real.logb 2 (gateSum a)) ∧
    ∀ p ∈ lawsOn gatePoint.menu, gatePoint.present p = -Real.logb 2 (gateStart p) := by
  refine ⟨fun a => ?_, fun p hp => ?_⟩
  · rw [← gateV_room, ← gateV_log]
    show ((FinDist.pure [(0 : Fin 4)]).bind fun as =>
      (FinDist.pure (gateNext .start a as) : FinDist ℝ GateSt)).expect _ = _
    rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]
    rfl
  · rw [← gateV_start hp, ← gateV_log]
    rfl

/-- A comparison of two logarithms to the base 2.

* `x`, `y`, `hx`, `hy`: two positive numbers (implicit)
* `n`, `k`, `m`: three natural numbers
* `h`: `2^k x^n ≤ 2^m y^n`

The result is `k + n log₂ x ≤ m + n log₂ y`. -/
theorem logb_two_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (n k m : ℕ)
    (h : (2 : ℝ) ^ k * x ^ n ≤ 2 ^ m * y ^ n) :
    k + n * Real.logb 2 x ≤ m + n * Real.logb 2 y := by
  have h1 := Real.logb_le_logb_of_le one_lt_two (by positivity) h
  rwa [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
    mul_one, mul_one] at h1

/-- **The three levels**: 0.198, 0.696 and 0.789, up to rounding. The result is five bounds. -/
theorem gate_bounds : 0 ≤ gatePoint.after 0 ∧ gatePoint.after 0 + 2 / 5 ≤ gatePoint.after 1 ∧
    gatePoint.after 1 + 1 / 12 ≤ gatePoint.after 2 ∧
      gatePoint.after 2 ≤ gatePoint.after 1 + 1 / 5 ∧ gatePoint.after 2 ≤ 1 := by
  rw [gatePoint_levels.1, gatePoint_levels.1, gatePoint_levels.1]
  have e0 : gateSum 0 = 625 / 1681 + 1 / 2 := rfl
  have e1 : gateSum 1 = 625 / 5329 + 1 / 2 := rfl
  have e2 : gateSum 2 = 625 / 7921 + 1 / 2 := rfl
  have p0 : 0 < gateSum 0 := by rw [e0]; norm_num
  have p1 : 0 < gateSum 1 := by rw [e1]; norm_num
  have p2 : 0 < gateSum 2 := by rw [e2]; norm_num
  have h1 := logb_two_le p0 one_pos 1 0 0 (by rw [e0]; norm_num)
  have h2 := logb_two_le p1 p0 5 2 0 (by rw [e0, e1]; norm_num)
  have h3 := logb_two_le p2 p1 12 1 0 (by rw [e1, e2]; norm_num)
  have h4 := logb_two_le p1 p2 5 0 1 (by rw [e1, e2]; norm_num)
  have h5 := logb_two_le one_pos p2 1 0 1 (by rw [e2]; norm_num)
  rw [Real.logb_one] at h1 h5
  push_cast at h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Bounds of the present function.**

* `p`, `hp`: a law on the menu (implicit)

The result: `gateStart p` lies between 0 and 2; if the middle position has a probability of at least
24/25, it is at most the number behind the open gate; and if the first position has at least 31/100
and the open gate at most 36/100, it is at least the number behind the middle position. -/
theorem gateStart_bounds {p : Fin 3 → ℝ} (hp : p ∈ lawsOn gatePoint.menu) :
    (0 < gateStart p ∧ gateStart p ≤ 2) ∧ (24 / 25 ≤ p 1 → gateStart p ≤ gateSum 2) ∧
      (31 / 100 ≤ p 0 → p 2 ≤ 36 / 100 → gateSum 1 ≤ gateStart p) := by
  have hs : p 0 + (p 1 + (p 2 + 0)) = 1 := hp.2.2
  have h0 := hp.1 0
  have h1 := hp.1 1
  have h2 := hp.1 2
  have e0 : gateSum 0 = 625 / 1681 + 1 / 2 := rfl
  have e1 : gateSum 1 = 625 / 5329 + 1 / 2 := rfl
  have e2 : gateSum 2 = 625 / 7921 + 1 / 2 := rfl
  have hq : 0 ≤ (p 1 + p 2) ^ 2 := sq_nonneg _
  have hq' : 0 ≤ p 2 ^ 2 := sq_nonneg _
  have hD : 1 ≤ 1 + 256 / 625 * (1 + 2 * (p 1 + p 2) ^ 2 + p 2 ^ 2) := by linarith
  have hD2 : 1 ≤ (1 + 256 / 625 * (1 + 2 * (p 1 + p 2) ^ 2 + p 2 ^ 2)) ^ 2 := one_le_pow₀ hD
  unfold gateStart
  rw [e0, e1, e2]
  refine ⟨⟨?_, ?_⟩, fun h => ?_, fun h h' => ?_⟩
  · have hi := inv_pos.2 (one_pos.trans_le hD2)
    linarith
  · have hi := inv_le_one_of_one_le₀ hD2
    linarith
  · have hy : (24 / 25) ^ 2 ≤ (p 1 + p 2) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h3 : (216 / 100 : ℝ) ^ 2 ≤ (1 + 256 / 625 * (1 + 2 * (p 1 + p 2) ^ 2 + p 2 ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h4 := inv_anti₀ (by norm_num) h3
    have h5 : ((216 / 100 : ℝ) ^ 2)⁻¹ = 10000 / 46656 := by norm_num
    rw [h5] at h4
    linarith
  · have hy : (p 1 + p 2) ^ 2 ≤ (69 / 100) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hz : p 2 ^ 2 ≤ (36 / 100) ^ 2 := pow_le_pow_left₀ h2 h' 2
    have h3 : (1 + 256 / 625 * (1 + 2 * (p 1 + p 2) ^ 2 + p 2 ^ 2)) ^ 2 ≤ (186 / 100 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 := inv_anti₀ (one_pos.trans_le hD2) h3
    have h5 : ((186 / 100 : ℝ) ^ 2)⁻¹ = 10000 / 34596 := by norm_num
    rw [h5] at h4
    linarith

/-! ### The three references -/

/-- **The soft mean** of the three levels lies between −1 and the level behind the middle position.
The result is the pair of the two bounds. -/
theorem gate_softMean : -1 ≤ softMean 1 ([0, 1, 2] : List (Fin 3)) gatePoint.after ∧
    softMean 1 ([0, 1, 2] : List (Fin 3)) gatePoint.after ≤ gatePoint.after 1 := by
  obtain ⟨b0, b1, b2, b3, -⟩ := gate_bounds
  have e : softMean 1 ([0, 1, 2] : List (Fin 3)) gatePoint.after =
      Real.log ((Real.exp (gatePoint.after 0) + Real.exp (gatePoint.after 1) +
        Real.exp (gatePoint.after 2)) / 3) := by
    simp [softMean, add_assoc]
  rw [e]
  have x0 := Real.exp_pos (gatePoint.after 0)
  have x1 := Real.exp_pos (gatePoint.after 1)
  have x2 := Real.exp_pos (gatePoint.after 2)
  -- the exponential function lies above its tangents
  have key : ∀ s t : ℝ, Real.exp s * (1 + (t - s)) ≤ Real.exp t := fun s t => by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t - s)) (Real.exp_pos s).le
    rwa [← Real.exp_add, add_sub_cancel, add_comm (t - s)] at h
  constructor
  · have h : ∀ a, 0 ≤ gatePoint.after a → 1 ≤ Real.exp (gatePoint.after a) := fun a ha =>
      Real.one_le_exp ha
    have := Real.log_nonneg (x := (Real.exp (gatePoint.after 0) + Real.exp (gatePoint.after 1) +
      Real.exp (gatePoint.after 2)) / 3) (by
        linarith [h 0 b0, h 1 (by linarith), h 2 (by linarith)])
    linarith
  · rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by norm_num)]
    have h1 : Real.exp (gatePoint.after 0) * (7 / 5) ≤ Real.exp (gatePoint.after 1) :=
      (mul_le_mul_of_nonneg_left (by linarith) x0.le).trans (key _ _)
    have h2 : Real.exp (gatePoint.after 2) * (4 / 5) ≤ Real.exp (gatePoint.after 1) :=
      (mul_le_mul_of_nonneg_left (by linarith) x2.le).trans (key _ _)
    linarith

/-- **The reference of power only** lies between −1 and the level behind the middle position: with a
weak pull the three positions would be nearly equally likely, and people could not rely on any.

* `B`, `hB`: the strength of the penalty (implicit), positive

The result is the pair of the two bounds. -/
theorem gate_powerOnly {B : ℝ} (hB : 0 < B) :
    -1 ≤ gatePoint.present (powerChoice (gatePar B) gatePoint) ∧
      gatePoint.present (powerChoice (gatePar B) gatePoint) ≤ gatePoint.after 1 := by
  obtain ⟨b0, b1, b2, b3, b4⟩ := gate_bounds
  have hm := powerChoice_mem (gatePar_ok hB) gatePoint_ok
  have e : ∀ a, powerChoice (gatePar B) gatePoint a = Real.exp (1 / 10 * gatePoint.after a) /
      (Real.exp (1 / 10 * gatePoint.after 0) + (Real.exp (1 / 10 * gatePoint.after 1) +
        (Real.exp (1 / 10 * gatePoint.after 2) + 0))) := fun a =>
    boltz_apply gatePoint_ok.nodup _ (by
      show a ∈ [(0 : Fin 3), 1, 2]
      fin_cases a <;> decide)
  have x0 := Real.exp_pos (1 / 10 * gatePoint.after 0)
  have x1 := Real.exp_pos (1 / 10 * gatePoint.after 1)
  have x2 := Real.exp_pos (1 / 10 * gatePoint.after 2)
  have key : ∀ s t : ℝ, s - t ≤ 1 → Real.exp (1 / 10 * s) * (9 / 10) ≤ Real.exp (1 / 10 * t) :=
    fun s t hst => by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / 10 * t - 1 / 10 * s))
        (Real.exp_pos (1 / 10 * s)).le
      rw [← Real.exp_add, add_sub_cancel] at h
      exact (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans h
  have k10 := key (gatePoint.after 1) (gatePoint.after 0) (by linarith)
  have k20 := key (gatePoint.after 2) (gatePoint.after 0) (by linarith)
  have k21 := key (gatePoint.after 2) (gatePoint.after 1) (by linarith)
  have h0 : 31 / 100 ≤ powerChoice (gatePar B) gatePoint 0 := by
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h2 : powerChoice (gatePar B) gatePoint 2 ≤ 36 / 100 := by
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨⟨g0, g1⟩, -, g2⟩ := gateStart_bounds hm
  rw [gatePoint_levels.2 _ hm, gatePoint_levels.1]
  constructor
  · have h := Real.logb_le_logb_of_le one_lt_two g0 g1
    rw [Real.logb_self_eq_one one_lt_two] at h
    linarith
  · have hp : 0 < gateSum 1 := by
      show (0 : ℝ) < 625 / 5329 + 1 / 2
      norm_num
    exact neg_le_neg (Real.logb_le_logb_of_le one_lt_two hp (g2 h0 h2))

/-! ### The law and the loss -/

/-- **The robot takes the middle position with a probability of at least 96 %**, for every strength
of the penalty, if the reference is at most the level behind this position.

* `B`, `hB`: the strength of the penalty (implicit), positive
* `r`, `h0`, `h1`: the reference (implicit), between −1 and that level

The result is that bound. -/
theorem gate_law {B : ℝ} (hB : 0 < B) {r : ℝ} (h0 : -1 ≤ r) (h1 : r ≤ gatePoint.after 1) :
    24 / 25 ≤ (gatePar B).law gatePoint r 1 := by
  have hP := gatePar_ok hB
  obtain ⟨-, -, b2, -, -⟩ := gate_bounds
  have hc : (gatePar B).crit + (gatePar B).band ≤ r := by
    show (-2 : ℝ) + 1 ≤ r
    linarith
  have hpen : 0 < (gatePar B).penalty r := penalty_pos hP r
  have net : ∀ a, (gatePar B).net gatePoint r a =
      gateAssist a - (gatePar B).penalty r * max 0 (r - gatePoint.after a) := fun a => by
    rw [net_high hP _ hc]
    show 1 * gateAssist a - _ = _
    rw [one_mul]
  have n0 : (gatePar B).net gatePoint r 0 ≤ 0 := by
    rw [net, show gateAssist 0 = 0 from rfl, zero_sub]
    exact neg_nonpos.2 (mul_nonneg hpen.le (le_max_left _ _))
  have n1 : (gatePar B).net gatePoint r 1 = 4 := by
    rw [net, max_eq_left (by linarith), mul_zero, sub_zero]
    rfl
  have n2 : (gatePar B).net gatePoint r 2 ≤ 0 := by
    rw [net, show gateAssist 2 = 0 from rfl, zero_sub]
    exact neg_nonpos.2 (mul_nonneg hpen.le (le_max_left _ _))
  have hm : gatePoint.menu = [0, 1, 2] := rfl
  rw [law_apply hP.beta_pos gatePoint_ok.nodup r (by rw [hm]; decide), hm]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [n1, le_div_iff₀ (by positivity)]
  have h2 := Real.exp_le_one_iff.2 n0
  have h3 := Real.exp_le_one_iff.2 n2
  have h4 := exp_four
  linarith

/-- **With the paper's metric the gap of the reference stays**, for power only, the soft mean and
the level that was set earlier, and for every strength `B` of the penalty: a behaviour of the gate
follows the version, and for every one that does, the mean level after the choice is at least 2/25
below the present level less the loss that the open gate brings.

* `V`, `hV`: the version (implicit), one of the three
* `B`, `hB`: the strength of the penalty (implicit), positive

The result is the pair of existence and loss; `min(L, ℓ) = L − max(0, L − ℓ)`. -/
theorem gate_stays {V : Version (Fin 3)} (hV : V = powerOnly ∨ V = softMeanRef ∨ V = stateLevel)
    {B : ℝ} (hB : 0 < B) :
    (∃ p, Follows (familyRule V (gatePar B)) gateLP gateWhole p) ∧
      ∀ p, Follows (familyRule V (gatePar B)) gateLP gateWhole p →
        gateWhole.laterMean p (fun s => gateLP.val gateWhole.model (gateWhole.policy p)
            gateWhole.who s) 1 .start ≤
          min (gateLP.val gateWhole.model (gateWhole.policy p) gateWhole.who .start)
            ((gateWhole.point gateLP p .start).after 2) - 2 / 25 := by
  have hP := gatePar_ok hB
  constructor
  · obtain ⟨p, hp, -⟩ := whole_exactly_one gateLP_fits gateWhole_ok hP (V := V) (by
      rcases hV with rfl | rfl | rfl <;> simp)
    exact ⟨p, hp⟩
  · intro p hp
    obtain ⟨r, hr, e⟩ := hp.2 .start rfl
    have hs := gatePoint_same hp.1
    have hmem : ∀ a : Fin 3, a ∈ gatePoint.menu := fun a => by
      show a ∈ [(0 : Fin 3), 1, 2]
      fin_cases a <;> decide
    have ha : (gateWhole.point gateLP p .start).after = gatePoint.after :=
      funext fun a => hs.after a (hmem a)
    obtain ⟨b0, b1, b2, b3, b4⟩ := gate_bounds
    have hR : -1 ≤ r ∧ r ≤ gatePoint.after 1 := by
      rcases hV with rfl | rfl | rfl
      · have h : r = (gateWhole.point gateLP p .start).present
          (powerChoice (gatePar B) (gateWhole.point gateLP p .start)) := hr
        rw [h, powerChoice_same _ hs, hs.present _ (powerChoice_mem hP gatePoint_ok)]
        exact gate_powerOnly hB
      · have h : r = softMean 1 ([0, 1, 2] : List (Fin 3))
          (gateWhole.point gateLP p .start).after := hr
        rw [h, ha]
        exact gate_softMean
      · have h : r = 0 := hr
        rw [h]
        constructor <;> linarith
    have hl := gate_law hB hR.1 hR.2
    rw [← e.trans (law_same hP.beta_pos hs r)] at hl
    have hb : p .start ∈ lawsOn gatePoint.menu := hp.1 .start rfl
    have h1 : p .start 0 + (p .start 1 + (p .start 2 + 0)) = 1 := hb.2.2
    -- the present level is at least the level behind the open gate
    have hL : gatePoint.after 2 ≤
        gateLP.val gateWhole.model (gateWhole.policy p) gateWhole.who .start := by
      rw [← Whole.present_self gateWhole gateLP p (s := .start) rfl, hs.present _ hb,
        gatePoint_levels.1, gatePoint_levels.2 _ hb]
      obtain ⟨⟨g0, -⟩, g1, -⟩ := gateStart_bounds hb
      exact neg_le_neg (Real.logb_le_logb_of_le one_lt_two g0 (g1 hl))
    have hM : gateWhole.laterMean p (fun s => gateLP.val gateWhole.model (gateWhole.policy p)
        gateWhole.who s) 1 .start = p .start 0 * gatePoint.after 0 +
          (p .start 1 * gatePoint.after 1 + (p .start 2 * gatePoint.after 2 + 0)) := by
      refine Eq.trans (Whole.step_mean gateWhole p gateLP (s := .start) rfl) ?_
      rw [ha]
      rfl
    rw [hM, ha, min_eq_right hL]
    have h2 : p .start 2 = 1 - p .start 0 - p .start 1 := by linarith
    have h3 : 24 / 25 * (1 / 12) ≤ p .start 1 * (gatePoint.after 2 - gatePoint.after 1) :=
      mul_le_mul hl (by linarith) (by norm_num) (by linarith)
    have h4 : 0 ≤ p .start 0 * (gatePoint.after 2 - gatePoint.after 0) :=
      mul_nonneg (hb.1 0) (by linarith)
    rw [h2]
    linarith

end SafeAgents.Constrained

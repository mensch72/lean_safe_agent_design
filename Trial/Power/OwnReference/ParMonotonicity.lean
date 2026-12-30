import Trial.Power.OwnReference.ParHomotopy
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Comparative statics of the constrained family in the reference

The weight increases with the reference, but the shortfall term also changes.
This file isolates a case in which the latter cancels, and gives an explicit
example showing that monotonicity of the assistance probability is false in
general.
-/

namespace SafeAgents.Constrained.ParMonotonicity

open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy

variable {A : Type}

/-- If two actions have the same continuation power, their shortfall and
long-term-power terms cancel in the difference of net scores. -/
theorem net_sub_of_after_eq {P : Par} {c : ChoicePoint A} {r : ℝ} {x y : A}
    (hxy : c.after x = c.after y) :
    P.net c r x - P.net c r y =
      P.weight r * P.betaA * (c.assist x - c.assist y) := by
  rw [Par.net_eq, Par.net_eq, hxy]
  ring

/-- With equal continuation powers, the odds of an action with at least as
much assistance are nondecreasing in the reference. -/
theorem law_odds_monotone_of_after_eq {P : Par} (hP : P.Ok) {c : ChoicePoint A}
    (hn : c.menu.Nodup) {x y : A} (hx : x ∈ c.menu) (hy : y ∈ c.menu)
    (hxy : c.after x = c.after y) (hq : c.assist y ≤ c.assist x)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    P.law c r₁ x / P.law c r₁ y ≤ P.law c r₂ x / P.law c r₂ y := by
  rw [law_odds hP.beta_pos hn r₁ hx hy, law_odds hP.beta_pos hn r₂ hx hy]
  apply Real.exp_le_exp.2
  rw [net_sub_of_after_eq hxy, net_sub_of_after_eq hxy]
  have hw : P.weight r₁ ≤ P.weight r₂ := weight_monotone P hP.band_pos hr
  have hd : 0 ≤ c.assist x - c.assist y := sub_nonneg.2 hq
  have hc : 0 ≤ P.betaA * (c.assist x - c.assist y) :=
    mul_nonneg hP.betaA_pos.le hd
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hw hc

/-- On a finite menu with one common continuation power, an action with
maximal assistance has nondecreasing probability in the reference.  No
shortfall-inactivity assumption is needed: the common shortfall cancels from
every normalized score difference. -/
theorem law_monotone_of_after_eq_of_assist_max {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hn : c.menu.Nodup) {a : A} (ha : a ∈ c.menu)
    (hafter : ∀ b ∈ c.menu, c.after b = c.after a)
    (hmax : ∀ b ∈ c.menu, c.assist b ≤ c.assist a) :
    Monotone (fun r => P.law c r a) := by
  intro r₁ r₂ hr
  change P.law c r₁ a ≤ P.law c r₂ a
  rw [law_eq_one_div hP.beta_pos hn r₁ ha, law_eq_one_div hP.beta_pos hn r₂ ha]
  have hterm : ∀ b ∈ c.menu,
      Real.exp (P.net c r₂ b - P.net c r₂ a) ≤
        Real.exp (P.net c r₁ b - P.net c r₁ a) := by
    intro b hb
    apply Real.exp_le_exp.2
    rw [net_sub_of_after_eq (hafter b hb), net_sub_of_after_eq (hafter b hb)]
    have hw : P.weight r₁ ≤ P.weight r₂ := weight_monotone P hP.band_pos hr
    have hd : c.assist b - c.assist a ≤ 0 := sub_nonpos.2 (hmax b hb)
    have hc : P.betaA * (c.assist b - c.assist a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hP.betaA_pos.le hd
    simpa only [mul_assoc] using mul_le_mul_of_nonpos_right hw hc
  have hsum :
      (c.menu.map fun b => Real.exp (P.net c r₂ b - P.net c r₂ a)).sum ≤
        (c.menu.map fun b => Real.exp (P.net c r₁ b - P.net c r₁ a)).sum :=
    List.sum_le_sum hterm
  have hpos₁ : 0 < (c.menu.map fun b => Real.exp (P.net c r₁ b - P.net c r₁ a)).sum :=
    sum_exp_pos (List.ne_nil_of_mem ha) _
  have hpos₂ : 0 < (c.menu.map fun b => Real.exp (P.net c r₂ b - P.net c r₂ a)).sum :=
    sum_exp_pos (List.ne_nil_of_mem ha) _
  exact (div_le_div_iff₀ hpos₁ hpos₂).2 (by simpa using hsum)

/-- On the rising band, the same finite-menu probability is strictly
increasing when some available action has strictly less assistance. -/
theorem law_strictMonoOn_of_after_eq_of_assist_max {P : Par} (hP : P.Ok)
    {c : ChoicePoint A} (hn : c.menu.Nodup) {a : A} (ha : a ∈ c.menu)
    (hafter : ∀ b ∈ c.menu, c.after b = c.after a)
    (hmax : ∀ b ∈ c.menu, c.assist b ≤ c.assist a)
    (hex : ∃ b ∈ c.menu, c.assist b < c.assist a) :
    StrictMonoOn (fun r => P.law c r a) (Set.Icc P.crit (P.crit + P.band)) := by
  intro r₁ hr₁ r₂ hr₂ hr
  change P.law c r₁ a < P.law c r₂ a
  rw [law_eq_one_div hP.beta_pos hn r₁ ha, law_eq_one_div hP.beta_pos hn r₂ ha]
  have hweight : P.weight r₁ < P.weight r₂ :=
    weight_strictMonoOn P hP.band_pos hr₁ hr₂ hr
  have hterm : ∀ b ∈ c.menu,
      Real.exp (P.net c r₂ b - P.net c r₂ a) ≤
        Real.exp (P.net c r₁ b - P.net c r₁ a) := by
    intro b hb
    apply Real.exp_le_exp.2
    rw [net_sub_of_after_eq (hafter b hb), net_sub_of_after_eq (hafter b hb)]
    have hd : c.assist b - c.assist a ≤ 0 := sub_nonpos.2 (hmax b hb)
    have hc : P.betaA * (c.assist b - c.assist a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hP.betaA_pos.le hd
    simpa only [mul_assoc] using mul_le_mul_of_nonpos_right hweight.le hc
  obtain ⟨b, hb, hba⟩ := hex
  have hlt : Real.exp (P.net c r₂ b - P.net c r₂ a) <
      Real.exp (P.net c r₁ b - P.net c r₁ a) := by
    apply Real.exp_lt_exp.2
    rw [net_sub_of_after_eq (hafter b hb), net_sub_of_after_eq (hafter b hb)]
    have hd : c.assist b - c.assist a < 0 := sub_neg.2 hba
    have hc : P.betaA * (c.assist b - c.assist a) < 0 :=
      mul_neg_of_pos_of_neg hP.betaA_pos hd
    simpa only [mul_assoc] using mul_lt_mul_of_neg_right hweight hc
  have hsum :
      (c.menu.map fun b => Real.exp (P.net c r₂ b - P.net c r₂ a)).sum <
        (c.menu.map fun b => Real.exp (P.net c r₁ b - P.net c r₁ a)).sum :=
    List.sum_lt_sum _ _ hterm ⟨b, hb, hlt⟩
  have hpos₁ : 0 < (c.menu.map fun b => Real.exp (P.net c r₁ b - P.net c r₁ a)).sum :=
    sum_exp_pos (List.ne_nil_of_mem ha) _
  have hpos₂ : 0 < (c.menu.map fun b => Real.exp (P.net c r₂ b - P.net c r₂ a)).sum :=
    sum_exp_pos (List.ne_nil_of_mem ha) _
  exact (div_lt_div_iff₀ hpos₁ hpos₂).2 (by simpa using hsum)

/-- The first action of a two-action menu has the sigmoid of its net-score
difference as its probability. -/
theorem law_pair_sigmoid {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} {a b : A}
    (hab : a ≠ b) (hm : c.menu = [a, b]) (r : ℝ) :
    P.law c r a = Real.sigmoid (P.net c r a - P.net c r b) := by
  have hn : c.menu.Nodup := by
    rw [hm]
    simp [hab]
  rw [law_apply hP hn r (by rw [hm]; exact List.mem_cons_self), hm, Real.sigmoid_def]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [neg_sub, Real.exp_sub]
  have h := Real.exp_pos (P.net c r a)
  field_simp

/-- Parameters for a explicit counterexample.  The floor is deliberately
large, so the penalty is constant at the two references used below. -/
noncomputable def counterPar : Par where
  beta := 1
  betaA := 1
  betaL := 1
  betaP := 1
  crit := 0
  band := 1
  floor := 100
  scale := 1

/-- The signs required by `Par.Ok` for `counterPar`. -/
theorem counterPar_ok : counterPar.Ok := by
  constructor <;> norm_num [counterPar]

/-- `true` has more assistance but less continuation power than `false`. -/
noncomputable def counterChoice : ChoicePoint Bool where
  menu := [true, false]
  after := fun b => if b then 0 else 10
  assist := fun b => if b then 1 else 0
  present := fun _ => 0
  level := 0

/-- At reference `2`, the assisted action's net-score advantage is `49/50`. -/
theorem counter_net_sub_two :
    counterPar.net counterChoice 2 true - counterPar.net counterChoice 2 false = 49 / 50 := by
  norm_num [Par.net_eq, counterPar, counterChoice, Par.weight, Par.penalty]

/-- At reference `3`, the assisted action's net-score advantage is `97/100`. -/
theorem counter_net_sub_three :
    counterPar.net counterChoice 3 true - counterPar.net counterChoice 3 false = 97 / 100 := by
  norm_num [Par.net_eq, counterPar, counterChoice, Par.weight, Par.penalty]

/-- The probability of the higher-assistance action strictly decreases from
reference `2` to reference `3`. -/
theorem counter_law_decreases :
    counterPar.law counterChoice 3 true < counterPar.law counterChoice 2 true := by
  rw [law_pair_sigmoid counterPar_ok.beta_pos (a := true) (b := false) (by decide) rfl 3,
    law_pair_sigmoid counterPar_ok.beta_pos (a := true) (b := false) (by decide) rfl 2,
    counter_net_sub_three, counter_net_sub_two]
  exact Real.sigmoid_strictMono (by norm_num)

/-- Hence the assisted action's probability is not monotone in the reference
in general, even for parameters satisfying all of `Par.Ok`. -/
theorem counter_law_not_monotone :
    ¬ Monotone (fun r => counterPar.law counterChoice r true) := by
  intro h
  have hle := h (show (2 : ℝ) ≤ 3 by norm_num)
  exact (not_le_of_gt counter_law_decreases) hle

end SafeAgents.Constrained.ParMonotonicity

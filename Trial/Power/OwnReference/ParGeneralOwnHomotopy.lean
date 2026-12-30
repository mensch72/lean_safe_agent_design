import SafeAgents.Rules.ConstrainedExist
import Trial.Power.OwnReference.ParContinuity
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.Connected.Clopen

/-!
# General own-reference strength homotopies and a least-branch jump

For an arbitrary constrained rule, simultaneous scaling of the two strengths gives a
closed own-reference graph with compact nonempty fibres, including at scale zero.  The
second part gives an explicit valid family for which the least own-reference selection
jumps at scale zero and the connected component through the zero-scale least solution
projects only to `{0}`, although the whole graph projects onto `Ici 0`.
-/

namespace SafeAgents.Constrained.ParGeneralOwnHomotopy

open Set Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy

variable {A : Type}

/-- Scale the assistance and long-term-power strengths by a common factor. -/
def parScale (P : Par) (t : ℝ) : Par :=
  P.withStrengths (t * P.betaA) (t * P.betaP)

/-- The complete own-reference graph over nonnegative common strength scales. -/
def parOwnGraph (P : Par) (c : ChoicePoint A) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ own (parScale P p.1) c p.2}

/-- Positive scales preserve all the sign conditions. -/
theorem parScale_ok {P : Par} (hP : P.Ok) {t : ℝ} (ht : 0 < t) : (parScale P t).Ok := by
  exact ⟨hP.beta_pos, mul_pos ht hP.betaA_pos, hP.betaL_pos, mul_pos ht hP.betaP_pos,
    hP.band_pos, hP.floor_pos, hP.scale_pos⟩

/-- Joint continuity of the law in the common scale and the reference. -/
theorem continuous_parScale_law {P : Par} (hbeta : 0 < P.beta) (hfloor : 0 < P.floor)
    (c : ChoicePoint A) (hl : c.menu ≠ []) (hn : c.menu.Nodup) :
    Continuous fun z : ℝ × ℝ => fun a => (parScale P z.1).law c z.2 a := by
  have hmap : Continuous fun z : ℝ × ℝ =>
      (z.2, z.1 * P.betaA, z.1 * P.betaP) :=
    continuous_snd.prodMk
      ((continuous_fst.mul continuous_const).prodMk (continuous_fst.mul continuous_const))
  have h := (continuous_law_strengths hbeta hfloor c hl hn).comp hmap
  exact h.congr fun z => by funext a; rfl

/-- Joint continuity of the present long-term power in scale and reference. -/
theorem continuous_present_parScale_law {P : Par} (hbeta : 0 < P.beta)
    (hfloor : 0 < P.floor) {c : ChoicePoint A} (hc : c.Ok) :
    Continuous fun z : ℝ × ℝ => c.present ((parScale P z.1).law c z.2) := by
  apply hc.cont.comp_continuous (continuous_parScale_law hbeta hfloor c hc.ne_nil hc.nodup)
  intro z
  apply law_mem (P := parScale P z.1) ?_ hc.ne_nil hc.nodup z.2
  simpa only [parScale, Par.withStrengths] using hbeta

/-- Own-reference existence needs only positive soft-max sharpness and floor, not positive
assistance and power strengths.  In particular it applies at common scale zero. -/
theorem own_exists_of_beta_floor_pos {P : Par} (hbeta : 0 < P.beta) (hfloor : 0 < P.floor)
    {c : ChoicePoint A} (hc : c.Ok) : ∃ r, own P c r := by
  obtain ⟨m, M, h⟩ := present_bounded hc
  have hcont : Continuous fun r => c.present (P.law c r) :=
    hc.cont.comp_continuous
      (continuous_law_ref_of_floor_pos hbeta hfloor c hc.ne_nil hc.nodup)
      fun r => law_mem hbeta hc.ne_nil hc.nodup r
  have hb : ∀ r, m ≤ c.present (P.law c r) ∧ c.present (P.law c r) ≤ M := fun r =>
    h _ (law_mem hbeta hc.ne_nil hc.nodup r)
  obtain ⟨r, -, hr⟩ := exists_mem_Icc_isFixedPt (a := m) (b := M)
    hcont.continuousOn ((hb 0).1.trans (hb 0).2) (hb m).1 (hb M).2
  exact ⟨r, hr⟩

/-- The own-reference fibre is compact under the same weak hypotheses. -/
theorem isCompact_own_of_beta_floor_pos {P : Par} (hbeta : 0 < P.beta)
    (hfloor : 0 < P.floor) {c : ChoicePoint A} (hc : c.Ok) :
    IsCompact {r | own P c r} := by
  obtain ⟨m, M, h⟩ := present_bounded hc
  have hcont : Continuous fun r => c.present (P.law c r) :=
    hc.cont.comp_continuous
      (continuous_law_ref_of_floor_pos hbeta hfloor c hc.ne_nil hc.nodup)
      fun r => law_mem hbeta hc.ne_nil hc.nodup r
  refine isCompact_Icc.of_isClosed_subset (s := Icc m M)
    (isClosed_eq hcont continuous_id) fun r hr => ?_
  have hb := h _ (law_mem hbeta hc.ne_nil hc.nodup r)
  rw [show c.present (P.law c r) = r from hr] at hb
  exact hb

/-- A least own reference exists even when one or both scaled strengths vanish. -/
theorem ownLeast_exists_of_beta_floor_pos {P : Par} (hbeta : 0 < P.beta)
    (hfloor : 0 < P.floor) {c : ChoicePoint A} (hc : c.Ok) :
    ∃ r, ownLeast P c r :=
  (isCompact_own_of_beta_floor_pos hbeta hfloor hc).exists_isLeast
    (own_exists_of_beta_floor_pos hbeta hfloor hc)

/-- A greatest own reference exists even when one or both scaled strengths vanish. -/
theorem ownGreatest_exists_of_beta_floor_pos {P : Par} (hbeta : 0 < P.beta)
    (hfloor : 0 < P.floor) {c : ChoicePoint A} (hc : c.Ok) :
    ∃ r, ownGreatest P c r :=
  (isCompact_own_of_beta_floor_pos hbeta hfloor hc).exists_isGreatest
    (own_exists_of_beta_floor_pos hbeta hfloor hc)

/-- Every scaled fibre is compact, including the zero-scale fibre. -/
theorem isCompact_parScale_own {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok)
    (t : ℝ) : IsCompact {r | own (parScale P t) c r} := by
  exact isCompact_own_of_beta_floor_pos (P := parScale P t)
    (by simpa only [parScale, Par.withStrengths] using hP.beta_pos)
    (by simpa only [parScale, Par.withStrengths] using hP.floor_pos) hc

/-- Every nonnegative scale has an own reference. -/
theorem parScale_own_exists {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok)
    (t : ℝ) : ∃ r, own (parScale P t) c r := by
  exact own_exists_of_beta_floor_pos (P := parScale P t)
    (by simpa only [parScale, Par.withStrengths] using hP.beta_pos)
    (by simpa only [parScale, Par.withStrengths] using hP.floor_pos) hc

/-- The complete nonnegative-scale own-reference graph is closed. -/
theorem isClosed_parOwnGraph {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) :
    IsClosed (parOwnGraph P c) := by
  rw [show parOwnGraph P c = {p : ℝ × ℝ | 0 ≤ p.1} ∩
      {p : ℝ × ℝ | c.present ((parScale P p.1).law c p.2) = p.2} by
    ext p
    simp only [parOwnGraph, own, mem_setOf_eq, mem_inter_iff]]
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_eq (continuous_present_parScale_law hP.beta_pos hP.floor_pos hc) continuous_snd)

/-- Although connectedness can fail, the whole graph projects onto every nonnegative scale. -/
theorem fst_parOwnGraph {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) :
    Prod.fst '' parOwnGraph P c = Ici 0 := by
  ext t
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp.1
  · intro ht
    obtain ⟨r, hr⟩ := parScale_own_exists hP hc t
    exact ⟨(t, r), ⟨ht, hr⟩, rfl⟩

end SafeAgents.Constrained.ParGeneralOwnHomotopy

namespace SafeAgents.Constrained.ParGeneralOwnHomotopy

/-- Parameters for the explicit least-branch jump. -/
noncomputable def jumpPar : Par where
  beta := 1
  betaA := 1
  betaL := 1
  betaP := 1 / 8
  crit := 0
  band := 1
  floor := 1
  scale := 1

/-- The jump parameters satisfy all the usual sign conditions. -/
theorem jumpPar_ok : jumpPar.Ok := by
  constructor <;> norm_num [jumpPar]

/-- A two-action choice point whose present level is affine in the probability of `true`. -/
noncomputable def jumpPoint : ChoicePoint Bool where
  menu := [true, false]
  after := fun a => if a then 0 else -8
  assist := fun _ => 0
  present := fun p => 8 * p true - 12
  level := 0

/-- The explicit choice point is valid. -/
theorem jumpPoint_ok : jumpPoint.Ok where
  ne_nil := by simp [jumpPoint]
  nodup := by decide
  cont := by
    change ContinuousOn (fun p : Bool → ℝ => 8 * p true - 12) (lawsOn jumpPoint.menu)
    fun_prop

/-- The common-strength family used in the counterexample. -/
noncomputable def jumpFamily (t : ℝ) : Par := parScale jumpPar t

/-- Its complete nonnegative-scale own-reference graph. -/
noncomputable def jumpGraph : Set (ℝ × ℝ) := parOwnGraph jumpPar jumpPoint

/-- The soft-max sharpness stays positive at every scale, including zero. -/
theorem jumpFamily_beta_pos (t : ℝ) : 0 < (jumpFamily t).beta := by
  norm_num [jumpFamily, parScale, jumpPar, Par.withStrengths]

/-- The penalty floor stays positive at every scale. -/
theorem jumpFamily_floor_pos (t : ℝ) : 0 < (jumpFamily t).floor := by
  norm_num [jumpFamily, parScale, jumpPar, Par.withStrengths]

/-- At a nonpositive reference the assistance weight vanishes. -/
theorem jump_weight {t r : ℝ} (hr : r ≤ 0) : (jumpFamily t).weight r = 0 := by
  rw [Par.weight]
  change min 1 (max 0 ((r - 0) / 1)) = 0
  rw [sub_zero, div_one, max_eq_left hr, min_eq_right zero_le_one]

/-- At a nonpositive reference the penalty is one. -/
theorem jump_penalty {t r : ℝ} (hr : r ≤ 0) : (jumpFamily t).penalty r = 1 := by
  rw [Par.penalty]
  change 1 * 1 / max (r - 0) 1 = 1
  rw [sub_zero, max_eq_right (by linarith : r ≤ 1)]
  norm_num

/-- Between the two continuation levels, the net-score difference is `r + 8 + t`. -/
theorem jump_net_sub {t r : ℝ} (hr8 : -8 ≤ r) (hr0 : r ≤ 0) :
    (jumpFamily t).net jumpPoint r true - (jumpFamily t).net jumpPoint r false = r + 8 + t := by
  rw [Par.net_eq, Par.net_eq, jump_weight hr0, jump_penalty hr0]
  simp only [jumpPoint, jumpFamily, parScale, jumpPar, Par.withStrengths,
    Bool.false_eq_true, ite_true, ite_false, sub_zero, sub_neg_eq_add,
    max_eq_left hr0, max_eq_right (by linarith : 0 ≤ r + 8)]
  ring

/-- Below both continuation levels, the net-score difference is just `t`. -/
theorem jump_net_sub_of_le_neg_eight {t r : ℝ} (hr : r ≤ -8) :
    (jumpFamily t).net jumpPoint r true - (jumpFamily t).net jumpPoint r false = t := by
  have hr0 : r ≤ 0 := by linarith
  rw [Par.net_eq, Par.net_eq, jump_weight hr0, jump_penalty hr0]
  simp only [jumpPoint, jumpFamily, parScale, jumpPar, Par.withStrengths,
    Bool.false_eq_true, ite_true, ite_false, sub_zero, sub_neg_eq_add,
    max_eq_left hr0, max_eq_left (by linarith : r + 8 ≤ 0)]
  ring

/-- The probability of `true` between the continuation levels. -/
theorem jump_law_true {t r : ℝ} (hr8 : -8 ≤ r) (hr0 : r ≤ 0) :
    (jumpFamily t).law jumpPoint r true = Real.sigmoid (r + 8 + t) := by
  rw [law_two (a := true) (b := false) (jumpFamily_beta_pos t) (by decide) rfl r,
    jump_net_sub hr8 hr0]

/-- The probability of `true` below both continuation levels. -/
theorem jump_law_true_of_le_neg_eight {t r : ℝ} (hr : r ≤ -8) :
    (jumpFamily t).law jumpPoint r true = Real.sigmoid t := by
  rw [law_two (a := true) (b := false) (jumpFamily_beta_pos t) (by decide) rfl r,
    jump_net_sub_of_le_neg_eight hr]

/-- In the middle region the own equation is exactly
`r + 8 = 8 * (sigmoid (r + 8 + t) - 1/2)`. -/
theorem jump_own_iff_of_bounds {t r : ℝ} (hr8 : -8 ≤ r) (hr0 : r ≤ 0) :
    own (jumpFamily t) jumpPoint r ↔
      r + 8 = 8 * (Real.sigmoid (r + 8 + t) - 1 / 2) := by
  change 8 * (jumpFamily t).law jumpPoint r true - 12 = r ↔ _
  rw [jump_law_true hr8 hr0]
  constructor <;> intro h <;> linarith

end SafeAgents.Constrained.ParGeneralOwnHomotopy

namespace SafeAgents.Constrained.ParGeneralOwnHomotopy

/-- Every own reference at a nonnegative scale lies between `-8` and `-4`. -/
theorem jump_own_bounds {t r : ℝ} (ht : 0 ≤ t) (h : own (jumpFamily t) jumpPoint r) :
    -8 ≤ r ∧ r ≤ -4 := by
  have hmem := law_mem (jumpFamily_beta_pos t) jumpPoint_ok.ne_nil jumpPoint_ok.nodup r
  have hp0 := hmem.1 true
  have hp1 := lawsOn_le_one hmem true
  change 8 * (jumpFamily t).law jumpPoint r true - 12 = r at h
  have hr4 : r ≤ -4 := by linarith
  have hr0 : r ≤ 0 := by linarith
  by_cases hr8 : -8 ≤ r
  · exact ⟨hr8, hr4⟩
  · have hrle : r ≤ -8 := by linarith
    rw [jump_law_true_of_le_neg_eight hrle] at h
    have hs0 : Real.sigmoid (0 : ℝ) = 1 / 2 := by norm_num [Real.sigmoid_zero]
    have hs : (1 / 2 : ℝ) ≤ Real.sigmoid t := by
      rw [← hs0]
      exact Real.sigmoid_le ht
    linarith

/-- Every nonnegative scale has an own reference in the explicit example. -/
theorem jump_own_exists {t : ℝ} (ht : 0 ≤ t) : ∃ r, own (jumpFamily t) jumpPoint r := by
  let f : ℝ → ℝ := fun v => 8 * (Real.sigmoid (v + t) - 1 / 2)
  have hcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hs0 : Real.sigmoid (0 : ℝ) = 1 / 2 := by norm_num [Real.sigmoid_zero]
  have hf0 : 0 ≤ f 0 := by
    have hs : Real.sigmoid 0 ≤ Real.sigmoid (0 + t) :=
      Real.sigmoid_le (by linarith)
    rw [hs0] at hs
    dsimp [f]
    linarith
  have hf4 : f 4 ≤ 4 := by
    have hs := Real.sigmoid_lt_one (4 + t)
    dsimp [f]
    linarith
  obtain ⟨v, hv, hfv⟩ := exists_mem_Icc_isFixedPt (f := f) (a := 0) (b := 4)
    hcont.continuousOn (by norm_num) hf0 hf4
  have hr8 : -8 ≤ v - 8 := by linarith [hv.1]
  have hr0 : v - 8 ≤ 0 := by linarith [hv.2]
  refine ⟨v - 8, (jump_own_iff_of_bounds hr8 hr0).2 ?_⟩
  have hfv' : v = f v := hfv.symm
  dsimp [f] at hfv'
  convert hfv' using 1 <;> ring

/-- The point `(0, -8)` is an own-reference graph point. -/
theorem jump_zero_own : own (jumpFamily 0) jumpPoint (-8) := by
  apply (jump_own_iff_of_bounds (t := 0) (r := -8) (by norm_num) (by norm_num)).2
  norm_num [Real.sigmoid_zero]

/-- The zero-scale graph point. -/
theorem jump_zero_mem : (0, -8) ∈ jumpGraph := by
  exact ⟨le_rfl, jump_zero_own⟩

/-- A strict elementary lower bound for the sigmoid near zero. -/
theorem lt_eight_sigmoid_sub_half {x : ℝ} (hx0 : 0 < x) (hx2 : x < 2) :
    x < 8 * (Real.sigmoid x - 1 / 2) := by
  have hx1 : 0 < 1 + x := by linarith
  have hexp : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos x) hx1).2 (by simpa [add_comm] using Real.add_one_le_exp x)
  have hden : 1 + Real.exp (-x) ≤ 1 + (1 + x)⁻¹ := by linarith
  have hinv := one_div_le_one_div_of_le (by positivity : 0 < 1 + Real.exp (-x)) hden
  have hleft : 1 / (1 + (1 + x)⁻¹) = (x + 1) / (x + 2) := by
    field_simp [ne_of_gt hx1, show x + 2 ≠ 0 by linarith]
    <;> ring
  rw [hleft] at hinv
  have hlower : (x + 1) / (x + 2) ≤ Real.sigmoid x := by
    simpa only [Real.sigmoid_def, one_div] using hinv
  have hrat : x < 8 * ((x + 1) / (x + 2) - 1 / 2) := by
    rw [show 8 * ((x + 1) / (x + 2) - 1 / 2) = 4 * x / (x + 2) by
      field_simp [show x + 2 ≠ 0 by linarith]
      <;> ring]
    rw [lt_div_iff₀ (by linarith : 0 < x + 2)]
    nlinarith [mul_pos hx0 (sub_pos.mpr hx2)]
  linarith

end SafeAgents.Constrained.ParGeneralOwnHomotopy

namespace SafeAgents.Constrained.ParGeneralOwnHomotopy

/-- An open neighbourhood of `(0, -8)` meets the complete graph at that point only. -/
theorem jumpGraph_isolation :
    (Set.Iio (1 : ℝ) ×ˢ Set.Ioo (-9) (-7)) ∩ jumpGraph = {(0, -8)} := by
  ext p
  rcases p with ⟨t, r⟩
  constructor
  · rintro ⟨⟨ht1, hr9, hr7⟩, ht0, hown⟩
    simp only [Set.mem_Iio, Set.mem_Ioo, Prod.fst, Prod.snd] at ht1 hr9 hr7 ht0
    have hb := jump_own_bounds ht0 hown
    have hr0 : r ≤ 0 := by linarith [hb.2]
    have heq := (jump_own_iff_of_bounds (t := t) (r := r) hb.1 hr0).1 hown
    by_cases hx : r + 8 + t = 0
    · have ht : t = 0 := by linarith [hb.1]
      have hr : r = -8 := by linarith
      subst t
      subst r
      simp
    · have hxpos : 0 < r + 8 + t := by
        have hnonneg : 0 ≤ r + 8 + t := by linarith [hb.1]
        exact lt_of_le_of_ne hnonneg (Ne.symm hx)
      have hx2 : r + 8 + t < 2 := by linarith
      have hs := lt_eight_sigmoid_sub_half hxpos hx2
      rw [← heq] at hs
      linarith
  · intro h
    rw [Set.mem_singleton_iff] at h
    have ht : t = 0 := congrArg Prod.fst h
    have hr : r = -8 := congrArg Prod.snd h
    subst t
    subst r
    exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, jump_zero_mem⟩

end SafeAgents.Constrained.ParGeneralOwnHomotopy

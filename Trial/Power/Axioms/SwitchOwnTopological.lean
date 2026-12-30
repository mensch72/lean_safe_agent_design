import Trial.Power.Axioms.TwoRatesFunctionalRules
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Basic

/-!
# Topological fixed-point lemmas for a scalar own-reference rule

The exponent gap is `C₁ - C₀`, where `Cₐ = max 0 (Aₐ - M x)` and `A₀`, `A₁`
are the continuation measures after the first and second actions.  This is the
sign obtained from the softmax score `-b * Cₐ` for the probability of the
second action.  The connected-component theorem below makes its monotonicity
and one-sided fixed-point hypotheses explicit.
-/

namespace SafeAgents.SwitchOwnTopological

open Filter Set
open scoped Topology

/-- The truncated own-reference charge of one action. -/
noncomputable def charge (A M : ℝ) : ℝ := max 0 (A - M)

/-- The exponent gap for the probability of action `1`: charge `1` minus charge `0`. -/
noncomputable def delta (A₀ A₁ : ℝ) (M : ℝ → ℝ) (x : ℝ) : ℝ :=
  charge A₁ (M x) - charge A₀ (M x)

/-- The scalar softmax map for the probability of action `1`. -/
noncomputable def next (b A₀ A₁ : ℝ) (M : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / (1 + Real.exp (b * delta A₀ A₁ M x))

/-- A scalar own-reference fixed point. -/
def FixedPoint (b A₀ A₁ : ℝ) (M : ℝ → ℝ) (x : ℝ) : Prop :=
  x = next b A₀ A₁ M x

/-- The bounded fixed-point graph on nonnegative strengths and probabilities at least `1/2`. -/
def graph (A₀ A₁ : ℝ) (M : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 1 / 2 ≤ p.2 ∧ p.2 ≤ 1 ∧ FixedPoint p.1 A₀ A₁ M p.2}

/-- The charge and exponent gap are continuous wherever the own reference is. -/
theorem continuousOn_delta {A₀ A₁ : ℝ} {M : ℝ → ℝ} {s : Set ℝ}
    (hM : ContinuousOn M s) : ContinuousOn (delta A₀ A₁ M) s := by
  have h₀ : ContinuousOn (fun x => charge A₀ (M x)) s := by
    simpa only [charge, Pi.sub_apply] using
      (continuousOn_const (s := s) (c := (0 : ℝ))).sup (continuousOn_const.sub hM)
  have h₁ : ContinuousOn (fun x => charge A₁ (M x)) s := by
    simpa only [charge, Pi.sub_apply] using
      (continuousOn_const (s := s) (c := (0 : ℝ))).sup (continuousOn_const.sub hM)
  exact h₁.sub h₀

/-- Joint continuity of the scalar softmax map in strength and probability. -/
theorem continuous_next {A₀ A₁ : ℝ} {M : ℝ → ℝ} (hM : Continuous M) :
    Continuous (fun p : ℝ × ℝ => next p.1 A₀ A₁ M p.2) := by
  have hδ : Continuous (fun p : ℝ × ℝ => delta A₀ A₁ M p.2) := by
    exact (continuous_const.max (continuous_const.sub (hM.comp continuous_snd))).sub
      (continuous_const.max (continuous_const.sub (hM.comp continuous_snd)))
  exact continuous_const.div (continuous_const.add (continuous_fst.mul hδ).rexp)
    (fun p => (by positivity : 0 < 1 + Real.exp (p.1 * delta A₀ A₁ M p.2)).ne')

/-- Continuity of the scalar softmax map in `x` on a set where `M` is continuous. -/
theorem continuousOn_next {b A₀ A₁ : ℝ} {M : ℝ → ℝ} {s : Set ℝ}
    (hM : ContinuousOn M s) : ContinuousOn (next b A₀ A₁ M) s := by
  exact continuousOn_const.div
    (continuousOn_const.add (continuousOn_const.mul (continuousOn_delta hM)).rexp)
    (fun x _ => (by positivity : 0 < 1 + Real.exp (b * delta A₀ A₁ M x)).ne')

/-- The scalar softmax map always lies strictly between zero and one. -/
theorem next_pos (b A₀ A₁ : ℝ) (M : ℝ → ℝ) (x : ℝ) : 0 < next b A₀ A₁ M x := by
  unfold next
  positivity

/-- The scalar softmax map always lies strictly below one. -/
theorem next_lt_one (b A₀ A₁ : ℝ) (M : ℝ → ℝ) (x : ℝ) : next b A₀ A₁ M x < 1 := by
  unfold next
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (b * delta A₀ A₁ M x)]

/-- Fixed points lie strictly between zero and one. -/
theorem fixedPoint_bounds {b A₀ A₁ x : ℝ} {M : ℝ → ℝ}
    (h : FixedPoint b A₀ A₁ M x) : 0 < x ∧ x < 1 := by
  change x = next b A₀ A₁ M x at h
  rw [h]
  exact ⟨next_pos _ _ _ _ _, next_lt_one _ _ _ _ _⟩

/-- At zero strength the scalar map is exactly one half. -/
theorem next_zero_strength (A₀ A₁ : ℝ) (M : ℝ → ℝ) (x : ℝ) :
    next 0 A₀ A₁ M x = 1 / 2 := by
  norm_num [next]

/-- At zero strength the unique fixed point is one half. -/
theorem fixedPoint_zero_strength_iff {A₀ A₁ x : ℝ} {M : ℝ → ℝ} :
    FixedPoint 0 A₀ A₁ M x ↔ x = 1 / 2 := by
  rw [FixedPoint, next_zero_strength]

/-- A continuous scalar own-reference map has a fixed point in `[0,1]` for every strength. -/
theorem exists_fixedPoint {b A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hM : ContinuousOn M (Icc 0 1)) : ∃ x ∈ Icc (0 : ℝ) 1, FixedPoint b A₀ A₁ M x := by
  obtain ⟨x, hx, hfix⟩ := exists_mem_Icc_isFixedPt (continuousOn_next hM)
    (show (0 : ℝ) ≤ 1 by norm_num) (next_pos _ _ _ _ _).le (next_lt_one _ _ _ _ _).le
  exact ⟨x, hx, hfix.symm⟩

/-- If the exponent gap is nonpositive and `b ≥ 0`, the map returns at least one half. -/
theorem half_le_next {b A₀ A₁ x : ℝ} {M : ℝ → ℝ} (hb : 0 ≤ b)
    (hδ : delta A₀ A₁ M x ≤ 0) : 1 / 2 ≤ next b A₀ A₁ M x := by
  have harg : b * delta A₀ A₁ M x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hδ
  have hexp : Real.exp (b * delta A₀ A₁ M x) ≤ 1 := by
    simpa using Real.exp_le_one_iff.2 harg
  unfold next
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Under a nonpositive exponent gap, every nonnegative-strength fixed point is at least one half. -/
theorem half_le_of_fixedPoint {b A₀ A₁ x : ℝ} {M : ℝ → ℝ} (hb : 0 ≤ b)
    (hδ : delta A₀ A₁ M x ≤ 0) (h : FixedPoint b A₀ A₁ M x) : 1 / 2 ≤ x := by
  change x = next b A₀ A₁ M x at h
  rw [h]
  exact half_le_next hb hδ

/-- On `(0,1)`, fixed points are exactly the solutions of the logarithmic equation. -/
theorem fixedPoint_iff_log {b A₀ A₁ x : ℝ} {M : ℝ → ℝ} :
    FixedPoint b A₀ A₁ M x ↔
      0 < x ∧ x < 1 ∧ b * delta A₀ A₁ M x = Real.log ((1 - x) / x) := by
  constructor
  · intro h
    obtain ⟨hx0, hx1⟩ := fixedPoint_bounds h
    refine ⟨hx0, hx1, ?_⟩
    have hfix : x = 1 / (1 + Real.exp (b * delta A₀ A₁ M x)) := by
      change x = next b A₀ A₁ M x at h
      simpa only [next] using h
    have hden : (0 : ℝ) < 1 + Real.exp (b * delta A₀ A₁ M x) := by positivity
    have hratio : (1 - x) / x = Real.exp (b * delta A₀ A₁ M x) := by
      conv_lhs => rw [hfix]
      field_simp [hden.ne']
      ring
    rw [hratio, Real.log_exp]
  · rintro ⟨hx0, hx1, hlog⟩
    change x = 1 / (1 + Real.exp (b * delta A₀ A₁ M x))
    have hpos : 0 < (1 - x) / x := div_pos (by linarith) hx0
    have hexp : Real.exp (b * delta A₀ A₁ M x) = (1 - x) / x := by
      rw [hlog, Real.exp_log hpos]
    rw [hexp]
    field_simp [hx0.ne']
    ring

/-- A limit of scalar fixed points is a fixed point, provided the own reference is
continuous at the limiting probability. -/
theorem fixedPoint_of_tendsto_of_tendsto {A₀ A₁ : ℝ} {M : ℝ → ℝ}
    {ι : Type*} {l : Filter ι} [NeBot l] {bs xs : ι → ℝ} {b y : ℝ}
    (hM : ContinuousAt M y) (hb : Tendsto bs l (𝓝 b)) (hy : Tendsto xs l (𝓝 y))
    (hfix : ∀ᶠ i in l, FixedPoint (bs i) A₀ A₁ M (xs i)) :
    FixedPoint b A₀ A₁ M y := by
  have hM' : ContinuousAt (fun p : ℝ × ℝ => M p.2) (b, y) :=
    hM.comp continuousAt_snd
  have hδ : ContinuousAt (fun p : ℝ × ℝ => delta A₀ A₁ M p.2) (b, y) := by
    exact (continuousAt_const.max (continuousAt_const.sub hM')).sub
      (continuousAt_const.max (continuousAt_const.sub hM'))
  have hcont : ContinuousAt (fun p : ℝ × ℝ => next p.1 A₀ A₁ M p.2) (b, y) := by
    exact continuousAt_const.div (continuousAt_const.add (continuousAt_fst.mul hδ).rexp)
      (by positivity : (0 : ℝ) < 1 + Real.exp (b * delta A₀ A₁ M y)).ne'
  have hp : Tendsto (fun i => (bs i, xs i)) l (𝓝 (b, y)) := by
    rw [nhds_prod_eq]
    exact hb.prodMk hy
  have hnext : Tendsto (fun i => next (bs i) A₀ A₁ M (xs i)) l
      (𝓝 (next b A₀ A₁ M y)) := by
    simpa only [Function.comp_def] using hcont.tendsto.comp hp
  have hys : Tendsto xs l (𝓝 (next b A₀ A₁ M y)) :=
    Filter.Tendsto.congr' (f₁ := fun i => next (bs i) A₀ A₁ M (xs i)) (f₂ := xs)
      (l₁ := l) (l₂ := 𝓝 (next b A₀ A₁ M y))
      (hfix.mono fun _ hi => hi.symm) hnext
  change y = next b A₀ A₁ M y
  exact tendsto_nhds_unique hy hys

/-- The bounded scalar fixed-point graph is closed for a continuous own reference. -/
theorem isClosed_graph {A₀ A₁ : ℝ} {M : ℝ → ℝ} (hM : Continuous M) :
    IsClosed (graph A₀ A₁ M) := by
  rw [← closure_eq_iff_isClosed]
  apply Subset.antisymm
  · intro p hp
    rw [mem_closure_iff_seq_limit] at hp
    rcases hp with ⟨q, hq, hlim⟩
    have hfst : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := by
      simpa only [Function.comp_def] using (continuous_fst.tendsto p).comp hlim
    have hsnd : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := by
      simpa only [Function.comp_def] using (continuous_snd.tendsto p).comp hlim
    have hfix : ∀ᶠ n in atTop, FixedPoint (q n).1 A₀ A₁ M (q n).2 :=
      Filter.Eventually.of_forall fun n => (hq n).2.2.2
    have hpfix : FixedPoint p.1 A₀ A₁ M p.2 :=
      fixedPoint_of_tendsto_of_tendsto hM.continuousAt hfst hsnd hfix
    have hp0 : 0 ≤ p.1 :=
      ge_of_tendsto hfst (Filter.Eventually.of_forall fun n => (hq n).1)
    have hphalf : 1 / 2 ≤ p.2 :=
      ge_of_tendsto hsnd (Filter.Eventually.of_forall fun n => (hq n).2.1)
    have hp1 : p.2 ≤ 1 :=
      le_of_tendsto hsnd (Filter.Eventually.of_forall fun n => (hq n).2.2.1)
    exact ⟨hp0, hphalf, hp1, hpfix⟩
  · exact subset_closure

/-- The strength obtained by solving the logarithmic fixed-point equation for `b`. -/
noncomputable def branchStrength (A₀ A₁ : ℝ) (M : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.log ((1 - x) / x) / delta A₀ A₁ M x

/-- The point on the strength-parametrized candidate fixed-point curve. -/
noncomputable def branchPoint (A₀ A₁ : ℝ) (M : ℝ → ℝ) (x : ℝ) : ℝ × ℝ :=
  (branchStrength A₀ A₁ M x, x)

/-- The continuous candidate fixed-point branch over `[1/2,1)`. -/
noncomputable def fixedPointBranch (A₀ A₁ : ℝ) (M : ℝ → ℝ) : Set (ℝ × ℝ) :=
  branchPoint A₀ A₁ M '' Ico (1 / 2) 1

/-- A negative gap at one half propagates to the whole upper interval when the gap is antitone. -/
lemma delta_neg_of_mem_Ico {A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Icc (1 / 2) 1))
    (hhalf : delta A₀ A₁ M (1 / 2) < 0) {x : ℝ} (hx : x ∈ Ico (1 / 2) 1) :
    delta A₀ A₁ M x < 0 := by
  have hhalfunit : (1 / 2 : ℝ) ∈ Icc (1 / 2) 1 := ⟨le_rfl, by norm_num⟩
  have hxunit : x ∈ Icc (1 / 2 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  exact (hδanti hhalfunit hxunit hx.1).trans_lt hhalf

/-- The strength coordinate of the candidate branch is nonnegative. -/
lemma branchStrength_nonneg {A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Icc (1 / 2) 1))
    (hhalf : delta A₀ A₁ M (1 / 2) < 0) {x : ℝ} (hx : x ∈ Ico (1 / 2) 1) :
    0 ≤ branchStrength A₀ A₁ M x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hratio0 : 0 ≤ (1 - x) / x := (div_pos (by linarith [hx.2]) hx0).le
  have hratio1 : (1 - x) / x ≤ 1 := (div_le_iff₀ hx0).2 (by linarith [hx.1])
  exact div_nonneg_of_nonpos (Real.log_nonpos hratio0 hratio1)
    (delta_neg_of_mem_Ico hδanti hhalf hx).le

/-- Every point of the candidate branch in the negative-gap regime is a fixed point. -/
lemma fixedPoint_branchStrength {A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Icc (1 / 2) 1))
    (hhalf : delta A₀ A₁ M (1 / 2) < 0) {x : ℝ} (hx : x ∈ Ico (1 / 2) 1) :
    FixedPoint (branchStrength A₀ A₁ M x) A₀ A₁ M x := by
  rw [fixedPoint_iff_log]
  refine ⟨by linarith [hx.1], hx.2, ?_⟩
  have hδ := delta_neg_of_mem_Ico hδanti hhalf hx
  simpa only [branchStrength] using
    (div_mul_cancel₀ (Real.log ((1 - x) / x)) hδ.ne)

/-- The strength coordinate is continuous on `[1/2,1)` in the negative-gap regime. -/
lemma continuousOn_branchStrength {A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hM : ContinuousOn M (Icc 0 1))
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Icc (1 / 2) 1))
    (hhalf : delta A₀ A₁ M (1 / 2) < 0) :
    ContinuousOn (branchStrength A₀ A₁ M) (Ico (1 / 2) 1) := by
  have hsub : Ico (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := by
    intro x hx
    exact ⟨by linarith [hx.1], hx.2.le⟩
  have hδcont : ContinuousOn (delta A₀ A₁ M) (Ico (1 / 2) 1) :=
    (continuousOn_delta (hM.mono hsub))
  have hδne : ∀ x ∈ Ico (1 / 2 : ℝ) 1, delta A₀ A₁ M x ≠ 0 :=
    fun _ hx => (delta_neg_of_mem_Ico hδanti hhalf hx).ne
  have hratio : ContinuousOn (fun x : ℝ => (1 - x) / x) (Ico (1 / 2) 1) := by
    apply ContinuousOn.div (continuousOn_const.sub continuousOn_id) continuousOn_id
    intro x hx
    change x ≠ 0
    linarith [hx.1]
  have hlog : ContinuousOn (fun x : ℝ => Real.log ((1 - x) / x)) (Ico (1 / 2) 1) := by
    apply hratio.log
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    exact (div_pos (by linarith [hx.2]) hx0).ne'
  change ContinuousOn (fun x : ℝ =>
    Real.log ((1 - x) / x) / delta A₀ A₁ M x) (Ico (1 / 2) 1)
  simpa only [Pi.div_def] using hlog.div hδcont hδne

/-- The candidate branch is preconnected: it is a continuous image of an interval. -/
lemma isPreconnected_fixedPointBranch {A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hM : ContinuousOn M (Icc 0 1))
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Icc (1 / 2) 1))
    (hhalf : delta A₀ A₁ M (1 / 2) < 0) :
    IsPreconnected (fixedPointBranch A₀ A₁ M) := by
  apply isPreconnected_Ico.image
  exact (continuousOn_branchStrength hM hδanti hhalf).prodMk continuousOn_id

/-- The candidate branch starts at `(0,1/2)`. -/
lemma zero_half_mem_fixedPointBranch (A₀ A₁ : ℝ) (M : ℝ → ℝ) :
    (0, 1 / 2) ∈ fixedPointBranch A₀ A₁ M := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  norm_num [branchPoint, branchStrength]

/-- In the negative-gap regime, the candidate branch lies in the bounded fixed-point graph. -/
lemma fixedPointBranch_subset_graph {A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Icc (1 / 2) 1))
    (hhalf : delta A₀ A₁ M (1 / 2) < 0) :
    fixedPointBranch A₀ A₁ M ⊆ graph A₀ A₁ M := by
  rintro p ⟨x, hx, rfl⟩
  exact ⟨branchStrength_nonneg hδanti hhalf hx, hx.1, hx.2.le,
    fixedPoint_branchStrength hδanti hhalf hx⟩

/-- **Global connected fixed-point branch.**  Under the stated continuity, antitone-gap,
and nonpositive-gap hypotheses, the connected component through `(0,1/2)` meets every
nonnegative strength.  Existence alone is not used as a connectedness argument: in the
negative-gap case every fixed point is placed on the explicit continuous branch. -/
theorem ici_zero_subset_fst_connectedComponentIn_graph {A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hM : ContinuousOn M (Icc 0 1))
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Icc (1 / 2) 1))
    (hδnonpos : ∀ x ∈ Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0) :
    Ici 0 ⊆ Prod.fst '' connectedComponentIn (graph A₀ A₁ M) (0, 1 / 2) := by
  have hexists (b : ℝ) (hb : 0 ≤ b) :
      ∃ x : ℝ, FixedPoint b A₀ A₁ M x ∧ 1 / 2 ≤ x ∧ x < 1 := by
    obtain ⟨x, hx, hfix⟩ := exists_fixedPoint (b := b) (A₀ := A₀) (A₁ := A₁) hM
    exact ⟨x, hfix, half_le_of_fixedPoint hb (hδnonpos x hx) hfix,
      (fixedPoint_bounds hfix).2⟩
  by_cases hhalf : delta A₀ A₁ M (1 / 2) < 0
  · have hcomp : fixedPointBranch A₀ A₁ M ⊆
        connectedComponentIn (graph A₀ A₁ M) (0, 1 / 2) :=
      (isPreconnected_fixedPointBranch hM hδanti hhalf).subset_connectedComponentIn
        (zero_half_mem_fixedPointBranch A₀ A₁ M) (fixedPointBranch_subset_graph hδanti hhalf)
    intro b hb
    obtain ⟨x, hfix, hxhalf, hx1⟩ := hexists b hb
    have hx : x ∈ Ico (1 / 2 : ℝ) 1 := ⟨hxhalf, hx1⟩
    have hδ := delta_neg_of_mem_Ico hδanti hhalf hx
    have hlog := (fixedPoint_iff_log.mp hfix).2.2
    have hβeq : b = branchStrength A₀ A₁ M x := by
      simpa only [branchStrength] using (eq_div_iff hδ.ne).2 hlog
    refine ⟨branchPoint A₀ A₁ M x, hcomp ⟨x, hx, rfl⟩, ?_⟩
    simpa only [branchPoint] using hβeq.symm
  · have hδhalf : delta A₀ A₁ M (1 / 2) = 0 :=
      le_antisymm (hδnonpos (1 / 2) (by norm_num)) (le_of_not_gt hhalf)
    have hcont : Continuous (fun b : ℝ => (b, (1 / 2 : ℝ))) :=
      continuous_id.prodMk continuous_const
    have hpre : IsPreconnected ((fun b : ℝ => (b, (1 / 2 : ℝ))) '' Ici (0 : ℝ)) :=
      isPreconnected_Ici.image _ hcont.continuousOn
    have hcomp : (fun b : ℝ => (b, 1 / 2)) '' Ici 0 ⊆
        connectedComponentIn (graph A₀ A₁ M) (0, 1 / 2) := by
      apply hpre.subset_connectedComponentIn
      · exact ⟨0, by norm_num, by norm_num⟩
      · rintro p ⟨b, hb, rfl⟩
        refine ⟨hb, by norm_num, by norm_num, ?_⟩
        change 1 / 2 = next b A₀ A₁ M (1 / 2)
        rw [next, hδhalf]
        norm_num
    intro b hb
    exact ⟨(b, 1 / 2), hcomp ⟨b, hb, rfl⟩, rfl⟩

/-- The strength projection of this connected component is exactly `[0,∞)`. -/
theorem fst_connectedComponentIn_graph {A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hM : ContinuousOn M (Icc 0 1))
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Icc (1 / 2) 1))
    (hδnonpos : ∀ x ∈ Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0) :
    Prod.fst '' connectedComponentIn (graph A₀ A₁ M) (0, 1 / 2) = Ici 0 := by
  apply Subset.antisymm
  · rintro b ⟨p, hp, rfl⟩
    exact (connectedComponentIn_subset (graph A₀ A₁ M) (0, 1 / 2) hp).1
  · exact ici_zero_subset_fst_connectedComponentIn_graph hM hδanti hδnonpos

/-- A nonconstant scalar example: on the unit interval its exponent gap is exactly `-x`. -/
lemma delta_example {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    delta 0 (-1) (fun x : ℝ => -x) x = -x := by
  simp only [delta, charge]
  rw [max_eq_left (by linarith [hx.2] : -1 - -x ≤ 0)]
  rw [show 0 - -x = x by ring, max_eq_right hx.1]
  ring

/-- The nonconstant example satisfies all hypotheses of the connected-component theorem. -/
theorem fst_connectedComponentIn_graph_example :
    Prod.fst '' connectedComponentIn (graph 0 (-1) (fun x : ℝ => -x)) (0, 1 / 2) =
      Ici 0 := by
  apply fst_connectedComponentIn_graph continuous_id.neg.continuousOn
  · intro x hx y hy hxy
    have hxunit : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hyunit : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
    change delta 0 (-1) (fun x : ℝ => -x) y ≤ delta 0 (-1) (fun x : ℝ => -x) x
    rw [delta_example hxunit, delta_example hyunit]
    exact neg_le_neg hxy
  · intro x hx
    change delta 0 (-1) (fun x : ℝ => -x) x ≤ 0
    rw [delta_example hx]
    exact neg_nonpos.mpr hx.1

/-- The example is in the nonhorizontal, negative-gap regime at the initial point. -/
theorem delta_example_half :
    delta 0 (-1) (fun x : ℝ => -x) (1 / 2) = -(1 / 2) := by
  exact delta_example (by norm_num)

end SafeAgents.SwitchOwnTopological

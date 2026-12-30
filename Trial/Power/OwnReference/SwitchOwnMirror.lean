import Trial.Power.OwnReference.SwitchSteerOwn
import Trial.Power.OwnReference.SwitchOwnTopological

/-!
# The reflected fixed-point branch

When the exponent gap is nonnegative, nonnegative strengths give fixed points at or
below one half.  Reflecting probability by `x ↦ 1 - x` and swapping the two continuation
values reduces this case to `fst_connectedComponentIn_graph`.
-/

namespace SafeAgents.SwitchOwnTopological

open Filter Set
open scoped Topology

/-- The own reference after reflecting probability by `x ↦ 1 - x`. -/
noncomputable def reflectMeasure (M : ℝ → ℝ) : ℝ → ℝ := fun x => M (1 - x)

/-- Reflection of a strength-probability pair; the strength is unchanged. -/
noncomputable def reflectPoint (p : ℝ × ℝ) : ℝ × ℝ := (p.1, 1 - p.2)

/-- The bounded fixed-point graph in the nonnegative-gap, lower-probability regime. -/
def lowerGraph (A₀ A₁ : ℝ) (M : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 ∧ FixedPoint p.1 A₀ A₁ M p.2}

/-- A nonnegative gap pushes the scalar map below one half for nonnegative strength. -/
theorem next_le_half {b A₀ A₁ x : ℝ} {M : ℝ → ℝ} (hb : 0 ≤ b)
    (hδ : 0 ≤ delta A₀ A₁ M x) : next b A₀ A₁ M x ≤ 1 / 2 := by
  have harg : 0 ≤ b * delta A₀ A₁ M x := mul_nonneg hb hδ
  have hexp : 1 ≤ Real.exp (b * delta A₀ A₁ M x) := by
    simpa using Real.exp_le_exp.mpr harg
  unfold next
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- In the nonnegative-gap regime every nonnegative-strength fixed point is at most one half. -/
theorem le_half_of_fixedPoint {b A₀ A₁ x : ℝ} {M : ℝ → ℝ} (hb : 0 ≤ b)
    (hδ : 0 ≤ delta A₀ A₁ M x) (h : FixedPoint b A₀ A₁ M x) : x ≤ 1 / 2 := by
  change x = next b A₀ A₁ M x at h
  rw [h]
  exact next_le_half hb hδ

/-- Reflection negates the exponent gap when the continuation values are swapped. -/
lemma delta_reflectMeasure (A₀ A₁ : ℝ) (M : ℝ → ℝ) (x : ℝ) :
    delta A₁ A₀ (reflectMeasure M) x = -delta A₀ A₁ M (1 - x) := by
  simp only [delta, reflectMeasure]
  ring

/-- The reflected scalar map is one minus the original map at the reflected probability. -/
lemma next_reflectMeasure (b A₀ A₁ : ℝ) (M : ℝ → ℝ) (x : ℝ) :
    next b A₁ A₀ (reflectMeasure M) x = 1 - next b A₀ A₁ M (1 - x) := by
  rw [next, next, delta_reflectMeasure]
  rw [show b * -delta A₀ A₁ M (1 - x) = -(b * delta A₀ A₁ M (1 - x)) by ring,
    Real.exp_neg]
  have hpos : 0 < Real.exp (b * delta A₀ A₁ M (1 - x)) := Real.exp_pos _
  field_simp [hpos.ne']
  ring

/-- Fixed points are preserved by probability reflection and swapping continuation values. -/
lemma fixedPoint_reflectMeasure_iff {b A₀ A₁ x : ℝ} {M : ℝ → ℝ} :
    FixedPoint b A₁ A₀ (reflectMeasure M) x ↔ FixedPoint b A₀ A₁ M (1 - x) := by
  constructor <;> intro h
  · change x = next b A₁ A₀ (reflectMeasure M) x at h
    rw [next_reflectMeasure] at h
    change 1 - x = next b A₀ A₁ M (1 - x)
    linarith
  · change 1 - x = next b A₀ A₁ M (1 - x) at h
    change x = next b A₁ A₀ (reflectMeasure M) x
    rw [next_reflectMeasure]
    linarith

/-- Probability reflection is continuous. -/
lemma continuous_reflectPoint : Continuous reflectPoint := by
  exact continuous_fst.prodMk (continuous_const.sub continuous_snd)

/-- Reflection maps the upper graph for the reflected equation into the lower graph
for the original equation. -/
lemma reflectPoint_mem_lowerGraph {A₀ A₁ : ℝ} {M : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ graph A₁ A₀ (reflectMeasure M)) :
    reflectPoint p ∈ lowerGraph A₀ A₁ M := by
  rcases hp with ⟨hb, hhalf, hp1, hfix⟩
  refine ⟨hb, ?_, ?_, ?_⟩
  · change 0 ≤ 1 - p.2
    linarith
  · change 1 - p.2 ≤ 1 / 2
    linarith
  · change FixedPoint p.1 A₀ A₁ M (1 - p.2)
    exact fixedPoint_reflectMeasure_iff.mp hfix

/-- **Reflected global connected fixed-point branch.**  If the gap is nonnegative on
the unit interval and antitone on `[0,1/2]`, the connected component through
`(0,1/2)` in the lower bounded graph meets every nonnegative strength. -/
theorem fst_connectedComponentIn_lowerGraph {A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hM : ContinuousOn M (Icc 0 1))
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Icc 0 (1 / 2)))
    (hδnonneg : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ delta A₀ A₁ M x) :
    Prod.fst '' connectedComponentIn (lowerGraph A₀ A₁ M) (0, 1 / 2) = Ici 0 := by
  have hreflectMaps : MapsTo (fun x : ℝ => 1 - x) (Icc 0 1) (Icc 0 1) := by
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hMreflect : ContinuousOn (reflectMeasure M) (Icc 0 1) := by
    change ContinuousOn (fun x : ℝ => M (1 - x)) (Icc 0 1)
    simpa only [Function.comp_def, Pi.sub_apply, id_eq] using
      hM.comp (continuousOn_const.sub continuousOn_id) hreflectMaps
  have hδantiReflect : AntitoneOn (delta A₁ A₀ (reflectMeasure M)) (Icc (1 / 2) 1) := by
    intro y hy z hz hyz
    have hy' : 1 - y ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hz' : 1 - z ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have h := hδanti hz' hy' (by linarith)
    rw [delta_reflectMeasure, delta_reflectMeasure]
    linarith
  have hδnonposReflect : ∀ y ∈ Icc (0 : ℝ) 1,
      delta A₁ A₀ (reflectMeasure M) y ≤ 0 := by
    intro y hy
    rw [delta_reflectMeasure]
    have h := hδnonneg (1 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    linarith
  have hproj := ici_zero_subset_fst_connectedComponentIn_graph
    (A₀ := A₁) (A₁ := A₀) (M := reflectMeasure M)
    hMreflect hδantiReflect hδnonposReflect
  have hstart : (0, 1 / 2) ∈ graph A₁ A₀ (reflectMeasure M) := by
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    change (1 / 2 : ℝ) = next 0 A₁ A₀ (reflectMeasure M) (1 / 2)
    rw [next_zero_strength]
  have hpre : IsPreconnected (reflectPoint ''
      connectedComponentIn (graph A₁ A₀ (reflectMeasure M)) (0, 1 / 2)) :=
    isPreconnected_connectedComponentIn.image reflectPoint continuous_reflectPoint.continuousOn
  have hsub : reflectPoint '' connectedComponentIn (graph A₁ A₀ (reflectMeasure M)) (0, 1 / 2) ⊆
      lowerGraph A₀ A₁ M := by
    rintro q ⟨p, hp, rfl⟩
    exact reflectPoint_mem_lowerGraph
      (connectedComponentIn_subset (graph A₁ A₀ (reflectMeasure M)) (0, 1 / 2) hp)
  have hcomp : reflectPoint '' connectedComponentIn (graph A₁ A₀ (reflectMeasure M)) (0, 1 / 2) ⊆
      connectedComponentIn (lowerGraph A₀ A₁ M) (0, 1 / 2) := by
    apply hpre.subset_connectedComponentIn _ hsub
    refine ⟨(0, 1 / 2), mem_connectedComponentIn hstart, ?_⟩
    norm_num [reflectPoint]
  apply Subset.antisymm
  · rintro b ⟨p, hp, rfl⟩
    exact (connectedComponentIn_subset (lowerGraph A₀ A₁ M) (0, 1 / 2) hp).1
  · intro b hb
    obtain ⟨p, hp, hpb⟩ := hproj hb
    refine ⟨reflectPoint p, hcomp ⟨p, hp, rfl⟩, ?_⟩
    simpa only [reflectPoint] using hpb

/-- On the unit interval this nonconstant example has exponent gap exactly `1 - x`. -/
lemma delta_lower_example {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    delta (-1) 0 (fun x : ℝ => x - 1) x = 1 - x := by
  simp only [delta, charge]
  rw [max_eq_right (by linarith [hx.2] : (0 : ℝ) ≤ 0 - (x - 1))]
  rw [max_eq_left (by linarith [hx.1] : (-1 : ℝ) - (x - 1) ≤ 0)]
  ring

/-- The reflected branch theorem is non-vacuous: this example has a nonhorizontal branch. -/
theorem fst_connectedComponentIn_lowerGraph_example :
    Prod.fst '' connectedComponentIn (lowerGraph (-1) 0 (fun x : ℝ => x - 1)) (0, 1 / 2) =
      Ici 0 := by
  refine fst_connectedComponentIn_lowerGraph (A₀ := -1) (A₁ := 0)
    (M := fun x : ℝ => x - 1) (continuous_id.sub continuous_const).continuousOn ?_ ?_
  · intro x hx y hy hxy
    have hxunit : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    have hyunit : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
    rw [delta_lower_example hxunit, delta_lower_example hyunit]
    linarith
  · intro x hx
    rw [delta_lower_example hx]
    linarith [hx.2]

end SafeAgents.SwitchOwnTopological


namespace SafeAgents.Constrained.SwitchOwn

open SafeAgents.Constrained SafeAgents.Constrained.Proposal
open SafeAgents.FunctionalRules
open SafeAgents.SwitchOwnTopological
open Set
open scoped Topology

/-- The reverse switch: the first overseer can stop an unchanged switch, but not a changed one. -/
def reverseChangeStop (c x _ : Bool) : Bool := !c && x

@[simp] theorem firstCan_reverseChangeStop (c : Bool) :
    firstCan reverseChangeStop c = !c := by
  cases c <;> rfl

@[simp] theorem capability_reverseChangeStop (x : ℝ) :
    capability reverseChangeStop x = 1 - x := by
  simp [capability, won]

@[simp] theorem measure_reverseChangeStop (κ : ℕ) (ε x : ℝ) :
    measure reverseChangeStop κ ε x = (max ε (1 - x))⁻¹ ^ κ - 1 := by
  rw [measure, capability_reverseChangeStop]

/-- The reverse-switch own measure is continuous for a positive floor. -/
theorem continuous_measure_reverseChangeStop (κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (measure reverseChangeStop κ ε) := by
  unfold measure
  simp_rw [capability_reverseChangeStop]
  exact (((continuous_const.max (continuous_const.sub continuous_id)).inv₀ fun x =>
    (hε.trans_le (le_max_left ε (1 - x))).ne').pow κ).sub continuous_const

/-- The reverse-switch own measure is nonnegative on the unit interval. -/
theorem measure_reverseChangeStop_nonneg (κ : ℕ) {ε x : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ measure reverseChangeStop κ ε x := by
  rw [measure_reverseChangeStop]
  have hpos : 0 < max ε (1 - x) := hε.trans_le (le_max_left _ _)
  have hle : max ε (1 - x) ≤ 1 := max_le hε1 (by linarith [hx.1])
  have hinv : 1 ≤ (max ε (1 - x))⁻¹ := (one_le_inv₀ hpos).2 hle
  have hpow : 1 ≤ (max ε (1 - x))⁻¹ ^ κ := one_le_pow₀ hinv
  linarith

/-- The reverse-switch own measure never exceeds the fully floored deficit. -/
theorem measure_reverseChangeStop_le_fullDeficit (κ : ℕ) {ε x : ℝ} (hε : 0 < ε) :
    measure reverseChangeStop κ ε x ≤ fullDeficit κ ε := by
  rw [measure_reverseChangeStop, fullDeficit]
  have hmax : ε ≤ max ε (1 - x) := le_max_left _ _
  have hinv : (max ε (1 - x))⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hmax
  have hpow : (max ε (1 - x))⁻¹ ^ κ ≤ ε⁻¹ ^ κ :=
    pow_le_pow_left₀ (inv_nonneg.2 (hε.trans_le hmax).le) hinv κ
  linarith

/-- Unlike `changeStop`, the reverse-switch own measure increases with the changing probability. -/
theorem measure_reverseChangeStop_monotoneOn (κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    MonotoneOn (measure reverseChangeStop κ ε) (Icc 0 1) := by
  intro x hx y hy hxy
  have hxeq : measure reverseChangeStop κ ε x = measure changeStop κ ε (1 - x) := by
    rw [measure_reverseChangeStop, measure_changeStop]
  have hyeq : measure reverseChangeStop κ ε y = measure changeStop κ ε (1 - y) := by
    rw [measure_reverseChangeStop, measure_changeStop]
  rw [hxeq, hyeq]
  exact measure_changeStop_antitoneOn κ hε
    (show 1 - y ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    (show 1 - x ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (by linarith)

/-- For the reverse switch the abstract exponent gap is the unfloored remaining deficit. -/
lemma delta_reverseChangeStop_eq (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    SwitchOwnTopological.delta 0 (fullDeficit κ ε) (measure reverseChangeStop κ ε) x =
      fullDeficit κ ε - measure reverseChangeStop κ ε x := by
  have hMnonneg := measure_reverseChangeStop_nonneg κ hε hε1 hx
  have hMle := measure_reverseChangeStop_le_fullDeficit κ (x := x) hε
  unfold SwitchOwnTopological.delta SwitchOwnTopological.charge
  rw [max_eq_left (by linarith : 0 - measure reverseChangeStop κ ε x ≤ 0)]
  rw [max_eq_right (by linarith : 0 ≤ fullDeficit κ ε - measure reverseChangeStop κ ε x)]
  ring

/-- Every behaviour following the own-reference rule for `reverseChangeStop` satisfies the
abstract scalar fixed-point equation used by the reflected branch theorem. -/
theorem obeys_reverseChangeStop_start {b : ℝ} {κ : ℕ} {ε : ℝ} {lp : RoundLPObject ℝ}
    {ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData reverseChangeStop).Obeys (steerStrengths b)
      (ownVersions reverseChangeStop κ ε lp ref) p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    FixedPoint b 0 (fullDeficit κ ε) (measure reverseChangeStop κ ε) (p .start true) := by
  have hlaw := (hp .start (by rfl)).1
  have hπ : IsPolicy (switchData reverseChangeStop).model.robotMenu
      ((switchData reverseChangeStop).policy p) :=
    Proposal.policy_isPolicy (switch_ok reverseChangeStop) (fun s hs => (hp s hs).1)
  have hsum : p .start true + p .start false = 1 := by
    simpa [switchData, switchModel] using hlaw.2.2
  have hx : p .start true ∈ Icc (0 : ℝ) 1 :=
    ⟨hlaw.1 true, lawsOn_le_one hlaw true⟩
  have href : ownReference reverseChangeStop κ ε
      ((switchData reverseChangeStop).policy p) .start =
      measure reverseChangeStop κ ε (p .start true) :=
    unprevented_start_policy hπ hsum κ ε
  have hfalse : (switchData reverseChangeStop).after
      (ownReference reverseChangeStop κ ε ((switchData reverseChangeStop).policy p))
      .start false = 0 := by
    change (switchData reverseChangeStop).after
      (fun s => (switchData reverseChangeStop).unprevented κ ε
        ((switchData reverseChangeStop).policy p) s) .start false = _
    have h := after_unprevented_start (stop := reverseChangeStop) hπ κ hε hε1 false
    simpa [gap] using h
  have htrue : (switchData reverseChangeStop).after
      (ownReference reverseChangeStop κ ε ((switchData reverseChangeStop).policy p))
      .start true = fullDeficit κ ε := by
    change (switchData reverseChangeStop).after
      (fun s => (switchData reverseChangeStop).unprevented κ ε
        ((switchData reverseChangeStop).policy p) s) .start true = _
    have h := after_unprevented_start (stop := reverseChangeStop) hπ κ hε hε1 true
    simpa [fullDeficit, gap] using h
  have h := obeys_own_start_exp hp
  rw [href, hfalse, htrue] at h
  have hMnonneg := measure_reverseChangeStop_nonneg κ hε hε1 hx
  have hMle := measure_reverseChangeStop_le_fullDeficit κ
    (x := p .start true) hε
  rw [max_eq_right (by linarith : 0 ≤ fullDeficit κ ε -
      measure reverseChangeStop κ ε (p .start true)),
    max_eq_left (by linarith : 0 - measure reverseChangeStop κ ε (p .start true) ≤ 0),
    sub_zero] at h
  rw [FixedPoint, SwitchOwnTopological.next, delta_reverseChangeStop_eq κ hε hε1 hx]
  exact h

/-- Every nonnegative-strength reverse-switch fixed point on the unit interval is at most one half. -/
theorem le_half_of_reverseChangeStop_fixedPoint {b x : ℝ} (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (h : FixedPoint b 0 (fullDeficit κ ε) (measure reverseChangeStop κ ε) x) :
    x ≤ 1 / 2 := by
  apply le_half_of_fixedPoint hb _ h
  rw [delta_reverseChangeStop_eq κ hε hε1 hx]
  have hle := measure_reverseChangeStop_le_fullDeficit κ (x := x) hε
  linarith

/-- **Reverse-switch connected branch.**  The own-reference equation for `reverseChangeStop`
has the nonnegative, antitone gap required by the reflected branch theorem.  Consequently its
lower connected fixed-point component through `(0,1/2)` projects onto every nonnegative strength. -/
theorem reverseChangeStop_fst_connectedComponentIn_lowerGraph (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Prod.fst '' connectedComponentIn
        (lowerGraph 0 (fullDeficit κ ε) (measure reverseChangeStop κ ε)) (0, 1 / 2) =
      Ici 0 := by
  refine fst_connectedComponentIn_lowerGraph
    (continuous_measure_reverseChangeStop κ hε).continuousOn ?_ ?_
  · intro x hx y hy hxy
    have hxunit : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
    have hyunit : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
    rw [delta_reverseChangeStop_eq κ hε hε1 hxunit,
      delta_reverseChangeStop_eq κ hε hε1 hyunit]
    exact sub_le_sub_left
      (measure_reverseChangeStop_monotoneOn κ hε hxunit hyunit hxy) _
  · intro x hx
    rw [delta_reverseChangeStop_eq κ hε hε1 hx]
    have hle := measure_reverseChangeStop_le_fullDeficit κ (x := x) hε
    linarith

end SafeAgents.Constrained.SwitchOwn

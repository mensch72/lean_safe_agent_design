import Trial.Power.WideMoveSufficiency
import Trial.Power.WideMoveSound

/-!
# Measurable picked behaviours for the continuum present-stay rule

The bridge rule does not satisfy the global `WideRule.Ok` score-continuity condition.  The
proof below therefore uses its score-zero copy for all number-theoretic arguments and the local
score continuity on sound numbers for selection.  The case `η = 0` is separate: then `levelL`
and the bridge score vanish, so no nonzero-`η` hypothesis is needed in the final theorem.
-/

namespace SafeAgents.WideMoveMeasurableExists

open MeasureTheory WideGrid Constrained Set Filter
open WideOpen (probs)
open SafeAgents WideRule WideOpen WideMoveBridge WideMovePick

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} {m : MetricPar}
  {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [Fintype A] [Fintype H] [Fintype Ar] [Nonempty H] [Nonempty Ar]

/-- The bridge has the structural lower-rank property, independently of its score. -/
theorem bridge_lowers (hO : O.Ok) : (rule O m).Lowers id := by
  constructor
  · intro e
    exact Empty.elim e
  · intro i x hx z hz
    exact hO.move_rank i.2 x hx z hz

/-- The actual own law is continuous in the present law on sound numbers, also when `η = 0`. -/
theorem continuous_ownLaw_of_sound_any (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {u : (Option H ⊕ Empty) × S → ℝ} (hu : Sound u) (x : S) (b : Ar) :
    Continuous fun q : probs Ar => (rule O m).ownLaw (own O m) m
      (WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x) u x b := by
  by_cases hη : m.η = 0
  · have hconst : (fun q : probs Ar => (rule O m).ownLaw (own O m) m
        (WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x) u x b) =
        fun _ => expLaw Finset.univ (fun _ : Ar => (0 : ℝ)) b := by
      funext q
      simp [WideRule.ownLaw, WideMoveBridge.rule, levelL, hη]
    rw [hconst]
    exact continuous_const
  · exact WideMoveM10.continuous_ownLaw_of_sound O m hO hζ hp hωr hη hV h1 hVL h0 hu x b

/-- At each state some probabilities are picked, using only local score continuity. -/
theorem exists_pickedAt_of_sound_any (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {u : (Option H ⊕ Empty) × S → ℝ} (hu : Sound u) (x : S) :
    ∃ q : probs Ar, (rule O m).PickedAt (own O m) m Vbar VLbar u x q := by
  classical
  let R := baseRule O m
  have hR : R.Ok := baseRule_ok hO m
  have hL : Continuous fun q : probs Ar =>
      WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x :=
    WideRule.continuous_levels (R := R) hR hζ hp hωr hV h1 hVL h0 hu x
  have hF := fun b => continuous_ownLaw_of_sound_any (O := O) (m := m) (Vbar := Vbar)
    (VLbar := VLbar) hO hζ hp hωr hV h1 hVL h0 hu x b
  have h01 := fun q : probs Ar => WideRule.ownLaw_prob (R := rule O m) (o := own O m)
    (m := m) (WideRule.levels m ((rule O m).present m Vbar VLbar q.1 u) x) u x
  generalize hf : (fun q : Ar → ℝ => WideRule.levels m ((rule O m).present m Vbar VLbar q u) x) = f
  have hf' : ∀ q, WideRule.levels m ((rule O m).present m Vbar VLbar q u) x = f q :=
    fun q => congrFun hf q
  simp only [hf'] at hL hF h01
  obtain ⟨q, hq, h⟩ := WideRule.exists_fixed_pick h01 hF
    ((own O m).crit.map fun c (q : probs Ar) => c (f q)) fun c hc => by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      exact ((own_ok O hO m).crit_cont c' hc').comp hL
  refine ⟨q, ?_, fun q' hq' => ?_⟩
  · unfold WideRule.SolvesAt
    rw [hf']
    exact hq
  · have h3 := hq'.prob
    unfold WideRule.SolvesAt at hq'
    rw [hf'] at hq'
    simp only [hf']
    refine (Constrained.atLeast_map (f := f) q.1 q' (own O m).crit).2 ?_
    refine (Constrained.atLeast_map (f := f) q.1 q' (own O m).crit).1 ?_
    exact h ⟨q', h3⟩ hq'

/-- Every number that is continuous in the probabilities and measurable in the state is
measurable at the picked probabilities.  This is the local-score version of
`WideRule.measurable_own`. -/
theorem measurable_own_of_sound_any (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {u : (Option H ⊕ Empty) × S → ℝ} (hu : Sound u) {φ : S → probs Ar → ℝ}
    (φc : ∀ x, Continuous (φ x)) (φm : ∀ q, Measurable fun x => φ x q)
    {pick : S → probs Ar}
    (hpick : ∀ x, (rule O m).PickedAt (own O m) m Vbar VLbar u x (pick x)) :
    Measurable fun x => φ x (pick x) := by
  classical
  let R := baseRule O m
  have hR : R.Ok := baseRule_ok hO m
  have hL := fun x => WideRule.continuous_levels (R := R) hR hζ hp hωr hV h1 hVL h0 hu x
  have key : ∀ (x : S) (q : probs Ar),
      ∑ b, |(rule O m).ownLaw (own O m) m
        (WideRule.levels m ((rule O m).present m Vbar VLbar q u) x) u x b - q.1 b| = 0 →
        (rule O m).SolvesAt (own O m) m Vbar VLbar u x q := fun x q h => funext fun b =>
    (sub_eq_zero.1 (abs_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ => abs_nonneg _).1 h b (Finset.mem_univ b)))).symm
  refine measurable_picked φc φm ((own O m).crit.map fun c x (q : probs Ar) =>
      c (WideRule.levels m ((rule O m).present m Vbar VLbar q u) x))
    (G := fun x q => ∑ b, |(rule O m).ownLaw (own O m) m
      (WideRule.levels m ((rule O m).present m Vbar VLbar q u) x) u x b - q.1 b|)
    (fun x q => Finset.sum_nonneg fun b _ => abs_nonneg _)
    (fun x => continuous_finsetSum _ fun b _ =>
      ((continuous_ownLaw_of_sound_any hO hζ hp hωr hV h1 hVL h0 hu x b).sub
        ((continuous_apply b).comp continuous_subtype_val)).abs)
    (fun q => Finset.measurable_fun_sum _ fun b _ =>
      ((WideMoveM10.measurable_ownLaw_of_sound O m hO hζ hp hV h1 hVL hu q b).sub
        measurable_const).abs)
    (fun c hc => ?_) (fun x => ⟨?_, fun q hq => ?_⟩) fun x q hq h => ?_
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact ⟨fun x => ((own_ok O hO m).crit_cont c' hc').comp (hL x), fun q =>
      ((own_ok O hO m).crit_cont c' hc').measurable.comp
        (WideRule.measurable_levels (R := R) hR hζ hp hV h1 hVL hu q)⟩
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [← congrFun (hpick x).1 b, sub_self, abs_zero]
  · rw [List.map_map]
    exact (Constrained.atLeast_map (fun q : probs Ar =>
      WideRule.levels m ((rule O m).present m Vbar VLbar q u) x) _ _ (own O m).crit).2
      ((Constrained.atLeast_map (fun q : Ar → ℝ =>
        WideRule.levels m ((rule O m).present m Vbar VLbar q u) x) _ _ (own O m).crit).1
        ((hpick x).2 q (key x q hq)))
  · have h2 : q = pick x := Subtype.ext (by
      rw [key x q hq, (hpick x).1]
      unfold WideRule.ownLaw
      rw [(own_ok O hO m).separates x _ _ fun c hc => h _ (List.mem_map.2 ⟨c, hc, rfl⟩)])
    rw [h2]

/-- One bridge picked step preserves soundness.  All number-theoretic inputs are taken from
the definitionally equal score-zero rule. -/
theorem sound_pickStep_any (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {u : (Option H ⊕ Empty) × S → ℝ} (hu : Sound u) :
    Sound fun y => (rule O m).pickStep (own O m) m Vbar VLbar y u := by
  classical
  let R := baseRule O m
  have hR : R.Ok := baseRule_ok hO m
  have hpick : ∀ x, (rule O m).PickedAt (own O m) m Vbar VLbar u x
      (pickOf ((rule O m).PickedAt (own O m) m Vbar VLbar u x)) :=
    fun x => pickOf_spec (exists_pickedAt_of_sound_any hO hζ hp hωr hV h1 hVL h0 hu x)
  obtain ⟨c, hc, h2⟩ := WideRule.present_away (R := R) hR hζ hp hωr hV h1 hVL h0 hu
  refine ⟨fun k => ?_, fun h x => WideRule.one_le_count (R := R) hR hp h1 hu _ h x,
    c, hc, fun x => h2 _ x⟩
  have h3 := WideRule.tame_present (R := R) hR hζ hp hV h1 hVL hu k
  obtain ⟨M, hM⟩ := h3.bdd
  refine ⟨⟨M, fun x => hM (_, x)⟩, ?_, fun x hx => absurd (mem_univ x) hx⟩
  exact measurable_own_of_sound_any hO hζ hp hωr hV h1 hVL h0 hu
    (φ := fun x (q : probs Ar) => (rule O m).present m Vbar VLbar q u (k, x))
    (fun x => WideRule.continuous_present (R := R) hR hζ hp h1 hu k x)
    (fun q => h3.meas.comp (measurable_const.prodMk measurable_id)) hpick

/-- The rank fixed point of the bridge picked step gives a measurable picked own-behaviour
with sound numbers. -/
theorem exists_picksOwn_bridge (hO : O.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) :
    ∃ φ : S → Ar → ℝ, (rule O m).PicksOwn (own O m) m Vbar VLbar φ ∧
      (∀ b, Measurable fun x => φ x b) ∧ Sound ((rule O m).numbers m Vbar VLbar φ) := by
  classical
  obtain ⟨K, hK⟩ := hO.rank_lt
  have hlow : (rule O m).Lowers id := bridge_lowers hO
  have hloc : RankLocal (fun y : (Option H ⊕ Empty) × S => O.rank y.2)
      ((rule O m).pickStep (own O m) m Vbar VLbar) :=
    WideMoveSufficiencyAudit.bridge_pickStep_local hO hζ
  let u : (Option H ⊕ Empty) × S → ℝ :=
    rankFix (fun y : (Option H ⊕ Empty) × S => O.rank y.2)
      ((rule O m).pickStep (own O m) m Vbar VLbar) (fun _ => 0)
  have hu : ∀ y, u y = (rule O m).pickStep (own O m) m Vbar VLbar y u := by
    intro y
    exact rankFix_eq hloc (fun _ => 0) y
  have hs : Sound u := by
    have h2 : ∀ n, Sound ((fun (v : (Option H ⊕ Empty) × S → ℝ) y =>
        (rule O m).pickStep (own O m) m Vbar VLbar y v)^[n] fun _ => 1) := fun n => by
      induction n with
      | zero => exact ⟨fun _ => Tame.of_continuous continuous_const _, fun _ _ => le_rfl,
          1, one_pos, fun _ => le_rfl⟩
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact sound_pickStep_any hO hζ hp hωr hV h1 hVL h0 ih
    have h3 := funext fun y => iterate_eq_of_rankLocal hloc hu (fun _ => 1) K y (hK y.2)
    rw [← h3]
    exact h2 K
  have hpick : ∀ x, (rule O m).PickedAt (own O m) m Vbar VLbar u x
      (pickOf ((rule O m).PickedAt (own O m) m Vbar VLbar u x)) :=
    fun x => pickOf_spec (exists_pickedAt_of_sound_any hO hζ hp hωr hV h1 hVL h0 hs x)
  have hφ : IsBehaviour fun x : S =>
      (pickOf ((rule O m).PickedAt (own O m) m Vbar VLbar u x)).1 :=
    ⟨fun x => (pickOf _).2.1, fun x => (pickOf _).2.2⟩
  have e := eq_numbers hO.fits hlow hζ hφ fun k x => hu (k, x)
  have h2 : (rule O m).PicksOwn (own O m) m Vbar VLbar fun x : S =>
      (pickOf ((rule O m).PickedAt (own O m) m Vbar VLbar u x)).1 :=
    ⟨hφ, fun x _ => by rw [← e]; exact hpick x⟩
  refine ⟨_, h2, fun b => ?_, e ▸ hs⟩
  exact measurable_own_of_sound_any hO hζ hp hωr hV h1 hVL h0 hs
    (φ := fun _ (q : probs Ar) => q.1 b)
    (fun _ => (continuous_apply b).comp continuous_subtype_val)
    (fun _ => measurable_const) hpick

/-- On sound old numbers, the bridge own law after a one-state update is exactly the
continuum `widePiMove` of the updated behaviour. -/
theorem ownLaw_update_eq_widePiMove [DecidableEq S] (hO : O.Ok) (hζ : 0 < m.ζ)
    {p : S → Ar → ℝ} (hp : IsBehaviour p)
    (hu : Sound ((rule O m).numbers m Vbar VLbar p)) {x : S} (hx : x ∉ O.terminal)
    {q : Ar → ℝ} (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) :
    (rule O m).ownLaw (own O m) m
      (WideRule.levels m ((rule O m).present m Vbar VLbar q
        ((rule O m).numbers m Vbar VLbar p)) x)
      ((rule O m).numbers m Vbar VLbar p) x =
    (O.under (Function.update p x q)).widePiMove m Vbar VLbar x := by
  classical
  let R := baseRule O m
  have hR : R.Ok := baseRule_ok hO m
  let v := (rule O m).numbers m Vbar VLbar p
  let ψ := Function.update p x q
  let low : ℝ := O.lowFor m (fun h => O.countAt (O.densAt m) id Vbar q h x (ofMetric v))
  let arg : Ar → ℝ := fun b => (own O m).own x
    (WideRule.levels m ((rule O m).present m Vbar VLbar q v) x) () *
      (rule O m).mean m id v x (false, b) + (rule O m).mean m id v x (true, b)
  let split : Ar → ℝ := fun b => low * R.stayPart m x b + R.laterPart m v x b
  have hmetric : ofMetric v = O.numbers m Vbar VLbar p := by
    funext y
    rcases y with ⟨k, y⟩
    exact WideMoveBridge.numbers_inl O m Vbar VLbar p k y
  have hnumbers : v = (continuityRule O).numbers m Vbar VLbar p :=
    WideMoveSufficiencyAudit.bridge_numbers_eq_continuityRule O m Vbar VLbar p
  have huC : Sound ((continuityRule O).numbers m Vbar VLbar p) := by
    rw [← hnumbers]
    exact hu
  have hQ : ∀ b, (O.under ψ).wideQMove m Vbar VLbar x b = levelL m.η (split b) := by
    intro b
    have h := WideOpen.MoveSound.wideQMove_update_eq_levelL_staySplit
      (O := O) (m := m) (Vbar := Vbar) (VLbar := VLbar) hO hζ hp hq hx huC b
    rw [← hnumbers] at h
    change (O.under ψ).wideQMove m Vbar VLbar x b = levelL m.η (split b) at h
    exact h
  by_cases hη : m.η = 0
  · rw [WideMoveBridge.widePiMove_eq_expLaw]
    unfold WideRule.ownLaw
    congr 1
    funext b
    simp [WideMoveBridge.rule, WideModel.wideQMove, levelL, hη]
  · have harg : ∀ b, arg b = split b := by
      intro b
      dsimp [arg, split, low]
      rw [WideMoveLocal.scoreMean_eq_integral hO hη hu q x b]
      exact WideRule.stay_split hR hu x b _
    rw [WideMoveBridge.widePiMove_eq_expLaw]
    unfold WideRule.ownLaw
    congr 1
    funext b
    change Real.log 2 * (m.β * levelL m.η (arg b)) =
      Real.log 2 * (m.β * (O.under ψ).wideQMove m Vbar VLbar x b)
    rw [show levelL m.η (arg b) = (O.under ψ).wideQMove m Vbar VLbar x b from
      (congrArg (levelL m.η) (harg b)).trans (hQ b).symm]

/-- Existence of a measurable behaviour following the continuum present-stay rule. -/
theorem exists_followsMove_measurable (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) :
    ∃ φ : S → Ar → ℝ, O.FollowsMove m Vbar VLbar φ ∧
      ∀ b, Measurable fun x => φ x b := by
  classical
  obtain ⟨φ, hpick, hmeas, hs⟩ := exists_picksOwn_bridge (O := O) (m := m)
    (Vbar := Vbar) (VLbar := VLbar) hO hζ hp₀ hωr hV h1 hVL h0
  refine ⟨φ, ?_, hmeas⟩
  rw [O.followsMove_iff_moveRuleFor]
  refine ⟨hpick.1, fun x hx => ?_⟩
  have hsolve := (hpick.2 x hx).1
  have hq : φ x ∈ lawsOn (Finset.univ.toList : List Ar) := by
    rw [WideOpen.lawsOn_univ_eq_probs]
    exact hsolve.prob
  have hown := ownLaw_update_eq_widePiMove (O := O) (m := m) (Vbar := Vbar)
    (VLbar := VLbar) hO hζ hpick.1 hs hx hq
  rw [Function.update_eq_self] at hown
  rw [O.moveRuleFor_numbers m Vbar VLbar hx]
  exact hsolve.trans hown

end SafeAgents.WideMoveMeasurableExists

import Trial.Power.WideMoveLinearIntegrableExists

/-!
# Present-stay continuity when every landing is terminal

At a state whose landings are almost surely terminal, the old derived numbers in a
one-state update are just the terminal data.  Consequently the present-stay action
value is continuous in the updated law for a completely arbitrary old behaviour.
If this holds at every nonterminal state, the general rank-induction construction
therefore gives a `FollowsMove` behaviour without any measurability assumption.
-/

set_option maxHeartbeats 2000000

namespace SafeAgents.WideOpen.TerminalLanding

open MeasureTheory Constrained WideGrid Set Filter
open WideRule
open scoped Topology

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} [Fintype Ar] [Fintype H] [Fintype A]

variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]

/-- The numbers read at a terminal state, packaged in the same type as `O.numbers`. -/
def terminalNumbers (Vbar : H → S → ℝ) (VLbar : S → ℝ) : Option H × S → ℝ
  | (some h, x) => Vbar h x
  | (none, x) => VLbar x

/-- At a terminal state the derived numbers of every behaviour are the terminal data. -/
theorem numbers_eq_terminalNumbers_of_mem_terminal {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} {p : S → Ar → ℝ}
    (hO : O.Fits) (hζ : 0 < m.ζ) (hp : IsBehaviour p)
    {y : S} (hy : y ∈ O.terminal) (k : Option H) :
    O.numbers m Vbar VLbar p (k, y) = terminalNumbers Vbar VLbar (k, y) := by
  cases k with
  | none =>
      change (O.under p).wideVL m Vbar VLbar y = VLbar y
      exact WideModel.wideVL_end (hO p hp) Vbar VLbar hy
  | some h =>
      change (O.under p).wideV m Vbar h y = Vbar h y
      exact WideModel.wideV_end (hO p hp) hζ Vbar h hy

/-- If almost every landing from `x` is terminal, the present player count can be
computed with the terminal numbers instead of the old behaviour's derived numbers. -/
theorem countAt_eq_terminalNumbers_of_next_terminal {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} {p : S → Ar → ℝ}
    (hO : O.Fits) (hζ : 0 < m.ζ) (hp : IsBehaviour p)
    (q : Ar → ℝ) (h : H) {x : S}
    (hnext : ∀ᵐ z ∂O.vol x, O.next x z ∈ O.terminal) :
    O.countAt (O.densAt m) id Vbar q h x (O.numbers m Vbar VLbar p) =
      O.countAt (O.densAt m) id Vbar q h x (terminalNumbers Vbar VLbar) := by
  unfold WideOpen.countAt
  split_ifs with hx
  · rfl
  · apply congrArg (fun r : ℝ => 1 + r)
    apply integral_congr_ae
    filter_upwards [hnext] with z hz
    simp only [id_eq]
    rw [numbers_eq_terminalNumbers_of_mem_terminal hO hζ hp hz]

/-- The old long-term continuation is integrable when almost every landing is
terminal, even if the behaviour defining it is nonmeasurable. -/
theorem integrable_later_of_next_terminal {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} {p : S → Ar → ℝ}
    (hO : O.Ok) (hζ : 0 < m.ζ) (hVL : Continuous VLbar) (hp : IsBehaviour p)
    {x : S} (hnext : ∀ᵐ z ∂O.vol x, O.next x z ∈ O.terminal) (b : Ar) :
    Integrable (fun z => O.move b x z * expFactor m.ωr (O.dur b x z) *
      O.numbers m Vbar VLbar p (none, O.next x z)) (O.vol x) := by
  classical
  have hdur : Measurable fun z : Y => O.dur b x z :=
    ((hO.dur_cont b).comp (continuous_const.prodMk continuous_id)).measurable
  have hmeas : Measurable (fun z : Y =>
      expFactor m.ωr (O.dur b x z) * VLbar (O.next x z)) :=
    ((continuous_expFactor m.ωr).measurable.comp hdur).mul
      (hVL.measurable.comp (hO.lands.next_meas x))
  have hexp_cont : Continuous (fun z : Y => expFactor m.ωr (O.dur b x z)) :=
    (continuous_expFactor m.ωr).comp
      ((hO.dur_cont b).comp (continuous_const.prodMk continuous_id))
  obtain ⟨B, hB⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn
    hexp_cont.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_univ (X := S)).exists_bound_of_continuousOn
    hVL.continuousOn
  let W := O.under fun _ b' => if b' = b then (1 : ℝ) else 0
  have hW : W.Ok := hO.under_one b
  have hi := WideModel.integrable_move_mul hW b x hmeas (M := |B| * |M|) (by
    intro z
    rw [abs_mul]
    exact mul_le_mul ((hB z (mem_univ z)).trans (le_abs_self B))
      ((hM (O.next x z) (mem_univ _)).trans (le_abs_self M))
      (abs_nonneg _) (abs_nonneg _))
  change Integrable (fun z => O.move b x z *
    (expFactor m.ωr (O.dur b x z) * VLbar (O.next x z))) (O.vol x) at hi
  apply hi.congr
  filter_upwards [hnext] with z hz
  rw [numbers_eq_terminalNumbers_of_mem_terminal hO.fits hζ hp hz]
  simp only [terminalNumbers, mul_assoc]

/-- The present player count is continuous in the updated law when almost every
landing is terminal.  Only continuity (and compactness) of the terminal data is used. -/
theorem continuousOn_countAt_of_next_terminal {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} {p : S → Ar → ℝ}
    (hO : O.Ok) (hζ : 0 < m.ζ) (hV : ∀ h, Continuous (Vbar h))
    (hp : IsBehaviour p) {x : S}
    (hnext : ∀ᵐ z ∂O.vol x, O.next x z ∈ O.terminal) (h : H) :
    ContinuousOn (fun q => O.countAt (O.densAt m) id Vbar q h x
      (O.numbers m Vbar VLbar p)) (lawsOn (Finset.univ.toList : List Ar)) := by
  rw [lawsOn_univ_eq_probs, continuousOn_iff_continuous_domRestrict]
  obtain ⟨M, hM⟩ := (isCompact_univ (X := S)).exists_bound_of_continuousOn
    (hV h).continuousOn
  have hc := continuous_countAt_of_measurable_bounded
    (Vbar := Vbar) (u := terminalNumbers Vbar VLbar) hO hζ h (hV h).measurable
    ⟨M, fun y => hM y (mem_univ y)⟩ x
  apply hc.congr
  intro q
  exact (countAt_eq_terminalNumbers_of_next_terminal hO.fits hζ hp q.1 h (x := x) hnext).symm

/-- The present-stay action value is continuous in every one-state law update at
a state whose landings are almost surely terminal.  The old behaviour is arbitrary. -/
theorem continuousOn_wideQMove_update_of_next_terminal [DecidableEq S] [Nonempty H]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (hVL0 : ∀ x, 0 ≤ VLbar x)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S} (hx : x ∉ O.terminal)
    (hnext : ∀ᵐ z ∂O.vol x, O.next x z ∈ O.terminal) (b : Ar) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn (Finset.univ.toList : List Ar)) := by
  apply MoveLinearIntegrable.continuousOn_wideQMove_update_of_continuous_counts
    hO hζ hp₀ hωr h1 hp hx hVL0 b
  · intro h
    exact continuousOn_countAt_of_next_terminal hO hζ hV hp hnext h
  · exact integrable_later_of_next_terminal hO hζ hVL hp hnext b

/-- **Arbitrary-behaviour existence for one-step terminal-landing models.**  If
almost every landing from every nonterminal state is terminal, a `FollowsMove`
behaviour exists without any measurability hypothesis on candidate behaviours. -/
theorem exists_followsMove_of_next_terminal [DecidableEq S] [Nonempty H] [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (hVL0 : ∀ x, 0 ≤ VLbar x)
    (hnext : ∀ x ∉ O.terminal, ∀ᵐ z ∂O.vol x, O.next x z ∈ O.terminal) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  apply O.exists_followsMove_of_continuous hO.fits hζ
  intro p hp x hx b
  exact continuousOn_wideQMove_update_of_next_terminal
    hO hζ hp₀ hωr hV h1 hVL hVL0 hp hx (hnext x hx) b

end SafeAgents.WideOpen.TerminalLanding

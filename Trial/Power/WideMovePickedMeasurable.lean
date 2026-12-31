import Trial.Power.WideMoveMeasurableExists
import Trial.Power.WideMoveTransport

/-!
# Picked continuum Move behaviours through the measurable bridge

The one-state bridge equation and the continuum Move equation have the same solutions on
sound numbers.  Their singleton picking criteria also agree, so the bridge construction gives
a measurable `PickedMove` behaviour and uniqueness away from terminal states.
-/

namespace SafeAgents.WideMovePickedMeasurable

open MeasureTheory WideGrid Constrained Set Filter
open SafeAgents WideRule WideOpen WideMoveBridge WideMovePick WideMoveTransport
  WideMoveMeasurableExists WideMoveSufficiencyAudit

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} {m : MetricPar}
  {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [Fintype A] [Fintype H] [Fintype Ar] [Nonempty H] [Nonempty Ar]

open Classical in
/-- On sound old numbers, the bridge solutions at a state are exactly the continuum Move
solutions after the corresponding one-state update. -/
theorem solvesAt_bridge_iff_moveSolvesAt_update
    (hO : O.Ok) (hζ : 0 < m.ζ) {p : S → Ar → ℝ} (hp : IsBehaviour p)
    (hs : Sound ((rule O m).numbers m Vbar VLbar p)) {x : S} (hx : x ∉ O.terminal)
    (q : Ar → ℝ) :
    (rule O m).SolvesAt (own O m) m Vbar VLbar
        ((rule O m).numbers m Vbar VLbar p) x q ↔
      (O.moveStepRule m Vbar VLbar).SolvesAt (Function.update p x q) x := by
  classical
  rw [moveSolvesAt_iff_widePiMove O m]
  simp only [Function.update_self]
  constructor
  · intro h
    have hq : q ∈ lawsOn (Finset.univ.toList : List Ar) := by
      rw [lawsOn_univ_eq_probs]
      exact h.prob
    refine ⟨hq, ?_⟩
    exact h.trans (ownLaw_update_eq_widePiMove hO hζ hp hs hx hq)
  · rintro ⟨hq, h⟩
    have hown := ownLaw_update_eq_widePiMove hO hζ hp hs hx hq
    unfold WideRule.SolvesAt
    rw [hown]
    simpa only [Function.update_self] using h

open Classical in
/-- A picked bridge behaviour with sound numbers is a picked continuum Move behaviour. -/
theorem pickedMove_of_picksOwn_of_sound
    (hO : O.Ok) (hζ : 0 < m.ζ) {p : S → Ar → ℝ}
    (hs : Sound ((rule O m).numbers m Vbar VLbar p))
    (hpick : (rule O m).PicksOwn (own O m) m Vbar VLbar p) :
    O.PickedMove m Vbar VLbar p := by
  classical
  rw [pickedMove_iff_max_movePower]
  have hfollows : O.FollowsMove m Vbar VLbar p := by
    rw [followsMove_iff_stepRule]
    refine ⟨hpick.1, fun x hx => ?_⟩
    have h := (solvesAt_bridge_iff_moveSolvesAt_update hO hζ hpick.1 hs hx (p x)).1
      (hpick.2 x hx).1
    rwa [Function.update_eq_self] at h
  refine ⟨hfollows, fun x hx q hq => ?_⟩
  have hq' : q ∈ lawsOn (Finset.univ.toList : List Ar) := by
    simpa only [Function.update_self] using
      ((moveSolvesAt_iff_widePiMove O m (Function.update p x q) x).1 hq).1
  have hp' : IsBehaviour (Function.update p x q) := isBehaviour_update_of_lawsOn hpick.1 hq'
  have hlower : ∀ y, O.rank y < O.rank x → Function.update p x q y = p y := by
    intro y hy
    have hyx : y ≠ x := by
      intro e
      subst y
      exact Nat.lt_irrefl _ hy
    rw [Function.update_of_ne hyx]
  have hbridge : (rule O m).SolvesAt (own O m) m Vbar VLbar
      ((rule O m).numbers m Vbar VLbar p) x q :=
    (solvesAt_bridge_iff_moveSolvesAt_update hO hζ hpick.1 hs hx q).2 hq
  have hbest := (hpick.2 x hx).2 q hbridge
  let C : (Ar → ℝ) → ℝ := fun r => levelP m.ξ O.humans (fun h => levels m
    ((rule O m).present m Vbar VLbar r ((rule O m).numbers m Vbar VLbar p)) x
      (.inl (some h)))
  change C q < C (p x) ∨ (C q = C (p x) ∧ True) at hbest
  have hCq : C q = O.movePower m Vbar (Function.update p x q) x := by
    simpa only [C, Function.update_self] using
      (bridge_crit_eq_movePower O m hO hζ (Vbar := Vbar) (VLbar := VLbar)
        (φ := p) (ψ := Function.update p x q) (x := x) hpick.1 hp' hlower)
  have hCp : C (p x) = O.movePower m Vbar p x := by
    simpa only [C] using
      (bridge_crit_eq_movePower O m hO hζ (Vbar := Vbar) (VLbar := VLbar)
        (φ := p) (ψ := p) (x := x) hpick.1 hpick.1 (fun _ _ => rfl))
  rw [hCq, hCp] at hbest
  rcases hbest with hlt | ⟨heq, -⟩
  · exact hlt.le
  · exact heq.le

open Classical in
/-- A picked continuum Move behaviour with sound numbers is a picked bridge behaviour. -/
theorem picksOwn_of_pickedMove_of_sound
    (hO : O.Ok) (hζ : 0 < m.ζ) {p : S → Ar → ℝ}
    (hs : Sound ((rule O m).numbers m Vbar VLbar p))
    (hpicked : O.PickedMove m Vbar VLbar p) :
    (rule O m).PicksOwn (own O m) m Vbar VLbar p := by
  classical
  rw [pickedMove_iff_max_movePower] at hpicked
  rcases hpicked with ⟨hfollows, hmax⟩
  have hp : IsBehaviour p := hfollows.1
  refine ⟨hp, fun x hx => ?_⟩
  constructor
  · have hsolve := ((followsMove_iff_stepRule O m Vbar VLbar).1 hfollows).2 x hx
    apply (solvesAt_bridge_iff_moveSolvesAt_update hO hζ hp hs hx (p x)).2
    simpa only [Function.update_eq_self] using hsolve
  · intro q hq
    have hq' : q ∈ lawsOn (Finset.univ.toList : List Ar) := by
      rw [lawsOn_univ_eq_probs]
      exact hq.prob
    have hp' : IsBehaviour (Function.update p x q) := isBehaviour_update_of_lawsOn hp hq'
    have hlower : ∀ y, O.rank y < O.rank x → Function.update p x q y = p y := by
      intro y hy
      have hyx : y ≠ x := by
        intro e
        subst y
        exact Nat.lt_irrefl _ hy
      rw [Function.update_of_ne hyx]
    have hqmove : (O.moveStepRule m Vbar VLbar).SolvesAt (Function.update p x q) x :=
      (solvesAt_bridge_iff_moveSolvesAt_update hO hζ hp hs hx q).1 hq
    have hle := hmax x hx q hqmove
    let C : (Ar → ℝ) → ℝ := fun r => levelP m.ξ O.humans (fun h => levels m
      ((rule O m).present m Vbar VLbar r ((rule O m).numbers m Vbar VLbar p)) x
        (.inl (some h)))
    change C q < C (p x) ∨ (C q = C (p x) ∧ True)
    have hCq : C q = O.movePower m Vbar (Function.update p x q) x := by
      simpa only [C, Function.update_self] using
        (bridge_crit_eq_movePower O m hO hζ (Vbar := Vbar) (VLbar := VLbar)
          (φ := p) (ψ := Function.update p x q) (x := x) hp hp' hlower)
    have hCp : C (p x) = O.movePower m Vbar p x := by
      simpa only [C] using
        (bridge_crit_eq_movePower O m hO hζ (Vbar := Vbar) (VLbar := VLbar)
          (φ := p) (ψ := p) (x := x) hp hp (fun _ _ => rfl))
    rw [← hCq, ← hCp] at hle
    rcases hle.lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, trivial⟩

/-- On sound numbers, the continuum and bridge picked predicates coincide. -/
theorem pickedMove_iff_picksOwn_of_sound
    (hO : O.Ok) (hζ : 0 < m.ζ) {p : S → Ar → ℝ}
    (hs : Sound ((rule O m).numbers m Vbar VLbar p)) :
    O.PickedMove m Vbar VLbar p ↔
      (rule O m).PicksOwn (own O m) m Vbar VLbar p := by
  constructor
  · exact picksOwn_of_pickedMove_of_sound hO hζ hs
  · exact pickedMove_of_picksOwn_of_sound hO hζ hs

/-- For a measurable behaviour, the continuum and bridge picked predicates coincide under the
standard continuity and positivity hypotheses. -/
theorem pickedMove_iff_picksOwn_of_measurable (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) (hpM : ∀ b, Measurable fun x => p x b) :
    O.PickedMove m Vbar VLbar p ↔
      (rule O m).PicksOwn (own O m) m Vbar VLbar p :=
  pickedMove_iff_picksOwn_of_sound hO hζ
    (sound_bridge_numbers_of_measurable hO hζ hp₀ hωr hV h1 hVL h0 hp hpM)

/-- Existence of a measurable picked behaviour for the continuum present-stay rule. -/
theorem exists_pickedMove_measurable (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x) :
    ∃ p : S → Ar → ℝ, O.PickedMove m Vbar VLbar p ∧
      ∀ b, Measurable fun x => p x b := by
  classical
  obtain ⟨p, hpick, hmeas, hs⟩ := exists_picksOwn_bridge (O := O) (m := m)
    (Vbar := Vbar) (VLbar := VLbar) hO hζ hp₀ hωr hV h1 hVL h0
  exact ⟨p, pickedMove_of_picksOwn_of_sound hO hζ hs hpick, hmeas⟩

/-- Measurable picked continuum Move behaviours agree at every nonterminal state. -/
theorem pickedMove_measurable_unique (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {p p' : S → Ar → ℝ} (hp : O.PickedMove m Vbar VLbar p)
    (hp' : O.PickedMove m Vbar VLbar p')
    (hpM : ∀ b, Measurable fun x => p x b) (hpM' : ∀ b, Measurable fun x => p' x b)
    {x : S} (hx : x ∉ O.terminal) : p x = p' x := by
  have hpB : IsBehaviour p := (PickedMove.followsMove (O := O) Vbar VLbar hp).1
  have hpB' : IsBehaviour p' := (PickedMove.followsMove (O := O) Vbar VLbar hp').1
  have hown : (rule O m).PicksOwn (own O m) m Vbar VLbar p :=
    (pickedMove_iff_picksOwn_of_measurable hO hζ hp₀ hωr hV h1 hVL h0 hpB hpM).1 hp
  have hown' : (rule O m).PicksOwn (own O m) m Vbar VLbar p' :=
    (pickedMove_iff_picksOwn_of_measurable hO hζ hp₀ hωr hV h1 hVL h0 hpB' hpM').1 hp'
  exact WideRule.picksOwn_unique hO.fits (WideMoveMeasurableExists.bridge_lowers hO) hζ
    (own_ok O hO m).separates hown hown' hx

end SafeAgents.WideMovePickedMeasurable

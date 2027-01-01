import Trial.Power.WideMoveDirect
import Trial.Power.WideMoveSound

/-!
# Measurable modifications with the same metric numbers

Measurability of a behaviour is sufficient, but not necessary, for soundness of its
metric numbers.  This module isolates the exact transfer principle: a measurable
behaviour with the same `WideOpen.numbers` supplies sound numbers, and hence the
one-state `wideQMove` continuity theorem, for a possibly nonmeasurable behaviour.
No agreement between the two behaviours is needed for that continuity transfer.

For `FollowsMove` itself there is a second, purely algebraic transfer.  The fixed-point
equation reads only the metric numbers and the present choice at each nonterminal state.
Consequently a numbers-preserving modification which also preserves all nonterminal
choices preserves `FollowsMove` in both directions.  Resetting only terminal choices
gives a concrete measurable modification when the behaviour is measurable off the
terminal set; its choices on terminal states may be completely arbitrary.
-/

namespace SafeAgents.WideOpen.MeasurableModification

open MeasureTheory Constrained Set Filter
open scoped Topology

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
  {O : WideOpen H A Ar J S Y} {m : MetricPar}
  {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  [Fintype A] [Fintype H] [Fintype Ar]

/-- Equality of the original metric numbers gives equality of the numbers of the
trivial `WideRule` used by the soundness and continuity APIs. -/
theorem continuityRule_numbers_eq_of_numbers_eq {p p' : S → Ar → ℝ}
    (h : O.numbers m Vbar VLbar p = O.numbers m Vbar VLbar p') :
    (continuityRule O).numbers m Vbar VLbar p =
      (continuityRule O).numbers m Vbar VLbar p' := by
  funext y
  rcases y with ⟨k, x⟩
  cases k with
  | inl k => exact congrFun h (k, x)
  | inr e => exact e.elim

/-- Behaviours which agree at every nonterminal state have the same metric numbers,
without any measurability assumption.  Terminal choices are invisible to both player
counts and counts of powerlessness. -/
theorem numbers_eq_of_eq_on_nonterminal (hO : O.Fits) (hζ : 0 < m.ζ)
    {p p' : S → Ar → ℝ} (hp : IsBehaviour p) (hp' : IsBehaviour p')
    (hEq : ∀ x, x ∉ O.terminal → p x = p' x) :
    O.numbers m Vbar VLbar p = O.numbers m Vbar VLbar p' := by
  funext y
  rcases y with ⟨k, x⟩
  cases k with
  | none =>
      exact wideVL_congr_later hO hζ hp hp' x
        (fun y hy _ => hEq y hy) (fun hx => hEq x hx)
  | some i =>
      exact wideV_congr_later hO hζ hp hp' x
        (fun y hy _ => hEq y hy) (fun hx => hEq x hx) i

/-- The trivial-rule version of `numbers_eq_of_eq_on_nonterminal`. -/
theorem continuityRule_numbers_eq_of_eq_on_nonterminal (hO : O.Fits) (hζ : 0 < m.ζ)
    {p p' : S → Ar → ℝ} (hp : IsBehaviour p) (hp' : IsBehaviour p')
    (hEq : ∀ x, x ∉ O.terminal → p x = p' x) :
    (continuityRule O).numbers m Vbar VLbar p =
      (continuityRule O).numbers m Vbar VLbar p' :=
  continuityRule_numbers_eq_of_numbers_eq
    (numbers_eq_of_eq_on_nonterminal hO hζ hp hp' hEq)

/-- `FollowsMove` transfers across a modification which preserves both the metric
numbers and every nonterminal choice.  This direction starts with the modified
behaviour and concludes for the original one. -/
theorem followsMove_of_numbers_eq_of_eq_on_nonterminal
    {p p' : S → Ar → ℝ} (hp : IsBehaviour p)
    (hnum : O.numbers m Vbar VLbar p = O.numbers m Vbar VLbar p')
    (hEq : ∀ x, x ∉ O.terminal → p x = p' x)
    (hFollow : O.FollowsMove m Vbar VLbar p') :
    O.FollowsMove m Vbar VLbar p := by
  rw [O.followsMove_iff_moveRuleFor] at hFollow ⊢
  refine ⟨hp, fun x hx => ?_⟩
  rw [hEq x hx, hnum]
  exact hFollow.2 x hx

/-- The symmetric `FollowsMove` transfer, starting with the original behaviour. -/
theorem followsMove_modification_of_numbers_eq_of_eq_on_nonterminal
    {p p' : S → Ar → ℝ} (hp' : IsBehaviour p')
    (hnum : O.numbers m Vbar VLbar p = O.numbers m Vbar VLbar p')
    (hEq : ∀ x, x ∉ O.terminal → p x = p' x)
    (hFollow : O.FollowsMove m Vbar VLbar p) :
    O.FollowsMove m Vbar VLbar p' := by
  apply followsMove_of_numbers_eq_of_eq_on_nonterminal hp' hnum.symm
  · intro x hx
    exact (hEq x hx).symm
  · exact hFollow

section Topology

variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [Nonempty H] [Nonempty Ar]

/-- A measurable behaviour with the same metric numbers makes the numbers of an
arbitrary, possibly nonmeasurable, behaviour sound.  Notice that `p` itself need not
be a behaviour for this soundness transfer; the next theorem adds that hypothesis
because the one-state update needs it. -/
theorem sound_numbers_of_measurable_of_numbers_eq
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {p p' : S → Ar → ℝ} (hp' : IsBehaviour p')
    (hp'M : ∀ b, Measurable fun x => p' x b)
    (hnum : O.numbers m Vbar VLbar p = O.numbers m Vbar VLbar p') :
    WideRule.Sound ((continuityRule O).numbers m Vbar VLbar p) := by
  rw [continuityRule_numbers_eq_of_numbers_eq hnum]
  exact sound_numbers_of_measurable hO hζ hp₀ hωr hV h1 hVL h0 hp' hp'M

/-- One-state `wideQMove` continuity transfers from a measurable behaviour with the
same metric numbers.  Unlike `wideQMove_contOn_of_measurable`, this theorem imposes
no measurability condition on `p`, and unlike a `FollowsMove` transfer it does not
require `p` and `p'` to agree at nonterminal states. -/
theorem wideQMove_contOn_of_measurable_of_numbers_eq [DecidableEq S]
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {p p' : S → Ar → ℝ} (hp : IsBehaviour p) (hp' : IsBehaviour p')
    (hp'M : ∀ b, Measurable fun x => p' x b)
    (hnum : O.numbers m Vbar VLbar p = O.numbers m Vbar VLbar p')
    (x : S) (hx : x ∉ O.terminal) (b : Ar) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn Finset.univ.toList) := by
  exact MoveSound.wideQMove_contOn_of_sound hO hζ hp₀ hωr hV h1 hp
    (sound_numbers_of_measurable_of_numbers_eq hO hζ hp₀ hωr hV h1 hVL h0 hp' hp'M hnum)
    x hx b

/-- Under a measurable numbers modification, the two one-state updated action-value
maps are not merely both continuous: they are exactly equal at every law. -/
theorem wideQMove_update_eq_of_measurable_of_numbers_eq [DecidableEq S]
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {p p' : S → Ar → ℝ} (hp : IsBehaviour p) (hp' : IsBehaviour p')
    (hp'M : ∀ b, Measurable fun x => p' x b)
    (hnum : O.numbers m Vbar VLbar p = O.numbers m Vbar VLbar p')
    {x : S} (hx : x ∉ O.terminal) {q : Ar → ℝ}
    (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) (b : Ar) :
    (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b =
      (O.under (Function.update p' x q)).wideQMove m Vbar VLbar x b := by
  have hs : WideRule.Sound ((continuityRule O).numbers m Vbar VLbar p) :=
    sound_numbers_of_measurable_of_numbers_eq hO hζ hp₀ hωr hV h1 hVL h0 hp' hp'M hnum
  have hs' : WideRule.Sound ((continuityRule O).numbers m Vbar VLbar p') :=
    sound_numbers_of_measurable hO hζ hp₀ hωr hV h1 hVL h0 hp' hp'M
  have hnumC := continuityRule_numbers_eq_of_numbers_eq hnum
  rw [MoveSound.wideQMove_update_eq_levelL_staySplit hO hζ hp hq hx hs b,
    MoveSound.wideQMove_update_eq_levelL_staySplit hO hζ hp' hq hx hs' b]
  rw [hnumC]

/-- If every behaviour has a measurable behaviour with the same metric numbers, then
the full arbitrary-behaviour continuity hypothesis `hcont` of
`exists_followsMove_of_continuous` holds.  This is an explicit sufficient condition;
the theorem does not assert that such a modification exists for every behaviour. -/
theorem hcont_of_measurable_numbers_modifications [DecidableEq S]
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hmod : ∀ p : S → Ar → ℝ, IsBehaviour p →
      ∃ p' : S → Ar → ℝ, IsBehaviour p' ∧
        (∀ b, Measurable fun x => p' x b) ∧
        O.numbers m Vbar VLbar p = O.numbers m Vbar VLbar p') :
    ∀ p : S → Ar → ℝ, IsBehaviour p → ∀ x ∉ O.terminal, ∀ b : Ar,
      ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
        (lawsOn Finset.univ.toList) := by
  intro p hp x hx b
  obtain ⟨p', hp', hp'M, hnum⟩ := hmod p hp
  exact wideQMove_contOn_of_measurable_of_numbers_eq hO hζ hp₀ hωr hV h1 hVL h0
    hp hp' hp'M hnum x hx b

end Topology

open Classical in
/-- The zero extension of a behaviour by zero on terminal states.  Measurability of
this function is precisely the off-terminal measurability hypothesis used below. -/
noncomputable def offTerminal (O : WideOpen H A Ar J S Y) (p : S → Ar → ℝ) :
    S → Ar → ℝ :=
  fun x b => if x ∈ O.terminal then 0 else p x b

open Classical in
/-- Replace all terminal choices by the uniform soft law with zero scores, leaving
nonterminal choices unchanged. -/
noncomputable def terminalReset (O : WideOpen H A Ar J S Y) (m : MetricPar)
    (p : S → Ar → ℝ) : S → Ar → ℝ :=
  fun x b => if x ∈ O.terminal then
    softRule Finset.univ m.β (fun _ => 0) b else offTerminal O p x b

/-- Resetting terminal choices preserves the behaviour axioms. -/
theorem terminalReset_isBehaviour [Nonempty Ar] {p : S → Ar → ℝ} (hp : IsBehaviour p) :
    IsBehaviour (terminalReset O m p) := by
  classical
  constructor
  · intro x b
    by_cases hx : x ∈ O.terminal
    · simpa [terminalReset, hx] using
        (softRule_nonneg (Finset.univ : Finset Ar) m.β (fun _ : Ar => (0 : ℝ)) b)
    · simpa [terminalReset, offTerminal, hx] using hp.nonneg x b
  · intro x
    by_cases hx : x ∈ O.terminal
    · simpa [terminalReset, hx] using
        (softRule_sum (Finset.univ_nonempty : (Finset.univ : Finset Ar).Nonempty)
          m.β (fun _ : Ar => (0 : ℝ)))
    · simpa [terminalReset, offTerminal, hx] using hp.sum_one x

/-- The terminal reset agrees with the original behaviour away from terminal states. -/
theorem terminalReset_eq_of_not_terminal {p : S → Ar → ℝ} {x : S}
    (hx : x ∉ O.terminal) : terminalReset O m p x = p x := by
  classical
  funext b
  simp [terminalReset, offTerminal, hx]

section OffTerminalMeasurable

variable [MeasurableSpace S]

/-- Global measurability implies the off-terminal measurability hypothesis, so the
results below strictly weaken the usual measurability assumption on terminal choices. -/
theorem measurable_offTerminal_of_measurable (hterm : MeasurableSet O.terminal)
    {p : S → Ar → ℝ} (hpM : ∀ b, Measurable fun x => p x b) :
    ∀ b, Measurable fun x => offTerminal O p x b := by
  classical
  intro b
  unfold offTerminal
  exact Measurable.ite hterm measurable_const (hpM b)

/-- Off-terminal measurability makes the terminal reset measurable, even when the
original terminal choices are arbitrary and nonmeasurable. -/
theorem measurable_terminalReset (hterm : MeasurableSet O.terminal) {p : S → Ar → ℝ}
    (hpM : ∀ b, Measurable fun x => offTerminal O p x b) :
    ∀ b, Measurable fun x => terminalReset O m p x b := by
  classical
  intro b
  unfold terminalReset
  exact Measurable.ite hterm measurable_const (hpM b)

end OffTerminalMeasurable

/-- A terminal reset has exactly the same metric numbers as the original behaviour. -/
theorem numbers_terminalReset [Nonempty Ar] (hO : O.Fits) (hζ : 0 < m.ζ)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) :
    O.numbers m Vbar VLbar p = O.numbers m Vbar VLbar (terminalReset O m p) := by
  apply numbers_eq_of_eq_on_nonterminal hO hζ hp (terminalReset_isBehaviour hp)
  intro x hx
  exact (terminalReset_eq_of_not_terminal (O := O) (m := m) hx).symm

/-- Resetting terminal choices preserves `FollowsMove` in both directions. -/
theorem followsMove_terminalReset_iff [Nonempty Ar] (hO : O.Fits) (hζ : 0 < m.ζ)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) :
    O.FollowsMove m Vbar VLbar p ↔
      O.FollowsMove m Vbar VLbar (terminalReset O m p) := by
  have hnum := numbers_terminalReset (O := O) (m := m) (Vbar := Vbar) (VLbar := VLbar)
    hO hζ hp
  have hEq : ∀ x, x ∉ O.terminal → p x = terminalReset O m p x := fun x hx =>
    (terminalReset_eq_of_not_terminal (O := O) (m := m) hx).symm
  constructor
  · exact followsMove_modification_of_numbers_eq_of_eq_on_nonterminal
      (terminalReset_isBehaviour hp) hnum hEq
  · exact followsMove_of_numbers_eq_of_eq_on_nonterminal hp hnum hEq

section OffTerminalTopology

variable [TopologicalSpace J] [CompactSpace J]
  [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [Nonempty H] [Nonempty Ar]

/-- Soundness of the numbers of a behaviour which is measurable only off the terminal
set.  Its terminal choices may be arbitrary. -/
theorem sound_numbers_of_measurable_offTerminal
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {p : S → Ar → ℝ} (hp : IsBehaviour p)
    (hpM : ∀ b, Measurable fun x => offTerminal O p x b) :
    WideRule.Sound ((continuityRule O).numbers m Vbar VLbar p) := by
  exact sound_numbers_of_measurable_of_numbers_eq hO hζ hp₀ hωr hV h1 hVL h0
    (terminalReset_isBehaviour hp) (measurable_terminalReset hO.end_meas hpM)
    (numbers_terminalReset hO.fits hζ hp)

/-- One-state `wideQMove` continuity for a possibly nonmeasurable behaviour which is
measurable off the terminal set.  No condition is imposed on its terminal choices. -/
theorem wideQMove_contOn_of_measurable_offTerminal [DecidableEq S]
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    {p : S → Ar → ℝ} (hp : IsBehaviour p)
    (hpM : ∀ b, Measurable fun x => offTerminal O p x b)
    (x : S) (hx : x ∉ O.terminal) (b : Ar) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn Finset.univ.toList) := by
  exact MoveSound.wideQMove_contOn_of_sound hO hζ hp₀ hωr hV h1 hp
    (sound_numbers_of_measurable_offTerminal hO hζ hp₀ hωr hV h1 hVL h0 hp hpM) x hx b

/-- `FollowsMove` exists for a behaviour that is measurable off the terminal set; terminal
choices may be completely arbitrary. -/
theorem exists_followsMove_of_measurable_offTerminal [DecidableEq S]
    (hO : O.Ok) (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hmod : ∀ p : S → Ar → ℝ, IsBehaviour p →
      ∀ b, Measurable fun x => offTerminal O p x b) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  apply O.exists_followsMove_of_continuous hO.fits hζ
  intro p hp x hx b
  exact wideQMove_contOn_of_measurable_offTerminal hO hζ hp₀ hωr hV h1 hVL h0 hp (hmod p hp) x hx b

end OffTerminalTopology

end SafeAgents.WideOpen.MeasurableModification

import SafeAgents.Power.Axioms.SMInstPath
import SafeAgents.Power.Axioms.SMInstSums
import SafeAgents.Power.Axioms.SMFirstTEvClaim

/-!
# The instant forms of T and the first theorem of the level T under the instant reading

`notes/phase-a-g-semimarkov.md`, Section 3.6. The forms of Proposition 5 under the instant
reading are `λ ld S` and `−λ ld S` of an instant sum `S` of the path of P along a play, in two
readings of the end (`SafeAgents/Power/Axioms/SMInstSums.lean`): `instSum`, the end weight
`1/(1 − γ)`, and `instEndSum`, the end weight 1.

* **Step plays** (`SMTPAtStep`): plays whose instant path is the step path of their event pairs
  (`TimedSit.instPath_stepPath_iff`). Their durations are `≥ 0` and sum to the duration of the
  play (`TimedSit.eventPairs_play_dur`); they are plays per event (`SMTPAtStep.ev`) and under the
  instant reading (`SMTPAtStep.inst`); every play of the duration 0 with P at its end state equal
  to P at its last start state is one (`smTPAtStep_of_dur_zero`).
* **The forms** on step plays (`SMTPSecondFormStep`, `SMTPThirdFormStep` with the end weight
  `1/(1 − γ)`; `SMTPSecondFormStepEnd`, `SMTPThirdFormStepEnd` with the end weight 1) and on all
  plays with an instant path (`SMTPSecondFormInst`, …, `SMTPThirdFormInstEnd`); the latter give
  the former (`smTPStepForms_of_inst`).
* **End weight 1** (`SMFirstTheoremTStepEnd`): under the hypotheses of `SMFirstTheoremTEv` T has
  the instant form with the end weight 1 on step plays [proved]: the forms per event are those on
  step plays (`smTPSecondFormStepEnd_of_ev`, `instEndSum_stepPath`).
* **End weight `1/(1 − γ)`** (`SMFirstTheoremTStep`): [proved] (`SMInstTZero.lean`), since under
  its axioms every step play has the duration 0 (`smStepZero_of_axioms`). With the parameters of the
  form with the end weight 1 it holds exactly when every step play has the duration 0
  (`SMStepZero`, `smTPStepSum_iff`); so it holds when every step play has the duration 0
  (`SMFirstTheoremTStepZero`, [proved]). Positive durations make the two instant sums differ
  (`instSum_lt_instEndSum`), so the end-weight-1 proof does not transfer.
* **Under the instant readings** (`SMFirstTheoremTInst`, `SMFirstTheoremTInstEnd`): [disproved],
  by `SMInstT.exists_axiomsTInst_not_linear` (`SMInstTBend.lean`): only plays of duration 0 have an
  instant path, and there T stays free where P is negative.
  `SafeAgents/Power/Axioms/SMSplitExposure*.lean` proves exposure and the end-state path claim.

The claims `SMFirstTheoremTInst` and `SMFirstTheoremTInstEnd` are stated in
`Trial/Power/SMInstClaims.lean`.
-/

namespace SafeAgents

/-! ### Plays and their pairs -/

/-- **The durations of the event pairs of a list sum to the time from its head to its last
element.**

* `X`: the states (implicit)
* `f`, `t`: the values and the times
* `l`: the list after the head
* `v`: the head
* `qs`: the pairs before the last
* `y`: the last value
* `a`: the list before the last element
* `w`: the last element
* `he`: `eventPairs f t (v :: l) = qs ++ [(y, 1)]`
* `hl`: `v :: l = a ++ [w]`

The result is that the durations of `qs` sum to `t w − t v`. -/
theorem eventPairs_sum_snd {X : Type} (f t : X → ℝ) :
    ∀ (l : List X) (v : X) (qs : List (ℝ × ℝ)) (y : ℝ) (a : List X) (w : X),
      eventPairs f t (v :: l) = qs ++ [(y, 1)] → v :: l = a ++ [w] →
      (qs.map Prod.snd).sum = t w - t v
  | [], v, qs, y, a, w, he, hl => by
    rcases qs with _ | ⟨q, qs⟩
    · rcases a with _ | ⟨a₀, a⟩
      · obtain ⟨rfl, -⟩ := List.cons.inj hl
        simp
      · have := congrArg List.length hl
        simp at this
    · have := congrArg List.length he
      simp [eventPairs] at this
  | v' :: l, v, qs, y, a, w, he, hl => by
    rcases qs with _ | ⟨q, qs⟩
    · exact (eventPairs_cons_ne_nil f t v' l (List.cons.inj he).2).elim
    obtain ⟨rfl, he'⟩ := List.cons.inj he
    rcases a with _ | ⟨a₀, a⟩
    · have := congrArg List.length hl
      simp at this
    · obtain ⟨-, hl'⟩ := List.cons.inj hl
      rw [List.map_cons, List.sum_cons, eventPairs_sum_snd f t l v' qs y a w he' hl']
      ring

namespace TimedSit

/-- **The durations of the event pairs of a play** are `≥ 0` and sum to the duration of the
play.

* `P`: the aggregate object over ℝ
* `σ`: the timed situation over ℝ
* `hA`: `σ` is admissible
* `x`: the start state of the play
* `hist`: the play
* `hp`: it is a play
* `qs`: the pairs before the last
* `y`: the last value
* `he`: the event pairs of the play are `qs ++ [(y, 1)]`

The result is `(∀ p ∈ qs, 0 ≤ p.2) ∧ Σ d_k = t (endState x hist) − t x`. -/
theorem eventPairs_play_dur (P : PPObject ℝ) (σ : TimedSit ℝ) (hA : σ.Adm) (x : σ.X)
    (hist : List (Move σ.S σ.X)) (hp : σ.IsPlay x hist) (qs : List (ℝ × ℝ)) (y : ℝ)
    (he : eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = qs ++ [(y, 1)]) :
    (∀ p ∈ qs, 0 ≤ p.2) ∧
      (qs.map Prod.snd).sum = σ.t (EventGameForm.endState x hist) - σ.t x := by
  have hl : σ.W.startSeq x hist = x :: (hist.filter fun m => σ.W.wp m.e m.y).map Move.dst := rfl
  have hne : σ.W.startSeq x hist ≠ [] := by rw [hl]; exact List.cons_ne_nil _ _
  constructor
  · obtain ⟨qs', y', h', hq'⟩ := evValid_eventPairs (σ.ppv P) σ.t _ hne
      (startSeq_timeMono hA.2 x hist hp.2.1)
    rw [he] at h'
    rw [(List.append_inj' h' rfl).1]
    exact hq'
  · obtain ⟨a₀, w₀, ha₀, hw₀⟩ := σ.time_endState hA.2 x hist hp.2.1
    rw [hl] at he ha₀
    rw [eventPairs_sum_snd (σ.ppv P) σ.t _ x qs y a₀ w₀ he ha₀, hw₀]

/-- **A play of the duration 0 has the instant path of P at its end state, constant from the
start.**

* `P`: the aggregate object over ℝ
* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play
* `h0`: its duration is 0

The result is `InstPath P σ x hist (stepPath [] (σ.ppv P (endState x hist)))`. -/
theorem instPath_of_dur_zero (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X)
    (hist : List (Move σ.S σ.X)) (h0 : σ.t (EventGameForm.endState x hist) - σ.t x = 0) :
    InstPath P σ x hist (stepPath [] (σ.ppv P (EventGameForm.endState x hist))) := by
  refine ⟨fun u hu => stepPath_neg _ _ hu, fun u hu hD => ?_, fun u hu => ?_⟩
  · rw [h0] at hD
    exact absurd hD (not_lt.2 hu)
  · rw [h0] at hu
    simp [stepPath, not_lt.2 hu]

end TimedSit

/-! ### Step plays -/

/-- **a step play**: some play of some admissible timed situation with unit weights and counted
humans has the event pairs `qs ++ [(y, 1)]`, the instant path `stepPath qs y` (the state
constant between events, `TimedSit.instPath_stepPath_iff`) and the value `v` of T.

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ
* `qs`: the event pairs before the last
* `y`: the value of P at the last start state
* `v`: the value of T

The result is the proposition that `(qs, y, v)` is realised by a step play. -/
def SMTPAtStep (P : PPObject ℝ) (T : TPObject ℝ) (qs : List (ℝ × ℝ)) (y v : ℝ) : Prop :=
  ∃ (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)), σ.Adm ∧ σ.Unit ∧
    σ.humans ≠ [] ∧ σ.IsPlay x hist ∧
    eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = qs ++ [(y, 1)] ∧
    InstPath P σ x hist (stepPath qs y) ∧ σ.tpv T x hist = v

/-- **A step play is a play per event.**

* `P`, `T`: the objects over ℝ (implicit)
* `qs`, `y`, `v`: the pairs, the last value and the value of T (implicit)
* `h`: `SMTPAtStep P T qs y v`

The result is `SMTPAtEv P T (qs ++ [(y, 1)]) v`. -/
theorem SMTPAtStep.ev {P : PPObject ℝ} {T : TPObject ℝ} {qs : List (ℝ × ℝ)} {y v : ℝ}
    (h : SMTPAtStep P T qs y v) : SMTPAtEv P T (qs ++ [(y, 1)]) v := by
  obtain ⟨σ, x, hist, hA, hU, hh, hp, he, -, hv⟩ := h
  exact ⟨σ, x, hist, hA, hU, hh, hp, he, hv⟩

/-- **The durations of a step play are `≥ 0`.**

* `p`: a pair of numbers
* `P`, `T`: the objects over ℝ (implicit)
* `qs`, `y`, `v`: the pairs, the last value and the value of T (implicit)
* `h`: `SMTPAtStep P T qs y v`

The result is `∀ p ∈ qs, 0 ≤ p.2`. -/
theorem SMTPAtStep.dur_nonneg {P : PPObject ℝ} {T : TPObject ℝ} {qs : List (ℝ × ℝ)} {y v : ℝ}
    (h : SMTPAtStep P T qs y v) : ∀ p ∈ qs, 0 ≤ p.2 := by
  obtain ⟨σ, x, hist, hA, -, -, hp, he, -, -⟩ := h
  exact (σ.eventPairs_play_dur P hA x hist hp qs y he).1

/-- **A step play is a play under the instant reading**, with the path `stepPath qs y` and the
duration the sum of the durations.

* `P`, `T`: the objects over ℝ (implicit)
* `qs`, `y`, `v`: the pairs, the last value and the value of T (implicit)
* `h`: `SMTPAtStep P T qs y v`

The result is `SMTPAtInst P T (stepPath qs y) D v`, with `D` the sum of the durations of `qs`. -/
theorem SMTPAtStep.inst {P : PPObject ℝ} {T : TPObject ℝ} {qs : List (ℝ × ℝ)} {y v : ℝ}
    (h : SMTPAtStep P T qs y v) : SMTPAtInst P T (stepPath qs y) (qs.map Prod.snd).sum v := by
  obtain ⟨σ, x, hist, hA, hU, hh, hp, he, hI, hv⟩ := h
  exact ⟨σ, x, hist, hA, hU, hh, hp, (σ.eventPairs_play_dur P hA x hist hp qs y he).2.symm, hI,
    hv⟩

/-- **A play of the duration 0 whose end state has the value of P at its last start state is a
step play** (`TimedSit.instPath_stepPath_iff`: no age is to be exposed).

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ
* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play
* `qs`: the pairs before the last
* `y`: the last value
* `hA`: `σ` is admissible
* `hU`: `σ` has unit weights
* `hh`: `σ` counts some human
* `hp`: `hist` is a play from `x`
* `h0`: its duration is 0
* `he`: its event pairs are `qs ++ [(y, 1)]`
* `hy`: P at its end state is `y`

The result is `SMTPAtStep P T qs y (σ.tpv T x hist)`. -/
theorem smTPAtStep_of_dur_zero (P : PPObject ℝ) (T : TPObject ℝ) (σ : TimedSit ℝ) (x : σ.X)
    (hist : List (Move σ.S σ.X)) (qs : List (ℝ × ℝ)) (y : ℝ) (hA : σ.Adm) (hU : σ.Unit)
    (hh : σ.humans ≠ []) (hp : σ.IsPlay x hist)
    (h0 : σ.t (EventGameForm.endState x hist) - σ.t x = 0)
    (he : eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = qs ++ [(y, 1)])
    (hy : σ.ppv P (EventGameForm.endState x hist) = y) :
    SMTPAtStep P T qs y (σ.tpv T x hist) :=
  ⟨σ, x, hist, hA, hU, hh, hp, he, (σ.instPath_stepPath_iff P hA x hist hp qs y he).2
    ⟨fun u hu hD => absurd hD (by rw [h0]; exact not_lt.2 hu),
      fun u _ hu hD _ => absurd hD (by rw [h0]; exact not_lt.2 hu), hy⟩, rfl⟩

/-- **every step play has the duration 0**: every play of an admissible timed situation with unit
weights and counted humans whose instant path is the step path of its event pairs has event
pairs of the duration 0 only.

* `P`: the aggregate object over ℝ

The result is that proposition. -/
def SMStepZero (P : PPObject ℝ) : Prop :=
  ∀ (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)) (qs : List (ℝ × ℝ)) (y : ℝ),
    σ.Adm → σ.Unit → σ.humans ≠ [] → σ.IsPlay x hist →
    eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = qs ++ [(y, 1)] →
    InstPath P σ x hist (stepPath qs y) → ∀ p ∈ qs, p.2 = 0

/-! ### The forms -/

/-- **T is `c ld` of the instant sum with the end weight `1/(1 − γ)` on step plays.**

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ
* `c`: the factor
* `γ`: the discount factor
* `η`: the exponent

The result is that proposition. -/
def SMTPStepSum (P : PPObject ℝ) (T : TPObject ℝ) (c γ η : ℝ) : Prop :=
  ∀ (qs : List (ℝ × ℝ)) (y v : ℝ), SMTPAtStep P T qs y v →
    v = c * Real.logb 2 (instSum γ η (stepPath qs y))

/-- **T is `c ld` of the instant sum with the end weight 1 on step plays.**

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ
* `c`: the factor
* `γ`: the discount factor
* `η`: the exponent

The result is that proposition. -/
def SMTPStepEndSum (P : PPObject ℝ) (T : TPObject ℝ) (c γ η : ℝ) : Prop :=
  ∀ (qs : List (ℝ × ℝ)) (y v : ℝ), SMTPAtStep P T qs y v →
    v = c * Real.logb 2 (instEndSum γ η (stepPath qs y) (qs.map Prod.snd).sum)

/-- **T is `c ld` of the instant sum with the end weight `1/(1 − γ)` on every play with an
instant path.**

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ
* `c`: the factor
* `γ`: the discount factor
* `η`: the exponent

The result is that proposition. -/
def SMTPInstSum (P : PPObject ℝ) (T : TPObject ℝ) (c γ η : ℝ) : Prop :=
  ∀ (p : ℝ → ℝ) (D v : ℝ), SMTPAtInst P T p D v → v = c * Real.logb 2 (instSum γ η p)

/-- **T is `c ld` of the instant sum with the end weight 1 on every play with an instant path.**

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ
* `c`: the factor
* `γ`: the discount factor
* `η`: the exponent

The result is that proposition. -/
def SMTPInstEndSum (P : PPObject ℝ) (T : TPObject ℝ) (c γ η : ℝ) : Prop :=
  ∀ (p : ℝ → ℝ) (D v : ℝ), SMTPAtInst P T p D v → v = c * Real.logb 2 (instEndSum γ η p D)

/-- **the second form of Proposition 5 on step plays, end weight `1/(1 − γ)`**:
`T = λ ld instSum` with `λ > 0`, `γ ∈ (0, 1)`, `η < 0`.

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ, whose form is claimed

The result is the proposition that `T` has that form for some `λ`, `γ`, `η`. -/
def SMTPSecondFormStep (P : PPObject ℝ) (T : TPObject ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ η < 0 ∧ SMTPStepSum P T lam γ η

/-- **the third form of Proposition 5 on step plays, end weight `1/(1 − γ)`**:
`T = −λ ld instSum` with `λ > 0`, `γ ∈ (0, 1)`, `η > 0`.

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ, whose form is claimed

The result is the proposition that `T` has that form for some `λ`, `γ`, `η`. -/
def SMTPThirdFormStep (P : PPObject ℝ) (T : TPObject ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧ SMTPStepSum P T (-lam) γ η

/-- **the second form of Proposition 5 on step plays, end weight 1**: `T = λ ld instEndSum`
with `λ > 0`, `γ ∈ (0, 1)`, `η < 0`.

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ, whose form is claimed

The result is the proposition that `T` has that form for some `λ`, `γ`, `η`. -/
def SMTPSecondFormStepEnd (P : PPObject ℝ) (T : TPObject ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ η < 0 ∧ SMTPStepEndSum P T lam γ η

/-- **the third form of Proposition 5 on step plays, end weight 1**: `T = −λ ld instEndSum`
with `λ > 0`, `γ ∈ (0, 1)`, `η > 0`.

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ, whose form is claimed

The result is the proposition that `T` has that form for some `λ`, `γ`, `η`. -/
def SMTPThirdFormStepEnd (P : PPObject ℝ) (T : TPObject ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧ SMTPStepEndSum P T (-lam) γ η

/-- **the second form of Proposition 5 under the instant reading, end weight `1/(1 − γ)`**:
`T = λ ld instSum` on every play with an instant path, with `λ > 0`, `γ ∈ (0, 1)`, `η < 0`.

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ, whose form is claimed

The result is the proposition that `T` has that form for some `λ`, `γ`, `η`. -/
def SMTPSecondFormInst (P : PPObject ℝ) (T : TPObject ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ η < 0 ∧ SMTPInstSum P T lam γ η

/-- **the third form of Proposition 5 under the instant reading, end weight `1/(1 − γ)`**:
`T = −λ ld instSum` on every play with an instant path, with `λ > 0`, `γ ∈ (0, 1)`, `η > 0`.

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ, whose form is claimed

The result is the proposition that `T` has that form for some `λ`, `γ`, `η`. -/
def SMTPThirdFormInst (P : PPObject ℝ) (T : TPObject ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧ SMTPInstSum P T (-lam) γ η

/-- **the second form of Proposition 5 under the instant reading, end weight 1**:
`T = λ ld instEndSum` on every play with an instant path, with `λ > 0`, `γ ∈ (0, 1)`, `η < 0`.

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ, whose form is claimed

The result is the proposition that `T` has that form for some `λ`, `γ`, `η`. -/
def SMTPSecondFormInstEnd (P : PPObject ℝ) (T : TPObject ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ η < 0 ∧ SMTPInstEndSum P T lam γ η

/-- **the third form of Proposition 5 under the instant reading, end weight 1**:
`T = −λ ld instEndSum` on every play with an instant path, with `λ > 0`, `γ ∈ (0, 1)`, `η > 0`.

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ, whose form is claimed

The result is the proposition that `T` has that form for some `λ`, `γ`, `η`. -/
def SMTPThirdFormInstEnd (P : PPObject ℝ) (T : TPObject ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧ SMTPInstEndSum P T (-lam) γ η

/-- **The forms on every play with an instant path give those on step plays**
(`SMTPAtStep.inst`).

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ

The result is the four implications, from `SMTPSecondFormInst` to `SMTPSecondFormStep` and so on
for the third form and for the end weight 1. -/
theorem smTPStepForms_of_inst (P : PPObject ℝ) (T : TPObject ℝ) :
    (SMTPSecondFormInst P T → SMTPSecondFormStep P T) ∧
    (SMTPThirdFormInst P T → SMTPThirdFormStep P T) ∧
    (SMTPSecondFormInstEnd P T → SMTPSecondFormStepEnd P T) ∧
    (SMTPThirdFormInstEnd P T → SMTPThirdFormStepEnd P T) :=
  ⟨fun ⟨l, g, e, h1, h2, h3, h4, H⟩ => ⟨l, g, e, h1, h2, h3, h4, fun _ _ _ h => H _ _ _ h.inst⟩,
    fun ⟨l, g, e, h1, h2, h3, h4, H⟩ => ⟨l, g, e, h1, h2, h3, h4, fun _ _ _ h => H _ _ _ h.inst⟩,
    fun ⟨l, g, e, h1, h2, h3, h4, H⟩ => ⟨l, g, e, h1, h2, h3, h4, fun _ _ _ h => H _ _ _ h.inst⟩,
    fun ⟨l, g, e, h1, h2, h3, h4, H⟩ => ⟨l, g, e, h1, h2, h3, h4, fun _ _ _ h => H _ _ _ h.inst⟩⟩

/-! ### From the forms per event -/

/-- **The form per event gives the instant form with the end weight 1 on step plays**
(`instEndSum_stepPath`).

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ
* `c`: the factor
* `γ`: the discount factor
* `η`: the exponent
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `H`: T is `c ld evDiscSum γ` of the pairs `(2^(−η P_k), d_k)` on every play per event

The result is `SMTPStepEndSum P T c γ η`. -/
theorem smTPStepEndSum_of_ofPairs (P : PPObject ℝ) (T : TPObject ℝ) (c γ η : ℝ) (hγ : 0 < γ)
    (hγ1 : γ < 1) (H : SMTPOfPairs P T fun ps =>
      c * Real.logb 2 (evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2)))) :
    SMTPStepEndSum P T c γ η := by
  intro qs y v h
  rw [instEndSum_stepPath γ η hγ hγ1 qs y h.dur_nonneg]
  exact H _ _ h.ev

/-- **The second form per event gives the second form on step plays with the end weight 1.**

* `P`: the aggregate object over ℝ (implicit)
* `T`: the trajectory-specific object over ℝ (implicit)
* `h`: `SMTPSecondFormEv P T`

The result is `SMTPSecondFormStepEnd P T`. -/
theorem smTPSecondFormStepEnd_of_ev {P : PPObject ℝ} {T : TPObject ℝ}
    (h : SMTPSecondFormEv P T) : SMTPSecondFormStepEnd P T := by
  obtain ⟨lam, γ, η, h1, h2, h3, h4, H⟩ := h
  exact ⟨lam, γ, η, h1, h2, h3, h4, smTPStepEndSum_of_ofPairs P T lam γ η h2 h3 H⟩

/-- **The third form per event gives the third form on step plays with the end weight 1.**

* `P`: the aggregate object over ℝ (implicit)
* `T`: the trajectory-specific object over ℝ (implicit)
* `h`: `SMTPThirdFormEv P T`

The result is `SMTPThirdFormStepEnd P T`. -/
theorem smTPThirdFormStepEnd_of_ev {P : PPObject ℝ} {T : TPObject ℝ}
    (h : SMTPThirdFormEv P T) : SMTPThirdFormStepEnd P T := by
  obtain ⟨lam, γ, η, h1, h2, h3, h4, H⟩ := h
  refine ⟨lam, γ, η, h1, h2, h3, h4, smTPStepEndSum_of_ofPairs P T (-lam) γ η h2 h3 ?_⟩
  intro ps v hv
  simp only [neg_mul]
  exact H ps v hv

/-! ### The two end weights -/

/-- **With the parameters of the form with the end weight 1, the form with the end weight
`1/(1 − γ)` holds exactly when every step play has the duration 0**: on a step play the two sums
agree when its durations are 0 (`instSum_stepPath_zero`, `instEndSum_stepPath_zero`), and the
first is smaller once a duration is positive (`instSum_lt_instEndSum`), so `c ld` of them differ
for `c ≠ 0`.

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ
* `c`: the factor
* `γ`: the discount factor
* `η`: the exponent
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hc`: `c ≠ 0`
* `hE`: `SMTPStepEndSum P T c γ η`

The result is `SMTPStepSum P T c γ η ↔ SMStepZero P`. -/
theorem smTPStepSum_iff (P : PPObject ℝ) (T : TPObject ℝ) (c γ η : ℝ) (hγ : 0 < γ)
    (hγ1 : γ < 1) (hc : c ≠ 0) (hE : SMTPStepEndSum P T c γ η) :
    SMTPStepSum P T c γ η ↔ SMStepZero P := by
  constructor
  · intro hS σ x hist qs y hA hU hh hp he hI
    have hst : SMTPAtStep P T qs y (σ.tpv T x hist) := ⟨σ, x, hist, hA, hU, hh, hp, he, hI, rfl⟩
    have hnn := hst.dur_nonneg
    by_contra hne
    simp only [not_forall] at hne
    obtain ⟨p, hp', hp0⟩ := hne
    have hlt := instSum_lt_instEndSum γ η hγ hγ1 qs y hnn ⟨p, hp', lt_of_le_of_ne (hnn p hp')
      (Ne.symm hp0)⟩
    have hpos : 0 < instSum γ η (stepPath qs y) := by
      rw [instSum_stepPath γ η hγ hγ1 qs y hnn]
      refine evDiscSum_pos hγ hγ1 (Real.rpow_pos_of_pos two_pos _) _ fun q hq => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      exact ⟨mul_nonneg (by linarith) (Real.rpow_pos_of_pos two_pos _).le, hnn r hr⟩
    have heq : Real.logb 2 (instSum γ η (stepPath qs y))
        = Real.logb 2 (instEndSum γ η (stepPath qs y) (qs.map Prod.snd).sum) :=
      mul_left_cancel₀ hc ((hS qs y _ hst).symm.trans (hE qs y _ hst))
    have := Real.logb_injOn_pos (b := 2) one_lt_two (Set.mem_Ioi.2 hpos)
      (Set.mem_Ioi.2 (hpos.trans hlt)) heq
    exact hlt.ne this
  · intro hZ qs y v h
    obtain ⟨σ, x, hist, hA, hU, hh, hp, he, hI, hv⟩ := h
    have h0 := hZ σ x hist qs y hA hU hh hp he hI
    rw [hE qs y v ⟨σ, x, hist, hA, hU, hh, hp, he, hI, hv⟩,
      instEndSum_stepPath_zero γ η hγ hγ1 qs y h0, instSum_stepPath_zero γ η hγ hγ1 qs y h0]

/-- **If every step play has the duration 0, the forms on step plays with the end weight 1 give
those with the end weight `1/(1 − γ)`** (`smTPStepSum_iff`).

* `P`: the aggregate object over ℝ (implicit)
* `T`: the trajectory-specific object over ℝ (implicit)
* `hZ`: `SMStepZero P`

The result is the two implications, for the second and for the third form. -/
theorem smTPStepForms_of_zero {P : PPObject ℝ} {T : TPObject ℝ} (hZ : SMStepZero P) :
    (SMTPSecondFormStepEnd P T → SMTPSecondFormStep P T) ∧
    (SMTPThirdFormStepEnd P T → SMTPThirdFormStep P T) :=
  ⟨fun ⟨l, g, e, h1, h2, h3, h4, H⟩ =>
      ⟨l, g, e, h1, h2, h3, h4, (smTPStepSum_iff P T l g e h2 h3 h1.ne' H).2 hZ⟩,
    fun ⟨l, g, e, h1, h2, h3, h4, H⟩ =>
      ⟨l, g, e, h1, h2, h3, h4, (smTPStepSum_iff P T (-l) g e h2 h3 (neg_ne_zero.2 h1.ne')
        H).2 hZ⟩⟩

/-! ### The claims -/

/-- **The first theorem of the level T on step plays, end weight 1** (ruling 112).
**Status**: [proved] (`smFirstTheoremTStepEnd`): `smFirstTheoremTEv` and
`smTPSecondFormStepEnd_of_ev`, `smTPThirdFormStepEnd_of_ev`.

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I`,
aggregate `P` and trajectory-specific object `T` over ℝ, the hypotheses are those of
`SMFirstTheoremTEv`.

The result is that proposition: under them, `T` has `SMTPSecondFormStepEnd` or
`SMTPThirdFormStepEnd`, and `SMTPThirdFormStepEnd` if (T4a) per event holds as well. -/
def SMFirstTheoremTStepEnd : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T →
    (SMTPSecondFormStepEnd P T ∨ SMTPThirdFormStepEnd P T) ∧
      (AxiomT4aEv P T → SMTPThirdFormStepEnd P T)

/-- **`SMFirstTheoremTStepEnd` holds** [proved].

It has no parameters; the result is the claim `SMFirstTheoremTStepEnd`. -/
theorem smFirstTheoremTStepEnd : SMFirstTheoremTStepEnd :=
  fun hQ1 hQL hAO C I P T h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5 hT1 hT0 hTM
    hT2 hT3 hT5 hT6 hT7 hT8 =>
  let H := smFirstTheoremTEv hQ1 hQL hAO C I P T h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8
    hP3 hP4 hP5 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8
  ⟨H.1.imp smTPSecondFormStepEnd_of_ev smTPThirdFormStepEnd_of_ev,
    fun hT4 => smTPThirdFormStepEnd_of_ev (H.2 hT4)⟩

/-- **The first theorem of the level T on step plays, end weight `1/(1 − γ)`, if every step
play has the duration 0** (the variant of `SMFirstTheoremTStep` with `SMStepZero`).
**Status**: [proved] (`smFirstTheoremTStepZero`): `smFirstTheoremTStepEnd` and
`smTPStepForms_of_zero`.

The claim has no parameters. Inside it, the hypotheses are those of `SMFirstTheoremTStep`, and
`SMStepZero P`.

The result is that proposition: under them, `T` has `SMTPSecondFormStep` or
`SMTPThirdFormStep`, and `SMTPThirdFormStep` if (T4a) per event holds as well. -/
def SMFirstTheoremTStepZero : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (T : TPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P → AxiomP3aSM I P → AxiomP4aSM I P →
    AxiomP5SCSM P →
    AxiomT1wEv P T → AxiomT0wEv P T → AxiomTMergeEv P T → AxiomT2wEv P T → AxiomT3wEv P T →
    AxiomT5wEv P T → AxiomT6wEv P T → AxiomT7wEv P T → AxiomT8SEv T → SMStepZero P →
    (SMTPSecondFormStep P T ∨ SMTPThirdFormStep P T) ∧ (AxiomT4aEv P T → SMTPThirdFormStep P T)

/-- **`SMFirstTheoremTStepZero` holds** [proved].

It has no parameters; the result is the claim `SMFirstTheoremTStepZero`. -/
theorem smFirstTheoremTStepZero : SMFirstTheoremTStepZero :=
  fun hQ1 hQL hAO C I P T h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5 hT1 hT0 hTM
    hT2 hT3 hT5 hT6 hT7 hT8 hZ =>
  let H := smFirstTheoremTStepEnd hQ1 hQL hAO C I P T h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2
    hP8 hP3 hP4 hP5 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8
  let F := smTPStepForms_of_zero (T := T) hZ
  ⟨H.1.imp F.1 F.2, fun hT4 => F.2 (H.2 hT4)⟩

end SafeAgents

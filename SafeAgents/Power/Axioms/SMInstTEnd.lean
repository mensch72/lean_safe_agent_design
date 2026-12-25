import SafeAgents.Power.Axioms.SMInstTZero

/-!
# Level T, instant reading: what the axioms and the forms say on plays of the duration 0

`notes/phase-a-g-semimarkov.md`, Section 3.6. Under (C2a), (C3-t), (I2a) and (P2a) only plays of
the duration 0 have a path of P (`smTPAtInst_dur_zero`), and that path is the constant `y`, the
value of P at the end state. This file reads the instant axioms and forms there.

* `SMTPAtEndZero`: the pairs `(y, v)` of P at the end state and T, on plays of the duration 0;
  `smTPAtInst_iff`: they are all that `SMTPAtInst` realises, if `SMInstZero` holds.
* `axiomT1Inst_iff`, `axiomT2Inst_iff`: (T1) says that `v` is a function of `y`, (T2) that this
  function increases strictly and is continuous.
* `axiomT3Inst_of_T1`, `axiomT4aInst_of_T1`, `axiomT5Inst_of_T1`, `axiomT6Inst_of_zero`,
  `axiomT7Inst_of_T12`: the other instant axioms add nothing.
* `smTPInstForms_iff`: the four instant forms (second and third form, end weights `1/(1 − γ)` and
  1) all say the same, `T = κ P(end state)` with one `κ > 0` (`SMTPLinearAtEnd`).
-/

namespace SafeAgents

/-- **a play of the duration 0, read at its end**: some play of the duration 0 of some admissible
timed situation with unit weights and counted humans has the aggregate `y` at its end state and
the value `v` of T.

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ
* `y`: the value of P at the end state
* `v`: the value of T

The result is the proposition that `(y, v)` is realised by a play of the duration 0. -/
def SMTPAtEndZero (P : PPObject ℝ) (T : TPObject ℝ) (y v : ℝ) : Prop :=
  ∃ (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)), σ.Adm ∧ σ.Unit ∧
    σ.humans ≠ [] ∧ σ.IsPlay x hist ∧ σ.t (EventGameForm.endState x hist) - σ.t x = 0 ∧
    σ.ppv P (EventGameForm.endState x hist) = y ∧ σ.tpv T x hist = v

/-- **every play with an instant path has the duration 0** (as `SMStepZero` for step plays).

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ

The result is that proposition. -/
def SMInstZero (P : PPObject ℝ) (T : TPObject ℝ) : Prop :=
  ∀ (p : ℝ → ℝ) (D v : ℝ), SMTPAtInst P T p D v → D = 0

/-- **T is `κ` times P at the end state on plays of the duration 0**, for one `κ > 0`.

* `P`: the aggregate object over ℝ
* `T`: the trajectory-specific object over ℝ

The result is the proposition that such a `κ` exists. -/
def SMTPLinearAtEnd (P : PPObject ℝ) (T : TPObject ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ y v : ℝ, SMTPAtEndZero P T y v → v = κ * y

/-- **Every play with an instant path has the duration 0**, under (C2a), (C3-t) and the monotony
of (I2a) and (P2a) (`smTPAtInst_dur_zero`).

* `C`, `I`, `P`: the objects of the levels C, I and P (implicit)
* `hC2`, `hC3`, `hI2`, `hP2`: (C2a), (C3-t), (I2a) and (P2a)
* `T`: the trajectory-specific object

The result is `SMInstZero P T`. -/
theorem smInstZero_of_axioms {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hC2 : AxiomC2aSM C) (hC3 : AxiomC3tSM C) (hI2 : AxiomI2aSM C I) (hP2 : AxiomP2aSM I P)
    (T : TPObject ℝ) : SMInstZero P T :=
  fun _ _ _ h => smTPAtInst_dur_zero hC2 hC3 hI2 hP2 h

/-- **The constant path after the start**: its values.

* `y`: the constant
* `u`: the age (implicit)
* `hu`: `0 ≤ u`

The result is `stepPath [] y u = y`. -/
theorem stepPath_nil_of_nonneg (y : ℝ) {u : ℝ} (hu : 0 ≤ u) : stepPath [] y u = y := by
  simp [stepPath, not_lt.2 hu]

variable {P : PPObject ℝ} {T : TPObject ℝ}

/-- **A play of the duration 0 is a play under the instant reading**, with the constant path.

* `P`, `T`: the objects over ℝ (implicit)
* `y`, `v`: the value of P at the end state and that of T (implicit)
* `h`: `SMTPAtEndZero P T y v`

The result is `SMTPAtInst P T (stepPath [] y) 0 v`. -/
theorem SMTPAtEndZero.inst {y v : ℝ} (h : SMTPAtEndZero P T y v) :
    SMTPAtInst P T (stepPath [] y) 0 v := by
  obtain ⟨σ, x, hist, hA, hU, hne, hp, h0, rfl, rfl⟩ := h
  exact ⟨σ, x, hist, hA, hU, hne, hp, h0, TimedSit.instPath_of_dur_zero P σ x hist h0, rfl⟩

/-- **What the instant reading realises, if only plays of the duration 0 have a path.**

* `P`, `T`: the objects over ℝ (implicit)
* `hZ`: every play with an instant path has the duration 0
* `p`, `D`, `v`: the path, the duration and the value of T (implicit)

The result is `SMTPAtInst P T p D v` if and only if `D = 0` and `p` is the constant path of some
`y` with `SMTPAtEndZero P T y v`. -/
theorem smTPAtInst_iff (hZ : SMInstZero P T) {p : ℝ → ℝ} {D v : ℝ} :
    SMTPAtInst P T p D v ↔ D = 0 ∧ ∃ y, p = stepPath [] y ∧ SMTPAtEndZero P T y v := by
  constructor
  · intro h
    have h0 := hZ p D v h
    obtain ⟨σ, x, hist, hA, hU, hne, hp, hD, hI, hv⟩ := h
    rw [h0] at hD
    refine ⟨h0, _, funext fun u => ?_, σ, x, hist, hA, hU, hne, hp, hD, rfl, hv⟩
    rcases lt_or_ge u 0 with hu | hu
    · rw [hI.1 u hu, stepPath_neg _ _ hu]
    · rw [hI.2.2 u (by rw [hD]; exact hu), stepPath_nil_of_nonneg _ hu]
  · rintro ⟨rfl, y, rfl, h⟩
    exact h.inst

/-! ### The axioms -/

/-- **(T1), instant reading, on plays of the duration 0**: T is a function of P at the end state.

* `P`, `T`: the objects over ℝ (implicit)
* `hZ`: every play with an instant path has the duration 0

The result is the equivalence. -/
theorem axiomT1Inst_iff (hZ : SMInstZero P T) : AxiomT1Inst P T ↔
    ∀ y v v' : ℝ, SMTPAtEndZero P T y v → SMTPAtEndZero P T y v' → v = v' := by
  constructor
  · exact fun h y v v' hv hv' => h _ _ _ v v' hv.inst hv'.inst
  · intro h p D D' v v' hv hv'
    obtain ⟨-, y, rfl, hy⟩ := (smTPAtInst_iff hZ).1 hv
    obtain ⟨-, y', he, hy'⟩ := (smTPAtInst_iff hZ).1 hv'
    have e : y = y' := by simpa [stepPath] using congrFun he 0
    subst e
    exact h y v v' hy hy'

/-- **(T2), instant reading, on plays of the duration 0**: T increases strictly with P at the end
state and is continuous in it.

* `P`, `T`: the objects over ℝ (implicit)
* `hZ`: every play with an instant path has the duration 0

The result is the equivalence. -/
theorem axiomT2Inst_iff (hZ : SMInstZero P T) : AxiomT2Inst P T ↔
    (∀ y y' v v' : ℝ, y < y' → SMTPAtEndZero P T y v → SMTPAtEndZero P T y' v' → v < v') ∧
    ∀ y v : ℝ, SMTPAtEndZero P T y v → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y' v' : ℝ, SMTPAtEndZero P T y' v' → |y' - y| < δ → |v' - v| < ε := by
  have hval : ∀ y y' u : ℝ, u < 0 ∨ (stepPath [] y u = y ∧ stepPath [] y' u = y') :=
    fun y y' u => (lt_or_ge u 0).imp id fun hu =>
      ⟨stepPath_nil_of_nonneg y hu, stepPath_nil_of_nonneg y' hu⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun y y' v v' hy hv hv' => h1 _ _ 0 1 0 0 v v' zero_lt_one (fun u => ?_)
      (fun u hu _ => ?_) hv.inst hv'.inst, fun y v hv ε hε => ?_⟩
    · rcases hval y y' u with hu | ⟨e, e'⟩
      · rw [stepPath_neg _ _ hu, stepPath_neg _ _ hu]
      · rw [e, e']
        exact hy.le
    · rw [stepPath_nil_of_nonneg _ hu, stepPath_nil_of_nonneg _ hu]
      exact hy
    · obtain ⟨δ, hδ, h⟩ := h2 _ _ _ hv.inst ε hε
      refine ⟨δ, hδ, fun y' v' hv' hd => h _ _ _ hv'.inst fun u => ?_⟩
      rcases hval y y' u with hu | ⟨e, e'⟩
      · rw [stepPath_neg _ _ hu, stepPath_neg _ _ hu, sub_self, abs_zero]
        exact hδ
      · rw [e, e']
        exact hd
  · rintro ⟨h1, h2⟩
    refine ⟨fun p q a b D D' v w hab _ hlt hv hw => ?_, fun p D v hv ε hε => ?_⟩
    · obtain ⟨-, y, rfl, hy⟩ := (smTPAtInst_iff hZ).1 hv
      obtain ⟨-, y', rfl, hy'⟩ := (smTPAtInst_iff hZ).1 hw
      have ha := hlt a le_rfl hab
      rcases hval y y' a with hu | ⟨e, e'⟩
      · rw [stepPath_neg _ _ hu, stepPath_neg _ _ hu] at ha
        exact absurd ha (lt_irrefl _)
      · rw [e, e'] at ha
        exact h1 y y' v w ha hy hy'
    · obtain ⟨-, y, rfl, hy⟩ := (smTPAtInst_iff hZ).1 hv
      obtain ⟨δ, hδ, h⟩ := h2 y v hy ε hε
      refine ⟨δ, hδ, fun q D' w hw hd => ?_⟩
      obtain ⟨-, y', rfl, hy'⟩ := (smTPAtInst_iff hZ).1 hw
      refine h y' w hy' ?_
      have := hd 0
      rwa [stepPath_nil_of_nonneg _ le_rfl, stepPath_nil_of_nonneg _ le_rfl] at this

/-- **(T3), instant reading, follows from (T1)** if only plays of the duration 0 have a path: two
constant paths with a common value are equal.

* `P`, `T`: the objects over ℝ (implicit)
* `hZ`: every play with an instant path has the duration 0
* `h1`: (T1)

The result is `AxiomT3Inst P T`. -/
theorem axiomT3Inst_of_T1 (hZ : SMInstZero P T) (h1 : AxiomT1Inst P T) : AxiomT3Inst P T := by
  intro p₁ p₂ p₁' p₂' a b D₁ D₂ D₁' D₂' v₁ v₂ v₁' v₂' hin hout hv₁ hv₂ hv₁' hv₂'
  have h1' := (axiomT1Inst_iff hZ).1 h1
  obtain ⟨-, y₁, rfl, r₁⟩ := (smTPAtInst_iff hZ).1 hv₁
  obtain ⟨-, y₂, rfl, r₂⟩ := (smTPAtInst_iff hZ).1 hv₂
  obtain ⟨-, z₁, rfl, s₁⟩ := (smTPAtInst_iff hZ).1 hv₁'
  obtain ⟨-, z₂, rfl, s₂⟩ := (smTPAtInst_iff hZ).1 hv₂'
  by_cases h : a ≤ 0 ∧ 0 < b
  · have e := hin 0 h.1 h.2
    simp only [stepPath_nil_of_nonneg _ le_rfl] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [h1' _ _ _ r₁ r₂, h1' _ _ _ s₁ s₂]
    exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
  · have e := hout 0 ((not_and_or.1 h).imp not_le.1 not_lt.1)
    simp only [stepPath_nil_of_nonneg _ le_rfl] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [h1' _ _ _ r₁ s₁, h1' _ _ _ r₂ s₂]

/-- **(T4a), instant reading, follows from (T1)** if only plays of the duration 0 have a path: a
constant path that agrees with another before the age 1 is the same.

* `P`, `T`: the objects over ℝ (implicit)
* `hZ`: every play with an instant path has the duration 0
* `h1`: (T1)

The result is `AxiomT4aInst P T`. -/
theorem axiomT4aInst_of_T1 (hZ : SMInstZero P T) (h1 : AxiomT1Inst P T) : AxiomT4aInst P T := by
  intro p D v hv ε hε
  refine ⟨0, fun q D' y v' hv' hq _ _ => ?_⟩
  obtain ⟨rfl, y₁, rfl, r₁⟩ := (smTPAtInst_iff hZ).1 hv
  obtain ⟨-, y₂, rfl, r₂⟩ := (smTPAtInst_iff hZ).1 hv'
  have e := hq 0 (by norm_num)
  simp only [stepPath_nil_of_nonneg _ le_rfl] at e
  subst e
  rw [(axiomT1Inst_iff hZ).1 h1 _ _ _ r₂ r₁, sub_self, abs_zero]
  exact hε

/-- **(T5), instant reading, follows from (T1)** if only plays of the duration 0 have a path: a
path with a first segment of positive length is constant only if the value of the segment is that
of the path.

* `P`, `T`: the objects over ℝ (implicit)
* `hZ`: every play with an instant path has the duration 0
* `h1`: (T1)

The result is `AxiomT5Inst P T`. -/
theorem axiomT5Inst_of_T1 (hZ : SMInstZero P T) (h1 : AxiomT1Inst P T) : AxiomT5Inst P T := by
  intro p q z d D₁ D₂ D₁' D₂' a b a' b' hd ha hb ha' hb'
  have h1' := (axiomT1Inst_iff hZ).1 h1
  have key : ∀ y w : ℝ, prefixPath z d (stepPath [] y) = stepPath [] w → z = w ∧ y = w := by
    intro y w h
    have e0 := congrFun h 0
    have ed := congrFun h d
    simp only [prefixPath, lt_irrefl, ↓reduceIte, hd, stepPath_nil_of_nonneg _ le_rfl] at e0
    simp only [prefixPath, not_lt.2 hd.le, lt_irrefl, ↓reduceIte, sub_self,
      stepPath_nil_of_nonneg _ le_rfl, stepPath_nil_of_nonneg _ hd.le] at ed
    exact ⟨e0, ed⟩
  obtain ⟨-, y₁, rfl, r₁⟩ := (smTPAtInst_iff hZ).1 ha
  obtain ⟨-, y₂, rfl, r₂⟩ := (smTPAtInst_iff hZ).1 hb
  obtain ⟨-, w₁, e₁, s₁⟩ := (smTPAtInst_iff hZ).1 ha'
  obtain ⟨-, w₂, e₂, s₂⟩ := (smTPAtInst_iff hZ).1 hb'
  obtain ⟨rfl, rfl⟩ := key y₁ w₁ e₁
  obtain ⟨rfl, rfl⟩ := key y₂ w₂ e₂
  rw [h1' _ _ _ r₁ r₂, h1' _ _ _ s₁ s₂]
  exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩

/-- **(T6), instant reading, holds** if only plays of the duration 0 have a path: a path with two
different first values is not constant, so no play meets the hypotheses.

* `P`, `T`: the objects over ℝ (implicit)
* `hZ`: every play with an instant path has the duration 0

The result is `AxiomT6Inst P T`. -/
theorem axiomT6Inst_of_zero (hZ : SMInstZero P T) : AxiomT6Inst P T := by
  intro r x y d D D' a b hxy hd ha _
  obtain ⟨-, w, e, -⟩ := (smTPAtInst_iff hZ).1 ha
  have e0 := congrFun e 0
  have ed := congrFun e d
  simp only [prefixPath, lt_irrefl, ↓reduceIte, hd, stepPath_nil_of_nonneg _ le_rfl] at e0
  simp only [prefixPath, not_lt.2 hd.le, lt_irrefl, ↓reduceIte, sub_self, hd,
    stepPath_nil_of_nonneg _ hd.le] at ed
  exact absurd (e0.trans ed.symm) hxy.ne

/-- **(T7), instant reading, follows from (T1) and (T2)** if only plays of the duration 0 have a
path: T increases strictly with the constant.

* `P`, `T`: the objects over ℝ (implicit)
* `hZ`: every play with an instant path has the duration 0
* `h1`, `h2`: (T1) and (T2)

The result is `AxiomT7Inst P T`. -/
theorem axiomT7Inst_of_T12 (hZ : SMInstZero P T) (h1 : AxiomT1Inst P T) (h2 : AxiomT2Inst P T) :
    AxiomT7Inst P T := by
  intro p q δ D D₁ D₂ a b a' b' _ ha hb ha' hb' hab
  have h1' := (axiomT1Inst_iff hZ).1 h1
  have h2' := ((axiomT2Inst_iff hZ).1 h2).1
  have key : ∀ y w : ℝ, shiftPath δ (stepPath [] y) = stepPath [] w → w = y + δ := by
    intro y w h
    have e0 := congrFun h 0
    simp only [shiftPath, lt_irrefl, ↓reduceIte, stepPath_nil_of_nonneg _ le_rfl] at e0
    exact e0.symm
  obtain ⟨-, y₁, rfl, r₁⟩ := (smTPAtInst_iff hZ).1 ha
  obtain ⟨-, y₂, rfl, r₂⟩ := (smTPAtInst_iff hZ).1 hb
  obtain ⟨-, w₁, e₁, s₁⟩ := (smTPAtInst_iff hZ).1 ha'
  obtain ⟨-, w₂, e₂, s₂⟩ := (smTPAtInst_iff hZ).1 hb'
  have hy : y₁ < y₂ := by
    rcases lt_trichotomy y₁ y₂ with h | h | h
    · exact h
    · subst h
      exact absurd hab (by rw [h1' _ _ _ r₁ r₂]; exact lt_irrefl _)
    · exact absurd hab (not_lt.2 (h2' _ _ _ _ h r₂ r₁).le)
  refine h2' w₁ w₂ a' b' ?_ s₁ s₂
  rw [key _ _ e₁, key _ _ e₂]
  exact add_lt_add_left hy δ

/-! ### The forms -/

/-- **The two instant sums on a constant path**: both are `2^(−η y)`.

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `η`: the exponent
* `y`: the constant

The result is `instSum γ η (stepPath [] y) = 2^(−η y)` and `instEndSum γ η (stepPath [] y) 0 =
2^(−η y)`. -/
theorem instSums_const {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (η y : ℝ) :
    instSum γ η (stepPath [] y) = (2 : ℝ) ^ (-(η * y)) ∧
      instEndSum γ η (stepPath [] y) 0 = (2 : ℝ) ^ (-(η * y)) := by
  have h1 := instSum_stepPath γ η hγ hγ1 [] y (fun _ h => absurd h List.not_mem_nil)
  have h2 := instEndSum_stepPath γ η hγ hγ1 [] y (fun _ h => absurd h List.not_mem_nil)
  simp only [List.map_nil, List.nil_append, List.sum_nil, List.map_cons] at h1 h2
  rw [evDiscSum_single hγ1] at h1 h2
  exact ⟨h1, h2⟩

/-- **The two sums as forms, on plays of the duration 0**: `T = c ld 2^(−η y) = −c η y`.

* `P`, `T`: the objects over ℝ (implicit)
* `hZ`: every play with an instant path has the duration 0
* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `c`, `η`: the factor and the exponent

The result is the equivalence of `SMTPInstSum P T c γ η`, and of `SMTPInstEndSum P T c γ η`, with
`v = −c η y` on the realised pairs `(y, v)`. -/
theorem smTPInstSums_iff (hZ : SMInstZero P T) {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) (c η : ℝ) :
    (SMTPInstSum P T c γ η ↔ ∀ y v : ℝ, SMTPAtEndZero P T y v → v = -(c * η) * y) ∧
      (SMTPInstEndSum P T c γ η ↔ ∀ y v : ℝ, SMTPAtEndZero P T y v → v = -(c * η) * y) := by
  have hl : ∀ y : ℝ, c * Real.logb 2 ((2 : ℝ) ^ (-(η * y))) = -(c * η) * y := by
    intro y
    rw [Real.logb_rpow two_pos (by norm_num)]
    ring
  refine ⟨⟨fun h y v hv => ?_, fun h p D v hv => ?_⟩, ⟨fun h y v hv => ?_, fun h p D v hv => ?_⟩⟩
  · rw [h _ _ _ hv.inst, (instSums_const hγ hγ1 η y).1, hl]
  · obtain ⟨-, y, rfl, hy⟩ := (smTPAtInst_iff hZ).1 hv
    rw [(instSums_const hγ hγ1 η y).1, hl]
    exact h y v hy
  · rw [h _ _ _ hv.inst, (instSums_const hγ hγ1 η y).2, hl]
  · obtain ⟨rfl, y, rfl, hy⟩ := (smTPAtInst_iff hZ).1 hv
    rw [(instSums_const hγ hγ1 η y).2, hl]
    exact h y v hy

/-- **The four instant forms coincide if only plays of the duration 0 have a path**: each says
that T is `κ` times P at the end state on those plays, with one `κ > 0`.

* `P`, `T`: the objects over ℝ (implicit)
* `hZ`: every play with an instant path has the duration 0

The result is the equivalence of `SMTPSecondFormInst`, `SMTPThirdFormInst`,
`SMTPSecondFormInstEnd` and `SMTPThirdFormInstEnd` with `SMTPLinearAtEnd`. -/
theorem smTPInstForms_iff (hZ : SMInstZero P T) :
    (SMTPSecondFormInst P T ↔ SMTPLinearAtEnd P T) ∧
      (SMTPThirdFormInst P T ↔ SMTPLinearAtEnd P T) ∧
      (SMTPSecondFormInstEnd P T ↔ SMTPLinearAtEnd P T) ∧
      (SMTPThirdFormInstEnd P T ↔ SMTPLinearAtEnd P T) := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨lam, γ, η, hl, hγ, hγ1, hη, H⟩
    exact ⟨-(lam * η), neg_pos.2 (mul_neg_of_pos_of_neg hl hη),
      (smTPInstSums_iff hZ hγ hγ1 lam η).1.1 H⟩
  · rintro ⟨κ, hκ, H⟩
    refine ⟨κ, 1 / 2, -1, hκ, hh, hh1, by norm_num,
      (smTPInstSums_iff hZ hh hh1 κ (-1)).1.2 fun y v h => ?_⟩
    rw [H y v h]
    ring
  · rintro ⟨lam, γ, η, hl, hγ, hγ1, hη, H⟩
    refine ⟨lam * η, mul_pos hl hη, fun y v h => ?_⟩
    rw [(smTPInstSums_iff hZ hγ hγ1 (-lam) η).1.1 H y v h]
    ring
  · rintro ⟨κ, hκ, H⟩
    refine ⟨κ, 1 / 2, 1, hκ, hh, hh1, one_pos,
      (smTPInstSums_iff hZ hh hh1 (-κ) 1).1.2 fun y v h => ?_⟩
    rw [H y v h]
    ring
  · rintro ⟨lam, γ, η, hl, hγ, hγ1, hη, H⟩
    exact ⟨-(lam * η), neg_pos.2 (mul_neg_of_pos_of_neg hl hη),
      (smTPInstSums_iff hZ hγ hγ1 lam η).2.1 H⟩
  · rintro ⟨κ, hκ, H⟩
    refine ⟨κ, 1 / 2, -1, hκ, hh, hh1, by norm_num,
      (smTPInstSums_iff hZ hh hh1 κ (-1)).2.2 fun y v h => ?_⟩
    rw [H y v h]
    ring
  · rintro ⟨lam, γ, η, hl, hγ, hγ1, hη, H⟩
    refine ⟨lam * η, mul_pos hl hη, fun y v h => ?_⟩
    rw [(smTPInstSums_iff hZ hγ hγ1 (-lam) η).2.1 H y v h]
    ring
  · rintro ⟨κ, hκ, H⟩
    refine ⟨κ, 1 / 2, 1, hκ, hh, hh1, one_pos,
      (smTPInstSums_iff hZ hh hh1 (-κ) 1).2.2 fun y v h => ?_⟩
    rw [H y v h]
    ring

end SafeAgents

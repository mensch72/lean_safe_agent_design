import SafeAgents.Power.Axioms.SMInstTLinked

/-!
# Level T, instant reading: two constructions of objects

Devices for the counter-model of `SafeAgents/Power/Axioms/SMInstTBend.lean`.

* `innerPP P`: the aggregate `P`, changed only inside events (at the states where a move that does
  not end its event lands). No axiom of the level P reads these states, so `innerPP P` meets the
  axioms that `P` meets (`innerPP_axioms`).
* `endTP P f`: the trajectory-specific object `f(P(end state))`. If only plays of the duration 0
  have an instant path, it meets (T1) to (T7) and (T4a) of the instant reading for **every**
  strictly increasing continuous `f` (`endTP_instAxioms`): under the instant reading these axioms
  do not fix the shape of `f`.
-/

namespace SafeAgents

namespace SMInstT

/-! ### The aggregate changed inside events -/

open Classical in
/-- **an aggregate changed inside events**: at a state where a move lands that does not end its
event, `ld` of the number of the goals of the first counted human that hold at some linked state
(`linkedGoals`), 0 if nobody counts; elsewhere the aggregate `P`.

* `P`: the aggregate object over ℝ

The result is an aggregate object over ℝ. -/
noncomputable def innerPP (P : PPObject ℝ) : PPObject ℝ where
  rule := P.rule
  val := fun {_ _ _ _} W H π who x =>
    if ∃ m, W.IsMove m ∧ W.wp m.e m.y = false ∧ m.dst = x then
      match who x with
      | [] => 0
      | h :: _ => Real.logb 2 ((linkedGoals W H h x).ncard : ℝ)
    else P.val W H π who x

/-- **At a start state the changed aggregate is the given one.**

* `P`: the aggregate object over ℝ
* `σ`: the situation over ℝ
* `hs`: the start states of `σ`
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `σ.ppv (innerPP P) x = σ.ppv P x`. -/
theorem ppv_innerPP_of_start (P : PPObject ℝ) (σ : SemiMarkovSit ℝ)
    (hs : σ.W.toEventGameForm.StartStates σ.start) {x : σ.X} (hx : σ.start x = true) :
    σ.ppv (innerPP P) x = σ.ppv P x :=
  ite_eq_right (levelCEnd_not_sub_of_start _ hs hx)

/-- **At a fresh pair of start states of a composition with a static component** the changed
aggregate is the given one.

* `P`: the aggregate object over ℝ
* `σ₁`, `σ₂`: the two timed situations over ℝ (implicit)
* `μ`, `κ`: the matching of movers and its way back (implicit)
* `x₁`, `x₂`: the start states (implicit)
* `hP`: `StaticPairSM σ₁ σ₂ μ κ x₁ x₂`

The result is that equality at `(x₁, x₂, fresh)`. -/
theorem ppv_innerPP_par (P : PPObject ℝ) {σ₁ σ₂ : TimedSit ℝ} {μ : σ₁.S.M → σ₂.S.M}
    {κ : σ₂.S.M → σ₁.S.M} {x₁ : σ₁.X} {x₂ : σ₂.X} (hP : StaticPairSM σ₁ σ₂ μ κ x₁ x₂) :
    (σ₁.par σ₂ μ κ).ppv (innerPP P) (x₁, x₂, .fresh)
      = (σ₁.par σ₂ μ κ).ppv P (x₁, x₂, .fresh) :=
  ppv_innerPP_of_start P (σ₁.par σ₂ μ κ).toSemiMarkovSit hP.2.2.1.1.1.starts
    (x := (x₁, x₂, .fresh)) rfl

/-- **Inside an event, with one counted human `h`, the changed aggregate** is `ld` of the number
of the goals of `h` linked with the state.

* `P`: the aggregate object over ℝ
* `σ`: the situation over ℝ
* `x`: the state (implicit)
* `hx`: a move that does not end its event lands at `x`
* `h`: the human (implicit)
* `hr`: `h` is the one human that counts at `x`

The result is `σ.ppv (innerPP P) x = ld #(linkedGoals σ.W σ.H h x)`. -/
theorem ppv_innerPP_of_sub (P : PPObject ℝ) (σ : SemiMarkovSit ℝ) {x : σ.X}
    (hx : ∃ m, σ.W.IsMove m ∧ σ.W.wp m.e m.y = false ∧ m.dst = x) {h : σ.S.M}
    (hr : σ.H.relevant x = [h]) :
    σ.ppv (innerPP P) x = Real.logb 2 ((linkedGoals σ.W σ.H h x).ncard : ℝ) := by
  refine (ite_eq_left hx).trans ?_
  rw [hr]

/-- **The changed aggregate realises the same profiles** as the given one: `SMPPAt` reads start
states.

* `I`: the individual power object over ℝ (implicit)
* `P`: the aggregate object over ℝ (implicit)
* `m`, `v`: the profile and the value (implicit)

The result is `SMPPAt I (innerPP P) m v ↔ SMPPAt I P m v`. -/
theorem smPPAt_innerPP {I : IPObject ℝ} {P : PPObject ℝ} {m : Multiset ℝ} {v : ℝ} :
    SMPPAt I (innerPP P) m v ↔ SMPPAt I P m v := by
  constructor <;> rintro ⟨σ, x, hA, hU, hne, hx, hm, hv⟩ <;>
    refine ⟨σ, x, hA, hU, hne, hx, hm, ?_⟩
  · exact (ppv_innerPP_of_start P σ hA.1.starts hx).symm.trans hv
  · exact (ppv_innerPP_of_start P σ hA.1.starts hx).trans hv

/-- **The changed aggregate meets the axioms of the level P that the given one meets**: they read
start states only.

* `I`: the individual power object over ℝ (implicit)
* `P`: the aggregate object over ℝ (implicit)
* `h1`, `h2`, `h8`, `h3`, `h4`, `h5`: (P1a), (P2a), (P8-S), (P3a), (P4a) and (P5-SC) for `P`

The result is the conjunction of the six axioms for `innerPP P`. -/
theorem innerPP_axioms {I : IPObject ℝ} {P : PPObject ℝ} (h1 : AxiomP1aSM I P)
    (h2 : AxiomP2aSM I P) (h8 : AxiomP8SSM P) (h3 : AxiomP3aSM I P) (h4 : AxiomP4aSM I P)
    (h5 : AxiomP5SCSM P) :
    AxiomP1aSM I (innerPP P) ∧ AxiomP2aSM I (innerPP P) ∧ AxiomP8SSM (innerPP P) ∧
      AxiomP3aSM I (innerPP P) ∧ AxiomP4aSM I (innerPP P) ∧ AxiomP5SCSM (innerPP P) := by
  refine ⟨fun m v v' h h' => h1 m v v' (smPPAt_innerPP.1 h) (smPPAt_innerPP.1 h'),
    ⟨fun r x y v w h h' => h2.1 r x y v w (smPPAt_innerPP.1 h) (smPPAt_innerPP.1 h'),
      fun m v h ε hε => ?_⟩, ?_, fun r₁ r₂ z z' v₁ v₂ v₁' v₂' hc a₁ a₂ a₁' a₂' =>
      h3 r₁ r₂ z z' v₁ v₂ v₁' v₂' hc (smPPAt_innerPP.1 a₁) (smPPAt_innerPP.1 a₂)
        (smPPAt_innerPP.1 a₁') (smPPAt_innerPP.1 a₂'), ?_, ?_⟩
  · obtain ⟨δ, hδ, H⟩ := h2.2 m v (smPPAt_innerPP.1 h) ε hε
    exact ⟨δ, hδ, fun m' v' h' => H m' v' (smPPAt_innerPP.1 h')⟩
  · intro σ₁ σ₂ μ κ h x₁ x₂ hP hU₁ hU₂ hh
    have e := h8 σ₁ σ₂ μ κ h x₁ x₂ hP hU₁ hU₂ hh
    rw [← ppv_innerPP_par P hP, ← ppv_innerPP_of_start P σ₁.toSemiMarkovSit hP.1.1.1.starts
      hP.2.2.2.2.1, ← ppv_innerPP_of_start P σ₂.toSemiMarkovSit hP.2.1.1.1.starts
      hP.2.2.2.2.2.1] at e
    exact e
  · intro n St Ar Ah Γ _ _ _ M πr πh s hA hU hne ε hε
    obtain ⟨B, hB⟩ := h4 M πr πh s hA hU hne ε hε
    refine ⟨B, ?_⟩
    intro Γ' menu goals' target' cond' joint' πh' σ' hA' hU' hπ hK hI
    have e := hB menu goals' target' cond' joint' πh' hA' hU' hπ hK hI
    rw [← ppv_innerPP_of_start P _ hA.1.starts (x := RoundState.round s) rfl,
      ← ppv_innerPP_of_start P _ hA'.1.starts (x := RoundState.round s) rfl] at e
    exact e
  · intro σ₁ σ₂ μ κ x₁ x₂ σ₁' σ₂' μ' κ' x₁' x₂' k hP hU₁ hU₂ hne hP' hU₁' hU₂' hne' hl hk hk'
    have e := h5 σ₁ σ₂ μ κ x₁ x₂ σ₁' σ₂' μ' κ' x₁' x₂' k hP hU₁ hU₂ hne hP' hU₁' hU₂' hne' hl hk
      hk'
    rw [← ppv_innerPP_par P hP, ← ppv_innerPP_of_start P σ₁.toSemiMarkovSit hP.1.1.1.starts
      hP.2.2.2.2.1, ← ppv_innerPP_par P hP', ← ppv_innerPP_of_start P σ₁'.toSemiMarkovSit
      hP'.1.1.1.starts hP'.2.2.2.2.1] at e
    exact e

/-! ### The object that reads the end state -/

/-- **the trajectory-specific object `f(P(end state))`.**

* `P`: the aggregate object over ℝ
* `f`: the function

The result is a trajectory-specific object over ℝ. -/
def endTP (P : PPObject ℝ) (f : ℝ → ℝ) : TPObject ℝ where
  rule := P.rule
  val := fun {_ _ _ _} W H π who x hist => f (P.val W H π who (EventGameForm.endState x hist))

/-- **The value of `endTP`** along a play.

* `P`: the aggregate object over ℝ
* `f`: the function
* `σ`: the situation over ℝ
* `x`, `hist`: the start and the moves

The result is `σ.tpv (endTP P f) x hist = f (σ.ppv P (endState x hist))`. -/
theorem tpv_endTP (P : PPObject ℝ) (f : ℝ → ℝ) (σ : SemiMarkovSit ℝ) (x : σ.X)
    (hist : List (Move σ.S σ.X)) :
    σ.tpv (endTP P f) x hist = f (σ.ppv P (EventGameForm.endState x hist)) := rfl

/-- **`f(P(end state))` meets the instant axioms for every strictly increasing continuous `f`**,
if only plays of the duration 0 have an instant path.

* `P`: the aggregate object over ℝ (implicit)
* `f`: the function (implicit)
* `hZ`: every play with an instant path has the duration 0
* `hf`: `f` is strictly increasing
* `hc`: `f` is continuous

The result is the conjunction of (T1), (T2), (T3), (T4a), (T5), (T6) and (T7) of the instant
reading for `endTP P f`. -/
theorem endTP_instAxioms {P : PPObject ℝ} {f : ℝ → ℝ} (hZ : SMInstZero P (endTP P f))
    (hf : StrictMono f) (hc : Continuous f) :
    AxiomT1Inst P (endTP P f) ∧ AxiomT2Inst P (endTP P f) ∧ AxiomT3Inst P (endTP P f) ∧
      AxiomT4aInst P (endTP P f) ∧ AxiomT5Inst P (endTP P f) ∧ AxiomT6Inst P (endTP P f) ∧
      AxiomT7Inst P (endTP P f) := by
  have hv : ∀ y v : ℝ, SMTPAtEndZero P (endTP P f) y v → v = f y := by
    rintro y v ⟨σ, x, hist, -, -, -, -, -, rfl, rfl⟩
    rfl
  have h1 : AxiomT1Inst P (endTP P f) := (axiomT1Inst_iff hZ).2 fun y v v' h h' => by
    rw [hv y v h, hv y v' h']
  have h2 : AxiomT2Inst P (endTP P f) := by
    refine (axiomT2Inst_iff hZ).2 ⟨fun y y' v v' hy h h' => ?_, fun y v h ε hε => ?_⟩
    · rw [hv y v h, hv y' v' h']
      exact hf hy
    · obtain ⟨δ, hδ, H⟩ := Metric.continuous_iff.1 hc y ε hε
      refine ⟨δ, hδ, fun y' v' h' hd => ?_⟩
      rw [hv y v h, hv y' v' h']
      simpa [Real.dist_eq] using H y' (by simpa [Real.dist_eq] using hd)
  exact ⟨h1, h2, axiomT3Inst_of_T1 hZ h1, axiomT4aInst_of_T1 hZ h1, axiomT5Inst_of_T1 hZ h1,
    axiomT6Inst_of_zero hZ, axiomT7Inst_of_T12 hZ h1 h2⟩

end SMInstT

end SafeAgents

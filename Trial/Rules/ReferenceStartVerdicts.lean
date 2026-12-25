import Trial.Rules.ReferenceStartDoor

/-!
# Verdicts on the start version of the reference in whole models (trial)

The axioms (K1) to (K14) of `Trial/Rules/ConstrainedAxioms.lean` speak of a rule at one state. The
version `startRef` is a rule on a whole model, since its reference is read off the start state. This
file has the readings of (K2) to (K5) on whole models at which it fails, each with the model of the
door as the example.

| axiom, on whole models | `startRef` | theorem |
|---|---|---|
| (K1) defined | yes | `startRef_exists` |
| (K2) determined | no | `startRef_not_K2` |
| (K3) the assistance values at `s` do not move the reference | no | `startRef_not_K3` |
| (K4) the reference is the present long-term power: at the start | yes | `startRef_own_at_start` |
| (K4) at later states | no | `startRef_not_K4` |
| (K5) the choice at a state reads nothing that is not later | no | `startRef_reads_start` |
| (K7), (K8), (K10), reading `used` | yes, at every state | `startRef_state` |
| (K9), reading `used` | yes, for all states at once | `startRef_crisis` |

At a given number `x` the rule is the version `stateLevel` at every state, whose verdicts are those
of `stateLevel_meets`; every "no" above comes from the equation for `x`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

/-- **(K2) fails for the start version on whole models**: two solutions in one model with different
laws at the start.

The result: not all solutions have the same law at the start. -/
theorem startRef_not_K2 : ¬ ∀ p x p' x',
    startRef doorRoundPar doorLP (doorWhole fun _ => doorAssist) .start p x →
    startRef doorRoundPar doorLP (doorWhole fun _ => doorAssist) .start p' x' →
    p .start = p' .start := by
  obtain ⟨p₁, -, p₃, x₁, -, x₃, -, -, h1, -, h3, hh, hl⟩ := startRef_three
  intro h
  have e := congrFun (h p₁ x₁ p₃ x₃ h1 h3) .lock
  rw [e] at hh
  linarith

/-- In the example with any assistance values a reference that a solution of `startRef` uses lies
between −1 and 4/10.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `q`: the assistance values
* `p`, `x`: a solution
* `h`: that hypothesis

The result is the two bounds. -/
theorem door_ref_bounds {P : Par} (hP : P.Ok) {q : DoorSt → DoorAct → ℝ}
    {p : DoorSt → DoorAct → ℝ} {x : ℝ} (h : startRef P doorLP (doorWhole q) .start p x) :
    -1 ≤ x ∧ x ≤ 4 / 10 := by
  have ho : doorRound.present (P.law { doorRound with assist := q .start } x) = x :=
    (door_startRef_iff hP q x).1 ⟨p, h⟩
  rw [← ho]
  exact doorRound_present_bounds
    (law_mem hP.beta_pos (door_ok (q .start) 0).ne_nil (door_ok (q .start) 0).nodup x)

/-- **At the door every reference is moved by the assistance values**: for a reference above
`L_crit` there are assistance values under which it is not allowed.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `x`: the reference
* `hx`: it lies above `L_crit`

The result is assistance values at the door for which `x` does not solve the own equation. -/
theorem door_moves {P : Par} (hP : P.Ok) {x : ℝ} (hx : P.crit < x) :
    ∃ q, ¬ own P { doorRound with assist := q } x := by
  obtain ⟨r₁, r₂, r₃, h12, h23, h1, -, h3, -, -, -⟩ := round_three_solutions
  obtain ⟨r, hr, hne⟩ : ∃ r, own doorRoundPar doorRound r ∧ r ≠ x := by
    by_cases e : r₁ = x
    · exact ⟨r₃, h3, fun e' => (h12.trans h23).ne (e.trans e'.symm)⟩
    · exact ⟨r₁, h1, e⟩
  have hO := doorRoundPar_ok
  obtain ⟨q, hq⟩ := exists_assist_of_law hP doorRound_ok hx
    (law_mem hO.beta_pos doorRound_ok.ne_nil doorRound_ok.nodup r)
    fun a ha => law_pos hO.beta_pos doorRound_ok.nodup r ha
  refine ⟨q, fun h => hne ?_⟩
  have h' : doorRound.present (P.law { doorRound with assist := q } x) = x := h
  rw [hq] at h'
  exact (show doorRound.present (doorRoundPar.law doorRound r) = r from hr).symm.trans h'

/-- **(K3) fails for the start version on whole models**: there are a solution and other assistance
values with which its reference does not belong to any solution. The result: such a solution with
its reference, and such assistance values. -/
theorem startRef_not_K3 : ∃ p x,
    startRef doorRoundPar doorLP (doorWhole fun _ => doorAssist) .start p x ∧
    ∃ q, ¬ ∃ p', startRef doorRoundPar doorLP (doorWhole q) .start p' x := by
  obtain ⟨p₁, -, -, x₁, -, -, -, -, h1, -⟩ := startRef_three
  have hb := (door_ref_bounds doorRoundPar_ok h1).1
  obtain ⟨q, hq⟩ := door_moves doorRoundPar_ok (x := x₁)
    (show (-2 : ℝ) < x₁ by linarith)
  exact ⟨p₁, x₁, h1, fun _ => q,
    fun h => hq ((door_startRef_iff doorRoundPar_ok (fun _ => q) x₁).1 h)⟩

/-- **(K4) fails for the start version at later states**: the reference that it uses there is not
always the long-term power there. The result: it is not so that in every solution the long-term
power at every state that is not terminal equals the reference. -/
theorem startRef_not_K4 : ¬ ∀ p x,
    startRef doorRoundPar doorLP (doorWhole fun _ => doorAssist) .start p x →
    ∀ s, doorModel.terminal s = false →
      doorLP.val doorModel ((doorWhole fun _ => doorAssist).policy p) [0] s = x := by
  obtain ⟨p₁, -, p₃, x₁, x₂, x₃, h12, h23, h1, -, h3, -, -⟩ := startRef_three
  intro h
  have key : ∀ {p x}, startRef doorRoundPar doorLP (doorWhole fun _ => doorAssist) .start p x →
      doorLP.val doorModel doorLater [0] .locked = x := fun {p x} hp =>
    (door_later (Whole.policy_adm (W := doorWhole fun _ => doorAssist) doorModel_wf hp.1.1)
      (by simp [doorModel])).symm.trans (h p x hp .locked rfl)
  exact (h12.trans h23).ne ((key h1).symm.trans (key h3))

/-- The numbers of the rule for `startRef_reads_start`: those of the example, with the band 4 above
`L_crit = −2`, so that the weight of assistance changes with the reference between −1 and 4/10. They
have no parameters; the result is a value of `Par`. -/
def doorBandPar : Par := { doorRoundPar with band := 4 }

/-- The numbers with the wide band have the right signs. The result is `Par.Ok doorBandPar`. -/
theorem doorBandPar_ok : doorBandPar.Ok := by
  constructor <;> norm_num [doorBandPar, doorRoundPar]

/-- The ratio of the two probabilities at a choice point where locking has no effect on long-term
power and the assistance value 4 against 0, under the numbers with the wide band.

* `c`: the choice point
* `hm`: its menu is that of the door
* `ha`: the levels after the two actions agree
* `h4`, `h0`: the assistance values
* `x`: the reference
* `h1`, `h2`: it lies between −1 and 4/10

The result: keeping has a positive probability, and locking has `e^(x+2)` times that one. -/
theorem doorBand_ratio {c : ChoicePoint DoorAct} (hm : c.menu = [.lock, .keep])
    (ha : c.after .lock = c.after .keep) (h4 : c.assist .lock = 4) (h0 : c.assist .keep = 0) {x : ℝ}
    (h1 : -1 ≤ x) (h2 : x ≤ 4 / 10) : 0 < doorBandPar.law c x .keep ∧
      doorBandPar.law c x .lock = doorBandPar.law c x .keep * Real.exp (x + 2) := by
  have hP := doorBandPar_ok
  have hn : c.menu.Nodup := by
    rw [hm]
    decide
  have hl : DoorAct.lock ∈ c.menu := by rw [hm]; exact List.mem_cons_self
  have hk : DoorAct.keep ∈ c.menu := by
    rw [hm]
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have hr := law_ratio hP.beta_pos hn x hl hk
  have hw : doorBandPar.weight x = (x + 2) / 4 := by
    show min 1 (max 0 ((x - -2) / 4)) = _
    rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    ring
  have hnet : doorBandPar.net c x .lock = doorBandPar.net c x .keep + (x + 2) := by
    rw [Par.net_eq, Par.net_eq, hw, ha, h4, h0, show doorBandPar.betaA = 1 from rfl]
    ring
  rw [hnet, Real.exp_add] at hr
  exact ⟨law_pos hP.beta_pos hn x hk, mul_right_cancel₀ (Real.exp_pos _).ne' (hr.trans (by ring))⟩

/-- With the door locked the two actions of the robot have the same consequences.

* `q`: the assistance values
* `v`: the level
* `p`: a behaviour

The result is the equality of the two levels after them. -/
theorem door_after_locked (q : DoorSt → DoorAct → ℝ) (v : ℝ) (p : DoorSt → DoorAct → ℝ) :
    (((doorWhole q).withLevel fun _ => v).point doorLP p .locked).after .lock =
      (((doorWhole q).withLevel fun _ => v).point doorLP p .locked).after .keep := by
  have e : nextLaw doorModel doorModel.joint .locked .lock =
      nextLaw doorModel doorModel.joint .locked .keep := rfl
  show (nextLaw doorModel doorModel.joint .locked .lock).expect _ =
    (nextLaw doorModel doorModel.joint .locked .keep).expect _
  rw [e]

/-- In a solution of `startRef` with the numbers with the wide band the law at the locked state
determines the reference.

* `q`: the assistance values, those of the example at the locked state
* `hq`: that hypothesis
* `p`, `x`: a solution
* `h`: that hypothesis

The result: keeping has a positive probability there, and locking has `e^(x+2)` times that one. -/
theorem door_locked_law {q : DoorSt → DoorAct → ℝ} (hq : q .locked = doorAssist)
    {p : DoorSt → DoorAct → ℝ} {x : ℝ} (h : startRef doorBandPar doorLP (doorWhole q) .start p x) :
    0 < p .locked .keep ∧ p .locked .lock = p .locked .keep * Real.exp (x + 2) := by
  have hb := door_ref_bounds doorBandPar_ok h
  have hs := (startRef_state h (s := .locked) rfl).2
  have h4 : q .locked .lock = 4 := congrFun hq .lock
  have h0 : q .locked .keep = 0 := congrFun hq .keep
  rw [hs]
  exact doorBand_ratio (c := ((doorWhole q).withLevel fun _ => x).point doorLP p .locked) rfl
    (door_after_locked q x p) h4 h0 hb.1 hb.2

/-- **(K5) fails for the start version on whole models**: with the door locked, the robot's choice
changes when only the assistance values at the start change. Everything from the locked state on is
the same in both situations.

The result: two situations of the door that differ at the start only, a solution `p` for the first
one, and for every solution of the second one another law at the state `locked`. -/
theorem startRef_reads_start : ∃ q q' : DoorSt → DoorAct → ℝ, (∀ s, s ≠ .start → q s = q' s) ∧
    ∃ p x, startRef doorBandPar doorLP (doorWhole q) .start p x ∧
      ∀ p' x', startRef doorBandPar doorLP (doorWhole q') .start p' x' →
        p' .locked ≠ p .locked := by
  have hP := doorBandPar_ok
  obtain ⟨p, x, hp⟩ := startRef_exists doorLP_fits doorLP_cont (doorWhole_ok fun _ => doorAssist)
    (contAssist_const (q := fun _ => doorAssist) fun _ => rfl) hP DoorSt.start
  have hx := door_ref_bounds hP hp
  obtain ⟨q₀, hq₀⟩ := door_moves hP (x := x) (show (-2 : ℝ) < x by linarith)
  refine ⟨fun _ => doorAssist, fun s => if s = .start then q₀ else doorAssist,
    fun s hs => (ite_eq_right hs).symm, p, x, hp, fun p' x' hp' e => hq₀ ?_⟩
  obtain ⟨h0, h1⟩ := door_locked_law rfl hp
  obtain ⟨-, h2⟩ := door_locked_law (ite_eq_right (by decide)) hp'
  rw [e, h1] at h2
  have h3 := Real.exp_injective (mul_left_cancel₀ h0.ne' h2)
  obtain rfl : x = x' := by linarith
  have h4 := (door_startRef_iff hP _ x).1 ⟨p', hp'⟩
  rwa [ite_eq_left rfl] at h4

end SafeAgents.Constrained

import SafeAgents.Mind.BeliefExact
import Trial.Mind.VersionsSensorSame

/-!
# Errors of the sensor or of the world: the same belief after each record

`VersionsSensor.lean` moves the errors of a sensor into the world.  This file compares what Bayes'
rule computes.

* `errStep`, `errFwd`: Bayes' rule for a sensor with errors of its own.  Each move that is possible
  counts with the chance that it shows the reading.
* `errFwd_eq`: **after each record of readings the belief is the same** as the one that the usual
  rule gives in the world that contains the errors, if the last reading is forgotten there.
* `errHistory_exact`: so this belief is right, for the memory that holds all readings.
* `thermoErr_needed`: a thermometer that errs with chance 1/4 leads to the belief 3/4 that it is
  warm; **no sensor without errors in the same world does**.  So the state has to grow if the errors
  are moved into the world.
-/

namespace SafeAgents.Mind

open EventGameForm

variable {S : GameSig} {X K D Ω : Type}

section Forward

variable [Semiring K] [DecidableEq Ω]

/-- **One step of Bayes' rule for a sensor with errors of its own**, in forward form: each move
counts with the chance that the sensor shows the reading; nothing is divided.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  readings
* `[Semiring K]`: the arithmetic of the scalars
* `[DecidableEq Ω]`: readings are compared
* `G`: the form
* `σ`: the behaviour of all movers
* `see`: the sensor with errors
* `b`: the belief so far, a weighted list of states
* `ω`: the reading

The result is the next belief, not normalised. -/
def errStep (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : ErrSensor S X Ω K)
    (b : FinDist K X) (ω : Ω) : FinDist K X :=
  ((b.bind (G.moveLaw σ)).reweight fun m => (see.ofMove m).weight ω).map Move.dst

/-- **Bayes' rule along a record of readings**, for a sensor with errors of its own.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  readings
* `[Semiring K]`: the arithmetic of the scalars
* `[DecidableEq Ω]`: readings are compared
* `G`: the form
* `σ`: the behaviour of all movers
* `see`: the sensor with errors
* `b₀`: the belief at the start
* `o`: the readings, in order

The result is the belief after the record, not normalised. -/
def errFwd (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : ErrSensor S X Ω K)
    (b₀ : FinDist K X) (o : List Ω) : FinDist K X :=
  o.foldl (errStep G σ see) b₀

/-- The weight of a point times a vector is the mean of this vector at the point and 0 elsewhere.

* `K`, `Ω`: the scalars and the points
* `[Semiring K]`: the arithmetic of the scalars
* `[DecidableEq Ω]`: points are compared
* `V`: the module of the vectors
* `[AddCommMonoid V]`, `[Module K V]`: its structure
* `d`: the weighted list
* `ω`: the point
* `v`: the vector

The result is an equation in `V`. -/
theorem weight_smul {V : Type} [AddCommMonoid V] [Module K V] (d : FinDist K Ω) (ω : Ω) (v : V) :
    d.weight ω • v = d.expect fun a => if a = ω then v else 0 := by
  obtain ⟨l⟩ := d
  simp only [FinDist.weight, FinDist.expect]
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, ← ih, List.filter_cons]
    split_ifs with h1 h2 h2
    · rw [List.map_cons, List.sum_cons, add_smul]
    · exact absurd (of_decide_eq_true h1) h2
    · exact absurd (decide_eq_true h2) h1
    · rw [smul_zero, zero_add]

variable (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : ErrSensor S X Ω K)

omit [DecidableEq Ω] in
/-- The mean over the next move in the world that contains the errors: first the old move is drawn,
then its reading.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  readings
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the form
* `σ`: the behaviour, on the old states
* `see`: the sensor with errors
* `V`: the module of the values
* `[AddCommMonoid V]`, `[Module K V]`: its structure
* `z`: the state with the last reading
* `f`: a function of the landing state with its reading

The result is an equation in `V`. -/
theorem expect_moveLaw_errWorld {V : Type} [AddCommMonoid V] [Module K V] (z : X × Ω)
    (f : X × Ω → V) :
    ((errWorld G see).moveLaw (fun e y => σ e y.1) z).expect (fun m => f m.dst)
      = (G.moveLaw σ z.1).expect fun m => (see.ofMove m).expect fun ω => f (m.dst, ω) := by
  simp only [moveLaw, FinDist.expect_bind, FinDist.expect_map, errWorld, augmentLaw]
  rfl

/-- One step of the rule for a sensor with errors, as a mean.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  readings
* `[Semiring K]`: the arithmetic of the scalars
* `[DecidableEq Ω]`: readings are compared
* `G`: the form
* `σ`: the behaviour of all movers
* `see`: the sensor with errors
* `V`: the module of the values
* `[AddCommMonoid V]`, `[Module K V]`: its structure
* `b`: the belief so far
* `ω`: the reading
* `f`: a function of the state

The result is an equation in `V`. -/
theorem expect_errStep {V : Type} [AddCommMonoid V] [Module K V] (b : FinDist K X) (ω : Ω)
    (f : X → V) : (errStep G σ see b ω).expect f
      = b.expect fun x => (G.moveLaw σ x).expect fun m => (see.ofMove m).weight ω • f m.dst := by
  simp only [errStep, FinDist.expect_map, FinDist.expect_reweight, FinDist.expect_bind]

/-- **After each record of readings the belief is the same**: Bayes' rule with the chances of the
errors gives the belief that the usual rule gives in the world that contains the errors, if the last
reading is forgotten there.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  readings
* `[Semiring K]`: the arithmetic of the scalars
* `[DecidableEq Ω]`: readings are compared
* `G`: the form
* `σ`: the behaviour of all movers
* `see`: the sensor with errors
* `o`: the record
* `b`: the belief at the start in the new world
* `b'`: the belief at the start in the old world
* `hb`: the hypothesis that the second one is the first one where the reading is forgotten

The result is an equation of measures on the old states. -/
theorem errFwd_eq (o : List Ω) : ∀ {b : FinDist K (X × Ω)} {b' : FinDist K X},
    (hb : b'.toFinsupp = Meas.map Prod.fst b.toFinsupp) →
      (errFwd G σ see b' o).toFinsupp
        = Meas.map Prod.fst (fwd (errWorld G see) (fun e z => σ e z.1) lastReading b o).toFinsupp :=
    by
  induction o with
  | nil => exact fun hb => hb
  | cons ω o ih =>
    intro b b' hb
    refine ih ?_
    rw [← FinDist.toFinsupp_map]
    change (errStep G σ see b' ω).expect _
      = ((bayesStep (errWorld G see) (fun e z => σ e z.1) lastReading b ω).map Prod.fst).expect _
    rw [FinDist.expect_map, InterpMap.expect_bayesStep, expect_errStep,
      ← FinDist.expect_toFinsupp b', hb, Meas.expect_map, FinDist.expect_toFinsupp]
    refine congrArg _ (funext fun z => ?_)
    refine Eq.trans ?_ (expect_moveLaw_errWorld G σ see z fun w =>
      if w.2 = ω then Meas.pure w.1 else 0).symm
    exact congrArg _ (funext fun m => weight_smul _ ω _)

end Forward

/-- To normalise and then to forget is to forget and then to normalise.

* `K`: the scalars
* `[Field K]`: their arithmetic
* `X`, `Y`: the points and what is kept of them
* `f`: the map that forgets
* `d`, `d'`: two weighted lists
* `h`: the hypothesis that the second one is the first one after forgetting, as measures

The result is the same for the two normalised lists. -/
theorem toFinsupp_normalise_of_map [Field K] {Y : Type} (f : X → Y) {d : FinDist K X}
    {d' : FinDist K Y} (h : d'.toFinsupp = Meas.map f d.toFinsupp) :
    (normalise d').toFinsupp = Meas.map f (normalise d).toFinsupp := by
  have h2 : d'.mass = d.mass := by
    rw [← FinDist.mass_toFinsupp, h, Meas.mass_map, FinDist.mass_toFinsupp]
  rw [normalise_toFinsupp, normalise_toFinsupp, h2, h]
  exact (Finsupp.mapDomain_smul _ _).symm

/-- **This belief is right**: with a memory that holds all readings, the normalised belief that
Bayes' rule computes with the chances of the errors is the right one for each record.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the arithmetic and the order of the
  scalars
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: readings are compared
* `G`: the form
* `σ`: the behaviour of all movers, which does not read the memory
* `see`: the sensor with errors
* `hG`: the hypothesis that the form is well formed
* `hs`: the hypothesis that the readings of each move have probabilities
* `hσ`: the hypothesis that the behaviour is a policy at the draws
* `x₀`: the start state
* `ω₀`: some reading; none is chosen by the result

The result is `IsBeliefAt` on the form with a mind that reads the sensor with errors and keeps all
readings, about the state. -/
theorem errHistory_exact [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : ErrSensor S X Ω K)
    (hG : G.WF) (hs : ∀ e y a x', (see e y a x').IsProb) (hσ : σ.IsPolicyAtDraws G) (x₀ : X)
    (ω₀ : Ω) :
    IsBeliefAt (withErrMind G see fun μ ω => μ ++ [ω]) (fun e z => σ e z.1) (x₀, []) Prod.snd
      Prod.fst fun o => normalise (errFwd G σ see (FinDist.pure x₀) o) := by
  have hσ' : StatePolicy.IsPolicyAtDraws (fun e (z : X × Ω) => σ e z.1) (errWorld G see) :=
    ⟨fun e z a ha => hσ.onMenu e z.1 a ha, fun z p hp hm => by
      obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
      exact hσ.prob z.1 q hq hm⟩
  have h1 := Filter.history_exact (errWorld G see) (fun e z => σ e z.1) lastReading
    (errWorld_wf (upd := fun (μ : List Ω) ω => μ ++ [ω]) hG hs).1 hσ' (x₀, ω₀)
  refine (isBeliefAt_errWorld_iff (upd := fun (μ : List Ω) ω => μ ++ [ω])
    (σ := fun e z => σ e z.1) hG.rank_lt (fun e z a ha => hσ.onMenu e z.1 a ha) id _ x₀ ω₀
    []).2 fun o => ?_
  have h2 := (h1 o).map Prod.fst
  rw [Meas.map_map] at h2
  rw [toFinsupp_normalise_of_map Prod.fst (errFwd_eq G σ see o
    (b := FinDist.pure (x₀, ω₀)) (b' := FinDist.pure x₀) ?_)]
  · exact h2
  · rw [FinDist.toFinsupp_pure, FinDist.toFinsupp_pure]
    exact (Finsupp.mapDomain_single (f := Prod.fst) (a := (x₀, ω₀)) (b := (1 : K))).symm

/-! ### The state has to grow -/

/-- **A thermometer that errs with chance 1/4**, in the two-state weather model
`NoisySensor.model`, which has no thermometer: the reading `true` means "warm".

The result is a sensor with errors of its own. -/
def thermoErr : ErrSensor NoisySensor.sig (Option Bool) Bool ℚ := fun _ _ _ x =>
  if x = some true then ⟨[(true, 3 / 4), (false, 1 / 4)]⟩ else ⟨[(true, 1 / 4), (false, 3 / 4)]⟩

/-- The belief that it is warm with probability 3/4.

The result is a weighted list. -/
def warm : FinDist ℚ (Option Bool) := ⟨[(some true, 3 / 4), (some false, 1 / 4)]⟩

/-- **A sensor with errors of its own does what no sensor without errors does in the same world**:
after the reading "warm" the thermometer leads to the belief 3/4 that it is warm, and no sensor
that shows a function of the move does, unless its reading "warm" has probability 0.

The result is the conjunction of the two statements. -/
theorem thermoErr_needed :
    IsPosteriorOf warm.toFinsupp (errFwd NoisySensor.model (NoisySensor.act _) thermoErr
        (FinDist.pure none) [true]).toFinsupp ∧
      ∀ see : Sensor NoisySensor.sig (Option Bool) Bool,
        (fwd NoisySensor.model (NoisySensor.act _) see (FinDist.pure none) [true]).mass ≠ 0 →
          ¬ IsPosteriorOf warm.toFinsupp (fwd NoisySensor.model (NoisySensor.act _) see
            (FinDist.pure none) [true]).toFinsupp := by
  refine ⟨isPosteriorOf_of_B (by decide +kernel), fun see hm h => ?_⟩
  refine (NoisySensor.posterior_ne see hm).2 ?_
  rwa [← FinDist.toFinsupp_map]

end SafeAgents.Mind

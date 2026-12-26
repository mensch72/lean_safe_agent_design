import SafeAgents.Analyst.BeliefImage
import Trial.Levels.HierarchyOptionsMem

/-!
# A sensor with errors of its own can be moved into the world

A sensor (`Mind.Sensor`) shows a function of the move.  A sensor *with errors of its own* shows a
random reading, with a law that depends on the move (`Mind.ErrSensor`).  A mind that reads such a
sensor is `Mind.withErrMind`.

The errors can be moved into the world: in `Mind.errWorld` the state also has the last reading,
which is drawn when the move lands, and the sensor `Mind.lastReading`, which has no errors, reads
it off the state.  This file shows that **to forget the reading is an exact map**
(`forgetReading_commutes`).  For a sensor without errors the new construction is the old one
(`withErrMind_ofSensor`).

What follows for plays, beliefs and values is in `VersionsSensorSame.lean`; the belief that Bayes'
rule gives after each record is in `VersionsSensorFilter.lean`.
-/

namespace SafeAgents

open EventGameForm

variable {S : GameSig} {X K D Ω Mem Y : Type}

/-! ### A form with a random memory -/

section Augment

/-- A form that is augmented by a random memory satisfies the rank law if the form does.

* `S`, `X`, `K`, `D`, `Mem`: the signature, the states, the scalars, the laws of waiting times and
  the memories
* `[MulZeroClass K]`: weights are multiplied and compared with 0
* `G`: the form
* `u`: the law of the next memory
* `hG`: the hypothesis that every move of the form lowers the rank

The result is `(G.augmentLaw u).RankLaw`. -/
theorem augmentLaw_rankLaw [MulZeroClass K] (G : EventGameForm S X K D)
    (u : Mem → S.E → X → S.A → X → FinDist K Mem) (hG : G.RankLaw) :
    (G.augmentLaw u).RankLaw := fun m hm => hG m.forget (G.augmentLaw_isMove u m hm)

/-- A form that is augmented by a random memory is well formed if the form is and each law of the
next memory is a probability.

* `S`, `X`, `K`, `D`, `Mem`: the signature, the states, the scalars, the laws of waiting times and
  the memories
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the form
* `u`: the law of the next memory
* `hG`: the hypothesis that the form is well formed
* `hu`: the hypothesis that each law of the next memory is a probability

The result is `(G.augmentLaw u).WF`. -/
theorem augmentLaw_wf [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (u : Mem → S.E → X → S.A → X → FinDist K Mem) (hG : G.WF)
    (hu : ∀ μ e y a x', (u μ e y a x').IsProb) : (G.augmentLaw u).WF where
  pre_nonneg z := Mind.FD.nonNeg_map _ (hG.pre_nonneg z.1)
  pre_mass z := by
    rcases hG.pre_mass z.1 with h | h
    · left
      simpa [isTerminal, augmentLaw, FinDist.map] using h
    · right
      exact (Mind.FD.mass_map _ _).trans h
  menu_ok z p hp := by
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    exact hG.menu_ok z.1 q hq
  chance_forced z p hp := by
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    exact hG.chance_forced z.1 q hq
  land_prob z p hp a ha := by
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    exact (hG.land_prob z.1 q hq a ha).bind fun r _ _ => (hu _ _ _ _ r.1).map _
  rank_lt := augmentLaw_rankLaw G u hG.rank_lt
  hold_wf m hm := hG.hold_wf _ (G.augmentLaw_isMove u m hm)

end Augment

namespace Mind

/-! ### The two forms -/

/-- **A sensor with errors of its own**: the reading of a move is drawn from a law that depends on
the kind of event, the state before, the action and the state after.

* `S`: the signature
* `X`: the states
* `Ω`: the readings
* `K`: the scalars, for the chances

The result is the type of such sensors. -/
abbrev ErrSensor (S : GameSig) (X Ω K : Type) : Type := S.E → X → S.A → X → FinDist K Ω

/-- The law of the reading of a move.

* `S`, `X`, `Ω`, `K`: the signature, the states, the readings and the scalars
* `see`: the sensor
* `m`: the move

The result is a weighted list of readings. -/
def ErrSensor.ofMove (see : ErrSensor S X Ω K) (m : Move S X) : FinDist K Ω :=
  see m.e m.y m.a m.dst

/-- A sensor without errors, read as a sensor whose errors have chance 0.

* `S`, `X`, `Ω`, `K`: the signature, the states, the readings and the scalars
* `[One K]`: the chance 1
* `see`: the sensor

The result is the sensor with errors. -/
def ErrSensor.ofSensor [One K] (see : Sensor S X Ω) : ErrSensor S X Ω K :=
  fun e y a x' => FinDist.pure (see e y a x')

/-- **The form with a mind that reads a sensor with errors**: at the end of each move a reading is
drawn and the memory is updated by it.

* `S`, `X`, `K`, `D`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the readings and the memories
* `[Mul K]`: chances are multiplied
* `G`: the form
* `see`: the sensor with errors
* `upd`: the update of the memory

The result is a form on the states `X × Mem`. -/
def withErrMind [Mul K] (G : EventGameForm S X K D) (see : ErrSensor S X Ω K)
    (upd : Mem → Ω → Mem) : EventGameForm S (X × Mem) K D :=
  G.augmentLaw fun μ e y a x' => (see e y a x').map (upd μ)

/-- **The world that contains the errors**: the state also has the last reading, which is drawn when
the move lands.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  readings
* `[Mul K]`: chances are multiplied
* `G`: the form
* `see`: the sensor with errors

The result is a form on the states `X × Ω`. -/
def errWorld [Mul K] (G : EventGameForm S X K D) (see : ErrSensor S X Ω K) :
    EventGameForm S (X × Ω) K D :=
  G.augmentLaw fun _ => see

/-- **The sensor of this world**, which has no errors: it shows the reading that is a part of the
state after the move.

* `S`, `X`, `Ω`: the signature, the states and the readings

The result is a sensor on the states `X × Ω`. -/
def lastReading : Sensor S (X × Ω) Ω := fun _ _ _ z => z.2

/-- **The map that forgets the reading**: a state with the last reading and a memory becomes the
state with the memory.

* `S`, `X`, `Ω`, `Mem`: the signature, the states, the readings and the memories

The result is an interpretation map that keeps events and actions. -/
def forgetReading : InterpMap S S ((X × Ω) × Mem) (X × Mem) :=
  ⟨fun z => (z.1.1, z.2), id, id⟩

/-- **For a sensor without errors nothing is new.**

* `S`, `X`, `K`, `D`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the readings and the memories
* `[MulOneClass K]`: chances are multiplied, with the chance 1
* `G`: the form
* `see`: the sensor without errors
* `upd`: the update of the memory

The result is that the new form with a mind is `withMind G see upd`. -/
theorem withErrMind_ofSensor [MulOneClass K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) : withErrMind G (ErrSensor.ofSensor see) upd = withMind G see upd :=
  G.augmentLaw_pure fun μ e y a x' => upd μ (see e y a x')

variable [Semiring K] (G : EventGameForm S X K D) (see : ErrSensor S X Ω K) (upd : Mem → Ω → Mem)

/-- **To forget the reading is exact**: the map carries the dynamics of the world that contains the
errors, with a mind that reads the sensor without errors, to the dynamics of the old world with a
mind that reads the sensor with errors.

* `S`, `X`, `K`, `D`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the readings and the memories
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the form
* `see`: the sensor with errors
* `upd`: the update of the memory

The result is that `forgetReading` commutes with the open dynamics. -/
theorem forgetReading_commutes :
    forgetReading.CommutesOpen (withMind (errWorld G see) lastReading upd)
      (withErrMind G see upd) where
  pre z := by
    simp only [withMind, errWorld, withErrMind, augment, augmentLaw, forgetReading,
      FinDist.toFinsupp_map, Meas.map_map]
    rfl
  land e z a := by
    rw [← FinDist.toFinsupp_map]
    refine congrArg FinDist.toFinsupp ?_
    simp only [withMind, errWorld, withErrMind, augment, augmentLaw, forgetReading,
      FD.map_bind, FD.map_map]
    rfl
  term z := by simp [withMind, errWorld, withErrMind, augment, augmentLaw, forgetReading,
    isTerminal, FinDist.map]
  wp _ _ := rfl
  hold _ := rfl

/-- **A behaviour in the new world that does not look at the reading**: the same behaviour of all
movers as in the old world, which may look at the state and at the memory.

* `S`, `X`, `K`, `Ω`, `Mem`: the signature, the states, the scalars, the readings and the memories
* `σ`: the behaviour, on the old states with the memory

The result is a behaviour on the new states with the memory. -/
def unread {K : Type} (σ : StatePolicy S (X × Mem) K) : StatePolicy S ((X × Ω) × Mem) K :=
  fun e z => σ e (z.1.1, z.2)

end Mind
end SafeAgents

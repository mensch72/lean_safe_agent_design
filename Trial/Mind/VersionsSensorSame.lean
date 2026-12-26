import Trial.Mind.VersionsSensor

/-!
# Errors of the sensor or of the world: the same plays, beliefs and values

`VersionsSensor.lean` moves the errors of a sensor into the world: `Mind.errWorld` keeps the last
reading in the state, and the sensor `Mind.lastReading` there has no errors.  This file draws the
conclusions.  For every world, every sensor with errors, every memory and every behaviour of all
movers

* the AI player has the same rules (`mindPolicy_errWorld`),
* the memories have **the same right beliefs** in both forms (`isBeliefAt_errWorld_iff`),
* **all linear values and all capabilities are the same** (`linValue_errWorld`, `gac_errWorld`), and
  so are the chances of the plays (`pathLaw_errWorld`),
* and the new world is well formed if the old one is and the readings have probabilities
  (`errWorld_wf`).

The reading that the state holds at the start does not matter.
-/

namespace SafeAgents.Mind

open EventGameForm

variable {S : GameSig} {X K D Ω Mem Y : Type} [Semiring K] {G : EventGameForm S X K D}
  {see : ErrSensor S X Ω K} {upd : Mem → Ω → Mem}

/-- **To forget the reading is exact under every behaviour** of all movers together; the behaviour
may depend on the state and on the memory.

* `S`, `X`, `K`, `D`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the readings and the memories
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the form
* `see`: the sensor with errors
* `upd`: the update of the memory
* `σ`: the behaviour, on the old states with the memory

The result is that `forgetReading` commutes with the closed dynamics; in the new world the behaviour
does not look at the reading. -/
theorem forgetReading_commutes_closed (σ : StatePolicy S (X × Mem) K) :
    forgetReading.Commutes (withMind (errWorld G see) lastReading upd)
      (unread σ) (withErrMind G see upd) σ :=
  (forgetReading_commutes G see upd).commutes fun e z => by
    change (σ e (z.1.1, z.2)).toFinsupp = Meas.map id (σ e (z.1.1, z.2)).toFinsupp
    rw [Meas.map, Finsupp.mapDomain_id]

/-- **The chances of the plays are the same.**

* `S`, `X`, `K`, `D`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the readings and the memories
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the form
* `see`: the sensor with errors
* `upd`: the update of the memory
* `σ`: the behaviour, on the old states with the memory
* `n`: the number of moves
* `x`: the start state
* `ω`: any reading, as the last one at the start
* `μ`: the memory at the start

The result is that the law of the plays with the old sensor is that in the new world, where in each
move the reading is forgotten. -/
theorem pathLaw_errWorld (σ : StatePolicy S (X × Mem) K) (n : ℕ) (x : X) (ω : Ω) (μ : Mem) :
    ((withErrMind G see upd).pathLaw σ n (x, μ)).toFinsupp
      = Meas.map (List.map forgetReading.move)
          ((withMind (errWorld G see) lastReading upd).pathLaw
            (unread σ) n ((x, ω), μ)).toFinsupp :=
  (forgetReading_commutes_closed σ).pathLaw_eq n ((x, ω), μ)

/-- Both forms satisfy the rank law if the old world does.

* `S`, `X`, `K`, `D`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the readings and the memories
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the form
* `see`: the sensor with errors
* `upd`: the update of the memory
* `hG`: the hypothesis that every move of the old world lowers the rank

The result is the pair of the two rank laws. -/
theorem errWorld_rankLaw (hG : G.RankLaw) :
    (withMind (errWorld G see) lastReading upd).RankLaw ∧ (withErrMind G see upd).RankLaw :=
  ⟨withMind_rankLaw _ _ _ (augmentLaw_rankLaw G _ hG), augmentLaw_rankLaw G _ hG⟩

/-- **The new world is well formed** if the old one is and the readings have probabilities; so are
both forms with a mind.

* `S`, `X`, `K`, `D`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the readings and the memories
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the form
* `see`: the sensor with errors
* `upd`: the update of the memory
* `hG`: the hypothesis that the old world is well formed
* `hs`: the hypothesis that the readings of each move have probabilities

The result is that the new world, the form with a mind on it, and the form with a mind that reads
the sensor with errors are well formed. -/
theorem errWorld_wf [PartialOrder K] [IsOrderedRing K] [WaitWF D] (hG : G.WF)
    (hs : ∀ e y a x', (see e y a x').IsProb) :
    (errWorld G see).WF ∧ (withMind (errWorld G see) lastReading upd).WF
      ∧ (withErrMind G see upd).WF := by
  have h1 : (errWorld G see).WF := augmentLaw_wf G _ hG fun _ => hs
  exact ⟨h1, withMind_wf _ _ _ h1, augmentLaw_wf G _ hG fun _ e y a x' => (hs e y a x').map _⟩

/-- A behaviour that chooses from the menus still does so if the reading is forgotten first.

* `S`, `X`, `K`, `D`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the readings and the memories
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the form
* `see`: the sensor with errors
* `upd`: the update of the memory
* `σ`: the behaviour
* `hσ`: the hypothesis that it chooses from the menus

The result is the same for the behaviour in the new world. -/
theorem onMenu_errWorld {σ : StatePolicy S (X × Mem) K} (hσ : σ.OnMenu (withErrMind G see upd)) :
    (unread σ).OnMenu (withMind (errWorld G see) lastReading upd) :=
  fun e z a ha => hσ e (z.1.1, z.2) a ha

/-- **The AI player has the same rules in both forms**: a rule that reads its memory and what it is
told about the state does not notice where the errors are.

* `S`, `X`, `K`, `D`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the readings and the memories
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the form
* `see`: the sensor with errors
* `[DecidableEq S.M]`: movers are compared
* `r`: the AI player
* `pol`: its rule
* `σ`: the behaviour of all others, on the old states

The result is that the behaviour which the rule gives in the new world is the one that it gives in
the old world, without a look at the reading. -/
theorem mindPolicy_errWorld [DecidableEq S.M] (r : S.M) (pol : Mem → S.E → S.B → FinDist K S.A)
    (σ : StatePolicy S X K) :
    mindPolicy (errWorld G see) r pol (fun e z => σ e z.1) = unread (mindPolicy G r pol σ) := rfl

/-- **The memories have the same right beliefs.**  A belief for each memory is right with the sensor
that has errors of its own exactly if it is right in the world that contains the errors.

* `S`, `X`, `K`, `D`, `Ω`, `Mem`, `Y`: the signature, the states, the scalars, the laws of waiting
  times, the readings, the memories and what the beliefs are about
* `[Semiring K]`: the arithmetic of the scalars
* `[DecidableEq Mem]`: memories are compared
* `G`: the form
* `see`: the sensor with errors
* `upd`: the update of the memory
* `σ`: the behaviour
* `hG`: the hypothesis that every move of the old world lowers the rank
* `hσ`: the hypothesis that the behaviour chooses from the menus
* `about`: the part of the state that the beliefs are about
* `bel`: the belief of each memory
* `x₀`: the start state
* `ω₀`: any reading, as the last one at the start
* `μ₀`: the memory at the start

The result is the equivalence of the two statements `IsBeliefAt`. -/
theorem isBeliefAt_errWorld_iff [DecidableEq Mem] {σ : StatePolicy S (X × Mem) K} (hG : G.RankLaw)
    (hσ : σ.OnMenu (withErrMind G see upd)) (about : X → Y) (bel : Mem → FinDist K Y) (x₀ : X)
    (ω₀ : Ω) (μ₀ : Mem) :
    IsBeliefAt (withErrMind G see upd) σ (x₀, μ₀) Prod.snd (fun z => about z.1) bel ↔
      IsBeliefAt (withMind (errWorld G see) lastReading upd) (unread σ)
        ((x₀, ω₀), μ₀) Prod.snd (fun z => about z.1.1) bel :=
  (forgetReading_commutes_closed σ).isBeliefAt_iff (errWorld_rankLaw hG).1 (errWorld_rankLaw hG).2
    (onMenu_errWorld hσ) hσ Prod.snd (fun z => about z.1) bel ((x₀, ω₀), μ₀)

/-- **All values are the same**: with weights, contributions, factors and final values that do not
look at the reading, a linear value has the same size with the sensor that has errors of its own as
in the world that contains the errors.

* `S`, `X`, `K`, `D`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the readings and the memories
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the form
* `see`: the sensor with errors
* `upd`: the update of the memory
* `σ`: the behaviour
* `V`: the module of the values
* `[AddCommMonoid V]`, `[Module K V]`: its structure
* `hG`: the hypothesis that every move of the old world lowers the rank
* `hσ`: the hypothesis that the behaviour chooses from the menus
* `w`, `cm`, `κ`: the weight, the contribution and the factor of each move
* `cont`: the final values
* `x`: the state
* `ω`: any reading, as the last one
* `μ`: the memory

The result is an equation in `V`. -/
theorem linValue_errWorld {σ : StatePolicy S (X × Mem) K} {V : Type} [AddCommMonoid V] [Module K V]
    (hG : G.RankLaw) (hσ : σ.OnMenu (withErrMind G see upd)) (w : Move S (X × Mem) → K)
    (cm : Move S (X × Mem) → V) (κ : Move S (X × Mem) → K) (cont : X × Mem → V) (x : X) (ω : Ω)
    (μ : Mem) :
    (withErrMind G see upd).linValue w σ cm κ cont (x, μ)
      = (withMind (errWorld G see) lastReading upd).linValue (w ∘ forgetReading.move)
          (unread σ) (cm ∘ forgetReading.move) (κ ∘ forgetReading.move)
          (fun z => cont (z.1.1, z.2)) ((x, ω), μ) :=
  (forgetReading_commutes_closed σ).linValue_eq (errWorld_rankLaw hG).1 (errWorld_rankLaw hG).2
    (onMenu_errWorld hσ) hσ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    ((x, ω), μ)

/-- **All capabilities are the same**: the best-known example of such values, the chance to reach a
set of states, discounted.

* `S`, `X`, `K`, `D`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting times,
  the readings and the memories
* `[Semiring K]`: the arithmetic of the scalars
* `G`: the form
* `see`: the sensor with errors
* `upd`: the update of the memory
* `σ`: the behaviour
* `hG`: the hypothesis that every move of the old world lowers the rank
* `hσ`: the hypothesis that the behaviour chooses from the menus
* `w`: the weight of each move
* `g`: the goal, a set of old states with the memory
* `cont`: the final values
* `x`: the state
* `ω`: any reading, as the last one
* `μ`: the memory

The result is an equation of scalars. -/
theorem gac_errWorld {σ : StatePolicy S (X × Mem) K} (hG : G.RankLaw)
    (hσ : σ.OnMenu (withErrMind G see upd)) (w : Move S (X × Mem) → K) (g : X × Mem → Bool)
    (cont : X × Mem → K) (x : X) (ω : Ω) (μ : Mem) :
    (withErrMind G see upd).gac w σ g cont (x, μ)
      = (withMind (errWorld G see) lastReading upd).gac (w ∘ forgetReading.move) (unread σ)
          (fun z => g (z.1.1, z.2)) (fun z => cont (z.1.1, z.2)) ((x, ω), μ) :=
  (forgetReading_commutes_closed σ).gac_eq (errWorld_rankLaw hG).1 (errWorld_rankLaw hG).2
    (onMenu_errWorld hσ) hσ (fun _ => rfl) g cont ((x, ω), μ)

end SafeAgents.Mind

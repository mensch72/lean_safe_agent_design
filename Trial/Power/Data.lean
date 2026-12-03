import SafeAgents.Examples.Toy

/-!
# Trial: the data that the power metrics read (plan task 2.1 (a))

The specification is Section 6.1 of `notes/power-axiomatics.md`.  This file contains data, laws on
the data as named predicates, and a few statements about them.  It contains no metric and no
formula of a metric (plan decision 16).

## What is here

* `FinDist.uniformOn`: the uniform weighted list on a list, a probability on a non-empty list
  (`FinDist.uniformOn_isProb`).
* `PowerData S Γ X K`: the data beside an event game form, as one record.  It reuses the goal data
  of the main library unchanged (`Meaning`, `GoalSpec`, `GoalPolicy`).
* `PowerData.WF`: the laws on the data.  `PowerData.Flat`: the flat case.
  `PowerData.AvgReadsInfo`: the goal-averaging measure reads the state only through the
  information map of the human whose goals it averages.
* `EventGameForm.LandingBound`: Assumption A of the trajectory-power note for a weight on the
  states; it holds for the weight 1 (`EventGameForm.landingBound_one`).
* `GoalPolicy.aimVia`: the aiming map that a goal-conditioned policy induces (question B5).
* `Profile.LegalFor`: legality of one mover's part of a profile.  Of a goal-conditioned policy
  only the part of the human who holds the goal is read, so `PowerData.WF` asks legality of that
  part only; `Profile.Legal.update` puts such a part into a legal profile.
* The data for the toy model of task 1.8 (`Toy.powerData`), with its laws.

Everything is proved; the file has no `sorry`.

## What the core did not have

* A uniform distribution.
* Legality of one mover's part of a profile (the core has legality of a whole profile only).
* A point of a probability measure has weight at most 1 (`Meas.apply_le_one`).
* A weight on the states and Assumption A (plan L6 and L7, "Open (Stage 2, task 2.1)").
* A way to say which players are humans and which are AI players (plan L10: the kinds of movers
  do not separate them).

## Awkward spots

* **The goal-averaging measure is indexed by the state** (plan Section 5.5: "one per state"), but
  a profile reads the information state.  The average of a human's goal-conditioned policies is
  therefore a profile only under `PowerData.AvgReadsInfo`, and even then a profile is obtained
  from the state-indexed family only through a section of the information map.  A family indexed
  by the human's information state would give the profile directly and would agree with the
  state-indexed one wherever the human observes the state, as in the EMPO paper's setting.  This
  is a point for Checkpoint 2; parts (c) and (f) of the task meet it first.
* **Assumption A at sub-moves.**  A waypoint move may be a sub-move with a deterministic landing
  (in the toy model the human's move is one), and `LandingBound` then forces weight at least 1 on
  the state it lands in.  The note's form of the assumption, a bound on the law of the next
  waypoint under a profile, does not; it needs the kernel of the waypoint chain (part (b)).  See
  question E12.
* **One label type for all humans.**  `PowerData.WF` and `PowerData.Flat` quantify over the
  listed humans and their listed labels; the fields are total functions, and their values
  elsewhere are not constrained (the pattern of plan L7: laws on what is listed only).

## Not here

The aiming map and the policy model of the AI players are arguments of the abstract objects of
part (c) (`AimPolicy S X K`, `Profile S K`), not fields of `PowerData` (plan Section 5.6;
decision 13).
-/

namespace SafeAgents

/-! ### Two additions to the distributions -/

namespace Meas

variable {K α : Type}

/-- a point of a probability measure has weight at most 1 -/
theorem apply_le_one [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : Meas K α}
    (hd : IsProb d) (a : α) : d a ≤ 1 := by
  have hnn : ∀ b, 0 ≤ d b := (nonNeg_iff d).1 hd.1
  rw [← hd.2, mass, Finsupp.sum]
  by_cases ha : a ∈ d.support
  · exact Finset.single_le_sum (fun b _ => hnn b) ha
  · rw [Finsupp.notMem_support_iff.1 ha]
    exact Finset.sum_nonneg fun b _ => hnn b

end Meas

namespace FinDist

variable {K α : Type}

/-- **The uniform weighted list** on a list: every entry gets the weight `1 / n`, where `n` is
the length of the list.  On a list without repetitions it denotes the uniform distribution. -/
def uniformOn [DivisionRing K] (l : List α) : FinDist K α := ofFn l fun _ => (l.length : K)⁻¹

/-- the uniform weighted list on a non-empty list is a probability -/
theorem uniformOn_isProb [Field K] [LinearOrder K] [IsStrictOrderedRing K] {l : List α}
    (hl : l ≠ []) : (uniformOn l : FinDist K α).IsProb := by
  have hn : (0 : K) < (l.length : K) := by exact_mod_cast List.length_pos_iff.2 hl
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
    exact inv_nonneg.2 hn.le
  · simp [uniformOn, ofFn, mass, List.map_map, Function.comp_def, hn.ne']

end FinDist

/-! ### Legality of one mover's part of a profile -/

namespace Profile

variable {S : GameSig} {K : Type} [Semiring K] [PartialOrder K]

/-- **Legal for the mover `i`**: at the labels of the event types that `i` owns, only actions of
the menu are charged, and where the menu is not empty the policy is a probability.  Nothing is
asked of the other movers' parts. -/
def LegalFor (π : Profile S K) (i : S.M) : Prop :=
  ∀ e, S.owner e = i → ∀ b,
    (∀ a, (π e b).Charges a → a ∈ S.menu e b) ∧ (S.menu e b ≠ [] → (π e b).IsProb)

/-- a legal profile is legal for every mover -/
theorem Legal.legalFor {π : Profile S K} (h : π.Legal) (i : S.M) : π.LegalFor i :=
  fun e _ b => ⟨h.onMenu e b, h.prob e b⟩

/-- replacing one mover's part of a legal profile by a part that is legal for that mover gives a
legal profile -/
theorem Legal.update {π σ : Profile S K} {i : S.M} (hπ : π.Legal) (hσ : σ.LegalFor i) :
    (π.update i σ).Legal := by
  have key : ∀ e, S.owner e = i → π.update i σ e = σ e := fun e he => by
    simp [Profile.update, he]
  refine ⟨fun e b a ha => ?_, fun e b hne => ?_⟩
  · by_cases he : S.owner e = i
    · rw [key e he] at ha
      exact (hσ e he b).1 a ha
    · rw [Profile.update_other π σ i e he] at ha
      exact hπ.onMenu e b a ha
  · by_cases he : S.owner e = i
    · rw [key e he]
      exact (hσ e he b).2 hne
    · rw [Profile.update_other π σ i e he]
      exact hπ.prob e b hne

end Profile

/-! ### The data -/

/-- **The data that the power metrics read beside an event game form** (plan task 2.1 (a)).
The label type `Γ` is one type for all humans, fixed before the state type (plan L6); a human's
goals are a list of labels.  All fields are data; the laws are `PowerData.WF`. -/
structure PowerData (S : GameSig) (Γ X K : Type) where
  /-- the players whose power is measured (the humans) -/
  humans : List S.M
  /-- the AI players (the kinds of movers do not separate them from the other players, L10) -/
  ai : S.M → Bool
  /-- the goal labels `𝒢_h` of each human -/
  goals : S.M → List Γ
  /-- the meaning map and the goal weights: the weight with which a goal enters a sum over goals
  (1 for every label in the flat case) -/
  spec : GoalSpec Γ X K
  /-- the goal-averaging measure: for each human and each state, the probability measure on that
  human's goal labels with which the human's goal-conditioned policies are averaged when another
  player's capability is evaluated (question C1); a different object from the goal weights -/
  avg : S.M → X → FinDist K Γ
  /-- the weight `w` on the states, for each human: `Ψ / p₀` in the trajectory-power note, where
  the precision `p₀` is a feature of the human; the weight of a target set is the sum of the
  weights of its states -/
  stateWeight : S.M → X → K
  /-- the goal-conditioned policies: one profile per goal label, of which only the part of the
  human who holds the goal is read (decision 6) -/
  pol : GoalPolicy S Γ K

namespace PowerData

variable {S : GameSig} {Γ X K : Type}

/-- **The laws on the data.**  Every clause is about the listed humans and their listed labels
only. -/
structure WF [Semiring K] [PartialOrder K] (D : PowerData S Γ X K) : Prop where
  /-- no human is listed twice -/
  humans_nodup : D.humans.Nodup
  /-- a human is a player and not an AI player -/
  human_player : ∀ h ∈ D.humans, S.kind h = Kind.player ∧ D.ai h = false
  /-- an AI player is a player -/
  ai_player : ∀ i, D.ai i = true → S.kind i = Kind.player
  /-- no goal label of a human is listed twice -/
  goals_nodup : ∀ h ∈ D.humans, (D.goals h).Nodup
  /-- goal weights are not negative -/
  weight_nonneg : ∀ h ∈ D.humans, ∀ γ ∈ D.goals h, 0 ≤ D.spec.weight γ
  /-- the goal-averaging measure is a probability -/
  avg_prob : ∀ h ∈ D.humans, ∀ x, (D.avg h x).IsProb
  /-- the goal-averaging measure charges the human's goal labels only -/
  avg_goals : ∀ h ∈ D.humans, ∀ x γ, (D.avg h x).Charges γ → γ ∈ D.goals h
  /-- state weights are not negative -/
  stateWeight_nonneg : ∀ h ∈ D.humans, ∀ x, 0 ≤ D.stateWeight h x
  /-- the part of a goal-conditioned policy that is read, the part of the human who holds the
  goal, is legal -/
  pol_legal : ∀ h ∈ D.humans, ∀ γ ∈ D.goals h, (D.pol γ).LegalFor h

/-- **The flat case**: every goal label has weight 1, the goal-averaging measure is uniform on
the human's goal labels, and every state has weight 1.  The EMPO paper's setting is flat. -/
structure Flat [DivisionRing K] (D : PowerData S Γ X K) : Prop where
  /-- weight 1 for every goal label -/
  weight_one : ∀ h ∈ D.humans, ∀ γ ∈ D.goals h, D.spec.weight γ = 1
  /-- the goal-averaging measure denotes the uniform distribution on the human's goal labels -/
  avg_uniform : ∀ h ∈ D.humans, ∀ x,
    (D.avg h x).toFinsupp = (FinDist.uniformOn (D.goals h) : FinDist K Γ).toFinsupp
  /-- weight 1 for every state -/
  stateWeight_one : ∀ h ∈ D.humans, ∀ x, D.stateWeight h x = 1

/-- **The goal-averaging measure reads the state only through the information map** of the human
whose goals it averages.  Without this, the average of the human's goal-conditioned policies is
not a profile (plan L11). -/
def AvgReadsInfo {Rate : Type} (G : EventGameForm S X Rate K) (D : PowerData S Γ X K) : Prop :=
  ∀ h ∈ D.humans, ∀ x x', G.info h x = G.info h x' → D.avg h x = D.avg h x'

end PowerData

/-- **The aiming map that a goal-conditioned policy induces**, where `label` sends each target
cell to a goal label whose meaning is to reach that cell at the next waypoint (plan Section 5.6;
question B5). -/
def GoalPolicy.aimVia {S : GameSig} {Γ X K : Type} (pol : GoalPolicy S Γ K)
    (label : (X → Bool) → Γ) : AimPolicy S X K := fun c => pol (label c)

/-! ### Assumption A -/

namespace EventGameForm

variable {S : GameSig} {X Rate K : Type} (G : EventGameForm S X Rate K)

/-- **Assumption A of the trajectory-power note** for the weight `w` on the states: at every
charged draw of a waypoint move and for every action of its menu, the landing kernel gives no
state more than its weight.  Since the weight of a set is the sum of the weights of its states,
the probability of landing in a target set is then at most the weight of the set.  A law of the
game form alone (plan L7), which a result that rests on it takes as a hypothesis. -/
def LandingBound [Semiring K] [LE K] (w : X → K) : Prop :=
  ∀ x p, (G.pre x).Charges p → G.wp p.1 p.2 = true →
    ∀ a ∈ G.menuAt p.1 p.2, ∀ x', (G.land p.1 p.2 a).toFinsupp x' ≤ w x'

/-- in the flat case Assumption A says nothing: it holds for the weight 1 on every state -/
theorem landingBound_one [Semiring K] [PartialOrder K] [IsOrderedRing K] (hG : G.WF) :
    G.LandingBound fun _ => 1 := fun x p hp _ a ha x' =>
  Meas.apply_le_one (hG.land_prob x p hp a ha).toFinsupp x'

end EventGameForm

/-! ### The toy model of task 1.8 -/

namespace Toy

/-- the goal labels of the toy model: to end in `win`, to end in `lose` -/
inductive Goal | win | lose
  deriving DecidableEq, Repr

/-- the data for the toy model: one human, one AI player, two reach goals, the flat case.  With
the goal `win` the human plays as in `prof`, with the goal `lose` always `L`. -/
def powerData : PowerData sig Goal St ℚ where
  humans := [Mv.h]
  ai := fun i => decide (i = Mv.r)
  goals := fun _ => [Goal.win, Goal.lose]
  spec :=
    { meaning := fun
        | .win => .reach fun x => decide (x = St.win)
        | .lose => .reach fun x => decide (x = St.lose)
      weight := fun _ => 1 }
  avg := fun _ _ => FinDist.uniformOn [Goal.win, Goal.lose]
  stateWeight := fun _ _ => 1
  pol := fun
    | .win => prof
    | .lose => prof.update Mv.h humanL

theorem powerData_wf : powerData.WF where
  humans_nodup := by decide
  human_player := by
    intro i hi
    obtain rfl : i = Mv.h := by simpa [powerData] using hi
    exact ⟨rfl, rfl⟩
  ai_player := by
    intro i hi
    obtain rfl : i = Mv.r := by simpa [powerData] using hi
    rfl
  goals_nodup := fun _ _ => by simp [powerData]
  weight_nonneg := fun _ _ _ _ => zero_le_one
  avg_prob := fun _ _ _ => FinDist.uniformOn_isProb (by simp)
  avg_goals := by
    intro _ _ _ γ _
    cases γ <;> simp [powerData]
  stateWeight_nonneg := fun _ _ _ => zero_le_one
  pol_legal := by
    intro _ _ γ _
    cases γ
    · exact prof_legal.legalFor _
    · exact humanL_legal.legalFor _

theorem powerData_flat : powerData.Flat where
  weight_one := fun _ _ _ _ => rfl
  avg_uniform := fun _ _ _ => rfl
  stateWeight_one := fun _ _ _ => rfl

theorem powerData_avgReadsInfo : powerData.AvgReadsInfo game := fun _ _ _ _ _ => rfl

/-- Assumption A holds in the toy model for the human's weight (the flat case) -/
theorem game_landingBound : game.LandingBound (powerData.stateWeight Mv.h) :=
  game.landingBound_one game_wf

end Toy

end SafeAgents

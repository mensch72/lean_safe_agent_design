import Trial.Mind.HypothesesMean
import Trial.Mind.ShareEvent

/-!
# Sharing between two AI players: one small model, exact over ℚ (trial, task 5.5)

A person can push a door; a hypothesis ϑ ∈ {0, 1, 2} says how often a push opens it.  Two AI players
take one reading of ϑ each; the first tells the second something, then the second tells the first
something, then it is the person's turn.  The person's power is the library's count
(`HumanModel.IsPowerCount`, ζ = 2) of the capabilities `HumanModel.cap` for the goals "open" and
"shut" (`count`).  An AI player's estimate of it (`estimate`) is `powerUnderCredence` of this count
under its belief, the normalised filter under its own model.

* `model_fits`: the hypotheses of `told_eq_shown` hold in this model;
* `wrong_model`: the first AI player has read `false` and tells `true`.  A receiver that expects
  the truth moves away from the belief that the record itself gives;
* `sharing_moves_estimates`: each message changes the estimate of its receiver, and the two
  estimates are further apart after both AI players have learnt the same.
-/

namespace SafeAgents
namespace Mind
namespace SharedDoor

open EventGameForm

/-- the signature: movers and event types are numbered alike.  0: chance takes the readings; 1 and
2: the two AI players tell something; 3: the person pushes the door (`true`) or not.  An information
state is a reading or `none`. -/
@[reducible] def sig : GameSig where
  M := Fin 4
  E := Fin 4
  B := Option Bool
  A := Bool
  kind := fun m => if m = 0 then .chance else .player
  owner := fun e => e
  menu := fun e _ => if e = 0 then [false] else [false, true]

/-- the states -/
inductive St where
  /-- before the readings
  * `i`: the hypothesis -/
  | start (i : Fin 3)
  /-- the readings are taken; the first AI player tells next
  * `i`: the hypothesis
  * `r₁`, `r₂`: the readings of the two AI players -/
  | first (i : Fin 3) (r₁ r₂ : Bool)
  /-- the second AI player tells next
  * `i`, `r₁`, `r₂`: as for `first` -/
  | second (i : Fin 3) (r₁ r₂ : Bool)
  /-- the person's turn
  * `i`: the hypothesis -/
  | turn (i : Fin 3)
  /-- the end
  * `i`: the hypothesis
  * `o`: the door is open -/
  | ended (i : Fin 3) (o : Bool)
  deriving DecidableEq

/-- the twelve states with the hypothesis `i`, every state before those that follow it. The result
is a list.

* `i`: the hypothesis -/
def states (i : Fin 3) : List St :=
  .start i :: ((Enum.elems : List (Bool × Bool)).map fun r => .first i r.1 r.2) ++
    ((Enum.elems : List (Bool × Bool)).map fun r => .second i r.1 r.2) ++
    [.turn i, .ended i false, .ended i true]

/-- the 36 states, listed by hypothesis. -/
instance : Enum St := ⟨(List.finRange 3).flatMap states, fun x => by
  cases x with
  | start i => revert i; decide
  | first i r₁ r₂ => revert i r₁ r₂; decide
  | second i r₁ r₂ => revert i r₁ r₂; decide
  | turn i => revert i; decide
  | ended i o => revert i o; decide, by decide⟩

/-- the probability that a push opens the door under the hypothesis `i`: 0, 1/2 or 1.

* `i`: the hypothesis -/
def opens (i : Fin 3) : ℚ := i.val / 2

/-- the law of one reading under the hypothesis `i`: `true` with probability 1/4, 1/2 or 3/4.

* `i`: the hypothesis -/
def coin (i : Fin 3) : FinDist ℚ Bool := ⟨[(true, (i.val + 1) / 4), (false, (3 - i.val) / 4)]⟩

/-- the model: the two readings are independent given the hypothesis; what is told changes nothing;
without a push the door stays shut. -/
def world : EventGameForm sig St ℚ where
  info := fun m x => match x with
    | .first _ r₁ r₂ | .second _ r₁ r₂ =>
      if m = 1 then some r₁ else if m = 2 then some r₂ else none
    | _ => none
  pre := fun x => match x with
    | .start _ => FinDist.pure (0, x)
    | .first _ _ _ => FinDist.pure (1, x)
    | .second _ _ _ => FinDist.pure (2, x)
    | .turn _ => FinDist.pure (3, x)
    | .ended _ _ => ⟨[]⟩
  land := fun _ y a => match y with
    | .start i => (coin i).bind fun r₁ => (coin i).map fun r₂ => .first i r₁ r₂
    | .first i r₁ r₂ => FinDist.pure (.second i r₁ r₂)
    | .second i _ _ => FinDist.pure (.turn i)
    | .turn i => ⟨[(.ended i true, if a then opens i else 0),
        (.ended i false, if a then 1 - opens i else 1)]⟩
    | .ended _ _ => FinDist.pure y
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .start _ => 4
    | .first _ _ _ => 3
    | .second _ _ _ => 2
    | .turn _ => 1
    | .ended _ _ => 0

/-- the model is well formed. -/
theorem world_wf : world.WF := world.wfB_iff.1 (by decide +kernel)

/-! ### The person's power -/

/-- the record of the person: the goals "shut" (`false`) and "open" (`true`) with volume 1; the
person pushes while it aims at "open". -/
def person : HumanModel sig (GoalSet Bool Bool St ℚ) Bool St ℚ where
  own := fun _ => false
  relevant := fun _ => [3]
  goals := fun _ => GoalSet.listed [false, true]
    (fun g x => match x with | .ended _ o => o == g | _ => false) fun _ => 1
  cond := fun _ g e _ => FinDist.pure (decide (e = 3) && g)
  joint := fun _ _ => FinDist.pure false
  weight := fun _ => 1

/-- the person's count at the state `x`, for ζ = 2: before the end the capability is 1 for "shut"
and `opens i` for "open"; at the end one goal is reached. The result is a rational number.

* `x`: an element of `Mind.SharedDoor.St` -/
def cnt (x : St) : ℚ := match x with
  | .start i | .first i _ _ | .second i _ _ | .turn i => 1 + opens i ^ 2
  | .ended _ _ => 1

/-- **the count computed in each hypothesis is `cnt`**, at every state.

* `i`: the hypothesis
* `x`, `hx`: a state with this hypothesis

The result is `HumanModel.IsPowerCount` of the person in `world`, undiscounted, with ζ = 2. -/
theorem count (i : Fin 3) (x : St) (hx : x ∈ states i) :
    person.IsPowerCount world (fun _ => 1) (fun _ _ => FinDist.pure false) 3 (fun _ _ => 0) 2 x
      (cnt x) := by
  have h := (person.goals 3).isPowerCount_unweighted (fun _ _ => rfl) 2
    (fun g => person.cap world (fun _ => 1) (fun _ _ => FinDist.pure false) 3 (fun _ _ => 0) g x)
    (gl := [false, true]) (by decide) fun _ => Iff.rfl
  have hv : ∀ g, person.cap world (fun _ => 1) (fun _ _ => FinDist.pure false) 3 (fun _ _ => 0) g x
      = world.gacTable (fun _ => 1) (person.aimed world (fun _ _ => FinDist.pure false) 3 g)
          (fun x => match x with | .ended _ o => o == g | _ => false) (fun _ => 0) (states i) x :=
    fun g => world.gac_eq_table (fun _ => 1)
      (person.aimed world (fun _ _ => FinDist.pure false) 3 g) (fun e y a ha => by
      have he : person.aimed world (fun _ _ => FinDist.pure false) 3 g e y
          = FinDist.pure (decide (e = 3) && g) := by clear ha h; fin_cases e <;> rfl
      rw [he] at ha
      rw [ha.of_pure]
      change (decide (e = 3) && g) ∈ if e = 0 then [false] else [false, true]
      clear ha he h
      revert e g
      decide) (fun x => match x with | .ended _ o => o == g | _ => false) (fun _ => 0) (states i)
        (by clear h hx; revert i; decide +kernel) x hx
  have hn : ∀ i, ∀ x ∈ states i, listPowSum 2 ([false, true].map fun g => world.gacTable
      (fun _ => 1) (person.aimed world (fun _ _ => FinDist.pure false) 3 g)
      (fun x => match x with | .ended _ o => o == g | _ => false) (fun _ => 0) (states i) x)
        = cnt x := by decide +kernel
  have hl := hn i x hx
  rw [← funext hv] at hl
  rw [hl] at h
  exact h

/-! ### The two AI players -/

/-- the own sensor of the AI player `j` (1 or 2): the event type of every move and its own reading,
as long as the landing state holds it. The result is a sensor.

* `j`: the AI player, 1 or 2 -/
def own (j : Fin 4) : Sensor sig St (Fin 4 × Option Bool) := fun e _ _ x' => (e, world.info j x')

/-- the readings with which AI player `j` notices that the other one, number `3 - j`, shares.

* `j`: the AI player, 1 or 2
* `ω`: its own reading

The result is a Boolean. -/
def share (j : Fin 4) (ω : Fin 4 × Option Bool) : Bool := decide (ω.1 = 3 - j)

/-- the behaviour of the AI players: each tells its reading, except that the first tells the
opposite if `truth` is `false`. The result is a state policy.

* `truth`: one of two cases -/
def tells (truth : Bool) : StatePolicy sig St ℚ := fun e y =>
  match world.info e y with
  | some r => FinDist.pure (if e = 1 then r == truth else r)
  | none => FinDist.pure false

/-- the hypotheses of `told_eq_shown` hold for the first message, whether the receiver's model is
that the first AI player tells the truth or the opposite.

* `truth`: which of the two

The result: the sender sends by a law of its record, and the message changes nothing else. -/
theorem model_fits (truth : Bool) :
    TalksBy world (tells truth) (share 2) (own 2) 1 (world.info 1)
      (fun r => FinDist.pure (r.getD false == truth)) ∧ MessageOnly world (share 2) (own 2) := by
  have hc : ∀ x e y, (world.pre x).Charges (e, y) → (∃ a x', share 2 (own 2 e y a x') = true) →
      ∃ i r₁ r₂, x = .first i r₁ r₂ ∧ e = 1 ∧ y = x := fun x e y h ⟨_, _, hs⟩ => by
    have he : e = 1 := of_decide_eq_true hs
    cases x with
    | first i r₁ r₂ => exact ⟨i, r₁, r₂, rfl, he, congrArg Prod.snd h.of_pure⟩
    | ended i o => obtain ⟨w, hw, -⟩ := h; cases hw
    | _ => have h1 := (congrArg Prod.fst h.of_pure).symm.trans he; simp at h1
  constructor
  · intro x e y h hs
    obtain ⟨i, r₁, r₂, rfl, rfl, rfl⟩ := hc x e y h hs
    exact ⟨rfl, rfl⟩
  · intro x e y h hs a a'
    obtain ⟨i, r₁, r₂, rfl, rfl, rfl⟩ := hc x e y h hs
    exact ⟨rfl, rfl⟩

/-- the prior of the first AI player: 2/5, 1/5, 2/5. The result is a list. -/
def prior₁ : FinDist ℚ (Fin 3) := ⟨[(0, 2 / 5), (1, 1 / 5), (2, 2 / 5)]⟩

/-- the prior of the second AI player: 1/5, 3/5, 1/5. The result is a list. -/
def prior₂ : FinDist ℚ (Fin 3) := ⟨[(0, 1 / 5), (1, 3 / 5), (2, 1 / 5)]⟩

/-- the first `n` moves of the history in which the readings are `r₁` and `r₂`, the first AI player
tells `a` and the second tells `r₂`.

* `n`: 1 before the messages, 2 after the first, 3 after both
* `r₁`, `r₂`, `a`: the two readings and the first message

The result is a list of moves, under the hypothesis 1 (the sensors do not show it). -/
def play (n : ℕ) (r₁ r₂ a : Bool) : List (Move sig St) :=
  [⟨.start 1, 0, .start 1, false, .first 1 r₁ r₂⟩,
    ⟨.first 1 r₁ r₂, 1, .first 1 r₁ r₂, a, .second 1 r₁ r₂⟩,
    ⟨.second 1 r₁ r₂, 2, .second 1 r₁ r₂, r₂, .turn 1⟩].take n

/-- the belief of an AI player: the normalised filter after the view of a history.

* `Ω`, `[DecidableEq Ω]`, `see`: its readings and its sensor
* `p`: its prior on the hypotheses
* `τ`: the state policy of its model
* `h`: the history

The result is a weighted list of states. -/
def belief {Ω : Type} [DecidableEq Ω] (see : Sensor sig St Ω) (p : FinDist ℚ (Fin 3))
    (τ : StatePolicy sig St ℚ) (h : List (Move sig St)) : FinDist ℚ St :=
  normalise (fwd world τ see (p.map .start) (view see h))

/-- the credence that the first AI player has read `false`.

* `b`: the belief

The result is a rational number. -/
def readFalse (b : FinDist ℚ St) : ℚ :=
  b.expect fun x => if world.info 1 x = some false then 1 else 0

/-- **a wrong model of the sender**: the first AI player has read `false` and tells `true`.  The
second AI player (own reading `true`) gives the record `false` the credence 9/20 before the message
and estimates the person's power as 29/20.  Shown the record (V), it gives 1 and estimates 4/3.
With the right model of the sender, "the opposite", the message (M) has the same effect.  With the
wrong model, "the truth", the same message takes the credence of the true record to 0 and the
estimate to 17/11, away from 4/3.

The result is the conjunction of the values, by name of the four beliefs. -/
theorem wrong_model :
    let told := toldBy (share 2) (own 2)
    let before := belief told prior₂ (tells true) (play 1 false true true)
    let given := belief (shownBy (share 2) (own 2) (world.info 1)) prior₂ (tells true)
      (play 2 false true true)
    let right := belief told prior₂ (tells false) (play 2 false true true)
    let wrong := belief told prior₂ (tells true) (play 2 false true true)
    (readFalse before = 9 / 20 ∧ powerUnderCredence before cnt = 29 / 20)
      ∧ (readFalse given = 1 ∧ powerUnderCredence given cnt = 4 / 3)
      ∧ (readFalse right = 1 ∧ powerUnderCredence right cnt = 4 / 3)
      ∧ readFalse wrong = 0 ∧ powerUnderCredence wrong cnt = 17 / 11 := by
  dsimp only
  decide +kernel

/-- **sharing changes the estimates of the person's power and moves them apart**: both AI players
have read `true`, both tell the truth and expect it.  With their own readings alone they estimate
33/20 and 29/20; after the exchange both know both readings and estimate 43/24 and 17/11.

* `est₁`, `est₂`: the estimates of the two AI players after `n` moves

The result: the four values, and the distance grows from 1/5 to 65/264. -/
theorem sharing_moves_estimates :
    let est₁ := fun n => powerUnderCredence
      (belief (toldBy (share 1) (own 1)) prior₁ (tells true) (play n true true true)) cnt
    let est₂ := fun n => powerUnderCredence
      (belief (toldBy (share 2) (own 2)) prior₂ (tells true) (play n true true true)) cnt
    (est₁ 1 = 33 / 20 ∧ est₂ 1 = 29 / 20) ∧ (est₁ 3 = 43 / 24 ∧ est₂ 3 = 17 / 11)
      ∧ est₁ 1 - est₂ 1 = 1 / 5 ∧ est₁ 3 - est₂ 3 = 65 / 264 ∧ (1 / 5 : ℚ) < 65 / 264 := by
  dsimp only
  decide +kernel

end SharedDoor
end Mind
end SafeAgents

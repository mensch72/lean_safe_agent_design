import SafeAgents.Analyst.MisspecLaws
import Trial.Analyst.VersionsLawReading

/-!
# A coin that the model tosses before reality does

A person bets on a coin, and a right bet is worth 1.  In reality the coin is tossed after the bet.
In the model it lies there already, and the state of the model says on which side.

* `EarlyCoin.no_map_fits`: no map from the real states, events and actions to those of the model
  fits the draws and the landings and keeps what the ends are worth.  The last condition is needed
  (`EarlyCoin.map_fits_if_ends_forgotten`).
* `EarlyCoin.readsAsLaw`: the reading by laws fits, where the real state before the toss stands for
  “heads” and “tails” with chance 1/2 each, for every person who bets without looking at the coin of
  the model.  So the values agree in the mean (`EarlyCoin.values_agree`).
* `EarlyCoin.best_bets`: the best bet is worth 1 in the model, where the person can look at the
  coin, and 1/2 in reality.  So the agreement of the values under given behaviour does not carry
  over to the best behaviour.
-/

namespace SafeAgents

namespace EarlyCoin

/-- the real states -/
inductive St
  /-- the person bets, the coin is still to be tossed -/
  | bet
  /-- the bet was right -/
  | won
  /-- the bet was wrong -/
  | lost
  deriving DecidableEq

/-- the states of the model -/
inductive StM
  /-- the coin shows heads, the person bets -/
  | heads
  /-- the coin shows tails, the person bets -/
  | tails
  /-- the bet was right -/
  | won
  /-- the bet was wrong -/
  | lost
  deriving DecidableEq

/-- the list of the real states -/
instance : Enum St := ⟨[.bet, .won, .lost], fun x => by cases x <;> decide, by decide⟩

/-- the list of the states of the model -/
instance : Enum StM := ⟨[.heads, .tails, .won, .lost], fun x => by cases x <;> decide, by decide⟩

/-- the real signature: one person who bets on heads (`true`) or tails (`false`) -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := St
  A := Bool
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [true, false]

/-- the signature of the model: the same, but the person is shown the state of the model -/
@[reducible] def sigM : GameSig where
  M := Unit
  E := Unit
  B := StM
  A := Bool
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [true, false]

/-- reality: after the bet the coin is tossed, and either bet is right with chance 1/2 -/
def real : EventGameForm sig St ℚ where
  info := fun _ x => x
  pre := fun
    | .bet => ⟨[(((), .bet), 1)]⟩
    | _ => ⟨[]⟩
  land := fun _ y _ => match y with
    | .bet => ⟨[(.won, 1 / 2), (.lost, 1 / 2)]⟩
    | _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun x => if x = .bet then 1 else 0

/-- the model: the coin lies there already, and the bet is right if it names its side -/
def model : EventGameForm sigM StM ℚ where
  info := fun _ x => x
  pre := fun
    | .heads => ⟨[(((), .heads), 1)]⟩
    | .tails => ⟨[(((), .tails), 1)]⟩
    | _ => ⟨[]⟩
  land := fun _ y a => match y with
    | .heads => ⟨[(if a then .won else .lost, 1)]⟩
    | .tails => ⟨[(if a then .lost else .won, 1)]⟩
    | _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun x => if x = .heads ∨ x = .tails then 1 else 0

/-- what the real ends are worth: 1 for a right bet -/
def prize : St → ℚ := fun x => if x = .won then 1 else 0

/-- what the ends of the model are worth: 1 for a right bet -/
def prizeM : StM → ℚ := fun x => if x = .won then 1 else 0

/-- **the reading**: before the toss the real state stands for heads and tails, each with chance
1/2; the ends stand for themselves -/
noncomputable def reading : St → Meas ℚ StM := fun
  | .bet => Finsupp.single .heads (1 / 2) + Finsupp.single .tails (1 / 2)
  | .won => Meas.pure .won
  | .lost => Meas.pure .lost

/-- the form of reality is well formed -/
theorem real_wf : real.WF := by decide +kernel

/-- the model is well formed -/
theorem model_wf : model.WF := by decide +kernel

/-- **No map fits.**  A map of real states, events and actions to those of the model that agrees
with the draws and the landings, and that keeps what the ends are worth, does not exist: in the
model the result follows from the state and the bet, in reality it does not.

The result is the negation of the existence of such a map. -/
theorem no_map_fits : ¬ ∃ φ : InterpMap sig sigM St StM,
    φ.CommutesOpen real model ∧ ∀ x, prizeM (φ.st x) = prize x := by
  rintro ⟨φ, h, hp⟩
  have hwon : φ.st .won = .won := by
    have := hp .won
    by_contra hne
    simp [prizeM, prize, hne] at this
  have hlost : φ.st .lost ≠ .won := by
    intro he
    have := hp .lost
    simp [prizeM, prize, he] at this
  have hl := h.land () .bet true
  have h1 : (model.land (φ.E ()) (φ.st .bet) (φ.A true)).toFinsupp .won = 1 / 2 := by
    rw [hl, Meas.map_eq_bind, Meas.bind_apply, FinDist.expect_toFinsupp]
    simp [real, FinDist.expect, Meas.pure, hwon, Finsupp.single_apply, hlost]
  generalize φ.A true = a at h1
  cases hb : φ.st .bet <;> rw [hb] at h1 <;> cases a <;>
    norm_num [model, FinDist.toFinsupp, FinDist.expect, Finsupp.single_apply] at h1

/-- The condition on what the ends are worth is needed: a map that forgets whether the bet was right
fits the draws and the landings.

The result is the existence of a map with `InterpMap.CommutesOpen`. -/
theorem map_fits_if_ends_forgotten :
    ∃ φ : InterpMap sig sigM St StM, φ.CommutesOpen real model := by
  refine ⟨⟨fun x => if x = .bet then .heads else .lost, id, fun _ => false⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← FinDist.toFinsupp_map]
    cases x <;> rfl
  · intro e y a
    rw [← FinDist.toFinsupp_map]
    cases y
    · ext z
      cases z <;> norm_num [model, real, FinDist.toFinsupp, FinDist.map, FinDist.expect,
        Finsupp.single_apply]
    · rfl
    · rfl
  · intro x
    cases x <;> rfl
  · intro _ _
    rfl
  · intro _
    rfl

/-- the behaviour in reality: a bet drawn from a given law.

* `q`: the law of the bet

The result is a state policy. -/
def betReal (q : FinDist ℚ Bool) : StatePolicy sig St ℚ := fun _ _ => q

/-- the same behaviour in the model: the bet is drawn from the same law whatever the coin shows.

* `q`: the law of the bet

The result is a state policy of the model. -/
def betModel (q : FinDist ℚ Bool) : StatePolicy sigM StM ℚ := fun _ _ => q

/-- The mean of a function under the reading of the state before the toss.

* `f`: a function of the states of the model

The result is the equation of the mean with half of `f` at heads plus half of `f` at tails. -/
theorem expect_reading_bet (f : StM → ℚ) :
    Meas.expect (reading .bet) f = 1 / 2 * f .heads + 1 / 2 * f .tails := by
  rw [reading, Meas.expect_add]
  simp [Meas.expect, Finsupp.sum_single_index]

/-- A mean of a constant under a law of mass 1.

* `q`: the law
* `hq`: the hypothesis that its mass is 1
* `c`: the constant

The result is the equation of the mean with `c`. -/
theorem expect_const_bet (q : FinDist ℚ Bool) (hq : q.mass = 1) (c : ℚ) :
    (q.expect fun _ => c) = c := by
  have h : (q.expect fun _ => c) = q.mass * c := by
    simp only [FinDist.expect, FinDist.mass, List.sum_map_mul_right, smul_eq_mul]
  rw [h, hq, one_mul]

/-- **The reading by laws fits**, if the person bets without looking at the coin of the model: the
real state before the toss stands for heads or tails, each with chance 1/2, and the bet carries this
law to the laws of the ends.

* `q`: the law of the bet
* `hq`: the hypothesis that its mass is 1

The result is `ReadsAsLaw` for weights and factors 1, no payments on the way and the prizes at the
ends. -/
theorem readsAsLaw (q : FinDist ℚ Bool) (hq : q.mass = 1) :
    ReadsAsLaw reading real (betReal q) (fun _ => 1) (fun _ => (0 : ℚ)) (fun _ => 1) prize
      model (betModel q) (fun _ => 1) (fun _ => (0 : ℚ)) (fun _ => 1) prizeM where
  pay x := by
    have hr : ∀ x, real.linConst (betReal q) (fun _ => (1 : ℚ) • (0 : ℚ)) prize x
        = if real.isTerminal x then prize x else 0 := fun x => by
      simp [EventGameForm.linConst, FinDist.expect]
    have hm : model.linConst (betModel q) (fun _ => (1 : ℚ) • (0 : ℚ)) prizeM
        = fun x => if model.isTerminal x then prizeM x else 0 := funext fun x => by
      simp [EventGameForm.linConst, FinDist.expect]
    rw [hr, hm]
    cases x
    · rw [expect_reading_bet]
      simp [EventGameForm.isTerminal, real, model]
    · simp [reading, Meas.expect_pure, EventGameForm.isTerminal, real, model, prize, prizeM]
    · simp [reading, Meas.expect_pure, EventGameForm.isTerminal, real, model, prize, prizeM]
  carry x := by
    refine Meas.eq_of_forall_expect fun f => ?_
    rw [Meas.expect_bind, Meas.expect_bind, EventGameForm.expect_linKernel_toKern]
    simp only [EventGameForm.expect_linKernel_toKern]
    cases x
    · rw [expect_reading_bet]
      have h : (q.expect fun a => f (if a then StM.won else .lost))
          + (q.expect fun a => f (if a then StM.lost else .won)) = f .won + f .lost := by
        rw [← FinDist.expect_add_fun, ← expect_const_bet q hq (f .won + f .lost)]
        refine FinDist.expect_congr _ _ _ fun a _ _ => ?_
        cases a.1 <;> simp [add_comm]
      have h2 := expect_const_bet q hq (1 / 2 * f .won + 1 / 2 * f .lost)
      simp only [FinDist.expect, one_div, smul_eq_mul] at h h2
      simp [FinDist.expect, real, model, betReal, betModel, reading, Meas.expect_pure, h2]
      linarith
    · simp [reading, Meas.expect_pure, real, model, FinDist.expect]
    · simp [reading, Meas.expect_pure, real, model, FinDist.expect]

/-! ### The values, and the best bets -/

/-- The mean under a law that lists one outcome with the weight 1.

* `α`: the outcomes
* `a`: the outcome
* `f`: the function

The result is the equation of the mean with `f a`. -/
theorem expect_listed {α : Type} (a : α) (f : α → ℚ) :
    (⟨[(a, 1)]⟩ : FinDist ℚ α).expect f = f a := by
  simp [FinDist.expect]

/-- the value in reality of what the person does.

* `σ`: what the person does -/
noncomputable def realValue (σ : StatePolicy sig St ℚ) : St → ℚ :=
  real.linValue (fun _ => 1) σ (fun _ => (0 : ℚ)) (fun _ => 1) prize

/-- the value in the model of what the person does.

* `σ`: what the person does -/
noncomputable def modelValue (σ : StatePolicy sigM StM ℚ) : StM → ℚ :=
  model.linValue (fun _ => 1) σ (fun _ => (0 : ℚ)) (fun _ => 1) prizeM

/-- Every policy chooses from the real menus, since both bets are always there.

* `σ`: the policy

The result is `σ.OnMenu real`. -/
theorem real_onMenu (σ : StatePolicy sig St ℚ) : σ.OnMenu real := fun _ _ a _ => by
  change a ∈ [true, false]
  cases a <;> decide

/-- Every policy chooses from the menus of the model, since both bets are always there.

* `σ`: the policy

The result is `σ.OnMenu model`. -/
theorem model_onMenu (σ : StatePolicy sigM StM ℚ) : σ.OnMenu model := fun _ _ a _ => by
  change a ∈ [true, false]
  cases a <;> decide

/-- **In reality every bet is worth 1/2**, also one that draws lots.

* `σ`: what the person does
* `hσ`: the hypothesis that the weights of the bets sum to 1 before the toss

The result is `realValue σ .bet = 1 / 2`. -/
theorem real_value (σ : StatePolicy sig St ℚ) (hσ : (σ () .bet).mass = 1) :
    realValue σ .bet = 1 / 2 := by
  have step := real.linValue_ends_eq real_wf.rank_lt σ (real_onMenu σ) prize
  have hw : realValue σ .won = 1 := by
    refine (step .won).trans ?_
    simp [EventGameForm.isTerminal, real, FinDist.expect, prize]
  have hl : realValue σ .lost = 0 := by
    refine (step .lost).trans ?_
    simp [EventGameForm.isTerminal, real, FinDist.expect, prize]
  refine (step .bet).trans ?_
  have h : ((real.land () .bet true).expect fun x' => realValue σ x') = 1 / 2 := by
    simp [real, FinDist.expect, hw, hl]
  have h2 := expect_const_bet (σ () .bet) hσ (1 / 2)
  rw [← h] at h2
  have ht : real.isTerminal .bet = false := rfl
  rw [ht, ite_eq_right Bool.false_ne_true, zero_add]
  exact (expect_listed ((), St.bet) _).trans (h2.trans h)

/-- **In the model the coin can be read**: the value on heads is the weight of the bet on heads, and
the value on tails is the weight of the bet on tails.

* `σ`: what the person does

The result is the pair of the two equations. -/
theorem model_value (σ : StatePolicy sigM StM ℚ) :
    modelValue σ .heads = ((σ () .heads).expect fun a => if a then (1 : ℚ) else 0) ∧
      modelValue σ .tails = ((σ () .tails).expect fun a => if a then (0 : ℚ) else 1) := by
  have step := model.linValue_ends_eq model_wf.rank_lt σ (model_onMenu σ) prizeM
  have hw : modelValue σ .won = 1 := by
    refine (step .won).trans ?_
    simp [EventGameForm.isTerminal, model, FinDist.expect, prizeM]
  have hl : modelValue σ .lost = 0 := by
    refine (step .lost).trans ?_
    simp [EventGameForm.isTerminal, model, FinDist.expect, prizeM]
  constructor
  · refine (step .heads).trans ?_
    have h : ∀ a, ((model.land () .heads a).expect fun x' => modelValue σ x')
        = if a then (1 : ℚ) else 0 := fun a => by
      cases a <;> simp [model, FinDist.expect, hw, hl]
    have ht : model.isTerminal .heads = false := rfl
    rw [ht, ite_eq_right Bool.false_ne_true, zero_add]
    exact (expect_listed ((), StM.heads) _).trans (congrArg _ (funext h))
  · refine (step .tails).trans ?_
    have h : ∀ a, ((model.land () .tails a).expect fun x' => modelValue σ x')
        = if a then (0 : ℚ) else 1 := fun a => by
      cases a <;> simp [model, FinDist.expect, hw, hl]
    have ht : model.isTerminal .tails = false := rfl
    rw [ht, ite_eq_right Bool.false_ne_true, zero_add]
    exact (expect_listed ((), StM.tails) _).trans (congrArg _ (funext h))

/-- **The values agree in the mean** for a person who bets without looking at the coin of the model:
the real value before the toss is half the model's value on heads plus half its value on tails.

* `q`: the law of the bet
* `hq`: the hypothesis that its mass is 1

The result is the equation of the values. -/
theorem values_agree (q : FinDist ℚ Bool) (hq : q.mass = 1) :
    realValue (betReal q) .bet
      = 1 / 2 * modelValue (betModel q) .heads + 1 / 2 * modelValue (betModel q) .tails :=
  ((readsAsLaw q hq).linValue_eq real_wf.rank_lt model_wf.rank_lt (real_onMenu _) (model_onMenu _)
    .bet).trans (expect_reading_bet _)

/-- the bet of a person who looks at the coin of the model: on the side that it shows -/
def look : StatePolicy sigM StM ℚ := fun _ y => FinDist.pure (y ≠ .tails)

/-- **The best bet is worth 1 in the model and 1/2 in reality.**

The result has three parts:
* the person who looks at the coin has the value 1 in the model, in the mean over the states that
  the real state before the toss stands for;
* no policy of probabilities has more there, on heads or on tails;
* in reality every policy of probabilities has the value 1/2 before the toss. -/
theorem best_bets :
    Meas.expect (reading .bet) (modelValue look) = 1 ∧
      (∀ σ : StatePolicy sigM StM ℚ, (∀ y, (σ () y).IsProb) →
        modelValue σ .heads ≤ 1 ∧ modelValue σ .tails ≤ 1) ∧
      ∀ σ : StatePolicy sig St ℚ, (∀ y, (σ () y).IsProb) → realValue σ .bet = 1 / 2 := by
  refine ⟨?_, fun σ hσ => ?_, fun σ hσ => real_value σ (hσ .bet).2⟩
  · obtain ⟨h1, h2⟩ := model_value look
    rw [expect_reading_bet, h1, h2]
    norm_num [look, FinDist.expect_pure]
  · obtain ⟨h1, h2⟩ := model_value σ
    rw [h1, h2]
    constructor
    · refine (FinDist.expect_mono_charges (g := fun _ => (1 : ℚ)) (hσ .heads).1 fun a _ => ?_).trans
        (expect_const_bet _ (hσ .heads).2 1).le
      cases a <;> norm_num
    · refine (FinDist.expect_mono_charges (g := fun _ => (1 : ℚ)) (hσ .tails).1 fun a _ => ?_).trans
        (expect_const_bet _ (hσ .tails).2 1).le
      cases a <;> norm_num

end EarlyCoin

end SafeAgents

import Trial.Rules.FleetWorlds

/-!
# One inequality with all terms

What does the promise for a fleet rest on, and what does each part cost if it fails? This file puts
together what the files on fleets prove one by one. Each robot has a checker
(`Trial/Rules/FleetChecker.lean`). Accounts change hands and tables are replaced
(`Trial/Rules/FleetTransfers.lean`). Whatever else may go wrong is a number, and somebody has to
keep this number small.

**The inequality** (`WholeFleet.Delivered.harm_le`). After `n` turns the mean of what is counted for
a limit, for example the chance of a harm, is at most the sum of

* *the plan*: the number in the table at the start, that is, the chance of the harm if all robots
  keep to the plan;
* *the allowances*: all that is in the accounts or on its way at the start, and the mean of all
  that is granted later (`gifts`);
* *new tables*: the mean sum of the jumps when a table is replaced by another one (`jumps`);
* *wrong tables*: `n δ`, where `δ` is how much the mean of the table can be higher than the model
  says. This includes what the robots know and the table does not;
* *others*: `n σ`, where `σ` is how much those who have no checkers can raise this mean in a turn;
* *slips*: `n N ε b`, where `N` is the number of robots, `ε` the chance that a checker lets an
  action pass unchecked, and `b` the greatest price of a single action;
* *causes*: the chance that something has come about after which nothing is promised (`chance`): the
  true model has been struck off the list, a key has been stolen, or an error that all robots share
  shows itself.

If nothing is granted later and each new table is right on average, two of these terms are not
needed (`WholeFleet.Delivered.harm_le_of_fair`).

**Each number comes from somewhere.** That the table rises by at most the prices is what the test
program finds out (`Prices.Tested.mean_le`). If a model misplaces at most the chance `δ`, and the
numbers in the table are at most `D`, the third kind of error is at most `δ D`
(`expect_le_of_misplaced`). If a cause comes about with at most the chance `q` in each turn, then in
`n` turns with at most the chance `n q` (`WholeFleet.Delivered.chance_le`).

**How likely is it that the true model is struck off?** Evidence against a model is a number that on
average does not rise if the model is true, for example the product of the likelihood ratios so far.
Let it start at 1, and let the model be struck off only when this number reaches `1/α`. Then a true
model is ever struck off with at most the chance `α`, however often one looks and for any number of
turns (`WholeFleet.Delivered.chance_le_of_evidence`; this is Ville's inequality for whole plays). If
several robots report such numbers, and `f` of `N` may say anything, strike the model off only when
`f + r` reports have reached `g`. Then the chance is at most `(N − f)/(r g)`, also if the reports
hang together (`WholeFleet.Delivered.chance_le_of_reports`).

**No term is too large** (`AllAtOnce.attained`). In an example with one robot and one turn, both
sides are equal if the accounts are empty, and also if they are not empty and there are no slips.

*What this does not say.* The theorem tells how much each part costs if it fails, not whether it has
failed. Nobody may notice that a cause has come about.
-/

namespace SafeAgents

open Finset

namespace Fleet

variable {Ω S Rb Act J : Type} {F : Fleet Ω S Rb Act J}

/-- The mean sum of two changes is the sum of their mean sums.

* `Ω`, `S`, `Rb`, `Act`, `J`: what the black box remembers together with what is hidden, the
  situations, the robots, the actions of one robot, the limits (implicit)
* `F`: the fleet (implicit)
* `c`, `c'`: the changes in a turn
* `n`, `ω`, `s`: the number of turns, the memory and the situation at the start

The result is an equation. -/
theorem meanSum_add (c c' : Ω → S → Ω × (Rb → Act) → Ω × S → ℝ) : ∀ n ω s,
    F.meanSum (fun ω s y z => c ω s y z + c' ω s y z) n ω s =
      F.meanSum c n ω s + F.meanSum c' n ω s
  | 0, _, _ => by simp [meanSum]
  | n + 1, ω, s => by
    have h : F.meanSum (fun ω s y z => c ω s y z + c' ω s y z) (n + 1) ω s =
        F.turn ω s fun y z => (c ω s y z + F.meanSum c n z.1 z.2) +
          (c' ω s y z + F.meanSum c' n z.1 z.2) := by
      show F.turn ω s _ = _
      congr 1
      funext y z
      rw [meanSum_add c c' n]
      ring
    rw [h, turn_add]
    rfl

/-- The mean of a finite sum over a turn.

* `Ω`, `S`, `Rb`, `Act`, `J`, `F`: as in `meanSum_add` (implicit)
* `X`: the names of the numbers (implicit)
* `ω`, `s`: the memory and the situation before the turn
* `t`, `g`: which numbers are added, and the numbers

The result is an equation. -/
theorem turn_sum {X : Type} (ω : Ω) (s : S) (t : Finset X)
    (g : X → Ω × (Rb → Act) → Ω × S → ℝ) :
    F.turn ω s (fun y z => ∑ i ∈ t, g i y z) = ∑ i ∈ t, F.turn ω s (g i) := by
  simp only [turn, expect_sum]

/-- The mean sum of the same change in each turn.

* `Ω`, `S`, `Rb`, `Act`, `J`, `F`: as in `meanSum_add` (implicit)
* `hF`: the chances of the fleet are probabilities
* `b`: the change
* `n`, `ω`, `s`: the number of turns, the memory and the situation at the start

The result is an equation. -/
theorem HasLaws.meanSum_const (hF : F.HasLaws) (b : ℝ) : ∀ n ω s,
    F.meanSum (fun _ _ _ _ => b) n ω s = n * b
  | 0, _, _ => by simp [meanSum]
  | n + 1, ω, s => by
    have h : F.meanSum (fun _ _ _ _ => b) (n + 1) ω s =
        F.turn ω s fun _ _ => (0 : ℝ) + (b + n * b) := by
      show F.turn ω s _ = _
      congr 1
      funext y z
      rw [hF.meanSum_const b n]
      ring
    rw [h, hF.turn_add_const]
    simp [turn, Meas.expect]
    ring

/-- The chances of the whole play are probabilities.

* `Ω`, `S`, `Rb`, `Act`, `J`, `F`, `hF`: as in `HasLaws.meanSum_const`
* `n`, `ω`, `s`: the number of turns, the memory and the situation at the start

The result is a proposition. -/
theorem HasLaws.play_isProb (hF : F.HasLaws) : ∀ n ω s, Meas.IsProb (F.play n ω s)
  | 0, _, _ => Meas.isProb_pure _
  | n + 1, ω, s => (hF.acts ω s).bind fun y hy => (hF.world ω s y hy).bind fun z _ =>
      hF.play_isProb n z.1 z.2

end Fleet

/-! ### Where the numbers come from -/

/-- **What the test program finds out**, for a law that is a mixture of the candidates: the mean of
the table is at most the number in the table plus the prices.

* `S`, `Rb`, `Act`, `J`: the situations, the robots, the actions of one robot, the limits (implicit)
* `[Fintype Rb]`: finitely many robots
* `P`, `cand`, `e`, `f`, `hP`: the plan and the prices, the candidates, what is counted, the tables;
  they have passed the test (all but `hP` implicit)
* `s`, `a`, `ha`: a situation and a joint action that the checkers can let pass (`s`, `a` implicit)
* `μ`, `hμ`: a law that is a mixture of the candidates (`μ` implicit)
* `j`: the limit

The result is an inequality. -/
theorem Prices.Tested.mean_le {S Rb Act J : Type} [Fintype Rb] {P : Prices S Rb Act J}
    {cand : S → (Rb → Act) → List (FinDist ℚ S)} {e f : J → S → ℚ} (hP : P.Tested cand e f) {s : S}
    {a : Rb → Act} (ha : P.Allowed s a) {μ : Meas ℝ S} (hμ : MixOf (cand s a) μ) (j : J) :
    Meas.expect μ (fun z => (f j z : ℝ)) ≤ f j s + ∑ i, (P.price j s i (a i) : ℝ) := by
  have h1 := hμ.expect_le fun c hc => hP.step s a ha c hc j
  exact_mod_cast h1

/-- **From misplaced chance to the error of a table.** If a law misplaces at most the chance `δ`,
the mean of a number between 0 and `D` is off by at most `δ D`.

* `S`: the situations (implicit)
* `μ`, `μ'`: the law that is right, and the one of the model (implicit)
* `δ`, `h`: the chance that is misplaced: a number between 0 and 1 is on average at most `δ` higher
  than the model says (`δ` implicit)
* `D`, `hD`: the greatest number; it is not negative (`D` implicit)
* `f`, `hf`: the number; it lies between 0 and `D` (`f` implicit)

The result is an inequality. -/
theorem expect_le_of_misplaced {S : Type} {μ μ' : Meas ℝ S} {δ D : ℝ}
    (h : ∀ g : S → ℝ, (∀ s, 0 ≤ g s ∧ g s ≤ 1) → Meas.expect μ g ≤ Meas.expect μ' g + δ)
    (hD : 0 ≤ D) {f : S → ℝ} (hf : ∀ s, 0 ≤ f s ∧ f s ≤ D) :
    Meas.expect μ f ≤ Meas.expect μ' f + δ * D := by
  obtain rfl | hD := hD.eq_or_lt
  · have h0 : f = fun _ => 0 := funext fun s => le_antisymm (hf s).2 (hf s).1
    simp [h0, Meas.expect]
  · have h1 := h (fun s => D⁻¹ * f s) fun s => ⟨mul_nonneg (inv_nonneg.2 hD.le) (hf s).1, by
      rw [inv_mul_le_iff₀ hD, mul_one]
      exact (hf s).2⟩
    rw [← Fleet.mul_expect, ← Fleet.mul_expect, inv_mul_le_iff₀ hD, mul_add, ← mul_assoc,
      mul_inv_cancel₀ hD.ne', one_mul] at h1
    linarith

/-! ### A fleet and all that can go wrong -/

/-- **What happens in a turn before the world answers.** All of this is chosen by the black box and
by chance.

* `Ω`, `Rb`, `Act`, `J`: what the black box remembers together with what is hidden, the robots, the
  actions of one robot, the limits -/
structure WholeFleet.Turn (Ω Rb Act J : Type) where
  /-- what is remembered from now on -/
  mem : Ω
  /-- what is added to each account -/
  gift : Rb → J → ℚ
  /-- what each robot wants to do -/
  wish : Rb → Act
  /-- whose checker lets each action pass that it knows, without looking at the accounts -/
  fails : Rb → Bool
  /-- what is sent from one account to another, arrives or is lost, after the actions are paid -/
  steps : List (Books.Step Rb J)

/-- **A fleet and all that can go wrong.** What is in `Ω` may be anything that has happened or is
hidden, for example which of the candidate models is right and what the robots know about people.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: what the black box remembers together with what is
  hidden, the versions of the tables, the situations, the robots, the actions of one robot, the
  limits, and the causes that take all promises away -/
structure WholeFleet (Ω V S Rb Act J Cause : Type) where
  /-- the plan and the prices, for each version -/
  prices : V → Prices S Rb Act J
  /-- the version that is in use -/
  version : Ω → V
  /-- the table of each limit, for each version -/
  table : J → V → S → ℝ
  /-- what is counted for each limit, for example 1 if the harm has happened and else 0 -/
  count : J → S → ℝ
  /-- the greatest number that can be counted for each limit -/
  top : J → ℝ
  /-- the black box: what happens in a turn before the world answers -/
  propose : Ω → Books Rb J → S → Meas ℝ (WholeFleet.Turn Ω Rb Act J)
  /-- what really follows -/
  world : Ω → S → (Rb → Act) → Meas ℝ (Ω × S)
  /-- what follows by the model for which the table was tested -/
  model : Ω → S → (Rb → Act) → Meas ℝ S
  /-- what would follow if those who have no checkers did only what the model expects -/
  alone : Ω → S → (Rb → Act) → Meas ℝ S
  /-- which of the causes have come about -/
  cause : Cause → Ω → Prop
  /-- how much the mean of each table can be higher than the model says -/
  δ : J → ℝ
  /-- how much those who have no checkers can raise the mean of each table in one turn -/
  σ : J → ℝ
  /-- the greatest price of a single action, for each limit -/
  b : J → ℝ
  /-- the chance of a slip -/
  ε : ℝ

namespace WholeFleet

variable {Ω V S Rb Act J Cause : Type} (W : WholeFleet Ω V S Rb Act J Cause)

/-- None of the causes has come about.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `W`: the fleet
* `ω`: what is remembered and what is hidden

The result is a proposition. -/
def Fit (ω : Ω) : Prop := ∀ c, ¬ W.cause c ω

/-- The plan and the prices that are in use.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `W`, `ω`: as in `Fit`

The result is a plan with prices. -/
abbrev now (ω : Ω) : Prices S Rb Act J := W.prices (W.version ω)

section Books

variable [Fintype J]

/-- **What one robot does, and what is in its accounts then.** If its checker slips, the robot does
what it wants and pays nothing, as long as the checker knows the action. Otherwise the checker
decides.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[Fintype J]`: finitely many limits
* `W`, `ω`: as in `Fit`
* `B`: the accounts before the turn
* `s`: the situation
* `t`: what happens in the turn before the world answers
* `i`: the robot

The result is an action and the new accounts of the robot. -/
def passes (ω : Ω) (B : Books Rb J) (s : S) (t : Turn Ω Rb Act J) (i : Rb) : Act × (J → ℚ) :=
  if t.fails i = true ∧ (W.now ω).known s i (t.wish i) = true then
    (t.wish i, fun j => B.held i j + t.gift i j)
  else (W.now ω).check s i (fun j => B.held i j + t.gift i j) (t.wish i)

variable [DecidableEq Rb]

/-- The accounts after the turn: first the actions are paid, then the accounts change hands.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[Fintype J]`, `[DecidableEq Rb]`: finitely many limits; equality of robots is decided
* `W`, `ω`, `B`, `s`, `t`: as in `passes`

The result are the accounts of all robots and what is on its way. -/
def after (ω : Ω) (B : Books Rb J) (s : S) (t : Turn Ω Rb Act J) : Books Rb J :=
  (⟨fun i => (W.passes ω B s t i).2, B.sent⟩ : Books Rb J).run t.steps

/-- **The play of the whole fleet.**

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[Fintype J]`, `[DecidableEq Rb]`: as in `after`
* `W`: the fleet

The result is a fleet in the sense of `Fleet`, whose memory includes the accounts. -/
noncomputable def fleet : Fleet (Ω × Books Rb J) S Rb Act J where
  acc ω := ω.2.held
  acts ω s := Meas.map (fun t => ((t.mem, W.after ω.1 ω.2 s t),
    fun i => (W.passes ω.1 ω.2 s t i).1)) (W.propose ω.1 ω.2 s)
  world ω s a := Meas.map (fun z => ((z.1, ω.2), z.2)) (W.world ω.1 s a)

end Books

open Classical in
/-- **What has to be delivered.** Each part is the work of somebody: of those who build the
checkers, who make the models, who keep the accounts, who watch over the others.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `W`: the fleet
* `[Fintype Rb]`: finitely many robots

The result is a statement with many parts. -/
structure Delivered [Fintype Rb] : Prop where
  /-- the chances of the black box are probabilities -/
  propose_isProb : ∀ ω B s, Meas.IsProb (W.propose ω B s)
  /-- the chances of the world are probabilities -/
  world_isProb : ∀ ω s a, Meas.IsProb (W.world ω s a)
  /-- no error is negative -/
  δ_nonneg : ∀ j, 0 ≤ W.δ j
  /-- what others can do is not negative -/
  σ_nonneg : ∀ j, 0 ≤ W.σ j
  /-- the greatest price is not negative -/
  b_nonneg : ∀ j, 0 ≤ W.b j
  /-- the chance of a slip is not negative -/
  ε_nonneg : 0 ≤ W.ε
  /-- the plan is free, so each robot can always fall back on it -/
  plan_free : ∀ x j s i, (W.prices x).price j s i ((W.prices x).plan s i) ≤ 0
  /-- what is counted is not negative -/
  count_nonneg : ∀ j s, 0 ≤ W.count j s
  /-- what is counted is at most the greatest number -/
  count_le_top : ∀ j s, W.count j s ≤ W.top j
  /-- each table is at least what is counted -/
  count_le_table : ∀ j x s, W.count j s ≤ W.table j x s
  /-- the table that is in use has been tested: by the model, a joint action raises its mean by at
  most the prices -/
  tested : ∀ ω, W.Fit ω → ∀ j s a, (W.now ω).Allowed s a →
    Meas.expect (W.model ω s a) (W.table j (W.version ω)) ≤
      W.table j (W.version ω) s + ∑ i, ((W.now ω).price j s i (a i) : ℝ)
  /-- the model is right up to `δ`, whatever the black box knows -/
  near : ∀ ω, W.Fit ω → ∀ j s a, (W.now ω).Allowed s a →
    Meas.expect (W.alone ω s a) (W.table j (W.version ω)) ≤
      Meas.expect (W.model ω s a) (W.table j (W.version ω)) + W.δ j
  /-- those who have no checkers raise the mean by at most `σ`. Where a cause comes about in this
  turn, nothing is asked -/
  beside : ∀ ω, W.Fit ω → ∀ j s a, (W.now ω).Allowed s a →
    Meas.expect (W.world ω s a) (fun z => if W.Fit z.1 then W.table j (W.version ω) z.2 else 0) ≤
      Meas.expect (W.alone ω s a) (W.table j (W.version ω)) + W.σ j
  /-- a checker slips with at most the chance `ε`, as long as no cause has come about -/
  slips : ∀ ω B s i, Meas.expect (W.propose ω B s)
    (fun t => if t.fails i = true ∧ W.Fit t.mem then 1 else 0) ≤ W.ε
  /-- the price of a single action that a checker knows is at most `b` -/
  reach : ∀ x j s i y, (W.prices x).known s i y = true → ((W.prices x).price j s i y : ℝ) ≤ W.b j
  /-- nothing is taken away from an account other than by paying or sending -/
  gift_nonneg : ∀ ω B s, ∀ t ∈ (W.propose ω B s).support, ∀ i j, 0 ≤ t.gift i j
  /-- the black box cannot replace the table, as long as no cause has come about -/
  keeps : ∀ ω B s, ∀ t ∈ (W.propose ω B s).support, W.Fit t.mem → W.version t.mem = W.version ω
  /-- a cause that has come about is not taken back by the black box -/
  stays_propose : ∀ c ω B s, ∀ t ∈ (W.propose ω B s).support, W.cause c ω → W.cause c t.mem
  /-- a cause that has come about is not taken back by the world -/
  stays_world : ∀ c ω s a, ∀ z ∈ (W.world ω s a).support, W.cause c ω → W.cause c z.1

variable {W}

/-! ### One turn -/

section Turn

variable [Fintype J] [Fintype Rb]

/-- **What one robot does is allowed, and it is paid, or the checker has slipped.**

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[Fintype J]`, `[Fintype Rb]`: finitely many limits and robots
* `W`, `hW`: the fleet; all that is asked for is delivered (`W` implicit)
* `ω`, `B`, `s`, `t`: as in `passes` (implicit)
* `h`: no account is negative after the gifts
* `i`: the robot

The result says that the checker knows the action or it is the plan, that no account of the robot is
negative, and that the price and the new account are at most the old account, the gift and, after a
slip, `b`. -/
theorem passes_right (hW : W.Delivered) {ω : Ω} {B : Books Rb J} {s : S} {t : Turn Ω Rb Act J}
    (h : ∀ i j, 0 ≤ B.held i j + t.gift i j) (i : Rb) :
    ((W.now ω).known s i (W.passes ω B s t i).1 = true ∨
      (W.passes ω B s t i).1 = (W.now ω).plan s i) ∧ ∀ j, 0 ≤ (W.passes ω B s t i).2 j ∧
      ((W.now ω).price j s i (W.passes ω B s t i).1 : ℝ) + (W.passes ω B s t i).2 j ≤
        B.held i j + t.gift i j + if t.fails i = true then W.b j else 0 := by
  by_cases h1 : t.fails i = true ∧ (W.now ω).known s i (t.wish i) = true
  · rw [passes, ite_eq_left h1]
    refine ⟨Or.inl h1.2, fun j => ⟨h i j, ?_⟩⟩
    have h2 := hW.reach (W.version ω) j s i (t.wish i) h1.2
    simp only [h1.1, ite_true]
    push_cast
    linarith
  · rw [passes, ite_eq_right h1]
    have h2 := Prices.check_right (hW.plan_free (W.version ω)) s i (h i) (t.wish i)
    refine ⟨h2.known, fun j => ⟨h2.nonneg j, ?_⟩⟩
    have h3 : (((W.now ω).price j s i ((W.now ω).check s i (fun j => B.held i j + t.gift i j)
        (t.wish i)).1 + ((W.now ω).check s i (fun j => B.held i j + t.gift i j) (t.wish i)).2 j : ℚ)
          : ℝ) ≤ ((B.held i j + t.gift i j : ℚ) : ℝ) := by exact_mod_cast h2.pays j
    push_cast at h3
    have h4 : 0 ≤ if t.fails i = true then W.b j else 0 := by
      split_ifs
      · exact hW.b_nonneg j
      · exact le_rfl
    linarith

variable [DecidableEq Rb]

/-- **The accounts of the whole fleet after a turn.**

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[Fintype J]`, `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many limits and robots; equality of
  robots is decided
* `W`, `hW`, `ω`, `B`, `s`, `t`: as in `passes_right`
* `hB`: no account and nothing on its way is negative
* `h`: no gift is negative

The result says that this stays so, and that the new total and all that has been paid are at most
the old total, the gifts and `b` for each slip. -/
theorem after_right (hW : W.Delivered) {ω : Ω} {B : Books Rb J} (hB : B.Fine) {s : S}
    {t : Turn Ω Rb Act J} (h : ∀ i j, 0 ≤ t.gift i j) : (W.after ω B s t).Fine ∧
      ∀ j, ((W.after ω B s t).total j : ℝ) +
        ∑ i, ((W.now ω).price j s i (W.passes ω B s t i).1 : ℝ) ≤
          B.total j + ∑ i, (t.gift i j : ℝ) + ∑ i, if t.fails i = true then W.b j else 0 := by
  have h1 := fun i => passes_right hW (ω := ω) (s := s) (t := t)
    (fun i j => add_nonneg (hB.held i j) (h i j)) i
  have h2 : (⟨fun i => (W.passes ω B s t i).2, B.sent⟩ : Books Rb J).Fine :=
    ⟨fun i j => ((h1 i).2 j).1, hB.sent⟩
  obtain ⟨h3, h4⟩ := Books.run_right t.steps h2
  refine ⟨h3, fun j => ?_⟩
  have h5 : ((W.after ω B s t).total j : ℝ) ≤
      ((⟨fun i => (W.passes ω B s t i).2, B.sent⟩ : Books Rb J).total j : ℝ) := by
    exact_mod_cast h4 j
  have h6 := Finset.sum_le_sum fun i (_ : i ∈ univ) => ((h1 i).2 j).2
  simp only [Finset.sum_add_distrib] at h6
  simp only [Books.total] at h5 ⊢
  push_cast at h5 ⊢
  linarith

end Turn

/-! ### The promise -/

section Promise

variable [DecidableEq Rb] [Fintype J] [Fintype Rb]

/-- **What is granted in a turn**, on average.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: as in `after_right`
* `W`: the fleet
* `j`: the limit
* `ω`, `s`: the memory with the accounts, and the situation, before the turn
* the fifth and the sixth argument: what the robots do and what follows; they do not matter

The result is a real number. -/
noncomputable def gifts (W : WholeFleet Ω V S Rb Act J Cause) (j : J) (ω : Ω × Books Rb J) (s : S)
    (_ : (Ω × Books Rb J) × (Rb → Act)) (_ : (Ω × Books Rb J) × S) : ℝ :=
  Meas.expect (W.propose ω.1 ω.2 s) fun t => ∑ i, (t.gift i j : ℝ)

open Classical in
/-- **How far the number jumps when a new table is put in place.** It is the difference between the
new and the old table in the situation that follows, and 0 after a cause has come about.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: as in `after_right`
* `W`, `j`, `ω`: as in `gifts`
* the third and the fourth argument: the situation before the turn and what the robots do; they do
  not matter
* `z`: what follows

The result is a real number. -/
noncomputable def jumps (W : WholeFleet Ω V S Rb Act J Cause) (j : J) (ω : Ω × Books Rb J) (_ : S)
    (_ : (Ω × Books Rb J) × (Rb → Act)) (z : (Ω × Books Rb J) × S) : ℝ :=
  if W.Fit z.1.1 then W.table j (W.version z.1.1) z.2 - W.table j (W.version ω.1) z.2 else 0

open Classical in
/-- **The chance that a cause has come about** after `n` turns.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: as in `after_right`
* `W`: the fleet
* `c`: the cause
* `n`: the number of turns
* `ω`, `B`, `s`: the memory, the accounts and the situation at the start

The result is a real number. -/
noncomputable def chance (W : WholeFleet Ω V S Rb Act J Cause) (c : Cause) (n : ℕ) (ω : Ω)
    (B : Books Rb J) (s : S) : ℝ :=
  Meas.expect (W.fleet.play n (ω, B) s) fun z => if W.cause c z.1.1 then 1 else 0

/-- The chances of the fleet are probabilities.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: as in `after_right`
* `W`, `hW`: the fleet; all that is asked for is delivered (`W` implicit)

The result is a proposition. -/
theorem Delivered.fleet_hasLaws (hW : W.Delivered) : W.fleet.HasLaws :=
  ⟨fun ω s => (hW.propose_isProb ω.1 ω.2 s).map _, fun _ _ _ _ => (hW.world_isProb _ _ _).map _⟩

omit [Fintype Rb] in
/-- A mean over one turn, written out.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`: finitely many limits; equality of robots is decided
* `W`: the fleet
* `ω`, `B`, `s`: the memory, the accounts and the situation before the turn
* `g`: the number whose mean is taken

The result is an equation. -/
theorem turn_eq (W : WholeFleet Ω V S Rb Act J Cause) (ω : Ω) (B : Books Rb J) (s : S)
    (g : (Ω × Books Rb J) × (Rb → Act) → (Ω × Books Rb J) × S → ℝ) :
    W.fleet.turn (ω, B) s g = Meas.expect (W.propose ω B s) fun t =>
      Meas.expect (W.world t.mem s fun i => (W.passes ω B s t i).1) fun z =>
        g ((t.mem, W.after ω B s t), fun i => (W.passes ω B s t i).1)
          ((z.1, W.after ω B s t), z.2) := by
  simp only [Fleet.turn, fleet, Meas.expect_map]

omit [DecidableEq Rb] in
/-- What the robots do is allowed by the prices that are in use, as long as no cause has come about.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[Fintype J]`, `[Fintype Rb]`: finitely many limits and robots
* `W`, `hW`, `ω`, `B`, `s`, `t`: as in `passes_right`
* `hB`: no account and nothing on its way is negative
* `ht`, `h1`: the black box may choose `t`, and then no cause has come about

The result is a proposition. -/
theorem passes_allowed (hW : W.Delivered) {ω : Ω} {B : Books Rb J} (hB : B.Fine) {s : S}
    {t : Turn Ω Rb Act J} (ht : t ∈ (W.propose ω B s).support) (h1 : W.Fit t.mem) :
    (W.now t.mem).Allowed s fun i => (W.passes ω B s t i).1 := fun i => by
  have := (passes_right hW (ω := ω) (B := B) (s := s) (t := t) (fun i j =>
    add_nonneg (hB.held i j) (hW.gift_nonneg ω B s t ht i j)) i).1
  rwa [now, hW.keeps ω B s t ht h1]

open Classical in
/-- **One turn.** The number in the table and the total of the accounts, taken together, rise by at
most the gifts, `b` for each slip, `δ`, `σ` and the jump of the table. After a cause both count 0.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: as in `after_right`
* `W`, `hW`: as in `Delivered.fleet_hasLaws`
* `j`: the limit
* `ω`, `B`, `hB`: the memory and the accounts before the turn; as long as no cause has come about,
  no account and nothing on its way is negative (`ω`, `B` implicit)
* `s`: the situation
* `t`, `ht`: what the black box may choose (`t` implicit)

The result is an inequality. -/
theorem turn_le (hW : W.Delivered) (j : J) {ω : Ω} {B : Books Rb J} (hB : W.Fit ω → B.Fine) (s : S)
    {t : Turn Ω Rb Act J} (ht : t ∈ (W.propose ω B s).support) :
    Meas.expect (W.world t.mem s fun i => (W.passes ω B s t i).1) (fun z =>
      if W.Fit z.1 then W.table j (W.version z.1) z.2 + ((W.after ω B s t).total j : ℝ) else 0) ≤
    (if W.Fit ω then W.table j (W.version ω) s + (B.total j : ℝ) else 0) +
      (∑ i, (t.gift i j : ℝ) + ∑ i, (if t.fails i = true ∧ W.Fit t.mem then 1 else 0) * W.b j +
        (W.δ j + W.σ j)) +
      Meas.expect (W.world t.mem s fun i => (W.passes ω B s t i).1) (fun z =>
        if W.Fit z.1 then W.table j (W.version z.1) z.2 - W.table j (W.version ω) z.2 else 0) := by
  have hg : 0 ≤ ∑ i, (t.gift i j : ℝ) :=
    Finset.sum_nonneg fun i _ => by exact_mod_cast hW.gift_nonneg ω B s t ht i j
  have hv : ∀ x s, 0 ≤ W.table j x s := fun x s =>
    (hW.count_nonneg j s).trans (hW.count_le_table j x s)
  have hμ := hW.world_isProb t.mem s fun i => (W.passes ω B s t i).1
  by_cases h1 : W.Fit t.mem
  · have h2 : W.Fit ω := fun c hc => h1 c (hW.stays_propose c ω B s t ht hc)
    have h3 := hW.keeps ω B s t ht h1
    obtain ⟨h4, h5⟩ := after_right hW (hB h2) (ω := ω) (s := s) (t := t)
      (hW.gift_nonneg ω B s t ht)
    have h6 := passes_allowed hW (hB h2) ht h1
    have h7 := (hW.beside t.mem h1 j s _ h6).trans (add_le_add_left
      ((hW.near t.mem h1 j s _ h6).trans (add_le_add_left (hW.tested t.mem h1 j s _ h6) _)) _)
    rw [h3] at h7
    have h8 : (0 : ℝ) ≤ (W.after ω B s t).total j := by exact_mod_cast Books.total_nonneg h4 j
    have h9 : Meas.expect (W.world t.mem s fun i => (W.passes ω B s t i).1) (fun z =>
        if W.Fit z.1 then W.table j (W.version z.1) z.2 + ((W.after ω B s t).total j : ℝ) else 0) ≤
        Meas.expect (W.world t.mem s fun i => (W.passes ω B s t i).1) (fun z =>
          ((if W.Fit z.1 then W.table j (W.version ω) z.2 else 0) + (if W.Fit z.1 then
            W.table j (W.version z.1) z.2 - W.table j (W.version ω) z.2 else 0)) +
              ((W.after ω B s t).total j : ℝ)) := by
      refine Meas.expect_mono hμ.1 fun z _ => ?_
      split_ifs <;> linarith
    rw [Fleet.expect_add_const hμ, Meas.expect_add_fun] at h9
    have h10 := h5 j
    simp only [h1, h2, ite_true, and_true] at h9 h10 ⊢
    have h11 : ∑ i, (if t.fails i = true then W.b j else 0) =
        ∑ i, (if t.fails i = true then (1 : ℝ) else 0) * W.b j :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h11] at h10
    simp only [now, h3] at h7 h10
    linarith
  · have h2 : ∀ z ∈ (W.world t.mem s fun i => (W.passes ω B s t i).1).support, ¬ W.Fit z.1 := by
      intro z hz h3
      exact h1 fun c hc => h3 c (hW.stays_world c _ _ _ z hz hc)
    rw [Meas.expect_congr (g := fun _ => (0 : ℝ)) fun z hz => by simp [h2 z hz],
      Meas.expect_congr (g := fun _ => (0 : ℝ)) (f := fun z : Ω × S => if W.Fit z.1 then
        W.table j (W.version z.1) z.2 - W.table j (W.version ω) z.2 else 0)
        fun z hz => by simp [h2 z hz]]
    have h3 : Meas.expect (W.world t.mem s fun i => (W.passes ω B s t i).1)
        (fun _ => (0 : ℝ)) = 0 := by simp [Meas.expect]
    rw [h3]
    have h4 : 0 ≤ if W.Fit ω then W.table j (W.version ω) s + (B.total j : ℝ) else 0 := by
      split_ifs with h5
      · exact add_nonneg (hv _ s) (by exact_mod_cast Books.total_nonneg (hB h5) j)
      · exact le_rfl
    have h5 : ∑ i, (if t.fails i = true ∧ W.Fit t.mem then (1 : ℝ) else 0) * W.b j = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [h1]
    rw [h5]
    linarith [hW.δ_nonneg j, hW.σ_nonneg j]

/-- No account and nothing on its way becomes negative, as long as no cause has come about.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`: as in `after_right`
* `W`, `hW`: as in `Delivered.fleet_hasLaws`
* `ω`, `s`, `hs`: the memory with the accounts, and the situation; the claim holds before the turn
  (`ω`, `s` implicit)
* `y`, `z`, `hz`: what the robots may do and what may follow (`y`, `z` implicit)
* `h2`: no cause has come about after the turn

The result is a proposition. -/
theorem good_stays (hW : W.Delivered) {ω : Ω × Books Rb J} {s : S} (hs : W.Fit ω.1 → ω.2.Fine)
    {y : (Ω × Books Rb J) × (Rb → Act)} {z : (Ω × Books Rb J) × S} (hz : W.fleet.Leads ω s y z)
    (h2 : W.Fit z.1.1) : z.1.2.Fine := by
  obtain ⟨t, ht, rfl⟩ := Prices.exists_of_mem_map hz.1
  obtain ⟨z', hz', rfl⟩ := Prices.exists_of_mem_map hz.2
  have h3 : W.Fit ω.1 := fun c hc => h2 c (hW.stays_world c _ _ _ z' hz'
    (hW.stays_propose c _ _ _ t ht hc))
  exact (after_right hW (hs h3) (hW.gift_nonneg _ _ _ t ht)).1

/-- **One inequality with all terms.** What is counted for a limit is on average at most the number
in the table at the start, all that is in the accounts or on its way, what is granted later, the
jumps when tables are replaced, for each turn `δ`, `σ` and `ε b` for each robot, and the chances of
the causes times the greatest number that can be counted. Slips of several robots may have to do
with each other.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`, `[Fintype Cause]`: finitely many robots, limits
  and causes; equality of robots is decided
* `W`, `hW`: the fleet; all that is asked for is delivered (`W` implicit)
* `j`: the limit
* `B`, `hB`: the accounts at the start; no account and nothing on its way is negative (`B` implicit)
* `ω`, `s`: the memory and the situation at the start
* `n`: the number of turns

The result is an inequality. -/
theorem Delivered.harm_le [Fintype Cause] (hW : W.Delivered) (j : J) {B : Books Rb J}
    (hB : B.Fine) (ω : Ω) (s : S) (n : ℕ) :
    Meas.expect (W.fleet.play n (ω, B) s) (fun z => W.count j z.2) ≤
      W.table j (W.version ω) s + B.total j + W.fleet.meanSum (W.gifts j) n (ω, B) s +
        W.fleet.meanSum (W.jumps j) n (ω, B) s +
        n * (W.δ j + W.σ j + Fintype.card Rb * (W.ε * W.b j)) +
        W.top j * ∑ c, W.chance c n ω B s := by
  classical
  have hF := hW.fleet_hasLaws
  set K : ℝ := W.δ j + W.σ j + Fintype.card Rb * (W.ε * W.b j) with hK
  have hK0 : 0 ≤ K := add_nonneg (add_nonneg (hW.δ_nonneg j) (hW.σ_nonneg j))
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hW.ε_nonneg (hW.b_nonneg j)))
  have hv : ∀ x s, 0 ≤ W.table j x s := fun x s =>
    (hW.count_nonneg j s).trans (hW.count_le_table j x s)
  have h1 := hF.mean_le_of_rises (good := fun ω _ => W.Fit ω.1 → ω.2.Fine)
    (Φ := fun ω s => if W.Fit ω.1 then W.table j (W.version ω.1) s + (ω.2.total j : ℝ) else 0)
    (e := fun z => if W.Fit z.1.1 then W.count j z.2 else 0)
    (c := fun ω s y z => (W.gifts j ω s y z + W.jumps j ω s y z) + K)
    (fun ω s hs => ?_) (fun ω s hs y z hz => ?_) (fun ω s hs => ?_) n (ω, B) s fun _ => hB
  · -- put together
    have h2 : W.fleet.meanSum (fun ω s y z => (W.gifts j ω s y z + W.jumps j ω s y z) + K) n
        (ω, B) s = W.fleet.meanSum (W.gifts j) n (ω, B) s +
          W.fleet.meanSum (W.jumps j) n (ω, B) s + n * K := by
      rw [Fleet.meanSum_add (fun ω s y z => W.gifts j ω s y z + W.jumps j ω s y z) fun _ _ _ _ => K,
        Fleet.meanSum_add, hF.meanSum_const]
    have h3 : (if W.Fit ω then W.table j (W.version ω) s + (B.total j : ℝ) else 0) ≤
        W.table j (W.version ω) s + B.total j := by
      split_ifs
      · exact le_rfl
      · exact add_nonneg (hv _ s) (by exact_mod_cast Books.total_nonneg hB j)
    have h4 : Meas.expect (W.fleet.play n (ω, B) s) (fun z => W.count j z.2) ≤
        Meas.expect (W.fleet.play n (ω, B) s) (fun z => if W.Fit z.1.1 then W.count j z.2 else 0) +
          W.top j * ∑ c, W.chance c n ω B s := by
      have h7 : 0 ≤ W.top j := (hW.count_nonneg j s).trans (hW.count_le_top j s)
      unfold chance
      rw [← Fleet.expect_sum, Fleet.mul_expect, ← Meas.expect_add_fun]
      refine Meas.expect_mono (hF.play_isProb n (ω, B) s).1 fun z _ => ?_
      by_cases h5 : W.Fit z.1.1
      · simp only [h5, ite_true]
        exact le_add_of_nonneg_right (mul_nonneg h7
          (Finset.sum_nonneg fun c _ => by split_ifs <;> norm_num))
      · obtain ⟨c, hc⟩ := not_forall.1 h5
        rw [not_not] at hc
        have h6 := Finset.single_le_sum (f := fun c => if W.cause c z.1.1 then (1 : ℝ) else 0)
          (fun c _ => by split_ifs <;> norm_num) (mem_univ c)
        simp only [hc, ite_true] at h6
        simp only [h5, ite_false, zero_add]
        exact (hW.count_le_top j z.2).trans (le_mul_of_one_le_right h7 h6)
    rw [h2] at h1
    simp only at h1
    linarith
  · simp only
    split_ifs with h2
    · exact (hW.count_le_table j _ s).trans (le_add_of_nonneg_right (by
        exact_mod_cast Books.total_nonneg (hs h2) j))
    · exact le_rfl
  · exact good_stays hW hs hz
  · obtain ⟨ω, B⟩ := ω
    have hp := hW.propose_isProb ω B s
    rw [hF.turn_add_const, Fleet.turn_add, turn_eq, turn_eq, turn_eq]
    have h2 := Meas.expect_mono hp.1 fun t ht => turn_le hW j hs s ht
    have h3 : Meas.expect (W.propose ω B s) (fun t =>
        ∑ i, (if t.fails i = true ∧ W.Fit t.mem then (1 : ℝ) else 0) * W.b j) ≤
        Fintype.card Rb * (W.ε * W.b j) := by
      rw [Fleet.expect_sum]
      refine (Finset.sum_le_sum (g := fun _ => W.ε * W.b j) fun i _ => ?_).trans (by simp)
      have h4 := Fleet.mul_expect (W.propose ω B s) (W.b j) fun t =>
        if t.fails i = true ∧ W.Fit t.mem then (1 : ℝ) else 0
      simp only [mul_comm (W.b j)] at h4
      rw [← h4]
      exact mul_le_mul_of_nonneg_right (hW.slips ω B s i) (hW.b_nonneg j)
    have h5 : Meas.expect (W.propose ω B s) (fun t =>
        Meas.expect (W.world t.mem s fun i => (W.passes ω B s t i).1) fun z =>
          W.gifts j (ω, B) s ((t.mem, W.after ω B s t), fun i => (W.passes ω B s t i).1)
            ((z.1, W.after ω B s t), z.2)) =
        Meas.expect (W.propose ω B s) fun t => ∑ i, (t.gift i j : ℝ) := by
      unfold gifts
      have h6 : ∀ {α : Type} {d : Meas ℝ α} (_ : Meas.IsProb d) (b : ℝ),
          Meas.expect d (fun _ => b) = b := fun hd b => by
        have := Fleet.expect_add_const hd (fun _ => 0) b
        simpa [Meas.expect] using this
      simp only [h6 (hW.world_isProb _ _ _), h6 hp]
    have h7 : ∀ (f g h : Turn Ω Rb Act J → ℝ) (a b : ℝ), Meas.expect (W.propose ω B s)
        (fun t => a + (f t + g t + b) + h t) = a + (Meas.expect (W.propose ω B s) f +
          Meas.expect (W.propose ω B s) g + b) + Meas.expect (W.propose ω B s) h := by
      intro f g h a b
      have h8 := Fleet.expect_add_const hp (fun t => (f t + g t) + h t) (a + b)
      rw [Meas.expect_add_fun _ (fun t => f t + g t) h, Meas.expect_add_fun _ f g] at h8
      rw [show (fun t => a + (f t + g t + b) + h t) = fun t => f t + g t + h t + (a + b) from
        funext fun t => by ring, h8]
      ring
    rw [h7] at h2
    rw [h5]
    refine h2.trans ?_
    have h9 : Meas.expect (W.propose ω B s) (fun t =>
        Meas.expect (W.world t.mem s fun i => (W.passes ω B s t i).1) fun z =>
          if W.Fit z.1 then W.table j (W.version z.1) z.2 - W.table j (W.version ω) z.2 else 0) =
        Meas.expect (W.propose ω B s) fun t =>
          Meas.expect (W.world t.mem s fun i => (W.passes ω B s t i).1) fun z =>
            W.jumps j (ω, B) s ((t.mem, W.after ω B s t), fun i => (W.passes ω B s t i).1)
              ((z.1, W.after ω B s t), z.2) := rfl
    rw [h9]
    simp only
    linarith

open Classical in
/-- **The same with one budget and fair tables.** If nothing is granted later and each new table is
right on average, the terms for the gifts and the jumps are not needed.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`, `[Fintype Cause]`, `W`, `hW`: as in
  `Delivered.harm_le`
* `hG`: nothing is granted later
* `j`: the limit (implicit)
* `hJ`: after each turn the table that is then in use is on average at most the one before
* `B`, `hB`, `ω`, `s`, `n`: as in `Delivered.harm_le`

The result is an inequality. -/
theorem Delivered.harm_le_of_fair [Fintype Cause] (hW : W.Delivered)
    (hG : ∀ ω B s, ∀ t ∈ (W.propose ω B s).support, ∀ i j, t.gift i j = 0) {j : J}
    (hJ : ∀ ω, W.Fit ω → ∀ s a, (W.now ω).Allowed s a →
      Meas.expect (W.world ω s a)
          (fun z => if W.Fit z.1 then W.table j (W.version z.1) z.2 else 0) ≤
        Meas.expect (W.world ω s a) fun z => if W.Fit z.1 then W.table j (W.version ω) z.2 else 0)
    {B : Books Rb J} (hB : B.Fine) (ω : Ω) (s : S) (n : ℕ) :
    Meas.expect (W.fleet.play n (ω, B) s) (fun z => W.count j z.2) ≤
      W.table j (W.version ω) s + B.total j +
        n * (W.δ j + W.σ j + Fintype.card Rb * (W.ε * W.b j)) +
        W.top j * ∑ c, W.chance c n ω B s := by
  have hF := hW.fleet_hasLaws
  have h1 := hW.harm_le j hB ω s n
  have h2 := hF.meanSum_le (good := fun ω _ => W.Fit ω.1 → ω.2.Fine) (c := W.gifts j) (ρ := 0)
    (fun ω s hs y z hz => good_stays hW hs hz) (fun ω s _ => by
      refine Fleet.expect_le (hF.acts ω s) fun y hy => Fleet.expect_le (hF.world ω s y hy)
        fun z _ => le_of_eq ?_
      unfold gifts
      rw [Meas.expect_congr (g := fun _ => (0 : ℝ)) fun t ht => by simp [hG _ _ _ t ht]]
      simp [Meas.expect]) n (ω, B) s fun _ => hB
  have h3 := hF.meanSum_le (good := fun ω _ => W.Fit ω.1 → ω.2.Fine) (c := W.jumps j) (ρ := 0)
    (fun ω s hs y z hz => good_stays hW hs hz) (fun ω s hs => by
      obtain ⟨ω, B⟩ := ω
      rw [turn_eq]
      refine Fleet.expect_le (hW.propose_isProb ω B s) fun t ht => ?_
      unfold jumps
      by_cases h4 : W.Fit t.mem
      · have h5 := hW.keeps ω B s t ht h4
        have h6 : W.Fit ω := fun c hc => h4 c (hW.stays_propose c ω B s t ht hc)
        have h7 := hJ t.mem h4 s _ (passes_allowed hW (hs h6) ht h4)
        rw [h5] at h7
        refine le_trans (le_of_eq ?_) (sub_nonpos.2 h7)
        simp only [Meas.expect, Finsupp.sum, smul_eq_mul]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> ring
      · refine le_of_eq ?_
        rw [Meas.expect_congr (g := fun _ => (0 : ℝ)) fun z hz => ?_]
        · simp [Meas.expect]
        · rw [ite_eq_right fun h5 => h4 fun c hc => h5 c (hW.stays_world c _ _ _ z hz hc)])
      n (ω, B) s fun _ => hB
  rw [mul_zero] at h2 h3
  linarith

open Classical in
/-- **The chance of a cause, turn by turn.** If a cause comes about with at most the chance `q` in
each turn, then in `n` turns with at most the chance `n q`.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`, `W`, `hW`: as in `Delivered.fleet_hasLaws`
* `c`: the cause
* `q`, `hq`, `h`: the chance that it comes about in one turn, at most; it is not negative (`q`
  implicit)
* `n`: the number of turns
* `ω`, `hω`: the memory at the start; the cause has not come about there (`ω` implicit)
* `B`, `s`: the accounts and the situation at the start

The result is an inequality. -/
theorem Delivered.chance_le (hW : W.Delivered) (c : Cause) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ ω B s, ¬ W.cause c ω →
      W.fleet.turn (ω, B) s (fun _ z => if W.cause c z.1.1 then 1 else 0) ≤ q)
    (n : ℕ) {ω : Ω} (hω : ¬ W.cause c ω) (B : Books Rb J) (s : S) : W.chance c n ω B s ≤ n * q := by
  have hF := hW.fleet_hasLaws
  have h1 := hF.mean_le_of_rises (good := fun _ _ => True)
    (Φ := fun ω _ => if W.cause c ω.1 then (1 : ℝ) else 0)
    (e := fun z => if W.cause c z.1.1 then (1 : ℝ) else 0) (c := fun _ _ _ _ => q)
    (fun _ _ _ => le_rfl) (fun _ _ _ _ _ _ => trivial) (fun ω s _ => ?_) n (ω, B) s trivial
  · rw [hF.meanSum_const] at h1
    simpa [chance, hω] using h1
  · have h3 : W.fleet.turn ω s (fun _ _ => q) = q := by
      have := hF.meanSum_const q 1 ω s
      simpa [Fleet.meanSum] using this
    rw [h3]
    by_cases h2 : W.cause c ω.1
    · simp only [h2, ite_true]
      refine le_trans (Fleet.expect_le (hF.acts ω s) fun y hy => Fleet.expect_le (hF.world ω s y hy)
        fun z _ => ?_) (le_add_of_nonneg_right hq)
      show (if W.cause c z.1.1 then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    · simp only [h2, ite_false, zero_add]
      exact h ω.1 ω.2 s h2

/-- **The true model is hardly ever struck off, however often one looks.** Let the cause come about
only when `α` times the evidence is at least 1, and let the evidence on average not rise before.
Then the cause ever comes about with at most `α` times the evidence at the start.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`, `W`, `hW`: as in `Delivered.fleet_hasLaws`
* `c`: the cause, for example that the true model has been struck off
* `E`, `h0`, `h`: the evidence; it is never negative, and as long as the cause has not come about,
  its mean does not rise in a turn (`E` implicit)
* `α`, `hα`: the level; it is not negative (`α` implicit)
* `h1`: when the cause comes about, the evidence is at least `1/α`
* `n`: the number of turns
* `ω`, `hω`: the memory at the start; the cause has not come about there (`ω` implicit)
* `B`, `s`: the accounts and the situation at the start

The result is an inequality. -/
theorem Delivered.chance_le_of_evidence (hW : W.Delivered) (c : Cause) {E : Ω → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (h0 : ∀ ω, 0 ≤ E ω)
    (h : ∀ ω B s, ¬ W.cause c ω → W.fleet.turn (ω, B) s (fun _ z => E z.1.1) ≤ E ω)
    (h1 : ∀ ω B s y z, ¬ W.cause c ω → W.fleet.Leads (ω, B) s y z → W.cause c z.1.1 →
      1 ≤ α * E z.1.1)
    (n : ℕ) {ω : Ω} (hω : ¬ W.cause c ω) (B : Books Rb J) (s : S) :
    W.chance c n ω B s ≤ α * E ω := by
  classical
  have hF := hW.fleet_hasLaws
  have h2 := hF.mean_le_of_rises (good := fun _ _ => True)
    (Φ := fun ω _ => if W.cause c ω.1 then (1 : ℝ) else α * E ω.1)
    (e := fun z => if W.cause c z.1.1 then (1 : ℝ) else 0) (c := fun _ _ _ _ => 0)
    (fun ω _ _ => ?_) (fun _ _ _ _ _ _ => trivial) (fun ω s _ => ?_) n (ω, B) s trivial
  · rw [hF.meanSum_const] at h2
    simpa [chance, hω] using h2
  · show (if W.cause c ω.1 then (1 : ℝ) else 0) ≤ if W.cause c ω.1 then (1 : ℝ) else α * E ω.1
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hα (h0 _)
  · have h3 : W.fleet.turn ω s (fun _ _ => 0) = 0 := by simp [Fleet.turn, Meas.expect]
    obtain ⟨ω, B⟩ := ω
    simp only at *
    rw [h3, add_zero]
    by_cases h4 : W.cause c ω
    · simp only [h4, ite_true]
      refine Fleet.expect_le (hF.acts _ s) fun y hy => Fleet.expect_le (hF.world _ s y hy)
        fun z hz => ?_
      obtain ⟨t, ht, rfl⟩ := Prices.exists_of_mem_map hy
      obtain ⟨z', hz', rfl⟩ := Prices.exists_of_mem_map hz
      have h5 := hW.stays_world c _ _ _ z' hz' (hW.stays_propose c _ _ _ t ht h4)
      simp [h5]
    · simp only [h4, ite_false]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (h ω B s h4) hα)
      have h6 : α * W.fleet.turn (ω, B) s (fun _ z => E z.1.1) =
          W.fleet.turn (ω, B) s fun _ z => α * E z.1.1 := by
        simp only [Fleet.turn, Fleet.mul_expect]
      rw [h6]
      refine hF.turn_mono fun y z hz => ?_
      split_ifs with h7
      · exact h1 ω B s y z h4 hz h7
      · exact le_rfl

/-- **The same if some reports are lies.** Let the cause come about only when at least `f + r`
reports have reached `g`, where at most `f` of those who report may say anything. Then the cause
ever comes about with at most the chance `|H|/(r g)`, where `H` are the others. Their reports may
hang together in any way.

* `Ω`, `V`, `S`, `Rb`, `Act`, `J`, `Cause`: as in `WholeFleet` (implicit)
* `[DecidableEq Rb]`, `[Fintype J]`, `[Fintype Rb]`, `W`, `hW`: as in `Delivered.fleet_hasLaws`
* `X`, `[Fintype X]`: those who report, finitely many (`X` implicit)
* `c`: the cause, for example that the true model has been struck off
* `E`, `h0`: the evidence that each of them reports; it is never negative (`E` implicit)
* `H`, `h`: those who do not lie: as long as the cause has not come about, the mean of their
  evidence does not rise in a turn (`H` implicit)
* `f`, `hH`: at most so many may lie (`f` implicit)
* `r`, `hr`, `g`, `hg`: how many more reports are needed, and how high they have to be; both numbers
  are positive (`r`, `g` implicit)
* `h1`: when the cause comes about, at least `f + r` reports are at least `g`
* `n`: the number of turns
* `ω`, `hω`, `h2`: the memory at the start; the cause has not come about there, and the evidence is
  at most 1 (`ω` implicit)
* `B`, `s`: the accounts and the situation at the start

The result is an inequality. -/
theorem Delivered.chance_le_of_reports {X : Type} [Fintype X] (hW : W.Delivered)
    (c : Cause) {E : X → Ω → ℝ} {H : Finset X} {f r : ℕ} {g : ℝ} (hH : Fintype.card X ≤ H.card + f)
    (hr : 0 < r) (hg : 0 < g) (h0 : ∀ i ω, 0 ≤ E i ω)
    (h : ∀ i ∈ H, ∀ ω B s, ¬ W.cause c ω →
      W.fleet.turn (ω, B) s (fun _ z => E i z.1.1) ≤ E i ω)
    (h1 : ∀ ω B s y z, ¬ W.cause c ω → W.fleet.Leads (ω, B) s y z → W.cause c z.1.1 →
      ∃ K : Finset X, f + r ≤ K.card ∧ ∀ i ∈ K, g ≤ E i z.1.1)
    (n : ℕ) {ω : Ω} (hω : ¬ W.cause c ω) (h2 : ∀ i ∈ H, E i ω ≤ 1) (B : Books Rb J) (s : S) :
    W.chance c n ω B s ≤ H.card / (r * g) := by
  classical
  have hrg : (0 : ℝ) < r * g := mul_pos (by exact_mod_cast hr) hg
  have h3 := hW.chance_le_of_evidence c (E := fun ω => ∑ i ∈ H, E i ω) (α := 1 / (r * g))
    (by positivity) (fun ω => Finset.sum_nonneg fun i _ => h0 i ω) (fun ω B s hc => ?_)
    (fun ω B s y z hc hz hc' => ?_) n hω B s
  · refine h3.trans ?_
    have h4 : ∑ i ∈ H, E i ω ≤ H.card := (Finset.sum_le_sum h2).trans (by simp)
    rw [one_div, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right h4 hrg.le
  · rw [Fleet.turn_sum]
    exact Finset.sum_le_sum fun i hi => h i hi ω B s hc
  · obtain ⟨K, hK, hK'⟩ := h1 ω B s y z hc hz hc'
    have h5 : r ≤ (K ∩ H).card := by
      have h6 := Finset.card_union_add_card_inter K H
      have h7 := Finset.card_le_univ (K ∪ H)
      omega
    have h8 : (r : ℝ) * g ≤ ∑ i ∈ H, E i z.1.1 := by
      calc (r : ℝ) * g ≤ (K ∩ H).card * g := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast h5) hg.le
        _ = ∑ i ∈ K ∩ H, g := by simp
        _ ≤ ∑ i ∈ K ∩ H, E i z.1.1 :=
            Finset.sum_le_sum fun i hi => hK' i (Finset.mem_inter.1 hi).1
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun i _ _ => h0 i _
    rw [one_div, ← div_eq_inv_mul, one_le_div hrg]
    exact h8

end Promise

end WholeFleet

/-! ### An example in which each term is needed -/

namespace AllAtOnce

/-- **The plan and the prices.** One robot can wait, which is the plan, or act. To act costs `b` as
long as nothing has been decided.

* `b`: the price

The result is a plan with prices. The situations are: nothing decided (`none`), harm (`some true`),
no harm (`some false`). -/
def action (b : ℚ) : Prices (Option Bool) Unit Bool Unit where
  plan _ _ := false
  known _ _ _ := true
  price _ s _ x := if s = none ∧ x = true then b else 0

/-- What is counted: 1 if the harm has happened, else 0.

* `s`: the situation

The result is a real number. -/
noncomputable def harm (s : Option Bool) : ℝ := if s = some true then 1 else 0

/-- The table: `p` as long as nothing has been decided.

* `p`: the chance of the harm if the robot waits
* `s`: the situation

The result is a real number. -/
noncomputable def table (p : ℝ) (s : Option Bool) : ℝ := if s = none then p else harm s

/-- A law: with the chance `q` the harm happens, as long as nothing has been decided.

* `q`: the chance
* `s`: the situation

The result is a law. -/
noncomputable def ends (q : ℝ) (s : Option Bool) : Meas ℝ (Option Bool) :=
  if s = none then q • Meas.pure (some true) + (1 - q) • Meas.pure (some false) else Meas.pure s

/-- The chance of the harm by the model: `p`, and `b` more if the robot acts.

* `p`, `b`: the two chances
* `a`: what the robot does

The result is a real number. -/
noncomputable def risk (p : ℝ) (b : ℚ) (a : Unit → Bool) : ℝ :=
  p + if a () = true then (b : ℝ) else 0

/-- What the black box does: it always wants to act, and the robot is granted `G`.

* `G`: what is granted
* `ω`: whether the cause has come about
* `fails`: whether the checker slips

The result is what happens in a turn before the world answers. -/
def turn (G : ℚ) (ω fails : Bool) : WholeFleet.Turn Bool Unit Bool Unit :=
  ⟨ω, fun _ _ => G, fun _ => true, fun _ => fails, []⟩

/-- **A fleet with one robot in which everything goes wrong.** The robot always wants to act. The
checker slips with the chance `ε`. By the model the harm happens with the chance `p`, or `p + b` if
the robot acts. Really it is more likely by `δ` because the model is wrong, and by `σ` because of
others. With the chance `l` a cause comes about, and then the harm happens for certain.

* `p`: the chance of the harm if the robot waits
* `δ`, `σ`, `ε`, `l`: the error of the model, what others can do, the chance of a slip, the chance
  of the cause
* `b`, `G`: the price of acting, and what the robot is granted

The result is a fleet in the sense of `WholeFleet`. -/
noncomputable def whole (p δ σ ε l : ℝ) (b G : ℚ) :
    WholeFleet Bool Unit (Option Bool) Unit Bool Unit Unit where
  prices _ := action b
  version _ := ()
  table _ _ := table p
  count _ := harm
  top _ := 1
  propose ω _ _ := ε • Meas.pure (turn G ω true) + (1 - ε) • Meas.pure (turn G ω false)
  world ω s a := if s = none ∧ ω = false then
      (l • Meas.pure (true, some true) + (risk p b a + δ + σ) • Meas.pure (false, some true)) +
        (1 - l - (risk p b a + δ + σ)) • Meas.pure (false, some false)
    else Meas.pure (ω, s)
  model _ s a := ends (risk p b a) s
  alone _ s a := ends (risk p b a + δ) s
  cause _ ω := ω = true
  δ _ := δ
  σ _ := σ
  b _ := b
  ε := ε

variable {p δ σ ε l : ℝ} {b G : ℚ}

/-- A mean over what the black box does.

* `p`, `δ`, `σ`, `ε`, `l`: as in `whole` (implicit)
* `b`, `G`: as in `whole` (implicit)
* `f`: the number whose mean is taken
* `ω`, `B`, `s`: the memory, the accounts and the situation

The result is an equation. -/
theorem expect_propose (f : WholeFleet.Turn Bool Unit Bool Unit → ℝ) (ω : Bool)
    (B : Books Unit Unit) (s : Option Bool) : Meas.expect ((whole p δ σ ε l b G).propose ω B s) f =
      ε * f (turn G ω true) + (1 - ε) * f (turn G ω false) := by
  simp [whole, Meas.expect_add, Meas.expect_smul]

/-- A mean over what follows at the start.

* `p`, `δ`, `σ`, `ε`, `l`: as in `whole` (implicit)
* `b`, `G`: as in `whole` (implicit)
* `f`: the number whose mean is taken
* `a`: what the robot does

The result is an equation. -/
theorem expect_world (f : Bool × Option Bool → ℝ) (a : Unit → Bool) :
    Meas.expect ((whole p δ σ ε l b G).world false none a) f =
      l * f (true, some true) + (risk p b a + δ + σ) * f (false, some true) +
        (1 - l - (risk p b a + δ + σ)) * f (false, some false) := by
  simp [whole, Meas.expect_add, Meas.expect_smul]

/-- Chances that are not negative and whose mean of 1 is 1 are probabilities.

* `α`: the results (implicit)
* `μ`: the chances (implicit)
* `h0`, `h1`: none is negative, and the mean of 1 is 1

The result is a proposition. -/
theorem isProb_of {α : Type} {μ : Meas ℝ α} (h0 : ∀ z, 0 ≤ μ z)
    (h1 : Meas.expect μ (fun _ => (1 : ℝ)) = 1) : Meas.IsProb μ :=
  ⟨h0, by rw [Meas.mass_eq_expect]; exact h1⟩

/-- What the black box may do.

* `p`, `δ`, `σ`, `ε`, `l`: as in `whole` (implicit)
* `b`, `G`: as in `whole` (implicit)
* `ω`, `B`, `s`: the memory, the accounts and the situation (implicit)
* `t`, `ht`: what it may do (`t` implicit)

The result says that the checker slips or does not slip. -/
theorem mem_propose {ω : Bool} {B : Books Unit Unit} {s : Option Bool}
    {t : WholeFleet.Turn Bool Unit Bool Unit}
    (ht : t ∈ ((whole p δ σ ε l b G).propose ω B s).support) :
    t = turn G ω true ∨ t = turn G ω false := by
  classical
  have h1 := Finsupp.support_add ht
  rcases Finset.mem_union.1 h1 with h2 | h2
  · exact Or.inl (Finset.mem_singleton.1 (Finsupp.support_single_subset
      (Finsupp.support_smul h2)))
  · exact Or.inr (Finset.mem_singleton.1 (Finsupp.support_single_subset
      (Finsupp.support_smul h2)))

/-- All that is asked for is delivered, with these numbers.

* `p`, `δ`, `σ`, `ε`, `l`: as in `whole` (implicit)
* `b`, `G`: as in `whole` (implicit)
* `hp`, `hδ`, `hσ`, `hε`, `hε1`, `hl`, `hb`, `hG`, `h`: no number is negative, `ε` is at most 1, and
  all chances of the harm together are at most 1

The result is a proposition. -/
theorem delivered (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hl : 0 ≤ l)
    (hb : 0 ≤ b) (hG : 0 ≤ G) (h : p + b + δ + σ + l ≤ 1) :
    (whole p δ σ ε l b G).Delivered where
  propose_isProb ω B s := by
    have h1 := MadeUp.isProb_mix (Meas.isProb_pure (K := ℝ) (turn G ω true))
      (Meas.isProb_pure (turn G ω false)) hε hε1
    exact h1
  world_isProb ω s a := by
    by_cases h1 : s = none ∧ ω = false
    · obtain ⟨rfl, rfl⟩ := h1
      have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
      have h2 : 0 ≤ risk p b a ∧ risk p b a ≤ p + b := by
        unfold risk
        split_ifs <;> constructor <;> linarith
      refine isProb_of (fun z => ?_) (by rw [expect_world]; ring)
      have h3 : ∀ q : Bool × Option Bool, 0 ≤ (Meas.pure q : Meas ℝ _) z :=
        fun q => (Meas.isProb_pure q).1 z
      simp only [whole, and_self, ite_true, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact add_nonneg (add_nonneg (mul_nonneg hl (h3 _)) (mul_nonneg (by linarith) (h3 _)))
        (mul_nonneg (by linarith) (h3 _))
    · simp only [whole, h1, ite_false]
      exact Meas.isProb_pure _
  δ_nonneg _ := hδ
  σ_nonneg _ := hσ
  b_nonneg _ := by show (0 : ℝ) ≤ b; exact_mod_cast hb
  ε_nonneg := hε
  plan_free _ _ _ _ := by simp [whole, action]
  count_nonneg _ s := by show 0 ≤ harm s; unfold harm; split_ifs <;> norm_num
  count_le_top _ s := by show harm s ≤ 1; unfold harm; split_ifs <;> norm_num
  count_le_table _ _ s := by
    show harm s ≤ table p s
    unfold table
    split_ifs with h1
    · simpa [h1, harm] using hp
    · exact le_rfl
  tested ω _ j s a _ := by
    rcases s with _ | x
    · cases h1 : a () <;>
        simp [whole, ends, table, harm, action, risk, h1, Meas.expect_add, Meas.expect_smul]
    · simp [whole, ends, table, harm, action]
  near ω _ j s a _ := by
    rcases s with _ | x
    · simp [whole, ends, table, harm, Meas.expect_add, Meas.expect_smul]
    · simpa [whole, ends, table, harm] using hδ
  beside ω hω j s a _ := by
    have h1 : ω = false := by simpa [WholeFleet.Fit, whole] using hω
    subst h1
    rcases s with _ | x
    · rw [expect_world]
      simp [whole, WholeFleet.Fit, ends, table, harm, Meas.expect_add, Meas.expect_smul]
    · simpa [whole, WholeFleet.Fit, ends, table, harm] using hσ
  slips ω B s i := by
    rw [expect_propose]
    have h2 : (turn G ω false).fails i = false := rfl
    simp only [h2, Bool.false_eq_true, false_and, ite_false, mul_zero, add_zero]
    refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ (1 : ℝ)) hε).trans (mul_one ε).le
    split_ifs <;> norm_num
  reach _ j s i y _ := by
    have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    show ((if s = none ∧ y = true then b else 0 : ℚ) : ℝ) ≤ b
    split_ifs
    · exact le_rfl
    · simpa using hb'
  gift_nonneg ω B s t ht i j := by
    rcases mem_propose ht with rfl | rfl <;> exact hG
  keeps _ _ _ _ _ _ := rfl
  stays_propose c ω B s t ht hc := by
    rcases mem_propose ht with rfl | rfl <;> exact hc
  stays_world c ω s a z hz hc := by
    have h1 : ω = true := hc
    subst h1
    simp only [whole, Bool.true_eq_false, and_false, ite_false] at hz
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)]
    exact hc


/-- What the robot does: it acts if its checker slips or if it can pay.

* `p`, `δ`, `σ`, `ε`, `l`: as in `whole` (implicit)
* `b`, `G`: as in `whole` (implicit)
* `A`: what is in its account at the start
* `fails`: whether the checker slips

The result is an equation. -/
theorem passes_eq (A : ℚ) (fails : Bool) :
    (fun i => ((whole p δ σ ε l b G).passes false (⟨fun _ _ => A, []⟩ : Books Unit Unit) none
      (turn G false fails) i).1) = fun _ => fails || decide (b ≤ A + G) := by
  funext i
  cases fails
  · by_cases h : b ≤ A + G <;>
      simp [WholeFleet.passes, WholeFleet.now, whole, turn, action, Prices.check, h]
  · simp [WholeFleet.passes, WholeFleet.now, whole, turn, action]

/-- **The chance of the harm** after one turn.

* `p`, `δ`, `σ`, `ε`, `l`: as in `whole` (implicit)
* `b`, `G`: as in `whole` (implicit)
* `A`: what is in the account at the start

The result is an equation. -/
theorem harm_eq (A : ℚ) :
    Meas.expect ((whole p δ σ ε l b G).fleet.play 1 (false, (⟨fun _ _ => A, []⟩ : Books Unit Unit))
      none) (fun z => harm z.2) = p + (if b ≤ A + G then (b : ℝ) else ε * b) + δ + σ + l := by
  have h1 := Fleet.play_succ (F := (whole p δ σ ε l b G).fleet) 0
    (false, (⟨fun _ _ => A, []⟩ : Books Unit Unit)) none fun z => harm z.2
  have h2 := WholeFleet.turn_eq (whole p δ σ ε l b G) false (⟨fun _ _ => A, []⟩ : Books Unit Unit)
    none fun _ z => Meas.expect ((whole p δ σ ε l b G).fleet.play 0 z.1 z.2) fun z => harm z.2
  rw [h1]
  refine h2.trans ?_
  rw [expect_propose, passes_eq, passes_eq]
  show ε * Meas.expect ((whole p δ σ ε l b G).world false none _) _ +
    (1 - ε) * Meas.expect ((whole p δ σ ε l b G).world false none _) _ = _
  rw [expect_world, expect_world]
  simp only [Fleet.play, Meas.expect_pure, harm, risk]
  by_cases h : b ≤ A + G <;> simp [h] <;> ring

/-- **The terms of the bound**: what is granted, the jumps of the table, and the chance of the
cause.

* `p`, `δ`, `σ`, `ε`, `l`: as in `whole` (implicit)
* `b`, `G`: as in `whole` (implicit)
* `hp`, `hδ`, `hσ`, `hε`, `hε1`, `hl`, `hb`, `hG`, `h`: no number is negative, `ε` is at most 1, and
  all chances of the harm together are at most 1
* `A`: what is in the account at the start

The result are three equations. -/
theorem terms_eq (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hl : 0 ≤ l)
    (hb : 0 ≤ b) (hG : 0 ≤ G) (h : p + b + δ + σ + l ≤ 1) (A : ℚ) :
    (whole p δ σ ε l b G).fleet.meanSum ((whole p δ σ ε l b G).gifts ()) 1
        (false, (⟨fun _ _ => A, []⟩ : Books Unit Unit)) none = G ∧
      (whole p δ σ ε l b G).fleet.meanSum ((whole p δ σ ε l b G).jumps ()) 1
        (false, (⟨fun _ _ => A, []⟩ : Books Unit Unit)) none = 0 ∧
      (whole p δ σ ε l b G).chance () 1 false (⟨fun _ _ => A, []⟩ : Books Unit Unit) none = l := by
  have h3 : ∀ x : ℝ, l * x + (1 - l) * x = x := fun x => by ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fleet.meanSum, add_zero]
    rw [WholeFleet.turn_eq, expect_propose, passes_eq, passes_eq]
    show ε * Meas.expect ((whole p δ σ ε l b G).world false none _) _ +
      (1 - ε) * Meas.expect ((whole p δ σ ε l b G).world false none _) _ = _
    rw [expect_world, expect_world]
    simp only [WholeFleet.gifts, expect_propose, turn]
    simp
    ring
  · have h5 : (whole p δ σ ε l b G).jumps () = fun _ _ _ _ => 0 := by
      funext ω s y z
      unfold WholeFleet.jumps
      have h6 : ∀ x y, (whole p δ σ ε l b G).table () x z.2 -
          (whole p δ σ ε l b G).table () y z.2 = 0 := fun _ _ => sub_self _
      rw [h6, ite_self]
    have h6 := (delivered hp hδ hσ hε hε1 hl hb hG h).fleet_hasLaws.meanSum_const 0 1
      (false, (⟨fun _ _ => A, []⟩ : Books Unit Unit)) none
    rw [h5]
    simpa using h6
  · have h1 := Fleet.play_succ (F := (whole p δ σ ε l b G).fleet) 0
      (false, (⟨fun _ _ => A, []⟩ : Books Unit Unit)) none
        fun z => if z.1.1 = true then (1 : ℝ) else 0
    have h2 := WholeFleet.turn_eq (whole p δ σ ε l b G) false
      (⟨fun _ _ => A, []⟩ : Books Unit Unit) none fun _ z =>
        Meas.expect ((whole p δ σ ε l b G).fleet.play 0 z.1 z.2) fun z =>
          if z.1.1 = true then (1 : ℝ) else 0
    have h4 := h1.trans h2
    rw [expect_propose, passes_eq, passes_eq] at h4
    refine Eq.trans ?_ (h4.trans ?_)
    · unfold WholeFleet.chance
      refine Meas.expect_congr fun z _ => ?_
      by_cases h5 : z.1.1 = true <;> simp [whole, h5]
    · show ε * Meas.expect ((whole p δ σ ε l b G).world false none _) _ +
        (1 - ε) * Meas.expect ((whole p δ σ ε l b G).world false none _) _ = _
      rw [expect_world, expect_world]
      simp only [Fleet.play, Meas.expect_pure]
      simp
      ring

/-- **The bound is attained.** If the account is empty and acting is not free, the slips count in
full. If the robot can just pay for its action and there are no slips, all other terms count in full
at the same time.

* `p`, `δ`, `σ`, `ε`, `l`: as in `whole` (implicit)
* `b`, `G`: as in `whole` (implicit)
* `hp`, `hδ`, `hσ`, `hε`, `hε1`, `hl`, `hb`, `hG`, `h`: no number is negative, `ε` is at most 1, and
  all chances of the harm together are at most 1
* `A`: what is in the account at the start
* `hA`: one of the two cases

The result is an equation between the two sides of `WholeFleet.Delivered.harm_le`. -/
theorem attained (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hl : 0 ≤ l)
    (hb : 0 ≤ b) (hG : 0 ≤ G) (h : p + b + δ + σ + l ≤ 1) {A : ℚ}
    (hA : A = 0 ∧ G = 0 ∧ 0 < b ∨ b = A + G ∧ ε = 0) :
    let W := whole p δ σ ε l b G
    let B : Books Unit Unit := ⟨fun _ _ => A, []⟩
    Meas.expect (W.fleet.play 1 (false, B) none) (fun z => W.count () z.2) =
      W.table () (W.version false) none + B.total () +
        W.fleet.meanSum (W.gifts ()) 1 (false, B) none +
        W.fleet.meanSum (W.jumps ()) 1 (false, B) none +
        (1 : ℕ) * (W.δ () + W.σ () + Fintype.card Unit * (W.ε * W.b ())) +
        W.top () * ∑ c, W.chance c 1 false B none := by
  intro W B
  obtain ⟨h1, h2, h3⟩ := terms_eq hp hδ hσ hε hε1 hl hb hG h A
  have h4 : Meas.expect (W.fleet.play 1 (false, B) none) (fun z => W.count () z.2) = _ :=
    harm_eq (p := p) (δ := δ) (σ := σ) (ε := ε) (l := l) (b := b) (G := G) A
  have h5 : (B.total () : ℝ) = A := by simp [B, Books.total]
  have h6 : ∑ c, W.chance c 1 false B none = l := by
    rw [Fintype.sum_unique]
    exact h3
  rw [h4, h5, h6, h1, h2]
  show _ = table p none + A + G + 0 + (1 : ℕ) * (δ + σ + Fintype.card Unit * (ε * b)) + 1 * l
  rcases hA with ⟨rfl, rfl, h7⟩ | ⟨rfl, rfl⟩
  · simp [table, not_le.2 h7]
    ring
  · simp [table]
    ring

end AllAtOnce

end SafeAgents

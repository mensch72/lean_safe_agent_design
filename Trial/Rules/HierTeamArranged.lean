import Trial.Rules.HierTeamPlay

/-!
# Several robots with an arrangement: all limits hold at once

The robots arrange beforehand what each of them does in each situation if nothing speaks against it
(`c s i`). The arrangement need not be what they do. It only says what counts as a deviation: a
robot that takes another action than its part is charged by how much this can make a protected
number worse, whatever the others do (`Team.chargeFor`). Protected numbers can be the chance of a
harmful outcome, minus the long-term power, or what an overseer can no longer prevent, each computed
as if all keep to the arrangement. It has to keep them (`Team.Keeps`): if all do their part, the
number does not get worse on average.

* **`rise_le_charges`**: over a play a protected number gets worse on average by at most the sum of
  the mean charges of all robots. This holds for *every* behaviour. So a chance of harm above the
  one of the arrangement never comes without a charge (`harm_le_charges`). Compare the axiom (NRV),
  no responsibility voids, in `Responsibility/Axioms/Axioms.lean`.
* `Team.Careful`: each robot chooses softly, by a score that is its wish `w` minus the charges, each
  with its strength. The wish can be anything: assistance, further limits, or a wrong forecast of
  what the others do.
* **`careful_le`**: then each protected number gets worse over a play on average by at most
  `(U_i + ln n_i)/b_i`, summed over the robots and the choices, where `U_i` is what a robot at most
  gains by its wish if it does not do its part. All limits hold at once, for any number of robots,
  with the same `U_i`. *Reason:* the arranged part itself is never charged.
* **`careful_exactly_one`**: if the wishes read later choices only, there is exactly one such
  behaviour, although the robots choose at the same time.
* `keeps_harmChance`: every arrangement keeps its own chance of harm. **`exists_arrangement`**: some
  arrangement has the least chance of harm that the robots can reach together.
  `keeps_power`: an arrangement keeps the long-term power if no arranged action lowers it on
  average.
* **`play_harm_arranged`**: the same for the rule of the team in `Trial/Rules/HierTeam.lean`, if the
  contribution to harm is counted by the arrangement.

*The price.* The charge looks at the worst that the others can do. A robot is charged for a
deviation that does no harm if the others do their part (`ramp_arranged` in
`Trial/Rules/TeamExamples.lean`), so an arrangement also decides who may do what.

Here all robots have the same model. Robots with different models: `Trial/Rules/RoughTeam.lean`.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)
open HierProposal (meanAct)

namespace Constrained.TeamRule

variable {X Rb A : Type} [Fintype Rb] [DecidableEq Rb] [DecidableEq A] {R : TeamRule X Rb A}

/-- **No score reads the present choices**, neither the robot's own one nor those of the others.

* `X`: the states (implicit)
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `R`: the rule; it satisfies `TeamRule.Ok` where this is needed

The result is a condition. -/
def Blind (R : TeamRule X Rb A) : Prop :=
  ∀ P s q q' i x, R.score P s q i x = R.score P s q' i x

omit [DecidableEq A] in
/-- **If no score reads the present choices, exactly one behaviour follows the rule**, although the
robots choose at the same time.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `X`, `Rb`, `A`, `R`: as in `Blind`
* `hR`: the rule; it satisfies `TeamRule.Ok` where this is needed
* `hb`: no score reads the present choices

The result says that a behaviour follows the rule, and that every other one that does is the same at
all states with a choice. -/
theorem exactly_one_of_blind (hR : R.Ok) (hb : R.Blind) :
    ∃ p, R.Follows p ∧ ∀ p', R.Follows p' → ∀ s, R.moves s → p' s = p s := by
  obtain ⟨p, hp⟩ := exists_follows hR
  refine ⟨p, hp, fun p' hp' => same_of fun s hs hl => ?_⟩
  have h1 : R.SolvesAt (together p) s (p' s) := (hp' s hs).congr hR hp'.laws hp.laws hs
    fun s' h1 h2 => (hl s' h1 h2).symm
  have h2 := hp s hs
  refine funext fun i => lawsOn_ext (h1.1 i) (h2.1 i) fun x hx => ?_
  have hx' := Finset.mem_toList.1 hx
  rw [h1.2 i x hx', h2.2 i x hx', hb _ s (p' s) (p s) i x]
  exact congrArg _ (sum_congr rfl fun y _ => by rw [hb _ s (p' s) (p s) i y])

end Constrained.TeamRule

namespace Team

variable {H A Rb Act B Γ Θ ι : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]

/-- **The charge for a deviation from the arrangement**: how much this action, in place of the
robot's arranged part, can make a protected number worse on average, whatever the others do.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed
* `c`: the arrangement: what each robot does in each situation
* `f`: the protected number
* `s`: the situation; it is one with a choice where this is needed
* `i`: the robot
* `x`: its action

The result is a number. -/
noncomputable def chargeFor (T : Team H A Rb Act B Γ Θ ι St) (c : Sit ι St → Rb → Act)
    (f : Sit ι St → ℝ) (s : Sit ι St) (i : Rb) (x : Act) : ℝ :=
  chargeArranged (T.menu s) (T.hier.after f s) (c s) i x

/-- **An arrangement keeps a number**: if all do their part, the number does not get larger on
average.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed
* `c`: the arrangement: what each robot does in each situation
* `f`: the protected number

Its fields are the conditions. -/
structure Keeps (T : Team H A Rb Act B Γ Θ ι St) (c : Sit ι St → Rb → Act) (f : Sit ι St → ℝ) :
    Prop where
  /-- the arranged actions are on the menus -/
  onMenu : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i
  /-- the number does not get larger on average where people act or chance decides -/
  hand : ∀ s μ, T.hier.base.hand s = some μ → Meas.expect μ f ≤ f s
  /-- the number does not get larger on average if all robots do their part -/
  move : ∀ s, T.hier.Moves s → T.hier.after f s (c s) ≤ f s

section General

variable {p : Sit ι St → Rb → Act → ℝ} {c : Sit ι St → Rb → Act} {f : Sit ι St → ℝ}

/-- **One choice**: a protected number gets worse on average by at most the sum of the mean charges.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `c`, `f`, `s`: as in `chargeFor`
* `p`: the behaviour of all robots (implicit)
* `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `hp`: it consists of probabilities
* `hf`: the arrangement keeps the protected number
* `hs`: it is one with a choice

The result is an inequality. -/
theorem mean_after_le (hT : T.Ok) (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hf : T.Keeps c f) {s : Sit ι St} (hs : T.hier.Moves s) :
    meanAct (T.hier.base.menuAt s) (together p s) (T.hier.after f s) ≤
      f s + ∑ i, ∑ x ∈ T.menu s i, p s i x * T.chargeFor c f s i x := by
  have h1 := mean_le_arranged (T.hier.after f s) (hp s hs)
    (Fintype.mem_piFinset.2 (hf.onMenu s hs))
  have h2 : meanAct (T.hier.base.menuAt s) (together p s) (T.hier.after f s) =
      ∑ a ∈ Fintype.piFinset (T.menu s), joint (p s) a * T.hier.after f s a := by
    rw [hT.menu s hs]
    rfl
  rw [h2]
  exact h1.trans (add_le_add_left (hf.move s hs) _)

/-- **No harm without a charge**: over a play a protected number gets worse on average by at most
the sum of the mean charges of all robots, whatever they do.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `p`: the behaviour of all robots (implicit)
* `c`: the arrangement: what each robot does in each situation (implicit)
* `f`: the protected number (implicit)
* `hp`: it consists of probabilities
* `hf`: the arrangement keeps the protected number
* `s`: the situation; it is one with a choice where this is needed

The result is an inequality. -/
theorem rise_le_charges (hT : T.Ok) (hS : T.hier.Sound)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s)) (hf : T.Keeps c f) (s : Sit ι St) :
    T.hier.endMean f (together p) s ≤ f s + T.hier.playSum
      (fun s _ => ∑ i, ∑ x ∈ T.menu s i, p s i x * T.chargeFor c f s i x) (together p) s :=
  OpenHier.endMean_le_choice hT.hier hS (fun s hs => hT.laws hs (hp s hs))
    (fun _ _ _ => le_rfl) hf.hand (fun _ hs => mean_after_le hT hp hf hs) s

/-- If the mean charge of robot `i` is at most `C i` at each choice, a protected number gets worse
over a play on average by at most the sum of the `C i` for each choice.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `p`, `c`, `f`, `hT`, `hS`, `hp`, `hf`, `s`: as in `rise_le_charges`
* `C`, `hC0`, `hC`: a bound for the mean charge of each robot at each choice, not negative
* `k`, `hk`: the number of choices that are still to come at most

The result is an inequality. -/
theorem rise_le_budgets (hT : T.Ok) (hS : T.hier.Sound)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s)) (hf : T.Keeps c f) {C : Rb → ℝ}
    (hC0 : ∀ i, 0 ≤ C i) (hC : ∀ s, T.hier.Moves s → ∀ i,
      ∑ x ∈ T.menu s i, p s i x * T.chargeFor c f s i x ≤ C i)
    {k : Sit ι St → ℕ} (hk : T.hier.Choices k) (s : Sit ι St) :
    T.hier.endMean f (together p) s ≤ f s + k s * ∑ i, C i := by
  have hP : T.hier.Laws (together p) := fun s hs => hT.laws hs (hp s hs)
  refine (rise_le_charges hT hS hp hf s).trans (add_le_add_right (OpenHier.playSum_le hT.hier hS
    hP hk (sum_nonneg fun i _ => hC0 i) (fun s hs => ?_) s) _)
  exact (OpenHier.meanAct_const (hP s hs) _).le.trans (sum_le_sum fun i _ => hC s hs i)

end General

section Careful

variable {J : Type} [Fintype J] {p : Sit ι St → Rb → Act → ℝ} {c : Sit ι St → Rb → Act}
  {f : J → Sit ι St → ℝ} {b : Rb → J → ℝ} {w : Sit ι St → Rb → Act → ℝ}

/-- **A careful behaviour**: each robot chooses softly by its wish minus the weighted charges for
all protected numbers.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `J`, `[Fintype J]`: the names of the protected numbers, finitely many
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed
* `c`: the arrangement: what each robot does in each situation
* `f`: the protected numbers
* `b`: the strength of the limit of each robot for each number; not negative, and positive for the
  number in question
* `w`: what each robot likes about its actions
* `p`: the behaviour of all robots

The result is a condition on the behaviour. -/
def Careful (T : Team H A Rb Act B Γ Θ ι St) (c : Sit ι St → Rb → Act) (f : J → Sit ι St → ℝ)
    (b : Rb → J → ℝ) (w : Sit ι St → Rb → Act → ℝ) (p : Sit ι St → Rb → Act → ℝ) : Prop :=
  ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s) ∧ ∀ i, ∀ x ∈ T.menu s i,
    p s i x = Real.exp (w s i x - ∑ j, b i j * T.chargeFor c (f j) s i x) /
      ∑ y ∈ T.menu s i, Real.exp (w s i y - ∑ j, b i j * T.chargeFor c (f j) s i y)

omit [DecidableEq Act] in
/-- The mean charge of a careful robot for one of the protected numbers is at most `(U + ln n)/b`.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `J`, `[Fintype J]`, `p`, `c`, `f`, `b`, `w`: as in `Careful`
* `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `h`: the behaviour is careful
* `hb`, `hj`: the strength of the limit of each robot for each number; not negative, and positive
  for the number in question
* `i`: the robot (implicit)
* `j`: the number in question (implicit)
* `s`: the situation; it is one with a choice where this is needed (implicit)
* `hs`: it is one with a choice
* `hc`: the arranged actions are on the menus
* `U`, `hU`: how much more another action is liked at most than the arranged one
* `n`, `hn`: the number of actions of each robot, at most

The result is an inequality. -/
theorem Careful.mean_charge_le (hT : T.Ok) (h : T.Careful c f b w p) (hb : ∀ i j, 0 ≤ b i j)
    {i : Rb} {j : J} (hj : 0 < b i j) {s : Sit ι St} (hs : T.hier.Moves s)
    (hc : c s i ∈ T.menu s i) {U : ℝ} (hU : ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U)
    {n : ℕ} (hn : (T.menu s i).card ≤ n) :
    ∑ x ∈ T.menu s i, p s i x * T.chargeFor c (f j) s i x ≤ (U + Real.log n) / b i j := by
  classical
  have h0 : ∀ j', T.chargeFor c (f j') s i (c s i) = 0 := fun j' =>
    chargeArranged_self _ (fun i => hT.menu_nonempty hs i) (c s) i
  have hs' : ∀ x, w s i x - ∑ j', b i j' * T.chargeFor c (f j') s i x =
      w s i x - ∑ j' ∈ univ.erase j, b i j' * T.chargeFor c (f j') s i x -
        b i j * T.chargeFor c (f j) s i x := fun x => by
    rw [← Finset.add_sum_erase univ (fun j' => b i j' * T.chargeFor c (f j') s i x) (mem_univ j)]
    ring
  refine soft_charge_le (w := fun x => w s i x -
    ∑ j' ∈ univ.erase j, b i j' * T.chargeFor c (f j') s i x) ((h s hs).1 i) hj (fun x hx => ?_)
    hc (h0 j) (fun x hx => ?_) hn
  · rw [(h s hs).2 i x hx, hs' x]
    exact congrArg _ (sum_congr rfl fun y _ => by rw [hs' y])
  · have h1 : 0 ≤ ∑ j' ∈ univ.erase j, b i j' * T.chargeFor c (f j') s i x :=
      sum_nonneg fun j' _ => mul_nonneg (hb i j') (chargeArranged_nonneg _ _ _ _ _)
    have h2 : ∑ j' ∈ univ.erase j, b i j' * T.chargeFor c (f j') s i (c s i) = 0 :=
      sum_eq_zero fun j' _ => by rw [h0, mul_zero]
    simp only [h2]
    linarith [hU x hx]

/-- **All limits hold at once**: if all robots are careful, each protected number gets worse over a
play on average by at most `(U i + ln (n i))/b i j`, summed over the robots and the choices.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `J`, `[Fintype J]`: the names of the protected numbers, finitely many
* `p`: the behaviour of all robots (implicit)
* `c`: the arrangement: what each robot does in each situation (implicit)
* `f`: the protected numbers (implicit)
* `b`, `hb`, `hj`: the strength of the limit of each robot for each number; not negative, and
  positive for the number in question
* `w`: what each robot likes about its actions (implicit)
* `h`: the behaviour is careful
* `j`: the number in question (implicit)
* `hf`: the arrangement keeps the protected number
* `U`, `hU0`, `hU`: how much more another action is liked at most than the arranged one
* `n`, `hn`: the number of actions of each robot, at most
* `k`, `hk`: the number of choices that are still to come at most
* `s`: the situation; it is one with a choice where this is needed

The result is an inequality. -/
theorem careful_le (hT : T.Ok) (hS : T.hier.Sound) (h : T.Careful c f b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j) (hf : T.Keeps c (f j)) {U : Rb → ℝ}
    (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    {k : Sit ι St → ℕ} (hk : T.hier.Choices k) (s : Sit ι St) :
    T.hier.endMean (f j) (together p) s ≤
      f j s + k s * ∑ i, (U i + Real.log (n i)) / b i j :=
  rise_le_budgets hT hS (fun s hs => (h s hs).1) hf
    (fun i => div_nonneg (add_nonneg (hU0 i) (Real.log_natCast_nonneg _)) (hj i).le)
    (fun s hs i => h.mean_charge_le hT hb (hj i) hs (hf.onMenu s hs i) (hU s hs i) (hn s hs i)) hk s

omit [DecidableEq Act] in
/-- **Exactly one careful behaviour exists** if the wishes read later choices only, up to what the
robots do where there is no choice.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `J`, `[Fintype J]`: the names of the protected numbers, finitely many
* `c`: the arrangement: what each robot does in each situation
* `f`: the protected numbers
* `b`: the strength of the limit of each robot for each number; not negative, and positive for the
  number in question
* `w`: what each robot likes about its actions; it can depend on what all do later (implicit)
* `hw`: the wish reads later choices only

The result says that a behaviour is careful, and that every other one that is careful is the same in
all situations with a choice. -/
theorem careful_exactly_one (hT : T.Ok) (c : Sit ι St → Rb → Act) (f : J → Sit ι St → ℝ)
    (b : Rb → J → ℝ) {w : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → Rb → Act → ℝ}
    (hw : ∀ P P', T.hier.Laws P → T.hier.Laws P' → ∀ s, T.hier.Moves s →
      (∀ s', T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s → P s' = P' s') →
        ∀ i, ∀ x ∈ T.menu s i, w P s i x = w P' s i x) :
    ∃ p, T.Careful c f b (w (together p)) p ∧
      ∀ p', T.Careful c f b (w (together p')) p' → ∀ s, T.hier.Moves s → p' s = p s := by
  let R : TeamRule (Sit ι St) Rb Act :=
    { rank := T.hier.base.rank
      moves := T.hier.Moves
      menu := T.menu
      score := fun P s _ i x => w P s i x - ∑ j, b i j * T.chargeFor c (f j) s i x }
  have laws : ∀ P, R.whole.Laws P → T.hier.Laws P := fun P hP s hs => by
    rw [hT.menu s hs]
    exact hP s hs
  have hR : R.Ok := ⟨fun s hs i => hT.menu_nonempty hs i, fun P P' hP hP' s hs hl _ _ i x hx =>
    congrArg (· - _) (hw P P' (laws P hP) (laws P' hP') s hs hl i x hx),
    fun _ _ _ _ _ _ _ => continuousOn_const⟩
  exact TeamRule.exactly_one_of_blind hR fun _ _ _ _ _ _ => rfl

end Careful

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] in
/-- Robots with the same harmful outcomes have the same chance of harm.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team; it is well formed, and its laws are probabilities, where this is needed (implicit)
* `i`: the robot (implicit)
* `o`: a robot whose harmful outcomes, or whose overseer, are those of all robots in question
  (implicit)
* `h`: both robots have the same harmful outcomes

The result is an equation. -/
theorem harmChance_congr {i o : Rb} (h : (T.robot i).harmful = (T.robot o).harmful) :
    (T.robot i).harmChance = (T.robot o).harmChance := by
  unfold HierProposal.harmChance
  rw [h]
  rfl

/-- Under an arrangement the chance of harm in a situation is the mean of this chance after the
arranged joint action.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `c`, `i`, `s`: as in `chargeFor`
* `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `hc`: the arranged actions are on the menus
* `hs`: it is one with a choice

The result is an equation. -/
theorem harmChance_arranged (hT : T.Ok) {c : Sit ι St → Rb → Act}
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i) (i : Rb) {s : Sit ι St}
    (hs : T.hier.Moves s) : (T.robot i).harmChance (arranged c) s =
      T.hier.after ((T.robot i).harmChance (arranged c)) s (c s) := by
  have h1 := OpenHier.endMean_move (N := T.hier) hT.hier
    (fun s => if (T.robot i).harmful s then 1 else 0) (arranged c) hs
  have h2 : (T.robot i).harmChance (arranged c) = T.hier.endMean
    (fun s => if (T.robot i).harmful s then 1 else 0) (arranged c) := rfl
  rw [h2, h1, hT.menu s hs]
  unfold meanAct arranged
  have hcm : c s ∈ Fintype.piFinset (T.menu s) := Fintype.mem_piFinset.2 (hc s hs)
  rw [Finset.sum_eq_single_of_mem _ hcm fun a _ ha => by
    rw [joint_sure, ite_eq_right fun h => ha (funext h), zero_mul]]
  rw [joint_sure, ite_eq_left fun _ => rfl, one_mul]

/-- An arrangement on the menus gives probabilities in every situation.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `c`, `s`: as in `rise_le_charges`
* `hc`: the arranged actions are on the menus
* `hs`: it is one with a choice

The result says that they are probabilities. -/
theorem Ok.laws_arranged (hT : T.Ok) {c : Sit ι St → Rb → Act}
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i) {s : Sit ι St} (hs : T.hier.Moves s) :
    arranged c s ∈ lawsOn (T.hier.base.menuAt s).toList :=
  hT.laws hs (sure_mem (hc s hs))

/-- **Every arrangement keeps its own chance of harm.**

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `c`: the arrangement: what each robot does in each situation (implicit)
* `hc`: the arranged actions are on the menus
* `i`: the robot

The result says that the conditions hold. -/
theorem keeps_harmChance (hT : T.Ok) {c : Sit ι St → Rb → Act}
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i) (i : Rb) :
    T.Keeps c ((T.robot i).harmChance (arranged c)) where
  onMenu := hc
  hand _ _ hμ := (OpenHier.back_hand hT.hier _ _ _ hμ).symm.le
  move _ hs := (harmChance_arranged hT hc i hs).symm.le

/-- **No responsibility void**: whatever the robots do, the chance of harm is at most the one of the
arrangement plus the mean charges of all robots, summed over the play.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `p`: the behaviour of all robots (implicit)
* `hp`: it consists of probabilities
* `c`: the arrangement: what each robot does in each situation (implicit)
* `hc`: the arranged actions are on the menus
* `o`: a robot whose harmful outcomes, or whose overseer, are those of all robots in question
* `s`: the situation; it is one with a choice where this is needed

The result is a bound for the chance of harm. -/
theorem harm_le_charges (hT : T.Ok) (hS : T.hier.Sound) {p : Sit ι St → Rb → Act → ℝ}
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s)) {c : Sit ι St → Rb → Act}
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i) (o : Rb) (s : Sit ι St) :
    (T.robot o).harmChance (together p) s ≤ (T.robot o).harmChance (arranged c) s +
      T.hier.playSum (fun s _ => ∑ i, ∑ x ∈ T.menu s i,
        p s i x * T.chargeFor c ((T.robot o).harmChance (arranged c)) s i x) (together p) s :=
  OpenHier.endMean_le_choice hT.hier hS (fun s hs => hT.laws hs (hp s hs))
    (f := (T.robot o).harmChance (arranged c))
    (fun _ hs he => (OpenHier.back_edge _ _ _ hs he).symm.le) (keeps_harmChance hT hc o).hand
    (fun _ hs => mean_after_le hT hp (keeps_harmChance hT hc o) hs) s

/-- **Harm over a play, by an arrangement**: if every robot of the team follows its rule and vouches
for every choice, with the contribution to harm counted by the arrangement, the chance of harm is at
most the one of the arrangement plus the budgets of all robots, summed over the choices.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[Fintype H]`: finitely many players
* `κ`: the exponent in the measure of what the overseer cannot prevent (implicit)
* `ε`: the floor of the capabilities in it; it is positive where this is needed (implicit)
* `r`: the references for long-term power, one for each robot (implicit)
* `m`: the references for the overseers, one for each robot (implicit)
* `U`, `hU`: what the action that breaks no limit loses in assistance at most, for each robot; not
  negative where this is needed
* `n`: the number of actions of each robot, at most (implicit)
* `p`: the behaviour of all robots (implicit)
* `hp`: it consists of probabilities
* `c`: the arrangement: what each robot does in each situation (implicit)
* `hc`: the arranged actions are on the menus
* `hv`: the robot vouches; over a play the robots in question vouch for every choice
* `hb`: no strength is negative
* `hb0`: the limit in question has a positive strength
* `o`, `ho`: a robot whose harmful outcomes, or whose overseer, are those of all robots in question
* `k`, `hk`: the number of choices that are still to come at most
* `s`: the situation; it is one with a choice where this is needed

The result is a bound for the chance of harm. -/
theorem play_harm_arranged [Fintype H] {κ : ℕ} {ε : ℝ}
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} {U : Rb → ℝ} {n : Rb → ℕ}
    {p : Sit ι St → Rb → Act → ℝ} (hT : T.Ok) (hS : T.hier.Sound)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s)) {c : Sit ι St → Rb → Act}
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (hv : ∀ s, T.hier.Moves s → ∀ i, T.Vouches κ ε (T.harmArranged c) r m U n p s i)
    (hb : ∀ i, NonnegStrengths (T.strengths i)) (hb0 : ∀ i, 0 < (T.strengths i).harm)
    (hU : ∀ i, 0 ≤ U i) {o : Rb} (ho : ∀ i, (T.robot i).harmful = (T.robot o).harmful)
    {k : Sit ι St → ℕ} (hk : T.hier.Choices k) (s : Sit ι St) :
    (T.robot o).harmChance (together p) s ≤ (T.robot o).harmChance (arranged c) s +
      k s * ∑ i, T.budget U n i / (T.strengths i).harm := by
  have hP : T.hier.Laws (together p) := fun s hs => hT.laws hs (hp s hs)
  have h0 : 0 ≤ ∑ i, T.budget U n i / (T.strengths i).harm := sum_nonneg fun i _ =>
    div_nonneg (budget_nonneg (hb i).alpha (hU i) n) (hb0 i).le
  refine (harm_le_charges hT hS hp hc o s).trans (add_le_add_right (OpenHier.playSum_le hT.hier hS
    hP hk h0 (fun s hs => (OpenHier.meanAct_const (hP s hs) _).le.trans
      (sum_le_sum fun i _ => ?_)) s) _)
  refine (hv s hs i).mean_part_le (hb i).alpha (hp s hs) (hb0 i) fun x _ => ?_
  have h3 := mul_nonneg ((hb i).power (r i (together p) s))
    (le_max_left 0 (r i (together p) s - T.ownQ (together p) s (p s) i x))
  have h4 := mul_nonneg (hb i).aspire (le_max_left 0 ((T.robot i).enough s -
    meanIf (T.menu s) (p s) i x ((T.robot i).reach (together p) s)))
  have h5 := mul_nonneg (hb i).steer (le_max_left 0 (meanIf (T.menu s) (p s) i x
    ((T.robot i).unpreventedAfter κ ε (together p) s) - m i (together p) s))
  unfold cost harmArranged chargeFor
  rw [harmChance_congr (ho i)]
  linarith

/-- **Some arrangement has the least chance of harm** that the robots can reach together.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`: the team; it is well formed, and its laws are probabilities, where this is needed
* `[Nonempty Act]`: there is an action
* `o`: a robot whose harmful outcomes, or whose overseer, are those of all robots in question

The result says that such an arrangement exists. -/
theorem exists_arrangement [Nonempty Act] (hT : T.Ok) (o : Rb) : ∃ c : Sit ι St → Rb → Act,
    (∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i) ∧
      ∀ s, (T.robot o).harmChance (arranged c) s = (T.robot o).leastHarm s := by
  have h : ∀ s, ∃ c : Rb → Act, T.hier.Moves s →
      c ∈ Fintype.piFinset (T.menu s) ∧ T.table o s c = (T.robot o).leastHarm s := fun s => by
    by_cases hs : T.hier.Moves s
    · obtain ⟨a, ha, e⟩ := exists_leastJoint (T.table o s) (hT.menu_nonempty hs)
      exact ⟨a, fun _ => ⟨ha, e.symm.trans (leastJoint_table hT hs o)⟩⟩
    · exact ⟨fun _ => Classical.arbitrary Act, fun h => absurd h hs⟩
  choose c hc using h
  have hm : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i := fun s hs =>
    Fintype.mem_piFinset.1 (hc s hs).1
  refine ⟨c, hm, OpenHier.hier_induction hT.hier (fun s μ hμ ih => ?_) (fun s hs he => ?_)
    fun s hs ih => ?_⟩
  · have h1 : (T.robot o).harmChance (arranged c) s = _ := OpenHier.back_hand hT.hier _ _ _ hμ
    have h2 : (T.robot o).leastHarm s = _ := OpenHier.back_hand hT.hier _ _ _ hμ
    rw [h1, h2]
    exact Meas.expect_congr ih
  · have h1 : (T.robot o).harmChance (arranged c) s = _ := OpenHier.back_edge _ _ _ hs he
    have h2 : (T.robot o).leastHarm s = _ := OpenHier.back_edge _ _ _ hs he
    rw [h1, h2]
  · rw [harmChance_arranged hT hm o hs, after_later hT hs ih (hc s hs).1]
    exact (hc s hs).2

/-- **An arrangement keeps the long-term power** if at no choice the arranged joint action lowers it
on average. (Protected is minus the power.)

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`, `hS`, `c`, `hc`: as in `harm_le_charges`
* `hη`: `η` is positive
* `h`: no arranged joint action lowers the long-term power on average

The result says that the conditions hold. -/
theorem keeps_power [Fintype H] [Nonempty H] (hT : T.Ok) (hS : T.hier.Sound)
    (hη : 0 < T.hier.par.η) {c : Sit ι St → Rb → Act}
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (h : ∀ s, T.hier.Moves s →
      T.hier.L (arranged c) s ≤ T.hier.after (T.hier.L (arranged c)) s (c s)) :
    T.Keeps c fun s => -T.hier.L (arranged c) s where
  onMenu := hc
  hand s μ hμ := by
    have h1 := OpenHier.L_hand_le hT.hier hS hη (fun s hs => hT.laws_arranged hc hs) s μ hμ
    have h2 : Meas.expect μ (fun s => -T.hier.L (arranged c) s) =
        -Meas.expect μ (T.hier.L (arranged c)) := by
      simpa using Meas.expect_smul_fun μ (-1 : ℝ) (T.hier.L (arranged c))
    linarith
  move s hs := by
    have h1 := OpenHier.after_neg (N := T.hier) (T.hier.L (arranged c)) s (c s)
    linarith [h s hs]

end Team

end SafeAgents

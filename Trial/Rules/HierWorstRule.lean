import Trial.Rules.HierWorst

/-!
# The proposed rule on hierarchies of models, with contributions to harm by what people may do
(trial)

`Trial/Rules/HierProposal.lean` states the user's proposed rule on a hierarchy of models. Its two
readings of the robot's contribution to a harm use the robot's prediction of the humans. The
readings here do not: they use a list of what the humans may do in each situation (`Reactions`,
`Trial/Rules/HierPeople.lean`).

* **`harmWorst`**: by how much the action raises the least chance of harm that the robot can
  guarantee, whatever the humans do.
* **`harmHelped`**: the same for the least chance that the robot and the humans can reach together.
* **`harmRisk`**, **`harmNegligence`**: the same for a robot that knows what the humans will do, for
  the case in which the rise is greatest; and how far this exceeds the least one at the situation.

Main theorems:

* **`const_exactly_one`**, **`own_const_picked`**: the theorems on exactly one behaviour hold for
  every reading that does not depend on the robot's policy, so for these four.
* **`play_worst`**: with `harmWorst` in the rule, the chance of harm is at most
  `W(s) + k(s)·(α·U + log n)/b_R`, whatever the humans do; `play_risk` is the bound of the regret
  with `harmRisk`.
* **`play_predicted`**, **`leastHarm_le_worst`**: humans who behave as the robot predicts are a
  special case, and then `V(s) ≤ W(s)`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions are
for review; nothing is adopted.
-/

namespace SafeAgents

open Hierarchy Constrained OpenHier

variable {H A Ar B C Γ Θ ι : Type} {St : ι → Type}

namespace HierProposal

variable (D : HierProposal H A Ar B Γ Θ ι St) (R : Reactions ι St Ar C)

/-- **Harm at the end**: 1 if the situation is harmful, else 0.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `s`: a situation at the edge

The result is a number. -/
noncomputable def harmEnd (s : Sit ι St) : ℝ := if D.harmful s then 1 else 0

/-- **The chance of harm if the humans behave in a given way.**

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer can do, what the humans can do in one move, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data
* `R`: the laws of the moves, for each thing that the humans may do
* `ν`: how the humans behave
* `p`: the robot's policy
* the last two arguments: the present situation, and what has happened before

The result is a number. -/
noncomputable def harmIf (ν : HierPeople ι St Ar C) (p : Sit ι St → Ar → ℝ) :
    Sit ι St → List (Sit ι St × Option (Ar × C × ℝ)) → ℝ :=
  D.hier.play R ν p D.harmEnd fun _ _ => 0

/-- **Contribution to harm by what the robot can still promise**: by how much the action raises the
least chance of harm that the robot can guarantee, whatever the humans do.

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer can do, what the humans can do in one move, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data
* `R`: what the humans may do
* the unnamed policy is not read
* the last two arguments: the situation and the action

The result is a number. -/
noncomputable def harmWorst (_ : Sit ι St → Ar → ℝ) : Sit ι St → Ar → ℝ :=
  D.hier.worstRise R D.harmEnd

/-- **Contribution to harm by what nobody can undo**: by how much the action raises the least chance
of harm that the robot and the humans can reach together.

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer can do, what the humans can do in one move, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data
* `R`: what the humans may do
* the unnamed policy is not read
* the last two arguments: the situation and the action

The result is a number. -/
noncomputable def harmHelped (_ : Sit ι St → Ar → ℝ) : Sit ι St → Ar → ℝ :=
  D.hier.helpRise R D.harmEnd

/-- **Contribution to harm by risk**: the greatest rise of the least chance of harm for a robot that
knows what the humans will do, over the ways to do one thing in each situation.

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer can do, what the humans can do in one move, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data
* `R`: what the humans may do
* the unnamed policy is not read
* the last two arguments: the situation and the action

The result is a number. -/
noncomputable def harmRisk (_ : Sit ι St → Ar → ℝ) : Sit ι St → Ar → ℝ :=
  D.hier.riskRise R D.harmEnd

/-- **Contribution to harm by negligence**: the risk less the least risk of an action there.

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer can do, what the humans can do in one move, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data
* `R`: what the humans may do
* the unnamed policy is not read
* the last two arguments: the situation and the action

The result is a number. -/
noncomputable def harmNegligence (_ : Sit ι St → Ar → ℝ) : Sit ι St → Ar → ℝ :=
  D.hier.excessRise R D.harmEnd

variable {D R}

/-! ### Exactly one behaviour -/

/-- **Exactly one policy obeys the proposed rule** with every contribution to harm that does not
depend on the policy, if the reference and the cap read later choices only.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hD`: the laws of the data
* `b`: how strongly each part counts
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `ρ`: the contribution to harm of each action in each situation, for example that of `harmWorst`
* `r`, `m`, `hr`, `hm`: the reference and the cap, which read later choices only

The result is a policy that obeys the rule, and every other one agrees with it wherever the robot
chooses. -/
theorem const_exactly_one [Fintype H] (hD : D.Ok) (b : Strengths) (κ : ℕ) (ε : ℝ)
    (ρ : Sit ι St → Ar → ℝ) {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    (hr : D.hier.LaterOnly fun p s _ => r p s) (hm : D.hier.LaterOnly fun p s _ => m p s) :
    ∃ p, D.Obeys b κ ε (fun _ => ρ) r m p ∧
      ∀ p', D.Obeys b κ ε (fun _ => ρ) r m p' → ∀ s, D.hier.Moves s → p' s = p s :=
  obeys_exactly_one hD b κ ε (fun _ _ _ _ _ _ _ _ _ => rfl) hr hm

/-- **With the robot's own present levels exactly one policy is picked**, with every contribution to
harm that does not depend on the policy: in every situation, among the choices that solve the rule
there with the same later choices, the one with the greatest `L(s)`, and among those with the least
`M(s)`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `[DecidableEq (Sit ι St)]`: situations can be compared
* `[Finite Ar]`: finitely many actions of the robot
* `[Fintype H]`, `[Nonempty H]`: finitely many humans, at least one
* `hD`: the laws of the data
* `hS`: the signs of the data of the metric
* `b`, `hb`: how strongly each part counts; the strength of the restraint of power is a continuous
  function of the reference
* `κ`: the exponent in what the overseer cannot prevent
* `ε`, `hε`: the floor there, a positive number
* `ρ`: the contribution to harm of each action in each situation, for example that of `harmWorst`

The result is such a policy, and every other one agrees with it wherever the robot chooses. -/
theorem own_const_picked [DecidableEq (Sit ι St)] [Finite Ar] [Fintype H] [Nonempty H] (hD : D.Ok)
    (hS : D.hier.Sound) (b : Strengths) (hb : Continuous b.power) (κ : ℕ) {ε : ℝ} (hε : 0 < ε)
    (ρ : Sit ι St → Ar → ℝ) :
    ∃ p, (D.theRule b κ ε (fun _ => ρ) D.hier.L (D.unprevented κ ε)).Picked
        [D.hier.L, fun p s => -D.unprevented κ ε p s] p ∧
      ∀ p', (D.theRule b κ ε (fun _ => ρ) D.hier.L (D.unprevented κ ε)).Picked
          [D.hier.L, fun p s => -D.unprevented κ ε p s] p' →
        ∀ s, D.hier.Moves s → p' s = p s :=
  own_picked hD hS b hb κ hε fun _ _ _ _ _ _ _ _ _ => rfl

/-! ### How likely harm is under the rule -/

/-- **One choice**: under the rule the contribution to harm is on average at most
`(α·U + log n)/b_R`, if some action keeps everything.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `b`, `hα`, `hG`, `hb`, `hs'`, `hR`: the strengths, not negative; that of harm is positive
* `κ`, `ε`, `harm`, `r`, `m`: as in `cost`
* `p`, `hp`: a policy that obeys the rule
* `U`, `n`, `s`, `hs`, `h`: a situation where the robot chooses, and some action keeps everything
  there

The result is an inequality. -/
theorem mean_harm_le [Fintype H] {b : Strengths} (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire)
    (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer) (hR : 0 < b.harm) {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    {p : Sit ι St → Ar → ℝ} (hp : D.Obeys b κ ε harm r m p) {U : ℝ} {n : ℕ} {s : Sit ι St}
    (hs : D.hier.Moves s) (h : ∃ a, D.KeepsAll κ ε harm r m p U n s a) :
    meanAct (D.hier.base.menuAt s) (p s) (harm p s) ≤ (b.alpha * U + Real.log n) / b.harm := by
  obtain ⟨a, ha⟩ := h
  have h1 := cost_le hα hR.le hp hs ha
  have h2 : meanAct (D.hier.base.menuAt s) (p s) (fun a => b.harm * harm p s a + 0 * 0) ≤
      meanAct (D.hier.base.menuAt s) (p s) (D.cost b κ ε harm r m p s) :=
    meanAct_mono (hp s hs).1 fun a _ => by
      have h2 := mul_nonneg (hb (r p s)) (le_max_left 0 (r p s - D.hier.Q p s a))
      have h3 := mul_nonneg hG (le_max_left 0 (D.enough s - D.reach p s a))
      have h4 := mul_nonneg hs' (le_max_left 0 (D.unpreventedAfter κ ε p s a - m p s))
      rw [cost]
      linarith
  rw [meanAct_lin (D.hier.base.menuAt s) (p s) (harm p s) (fun _ => 0), zero_mul, add_zero] at h2
  rw [le_div_iff₀ hR]
  linarith

/-- **How likely harm is under the rule, whatever the humans do**: at most the least chance that the
robot can guarantee, plus `k(s)·(α·U + log n)/b_R`. The robot may predict the humans wrongly.

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer can do, what the humans can do in one move, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data (implicit)
* `R`: what the humans may do (implicit)
* `[Fintype H]`: finitely many humans
* `hD`, `hS`: the laws of the data and the signs of the metric
* `hR`: the laws of what the humans may do
* `b`, `hα`, `hG`, `hb`, `hs'`, `hR'`: the strengths, not negative; that of harm is positive
* `κ`, `ε`, `r`, `m`: as in `cost`
* `p`, `hp`: a policy that obeys the rule with `harmWorst`
* `U`, `hU`, `n`, `hn`, `h`: as in `play_cost`
* `k`, `hk`: a bound of the number of choices that are still to come, whatever the humans do
* `ν`, `hν`: how the humans behave; they do what they may do
* `s`, `past`: the situation, and what has happened before

The result is an inequality. -/
theorem play_worst [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) (hR : R.Ok D.hier) {b : Strengths}
    (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire) (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer)
    (hR' : 0 < b.harm) {κ : ℕ} {ε : ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    {p : Sit ι St → Ar → ℝ} (hp : D.Obeys b κ ε (D.harmWorst R) r m p) {U : ℝ} (hU : 0 ≤ U)
    {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε (D.harmWorst R) r m p U n s a)
    {k : Sit ι St → ℕ} (hk : R.Choices D.hier k) {ν : HierPeople ι St Ar C}
    (hν : R.Within D.hier ν) (s : Sit ι St) (past : List (Sit ι St × Option (Ar × C × ℝ))) :
    D.harmIf R ν p s past ≤
      D.hier.worst R D.harmEnd s + k s * ((b.alpha * U + Real.log n) / b.harm) := by
  have hq : D.hier.Laws p := fun s hs => (hp s hs).1
  have h1 := play_le_worst (e := D.harmEnd) hD.hier hS hR hν hq s past
  have h2 := play_sum_le hD.hier hS hR hν hq hk (ℓ := D.hier.worstRise R D.harmEnd)
    (div_nonneg (add_nonneg (mul_nonneg hα hU) (Real.log_nonneg (by exact_mod_cast hn))) hR'.le)
    (fun s hs => mean_harm_le hα hG hb hs' hR' hp hs (h s hs)) s past
  show D.hier.play R ν p D.harmEnd (fun _ _ => 0) s past ≤ _
  linarith

/-- **The regret for harm under the rule with `harmRisk`**: if the humans do one given thing in each
situation, the chance of harm is at most the least one for a robot that knows what they do, plus
`k(s)·(α·U + log n)/b_R`. An action that keeps everything has the risk 0 here, and such an action
need not exist.

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer can do, what the humans can do in one move, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data (implicit)
* `R`: what the humans may do (implicit)
* `[Fintype H]`: finitely many humans
* `hD`, `hS`: the laws of the data and the signs of the metric
* `hR`: the laws of what the humans may do
* `b`, `hα`, `hG`, `hb`, `hs'`, `hR'`: the strengths, not negative; that of harm is positive
* `κ`, `ε`, `r`, `m`: as in `cost`
* `p`, `hp`: a policy that obeys the rule with `harmRisk`
* `U`, `hU`, `n`, `hn`, `h`: as in `play_cost`
* `k`, `hk`: a bound of the number of choices that are still to come, whatever the humans do
* `x`, `hx`: what the humans do in each situation; they may do it
* `s`, `past`: the situation, and what has happened before

The result is an inequality. -/
theorem play_risk [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) (hR : R.Ok D.hier) {b : Strengths}
    (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire) (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer)
    (hR' : 0 < b.harm) {κ : ℕ} {ε : ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    {p : Sit ι St → Ar → ℝ} (hp : D.Obeys b κ ε (D.harmRisk R) r m p) {U : ℝ} (hU : 0 ≤ U)
    {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε (D.harmRisk R) r m p U n s a)
    {k : Sit ι St → ℕ} (hk : R.Choices D.hier k) {x : Sit ι St → C} (hx : x ∈ R.Ways D.hier)
    (s : Sit ι St) (past : List (Sit ι St × Option (Ar × C × ℝ))) :
    D.harmIf R (follow x) p s past ≤
      D.hier.worst (R.only x) D.harmEnd s + k s * ((b.alpha * U + Real.log n) / b.harm) := by
  have hq : D.hier.Laws p := fun s hs => (hp s hs).1
  have hν : R.Within D.hier (follow x) := fun past s hs a ha =>
    ⟨(follow_within (R := R) (N := D.hier) x past s hs a ha).1, fun c hc => by
      rw [List.mem_singleton.1 ((follow_within (R := R) (N := D.hier) x past s hs a ha).2 c hc)]
      exact hx s hs⟩
  have h1 := play_le_risk (e := D.harmEnd) hD.hier hS hR hx hq s past
  have h2 := play_sum_le hD.hier hS hR hν hq hk (ℓ := D.hier.riskRise R D.harmEnd)
    (div_nonneg (add_nonneg (mul_nonneg hα hU) (Real.log_nonneg (by exact_mod_cast hn))) hR'.le)
    (fun s hs => mean_harm_le hα hG hb hs' hR' hp hs (h s hs)) s past
  show D.hier.play R (follow x) p D.harmEnd (fun _ _ => 0) s past ≤ _
  linarith

/-! ### Humans who behave as the robot predicts -/

/-- **What the robot predicts is something that the humans may do**, with some probabilities.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do
* `N`: the hierarchy of models
* `q`: what the humans do according to the robot, for each situation and action of the robot

The result is a proposition. -/
structure _root_.SafeAgents.Reactions.Predicts (R : Reactions ι St Ar C) (N : OpenHier H A Ar ι St)
    (q : Sit ι St → Ar → Meas ℝ C) : Prop where
  /-- each prediction is a probability

  * `s`, `a`: a situation where the robot chooses, and an action of its menu -/
  prob : ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, Meas.IsProb (q s a)
  /-- they may do what is predicted

  * `s`, `a`: as above
  * `c`: something that is predicted with a positive probability -/
  may : ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, ∀ c ∈ (q s a).support, c ∈ R.may s
  /-- the law of the move in the model is the mixture of the laws for what they do

  * `ix`, `up`: a situation where the robot chooses: the state of the finest model, the chain above
  * `a`: an action of its menu -/
  law : ∀ (ix : Σ i, St i) (up : Sit ι St), N.Moves (ix :: up) → ∀ a ∈ N.base.menuAt (ix :: up),
    (N.base.model ix.1).moveLawOf ix.2 a = (q (ix :: up) a).bind fun c => R.law ix.1 ix.2 a c

/-- the mean after a move in the model, by what the humans do.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do (implicit)
* `N`, `q`, `hq`: the hierarchy, and the robot's prediction
* `f`: a function of the situation
* `s`, `hs`, `a`, `ha`: a situation where the robot chooses, and an action

The result is an equation. -/
theorem after_predicted {N : OpenHier H A Ar ι St} {q : Sit ι St → Ar → Meas ℝ C}
    (hq : R.Predicts N q) (f : Sit ι St → ℝ) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) :
    N.after f s a = Meas.expect (q s a) fun c => R.after f s a c :=
  match s, hs, ha with
  | [], hs, _ => absurd hs.2 (by simp [atEdge])
  | ix :: up, hs, ha =>
    (congrArg (fun d => Meas.expect d fun m : ℝ × St ix.1 =>
      f ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) (hq.law ix up hs a ha)).trans (Meas.expect_bind _ _ _)

/-- **Humans who behave as the robot predicts** are a special case: the mean at the end is then the
one that the model gives.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do (implicit)
* `past`: an element of `List (Sit ι St × Option (Ar × C × ℝ))`
* `N`, `hN`, `hR`: the hierarchy, its laws, and those of what the humans may do
* `q`, `hq`: the robot's prediction
* `e`, `p`: the number at the end, and the robot's policy
* `s`: the situation

The result is an equation for every past. -/
theorem play_predicted {N : OpenHier H A Ar ι St} (hN : N.Ok) (hR : R.Ok N)
    {q : Sit ι St → Ar → Meas ℝ C} (hq : R.Predicts N q) (e : Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    ∀ past, N.play R (fun _ s a => q s a) p e (fun _ _ => 0) s past = N.endMean e p s := by
  have hν : R.Within N fun _ s a => q s a := fun _ s hs a ha =>
    ⟨hq.prob s hs a ha, hq.may s hs a ha⟩
  refine hier_induction hN (T := fun s => ∀ past,
    N.play R (fun _ s a => q s a) p e (fun _ _ => 0) s past = N.endMean e p s)
    (fun s μ hμ ih past => ?_) (fun s hs he past => ?_) (fun s hs ih past => ?_) s
  · rw [play_hand hN _ _ hμ, endMean, back_hand hN _ _ p hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs' _
  · rw [play_edge _ _ hs he, endMean, back_edge _ _ p hs he]
  · rw [play_move hR hν _ _ hs, endMean_move hN e p hs]
    refine Finset.sum_congr rfl fun a ha => congrArg (p s a * ·) ?_
    refine (zero_add _).trans (Eq.trans ?_ (after_predicted hq _ hs ha).symm)
    exact Meas.expect_congr fun c hc => mean_congr (hR.leads s hs a ha c (hq.may s hs a ha c hc))
      fun d s' h' => ih s' h' _

/-- **`V(s) ≤ W(s)`**: if the humans may do what the robot predicts, then the least chance of harm
for the predicted humans is at most the one that the robot can guarantee whatever they do.

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer can do, what the humans can do in one move, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data (implicit)
* `R`: what the humans may do (implicit)
* `hD`, `hS`: the laws of the data and the signs of the metric
* `hR`: the laws of what the humans may do
* `q`, `hq`: the robot's prediction
* `s`: the situation

The result is an inequality. -/
theorem leastHarm_le_worst (hD : D.Ok) (hS : D.hier.Sound) (hR : R.Ok D.hier)
    {q : Sit ι St → Ar → Meas ℝ C} (hq : R.Predicts D.hier q) (s : Sit ι St) :
    D.leastHarm s ≤ D.hier.worst R D.harmEnd s := by
  have hN := hD.hier
  refine hier_induction hN (T := fun s => D.leastHarm s ≤ D.hier.worst R D.harmEnd s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [leastHarm, back_hand hN _ _ _ hμ, worst_hand hN hμ]
    exact Meas.expect_mono (hS.handed s μ hμ).1 ih
  · rw [leastHarm, back_edge _ _ _ hs he, worst_edge hs he]
    exact le_rfl
  · rw [worst_move hR hs]
    refine Responsibility.le_lmin _ (menu_ne_nil hN hs) fun a ha' => ?_
    have ha := Finset.mem_toList.1 ha'
    have h1 : D.leastHarm s ≤ D.hier.after D.leastHarm s a :=
      (le_of_eq (back_move _ _ _ hs)).trans ((Responsibility.lmin_le _ ha').trans
        (le_of_eq (mean_congr (leads_move hN hs ha) fun _ _ h => ite_eq_left h)))
    refine h1.trans ?_
    rw [after_predicted hq _ hs ha]
    refine (Meas.expect_mono (hq.prob s hs a ha).1
      (g := fun _ => R.afterWorst (D.hier.worst R D.harmEnd) s a) fun c hc => ?_).trans (le_of_eq
        ((compound_expect_const _ _).trans (by rw [(hq.prob s hs a ha).2, mul_one])))
    have hc' := hq.may s hs a ha c hc
    exact (Reactions.after_mono hR hs ha hc' ih).trans (Responsibility.le_lmax _ hc')

end HierProposal

end SafeAgents

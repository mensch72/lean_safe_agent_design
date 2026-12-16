import SafeAgents.Models.Domains.Basic
import SafeAgents.Models.Domains.SemiMarkov
import SafeAgents.Power.Axioms.Capability

/-!
# Weak coverage, and the admissible pairs of the Tick and SemiMarkov domains

Weak coverage (ruling 59 (a)) reads the capability (`HumanModel.cap`) under the robot's policy, so
the Tick and the SemiMarkov domain are domains of admissible pairs of a model and a robot policy
(`TickAdm`, `SemiMarkovAdm`), and the SemiMarkov domain on the general layer is `semiMarkovDomain`;
with the inclusions (`IsRound.tickAdm`, `TickAdm.toSemiMarkov`, `IsRound.semiMarkovAdm`) and the
lemmas on the capability that they use. The clauses of the domains are in
`SafeAgents/Models/Domains/Tick.lean` and `SafeAgents/Models/Domains/SemiMarkov.lean`.

Moved from `Trial/Power/TickDomain.lean` and `Trial/Power/SemiMarkovDomain.lean` in Phase A, step 1
(`notes/phase-a-move.md`), with names, statements, proofs and documentation comments unchanged.
Specification: `notes/tick-domain.md`, Section 2, and `notes/semi-markov-domain.md`, Sections 5 and
8.1.
-/

namespace SafeAgents

/- `S`: the signature; `Γ`: the goal labels (also the aims); `X`: the states; `K`: the scalars;
`D`: the laws of waiting times (each docstring lists those it uses). -/
variable {S : GameSig} {Γ X K D : Type}

/-! ### The predicate -/

/-- **weak coverage** (ruling 59 (a)): at every start state every counted human has a goal that
is reached with positive probability under the robot's policy `π` and the believed behaviour for
that goal (the capability with the weight 1 and the continuation 0).  In a formula:
`∀ h ∈ humans, ∀ x` with `start x`, `∃ g ∈ 𝒢_h` with `0 < C_h^g(x)` (`HumanModel.cap` with
`w = 1`, `cont = 0`).

* `S`: the signature of the model
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times
* `[Semiring K]`, `[PartialOrder K]`: an ordered semiring of scalars
* `W`: the world model
* `H`: the record, with goal sets over the labels `Γ`
* `π`: the robot's policy (the own policy of the modeller)
* `humans`: the counted humans
* `start`: the start states, as an indicator

The result is that proposition. -/
def WeakCoverage [Semiring K] [PartialOrder K] (W : WorldModel S X K D)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (π : Profile S K) (humans : List S.M)
    (start : X → Bool) : Prop :=
  ∀ h ∈ humans, ∀ x, start x = true → ∃ g, (H.goals h).carrier g ∧
    0 < H.cap W.toEventGameForm (fun _ => 1) π h (fun _ _ => 0) g x

/-- **the admissible pairs of the Tick domain**: a model with witnesses of `IsTick`, and a robot
policy under which weak coverage holds.  In a formula: `∃ r humans start t τ`,
`IsTick W H r humans start t τ ∧ WeakCoverage W H π humans start`.

* `S`: the signature of the model
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `[Ring K]`, `[PartialOrder K]`: an ordered ring of scalars
* `W`: the world model (with the finite family of laws of waiting times)
* `H`: the record, with goal sets over the labels `Γ`
* `π`: the robot's policy

The result is that proposition. -/
def TickAdm [Ring K] [PartialOrder K] (W : WorldModel S X K)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (π : Profile S K) : Prop :=
  ∃ r humans start t τ, IsTick W H r humans start t τ ∧ WeakCoverage W H π humans start

/-! ### The inclusion of the Round domain -/

/-- **coverage gives weak coverage**, for every robot policy: a goal that contains the state has
the capability 1 under every weight (its reach goal has one aim, by the laws of the goal set)

* `S`: the signature of the model
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times
* `[Semiring K]`, `[PartialOrder K]`, `[ZeroLEOneClass K]`, `[NeZero (1 : K)]`: an ordered
  semiring with `0 < 1`
* `W`: the world model
* `H`: the record
* `humans`: the counted humans
* `start`: the start states
* `hc`: coverage (G1): every start state lies in a reach goal of every counted human
* `hg`: the goal set of every counted human satisfies its laws (`GoalSet.WF`)
* `π`: the robot's policy

The result is `WeakCoverage W H π humans start`. -/
theorem Coverage.weak [Semiring K] [PartialOrder K] [ZeroLEOneClass K] [NeZero (1 : K)]
    {W : WorldModel S X K D} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {humans : List S.M}
    {start : X → Bool} (hc : Coverage H humans start) (hg : ∀ h ∈ humans, (H.goals h).WF)
    (π : Profile S K) : WeakCoverage W H π humans start := by
  intro h hh x hx
  obtain ⟨g, hgc, t, hm, ht⟩ := hc h hh x hx
  refine ⟨g, hgc, ?_⟩
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 ((hg h hh).aims_reach g t hgc hm)
  have e : H.cap W.toEventGameForm (fun _ => 1) π h (fun _ _ => 0) g x = 1 := by
    simp [HumanModel.cap, HumanModel.capability, hm, ha, EventGameForm.gac, ht]
  rw [e]
  exact zero_lt_one

/-- **a member of the Round domain with a horizon is admissible with every robot policy**

* `S`: the signature of the model
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `[Ring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[Nontrivial K]`: a nontrivial ordered
  ring
* `W`: the world model
* `H`: the record
* `r`: the robot
* `humans`: the players of a round, in the order of their sub-moves
* `stage`: the number of sub-moves made in the round of each state
* `T`: the time horizon (the number of steps that remain at each state)
* `h`: the model is a member of the Round domain (`IsRound`) with these witnesses
* `hT`: `T` is a horizon of the game form for `stage`
* `π`: the robot's policy

The result is `TickAdm W H π`. -/
theorem IsRound.tickAdm [Ring K] [PartialOrder K] [IsOrderedRing K] [Nontrivial K]
    {W : WorldModel S X K} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M}
    {humans : List S.M} {stage T : X → ℕ} (h : IsRound W H r humans stage)
    (hT : W.toEventGameForm.HasHorizon stage T) (π : Profile S K) : TickAdm W H π :=
  ⟨r, humans, _, _, _, h.toTick hT, h.coverage'.weak h.dataWF.2 π⟩

/-! ### Adding a goal -/

section AddGoal

/-- **the capability of an old goal is unchanged by adding a goal**: the old goal `g` is the
label `some g` of the extended record, with the same capability.

* `S`: the signature of the model
* `Γ`: the goal labels
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times
* `[Semiring K]`: the scalars form a semiring
* `A`: the aim labels
* `H`: the record
* `i`: the mover who gets the new goal
* `m`: the meaning of the new goal
* `v`: its volume
* `σ`: the believed joint policy while `i` aims at the new aim
* `G`: the event game form evaluated
* `w`: the weight of every move
* `π`: the own policy
* `h`: the human whose capability is read
* `cont`: the continuation values at terminal states
* `g`: the old goal label

The result: `(H.addGoal i m v σ).cap G w π h cont (some g) = H.cap G w π h cont g`. -/
theorem HumanModel.cap_addGoal_some [Semiring K] {A : Type}
    (H : HumanModel S (GoalSet Γ A X K) A X K) (i : S.M) (m : Meaning X) (v : K)
    (σ : InfoPolicy S K) (G : EventGameForm S X K D) (w : Move S X → K) (π : Profile S K)
    (h : S.M) (cont : X → ℕ → K) (g : Γ) :
    (H.addGoal i m v σ).cap G w π h cont (some g) = H.cap G w π h cont g := by
  have ha : ∀ a, (H.addGoal i m v σ).aimed G π h (some a) = H.aimed G π h a := fun _ => rfl
  unfold HumanModel.cap
  show (H.addGoal i m v σ).capability G w π h cont ((H.goals h).meaning g)
      (((H.goals h).aims g).map some) = H.capability G w π h cont ((H.goals h).meaning g)
      ((H.goals h).aims g)
  cases (H.goals h).meaning g with
  | reach tg =>
    rcases hl : (H.goals h).aims g with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rfl
    · simp only [List.map_cons, List.map_nil, HumanModel.capability, ha]
    · rfl
  | waypoints cells =>
    simp only [HumanModel.capability, List.map_map]
    rfl

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {W : WorldModel S X K}
  {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M} {humans : List S.M} {start : X → Bool}
  {t τ : X → ℤ}

/- In this section: `[Field K] [LinearOrder K] [IsStrictOrderedRing K]`, an ordered field; `W`
the world model; `H` the record; `r` the robot; `humans` the counted humans; `start` the start
states; `t` the time in the state and `τ` the event times of the Tick domain. -/
omit [IsStrictOrderedRing K] in
/-- **adding a goal keeps weak coverage**: the old goals keep their capabilities

* `S`: the signature of the model
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times
* `[Field K]`, `[LinearOrder K]`: a field with a linear order
* `H`: the record
* `humans`: the counted humans
* `start`: the start states
* `W`: the world model
* `π`: the robot's policy
* `hw`: weak coverage holds for `H`
* `h`: the mover who gets the new goal
* `m`: the meaning of the new goal
* `v`: its volume
* `σ`: the believed joint policy while `h` aims at the new aim

The result is weak coverage for the extended record `H.addGoal h m v σ`. -/
theorem WeakCoverage.addGoal {W : WorldModel S X K D} {π : Profile S K}
    (hw : WeakCoverage W H π humans start) (h : S.M) (m : Meaning X) (v : K)
    (σ : InfoPolicy S K) : WeakCoverage W (H.addGoal h m v σ) π humans start := by
  intro i hi x hx
  obtain ⟨g, hg, hpos⟩ := hw i hi x hx
  refine ⟨some g, hg, ?_⟩
  rw [HumanModel.cap_addGoal_some]
  exact hpos

end AddGoal

/-! ### Weak coverage keeps the paper's metrics finite -/

namespace EventGameForm

section Positivity

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
  {G : EventGameForm S X K D} {σ : StatePolicy S X K} {g : X → Bool}

/- In this section: `[Field K] [LinearOrder K] [IsStrictOrderedRing K]`, an ordered field;
`[WaitWF D]`, the well-formed laws of waiting times; `G` the event game form; `σ` the state
policy; `g` the reach goal, as an indicator of states. -/
/-- **a capability below the start state is not negative**, for weights in `[0, 1]`, a policy
at the draws and a continuation that is not negative

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the event game form
* `σ`: the state policy under which the capability is evaluated
* `g`: the reach goal, as an indicator of states
* `hG`: the game form is well-formed
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of every move
* `hw`: every weight lies in `[0, 1]`
* `cont`: the continuation values at terminal states
* `hc`: every continuation value is `≥ 0`
* `x`: the state below which the capability is taken

The result: `0 ≤ G.gacBelow w σ g cont x` at every state `x`. -/
theorem gacBelow_nonneg (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K}
    (hw : G.UnitWeight w) {cont : X → K} (hc : ∀ x, 0 ≤ cont x) :
    ∀ x, 0 ≤ G.gacBelow w σ g cont x := by
  intro x
  induction hx : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [G.gacBelow_eq hG.rank_lt w σ hσ.onMenu g cont x, expect_moveLawAt]
    refine add_nonneg (by split_ifs <;> simp [hc]) (List.sum_nonneg fun z hz => ?_)
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have hn : 0 ≤ p.2 := (G.moveLaw_isSubProb hG hσ x).1 p hp
    by_cases h0 : p.2 = 0
    · simp [h0]
    have hmv := G.moveLaw_charges hσ.onMenu ⟨p.2, hp, h0⟩
    have hwm := hw p.1 hmv.2.1
    refine mul_nonneg (mul_nonneg hn hwm.1) ?_
    split_ifs
    · exact zero_le_one
    · have hr : G.rank p.1.dst < G.rank x := hmv.1 ▸ hG.rank_lt p.1 hmv.2.1
      exact ih _ (hx ▸ hr) _ rfl

/-- **a capability with positive weights is positive where the reach probability is**: below
the start state, under a policy at the draws, with weights in `(0, 1]` and the
continuation 0

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the event game form
* `σ`: the state policy
* `g`: the reach goal, as an indicator of states
* `hG`: the game form is well-formed
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of every move
* `hw`: every weight lies in `[0, 1]`
* `hpos`: every weight of a move of `G` is `> 0`
* `x`: the state below which both are taken, under the hypothesis (unnamed) that the reach
  probability below it is `> 0`

The result: at every state `x`, if the reach probability below `x` (weight 1) is `> 0`, then so
is the capability below `x` with the weights `w`. -/
theorem gacBelow_pos (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K}
    (hw : G.UnitWeight w) (hpos : ∀ m, G.IsMove m → 0 < w m) :
    ∀ x, 0 < G.gacBelow (fun _ => 1) σ g (fun _ => 0) x → 0 < G.gacBelow w σ g (fun _ => 0) x := by
  have hw1 : G.UnitWeight fun _ => (1 : K) := fun _ _ => ⟨zero_le_one, le_rfl⟩
  intro x
  induction hx : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro h1
    rw [G.gacBelow_eq hG.rank_lt _ σ hσ.onMenu g _ x, expect_moveLawAt] at h1
    rw [G.gacBelow_eq hG.rank_lt w σ hσ.onMenu g _ x, expect_moveLawAt]
    simp only [ite_self, zero_add, mul_one] at h1 ⊢
    -- a term of the first sum is positive
    obtain ⟨p, hp, hpp⟩ : ∃ p ∈ (G.moveLaw σ x).entries,
        0 < p.2 * (if G.hit g p.1 then 1 else G.gacBelow (fun _ => 1) σ g (fun _ => 0) p.1.dst) :=
      List.exists_lt_of_sum_lt (fun _ => (0 : K)) _ (by simpa using h1)
    have hn : 0 ≤ p.2 := (G.moveLaw_isSubProb hG hσ x).1 p hp
    have h0 : p.2 ≠ 0 := fun e => by simp [e] at hpp
    have hp2 : 0 < p.2 := lt_of_le_of_ne hn (Ne.symm h0)
    have hmv := G.moveLaw_charges hσ.onMenu ⟨p.2, hp, h0⟩
    have hr : G.rank p.1.dst < n := hx ▸ hmv.1 ▸ hG.rank_lt p.1 hmv.2.1
    have hf : 0 < (if G.hit g p.1 then 1 else G.gacBelow w σ g (fun _ => 0) p.1.dst) := by
      split_ifs with hh
      · exact zero_lt_one
      · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hpp
        exact ih _ hr _ rfl (pos_of_mul_pos_right hpp hn)
    have hterm : 0 < p.2 * w p.1 *
        (if G.hit g p.1 then 1 else G.gacBelow w σ g (fun _ => 0) p.1.dst) :=
      mul_pos (mul_pos hp2 (hpos p.1 hmv.2.1)) hf
    refine lt_of_lt_of_le hterm (List.single_le_sum (fun z hz => ?_) _
      (List.mem_map.2 ⟨p, hp, rfl⟩))
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    have hqn : 0 ≤ q.2 := (G.moveLaw_isSubProb hG hσ x).1 q hq
    by_cases hq0 : q.2 = 0
    · simp [hq0]
    have hqm := G.moveLaw_charges hσ.onMenu ⟨q.2, hq, hq0⟩
    refine mul_nonneg (mul_nonneg hqn (hw q.1 hqm.2.1).1) ?_
    split_ifs
    · exact zero_le_one
    · exact gacBelow_nonneg hG hσ hw (fun _ => le_rfl) _

/-- **the capability with positive weights is positive where the reach probability is**

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the event game form
* `σ`: the state policy
* `g`: the reach goal, as an indicator of states
* `hG`: the game form is well-formed
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of every move
* `hw`: every weight lies in `[0, 1]`
* `hpos`: every weight of a move of `G` is `> 0`
* `x`: the state
* `h1`: the reach probability from `x` (the capability with weight 1, continuation 0) is `> 0`

The result: `0 < G.gac w σ g (fun _ => 0) x`. -/
theorem gac_pos (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K} (hw : G.UnitWeight w)
    (hpos : ∀ m, G.IsMove m → 0 < w m) (x : X)
    (h1 : 0 < G.gac (fun _ => 1) σ g (fun _ => 0) x) : 0 < G.gac w σ g (fun _ => 0) x := by
  unfold gac at h1 ⊢
  split_ifs at h1 ⊢
  · exact zero_lt_one
  · exact gacBelow_pos hG hσ hw hpos x h1

/-- the capability is not negative

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[WaitWF D]`: the well-formed laws of waiting times
* `G`: the event game form
* `σ`: the state policy
* `g`: the reach goal, as an indicator of states
* `hG`: the game form is well-formed
* `hσ`: `σ` is a policy at the draws of `G`
* `w`: the weight of every move
* `hw`: every weight lies in `[0, 1]`
* `x`: the state

The result: `0 ≤ G.gac w σ g (fun _ => 0) x`. -/
theorem gac_nonneg (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {w : Move S X → K} (hw : G.UnitWeight w)
    (x : X) : 0 ≤ G.gac w σ g (fun _ => 0) x := by
  unfold gac
  split_ifs
  · exact zero_le_one
  · exact gacBelow_nonneg hG hσ hw (fun _ => le_rfl) x

end Positivity

end EventGameForm

section Finite

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {W : WorldModel S X K}
  {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M} {humans : List S.M} {start : X → Bool}
  {t τ : X → ℤ}

/- In this section: `[Field K] [LinearOrder K] [IsStrictOrderedRing K]`, an ordered field; `W`
the world model; `H` the record; `r` the robot; `humans` the counted humans; `start` the start
states; `t` the time in the state and `τ` the event times of the Tick domain. -/
omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the capability of a listed goal is the capability of its reach goal under the policy of its
one aim

* `S`: the signature of the model
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times
* `[Field K]`: the scalars form a field
* `H`: the record
* `G`: the event game form evaluated
* `w`: the weight of every move
* `π`: the own policy
* `h`: the human
* `goals`: the listed goal labels of `h`
* `target`: the set of states of each goal label
* `volume`: the volume of each goal label
* `hl`: the goal set of `h` is `GoalSet.listed goals target volume`
* `g`: the goal label

The result: `H.cap G w π h 0 g = G.gac w (H.aimed G π h g) (target g) 0`. -/
theorem HumanModel.cap_listed {G : EventGameForm S X K D} {w : Move S X → K} {π : Profile S K}
    {h : S.M} {goals : List Γ} {target : Γ → X → Bool} {volume : Γ → K}
    (hl : H.goals h = GoalSet.listed goals target volume) (g : Γ) :
    H.cap G w π h (fun _ _ => 0) g = G.gac w (H.aimed G π h g) (target g) fun _ => 0 := by
  funext x
  simp only [HumanModel.cap, hl, GoalSet.listed, HumanModel.capability]

/-- the capability of a listed reach goal under a robot policy that is a policy is not negative

* `S`: the signature of the model
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `W`: the world model
* `H`: the record
* `r`: the robot
* `humans`: the counted humans
* `start`: the start states
* `t`: the time in the state
* `τ`: the event times
* `hM`: the model is a member of the Tick domain (`IsTick`) with these witnesses
* `π`: the robot's policy
* `hπ`: `π` is a policy
* `w`: the weight of every move
* `hw`: every weight lies in `[0, 1]`
* `h`: the human
* `hh`: `h` is counted
* `goals`, `target`, `volume`: the listed goals of `h`, their sets of states and volumes
* `hl`: the goal set of `h` is `GoalSet.listed goals target volume`
* `g`: the goal label
* `hg`: `g` is one of the listed goals
* `x`: the state

The result: `0 ≤ H.cap W.toEventGameForm w π h 0 g x`. -/
theorem IsTick.cap_nonneg (hM : IsTick W H r humans start t τ) {π : Profile S K} (hπ : π.IsPolicy)
    {w : Move S X → K} (hw : W.toEventGameForm.UnitWeight w) {h : S.M} (hh : h ∈ humans)
    {goals : List Γ} {target : Γ → X → Bool} {volume : Γ → K}
    (hl : H.goals h = GoalSet.listed goals target volume) {g : Γ} (hg : g ∈ goals) (x : X) :
    0 ≤ H.cap W.toEventGameForm w π h (fun _ _ => 0) g x := by
  have hc : (H.goals h).carrier g := by rw [hl]; exact hg
  have hr : h ∈ H.relevant x := by rw [hM.relevant_eq]; exact hh
  have ha : g ∈ (H.goals h).aims g := by rw [hl]; exact List.mem_singleton_self g
  have hσ := H.aimed_isPolicy hM.dataWF.1 hπ hr hc ha
  rw [HumanModel.cap_listed hl]
  exact EventGameForm.gac_nonneg hM.gameWF hσ hw x

/-- **under weak coverage the paper's sum of powers of capabilities is positive at every start
state** (`notes/tick-domain.md`, (M5)): for a robot policy that is a policy and under which weak
coverage holds, weights in `(0, 1]` (the paper's discount factors) and every exponent `ζ`, the sum
over the listed goals of a counted human of the capabilities to the power `ζ` is positive, so its
logarithm, the paper's individual power, is finite.  In a formula: `0 < ∑_{g ∈ goals} C_h^g(x)^ζ`.

* `S`: the signature of the model
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `W`: the world model
* `H`: the record
* `r`: the robot
* `humans`: the counted humans
* `start`: the start states
* `t`: the time in the state
* `τ`: the event times
* `hM`: the model is a member of the Tick domain with these witnesses
* `π`: the robot's policy
* `hπ`: `π` is a policy
* `hwc`: weak coverage holds under `π`
* `w`: the weight of every move (the discount factors)
* `hw`: every weight lies in `[0, 1]`
* `hpos`: every weight of a move is `> 0`
* `ζ`: the exponent
* `h`: the human
* `hh`: `h` is counted
* `goals`, `target`, `volume`: the listed goals of `h`, their sets of states and volumes
* `hl`: the goal set of `h` is `GoalSet.listed goals target volume`
* `x`: the state
* `hx`: `x` is a start state

The result is that inequality, with `C_h^g(x) = H.cap W.toEventGameForm w π h 0 g x`. -/
theorem WeakCoverage.paper_pos (hM : IsTick W H r humans start t τ) {π : Profile S K}
    (hπ : π.IsPolicy) (hwc : WeakCoverage W H π humans start) {w : Move S X → K}
    (hw : W.toEventGameForm.UnitWeight w) (hpos : ∀ m, W.IsMove m → 0 < w m) (ζ : ℕ) {h : S.M}
    (hh : h ∈ humans) {goals : List Γ} {target : Γ → X → Bool} {volume : Γ → K}
    (hl : H.goals h = GoalSet.listed goals target volume) {x : X} (hx : start x = true) :
    0 < (goals.map fun g => (H.cap W.toEventGameForm w π h (fun _ _ => 0) g x) ^ ζ).sum := by
  obtain ⟨g, hgc, h1⟩ := hwc h hh x hx
  have hg : g ∈ goals := by rw [hl] at hgc; exact hgc
  have hr : h ∈ H.relevant x := by rw [hM.relevant_eq]; exact hh
  have ha : g ∈ (H.goals h).aims g := by rw [hl]; exact List.mem_singleton_self g
  have hσ := H.aimed_isPolicy hM.dataWF.1 hπ hr hgc ha
  have hp : 0 < H.cap W.toEventGameForm w π h (fun _ _ => 0) g x := by
    rw [HumanModel.cap_listed hl] at h1 ⊢
    exact EventGameForm.gac_pos hM.gameWF hσ hw hpos x h1
  refine lt_of_lt_of_le (pow_pos hp ζ) (List.single_le_sum (fun z hz => ?_) _
    (List.mem_map.2 ⟨g, hg, rfl⟩))
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hz
  exact pow_nonneg (hM.cap_nonneg hπ hw hh hl hg' x) ζ

end Finite

end SafeAgents

namespace SafeAgents

variable {S : GameSig} {Γ X K D : Type}

/-! ### The predicate -/

/-- **the admissible pairs of the SemiMarkov domain**: a model with witnesses of `IsSemiMarkov`,
and a robot policy under which weak coverage holds.  In a formula: `∃ r humans start`,
`IsSemiMarkov W H r humans start ∧ WeakCoverage W H π humans start`.

* `S`: the signature of the model
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times
* `[Semiring K]`, `[PartialOrder K]`: an ordered semiring
* `[NoWait D]`: `D` has a law of no wait
* `[WaitWF D]`: the well-formed laws of waiting times
* `W`: the world model
* `H`: the record
* `π`: the robot's policy

The result is that proposition. -/
def SemiMarkovAdm [Semiring K] [PartialOrder K] [NoWait D] [WaitWF D] (W : WorldModel S X K D)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (π : Profile S K) : Prop :=
  ∃ r humans start, IsSemiMarkov W H r humans start ∧ WeakCoverage W H π humans start

/-- **the SemiMarkov domain on the general layer**, at the finite family of laws (on which the
objects of part (e) are read, ruling 85 (a)): a robot profile that is a policy and an admissible
pair: the triples `(W, H, π)` with `π.IsPolicy ∧ SemiMarkovAdm W H π`.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: an ordered semiring

The result is a domain on the general layer (`GenDomain K`). -/
def semiMarkovDomain (K : Type) [Semiring K] [PartialOrder K] : GenDomain K :=
  fun _ _ _ W H π => π.IsPolicy ∧ SemiMarkovAdm W H π

/-! ### Tick ⊂ SemiMarkov -/

section Tick

variable [Ring K] [PartialOrder K] {W : WorldModel S X K} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K}
  {r : S.M} {humans : List S.M} {start : X → Bool} {t τ : X → ℤ}

/- In this section: `[Ring K] [PartialOrder K]`, an ordered ring; `W` the world model; `H` the
record; `r` the robot; `humans` the counted humans; `start` the start states; `t`, `τ` the time
and the event times. -/
/-- **the admissible pairs of the Tick domain are admissible pairs of the SemiMarkov domain**

* `S`: the signature of the model
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `[Ring K]`, `[PartialOrder K]`, `[ZeroLEOneClass K]`, `[NeZero (1 : K)]`: an ordered ring
  with `0 < 1`
* `W`: the world model
* `H`: the record
* `π`: the robot's policy
* `h`: `(W, H, π)` is an admissible pair of the Tick domain

The result is `SemiMarkovAdm W H π`. -/
theorem TickAdm.toSemiMarkov [ZeroLEOneClass K] [NeZero (1 : K)] {π : Profile S K}
    (h : TickAdm W H π) : SemiMarkovAdm W H π := by
  obtain ⟨r, humans, start, t, τ, hT, hw⟩ := h
  exact ⟨r, humans, start, hT.toSemiMarkov, hw⟩

end Tick

/-! ### Round ⊂ SemiMarkov, for every member (ruling 84 (a)) -/

section Round

variable [Ring K] [PartialOrder K] {W : WorldModel S X K}
  {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M} {humans : List S.M} {stage : X → ℕ}

/-- **a member of the Round domain is admissible with every robot policy**

* `S`: the signature of the model
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `[Ring K]`, `[PartialOrder K]`, `[ZeroLEOneClass K]`, `[NeZero (1 : K)]`: an ordered ring
  with `0 < 1`
* `W`: the world model
* `H`: the record
* `r`: the robot
* `humans`: the players of a round, in the order of their sub-moves
* `stage`: the number of sub-moves made in the round of each state
* `h`: the model is a member of the Round domain (`IsRound`) with these witnesses
* `π`: the robot's policy

The result is `SemiMarkovAdm W H π`. -/
theorem IsRound.semiMarkovAdm [ZeroLEOneClass K] [NeZero (1 : K)]
    (h : IsRound W H r humans stage) (π : Profile S K) : SemiMarkovAdm W H π :=
  ⟨r, humans, _, h.toSemiMarkov, h.coverage'.weak h.dataWF.2 π⟩

end Round

/-! ### Adding a goal, and the paper's sums -/

section AddGoal

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [NoWait D] [WaitWF D]
  {W : WorldModel S X K D} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M}
  {humans : List S.M} {start : X → Bool}

/- In this section: `[Field K] [LinearOrder K] [IsStrictOrderedRing K]`, an ordered field;
`[NoWait D] [WaitWF D]`, laws of waiting times with no wait and well-formedness; `W` the world
model; `H` the record; `r` the robot; `humans` the counted humans; `start` the start states. -/
/-- the capability of a listed reach goal under a robot policy that is a policy is not negative

* `S`: the signature of the model
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[NoWait D]`, `[WaitWF D]`: `D` has a law of no wait and well-formed laws
* `W`: the world model
* `H`: the record
* `r`: the robot
* `humans`: the counted humans
* `start`: the start states
* `hM`: the model is a member of the SemiMarkov domain (`IsSemiMarkov`) with these witnesses
* `π`: the robot's policy
* `hπ`: `π` is a policy
* `w`: the weight of every move
* `hw`: every weight lies in `[0, 1]`
* `h`: the human
* `hh`: `h` is counted
* `goals`, `target`, `volume`: the listed goals of `h`, their sets of states and volumes
* `hl`: the goal set of `h` is `GoalSet.listed goals target volume`
* `g`: the goal label
* `hg`: `g` is one of the listed goals
* `x`: the state

The result: `0 ≤ H.cap W.toEventGameForm w π h 0 g x`. -/
theorem IsSemiMarkov.cap_nonneg (hM : IsSemiMarkov W H r humans start) {π : Profile S K}
    (hπ : π.IsPolicy) {w : Move S X → K} (hw : W.toEventGameForm.UnitWeight w) {h : S.M}
    (hh : h ∈ humans) {goals : List Γ} {target : Γ → X → Bool} {volume : Γ → K}
    (hl : H.goals h = GoalSet.listed goals target volume) {g : Γ} (hg : g ∈ goals) (x : X) :
    0 ≤ H.cap W.toEventGameForm w π h (fun _ _ => 0) g x := by
  have hc : (H.goals h).carrier g := by rw [hl]; exact hg
  have hr : h ∈ H.relevant x := by rw [hM.relevant_eq]; exact hh
  have ha : g ∈ (H.goals h).aims g := by rw [hl]; exact List.mem_singleton_self g
  have hσ := H.aimed_isPolicy hM.dataWF.1 hπ hr hc ha
  rw [HumanModel.cap_listed hl]
  exact EventGameForm.gac_nonneg hM.gameWF hσ hw x

/-- **under weak coverage the paper's sum of powers of capabilities is positive at every start
state** of a member of the SemiMarkov domain, as `WeakCoverage.paper_pos` on the Tick domain.
In a formula: `0 < ∑_{g ∈ goals} C_h^g(x)^ζ`.

* `S`: the signature of the model
* `Γ`: the goal labels, which are also the aims
* `X`: the states
* `K`: the scalars
* `D`: the type of the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[NoWait D]`, `[WaitWF D]`: `D` has a law of no wait and well-formed laws
* `W`: the world model
* `H`: the record
* `r`: the robot
* `humans`: the counted humans
* `start`: the start states
* `hM`: the model is a member of the SemiMarkov domain with these witnesses
* `π`: the robot's policy
* `hπ`: `π` is a policy
* `hwc`: weak coverage holds under `π`
* `w`: the weight of every move (the discount factors)
* `hw`: every weight lies in `[0, 1]`
* `hpos`: every weight of a move is `> 0`
* `ζ`: the exponent
* `h`: the human
* `hh`: `h` is counted
* `goals`, `target`, `volume`: the listed goals of `h`, their sets of states and volumes
* `hl`: the goal set of `h` is `GoalSet.listed goals target volume`
* `x`: the state
* `hx`: `x` is a start state

The result is that inequality, with `C_h^g(x) = H.cap W.toEventGameForm w π h 0 g x`. -/
theorem WeakCoverage.paper_pos' (hM : IsSemiMarkov W H r humans start) {π : Profile S K}
    (hπ : π.IsPolicy) (hwc : WeakCoverage W H π humans start) {w : Move S X → K}
    (hw : W.toEventGameForm.UnitWeight w) (hpos : ∀ m, W.IsMove m → 0 < w m) (ζ : ℕ) {h : S.M}
    (hh : h ∈ humans) {goals : List Γ} {target : Γ → X → Bool} {volume : Γ → K}
    (hl : H.goals h = GoalSet.listed goals target volume) {x : X} (hx : start x = true) :
    0 < (goals.map fun g => (H.cap W.toEventGameForm w π h (fun _ _ => 0) g x) ^ ζ).sum := by
  obtain ⟨g, hgc, h1⟩ := hwc h hh x hx
  have hg : g ∈ goals := by rw [hl] at hgc; exact hgc
  have hr : h ∈ H.relevant x := by rw [hM.relevant_eq]; exact hh
  have ha : g ∈ (H.goals h).aims g := by rw [hl]; exact List.mem_singleton_self g
  have hσ := H.aimed_isPolicy hM.dataWF.1 hπ hr hgc ha
  have hp : 0 < H.cap W.toEventGameForm w π h (fun _ _ => 0) g x := by
    rw [HumanModel.cap_listed hl] at h1 ⊢
    exact EventGameForm.gac_pos hM.gameWF hσ hw hpos x h1
  refine lt_of_lt_of_le (pow_pos hp ζ) (List.single_le_sum (fun z hz => ?_) _
    (List.mem_map.2 ⟨g, hg, rfl⟩))
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hz
  exact pow_nonneg (hM.cap_nonneg hπ hw hh hl hg' x) ζ

end AddGoal

end SafeAgents

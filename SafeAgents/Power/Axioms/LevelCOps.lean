import SafeAgents.Power.Axioms.LevelCRt
import SafeAgents.Power.Axioms.TickOps
import SafeAgents.Models.Domains.TickModelImage

/-!
# The operations on the models of the Tick and SemiMarkov domains, read on their path laws

Tools for the statements on the operations of the trial `Trial/Power/LevelCSelection.lean`
(ruling 101): a delay, a risk of failure and a wait of a random duration put new states before a
state `s₀` of a model and keep the old states as copies.

* **Simulation along a map of the states.**  If a model `M'` has, at the image `ψ s` of every state
  `s` of `M`, the menus, the terminal flag, the rank, the targets, the joint laws of the humans
  and the transitions of `s` carried along `ψ` (`RoundModel.LevelCOpsSim`), the path law of the
  image of `M'` from the copy of a state is that of the image of `M` carried along `ψ`, for every
  fuel and with no other hypothesis (`RoundForm.levelCOps_pathLaw_map`,
  `TickModel.levelCOps_pathLaw_sim`, `SemiMarkovModel.levelCOps_pathLaw_sim`).  So the laws of
  the hitting time agree when the clock of the copy is that of `M` plus a constant
  (`TickModel.levelCOps_hitTimeLaw_sim`, `SemiMarkovModel.levelCOps_hitTimeLaw_sim`).
* **A new round with single actions.**  From the start of a round at which the robot plays `ar`
  for sure and every human `ah`, the first move that ends an event lands at a state charged by
  the transition at `ar` (`RoundForm.levelCOps_charges_newRound`), and the law of the next start
  state is the transition weighted by the masses of the path laws after it
  (`RoundForm.levelCOps_expect_newRound`; read in the situations of the two domains:
  `TickModel.levelCOps_nextLaw_charges_newRound`, `TickModel.levelCOps_nextLaw_toFinsupp_newRound`,
  `TickModel.levelCOps_mass_newRound` and the SemiMarkov counterparts).
* **Masses.**  In an admissible situation the path law under the policy aimed at a goal of a
  counted human has mass 1 at every fuel (`TickSit.levelCOps_mass_pathLaw`,
  `SemiMarkovSit.levelCOps_mass_pathLaw`); from a terminal state it is the empty history
  (`EventGameForm.levelCOps_mass_pathLaw_terminal`); where the robot's policy is zero it has mass
  0 (`RoundForm.levelCOps_mass_pathLaw_zero`).
* **A delay stays in the domain, for a model with its laws.**  The profile of a delay is a policy
  if that of the model is (`RoundForm.levelCOps_isPolicy_of_toProfile`,
  `RoundModel.levelCOps_delay_isPolicy`); with `M.WF` the situation of a delay of a model of the
  Tick domain is admissible if that of the model is (`TickModel.levelCOps_delay_sit_adm_of_wf`);
  the image of a model of the SemiMarkov domain is timed with a clock asked only along the
  transitions (`SemiMarkovModel.levelCOps_toWorld_timed`).

Names carry the prefix `levelCOps`.
-/

namespace SafeAgents

namespace FinDist

variable {K α β γ : Type}

/-- **two images in a row are one image**.

* `K`, `α`, `β`, `γ`: the scalars and three types (implicit)
* `f`: the first map
* `g`: the second map
* `d`: the finite law

The result is `(d.map f).map g = d.map fun a => g (f a)`. -/
theorem levelCOps_map_map (f : α → β) (g : β → γ) (d : FinDist K α) :
    (d.map f).map g = d.map fun a => g (f a) := by
  cases d; simp [map, List.map_map]

/-- **binding an image** is binding the composite kernel.

* `K`, `α`, `β`, `γ`: the scalars and three types (implicit)
* `[Mul K]`: the products of weights
* `f`: the map
* `d`: the finite law
* `k`: the kernel

The result is `(d.map f).bind k = d.bind (k ∘ f)`. -/
theorem levelCOps_bind_map [Mul K] (f : α → β) (d : FinDist K α) (k : β → FinDist K γ) :
    (d.map f).bind k = d.bind (k ∘ f) := by
  cases d; simp [map, bind, List.flatMap_map]

/-- **the image of a bind** is the bind of the images.

* `K`, `α`, `β`, `γ`: the scalars and three types (implicit)
* `[Mul K]`: the products of weights
* `d`: the finite law
* `k`: the kernel
* `g`: the map

The result is `(d.bind k).map g = d.bind fun a => (k a).map g`. -/
theorem levelCOps_map_bind [Mul K] (d : FinDist K α) (k : α → FinDist K β) (g : β → γ) :
    (d.bind k).map g = d.bind fun a => (k a).map g := by
  cases d; simp [map, bind, List.map_flatMap, List.map_map, Function.comp_def]

/-- **the expectation of a constant** is the mass times the constant.

* `K`, `α`: the scalars and the points (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `V`, `[AddCommMonoid V]`, `[Module K V]`: the values, a module over `K` (implicit)
* `d`: the finite law
* `c`: the constant

The result is `(d.expect fun _ => c) = d.mass • c`. -/
theorem levelCOps_expect_const [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (d : FinDist K α) (c : V) : (d.expect fun _ => c) = d.mass • c := by
  obtain ⟨l⟩ := d
  simp only [expect, mass]
  induction l with
  | nil => simp
  | cons p l ih => simp [ih, add_smul]

/-- **an image keeps the mass**.

* `K`, `α`, `β`: the scalars and two types (implicit)
* `[AddMonoid K]`: the sums of weights
* `f`: the map
* `d`: the finite law

The result is `(d.map f).mass = d.mass`. -/
theorem levelCOps_mass_map [AddMonoid K] (f : α → β) (d : FinDist K α) :
    (d.map f).mass = d.mass := by
  cases d; simp [map, mass, List.map_map, Function.comp_def]

end FinDist

namespace EventGameForm

variable {S : GameSig} {X K D : Type}

/-- **one step of the path law, in expectation**: from a state that is not terminal, the first
move under the law of the moves, then the path law with one unit of fuel less.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the waiting laws (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `V`, `[AddCommMonoid V]`, `[Module K V]`: the values, a module over `K` (implicit)
* `G`: the event game form
* `σ`: the state policy
* `k`: the fuel less one
* `x`: the state
* `f`: the function of the histories

The result is the expectation of `f` under `G.pathLaw σ (k + 1) x`: `f []` at a terminal state,
else the expectation over the first move `m` of that of `f (m :: rest)` under the path law from
`m.dst`. -/
theorem levelCOps_expect_pathLaw_succ [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (k : ℕ) (x : X)
    (f : List (Move S X) → V) :
    (G.pathLaw σ (k + 1) x).expect f = if G.isTerminal x = true then f [] else
      (G.moveLawAt (fun _ => 1) σ x).expect fun m =>
        (G.pathLaw σ k m.dst).expect fun rest => f (m :: rest) := by
  simp only [pathLaw]
  split_ifs
  · exact FinDist.expect_pure _ _
  · rw [FinDist.expect_bind, moveLawAt, FinDist.expect_reweight]
    simp only [one_smul, FinDist.expect_map]

/-- **a move charged by the law of the moves** starts at the state, is a charged draw, a charged
action and a charged landing.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the waiting laws (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `G`: the event game form
* `σ`: the state policy (implicit)
* `x`: the state (implicit)
* `m`: the move (implicit)
* `h`: `G.moveLaw σ x` charges `m`

The result is the conjunction of the four facts. -/
theorem levelCOps_moveLaw_charges [Semiring K] (G : EventGameForm S X K D)
    {σ : StatePolicy S X K} {x : X} {m : Move S X} (h : (G.moveLaw σ x).Charges m) :
    m.src = x ∧ (G.pre x).Charges (m.e, m.y) ∧ (σ m.e m.y).Charges m.a ∧
      (G.land m.e m.y m.a).Charges m.dst := by
  obtain ⟨p, hp, h1⟩ := FinDist.Charges.of_bind h
  obtain ⟨a, ha, h2⟩ := FinDist.Charges.of_bind h1
  obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 h2
  exact ⟨rfl, hp, ha, hx'⟩

/-- **a history charged by the path law** from a state that is not terminal is a charged first
move followed by a history charged by the path law from its landing state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the waiting laws (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `G`: the event game form
* `σ`: the state policy (implicit)
* `k`: the fuel less one (implicit)
* `x`: the state (implicit)
* `hx`: `x` is not terminal
* `hist`: the history (implicit)
* `h`: `G.pathLaw σ (k + 1) x` charges `hist`

The result is `hist = m :: rest` with `m` charged by `G.moveLaw σ x` and `rest` charged by
`G.pathLaw σ k m.dst`. -/
theorem levelCOps_pathLaw_charges_succ [Semiring K] (G : EventGameForm S X K D)
    {σ : StatePolicy S X K} {k : ℕ} {x : X} (hx : G.isTerminal x = false)
    {hist : List (Move S X)} (h : (G.pathLaw σ (k + 1) x).Charges hist) :
    ∃ m rest, hist = m :: rest ∧ (G.moveLaw σ x).Charges m ∧
      (G.pathLaw σ k m.dst).Charges rest := by
  simp only [pathLaw, hx, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨m, hm, h1⟩ := FinDist.Charges.of_bind h
  obtain ⟨rest, hr, rfl⟩ := FinDist.charges_map_iff.1 h1
  exact ⟨m, rest, rfl, hm, hr⟩

/-- **from a terminal state the path law has mass 1**, at every fuel (the empty history).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the waiting laws (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `G`: the event game form
* `σ`: the state policy
* `x`: the state (implicit)
* `hx`: `x` is terminal
* `k`: the fuel

The result is `(G.pathLaw σ k x).mass = 1`. -/
theorem levelCOps_mass_pathLaw_terminal [Semiring K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) {x : X} (hx : G.isTerminal x = true) (k : ℕ) :
    (G.pathLaw σ k x).mass = 1 := by
  cases k <;> simp [pathLaw, hx, FinDist.mass_pure]

end EventGameForm

namespace RoundForm

variable {n : ℕ} {St St' Ar Ah K : Type} [DecidableEq St] [DecidableEq St'] [DecidableEq Ar]
  [DecidableEq Ah]

/-- **a move carried along a map of the states**: its source, pre-event state and landing state
carried along `ψ`, its mover and action kept.

* `n`, `St`, `St'`, `Ar`, `Ah`, `K`: the number of humans, the two types of states, the robot's
  and the humans' actions and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable
  equality of them
* `F`: the form of the states `St`
* `F'`: the form of the states `St'`
* `ψ`: the map of the states
* `m`: the move of the image of `F`

The result is a move of the image of `F'`. -/
def levelCOpsMove (F : RoundForm n St Ar Ah K) (F' : RoundForm n St' Ar Ah K) (ψ : St → St')
    (m : Move F.sig (RoundState St Ar Ah)) : Move F'.sig (RoundState St' Ar Ah) :=
  ⟨m.src.map ψ id, m.e, m.y.map ψ id, m.a, m.dst.map ψ id⟩

omit [DecidableEq St] [DecidableEq St'] [DecidableEq Ar] [DecidableEq Ah] in
/-- the state at which the round began, along a map of the states.

* `St`, `St'`, `Ar`, `Ah`: the two types of states and the actions (implicit)
* `ψ`: the map of the states
* `y`: the state of the image

The result is `(y.map ψ id).base = ψ y.base`. -/
theorem levelCOps_base_map (ψ : St → St') (y : RoundState St Ar Ah) :
    (y.map ψ id).base = ψ y.base := by cases y <;> rfl

omit [DecidableEq St] [DecidableEq St'] [DecidableEq Ar] [DecidableEq Ah] in
/-- the humans' recorded sub-moves, along a map of the states.

* `St`, `St'`, `Ar`, `Ah`: the two types of states and the actions (implicit)
* `ψ`: the map of the states
* `y`: the state of the image

The result is `(y.map ψ id).subs = y.subs`. -/
theorem levelCOps_subs_map (ψ : St → St') (y : RoundState St Ar Ah) :
    (y.map ψ id).subs = y.subs := by cases y <;> rfl

omit [DecidableEq St] [DecidableEq St'] [DecidableEq Ar] [DecidableEq Ah] in
/-- the stage, along a map of the states.

* `St`, `St'`, `Ar`, `Ah`: the two types of states and the actions (implicit)
* `ψ`: the map of the states
* `y`: the state of the image

The result is `(y.map ψ id).stage = y.stage`. -/
theorem levelCOps_stage_map (ψ : St → St') (y : RoundState St Ar Ah) :
    (y.map ψ id).stage = y.stage := by cases y <;> rfl

section Sim

variable [Field K] [DecidableEq K] (F : RoundForm n St Ar Ah K) (F' : RoundForm n St' Ar Ah K)
  (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
  (G' : EventGameForm F'.sig (RoundState St' Ar Ah) K)
  (hG' : G' = { F'.toGame with hold := G'.hold }) (ψ : St → St')
  (hterm : ∀ s, F'.terminal (ψ s) = F.terminal s)
  (hrm : ∀ s, F'.robotMenu (ψ s) = F.robotMenu s)
  (hhm : ∀ i s, F'.humanMenu i (ψ s) = F.humanMenu i s)
  (htrans : ∀ s ar as, F'.trans (ψ s) ar as = (F.trans s ar as).map ψ)

omit [DecidableEq K] in
include hG hG' hterm hrm hhm in
/-- **the draws along a map of the states**: at the copy of a state, the draws of `G'` are those
of `G` carried along `ψ`, if `F'` has at `ψ s` the terminal flag and the menus of `s`.

* `n`, `St`, `St'`, `Ar`, `Ah`, `K`: the number of humans, the two types of states, the actions
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable
  equality of them
* `[Field K]`: the scalars, a field
* `F`, `F'`: the two forms
* `G`: a game form on the image of `F`
* `hG`: `G` is the image of `F` with some waits
* `G'`: a game form on the image of `F'`
* `hG'`: `G'` is the image of `F'` with some waits
* `ψ`: the map of the states
* `hterm`: `F'` has at `ψ s` the terminal flag of `s`
* `hrm`: and the robot's menu
* `hhm`: and every human's menu
* `x`: the state

The result is `G'.pre (x.map ψ id) = (G.pre x).map fun p => (p.1, p.2.map ψ id)`. -/
theorem levelCOps_pre_map (x : RoundState St Ar Ah) :
    G'.pre (x.map ψ id) = (G.pre x).map fun p => (p.1, p.2.map ψ id) := by
  have e : G.pre = F.toGame.pre := by rw [hG]
  have e' : G'.pre = F'.toGame.pre := by rw [hG']
  rw [e, e']
  cases x with
  | round s =>
    simp only [RoundState.map, toGame, hterm]
    split_ifs <;> rfl
  | mid s ar as =>
    have hv : F'.validMid (ψ s) ar as = F.validMid s ar as := by
      simp only [validMid, okPrefix, hterm, hrm, hhm]
    simp only [RoundState.map, toGame, hv, id]
    split_ifs <;> rfl

omit [DecidableEq K] in
include hG hG' htrans in
/-- **the landings along a map of the states**, if `F'` has at `ψ s` the transitions of `s`
carried along `ψ`.

* `n`, `St`, `St'`, `Ar`, `Ah`, `K`: as in `levelCOps_pre_map` (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`:
  as in `levelCOps_pre_map`
* `F`, `F'`, `G`, `hG`, `G'`, `hG'`, `ψ`: as in `levelCOps_pre_map`
* `htrans`: `F'` has at `ψ s` the transitions of `s` carried along `ψ`
* `e`: the mover
* `y`: the pre-event state
* `a`: the action

The result is `G'.land e (y.map ψ id) a = (G.land e y a).map (RoundState.map ψ id)`. -/
theorem levelCOps_land_map (e : RoundMover n) (y : RoundState St Ar Ah) (a : RoundAct Ar Ah) :
    G'.land e (y.map ψ id) a = (G.land e y a).map (RoundState.map ψ id) := by
  have e1 : G.land = F.toGame.land := by rw [hG]
  have e1' : G'.land = F'.toGame.land := by rw [hG']
  rw [e1, e1']
  cases e <;> cases y <;> cases a <;>
    simp [toGame, RoundState.map, htrans, Function.comp_def, FinDist.map, FinDist.pure,
      FinDist.zero]

include hG hG' hhm in
/-- **the closed policy along a map of the states**: the robot's policy and the joint law of the
humans of `F'` at `ψ s` are those of `F` at `s`, so the policy closed with the record is the same
at the copy of every pre-event state.

* `n`, `St`, `St'`, `Ar`, `Ah`, `K`: as in `levelCOps_pre_map` (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`:
  as in `levelCOps_pre_map`
* `[DecidableEq K]`: decidable equality of the scalars, which the conditional laws need
* `F`, `F'`, `G`, `hG`, `G'`, `hG'`, `ψ`, `hhm`: as in `levelCOps_pre_map`
* `πr`, `πh`: the robot's and the humans' policies on `St`
* `ν`: the joint law of the humans on `St`
* `πr'`, `πh'`, `ν'`: the same on `St'`
* `hπ`: `πr' (ψ s) = πr s`
* `hν`: `ν' (ψ s) = ν s`
* `e`: the mover
* `y`: the pre-event state

The result is the equality of the two closed policies at `e` and the copy of `y`. -/
theorem levelCOps_policy_map (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (ν : St → FinDist K (List Ah)) (πr' : St' → FinDist K Ar)
    (πh' : Fin n → St' → FinDist K Ah) (ν' : St' → FinDist K (List Ah))
    (hπ : ∀ s, πr' (ψ s) = πr s) (hν : ∀ s, ν' (ψ s) = ν s) (e : RoundMover n)
    (y : RoundState St Ar Ah) :
    G'.closeWith (fun i => decide (i = RoundMover.robot)) (F'.toProfile πr' πh')
        (F'.toInfoPolicy ν') e (y.map ψ id)
      = G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
        (F.toInfoPolicy ν) e y := by
  have e1 : G.info = RoundState.info := by rw [hG]; rfl
  have e1' : G'.info = RoundState.info := by rw [hG']; rfl
  cases e with
  | robot =>
    simp [EventGameForm.closeWith, believed, EventGameForm.infoAt, e1, e1', toProfile,
      RoundState.info, levelCOps_base_map, hπ]
  | chance =>
    simp [EventGameForm.closeWith, believed, toProfile]
  | human k =>
    have ht : ∀ j, G.infoTuple (believed F.sig fun i => decide (i = RoundMover.robot)) y
        (RoundMover.human j) = some (y.base, y.subs[j.val]?) := by
      intro j; simp [EventGameForm.infoTuple, believed, e1, RoundState.info]
    have ht' : ∀ j, G'.infoTuple (believed F'.sig fun i => decide (i = RoundMover.robot))
        (y.map ψ id) (RoundMover.human j) = some (ψ y.base, y.subs[j.val]?) := by
      intro j; simp [EventGameForm.infoTuple, believed, e1', RoundState.info,
        levelCOps_base_map, levelCOps_subs_map]
    simp only [EventGameForm.closeWith, EventGameForm.liftInfo, toInfoPolicy, ht, ht', recorded,
      Option.bind_some, hν, hhm]
    simp [believed]

omit [DecidableEq K] in
include hG hG' hterm hrm hhm in
/-- **terminal states along a map of the states**.

* `n`, `St`, `St'`, `Ar`, `Ah`, `K`: as in `levelCOps_pre_map` (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`:
  as in `levelCOps_pre_map`
* `F`, `F'`, `G`, `hG`, `G'`, `hG'`, `ψ`, `hterm`, `hrm`, `hhm`: as in `levelCOps_pre_map`
* `x`: the state

The result is `G'.isTerminal (x.map ψ id) = G.isTerminal x`. -/
theorem levelCOps_isTerminal_map (x : RoundState St Ar Ah) :
    G'.isTerminal (x.map ψ id) = G.isTerminal x := by
  simp only [EventGameForm.isTerminal, levelCOps_pre_map F F' G hG G' hG' ψ hterm hrm hhm,
    FinDist.map, List.isEmpty_map]

include hG hG' hterm hrm hhm htrans in
/-- **the law of the moves along a map of the states**.

* `n`, `St`, `St'`, `Ar`, `Ah`, `K`: as in `levelCOps_pre_map` (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`,
  `[DecidableEq K]`: as in `levelCOps_policy_map`
* `F`, `F'`, `G`, `hG`, `G'`, `hG'`, `ψ`, `hterm`, `hrm`, `hhm`: as in `levelCOps_pre_map`
* `htrans`: as in `levelCOps_land_map`
* `πr`, `πh`, `ν`, `πr'`, `πh'`, `ν'`, `hπ`, `hν`: as in `levelCOps_policy_map`
* `x`: the state

The result is that the law of the moves of `G'` from the copy of `x` is that of `G` from `x`
carried along `levelCOpsMove F F' ψ`. -/
theorem levelCOps_moveLaw_map (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (ν : St → FinDist K (List Ah)) (πr' : St' → FinDist K Ar)
    (πh' : Fin n → St' → FinDist K Ah) (ν' : St' → FinDist K (List Ah))
    (hπ : ∀ s, πr' (ψ s) = πr s) (hν : ∀ s, ν' (ψ s) = ν s) (x : RoundState St Ar Ah) :
    G'.moveLaw (G'.closeWith (fun i => decide (i = RoundMover.robot)) (F'.toProfile πr' πh')
        (F'.toInfoPolicy ν')) (x.map ψ id)
      = (G.moveLaw (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
        (F.toInfoPolicy ν)) x).map (levelCOpsMove F F' ψ) := by
  unfold EventGameForm.moveLaw
  rw [levelCOps_pre_map F F' G hG G' hG' ψ hterm hrm hhm, FinDist.levelCOps_bind_map,
    FinDist.levelCOps_map_bind]
  congr 1
  funext p
  simp only [Function.comp_def,
    levelCOps_policy_map F F' G hG G' hG' ψ hhm πr πh ν πr' πh' ν' hπ hν,
    FinDist.levelCOps_map_bind]
  congr 1
  funext a
  rw [levelCOps_land_map F F' G hG G' hG' ψ htrans, FinDist.levelCOps_map_map,
    FinDist.levelCOps_map_map]
  rfl

include hG hG' hterm hrm hhm htrans in
/-- **the path law along a map of the states**, at every fuel: if `F'` has at the copy `ψ s` of
every state the terminal flag, the menus and the transitions of `s` carried along `ψ`, and the
policies agree there, the path law of `G'` from the copy of `x` is that of `G` from `x` with every
move carried along `ψ`.

* `k`: a natural number
* `x`: the state
* `n`, `St`, `St'`, `Ar`, `Ah`, `K`: as in `levelCOps_pre_map` (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`,
  `[DecidableEq K]`: as in `levelCOps_policy_map`
* `F`, `F'`, `G`, `hG`, `G'`, `hG'`, `ψ`, `hterm`, `hrm`, `hhm`: as in `levelCOps_pre_map`
* `htrans`: as in `levelCOps_land_map`
* `πr`, `πh`, `ν`, `πr'`, `πh'`, `ν'`, `hπ`, `hν`: as in `levelCOps_policy_map`

The result is the equality for every fuel `k` and state `x`. -/
theorem levelCOps_pathLaw_map (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (ν : St → FinDist K (List Ah)) (πr' : St' → FinDist K Ar)
    (πh' : Fin n → St' → FinDist K Ah) (ν' : St' → FinDist K (List Ah))
    (hπ : ∀ s, πr' (ψ s) = πr s) (hν : ∀ s, ν' (ψ s) = ν s) :
    ∀ k (x : RoundState St Ar Ah),
    G'.pathLaw (G'.closeWith (fun i => decide (i = RoundMover.robot)) (F'.toProfile πr' πh')
        (F'.toInfoPolicy ν')) k (x.map ψ id)
      = (G.pathLaw (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
        (F.toInfoPolicy ν)) k x).map (List.map (levelCOpsMove F F' ψ)) := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    simp only [EventGameForm.pathLaw,
      levelCOps_isTerminal_map F F' G hG G' hG' ψ hterm hrm hhm]
    split_ifs
    · rfl
    · rw [levelCOps_moveLaw_map F F' G hG G' hG' ψ hterm hrm hhm htrans πr πh ν πr' πh' ν' hπ hν,
        FinDist.levelCOps_bind_map, FinDist.levelCOps_map_bind]
      congr 1
      funext m
      simp only [Function.comp_def, levelCOpsMove, ih, FinDist.levelCOps_map_map]
      rfl

omit [DecidableEq K] in
include hG hG' in
/-- **the start states along a history carried along a map of the states**.

* `n`, `St`, `St'`, `Ar`, `Ah`, `K`: as in `levelCOps_pre_map` (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`:
  as in `levelCOps_pre_map`
* `F`, `F'`, `G`, `hG`, `G'`, `hG'`, `ψ`: as in `levelCOps_pre_map`
* `x`: the state the history starts from
* `hist`: the history of the image of `F`

The result is that the start states of `G'` along the carried history are those of `G` carried
along `ψ`. -/
theorem levelCOps_startSeq_map (x : RoundState St Ar Ah)
    (hist : List (Move F.sig (RoundState St Ar Ah))) :
    G'.startSeq (x.map ψ id) (hist.map (levelCOpsMove F F' ψ))
      = (G.startSeq x hist).map (RoundState.map ψ id) := by
  have e1 : G.wp = F.toGame.wp := by rw [hG]
  have e1' : G'.wp = F'.toGame.wp := by rw [hG']
  simp only [EventGameForm.startSeq, e1, e1', List.map_cons, List.filter_map, List.map_map]
  rfl

omit [DecidableEq K] in
include hG hG' in
/-- **the hitting time along a map of the states**: if the target of `G'` at the copy of a state
is that of `G` at the state, and the time of the copy is that of the state plus a constant, the
hitting time is the same.

* `n`, `St`, `St'`, `Ar`, `Ah`, `K`: as in `levelCOps_pre_map` (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`:
  as in `levelCOps_pre_map`
* `F`, `F'`, `G`, `hG`, `G'`, `hG'`, `ψ`: as in `levelCOps_pre_map`
* `T`, `[AddCommGroup T]`: the times, a commutative group (implicit)
* `t`, `t'`: the times at the states of the two images
* `c`: the constant
* `ht`: `t' (y.map ψ id) = t y + c`
* `tg`, `tg'`: the two targets
* `htg`: `tg' (y.map ψ id) = tg y`
* `x`: the state the history starts from
* `hist`: the history of the image of `F`

The result is the equality of the two hitting times, written out. -/
theorem levelCOps_hitTime_map {T : Type} [AddCommGroup T] (t : RoundState St Ar Ah → T)
    (t' : RoundState St' Ar Ah → T) (c : T) (ht : ∀ y, t' (y.map ψ id) = t y + c)
    (tg : RoundState St Ar Ah → Bool) (tg' : RoundState St' Ar Ah → Bool)
    (htg : ∀ y, tg' (y.map ψ id) = tg y) (x : RoundState St Ar Ah)
    (hist : List (Move F.sig (RoundState St Ar Ah))) :
    (((G'.startSeq (x.map ψ id) (hist.map (levelCOpsMove F F' ψ))).find? tg').map
        fun y => t' y - t' (x.map ψ id))
      = ((G.startSeq x hist).find? tg).map fun y => t y - t x := by
  rw [levelCOps_startSeq_map F F' G hG G' hG' ψ x hist, List.find?_map, Option.map_map]
  have e : (tg' ∘ RoundState.map ψ id) = tg := funext htg
  rw [e]
  congr 1
  funext y
  simp only [Function.comp_def, ht]
  abel

end Sim

section Replicate

omit [DecidableEq St] [DecidableEq St'] [DecidableEq Ar] [DecidableEq Ah] in
/-- the humans' sub-moves `ah, …, ah` (`i ≤ n` of them) are a valid prefix where every human
has `ah` on the menu.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the actions and the scalars
  (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `F`: the form
* `s`: the state (implicit)
* `ah`: the humans' action (implicit)
* `hah`: every human has `ah` on the menu at `s`
* `i`: the number of sub-moves (implicit)
* `hi`: `i ≤ n`

The result is `F.OkPrefix s (List.replicate i ah)`. -/
theorem levelCOps_okPrefix_replicate [Semiring K] (F : RoundForm n St Ar Ah K) {s : St} {ah : Ah}
    (hah : ∀ i, ah ∈ F.humanMenu i s) {i : ℕ} (hi : i ≤ n) :
    F.OkPrefix s (List.replicate i ah) := by
  refine ⟨by simpa using hi, fun h a ha => ?_⟩
  rw [List.getElem?_replicate] at ha
  split_ifs at ha
  cases ha
  exact hah h

omit [DecidableEq St] [DecidableEq St'] [DecidableEq Ar] in
/-- the conditional law of the next human under the joint law `ah, …, ah` is the point mass on
`ah`.

* `n`, `Ah`, `K`: the number of humans, the humans' actions and the scalars (implicit)
* `[DecidableEq Ah]`: decidable equality of the actions
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws
* `ah`: the action
* `i`: the number of humans who have moved (implicit)
* `hi`: `i < n`

The result is `FinDist.condNext (pure (replicate n ah)) (replicate i ah) [ah] = pure ah`. -/
theorem levelCOps_condNext_replicate [Field K] [DecidableEq K] (ah : Ah) {i : ℕ} (hi : i < n) :
    FinDist.condNext (FinDist.pure (List.replicate n ah) : FinDist K (List Ah))
      (List.replicate i ah) [ah] = FinDist.pure ah := by
  have hp : ∀ j, j ≤ n → FinDist.prefixMass (FinDist.pure (List.replicate n ah) : FinDist K _)
      (List.replicate j ah) = 1 := by
    intro j hj
    have : List.replicate j ah <+: List.replicate n ah := by
      rw [show n = j + (n - j) by omega, List.replicate_add]
      exact List.prefix_append _ _
    simp [FinDist.prefixMass, FinDist.filter, FinDist.pure, FinDist.mass, this]
  have h1 := hp i hi.le
  have h2 := hp (i + 1) hi
  rw [List.replicate_succ'] at h2
  unfold FinDist.condNext
  rw [h1]
  simp only [one_ne_zero, ↓reduceIte, List.map_cons, List.map_nil, h2, div_one]
  rfl

end Replicate

section NewRound

variable [Field K] [DecidableEq K] (F : RoundForm n St Ar Ah K)
  (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })

include hG in
/-- **the next start state after a new round, in expectation**: at the start of a round at `s`
where the robot plays `ar` for sure and every human has the single action `ah` and the joint law
`ah, …, ah`, the path law with the fuel `k + n + 2` passes through the robot's move, the `n`
humans' moves and the move of chance; the first move that ends an event lands at `round s'` with
`s'` drawn from the transition at `ar`.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the actions and the scalars
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws
* `F`: the form
* `G`: a game form on its image
* `hG`: `G` is the image of `F` with some waits
* `V`, `[AddCommMonoid V]`, `[Module K V]`: the values, a module over `K` (implicit)
* `πr`, `πh`: the robot's and the humans' policies
* `ν`: the joint law of the humans
* `s`: the state (implicit)
* `ar`: the robot's action (implicit)
* `ah`: the humans' action (implicit)
* `hs`: `s` is not terminal
* `har`: `ar` is on the robot's menu at `s`
* `hah`: every human's menu at `s` is `[ah]`
* `hπ`: `πr s = pure ar`
* `hν`: `ν s = pure (replicate n ah)`
* `Φ`: the function of the next start state
* `d`: the state read where no move ends an event
* `k`: the fuel after the round

The result is the expectation of `Φ` of the next start state under the path law from `round s`,
written as the expectation under `F.trans s ar (replicate n ah)` of the mass of the path law from
`round s'` times `Φ (round s')`. -/
theorem levelCOps_expect_newRound {V : Type} [AddCommMonoid V] [Module K V]
    (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah) (ν : St → FinDist K (List Ah))
    {s : St} {ar : Ar} {ah : Ah} (hs : F.terminal s = false) (har : ar ∈ F.robotMenu s)
    (hah : ∀ i, F.humanMenu i s = [ah]) (hπ : πr s = FinDist.pure ar)
    (hν : ν s = FinDist.pure (List.replicate n ah)) (Φ : RoundState St Ar Ah → V)
    (d : RoundState St Ar Ah) (k : ℕ) :
    (G.pathLaw (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
        (F.toInfoPolicy ν)) (k + n + 2) (.round s)).expect
        (fun hist => Φ (((hist.find? fun m => G.wp m.e m.y).map Move.dst).getD d))
      = (F.trans s ar (List.replicate n ah)).expect fun s' =>
          (G.pathLaw (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
            (F.toInfoPolicy ν)) k (.round s')).mass • Φ (.round s') := by
  have hwp := domQB_wp F G hG
  have hpre : ∀ x, G.pre x = F.toGame.pre x := fun x => by rw [hG]
  have hval : ∀ i, i ≤ n → F.validMid s ar (List.replicate i ah) = true := fun i hi =>
    (domQB_validMid_iff F s ar _).2 ⟨hs, har, levelCOps_okPrefix_replicate F
      (fun j => by rw [hah j]; exact List.mem_singleton.2 rfl) hi⟩
  have hnt : ∀ i, i ≤ n → G.isTerminal (.mid s ar (List.replicate i ah)) = false := by
    intro i hi
    simp only [EventGameForm.isTerminal, hpre, toGame, hval i hi, ↓reduceIte]
    split_ifs <;> rfl
  have hmid : ∀ j i, i + j = n → ∀ k,
      (G.pathLaw (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
        (F.toInfoPolicy ν)) (k + j + 1) (.mid s ar (List.replicate i ah))).expect
        (fun hist => Φ (((hist.find? fun m => G.wp m.e m.y).map Move.dst).getD d))
      = (F.trans s ar (List.replicate n ah)).expect fun s' =>
          (G.pathLaw (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
            (F.toInfoPolicy ν)) k (.round s')).mass • Φ (.round s') := by
    intro j
    induction j with
    | zero =>
      intro i hi k
      obtain rfl : i = n := by omega
      have hl : (List.replicate i ah).length = i := by simp
      rw [EventGameForm.levelCOps_expect_pathLaw_succ, hnt i (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [domQB_moveLawAt_chance F G hG _ πr πh _ (hval i (by omega)) hl]
      refine FinDist.expect_congr _ _ _ fun s' _ _ => ?_
      simp only [List.find?_cons, hwp, decide_true, Option.map_some, Option.getD_some,
        one_smul, FinDist.levelCOps_expect_const]
    | succ j ih =>
      intro i hi k
      have hl : (List.replicate i ah).length < n := by simp; omega
      rw [show k + (j + 1) + 1 = (k + j + 1) + 1 by omega,
        EventGameForm.levelCOps_expect_pathLaw_succ, hnt i (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [domQB_moveLawAt_human F G hG _ πr πh ν (hval i (by omega)) hl, hν, hah,
        levelCOps_condNext_replicate ah (by omega), FinDist.expect_pure,
        one_smul, ← List.replicate_succ', ← ih (i + 1) (by omega) k]
      refine FinDist.expect_congr _ _ _ fun hist _ _ => ?_
      simp only [List.find?_cons, hwp, reduceCtorEq, decide_false]
  rw [show k + n + 2 = (k + n + 1) + 1 by omega, EventGameForm.levelCOps_expect_pathLaw_succ]
  have ht : G.isTerminal (.round s) = false := by
    simp [EventGameForm.isTerminal, hpre, toGame, hs, FinDist.pure]
  rw [ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [domQB_moveLawAt_round F G hG _ πr πh _ hs, hπ, FinDist.expect_pure, one_smul,
    ← hmid n 0 (by omega) k]
  refine FinDist.expect_congr _ _ _ fun hist _ _ => ?_
  simp only [List.find?_cons, hwp, reduceCtorEq, decide_false]

include hG in
/-- **the next start state after a new round, in support**: at the start of a round at `s` where
the robot plays `ar` for sure, every history charged by the path law with the fuel `k + n + 2`
has a first move that ends an event, and it lands at `round s'` with `s'` charged by the
transition at `ar` and some joint action.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `levelCOps_expect_newRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[DecidableEq K]`: as
  in `levelCOps_expect_newRound`
* `F`, `G`, `hG`: as in `levelCOps_expect_newRound`
* `πr`, `πh`: the robot's and the humans' policies
* `ν`: the joint law of the humans
* `s`: the state (implicit)
* `ar`: the robot's action (implicit)
* `hs`: `s` is not terminal
* `har`: `ar` is on the robot's menu at `s`
* `hπ`: `πr s` charges `ar` only
* `k`: the fuel after the round
* `hist`: the history
* `hc`: the path law from `round s` charges `hist`

The result is `∃ as s'`, `F.trans s ar as` charges `s'` and the first move of `hist` that ends an
event lands at `round s'`. -/
theorem levelCOps_charges_newRound (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (ν : St → FinDist K (List Ah)) {s : St} {ar : Ar} (hs : F.terminal s = false)
    (har : ar ∈ F.robotMenu s) (hπ : ∀ a, (πr s).Charges a → a = ar) (k : ℕ)
    (hist : List (Move F.sig (RoundState St Ar Ah)))
    (hc : (G.pathLaw (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
        (F.toInfoPolicy ν)) (k + n + 2) (.round s)).Charges hist) :
    ∃ as s', (F.trans s ar as).Charges s' ∧
      (hist.find? fun m => G.wp m.e m.y).map Move.dst = some (.round s') := by
  have hwp := domQB_wp F G hG
  have hpre : ∀ x, G.pre x = F.toGame.pre x := fun x => by rw [hG]
  have hland : ∀ e y a, G.land e y a = F.toGame.land e y a := fun e y a => by rw [hG]
  have hinfo : G.info = F.toGame.info := by rw [hG]
  have hhum : ∀ (j : Fin n) y a, (G.closeWith (fun i => decide (i = RoundMover.robot))
      (F.toProfile πr πh) (F.toInfoPolicy ν) (RoundMover.human j) y).Charges a →
      a ∈ F.toGame.menuAt (RoundMover.human j) y := by
    intro j y a ha
    have hb : roundBelieved F (RoundMover.human j) = true := by simp [believed]
    have hit : ∀ grp y, G.infoTuple grp y = F.toGame.infoTuple grp y := fun grp y => by
      unfold EventGameForm.infoTuple; rw [hinfo]
    refine F.toInfoPolicy_onMenu ν _ hb y a ?_
    simp only [EventGameForm.closeWith, EventGameForm.liftInfo, hit] at ha
    simp only [EventGameForm.liftInfo]
    simpa [believed] using ha
  have hnt : ∀ as, F.validMid s ar as = true → G.isTerminal (.mid s ar as) = false := by
    intro as hv
    simp only [EventGameForm.isTerminal, hpre, toGame, hv, ↓reduceIte]
    split_ifs <;> rfl
  have hmid : ∀ j as, as.length + j = n → F.validMid s ar as = true → ∀ k hist,
      (G.pathLaw (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
        (F.toInfoPolicy ν)) (k + j + 1) (.mid s ar as)).Charges hist →
      ∃ as s', (F.trans s ar as).Charges s' ∧
        (hist.find? fun m => G.wp m.e m.y).map Move.dst = some (.round s') := by
    intro j
    induction j with
    | zero =>
      intro as hl hv k hist hc
      obtain ⟨m, rest, rfl, hm, -⟩ :=
        EventGameForm.levelCOps_pathLaw_charges_succ G (hnt as hv) hc
      obtain ⟨-, hp, -, hl'⟩ := EventGameForm.levelCOps_moveLaw_charges G hm
      rw [hpre] at hp
      rcases domQB_pre_charges F hp with ⟨s₁, hx, -, -⟩ | ⟨s₁, ar₁, as₁, hx, -, hc'⟩
      · cases hx
      · cases hx
        rcases hc' with ⟨hlt, -⟩ | ⟨-, hpe⟩
        · omega
        · obtain ⟨src, e, y, a, dst⟩ := m
          simp only [Prod.mk.injEq] at hpe
          obtain ⟨rfl, rfl⟩ := hpe
          rw [hland] at hl'
          cases a with
          | go =>
            obtain ⟨s', hs', rfl⟩ := FinDist.charges_map_iff.1 hl'
            exact ⟨as, s', hs', by simp [hwp]⟩
          | r _ => obtain ⟨w, hw, -⟩ := hl'; simp [toGame, FinDist.zero] at hw
          | h _ => obtain ⟨w, hw, -⟩ := hl'; simp [toGame, FinDist.zero] at hw
    | succ j ih =>
      intro as hl hv k hist hc
      rw [show k + (j + 1) + 1 = (k + j + 1) + 1 by omega] at hc
      obtain ⟨m, rest, rfl, hm, hr⟩ :=
        EventGameForm.levelCOps_pathLaw_charges_succ G (hnt as hv) hc
      obtain ⟨-, hp, ha, hl'⟩ := EventGameForm.levelCOps_moveLaw_charges G hm
      rw [hpre] at hp
      rcases domQB_pre_charges F hp with ⟨s₁, hx, -, -⟩ | ⟨s₁, ar₁, as₁, hx, -, hc'⟩
      · cases hx
      · cases hx
        rcases hc' with ⟨hlt, hpe⟩ | ⟨hlt, -⟩
        · obtain ⟨src, e, y, a, dst⟩ := m
          simp only [Prod.mk.injEq] at hpe
          obtain ⟨rfl, rfl⟩ := hpe
          have hmenu := hhum _ _ _ ha
          simp only [EventGameForm.menuAt, EventGameForm.infoAt, toGame, RoundState.info,
            RoundState.base] at hmenu
          obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hmenu
          rw [hland] at hl'
          obtain rfl := FinDist.Charges.of_pure hl'
          obtain ⟨hs₁, har₁, hok⟩ := (domQB_validMid_iff F s ar as).1 hv
          have hv' : F.validMid s ar (as ++ [a']) = true :=
            (domQB_validMid_iff F s ar _).2 ⟨hs₁, har₁, domQB_okPrefix_append F hok hlt ha'⟩
          obtain ⟨as', s', h1, h2⟩ := ih (as ++ [a']) (by simp; omega) hv' k rest hr
          exact ⟨as', s', h1, by simpa [hwp] using h2⟩
        · omega
  rw [show k + n + 2 = (k + n + 1) + 1 by omega] at hc
  have ht : G.isTerminal (.round s) = false := by
    simp [EventGameForm.isTerminal, hpre, toGame, hs, FinDist.pure]
  obtain ⟨m, rest, rfl, hm, hr⟩ := EventGameForm.levelCOps_pathLaw_charges_succ G ht hc
  obtain ⟨-, hp, ha, hl'⟩ := EventGameForm.levelCOps_moveLaw_charges G hm
  rw [hpre] at hp
  rcases domQB_pre_charges F hp with ⟨s₁, hx, -, hpe⟩ | ⟨s₁, ar₁, as₁, hx, -, -⟩
  · cases hx
    obtain ⟨src, e, y, a, dst⟩ := m
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    have ha' : ((πr s).map RoundAct.r).Charges a := by
      simpa [EventGameForm.closeWith, believed, toProfile, EventGameForm.infoAt, hinfo, toGame,
        RoundState.info, RoundState.base] using ha
    obtain ⟨ar', har', rfl⟩ := FinDist.charges_map_iff.1 ha'
    obtain rfl := hπ ar' har'
    rw [hland] at hl'
    obtain rfl := FinDist.Charges.of_pure hl'
    have hv : F.validMid s ar' [] = true :=
      (domQB_validMid_iff F s ar' _).2 ⟨hs, har, ⟨by simp, fun _ _ h => by simp at h⟩⟩
    obtain ⟨as', s', h1, h2⟩ := hmid n [] (by simp) hv k rest hr
    exact ⟨as', s', h1, by simpa [hwp] using h2⟩
  · cases hx

end NewRound

/-- **where the robot's policy is zero, the path law has mass 0**: from the start of a round at
a state that is not terminal, if the robot's policy charges nothing there.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the actions and the scalars
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`: the scalars, a field
* `F`: the form
* `G`: a game form on its image
* `hG`: `G` is the image of `F` with some waits
* `πr`, `πh`: the robot's and the humans' policies
* `τ`: the joint policy of the believed players
* `s`: the state (implicit)
* `hs`: `s` is not terminal
* `hπ`: `πr s = FinDist.zero`
* `k`: the fuel less one

The result is that the path law from `round s` with the fuel `k + 1` has mass 0. -/
theorem levelCOps_mass_pathLaw_zero [Field K] (F : RoundForm n St Ar Ah K)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
    (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah) (τ : InfoPolicy F.sig K) {s : St}
    (hs : F.terminal s = false) (hπ : πr s = FinDist.zero) (k : ℕ) :
    (G.pathLaw (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh) τ)
      (k + 1) (.round s)).mass = 0 := by
  have hpre : ∀ x, G.pre x = F.toGame.pre x := fun x => by rw [hG]
  have ht : G.isTerminal (.round s) = false := by
    simp [EventGameForm.isTerminal, hpre, toGame, hs, FinDist.pure]
  rw [FinDist.mass_eq_expect, EventGameForm.levelCOps_expect_pathLaw_succ, ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [domQB_moveLawAt_round F G hG _ πr πh _ hs, hπ, FinDist.expect_zero]

/-- **a profile that is a policy has policies as its parts**: the robot's policy on the robot's
menu and each human's on that human's menu (the converse of `RoundForm.toProfile_isPolicy`).

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the actions and the scalars
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Semiring K]`, `[PartialOrder K]`: the scalars, an ordered semiring
* `F`: the form
* `πr`: the robot's policy (implicit)
* `πh`: the humans' policies (implicit)
* `hπ`: the profile `F.toProfile πr πh` is a policy

The result is that `πr` is a policy on `F.robotMenu` and every `πh h` on `F.humanMenu h`. -/
theorem levelCOps_isPolicy_of_toProfile [Semiring K] [PartialOrder K]
    (F : RoundForm n St Ar Ah K) {πr : St → FinDist K Ar} {πh : Fin n → St → FinDist K Ah}
    (hπ : (F.toProfile πr πh).IsPolicy) :
    IsPolicy F.robotMenu πr ∧ ∀ h, IsPolicy (F.humanMenu h) (πh h) := by
  refine ⟨fun s => ⟨fun a ha => ?_, fun hne => ?_⟩, fun h s => ⟨fun a ha => ?_, fun hne => ?_⟩⟩
  · have hm : RoundAct.r a ∈ (F.robotMenu s).map RoundAct.r :=
      hπ.onMenu RoundMover.robot (s, none) _ (FinDist.charges_map_iff.2 ⟨a, ha, rfl⟩)
    obtain ⟨a', ha', he⟩ := List.mem_map.1 hm
    cases he
    exact ha'
  · exact (FinDist.isProb_map_iff _ _).1
      (hπ.prob RoundMover.robot (s, none) (by simpa using hne))
  · have hm : (RoundAct.h a : RoundAct Ar Ah) ∈ (F.humanMenu h s).map RoundAct.h :=
      hπ.onMenu (RoundMover.human h) (s, none) _ (FinDist.charges_map_iff.2 ⟨a, ha, rfl⟩)
    obtain ⟨a', ha', he⟩ := List.mem_map.1 hm
    cases he
    exact ha'
  · exact (FinDist.isProb_map_iff _ _).1
      (hπ.prob (RoundMover.human h) (s, none) (by simpa using hne))

end RoundForm

namespace RoundModel

variable {n : ℕ} {St St' Ar Ah Γ K : Type}

/-- **`M'` simulates `M` along `ψ`**: at the copy `ψ s` of every state `s` of `M`, the model `M'`
has the terminal flag, the menus, the rank, the targets and the joint laws of the humans of `s`,
and the transitions of `s` carried along `ψ`.  The operations of the trial on the level-C
selection (a delay, a risk of failure, two copies) keep their old states this way.

* `n`, `St`, `St'`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the two types of states, the
  actions, the goal labels and the scalars (implicit)
* `M`: the model of the states `St`
* `M'`: the model of the states `St'`
* `ψ`: the map of the states

The result is a proposition, the conjunction of the eight fields. -/
structure LevelCOpsSim (M : RoundModel n St Ar Ah Γ K) (M' : RoundModel n St' Ar Ah Γ K)
    (ψ : St → St') : Prop where
  /-- the terminal flag

  * `self`: the simulation
  * `s`: the state -/
  terminal : ∀ s, M'.terminal (ψ s) = M.terminal s
  /-- the robot's menu

  * `self`: the simulation
  * `s`: the state -/
  robotMenu : ∀ s, M'.robotMenu (ψ s) = M.robotMenu s
  /-- every human's menu

  * `self`: the simulation
  * `i`: the human
  * `s`: the state -/
  humanMenu : ∀ i s, M'.humanMenu i (ψ s) = M.humanMenu i s
  /-- the transitions, carried along `ψ`

  * `self`: the simulation
  * `s`: the state
  * `ar`: the robot's action
  * `as`: the humans' joint action -/
  trans : ∀ s ar as, M'.trans (ψ s) ar as = (M.trans s ar as).map ψ
  /-- the rank

  * `self`: the simulation
  * `s`: the state -/
  rank : ∀ s, M'.rank (ψ s) = M.rank s
  /-- the targets

  * `self`: the simulation
  * `g`: the goal label
  * `s`: the state -/
  target : ∀ g s, M'.target g (ψ s) = M.target g s
  /-- the conditional joint laws of the humans

  * `self`: the simulation
  * `i`: the human
  * `g`: the goal label
  * `s`: the state -/
  cond : ∀ i g s, M'.cond i g (ψ s) = M.cond i g s
  /-- the joint law of the humans

  * `self`: the simulation
  * `s`: the state -/
  joint : ∀ s, M'.joint (ψ s) = M.joint s

/-- **a delay keeps a profile that is a policy**: with the point masses on the single actions at
the new state, the profile of the delay before `s₀` is a policy if that of `M` is.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal
  labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `M`: the model
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `πr`: the robot's policy (implicit)
* `πh`: the humans' policies (implicit)
* `hπ`: the profile of `M` under `πr` and `πh` is a policy

The result is that the profile of `M.delay s₀ ar ah` under `delayPolicy πr ar` and the
`delayPolicy (πh i) ah` is a policy. -/
theorem levelCOps_delay_isPolicy [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] [Semiring K]
    [PartialOrder K] [IsOrderedRing K] (M : RoundModel n St Ar Ah Γ K) (s₀ : St) (ar : Ar)
    (ah : Ah) {πr : St → FinDist K Ar} {πh : Fin n → St → FinDist K Ah}
    (hπ : (M.toRoundForm.toProfile πr πh).IsPolicy) :
    ((M.delay s₀ ar ah).toRoundForm.toProfile (delayPolicy πr ar)
      fun i => delayPolicy (πh i) ah).IsPolicy := by
  obtain ⟨hr, hh⟩ := M.toRoundForm.levelCOps_isPolicy_of_toProfile hπ
  refine RoundForm.toProfile_isPolicy _ (fun x => ?_) (fun h x => ?_)
  · cases x with
    | none =>
      exact ⟨fun a ha => by rw [FinDist.Charges.of_pure ha]; exact List.mem_singleton_self ar,
        fun _ => FinDist.isProb_pure _⟩
    | some s => exact hr s
  · cases x with
    | none =>
      exact ⟨fun a ha => by rw [FinDist.Charges.of_pure ha]; exact List.mem_singleton_self ah,
        fun _ => FinDist.isProb_pure _⟩
    | some s => exact hh h s

end RoundModel

namespace TickSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- **the aimed policy is a policy at the draws** in an admissible situation, for a goal of a
counted human (the third part of `TickSit.levelCEnd_goal`, over any field with a linear order).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `σ`: the situation (implicit)
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: a state, at which `h` is counted

The result is `(σ.H.aimed σ.W.toEventGameForm σ.π h g).IsPolicyAtDraws σ.W.toEventGameForm`. -/
theorem levelCOps_aimed_isPolicy {σ : TickSit K} (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) (x : σ.X) :
    (σ.H.aimed σ.W.toEventGameForm σ.π h g).IsPolicyAtDraws σ.W.toEventGameForm := by
  obtain ⟨goals, target, volume, hL⟩ := hA.1.listed h hg.1
  have ha : (σ.H.goals h).aims g = [g] := by rw [hL]; rfl
  exact HumanModel.aimed_isPolicy hA.1.dataWF.1 hA.2.1 (x := x)
    (by rw [hA.1.relevant_eq x]; exact hg.1) hg.2 (by rw [ha]; exact List.mem_singleton_self g)

/-- **the path law has mass 1** in an admissible situation, under the policy aimed at a goal of a
counted human, at every fuel and every state.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation (implicit)
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `k`: the fuel
* `x`: the state

The result is `(σ.W.pathLaw (σ.H.aimed σ.W.toEventGameForm σ.π h g) k x).mass = 1`. -/
theorem levelCOps_mass_pathLaw {σ : TickSit K} (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) (k : ℕ) (x : σ.X) :
    (σ.W.pathLaw (σ.H.aimed σ.W.toEventGameForm σ.π h g) k x).mass = 1 :=
  (σ.W.pathLaw_isProb hA.1.gameWF _ (levelCOps_aimed_isPolicy hA hg x) k x).2

end TickSit

namespace SemiMarkovSit

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- **the aimed policy is a policy at the draws** in an admissible situation of the SemiMarkov
domain, for a goal of a counted human.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `σ`: the situation (implicit)
* `wc`: the states of weak coverage (implicit)
* `hA`: `σ` is admissible with weak coverage at `wc`
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: a state, at which `h` is counted

The result is `(σ.H.aimed σ.W.toEventGameForm σ.π h g).IsPolicyAtDraws σ.W.toEventGameForm`. -/
theorem levelCOps_aimed_isPolicy {σ : SemiMarkovSit K} {wc : σ.X → Bool} (hA : σ.AdmAt wc)
    {h : σ.S.M} {g : σ.Γ} (hg : σ.IsGoal h g) (x : σ.X) :
    (σ.H.aimed σ.W.toEventGameForm σ.π h g).IsPolicyAtDraws σ.W.toEventGameForm := by
  obtain ⟨goals, target, volume, hL⟩ := hA.1.listed h hg.1
  have ha : (σ.H.goals h).aims g = [g] := by rw [hL]; rfl
  exact HumanModel.aimed_isPolicy hA.1.dataWF.1 hA.2.1 (x := x)
    (by rw [hA.1.relevant_eq x]; exact hg.1) hg.2 (by rw [ha]; exact List.mem_singleton_self g)

/-- **the path law has mass 1** in an admissible situation of the SemiMarkov domain, under the
policy aimed at a goal of a counted human, at every fuel and every state.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered field
  (implicit)
* `σ`: the situation (implicit)
* `wc`: the states of weak coverage (implicit)
* `hA`: `σ` is admissible with weak coverage at `wc`
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `k`: the fuel
* `x`: the state

The result is `(σ.W.pathLaw (σ.H.aimed σ.W.toEventGameForm σ.π h g) k x).mass = 1`. -/
theorem levelCOps_mass_pathLaw {σ : SemiMarkovSit K} {wc : σ.X → Bool} (hA : σ.AdmAt wc)
    {h : σ.S.M} {g : σ.Γ} (hg : σ.IsGoal h g) (k : ℕ) (x : σ.X) :
    (σ.W.pathLaw (σ.H.aimed σ.W.toEventGameForm σ.π h g) k x).mass = 1 :=
  (σ.W.pathLaw_isProb hA.1.gameWF _ (levelCOps_aimed_isPolicy hA hg x) k x).2

end SemiMarkovSit

namespace TickModel

variable {n : ℕ} {St St' Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq St'] [DecidableEq Ar]
  [DecidableEq Ah]

/-- **the path law along a simulation**, in the situations of two models of the Tick domain:
under the policies aimed at the same goal, the path law of `M'` from the copy of `x` is that of
`M` from `x` with every move carried along `ψ`, at every fuel.

* `n`, `St`, `St'`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the two types of states, the
  actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable
  equality of them
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws
* `M`: the model of the states `St`
* `M'`: the model of the states `St'`
* `ψ`: the map of the states
* `hS`: `M'` simulates `M` along `ψ`
* `πr`, `πh`: the robot's and the humans' policies on `M`
* `πr'`, `πh'`: the same on `M'`
* `hπ`: `πr' (ψ s) = πr s`
* `h`: the human whose goal is pursued
* `g`: the goal
* `k`: the fuel
* `x`: the state

The result is the equality of the two path laws. -/
theorem levelCOps_pathLaw_sim [Field K] [DecidableEq K] (M : TickModel n St Ar Ah Γ K)
    (M' : TickModel n St' Ar Ah Γ K) (ψ : St → St')
    (hS : M.toRoundModel.LevelCOpsSim M'.toRoundModel ψ) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (πr' : St' → FinDist K Ar)
    (πh' : Fin n → St' → FinDist K Ah) (hπ : ∀ s, πr' (ψ s) = πr s) (h : RoundMover n) (g : Γ)
    (k : ℕ) (x : RoundState St Ar Ah) :
    (M'.sit πr' πh').W.pathLaw ((M'.sit πr' πh').H.aimed (M'.sit πr' πh').W.toEventGameForm
        (M'.sit πr' πh').π h g) k (x.map ψ id)
      = ((M.sit πr πh).W.pathLaw ((M.sit πr πh).H.aimed (M.sit πr πh).W.toEventGameForm
          (M.sit πr πh).π h g) k x).map
          (List.map (RoundForm.levelCOpsMove M.toRoundForm M'.toRoundForm ψ)) := by
  cases h with
  | human j =>
    exact RoundForm.levelCOps_pathLaw_map M.toRoundForm M'.toRoundForm _ rfl _ rfl ψ
      hS.terminal hS.robotMenu hS.humanMenu hS.trans πr πh (M.cond j g) πr' πh' (M'.cond j g)
      hπ (hS.cond j g) k x
  | robot =>
    exact RoundForm.levelCOps_pathLaw_map M.toRoundForm M'.toRoundForm _ rfl _ rfl ψ
      hS.terminal hS.robotMenu hS.humanMenu hS.trans πr πh M.joint πr' πh' M'.joint
      hπ hS.joint k x
  | chance =>
    exact RoundForm.levelCOps_pathLaw_map M.toRoundForm M'.toRoundForm _ rfl _ rfl ψ
      hS.terminal hS.robotMenu hS.humanMenu hS.trans πr πh M.joint πr' πh' M'.joint
      hπ hS.joint k x

/-- **the law of the histories along a simulation**: as `levelCOps_pathLaw_sim`, with the fuel of
the rank, which the copy keeps.

* `n`, `St`, `St'`, `Ar`, `Ah`, `Γ`, `K`: as in `levelCOps_pathLaw_sim` (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`,
  `[DecidableEq K]`: as in `levelCOps_pathLaw_sim`
* `M`, `M'`, `ψ`, `hS`, `πr`, `πh`, `πr'`, `πh'`, `hπ`, `h`, `g`: as in `levelCOps_pathLaw_sim`
* `x`: the state

The result is `(M'.sit πr' πh').law h g (x.map ψ id)` equal to `(M.sit πr πh).law h g x` with
every move carried along `ψ`. -/
theorem levelCOps_law_sim [Field K] [DecidableEq K] (M : TickModel n St Ar Ah Γ K)
    (M' : TickModel n St' Ar Ah Γ K) (ψ : St → St')
    (hS : M.toRoundModel.LevelCOpsSim M'.toRoundModel ψ) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (πr' : St' → FinDist K Ar)
    (πh' : Fin n → St' → FinDist K Ah) (hπ : ∀ s, πr' (ψ s) = πr s) (h : RoundMover n) (g : Γ)
    (x : RoundState St Ar Ah) :
    (M'.sit πr' πh').law h g (x.map ψ id)
      = ((M.sit πr πh).law h g x).map
          (List.map (RoundForm.levelCOpsMove M.toRoundForm M'.toRoundForm ψ)) := by
  have hrk : M'.toWorld.rank (x.map ψ id) = M.toWorld.rank x := by
    cases x <;> simp [toWorld, toGame, RoundForm.toGame, RoundState.map, hS.rank]
  simp only [TickSit.law, EventGameForm.pathLawFrom]
  show M'.toWorld.pathLaw _ (M'.toWorld.rank (x.map ψ id)) _ = _
  rw [hrk]
  exact levelCOps_pathLaw_sim M M' ψ hS πr πh πr' πh' hπ h g _ x

/-- **the targets along a simulation**.

* `n`, `St`, `St'`, `Ar`, `Ah`, `Γ`, `K`: as in `levelCOps_pathLaw_sim` (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`,
  `[DecidableEq K]`: as in `levelCOps_pathLaw_sim`
* `M`, `M'`, `ψ`, `hS`: as in `levelCOps_pathLaw_sim`
* `πr`, `πh`, `πr'`, `πh'`: the policies of the two situations
* `h`: the human
* `g`: the goal
* `y`: the state

The result is `(M'.sit πr' πh').target h g (y.map ψ id) = (M.sit πr πh).target h g y`. -/
theorem levelCOps_target_sim [Field K] [DecidableEq K] (M : TickModel n St Ar Ah Γ K)
    (M' : TickModel n St' Ar Ah Γ K) (ψ : St → St')
    (hS : M.toRoundModel.LevelCOpsSim M'.toRoundModel ψ) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (πr' : St' → FinDist K Ar)
    (πh' : Fin n → St' → FinDist K Ah) (h : RoundMover n) (g : Γ) (y : RoundState St Ar Ah) :
    (M'.sit πr' πh').target h g (y.map ψ id) = (M.sit πr πh).target h g y := by
  cases h <;>
    simp [TickSit.target, TickModel.sit, toHumanModel, RoundModel.toHumanModel, GoalSet.listed,
      Meaning.reachTarget, RoundForm.levelCOps_stage_map, RoundForm.levelCOps_base_map,
      hS.target]

/-- **the law of the hitting time along a simulation**: if the clock of the copy of every state
is that of the state plus `c`, the laws of the hitting time at `x` and at its copy are equal
(hypothesis-free otherwise: no admissibility is needed).

* `n`, `St`, `St'`, `Ar`, `Ah`, `Γ`, `K`: as in `levelCOps_pathLaw_sim` (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`,
  `[DecidableEq K]`: as in `levelCOps_pathLaw_sim`
* `M`, `M'`, `ψ`, `hS`: as in `levelCOps_pathLaw_sim`
* `c`: the shift of the clock
* `hc`: `M'.clock (ψ s) = M.clock s + c`
* `πr`, `πh`, `πr'`, `πh'`, `hπ`, `h`, `g`: as in `levelCOps_pathLaw_sim`
* `x`: the state

The result is `(M'.sit πr' πh').hitTimeLaw h g (x.map ψ id) = (M.sit πr πh).hitTimeLaw h g x`. -/
theorem levelCOps_hitTimeLaw_sim [Field K] [DecidableEq K] (M : TickModel n St Ar Ah Γ K)
    (M' : TickModel n St' Ar Ah Γ K) (ψ : St → St')
    (hS : M.toRoundModel.LevelCOpsSim M'.toRoundModel ψ) (c : ℤ)
    (hc : ∀ s, M'.clock (ψ s) = M.clock s + c) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (πr' : St' → FinDist K Ar)
    (πh' : Fin n → St' → FinDist K Ah) (hπ : ∀ s, πr' (ψ s) = πr s) (h : RoundMover n) (g : Γ)
    (x : RoundState St Ar Ah) :
    (M'.sit πr' πh').hitTimeLaw h g (x.map ψ id) = (M.sit πr πh).hitTimeLaw h g x := by
  have hf : ∀ hist, (M'.sit πr' πh').W.hitTime (M'.sit πr' πh').t
      ((M'.sit πr' πh').target h g) (x.map ψ id)
        (hist.map (RoundForm.levelCOpsMove M.toRoundForm M'.toRoundForm ψ))
      = (M.sit πr πh).W.hitTime (M.sit πr πh).t ((M.sit πr πh).target h g) x hist :=
    fun hist => RoundForm.levelCOps_hitTime_map M.toRoundForm M'.toRoundForm _ rfl _ rfl ψ
      M.time M'.time c (fun y => by simp [time, RoundForm.levelCOps_base_map, hc]) _ _
      (levelCOps_target_sim M M' ψ hS πr πh πr' πh' h g) x hist
  unfold TickSit.hitTimeLaw
  rw [levelCOps_law_sim M M' ψ hS πr πh πr' πh' hπ h g x]
  exact (FinDist.levelCOps_map_map _ _ _).trans (congrArg (fun f => FinDist.map f _) (funext hf))

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **a delay simulates its model** along `some`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[One K]`: the weight 1 of the point masses
* `M`: the model
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `d`: the duration of the delay

The result is `M.toRoundModel.LevelCOpsSim (M.delay s₀ ar ah d).toRoundModel some`. -/
theorem levelCOps_delay_sim [One K] (M : TickModel n St Ar Ah Γ K) (s₀ : St) (ar : Ar)
    (ah : Ah) (d : Bool) : M.toRoundModel.LevelCOpsSim (M.delay s₀ ar ah d).toRoundModel some :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ => rfl⟩

/-- the rank of the start of a round at a state of positive rank, as `k + n + 2`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `s`: the state (implicit)
* `hr`: `0 < M.rank s`

The result is `M.toWorld.rank (round s) = ((n + 2) * (M.rank s - 1) + n + 1) + n + 2`. -/
theorem levelCOps_rank_pos [Semiring K] (M : TickModel n St Ar Ah Γ K) {s : St}
    (hr : 0 < M.rank s) :
    M.toWorld.rank (.round s) = ((n + 2) * (M.rank s - 1) + n + 1) + n + 2 := by
  change (n + 2) * M.rank s + (n + 1) = _
  obtain ⟨r, hr'⟩ : ∃ r, M.rank s = r + 1 := ⟨M.rank s - 1, by omega⟩
  rw [hr', Nat.add_sub_cancel]
  ring

/-- **the next start state after a new round, in support**, in the situation of a model of the
Tick domain: `RoundForm.levelCOps_charges_newRound` with the fuel of the rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws
* `M`: the model
* `πr`, `πh`: the robot's and the humans' policies
* `h`: the human whose goal is pursued
* `g`: the goal
* `s`: the state (implicit)
* `ar`: the robot's action (implicit)
* `hs`: `s` is not terminal
* `har`: `ar` is on the robot's menu at `s`
* `hπ`: `πr s` charges `ar` only
* `hr`: `0 < M.rank s`
* `y`: the next start state (implicit)
* `hy`: the law of the next start state from `round s` charges `y`

The result is `∃ as s'`, `M.trans s ar as` charges `s'` and `y = round s'`. -/
theorem levelCOps_nextLaw_charges_newRound [Field K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (h : RoundMover n) (g : Γ) {s : St} {ar : Ar} (hs : M.terminal s = false)
    (har : ar ∈ M.robotMenu s) (hπ : ∀ a, (πr s).Charges a → a = ar) (hr : 0 < M.rank s)
    {y : RoundState St Ar Ah} (hy : ((M.sit πr πh).nextLaw h g (.round s)).Charges y) :
    ∃ as s', (M.trans s ar as).Charges s' ∧ y = .round s' := by
  obtain ⟨hist, hc, rfl⟩ := FinDist.charges_map_iff.1 hy
  simp only [TickSit.law, EventGameForm.pathLawFrom] at hc
  change (M.toWorld.pathLaw _ (M.toWorld.rank (.round s)) _).Charges hist at hc
  rw [levelCOps_rank_pos M hr] at hc
  cases h with
  | human j =>
    obtain ⟨as, s', h1, h2⟩ := RoundForm.levelCOps_charges_newRound M.toRoundForm
      M.toWorld.toEventGameForm rfl πr πh (M.cond j g) hs har hπ _ hist hc
    exact ⟨as, s', h1, (congrArg (fun o => Option.getD o (RoundState.round s)) h2).trans rfl⟩
  | robot =>
    obtain ⟨as, s', h1, h2⟩ := RoundForm.levelCOps_charges_newRound M.toRoundForm
      M.toWorld.toEventGameForm rfl πr πh M.joint hs har hπ _ hist hc
    exact ⟨as, s', h1, (congrArg (fun o => Option.getD o (RoundState.round s)) h2).trans rfl⟩
  | chance =>
    obtain ⟨as, s', h1, h2⟩ := RoundForm.levelCOps_charges_newRound M.toRoundForm
      M.toWorld.toEventGameForm rfl πr πh M.joint hs har hπ _ hist hc
    exact ⟨as, s', h1, (congrArg (fun o => Option.getD o (RoundState.round s)) h2).trans rfl⟩

/-- **the law of the next start state after a new round**, in the situation of a model of the
Tick domain: `RoundForm.levelCOps_expect_newRound` with the fuel of the rank, read on the
denotation.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `levelCOps_nextLaw_charges_newRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[DecidableEq K]`: as
  in `levelCOps_nextLaw_charges_newRound`
* `M`, `πr`, `πh`, `h`, `g`: as in `levelCOps_nextLaw_charges_newRound`
* `s`: the state (implicit)
* `ar`: the robot's action (implicit)
* `ah`: the humans' action (implicit)
* `hs`: `s` is not terminal
* `har`: `ar` is on the robot's menu at `s`
* `hah`: every human's menu at `s` is `[ah]`
* `hπ`: `πr s = pure ar`
* `hν`: every conditional joint law at `s` is `pure (replicate n ah)`
* `hj`: so is the joint law
* `hr`: `0 < M.rank s`

The result is the denotation of the law of the next start state from `round s` as the
expectation under `M.trans s ar (replicate n ah)` of the mass of the path law from `round s'`
times the point mass at `round s'`. -/
theorem levelCOps_nextLaw_toFinsupp_newRound [Field K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (h : RoundMover n) (g : Γ) {s : St} {ar : Ar} {ah : Ah} (hs : M.terminal s = false)
    (har : ar ∈ M.robotMenu s) (hah : ∀ i, M.humanMenu i s = [ah]) (hπ : πr s = FinDist.pure ar)
    (hν : ∀ j g, M.cond j g s = FinDist.pure (List.replicate n ah))
    (hj : M.joint s = FinDist.pure (List.replicate n ah)) (hr : 0 < M.rank s) :
    ((M.sit πr πh).nextLaw h g (.round s)).toFinsupp =
      (M.trans s ar (List.replicate n ah)).expect fun s' =>
        ((M.sit πr πh).W.pathLaw ((M.sit πr πh).H.aimed (M.sit πr πh).W.toEventGameForm
          (M.sit πr πh).π h g) ((n + 2) * (M.rank s - 1) + n + 1) (.round s')).mass •
          Finsupp.single (RoundState.round s') (1 : K) := by
  unfold TickSit.nextLaw FinDist.toFinsupp
  rw [FinDist.expect_map]
  simp only [TickSit.law, EventGameForm.pathLawFrom]
  change (M.toWorld.pathLaw _ (M.toWorld.rank (.round s)) _).expect _ = _
  rw [levelCOps_rank_pos M hr]
  cases h with
  | human j =>
    exact RoundForm.levelCOps_expect_newRound M.toRoundForm M.toWorld.toEventGameForm rfl πr πh
      (M.cond j g) hs har hah hπ (hν j g) (fun y => Finsupp.single y (1 : K)) _ _
  | robot =>
    exact RoundForm.levelCOps_expect_newRound M.toRoundForm M.toWorld.toEventGameForm rfl πr πh
      M.joint hs har hah hπ hj (fun y => Finsupp.single y (1 : K)) _ _
  | chance =>
    exact RoundForm.levelCOps_expect_newRound M.toRoundForm M.toWorld.toEventGameForm rfl πr πh
      M.joint hs har hah hπ hj (fun y => Finsupp.single y (1 : K)) _ _

/-- **the mass of the path law over a new round**: the transition at the single actions weighted
by the masses of the path laws after it.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `levelCOps_nextLaw_charges_newRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[DecidableEq K]`: as
  in `levelCOps_nextLaw_charges_newRound`
* `M`, `πr`, `πh`, `h`, `g`: as in `levelCOps_nextLaw_charges_newRound`
* `s`, `ar`, `ah`, `hs`, `har`, `hah`, `hπ`, `hν`, `hj`: as in
  `levelCOps_nextLaw_toFinsupp_newRound`
* `k`: the fuel after the round

The result is the mass of the path law from `round s` with the fuel `k + n + 2` as the expectation
under `M.trans s ar (replicate n ah)` of the mass of the path law from `round s'` with the fuel
`k`. -/
theorem levelCOps_mass_newRound [Field K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (h : RoundMover n) (g : Γ) {s : St} {ar : Ar} {ah : Ah} (hs : M.terminal s = false)
    (har : ar ∈ M.robotMenu s) (hah : ∀ i, M.humanMenu i s = [ah]) (hπ : πr s = FinDist.pure ar)
    (hν : ∀ j g, M.cond j g s = FinDist.pure (List.replicate n ah))
    (hj : M.joint s = FinDist.pure (List.replicate n ah)) (k : ℕ) :
    ((M.sit πr πh).W.pathLaw ((M.sit πr πh).H.aimed (M.sit πr πh).W.toEventGameForm
        (M.sit πr πh).π h g) (k + n + 2) (.round s)).mass =
      (M.trans s ar (List.replicate n ah)).expect fun s' =>
        ((M.sit πr πh).W.pathLaw ((M.sit πr πh).H.aimed (M.sit πr πh).W.toEventGameForm
          (M.sit πr πh).π h g) k (.round s')).mass := by
  have e : ∀ (d : FinDist K St) (f : St → K), (d.expect fun s' => f s' • (1 : K)) = d.expect f :=
    fun d f => by simp only [smul_eq_mul, mul_one]
  rw [FinDist.mass_eq_expect, ← e]
  cases h with
  | human j =>
    exact RoundForm.levelCOps_expect_newRound M.toRoundForm M.toWorld.toEventGameForm rfl πr πh
      (M.cond j g) hs har hah hπ (hν j g) (fun _ => (1 : K)) (.round s) k
  | robot =>
    exact RoundForm.levelCOps_expect_newRound M.toRoundForm M.toWorld.toEventGameForm rfl πr πh
      M.joint hs har hah hπ hj (fun _ => (1 : K)) (.round s) k
  | chance =>
    exact RoundForm.levelCOps_expect_newRound M.toRoundForm M.toWorld.toEventGameForm rfl πr πh
      M.joint hs har hah hπ hj (fun _ => (1 : K)) (.round s) k

/-- **a delay does not lead out of the Tick domain, for a model with its laws**: if `M` has the
laws of the Tick domain (`M.WF`) and its situation is admissible, so is the situation of the delay
before `s₀`, with the single actions at the new state (by `toWorld_isTick`, `delay_wf` and
`delay_weak`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `d`: the duration of the delay (`true` for one unit of time)
* `hWF`: the laws of `M`
* `hM`: the situation of `M` is admissible

The result is that the situation of `M.delay s₀ ar ah d` is admissible. -/
theorem levelCOps_delay_sit_adm_of_wf [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq K] (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool) (hWF : M.WF)
    (hM : (M.sit πr πh).Adm) :
    ((M.delay s₀ ar ah d).sit (delayPolicy πr ar)
      fun i => RoundModel.delayPolicy (πh i) ah).Adm := by
  obtain ⟨-, hπ, hw⟩ := hM
  exact ⟨(M.delay s₀ ar ah d).toWorld_isTick (delay_wf hWF s₀ ar ah d),
    M.toRoundModel.levelCOps_delay_isPolicy s₀ ar ah hπ,
    delay_weak M hWF s₀ ar ah d (M.toRoundForm.levelCOps_isPolicy_of_toProfile hπ).1 πh _ hw⟩

end TickModel

namespace SemiMarkovModel

variable {n : ℕ} {St St' Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq St'] [DecidableEq Ar]
  [DecidableEq Ah]

/-- **the path law along a simulation**, in the situations of two models of the SemiMarkov
domain (as `TickModel.levelCOps_pathLaw_sim`).

* `n`, `St`, `St'`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the two types of states, the
  actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable
  equality of them
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws
* `M`: the model of the states `St`
* `M'`: the model of the states `St'`
* `ψ`: the map of the states
* `hS`: `M'` simulates `M` along `ψ`
* `πr`, `πh`: the robot's and the humans' policies on `M`
* `πr'`, `πh'`: the same on `M'`
* `hπ`: `πr' (ψ s) = πr s`
* `h`: the human whose goal is pursued
* `g`: the goal
* `k`: the fuel
* `x`: the state

The result is the equality of the two path laws, every move carried along `ψ`. -/
theorem levelCOps_pathLaw_sim [Field K] [DecidableEq K] (M : SemiMarkovModel n St Ar Ah Γ K)
    (M' : SemiMarkovModel n St' Ar Ah Γ K) (ψ : St → St')
    (hS : M.toRoundModel.LevelCOpsSim M'.toRoundModel ψ) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (πr' : St' → FinDist K Ar)
    (πh' : Fin n → St' → FinDist K Ah) (hπ : ∀ s, πr' (ψ s) = πr s) (h : RoundMover n) (g : Γ)
    (k : ℕ) (x : RoundState St Ar Ah) :
    (M'.sit πr' πh').W.pathLaw ((M'.sit πr' πh').H.aimed (M'.sit πr' πh').W.toEventGameForm
        (M'.sit πr' πh').π h g) k (x.map ψ id)
      = ((M.sit πr πh).W.pathLaw ((M.sit πr πh).H.aimed (M.sit πr πh).W.toEventGameForm
          (M.sit πr πh).π h g) k x).map
          (List.map (RoundForm.levelCOpsMove M.toRoundForm M'.toRoundForm ψ)) := by
  cases h with
  | human j =>
    exact RoundForm.levelCOps_pathLaw_map M.toRoundForm M'.toRoundForm _ rfl _ rfl ψ
      hS.terminal hS.robotMenu hS.humanMenu hS.trans πr πh (M.cond j g) πr' πh' (M'.cond j g)
      hπ (hS.cond j g) k x
  | robot =>
    exact RoundForm.levelCOps_pathLaw_map M.toRoundForm M'.toRoundForm _ rfl _ rfl ψ
      hS.terminal hS.robotMenu hS.humanMenu hS.trans πr πh M.joint πr' πh' M'.joint
      hπ hS.joint k x
  | chance =>
    exact RoundForm.levelCOps_pathLaw_map M.toRoundForm M'.toRoundForm _ rfl _ rfl ψ
      hS.terminal hS.robotMenu hS.humanMenu hS.trans πr πh M.joint πr' πh' M'.joint
      hπ hS.joint k x

/-- **the law of the histories along a simulation**, with the fuel of the rank.

* `n`, `St`, `St'`, `Ar`, `Ah`, `Γ`, `K`: as in `levelCOps_pathLaw_sim` (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`,
  `[DecidableEq K]`: as in `levelCOps_pathLaw_sim`
* `M`, `M'`, `ψ`, `hS`, `πr`, `πh`, `πr'`, `πh'`, `hπ`, `h`, `g`: as in `levelCOps_pathLaw_sim`
* `x`: the state

The result is `(M'.sit πr' πh').law h g (x.map ψ id)` equal to `(M.sit πr πh).law h g x` with
every move carried along `ψ`. -/
theorem levelCOps_law_sim [Field K] [DecidableEq K] (M : SemiMarkovModel n St Ar Ah Γ K)
    (M' : SemiMarkovModel n St' Ar Ah Γ K) (ψ : St → St')
    (hS : M.toRoundModel.LevelCOpsSim M'.toRoundModel ψ) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (πr' : St' → FinDist K Ar)
    (πh' : Fin n → St' → FinDist K Ah) (hπ : ∀ s, πr' (ψ s) = πr s) (h : RoundMover n) (g : Γ)
    (x : RoundState St Ar Ah) :
    (M'.sit πr' πh').law h g (x.map ψ id)
      = ((M.sit πr πh).law h g x).map
          (List.map (RoundForm.levelCOpsMove M.toRoundForm M'.toRoundForm ψ)) := by
  have hrk : M'.toWorld.rank (x.map ψ id) = M.toWorld.rank x := by
    cases x <;> simp [toWorld, toGame, RoundForm.toGame, RoundState.map, hS.rank]
  simp only [SemiMarkovSit.law, EventGameForm.pathLawFrom]
  show M'.toWorld.pathLaw _ (M'.toWorld.rank (x.map ψ id)) _ = _
  rw [hrk]
  exact levelCOps_pathLaw_sim M M' ψ hS πr πh πr' πh' hπ h g _ x

/-- **the targets along a simulation**.

* `n`, `St`, `St'`, `Ar`, `Ah`, `Γ`, `K`: as in `levelCOps_pathLaw_sim` (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`,
  `[DecidableEq K]`: as in `levelCOps_pathLaw_sim`
* `M`, `M'`, `ψ`, `hS`: as in `levelCOps_pathLaw_sim`
* `πr`, `πh`, `πr'`, `πh'`: the policies of the two situations
* `h`: the human
* `g`: the goal
* `y`: the state

The result is `(M'.sit πr' πh').target h g (y.map ψ id) = (M.sit πr πh).target h g y`. -/
theorem levelCOps_target_sim [Field K] [DecidableEq K] (M : SemiMarkovModel n St Ar Ah Γ K)
    (M' : SemiMarkovModel n St' Ar Ah Γ K) (ψ : St → St')
    (hS : M.toRoundModel.LevelCOpsSim M'.toRoundModel ψ) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (πr' : St' → FinDist K Ar)
    (πh' : Fin n → St' → FinDist K Ah) (h : RoundMover n) (g : Γ) (y : RoundState St Ar Ah) :
    (M'.sit πr' πh').target h g (y.map ψ id) = (M.sit πr πh).target h g y := by
  cases h <;>
    simp [SemiMarkovSit.target, SemiMarkovModel.sit, toHumanModel, RoundModel.toHumanModel,
      GoalSet.listed, Meaning.reachTarget, RoundForm.levelCOps_stage_map,
      RoundForm.levelCOps_base_map, hS.target]

/-- **the law of the hitting time along a simulation**, in two timed situations: if the time of
the copy of every state is that of the state plus `c`, the laws of the hitting time at `x` and at
its copy are equal.

* `n`, `St`, `St'`, `Ar`, `Ah`, `Γ`, `K`: as in `levelCOps_pathLaw_sim` (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`,
  `[DecidableEq K]`: as in `levelCOps_pathLaw_sim`
* `M`, `M'`, `ψ`, `hS`, `πr`, `πh`, `πr'`, `πh'`, `hπ`: as in `levelCOps_pathLaw_sim`
* `t`, `τ`: the time and the event time of the timed situation of `M`
* `t'`, `τ'`: those of the timed situation of `M'`
* `c`: the shift of the time
* `ht`: `t' (y.map ψ id) = t y + c`
* `h`: the human
* `g`: the goal
* `x`: the state

The result is the equality of the two laws of the hitting time. -/
theorem levelCOps_hitTimeLaw_sim [Field K] [DecidableEq K] (M : SemiMarkovModel n St Ar Ah Γ K)
    (M' : SemiMarkovModel n St' Ar Ah Γ K) (ψ : St → St')
    (hS : M.toRoundModel.LevelCOpsSim M'.toRoundModel ψ) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (πr' : St' → FinDist K Ar)
    (πh' : Fin n → St' → FinDist K Ah) (hπ : ∀ s, πr' (ψ s) = πr s) (t τ : RoundState St Ar Ah → K)
    (t' τ' : RoundState St' Ar Ah → K) (c : K) (ht : ∀ y, t' (y.map ψ id) = t y + c)
    (h : RoundMover n) (g : Γ) (x : RoundState St Ar Ah) :
    (TimedSit.mk (M'.sit πr' πh') t' τ').hitTimeLaw h g (x.map ψ id)
      = (TimedSit.mk (M.sit πr πh) t τ).hitTimeLaw h g x := by
  have hf : ∀ hist, (M'.sit πr' πh').W.hitTimeIn t' ((M'.sit πr' πh').target h g) (x.map ψ id)
        (hist.map (RoundForm.levelCOpsMove M.toRoundForm M'.toRoundForm ψ))
      = (M.sit πr πh).W.hitTimeIn t ((M.sit πr πh).target h g) x hist :=
    fun hist => RoundForm.levelCOps_hitTime_map M.toRoundForm M'.toRoundForm _ rfl _ rfl ψ
      t t' c ht _ _ (levelCOps_target_sim M M' ψ hS πr πh πr' πh' h g) x hist
  unfold TimedSit.hitTimeLaw
  rw [show (TimedSit.mk (M'.sit πr' πh') t' τ').law h g (x.map ψ id) = _ from
    levelCOps_law_sim M M' ψ hS πr πh πr' πh' hπ h g x]
  exact (FinDist.levelCOps_map_map _ _ _).trans (congrArg (fun f => FinDist.map f _) (funext hf))

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **a delay simulates its model** along `some`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[One K]`: the weight 1 of the point masses
* `M`: the model
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `l`: the law of the new wait

The result is `M.toRoundModel.LevelCOpsSim (M.delay s₀ ar ah l).toRoundModel some`. -/
theorem levelCOps_delay_sim [One K] (M : SemiMarkovModel n St Ar Ah Γ K) (s₀ : St) (ar : Ar)
    (ah : Ah) (l : WaitLaw K) :
    M.toRoundModel.LevelCOpsSim (M.delay s₀ ar ah l).toRoundModel some :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ => rfl⟩

/-- the rank of the start of a round at a state of positive rank, as `k + n + 2`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `s`: the state (implicit)
* `hr`: `0 < M.rank s`

The result is `M.toWorld.rank (round s) = ((n + 2) * (M.rank s - 1) + n + 1) + n + 2`. -/
theorem levelCOps_rank_pos [Semiring K] (M : SemiMarkovModel n St Ar Ah Γ K) {s : St}
    (hr : 0 < M.rank s) :
    M.toWorld.rank (.round s) = ((n + 2) * (M.rank s - 1) + n + 1) + n + 2 := by
  change (n + 2) * M.rank s + (n + 1) = _
  obtain ⟨r, hr'⟩ : ∃ r, M.rank s = r + 1 := ⟨M.rank s - 1, by omega⟩
  rw [hr', Nat.add_sub_cancel]
  ring

/-- **the next start state after a new round, in support**, in a timed situation of a model of
the SemiMarkov domain (as `TickModel.levelCOps_nextLaw_charges_newRound`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws
* `M`: the model
* `πr`, `πh`: the robot's and the humans' policies
* `t`, `τ`: the time and the event time of the timed situation
* `h`: the human whose goal is pursued
* `g`: the goal
* `s`: the state (implicit)
* `ar`: the robot's action (implicit)
* `hs`: `s` is not terminal
* `har`: `ar` is on the robot's menu at `s`
* `hπ`: `πr s` charges `ar` only
* `hr`: `0 < M.rank s`
* `y`: the next start state (implicit)
* `hy`: the law of the next start state from `round s` charges `y`

The result is `∃ as s'`, `M.trans s ar as` charges `s'` and `y = round s'`. -/
theorem levelCOps_nextLaw_charges_newRound [Field K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (t τ : RoundState St Ar Ah → K) (h : RoundMover n) (g : Γ)
    {s : St} {ar : Ar} (hs : M.terminal s = false) (har : ar ∈ M.robotMenu s)
    (hπ : ∀ a, (πr s).Charges a → a = ar) (hr : 0 < M.rank s) {y : RoundState St Ar Ah}
    (hy : ((TimedSit.mk (M.sit πr πh) t τ).nextLaw h g (.round s)).Charges y) :
    ∃ as s', (M.trans s ar as).Charges s' ∧ y = .round s' := by
  obtain ⟨hist, hc, rfl⟩ := FinDist.charges_map_iff.1 hy
  simp only [SemiMarkovSit.law, EventGameForm.pathLawFrom] at hc
  change (M.toWorld.pathLaw _ (M.toWorld.rank (.round s)) _).Charges hist at hc
  rw [levelCOps_rank_pos M hr] at hc
  cases h with
  | human j =>
    obtain ⟨as, s', h1, h2⟩ := RoundForm.levelCOps_charges_newRound M.toRoundForm
      M.toWorld.toEventGameForm rfl πr πh (M.cond j g) hs har hπ _ hist hc
    exact ⟨as, s', h1, (congrArg (fun o => Option.getD o (RoundState.round s)) h2).trans rfl⟩
  | robot =>
    obtain ⟨as, s', h1, h2⟩ := RoundForm.levelCOps_charges_newRound M.toRoundForm
      M.toWorld.toEventGameForm rfl πr πh M.joint hs har hπ _ hist hc
    exact ⟨as, s', h1, (congrArg (fun o => Option.getD o (RoundState.round s)) h2).trans rfl⟩
  | chance =>
    obtain ⟨as, s', h1, h2⟩ := RoundForm.levelCOps_charges_newRound M.toRoundForm
      M.toWorld.toEventGameForm rfl πr πh M.joint hs har hπ _ hist hc
    exact ⟨as, s', h1, (congrArg (fun o => Option.getD o (RoundState.round s)) h2).trans rfl⟩

/-- **the law of the next start state after a new round**, in a timed situation of a model of the
SemiMarkov domain (as `TickModel.levelCOps_nextLaw_toFinsupp_newRound`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `levelCOps_nextLaw_charges_newRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[DecidableEq K]`: as
  in `levelCOps_nextLaw_charges_newRound`
* `M`, `πr`, `πh`, `t`, `τ`, `h`, `g`: as in `levelCOps_nextLaw_charges_newRound`
* `s`: the state (implicit)
* `ar`: the robot's action (implicit)
* `ah`: the humans' action (implicit)
* `hs`: `s` is not terminal
* `har`: `ar` is on the robot's menu at `s`
* `hah`: every human's menu at `s` is `[ah]`
* `hπ`: `πr s = pure ar`
* `hν`: every conditional joint law at `s` is `pure (replicate n ah)`
* `hj`: so is the joint law
* `hr`: `0 < M.rank s`

The result is the denotation of the law of the next start state from `round s` as the
expectation under `M.trans s ar (replicate n ah)` of the mass of the path law from `round s'`
times the point mass at `round s'`. -/
theorem levelCOps_nextLaw_toFinsupp_newRound [Field K] [DecidableEq K]
    (M : SemiMarkovModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (t τ : RoundState St Ar Ah → K) (h : RoundMover n) (g : Γ)
    {s : St} {ar : Ar} {ah : Ah} (hs : M.terminal s = false)
    (har : ar ∈ M.robotMenu s) (hah : ∀ i, M.humanMenu i s = [ah]) (hπ : πr s = FinDist.pure ar)
    (hν : ∀ j g, M.cond j g s = FinDist.pure (List.replicate n ah))
    (hj : M.joint s = FinDist.pure (List.replicate n ah)) (hr : 0 < M.rank s) :
    ((TimedSit.mk (M.sit πr πh) t τ).nextLaw h g (.round s)).toFinsupp =
      (M.trans s ar (List.replicate n ah)).expect fun s' =>
        ((M.sit πr πh).W.pathLaw ((M.sit πr πh).H.aimed (M.sit πr πh).W.toEventGameForm
          (M.sit πr πh).π h g) ((n + 2) * (M.rank s - 1) + n + 1) (.round s')).mass •
          Finsupp.single (RoundState.round s') (1 : K) := by
  unfold TimedSit.nextLaw FinDist.toFinsupp
  rw [FinDist.expect_map]
  simp only [SemiMarkovSit.law, EventGameForm.pathLawFrom]
  change (M.toWorld.pathLaw _ (M.toWorld.rank (.round s)) _).expect _ = _
  rw [levelCOps_rank_pos M hr]
  cases h with
  | human j =>
    exact RoundForm.levelCOps_expect_newRound M.toRoundForm M.toWorld.toEventGameForm rfl πr πh
      (M.cond j g) hs har hah hπ (hν j g) (fun y => Finsupp.single y (1 : K)) _ _
  | robot =>
    exact RoundForm.levelCOps_expect_newRound M.toRoundForm M.toWorld.toEventGameForm rfl πr πh
      M.joint hs har hah hπ hj (fun y => Finsupp.single y (1 : K)) _ _
  | chance =>
    exact RoundForm.levelCOps_expect_newRound M.toRoundForm M.toWorld.toEventGameForm rfl πr πh
      M.joint hs har hah hπ hj (fun y => Finsupp.single y (1 : K)) _ _

/-- **the image is timed, with the clock asked only along the transitions** (as `toWorld_timed`,
whose clock `HasClock` asks the fixed wait at every pair of a state inside a round and a landing
state): durations not negative, and along every transition of a valid round to a state that it
charges, the clock rises by the duration and the wait is fixed at it.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `M`: the model
* `dur`: the duration of the round from each state (implicit)
* `clock`: the time at each state (implicit)
* `hd`: the durations are not negative
* `hstep`: along every charged transition of a valid round the clock rises by the duration
* `hwait`: the wait of every such transition is fixed at the duration

The result is `Timed` of the form of the image with the fixed waits `WaitLaw.fixed`, the time
`clock x.base` at a state `x` and the event time `clock y.base + dur y.base` at a pre-event state
`y`. -/
theorem levelCOps_toWorld_timed [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : SemiMarkovModel n St Ar Ah Γ K) {dur clock : St → K} (hd : ∀ s, 0 ≤ dur s)
    (hstep : ∀ s ar as s', M.toRoundForm.validMid s ar as = true → as.length = n →
      (M.trans s ar as).Charges s' → clock s' = clock s + dur s)
    (hwait : ∀ s ar as s', M.toRoundForm.validMid s ar as = true → as.length = n →
      (M.trans s ar as).Charges s' → M.wait (.mid s ar as) s' = WaitLaw.fixed (dur s)) :
    M.toWorld.toEventGameForm.Timed WaitLaw.fixed (fun x => clock x.base)
      fun y => clock y.base + dur y.base := by
  refine ⟨fun m hm => ?_, ⟨fun m hm hwp => ?_, fun m hm hwp p hp => ?_, fun x p hp => ?_⟩⟩
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, hv, hl, hch⟩
    · simp [toWorld, toGame, RoundForm.toGame, RoundState.base]
    · simp [toWorld, toGame, RoundForm.toGame, RoundState.base]
    · refine ⟨fun _ => ?_, fun h => by simp [toWorld, toGame, RoundForm.toGame] at h⟩
      show M.toGame.hold _ = _
      rw [M.toGame_hold_waypoint _ rfl]
      simp only [RoundState.base, hstep s ar as s' hv hl hch, add_sub_cancel_left]
      exact hwait s ar as s' hv hl hch
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, hv, hl, hch⟩
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
    · simp [RoundState.base, hstep s ar as s' hv hl hch]
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, -, -, -⟩
    · rcases RoundForm.domQB_pre_charges (x := .mid s ar []) M.toRoundForm hp with
        ⟨s₁, h₁, -, -⟩ | ⟨s₁, ar₁, as₁, h₁, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · cases h₁
      · cases h₁; rfl
      · cases h₁; rfl
    · rcases RoundForm.domQB_pre_charges (x := .mid s ar (as ++ [ah])) M.toRoundForm hp with
        ⟨s₁, h₁, -, -⟩ | ⟨s₁, ar₁, as₁, h₁, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · cases h₁
      · cases h₁; rfl
      · cases h₁; rfl
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
  · rcases RoundForm.domQB_pre_charges M.toRoundForm hp with ⟨s, rfl, -, rfl⟩ |
      ⟨s, ar, as, rfl, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;>
      simp [RoundState.base, hd]

end SemiMarkovModel

end SafeAgents

import Trial.Rules.HierPlay

/-!
# Plays on a hierarchy of models in which the humans may do several things (trial)

In `Trial/Rules/HierPlay.lean` the humans behave as the model predicts: the law of a move, given the
robot's action, is part of the model. Here only a list is given of what the humans **may** do in
each situation, and for each entry the law of the move (`Reactions`). What they really do may be
random, and it may depend on everything that has happened before and on the robot's present action
(`HierPeople`).

* **`OpenHier.play`**: the mean, over a play, of a number at the end plus the sum of a cost for each
  choice, for given humans and a given policy of the robot.
* **`play_hand`**, **`play_edge`**, **`play_move`**: how it is computed.
* **`play_le`**, **`le_play`**: a function that bounds one step bounds the whole play, whatever the
  humans do.
* **`play_lin`**, **`play_sum_le`**: the two parts can be taken apart, and at most `k` choices that
  cost at most `C` each cost at most `k·C` together.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions are
for review; nothing is adopted.
-/

namespace SafeAgents

open Hierarchy Constrained

open HierProposal (meanAct)

variable {H A Ar C ι : Type} {St : ι → Type}

/-- **What the humans may do on a hierarchy of models**, and what follows.

* `ι`, `St`: the models and their states
* `Ar`: the robot's actions
* `C`: what the humans can do during one move, for example a joint action -/
structure Reactions (ι : Type) (St : ι → Type) (Ar C : Type) where
  /-- what the humans may do in each situation; the order does not matter -/
  may : Sit ι St → List C
  /-- the law of the duration and the landing of a move, if the humans do the given thing: for each
  model, state, action of the robot and entry -/
  law : (i : ι) → St i → Ar → C → Meas ℝ (ℝ × St i)

/-- **How the humans behave**: for everything that has happened, the present situation and the
robot's present action a law on what they do. What has happened is the list of the situations that
were left, the last one first; a situation where the robot chose comes with its action, with what
the humans did, and with the duration of the move.

* `ι`, `St`: the models and their states
* `Ar`, `C`: the robot's actions, and what the humans can do -/
abbrev HierPeople (ι : Type) (St : ι → Type) (Ar C : Type) :=
  List (Sit ι St × Option (Ar × C × ℝ)) → Sit ι St → Ar → Meas ℝ C

namespace Reactions

variable (R : Reactions ι St Ar C)

/-- **The mean of a function after a move**, if the humans do a given thing.

* `Ar`, `C`, `ι`, `St`: the robot's actions, what the humans can do in one move, the names of the
  models, the states of each model (implicit)
* `R`: what the humans may do
* `f`: the function of the situation
* `s`: the present situation
* `a`: the robot's action
* `c`: what the humans do

The result is a number: the mean over the situation in which the move lands. -/
noncomputable def after (f : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) (c : C) : ℝ :=
  OpenHier.mean (fun i x => R.law i x a c) (fun _ => f) s

/-- **The laws of what the humans may do.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do
* `N`: the hierarchy of models and its metric

The result is a proposition. -/
structure Ok (N : OpenHier H A Ar ι St) : Prop where
  /-- they can do something wherever the robot chooses

  * `s`: a situation where the robot chooses -/
  ne_nil : ∀ s, N.Moves s → R.may s ≠ []
  /-- each law is a probability

  * `ix`, `up`: a situation where the robot chooses: the state of the finest model, the chain above
  * `a`: an action of its menu
  * `c`: something that the humans may do there -/
  prob : ∀ (ix : Σ i, St i) (up : Sit ι St), N.Moves (ix :: up) →
    ∀ a ∈ N.base.menuAt (ix :: up), ∀ c ∈ R.may (ix :: up), Meas.IsProb (R.law ix.1 ix.2 a c)
  /-- each move leads to a later situation

  * `s`, `a`, `c`: as above -/
  leads : ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, ∀ c ∈ R.may s,
    N.Leads (fun i x => R.law i x a c) s

/-- **The humans do what they may do**, with some probabilities, wherever the robot chooses.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do
* `N`: the hierarchy of models and its metric
* `ν`: how the humans behave

The result is a proposition. -/
def Within (N : OpenHier H A Ar ι St) (ν : HierPeople ι St Ar C) : Prop :=
  ∀ past s, N.Moves s → ∀ a ∈ N.base.menuAt s,
    Meas.IsProb (ν past s a) ∧ ∀ c ∈ (ν past s a).support, c ∈ R.may s

/-- **A bound of the number of choices that are still to come**, whatever the humans do.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do
* `N`: the hierarchy of models and its metric
* `k`: the bound, for each situation

The result is a proposition. -/
structure Choices (N : OpenHier H A Ar ι St) (k : Sit ι St → ℕ) : Prop where
  /-- a hand-over does not raise the bound

  * `s`, `μ`: a situation where a hand-over is due, and its law
  * `s'`: a situation that may be handed over to -/
  hand : ∀ s μ, N.base.hand s = some μ → ∀ s' ∈ μ.support, k s' ≤ k s
  /-- a move lowers the bound

  * `ix`, `up`: a situation where the robot chooses
  * `a`: an action of its menu
  * `c`: something that the humans may do there
  * `m`: a duration and landing that may happen -/
  move : ∀ (ix : Σ i, St i) (up : Sit ι St), N.Moves (ix :: up) →
    ∀ a ∈ N.base.menuAt (ix :: up), ∀ c ∈ R.may (ix :: up), ∀ m ∈ (R.law ix.1 ix.2 a c).support,
      k ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) < k (ix :: up)

variable {R}

/-- The rank bounds the number of choices that are still to come.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do (implicit)
* `N`: the hierarchy of models and its metric (implicit)
* `hN`, `hR`: the laws of the data and of what the humans may do

The result is a proposition. -/
theorem choices_rank {N : OpenHier H A Ar ι St} (hN : N.Ok) (hR : R.Ok N) :
    R.Choices N N.base.rank where
  hand s μ hμ s' hs' := (hN.hand s μ hμ s' hs').le
  move ix up hs a ha c hc m hm := hR.leads (ix :: up) hs a ha c hc m hm

/-- The mean after a move compares functions at later situations.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do (implicit)
* `N`, `hR`: the hierarchy, and the laws of what the humans may do
* `s`, `hs`, `a`, `ha`, `c`, `hc`: a situation where the robot chooses, an action, and something
  that the humans may do
* `f`, `g`, `h`: two functions, `f` at most `g` at every later situation

The result is an inequality. -/
theorem mean_mono {N : OpenHier H A Ar ι St} (hR : R.Ok N) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) {c : C} (hc : c ∈ R.may s) {f g : ℝ → Sit ι St → ℝ}
    (h : ∀ d s', N.base.rank s' < N.base.rank s → f d s' ≤ g d s') :
    OpenHier.mean (fun i x => R.law i x a c) f s ≤ OpenHier.mean (fun i x => R.law i x a c) g s :=
  match s, hs, ha, hc, h with
  | [], _, _, _, _ => le_rfl
  | ix :: up, hs, ha, hc, h => Meas.expect_mono (hR.prob ix up hs a ha c hc).1 fun m hm =>
      h m.1 _ (hR.leads (ix :: up) hs a ha c hc m hm)

/-- The mean after a move of a constant is this constant.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `R`: what the humans may do (implicit)
* `N`, `hR`: the hierarchy, and the laws of what the humans may do
* `s`, `hs`, `a`, `ha`, `c`, `hc`: a situation where the robot chooses, an action, and something
  that the humans may do
* `r`: the constant

The result is an equation. -/
theorem mean_const {N : OpenHier H A Ar ι St} (hR : R.Ok N) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) {c : C} (hc : c ∈ R.may s) (r : ℝ) :
    OpenHier.mean (fun i x => R.law i x a c) (fun _ _ => r) s = r :=
  match s, hs, ha, hc with
  | [], hs, _, _ => absurd hs.2 (by simp [atEdge])
  | ix :: up, hs, ha, hc =>
    (compound_expect_const _ r).trans (by rw [(hR.prob ix up hs a ha c hc).2, mul_one])

end Reactions

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-- **What a play brings on average**, for given humans and a given policy of the robot: a number at
the end, plus the sum of a cost for each choice.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models
* `R`: the laws of the moves, for each thing that the humans may do
* `ν`: how the humans behave
* `p`: the robot's policy
* `e`: the number at the end; it is read at the edge of the hierarchy
* `ℓ`: the cost, for a situation and the action taken there
* the last two arguments: the present situation, and what has happened before

The result is a number. -/
noncomputable def play (R : Reactions ι St Ar C) (ν : HierPeople ι St Ar C)
    (p : Sit ι St → Ar → ℝ) (e : Sit ι St → ℝ) (ℓ : Sit ι St → Ar → ℝ) :
    Sit ι St → List (Sit ι St × Option (Ar × C × ℝ)) → ℝ :=
  rankFix N.base.rank (fun s v past => match N.base.hand s with
    | some μ => Meas.expect μ fun s' =>
        if N.base.rank s' < N.base.rank s then v s' ((s, none) :: past) else 0
    | none => if N.base.atEdge s then e s else
        meanAct (N.base.menuAt s) (p s) fun a => ℓ s a + Meas.expect (ν past s a) fun c =>
          mean (fun i x => R.law i x a c) (fun d s' => if N.base.rank s' < N.base.rank s then
            v s' ((s, some (a, c, d)) :: past) else 0) s) fun _ _ => 0

variable {N} {R : Reactions ι St Ar C} {ν : HierPeople ι St Ar C} {p : Sit ι St → Ar → ℝ}

/-- The value of a play is one step, and the values at later situations.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `ν`, `p`, `e`, `ℓ`: as in `play`
* `s`, `past`: the situation, and what has happened before

The result is an equation. -/
theorem play_eq (e : Sit ι St → ℝ) (ℓ : Sit ι St → Ar → ℝ) (s : Sit ι St)
    (past : List (Sit ι St × Option (Ar × C × ℝ))) :
    N.play R ν p e ℓ s past = match N.base.hand s with
    | some μ => Meas.expect μ fun s' =>
        if N.base.rank s' < N.base.rank s then N.play R ν p e ℓ s' ((s, none) :: past) else 0
    | none => if N.base.atEdge s then e s else
        meanAct (N.base.menuAt s) (p s) fun a => ℓ s a + Meas.expect (ν past s a) fun c =>
          mean (fun i x => R.law i x a c) (fun d s' => if N.base.rank s' < N.base.rank s then
            N.play R ν p e ℓ s' ((s, some (a, c, d)) :: past) else 0) s := by
  unfold play
  refine congrFun (rankFix_eq (fun s v v' h => funext fun past => ?_) _ s) past
  have h1 : ∀ s' past', (if N.base.rank s' < N.base.rank s then v s' past' else 0) =
      if N.base.rank s' < N.base.rank s then v' s' past' else 0 := fun s' past' => by
    by_cases h' : N.base.rank s' < N.base.rank s
    · simp only [h', ite_true, h s' h']
    · simp only [h', ite_false]
  simp only [h1]

/-- **Where a hand-over is due** the value is the mean over the situation that is handed over to.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models and its metric (implicit)
* `R`: what the humans may do (implicit)
* `ν`: how the humans behave (implicit)
* `p`: the robot's policy (implicit)
* `e`: the number at the end; it is read at the edge of the hierarchy
* `ℓ`: the cost, for a situation and the action taken there
* `hN`: the laws of the data
* `s`, `μ`, `hμ`: the situation, and the law of the hand-over
* `past`: what has happened before

The result is an equation. -/
theorem play_hand (hN : N.Ok) (e : Sit ι St → ℝ) (ℓ : Sit ι St → Ar → ℝ) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand s = some μ)
    (past : List (Sit ι St × Option (Ar × C × ℝ))) : N.play R ν p e ℓ s past =
      Meas.expect μ fun s' => N.play R ν p e ℓ s' ((s, none) :: past) := by
  rw [play_eq]
  simp only [hμ]
  exact Meas.expect_congr fun s' hs' => ite_eq_left (hN.hand s μ hμ s' hs')

/-- **At the edge** the value is the number there.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models and its metric (implicit)
* `R`: what the humans may do (implicit)
* `ν`: how the humans behave (implicit)
* `p`: the robot's policy (implicit)
* `e`: the number at the end; it is read at the edge of the hierarchy
* `ℓ`: the cost, for a situation and the action taken there
* `s`, `hs`, `he`: a situation at the edge
* `past`: what has happened before

The result is an equation. -/
theorem play_edge (e : Sit ι St → ℝ) (ℓ : Sit ι St → Ar → ℝ) {s : Sit ι St}
    (hs : N.base.hand s = none) (he : N.base.atEdge s = true)
    (past : List (Sit ι St × Option (Ar × C × ℝ))) : N.play R ν p e ℓ s past = e s := by
  rw [play_eq]
  simp only [hs, he, ite_true]

/-- **Where the robot chooses** the value is the mean over its action, over what the humans do, and
over the move.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models and its metric (implicit)
* `R`: what the humans may do (implicit)
* `ν`: how the humans behave (implicit)
* `p`: the robot's policy (implicit)
* `e`: the number at the end; it is read at the edge of the hierarchy
* `ℓ`: the cost, for a situation and the action taken there
* `hR`, `hν`: the laws of what the humans may do, and they do it
* `s`, `hs`: a situation where the robot chooses
* `past`: what has happened before

The result is an equation. -/
theorem play_move (hR : R.Ok N) (hν : R.Within N ν) (e : Sit ι St → ℝ) (ℓ : Sit ι St → Ar → ℝ)
    {s : Sit ι St} (hs : N.Moves s) (past : List (Sit ι St × Option (Ar × C × ℝ))) :
    N.play R ν p e ℓ s past = meanAct (N.base.menuAt s) (p s) fun a =>
      ℓ s a + Meas.expect (ν past s a) fun c => mean (fun i x => R.law i x a c)
        (fun d s' => N.play R ν p e ℓ s' ((s, some (a, c, d)) :: past)) s := by
  rw [play_eq]
  simp only [hs.1, hs.2, Bool.false_eq_true, ite_false]
  refine Finset.sum_congr rfl fun a ha => congrArg (fun x => p s a * (ℓ s a + x))
    (Meas.expect_congr fun c hc => ?_)
  exact mean_congr (hR.leads s hs a ha c ((hν past s hs a ha).2 c hc)) fun _ _ h => ite_eq_left h

/-- **A function that bounds one step from above bounds the whole play**, whatever the humans do.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models and its metric (implicit)
* `R`: what the humans may do (implicit)
* `ν`: how the humans behave (implicit)
* `p`: the robot's policy (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`, `hν`: the laws of what the humans may do, and they do it
* `hp`: the policy gives laws on the menus
* `f`: the function
* `e`, `ℓ`: the number at the end, and the cost of each choice
* `h0`, `h1`, `h2`: `f` is at least `e` at the edge; its mean after a hand-over is at most its
  value; whatever the humans may do, the cost of an action and its mean after the move are together
  at most its value
* `s`, `past`: the situation, and what has happened before

The result is an inequality. -/
theorem play_le (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hν : R.Within N ν) (hp : N.Laws p)
    {f e : Sit ι St → ℝ} {ℓ : Sit ι St → Ar → ℝ}
    (h0 : ∀ s, N.base.hand s = none → N.base.atEdge s = true → e s ≤ f s)
    (h1 : ∀ s μ, N.base.hand s = some μ → Meas.expect μ f ≤ f s)
    (h2 : ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, ∀ c ∈ R.may s, ℓ s a + R.after f s a c ≤ f s)
    (s : Sit ι St) : ∀ past, N.play R ν p e ℓ s past ≤ f s := by
  refine hier_induction hN (T := fun s => ∀ past, N.play R ν p e ℓ s past ≤ f s)
    (fun s μ hμ ih past => ?_) (fun s hs he past => ?_) (fun s hs ih past => ?_) s
  · rw [play_hand hN e ℓ hμ]
    exact (Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' _).trans (h1 s μ hμ)
  · rw [play_edge e ℓ hs he]
    exact h0 s hs he
  · rw [play_move hR hν e ℓ hs]
    refine (meanAct_mono (hp s hs) fun a ha => ?_).trans (meanAct_const (hp s hs) (f s)).le
    have hq := hν past s hs a ha
    have h3 : (Meas.expect (ν past s a) fun c => mean (fun i x => R.law i x a c)
        (fun d s' => N.play R ν p e ℓ s' ((s, some (a, c, d)) :: past)) s) ≤ f s - ℓ s a := by
      refine (Meas.expect_mono hq.1.1 (g := fun _ => f s - ℓ s a) fun c hc => ?_).trans
        (le_of_eq ((compound_expect_const _ _).trans (by rw [hq.1.2, mul_one])))
      have h4 := h2 s hs a ha c (hq.2 c hc)
      have h5 : mean (fun i x => R.law i x a c)
          (fun d s' => N.play R ν p e ℓ s' ((s, some (a, c, d)) :: past)) s ≤ R.after f s a c :=
        Reactions.mean_mono hR hs ha (hq.2 c hc) fun d s' h' => ih s' h' _
      linarith
    linarith

/-- **The two parts of a play can be taken apart**: the value is linear in the number at the end and
in the cost of the choices.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models and its metric (implicit)
* `R`: what the humans may do (implicit)
* `ν`: how the humans behave (implicit)
* `p`: the robot's policy (implicit)
* `hN`: the laws of the data
* `hR`, `hν`: the laws of what the humans may do, and they do it
* `e`, `e'`, `ℓ`, `ℓ'`: two numbers at the end, and two costs
* `x`, `y`: two real numbers
* `s`, `past`: the situation, and what has happened before

The result is an equation. -/
theorem play_lin (hN : N.Ok) (hR : R.Ok N) (hν : R.Within N ν) (e e' : Sit ι St → ℝ)
    (ℓ ℓ' : Sit ι St → Ar → ℝ) (x y : ℝ) (s : Sit ι St) :
    ∀ past, N.play R ν p (fun s => x * e s + y * e' s) (fun s a => x * ℓ s a + y * ℓ' s a) s past =
      x * N.play R ν p e ℓ s past + y * N.play R ν p e' ℓ' s past := by
  have lin : ∀ {α : Type} (d : Meas ℝ α) (f g : α → ℝ),
      Meas.expect d (fun z => x * f z + y * g z) = x * Meas.expect d f + y * Meas.expect d g :=
    fun d f g => by
      show Meas.expect d (fun z => x • f z + y • g z) = _
      rw [Meas.expect_add_fun, Meas.expect_smul_fun, Meas.expect_smul_fun]
      rfl
  refine hier_induction hN (T := fun s => ∀ past, N.play R ν p (fun s => x * e s + y * e' s)
    (fun s a => x * ℓ s a + y * ℓ' s a) s past =
      x * N.play R ν p e ℓ s past + y * N.play R ν p e' ℓ' s past)
    (fun s μ hμ ih past => ?_) (fun s hs he past => ?_) (fun s hs ih past => ?_) s
  · rw [play_hand hN _ _ hμ, play_hand hN _ _ hμ, play_hand hN _ _ hμ, ← lin]
    exact Meas.expect_congr fun s' hs' => ih s' hs' _
  · rw [play_edge _ _ hs he, play_edge _ _ hs he, play_edge _ _ hs he]
  · rw [play_move hR hν _ _ hs, play_move hR hν _ _ hs, play_move hR hν _ _ hs, ← meanAct_lin]
    refine Finset.sum_congr rfl fun a ha => congrArg (p s a * ·) ?_
    have hq := hν past s hs a ha
    have h3 : (Meas.expect (ν past s a) fun c => mean (fun i x => R.law i x a c)
        (fun d s' => N.play R ν p (fun s => x * e s + y * e' s) (fun s a => x * ℓ s a + y * ℓ' s a)
          s' ((s, some (a, c, d)) :: past)) s) = Meas.expect (ν past s a) fun c =>
        x * mean (fun i x => R.law i x a c)
          (fun d s' => N.play R ν p e ℓ s' ((s, some (a, c, d)) :: past)) s +
        y * mean (fun i x => R.law i x a c)
          (fun d s' => N.play R ν p e' ℓ' s' ((s, some (a, c, d)) :: past)) s := by
      refine Meas.expect_congr fun c hc => ?_
      refine (mean_congr (hR.leads s hs a ha c (hq.2 c hc)) fun d s' h' => ih s' h' _).trans ?_
      cases s with
      | nil => show (0 : ℝ) = x * 0 + y * 0; ring
      | cons ix up => exact lin _ _ _
    refine (congrArg (fun z => (x * ℓ s a + y * ℓ' s a) + z) (h3.trans (lin _ _ _))).trans ?_
    ring

/-- **A function that bounds one step from below bounds the whole play from below**, whatever the
humans do.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models and its metric (implicit)
* `R`: what the humans may do (implicit)
* `ν`: how the humans behave (implicit)
* `p`: the robot's policy (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`, `hν`: the laws of what the humans may do, and they do it
* `hp`: the policy gives laws on the menus
* `f`: the function
* `e`, `ℓ`: the number at the end, and the cost of each choice
* `h0`, `h1`, `h2`: as in `play_le`, with the other direction
* `s`, `past`: the situation, and what has happened before

The result is an inequality. -/
theorem le_play (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hν : R.Within N ν) (hp : N.Laws p)
    {f e : Sit ι St → ℝ} {ℓ : Sit ι St → Ar → ℝ}
    (h0 : ∀ s, N.base.hand s = none → N.base.atEdge s = true → f s ≤ e s)
    (h1 : ∀ s μ, N.base.hand s = some μ → f s ≤ Meas.expect μ f)
    (h2 : ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, ∀ c ∈ R.may s, f s ≤ ℓ s a + R.after f s a c)
    (s : Sit ι St) (past : List (Sit ι St × Option (Ar × C × ℝ))) :
    f s ≤ N.play R ν p e ℓ s past := by
  have neg : ∀ {α : Type} (d : Meas ℝ α) (g : α → ℝ),
      Meas.expect d (fun z => -g z) = -Meas.expect d g := fun d g => by
    rw [← neg_one_smul ℝ (Meas.expect d g), ← Meas.expect_smul_fun]
    exact Meas.expect_congr fun z _ => (neg_one_smul ℝ _).symm
  have h := play_le hN hS hR hν hp (f := fun s => -f s) (e := fun s => -1 * e s + 0 * e s)
    (ℓ := fun s a => -1 * ℓ s a + 0 * ℓ s a) (fun s hs he => by linarith [h0 s hs he])
    (fun s μ hμ => by rw [neg]; exact neg_le_neg (h1 s μ hμ))
    (fun s hs a ha c hc => by
      have h3 : R.after (fun s => -f s) s a c = -R.after f s a c := by
        cases s with
        | nil => exact neg_zero.symm
        | cons ix up => exact neg _ _
      rw [h3]
      linarith [h2 s hs a ha c hc]) s past
  rw [play_lin hN hR hν] at h
  linarith

/-- **At most `k` choices that cost at most `C` each** cost at most `k·C` together, on average and
whatever the humans do.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models and its metric (implicit)
* `R`: what the humans may do (implicit)
* `ν`: how the humans behave (implicit)
* `p`: the robot's policy (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`, `hν`: the laws of what the humans may do, and they do it
* `hp`: the policy gives laws on the menus
* `k`, `hk`: a bound of the number of choices that are still to come
* `ℓ`, `r`, `h`: what a choice costs, on average over the robot's action at most `r`
* `hr`: `r` is not negative
* `s`, `past`: the situation, and what has happened before

The result is an inequality. -/
theorem play_sum_le (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hν : R.Within N ν) (hp : N.Laws p)
    {k : Sit ι St → ℕ} (hk : R.Choices N k) {ℓ : Sit ι St → Ar → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ s, N.Moves s → meanAct (N.base.menuAt s) (p s) (ℓ s) ≤ r) (s : Sit ι St) :
    ∀ past, N.play R ν p (fun _ => 0) ℓ s past ≤ k s * r := by
  refine hier_induction hN (T := fun s => ∀ past, N.play R ν p (fun _ => 0) ℓ s past ≤ k s * r)
    (fun s μ hμ ih past => ?_) (fun s hs he past => ?_) (fun s hs ih past => ?_) s
  · rw [play_hand hN _ ℓ hμ]
    refine (Meas.expect_mono (hS.handed s μ hμ).1 (g := fun _ => k s * r) fun s' hs' =>
      (ih s' hs' _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.hand s μ hμ s' hs')
        hr)).trans (le_of_eq ((compound_expect_const _ _).trans
          (by rw [(hS.handed s μ hμ).2, mul_one])))
  · rw [play_edge _ ℓ hs he]
    positivity
  · rw [play_move hR hν _ ℓ hs]
    have h3 : ∀ a ∈ N.base.menuAt s, ℓ s a + (Meas.expect (ν past s a) fun c =>
        mean (fun i x => R.law i x a c) (fun d s' => N.play R ν p (fun _ => 0) ℓ s'
          ((s, some (a, c, d)) :: past)) s) ≤ 1 * ℓ s a + 1 * ((k s : ℝ) * r - r) := fun a ha => by
      have hq := hν past s hs a ha
      have h4 : (Meas.expect (ν past s a) fun c => mean (fun i x => R.law i x a c)
          (fun d s' => N.play R ν p (fun _ => 0) ℓ s' ((s, some (a, c, d)) :: past)) s) ≤
            (k s : ℝ) * r - r := by
        refine (Meas.expect_mono hq.1.1 (g := fun _ => (k s : ℝ) * r - r) fun c hc => ?_).trans
          (le_of_eq ((compound_expect_const _ _).trans (by rw [hq.1.2, mul_one])))
        have hc' := hq.2 c hc
        cases s with
        | nil => exact absurd hs.2 (by simp [atEdge])
        | cons ix up =>
          refine (Meas.expect_mono (hR.prob ix up hs a ha c hc').1 (g := fun _ =>
            (k (ix :: up) : ℝ) * r - r) fun m hm => ?_).trans (le_of_eq
              ((compound_expect_const _ _).trans
                (by rw [(hR.prob ix up hs a ha c hc').2, mul_one])))
          refine (ih _ (hR.leads (ix :: up) hs a ha c hc' m hm) _).trans ?_
          have h5 : ((k ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) : ℕ) : ℝ) + 1 ≤ k (ix :: up) := by
            exact_mod_cast hk.move ix up hs a ha c hc' m hm
          have h6 := mul_le_mul_of_nonneg_right h5 hr
          linarith
      linarith
    refine (meanAct_mono (hp s hs) h3).trans ?_
    rw [meanAct_lin, meanAct_const (hp s hs)]
    linarith [h s hs]

end OpenHier

end SafeAgents

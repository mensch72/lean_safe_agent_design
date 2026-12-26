import Trial.Rules.HierWorst
import Trial.Rules.ProposalKnown

/-!
# A hierarchy of models as a model in rounds (trial)

From a given situation a play on a hierarchy of models can reach finitely many situations only
(`OpenHier.exists_closed`). So the play is also one in rounds, whose states are these situations
(`OpenHier.rounds`):

* where the robot chooses, one round is one move: the robot takes an action, the humans do one of
  the things that they may do, and the result is the situation in which the move lands;
* where a hand-over is due, one round is the hand-over, and nobody has a choice in it.

The durations of the moves are left out; nothing that is read here depends on them. What the robot
can guarantee, and the contributions of its actions to a harm, are the same in both
(`worst_rounds`, `helped_rounds`, `riskRise_rounds`). So the theorems on trees of plays in rounds
apply (`Trial/Rules/HierDegree.lean`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions are
for review; nothing is adopted.
-/

namespace SafeAgents

open Hierarchy Constrained Responsibility

variable {H A Ar C ι : Type} {St : ι → Type}

/-! ### A finite law as a list -/

/-- **The law of a function of a finite law, as a list**: one entry for each point of the support.

* `X`, `Y`: the points of the law, and the values of the function
* `μ`: the law
* `g`: the function

The result is a list of values with their weights. -/
noncomputable def Meas.listed {X Y : Type} (μ : Meas ℝ X) (g : X → Y) : FinDist ℝ Y :=
  ⟨μ.support.toList.map fun x => (g x, μ x)⟩

/-- The mean under the list is the mean under the law.

* `X`, `Y`: the points, the points of the second kind (implicit)
* `μ`, `g`: the law and the function
* `f`: a function of the values

The result is an equation. -/
theorem Meas.expect_listed {X Y : Type} (μ : Meas ℝ X) (g : X → Y) (f : Y → ℝ) :
    (Meas.listed μ g).expect f = Meas.expect μ fun x => f (g x) := by
  show (List.map _ (List.map _ _)).sum = _
  rw [List.map_map, Finset.sum_map_toList]
  rfl

/-- A value that the list names is the value of a point of the support.

* `X`, `Y`: the points, the points of the second kind (implicit)
* `μ`, `g`: the law and the function
* `y`, `h`: a value with a weight that is not 0

The result is such a point. -/
theorem Meas.charges_listed {X Y : Type} {μ : Meas ℝ X} {g : X → Y} {y : Y}
    (h : (Meas.listed μ g).Charges y) : ∃ x ∈ μ.support, g x = y := by
  obtain ⟨w, hw, -⟩ := h
  obtain ⟨x, hx, e⟩ := List.mem_map.1 hw
  exact ⟨x, Finset.mem_toList.1 hx, congrArg Prod.fst e⟩

/-- The list of a probability is a probability.

* `X`, `Y`: the points, the points of the second kind (implicit)
* `μ`, `h`: a probability
* `g`: the function

The result is a proposition. -/
theorem Meas.isProb_listed {X Y : Type} {μ : Meas ℝ X} (h : Meas.IsProb μ) (g : X → Y) :
    (Meas.listed μ g).IsProb := by
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hq
    exact h.1 x
  · refine Eq.trans ?_ h.2
    show (List.map _ (List.map _ _)).sum = _
    rw [List.map_map, Finset.sum_map_toList]
    rfl

/-- the least value over the image of a list.

* `X`, `Y`: the points, the points of the second kind (implicit)
* `f`, `g`, `l`: a function, another one, and the list

The result is an equation. -/
theorem lmin_image {X Y : Type} (f : Y → ℝ) (g : X → Y) (l : List X) :
    lmin f (l.map g) = lmin (fun x => f (g x)) l := by
  cases l with
  | nil => rfl
  | cons a l => simp [lmin, List.foldr_map]

/-- the greatest value over the image of a list.

* `X`, `Y`: the points, the points of the second kind (implicit)
* `f`, `g`, `l`: a function, another one, and the list

The result is an equation. -/
theorem lmax_image {X Y : Type} (f : Y → ℝ) (g : X → Y) (l : List X) :
    lmax f (l.map g) = lmax (fun x => f (g x)) l := by
  cases l with
  | nil => rfl
  | cons a l => simp [lmax, List.foldr_map]

namespace OpenHier

variable (N : OpenHier H A Ar ι St) (R : Reactions ι St Ar C) (F : Finset (Sit ι St))

/-! ### Finitely many situations -/

/-- **A finite set of situations that a play does not leave.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models
* `R`: what the humans may do
* `F`: the set

The result is a proposition. -/
structure Closed : Prop where
  /-- a hand-over leads into the set

  * `s`, `μ`: a situation of the set where a hand-over is due, and its law
  * `s'`: a situation that may be handed over to -/
  hand : ∀ s ∈ F, ∀ μ, N.base.hand s = some μ → ∀ s' ∈ μ.support, s' ∈ F
  /-- a move leads into the set

  * `ix`, `up`: a situation of the set where the robot chooses
  * `a`, `c`: an action of its menu, and something that the humans may do
  * `m`: a duration and landing that may happen -/
  move : ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    ∀ a ∈ N.base.menuAt (ix :: up), ∀ c ∈ R.may (ix :: up), ∀ m ∈ (R.law ix.1 ix.2 a c).support,
      (⟨ix.1, m.2⟩ : Σ i, St i) :: up ∈ F

variable {N R F}

/-- **From each situation finitely many situations can be reached.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `hN`, `hR`: the laws of the data and of what the humans may do
* `s`: the situation

The result is a finite set with this situation that a play does not leave. -/
theorem exists_closed (hN : N.Ok) (hR : R.Ok N) (s : Sit ι St) :
    ∃ F : Finset (Sit ι St), s ∈ F ∧ N.Closed R F := by
  classical
  -- a set for the situation itself and for all that may come next
  have join : ∀ (s : Sit ι St) (T : Finset (Sit ι St)), (∀ s' ∈ T, ∃ F, s' ∈ F ∧ N.Closed R F) →
      (∀ μ, N.base.hand s = some μ → ∀ s' ∈ μ.support, s' ∈ T) →
      (∀ (ix : Σ i, St i) (up : Sit ι St), s = ix :: up → N.Moves (ix :: up) →
        ∀ a ∈ N.base.menuAt (ix :: up), ∀ c ∈ R.may (ix :: up),
          ∀ m ∈ (R.law ix.1 ix.2 a c).support, (⟨ix.1, m.2⟩ : Σ i, St i) :: up ∈ T) →
      ∃ F, s ∈ F ∧ N.Closed R F := fun s T hT h1 h2 => by
    choose! G hG using hT
    refine ⟨insert s (T.biUnion G), Finset.mem_insert_self _ _, ⟨?_, ?_⟩⟩
    · intro t ht μ hμ s' hs'
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ?_)
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact ⟨s', h1 μ hμ s' hs', (hG s' (h1 μ hμ s' hs')).1⟩
      · obtain ⟨u, hu, htu⟩ := Finset.mem_biUnion.1 ht
        exact ⟨u, hu, (hG u hu).2.hand t htu μ hμ s' hs'⟩
    · intro ix up ht hs a ha c hc m hm
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ?_)
      rcases Finset.mem_insert.1 ht with h | ht
      · have h3 := h2 ix up h.symm hs a ha c hc m hm
        exact ⟨_, h3, (hG _ h3).1⟩
      · obtain ⟨u, hu, htu⟩ := Finset.mem_biUnion.1 ht
        exact ⟨u, hu, (hG u hu).2.move ix up htu hs a ha c hc m hm⟩
  refine hier_induction hN (T := fun s => ∃ F : Finset (Sit ι St), s ∈ F ∧ N.Closed R F)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · refine join s μ.support ih (fun ν hν s' hs' => ?_) fun ix up e hs => ?_
    · obtain rfl := Option.some.inj (hμ.symm.trans hν)
      exact hs'
    · exact absurd (hμ.symm.trans (e ▸ hs.1)) (Option.some_ne_none _)
  · refine join s ∅ (fun s' h => absurd h (Finset.notMem_empty _)) (fun μ hμ => ?_)
      fun ix up e h => ?_
    · exact absurd (hμ.symm.trans hs) (Option.some_ne_none _)
    · exact absurd (he.symm.trans (e ▸ h.2)) Bool.noConfusion
  · cases s with
    | nil => exact absurd hs.2 (by simp [atEdge])
    | cons ix up =>
      refine join (ix :: up) ((N.base.menuAt (ix :: up)).biUnion fun a =>
        (R.may (ix :: up)).toFinset.biUnion fun c => (R.law ix.1 ix.2 a c).support.image fun m =>
          (⟨ix.1, m.2⟩ : Σ i, St i) :: up) (fun s' h => ?_) (fun μ hμ => ?_) ?_
      · obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
        exact ih _ (hR.leads _ hs a ha c (List.mem_toFinset.1 hc) m hm)
      · exact absurd (hμ.symm.trans hs.1) (Option.some_ne_none _)
      · intro jy up' e _ a ha c hc m hm
        obtain ⟨rfl, rfl⟩ := List.cons.inj e
        exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_biUnion.2 ⟨c, List.mem_toFinset.2 hc,
          Finset.mem_image.2 ⟨m, hm, rfl⟩⟩⟩

/-! ### The model in rounds -/

variable (N R F)

open Classical in
/-- **A situation as a state of the model in rounds.**

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `F`: the finite set of situations
* `x`: the present state; it stands in for situations outside the set, which are never reached
* `s`: the situation

The result is a state. -/
noncomputable def into (x : {s // s ∈ F}) (s : Sit ι St) : {s // s ∈ F} :=
  if h : s ∈ F then ⟨s, h⟩ else x

/-- **The robot's menu in rounds**: its actions where it chooses, and one entry without content
where a hand-over is due.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models
* `s`: the situation

The result is a list. -/
noncomputable def roundMenu (s : Sit ι St) : List (Option Ar) :=
  match N.base.hand s with
  | some _ => [none]
  | none => (N.base.menuAt s).toList.map some

open Classical in
/-- **The humans' menu in rounds**: what they may do where the robot chooses, and one entry without
content where a hand-over is due. The humans count as one player.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models
* `R`: what the humans may do
* `s`: the situation

The result is a list without repetitions. -/
noncomputable def roundHuman (s : Sit ι St) : List (Option C) :=
  match N.base.hand s with
  | some _ => [none]
  | none => (R.may s).dedup.map some

/-- **What the humans may do in rounds**, as lists with one entry, since they count as one player.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models
* `may`: what the humans may do in each situation
* `s`: the situation

The result is a list of lists. -/
noncomputable def roundMay (may : Sit ι St → List C) (s : Sit ι St) : List (List (Option C)) :=
  match N.base.hand s with
  | some _ => [[none]]
  | none => (may s).map fun c => [some c]

/-- **The next state in rounds**: the result of the hand-over, or the landing of the move.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models
* `R`: the laws of the moves
* `F`: the finite set of situations
* `x`: the present state
* `a`, `as`: the robot's action and what the humans do, as in `roundMenu` and `roundMay`

The result is a law on the states. -/
noncomputable def roundTrans (x : {s // s ∈ F}) (a : Option Ar) (as : List (Option C)) :
    FinDist ℝ {s // s ∈ F} :=
  match N.base.hand x.1, x.1, a, as with
  | some μ, _, _, _ => Meas.listed μ (into F x)
  | none, ix :: up, some a, [some c] =>
    Meas.listed (R.law ix.1 ix.2 a c) fun m => into F x ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)
  | none, _, _, _ => FinDist.pure x

/-- **A hierarchy of models as data in rounds.** Only the model and the harmful states matter here;
the other parts, which the readings of the contribution to a harm do not use, are trivial.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models
* `R`: what the humans may do
* `F`: the finite set of situations
* `harmful`: the harmful situations at the edge

The result is a set of data of the proposed rule in rounds, with one human player. -/
noncomputable def rounds (harmful : Sit ι St → Bool) :
    Proposal 1 {s // s ∈ F} (Option Ar) (Option C) Unit Unit where
  model :=
    { terminal := fun x => (N.base.hand x.1).isNone && N.base.atEdge x.1
      robotMenu := fun x => N.roundMenu x.1
      humanMenu := fun _ x => N.roundHuman R x.1
      trans := N.roundTrans R F
      rank := fun x => N.base.rank x.1
      goals := fun _ => [()]
      target := fun _ _ => true
      cond := fun _ _ x => FinDist.pure ((N.roundMay R.may x.1).headD [])
      joint := fun x => FinDist.pure ((N.roundMay R.may x.1).headD [])
      weight := ⟨[]⟩ }
  who := [0]
  belief _ := FinDist.pure ()
  given _ x := FinDist.pure ((N.roundMay R.may x.1).headD [])
  gain _ _ := 0
  discount := 0
  principal := 0
  goal _ := ()
  enough _ := 0
  patience := 0
  overseer := 0
  cells := []
  harmful x := harmful x.1

variable {N R F}

/-- a situation of the set is itself as a state.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `F`: the finite set of situations (implicit)
* `x`, `s`, `h`: the present state, and a situation of the set

The result is an equation. -/
theorem into_mem (x : {s // s ∈ F}) {s : Sit ι St} (h : s ∈ F) : into F x s = ⟨s, h⟩ :=
  dite_eq_left h

/-- the menus and the law of the next state where a hand-over is due.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `s`, `μ`, `hμ`: the situation, and the law of the hand-over
* `may`: what the humans may do

The result is a triple of equations. -/
theorem round_hand {s : Sit ι St} {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand s = some μ)
    (may : Sit ι St → List C) : N.roundMenu s = [none] ∧ N.roundHuman R s = [none] ∧
      N.roundMay may s = [[none]] := by
  refine ⟨?_, ?_, ?_⟩
  · unfold roundMenu; rw [hμ]
  · unfold roundHuman; rw [hμ]
  · unfold roundMay; rw [hμ]

open Classical in
/-- the menus where no hand-over is due.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `s`, `hs`: the situation
* `may`: what the humans may do

The result is a triple of equations. -/
theorem round_move {s : Sit ι St} (hs : N.base.hand s = none) (may : Sit ι St → List C) :
    N.roundMenu s = (N.base.menuAt s).toList.map some ∧
      N.roundHuman R s = (R.may s).dedup.map some ∧
        N.roundMay may s = (may s).map fun c => [some c] := by
  refine ⟨?_, ?_, ?_⟩
  · unfold roundMenu; rw [hs]
  · unfold roundHuman; rw [hs]
  · unfold roundMay; rw [hs]

/-- the law of the next state where a hand-over is due.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: the finite set of situations (implicit)
* `x`, `μ`, `hμ`: the state, and the law of the hand-over
* `a`, `as`: any entries

The result is an equation. -/
theorem roundTrans_hand {x : {s // s ∈ F}} {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand x.1 = some μ)
    (a : Option Ar) (as : List (Option C)) :
    N.roundTrans R F x a as = Meas.listed μ (into F x) := by
  unfold roundTrans
  rw [hμ]

/-- the law of the next state where the robot chooses.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: the finite set of situations (implicit)
* `ix`, `up`, `h`, `hs`: the situation
* `a`, `c`: the robot's action, and what the humans do

The result is an equation. -/
theorem roundTrans_move {ix : Σ i, St i} {up : Sit ι St} (h : ix :: up ∈ F)
    (hs : N.base.hand (ix :: up) = none) (a : Ar) (c : C) :
    N.roundTrans R F ⟨ix :: up, h⟩ (some a) [some c] = Meas.listed (R.law ix.1 ix.2 a c) fun m =>
      into F ⟨ix :: up, h⟩ ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by
  unfold roundTrans
  simp only [hs]

/-- **The mean after a hand-over** is the same in rounds.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: the finite set of situations (implicit)
* `hF`: the set is not left
* `hN`: the laws of the data
* `x`, `μ`, `hμ`: the state, and the law of the hand-over
* `a`, `as`: any entries
* `f`, `g`, `h`: two functions that agree at later situations

The result is an equation. -/
theorem expect_hand (hF : N.Closed R F) (hN : N.Ok) {x : {s // s ∈ F}} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand x.1 = some μ) (a : Option Ar) (as : List (Option C))
    {f : {s // s ∈ F} → ℝ} {g : Sit ι St → ℝ}
    (h : ∀ y : {s // s ∈ F}, N.base.rank y.1 < N.base.rank x.1 → f y = g y.1) :
    (N.roundTrans R F x a as).expect f = Meas.expect μ g := by
  rw [roundTrans_hand hμ, Meas.expect_listed]
  refine Meas.expect_congr fun s' hs' => ?_
  rw [into_mem x (hF.hand x.1 x.2 μ hμ s' hs')]
  exact h _ (hN.hand x.1 μ hμ s' hs')

/-- **The mean after a move** is the same in rounds.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: the finite set of situations (implicit)
* `hF`: the set is not left
* `hR`: the laws of what the humans may do
* `x`, `hs`: a state where the robot chooses
* `a`, `ha`, `c`, `hc`: an action of its menu, and something that the humans may do
* `f`, `g`, `h`: two functions that agree at later situations

The result is an equation. -/
theorem expect_move (hF : N.Closed R F) (hR : R.Ok N) {x : {s // s ∈ F}} (hs : N.Moves x.1)
    {a : Ar} (ha : a ∈ N.base.menuAt x.1) {c : C} (hc : c ∈ R.may x.1)
    {f : {s // s ∈ F} → ℝ} {g : Sit ι St → ℝ}
    (h : ∀ y : {s // s ∈ F}, N.base.rank y.1 < N.base.rank x.1 → f y = g y.1) :
    (N.roundTrans R F x (some a) [some c]).expect f = R.after g x.1 a c := by
  obtain ⟨s, hsF⟩ := x
  cases s with
  | nil => exact absurd hs.2 (by simp [atEdge])
  | cons ix up =>
    rw [roundTrans_move hsF hs.1, Meas.expect_listed]
    refine Meas.expect_congr fun m hm => ?_
    rw [into_mem _ (hF.move ix up hsF hs a ha c hc m hm)]
    exact h _ (hR.leads _ hs a ha c hc m hm)

/-! ### The laws of the model in rounds -/

/-- the three kinds of situations.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `s`: the situation

The result is a disjunction: a hand-over is due, the situation is at the edge, or the robot
chooses. -/
theorem kinds (s : Sit ι St) : (∃ μ, N.base.hand s = some μ) ∨
    (N.base.hand s = none ∧ N.base.atEdge s = true) ∨ N.Moves s := by
  cases h : N.base.hand s with
  | some μ => exact .inl ⟨μ, rfl⟩
  | none =>
    cases he : N.base.atEdge s with
    | true => exact .inr (.inl ⟨rfl, rfl⟩)
    | false => exact .inr (.inr ⟨h, he⟩)

variable {harmful : Sit ι St → Bool}

/-- a state is terminal exactly at the edge.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: the finite set of situations (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `x`: the state

The result is a pair of implications. -/
theorem terminal_rounds (x : {s // s ∈ F}) :
    ((N.rounds R F harmful).model.terminal x = true →
      N.base.hand x.1 = none ∧ N.base.atEdge x.1 = true) ∧
    ((N.rounds R F harmful).model.terminal x = false →
      (∃ μ, N.base.hand x.1 = some μ) ∨ N.Moves x.1) := by
  have e : (N.rounds R F harmful).model.terminal x =
    ((N.base.hand x.1).isNone && N.base.atEdge x.1) := rfl
  rw [e]
  rcases kinds (N := N) x.1 with ⟨μ, h⟩ | ⟨h, he⟩ | ⟨h, he⟩
  · simp [h]
  · simp [h, he]
  · simp only [h, he, Option.isNone_none, Bool.and_false, Bool.false_eq_true, false_implies,
      true_implies, true_and]
    exact .inr ⟨h, he⟩

/-- where a hand-over is due or the robot chooses the state is not terminal.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: the finite set of situations (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `x`, `h`: the state

The result is an equation. -/
theorem rounds_go {x : {s // s ∈ F}} (h : (∃ μ, N.base.hand x.1 = some μ) ∨ N.Moves x.1) :
    (N.rounds R F harmful).model.terminal x = false := by
  show ((N.base.hand x.1).isNone && N.base.atEdge x.1) = false
  rcases h with ⟨μ, h⟩ | ⟨h, he⟩
  · simp [h]
  · simp [h, he]

/-- a joint action in rounds is a list with one entry of the humans' menu.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: the finite set of situations (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `x`, `as`: the state and the list

The result is an equivalence. -/
theorem joint_rounds (x : {s // s ∈ F}) (as : List (Option C)) :
    (N.rounds R F harmful).model.toRoundForm.JointAction x as ↔
      ∃ c ∈ N.roundHuman R x.1, as = [c] := by
  constructor
  · rintro ⟨h1, -, h2⟩
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h1
    exact ⟨c, h2 0 c rfl, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨rfl, le_rfl, fun h a ha => ?_⟩
    obtain rfl : h = 0 := Subsingleton.elim _ _
    obtain rfl := Option.some.inj ha
    exact hc

/-- **What the humans may do obeys the laws in rounds**, also if only a part of the list is taken.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: the finite set of situations (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `may`, `hm`: what they may do; where the robot chooses it is something, and all of it is on the
  list of `R`

The result is a proposition. -/
theorem may_rounds {may : Sit ι St → List C}
    (hm : ∀ s, N.Moves s → may s ≠ [] ∧ ∀ c ∈ may s, c ∈ R.may s) :
    (N.rounds R F harmful).May fun x => N.roundMay may x.1 where
  ne_nil x hx := by
    rcases (terminal_rounds x).2 hx with ⟨μ, h⟩ | h
    · rw [(round_hand (R := R) h may).2.2]
      exact List.cons_ne_nil _ _
    · rw [(round_move (R := R) h.1 may).2.2]
      exact fun e => (hm _ h).1 (List.map_eq_nil_iff.1 e)
  joint x hx as has := by
    classical
    refine (joint_rounds x as).2 ?_
    rcases (terminal_rounds x).2 hx with ⟨μ, h⟩ | h
    · rw [(round_hand (R := R) h may).2.2] at has
      rw [(round_hand (R := R) h may).2.1]
      exact ⟨none, List.mem_singleton.2 rfl, List.mem_singleton.1 has⟩
    · rw [(round_move (R := R) h.1 may).2.2] at has
      rw [(round_move (R := R) h.1 may).2.1]
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 has
      exact ⟨some c, List.mem_map_of_mem (List.mem_dedup.2 ((hm _ h).2 c hc)), rfl⟩

/-- **The model in rounds obeys the laws.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: the finite set of situations (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`: the laws of what the humans may do
* `hF`: the set is not left

The result is a proposition. -/
theorem rounds_ok (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F) :
    (N.rounds R F harmful).Ok := by
  classical
  have hM := may_rounds (N := N) (R := R) (F := F) (harmful := harmful) (may := R.may)
    fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩
  have hJ : (N.rounds R F harmful).model.toRoundForm.IsJoint
      (N.rounds R F harmful).model.joint := fun x hx => by
    refine ⟨FinDist.isProb_pure _, fun as has => ?_⟩
    obtain rfl := FinDist.Charges.of_pure has
    obtain ⟨b, l, e⟩ := List.exists_cons_of_ne_nil (hM.ne_nil x hx)
    refine hM.joint x hx _ ?_
    show (N.roundMay R.may x.1).headD [] ∈ N.roundMay R.may x.1
    have e' : N.roundMay R.may x.1 = b :: l := e
    rw [e']
    exact List.mem_cons_self
  refine ⟨⟨⟨fun x hx => ?_, fun x hx _ => ?_, fun x hx a ha as has => ?_,
    fun x hx a ha as has y hy => ?_⟩, fun _ => List.nodup_singleton _, fun _ _ _ => hJ, hJ,
      fun _ _ => ⟨(), List.mem_singleton.2 rfl, rfl⟩⟩, List.nodup_singleton _,
        List.cons_ne_nil _ _, fun _ _ => FinDist.isProb_pure _, fun _ => hJ, fun x _ => ?_,
          fun _ _ => List.mem_singleton.2 rfl⟩
  · show N.roundMenu x.1 ≠ [] ∧ (N.roundMenu x.1).Nodup
    rcases (terminal_rounds x).2 hx with ⟨μ, h⟩ | h
    · rw [(round_hand (R := R) h R.may).1]
      exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩
    · rw [(round_move (R := R) h.1 R.may).1]
      exact ⟨fun e => menu_ne_nil hN h (List.map_eq_nil_iff.1 e),
        (Finset.nodup_toList _).map (Option.some_injective _)⟩
  · show N.roundHuman R x.1 ≠ [] ∧ (N.roundHuman R x.1).Nodup
    rcases (terminal_rounds x).2 hx with ⟨μ, h⟩ | h
    · rw [(round_hand (R := R) h R.may).2.1]
      exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩
    · rw [(round_move (R := R) h.1 R.may).2.1]
      refine ⟨fun e => hR.ne_nil _ h ?_, (List.nodup_dedup _).map (Option.some_injective _)⟩
      exact List.eq_nil_iff_forall_not_mem.2 fun c hc =>
        List.eq_nil_iff_forall_not_mem.1 (List.map_eq_nil_iff.1 e) c (List.mem_dedup.2 hc)
  · show (N.roundTrans R F x a as).IsProb
    have has' := (joint_rounds x as).1 has
    have ha' : a ∈ N.roundMenu x.1 := ha
    rcases (terminal_rounds x).2 hx with ⟨μ, h⟩ | h
    · rw [roundTrans_hand h]
      exact Meas.isProb_listed (hS.handed _ μ h) _
    · rw [(round_move (R := R) h.1 R.may).2.1] at has'
      rw [(round_move (R := R) h.1 R.may).1] at ha'
      obtain ⟨_, h1, rfl⟩ := has'
      obtain ⟨c, h2, rfl⟩ := List.mem_map.1 h1
      obtain ⟨a, h3, rfl⟩ := List.mem_map.1 ha'
      obtain ⟨s, hsF⟩ := x
      cases s with
      | nil => exact absurd h.2 (by simp [atEdge])
      | cons ix up =>
        rw [roundTrans_move hsF h.1]
        exact Meas.isProb_listed (hR.prob ix up h a (Finset.mem_toList.1 h3) c
          (List.mem_dedup.1 h2)) _
  · show N.base.rank y.1 < N.base.rank x.1
    have hy' : (N.roundTrans R F x a as).Charges y := hy
    have has' := (joint_rounds x as).1 has
    have ha' : a ∈ N.roundMenu x.1 := ha
    rcases (terminal_rounds x).2 hx with ⟨μ, h⟩ | h
    · rw [roundTrans_hand h] at hy'
      obtain ⟨s', hs', rfl⟩ := Meas.charges_listed hy'
      rw [into_mem x (hF.hand x.1 x.2 μ h s' hs')]
      exact hN.hand x.1 μ h s' hs'
    · rw [(round_move (R := R) h.1 R.may).2.1] at has'
      rw [(round_move (R := R) h.1 R.may).1] at ha'
      obtain ⟨_, h1, rfl⟩ := has'
      obtain ⟨c, h2, rfl⟩ := List.mem_map.1 h1
      obtain ⟨a, h3, rfl⟩ := List.mem_map.1 ha'
      obtain ⟨s, hsF⟩ := x
      cases s with
      | nil => exact absurd h.2 (by simp [atEdge])
      | cons ix up =>
        rw [roundTrans_move hsF h.1] at hy'
        obtain ⟨m, hm, rfl⟩ := Meas.charges_listed hy'
        rw [into_mem _
          (hF.move ix up hsF h a (Finset.mem_toList.1 h3) c (List.mem_dedup.1 h2) m hm)]
        exact hR.leads _ h a (Finset.mem_toList.1 h3) c (List.mem_dedup.1 h2) m hm
  · rw [FinDist.toFinsupp_bind]
    show _ = Meas.bind (FinDist.pure ()).toFinsupp _
    rw [FinDist.toFinsupp_pure, Meas.pure_bind]
    rfl

/-! ### The same values -/

/-- **The number 1 at a harmful situation, and 0 at any other**: its mean at the end of the play is
the chance of harm.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `harmful`: the harmful situations at the edge
* `s`: the situation

The result is a number. -/
noncomputable def atHarm (harmful : Sit ι St → Bool) (s : Sit ι St) : ℝ :=
  if harmful s then 1 else 0

/-- **What the robot can guarantee is the same in rounds.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: the finite set of situations (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`: the laws of what the humans may do
* `hF`: the set is not left
* `may`, `hm`: what the humans may do; a part of the list of `R`
* `x`: the state

The result is an equation. -/
theorem worst_rounds (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F)
    {may : Sit ι St → List C} (hm : ∀ s, N.Moves s → may s ≠ [] ∧ ∀ c ∈ may s, c ∈ R.may s)
    (x : {s // s ∈ F}) : (N.rounds R F harmful).worstHarm (fun x => N.roundMay may x.1) x =
      N.worst { R with may := may } (atHarm harmful) x.1 := by
  have hD := rounds_ok (harmful := harmful) hN hS hR hF
  have hC := may_rounds (F := F) (harmful := harmful) hm
  have hR' : ({ R with may := may } : Reactions ι St Ar C).Ok N :=
    ⟨fun s hs => (hm s hs).1, fun ix up hs a ha c hc => hR.prob ix up hs a ha c ((hm _ hs).2 c hc),
      fun s hs a ha c hc => hR.leads s hs a ha c ((hm s hs).2 c hc)⟩
  induction hr : N.base.rank x.1 using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    subst hr
    have ih' : ∀ y : {s // s ∈ F}, N.base.rank y.1 < N.base.rank x.1 → _ :=
      fun y hy => ih _ hy y rfl
    rcases kinds (N := N) x.1 with ⟨μ, h⟩ | ⟨h, he⟩ | h
    · rw [Proposal.worstHarm_step hD hC (rounds_go (.inl ⟨μ, h⟩)), worst_hand hN h]
      show lmin _ (N.roundMenu x.1) = _
      rw [(round_hand (R := R) h may).1]
      show lmax _ (N.roundMay may x.1) = _
      rw [(round_hand (R := R) h may).2.2]
      exact expect_hand hF hN h none [none] ih'
    · have ht : (N.rounds R F harmful).model.terminal x = true := by
        show ((N.base.hand x.1).isNone && N.base.atEdge x.1) = true
        simp [h, he]
      rw [Proposal.worstHarm_end _ ht, worst_edge h he]
      rfl
    · rw [Proposal.worstHarm_step hD hC (rounds_go (.inr h)), worst_move hR' h]
      show lmin _ (N.roundMenu x.1) = _
      rw [(round_move (R := R) h.1 may).1, lmin_image]
      refine lmin_congr _ fun a ha => ?_
      show lmax _ (N.roundMay may x.1) = _
      rw [(round_move (R := R) h.1 may).2.2, lmax_image]
      exact lmax_congr _ fun c hc => expect_move hF hR h (Finset.mem_toList.1 ha)
        ((hm _ h).2 c hc) ih'

/-- **What the robot and the humans can reach together is the same in rounds.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: the finite set of situations (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `hR`: the laws of what the humans may do
* `hF`: the set is not left
* `x`: the state

The result is an equation. -/
theorem helped_rounds (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F)
    (x : {s // s ∈ F}) : (N.rounds R F harmful).helpedHarm (fun x => N.roundMay R.may x.1) x =
      N.helped R (atHarm harmful) x.1 := by
  have hm : ∀ s, N.Moves s → R.may s ≠ [] ∧ ∀ c ∈ R.may s, c ∈ R.may s :=
    fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩
  have hD := rounds_ok (harmful := harmful) hN hS hR hF
  have hC := may_rounds (F := F) (harmful := harmful) hm
  induction hr : N.base.rank x.1 using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    subst hr
    have ih' : ∀ y : {s // s ∈ F}, N.base.rank y.1 < N.base.rank x.1 → _ :=
      fun y hy => ih _ hy y rfl
    rcases kinds (N := N) x.1 with ⟨μ, h⟩ | ⟨h, he⟩ | h
    · rw [Proposal.helpedHarm_step hD hC (rounds_go (.inl ⟨μ, h⟩)), helped_hand hN h]
      show lmin _ (N.roundMenu x.1) = _
      rw [(round_hand (R := R) h R.may).1]
      show lmin _ (N.roundMay R.may x.1) = _
      rw [(round_hand (R := R) h R.may).2.2]
      exact expect_hand hF hN h none [none] ih'
    · have ht : (N.rounds R F harmful).model.terminal x = true := by
        show ((N.base.hand x.1).isNone && N.base.atEdge x.1) = true
        simp [h, he]
      rw [Proposal.helpedHarm_end _ ht, helped_edge h he]
      rfl
    · rw [Proposal.helpedHarm_step hD hC (rounds_go (.inr h)), helped_move hR h]
      show lmin _ (N.roundMenu x.1) = _
      rw [(round_move (R := R) h.1 R.may).1, lmin_image]
      refine lmin_congr _ fun a ha => ?_
      show lmin _ (N.roundMay R.may x.1) = _
      rw [(round_move (R := R) h.1 R.may).2.2, lmin_image]
      exact lmin_congr _ fun c hc => expect_move hF hR h (Finset.mem_toList.1 ha) hc ih'

end OpenHier

end SafeAgents

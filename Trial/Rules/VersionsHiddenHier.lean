import SafeAgents.Rules.HierWorst
import Trial.Rules.VersionsGame

/-!
# On a hierarchy: the least chance of harm that can be promised with hidden lots

On a hierarchy of models `W(s)` (`OpenHier.worst`) is the least chance of harm that the robot can
guarantee, whatever people do, also if they see its action first. This file puts beside it the
version in which the robot draws its action by lot, and people act without having seen what has been
drawn. They may know the probabilities and the whole past.

* **`hiddenLeast`**, `V(s)`: at the edge the harm there, at a hand-over the mean, and where the
  robot chooses the value of the game in which it draws lots over its menu and people answer unseen.
* **`hiddenLeast_least`**: `V(s)` is the least number that the robot can promise. It can
  (`hiddenLeast_guaranteed`), with a policy that reads the present situation only; and nothing less
  can be promised (`hiddenLeast_reached`), also not by a policy that reads the past.
* **`play_le_lots`**: the chance of harm is at most `V(s)` plus the mean sum of a charge for the
  lots that the robot has drawn at each situation (`lotRise`). The charge is at least 0, and 0
  everywhere for some policy.
* `hiddenLeast_le_worst`, `only_le_hiddenLeast`: `V(s)` is at most `W(s)`, and at least the least
  chance of harm for any fixed behaviour of people.

The harm at the edge can be any number. `Trial/Rules/VersionsHiddenHierCoin.lean` has an example
with `V = 1/2` and `W = 1`. For models in rounds see `Trial/Rules/VersionsHidden.lean`.

Definitions: `OpenHier.hiddenLeast`, `OpenHier.lotRise`, `OpenHier.Hides`, `OpenHier.playPast`.
-/

namespace SafeAgents

open Hierarchy Constrained Responsibility
open HierProposal (meanAct)

variable {H A Ar C ι : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St) (R : Reactions ι St Ar C) (e : Sit ι St → ℝ)

/-! ### The recursion -/

/-- **`V(s)`, the least chance of harm that can be promised with hidden lots.** At the edge it is
the harm there, at a hand-over the mean, and where the robot chooses the value of the game in which
the robot draws lots over its menu and the humans answer without seeing the draw.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `e`: the data, what the humans may do, and the harm at the edge of the hierarchy
* the situation

The result is a number. -/
noncomputable def hiddenLeast : Sit ι St → ℝ :=
  N.back e (fun _ s v => lotsValue (N.base.menuAt s).toList (R.may s) (R.after v s)) fun _ _ => 0

/-- **The charge for the lots**: by how much the present lots of a policy raise `V` at worst.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `e`: the data, what the humans may do, and the harm at the edge of the hierarchy
* `p`: the policy
* `s`: the situation

The result is a number. -/
noncomputable def lotRise (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : ℝ :=
  lmax (fun c => meanAct (N.base.menuAt s) (p s) fun a => R.after (N.hiddenLeast R e) s a c)
    (R.may s) - N.hiddenLeast R e s

/-- **The humans do not see the robot's present action**: what they do does not depend on it.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `ν`: how the humans behave; it may read the past

The result is a proposition. -/
def Hides (ν : HierPeople ι St Ar C) : Prop := ∀ past s a a', ν past s a = ν past s a'

variable {N R e}

/-- `V` where a hand-over is due: the mean.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `e`, `hN`: the data, what the humans may do, and the harm at the edge (the first three
  implicit)
* `s`, `μ`, `hμ`: a situation where the hand-over `μ` is due (the first two implicit)

The result is an equation. -/
theorem hiddenLeast_hand (hN : N.Ok) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) :
    N.hiddenLeast R e s = Meas.expect μ (N.hiddenLeast R e) := back_hand hN _ _ _ hμ

/-- `V` at the edge: the harm there.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `e`: the data, what the humans may do, and the harm at the edge (implicit)
* `s`, `hs`, `he`: a situation at the edge (the first implicit)

The result is an equation. -/
theorem hiddenLeast_edge {s : Sit ι St} (hs : N.base.hand s = none)
    (he : N.base.atEdge s = true) : N.hiddenLeast R e s = e s := back_edge _ _ _ hs he

/-- **`V` where the robot chooses**: the value of the game.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `e`, `hN`, `hR`: the data, what the humans may do, the harm at the edge, and the laws
  (the first three implicit)
* `s`, `hs`: a situation where the robot chooses (the first implicit)

The result is an equation. -/
theorem hiddenLeast_move (hN : N.Ok) (hR : R.Ok N) {s : Sit ι St} (hs : N.Moves s) :
    N.hiddenLeast R e s = lotsValue (N.base.menuAt s).toList (R.may s)
      (R.after (N.hiddenLeast R e) s) :=
  (back_move _ _ _ hs).trans (lotsValue_congr (menu_ne_nil hN hs) (hR.ne_nil s hs) fun _ ha _ hc =>
    Reactions.after_congr hR hs (Finset.mem_toList.1 ha) hc fun _ h => ite_eq_left h)

/-- The mean over a menu, written in two ways.

* `Ar`: the robot's actions (implicit)
* `t`: the menu
* `q`, `g`: the probabilities and the numbers

The result is an equation. -/
theorem expect_ofFn_menu (t : Finset Ar) (q g : Ar → ℝ) :
    (FinDist.ofFn t.toList q).expect g = meanAct t q g := by
  simp only [FinDist.ofFn, FinDist.expect, List.map_map, Function.comp_def, smul_eq_mul]
  exact Finset.sum_map_toList _ _

/-- The mean over the robot's action and the mean over what the humans do can change places.

* `Ar`, `C`: the robot's actions, and what the humans can do in one move (implicit)
* `t`, `q`: the menu and the probabilities of the robot's actions
* `μ`: the weights of what the humans do
* `f`: the numbers

The result is an equation. -/
theorem meanAct_swap (t : Finset Ar) (q : Ar → ℝ) (μ : Meas ℝ C) (f : Ar → C → ℝ) :
    meanAct t q (fun a => Meas.expect μ (f a)) =
      Meas.expect μ fun c => meanAct t q fun a => f a c := by
  simp only [meanAct, Meas.expect, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

/-- The mean over a move is additive.

* `ι`, `St`: the names of the models and the states of each model (implicit)
* `law`: the law of the moves
* `f`, `g`: two functions of the duration and the next situation
* `s`: the situation

The result is an equation. -/
theorem mean_add (law : (i : ι) → St i → Meas ℝ (ℝ × St i)) (f g : ℝ → Sit ι St → ℝ)
    (s : Sit ι St) : mean law (fun d s' => f d s' + g d s') s = mean law f s + mean law g s :=
  match s with
  | [] => (add_zero _).symm
  | _ :: _ => Meas.expect_add_fun _ _ _

variable {ν : HierPeople ι St Ar C} {p : Sit ι St → Ar → ℝ}

/-- **If the humans do not see the action, the chance of harm is at most `V(s)` plus the mean sum of
the charges for the lots.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `hN`, `hS`, `hR`: the data, what the humans may do, and their laws (the first two
  implicit)
* `e`: the harm at the edge of the hierarchy (implicit)
* `ν`, `hν`, `hU`: a way in which the humans behave; it stays within what they may do and does not
  read the present action (the first implicit)
* `p`, `hp`: a policy of the robot (the first implicit)
* `s`: the situation
* `past`: what has happened before

The result is an inequality for every past. -/
theorem play_le_lots (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hν : R.Within N ν) (hU : Hides ν)
    (hp : N.Laws p) (s : Sit ι St) : ∀ past, N.play R ν p e (fun _ _ => 0) s past ≤
      N.hiddenLeast R e s + N.play R ν p (fun _ => 0) (fun s _ => N.lotRise R e p s) s past := by
  refine hier_induction hN (T := fun s => ∀ past, N.play R ν p e (fun _ _ => 0) s past ≤
    N.hiddenLeast R e s + N.play R ν p (fun _ => 0) (fun s _ => N.lotRise R e p s) s past)
    (fun s μ hμ ih past => ?_) (fun s hs he past => ?_) (fun s hs ih past => ?_) s
  · rw [hiddenLeast_hand hN hμ, play_hand hN _ _ hμ, play_hand hN _ _ hμ, ← Meas.expect_add_fun]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' _
  · rw [hiddenLeast_edge hs he, play_edge _ _ hs he, play_edge _ _ hs he, add_zero]
  · obtain ⟨a₀, ha₀⟩ := hN.menu s hs.1 hs.2
    obtain ⟨h1, h2⟩ := hν past s hs a₀ ha₀
    -- what comes after the robot's action, for given lots of the people
    have h3 : meanAct (N.base.menuAt s) (p s) (fun a => Meas.expect (ν past s a₀)
        (R.after (N.hiddenLeast R e) s a)) ≤ N.hiddenLeast R e s + N.lotRise R e p s := by
      rw [meanAct_swap, lotRise, add_sub_cancel]
      have h4 := Meas.expect_mono h1.1 (g := fun _ => lmax (fun c => meanAct (N.base.menuAt s) (p s)
        fun a => R.after (N.hiddenLeast R e) s a c) (R.may s)) fun c hc =>
          le_lmax (fun c => meanAct (N.base.menuAt s) (p s) fun a =>
            R.after (N.hiddenLeast R e) s a c) (h2 c hc) rfl
      rwa [SafeAgents.expect_const, h1.2, one_mul] at h4
    have h5 : ∀ a ∈ N.base.menuAt s, (0 : ℝ) + Meas.expect (ν past s a) (fun c =>
        mean (fun i x => R.law i x a c) (fun d s' => N.play R ν p e (fun _ _ => 0) s'
          ((s, some (a, c, d)) :: past)) s) ≤
        Meas.expect (ν past s a₀) (R.after (N.hiddenLeast R e) s a) +
          Meas.expect (ν past s a) fun c => mean (fun i x => R.law i x a c) (fun d s' =>
            N.play R ν p (fun _ => 0) (fun s _ => N.lotRise R e p s) s'
              ((s, some (a, c, d)) :: past)) s := fun a ha => by
      rw [zero_add, hU past s a₀ a, ← Meas.expect_add_fun]
      refine Meas.expect_mono (hν past s hs a ha).1.1 fun c hc => ?_
      rw [Reactions.after, ← mean_add]
      exact Reactions.mean_mono hR hs ha ((hν past s hs a ha).2 c hc) fun d s' h' => ih s' h' _
    rw [play_move hR hν _ _ hs, play_move hR hν _ _ hs]
    refine (meanAct_mono (hp s hs) h5).trans ?_
    have h6 := meanAct_lin (N.base.menuAt s) (p s) (fun a => Meas.expect (ν past s a₀)
      (R.after (N.hiddenLeast R e) s a)) (fun a => Meas.expect (ν past s a) fun c =>
        mean (fun i x => R.law i x a c) (fun d s' => N.play R ν p (fun _ => 0)
          (fun s _ => N.lotRise R e p s) s' ((s, some (a, c, d)) :: past)) s) 1 1
    have h7 := meanAct_lin (N.base.menuAt s) (p s) (fun _ => N.lotRise R e p s)
      (fun a => Meas.expect (ν past s a) fun c =>
        mean (fun i x => R.law i x a c) (fun d s' => N.play R ν p (fun _ => 0)
          (fun s _ => N.lotRise R e p s) s' ((s, some (a, c, d)) :: past)) s) 1 1
    simp only [one_mul] at h6 h7
    rw [h6, h7, meanAct_const (hp s hs)]
    linarith

/-! ### The robot can promise it -/

/-- **The charge for the lots is at least 0.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `e`, `hN`, `hR`: the data, what the humans may do, the harm at the edge, and the laws
  (the first three implicit)
* `p`, `hp`: a policy of the robot (the first implicit)
* `s`, `hs`: a situation where the robot chooses (the first implicit)

The result is an inequality. -/
theorem lotRise_nonneg (hN : N.Ok) (hR : R.Ok N) (hp : N.Laws p) {s : Sit ι St}
    (hs : N.Moves s) : 0 ≤ N.lotRise R e p s := by
  obtain ⟨_, _, q, hq, _, h2⟩ := exists_saddle (menu_ne_nil hN hs) (hR.ne_nil s hs)
    (R.after (N.hiddenLeast R e) s)
  rw [← hiddenLeast_move hN hR hs] at h2
  have h3 := le_lotsWorst hq h2 (hp s hs)
  simp only [lotsWorst, expect_ofFn_menu] at h3
  exact sub_nonneg.2 h3

/-- **The robot can keep the chance of harm at `V(s)` or below, if the humans do not see its present
action.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `hN`, `hS`, `hR`: the data, what the humans may do, and their laws (the first two
  implicit)
* `e`: the harm at the edge of the hierarchy (implicit)

The result: one policy does this against every such way in which the humans may behave, and its lots
are charged nowhere. The policy reads the present situation only. -/
theorem hiddenLeast_guaranteed (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) :
    ∃ p, N.Laws p ∧ (∀ s, N.Moves s → N.lotRise R e p s = 0) ∧
      ∀ ν : HierPeople ι St Ar C, R.Within N ν → Hides ν → ∀ s past,
        N.play R ν p e (fun _ _ => 0) s past ≤ N.hiddenLeast R e s := by
  have h1 : ∀ s, ∃ q : Ar → ℝ, N.Moves s → q ∈ lawsOn (N.base.menuAt s).toList ∧
      ∀ c ∈ R.may s, meanAct (N.base.menuAt s) q (fun a => R.after (N.hiddenLeast R e) s a c) ≤
        N.hiddenLeast R e s := fun s => by
    by_cases hs : N.Moves s
    · obtain ⟨p, hp, _, _, h, _⟩ := exists_saddle (menu_ne_nil hN hs) (hR.ne_nil s hs)
        (R.after (N.hiddenLeast R e) s)
      rw [← hiddenLeast_move hN hR hs] at h
      exact ⟨p, fun _ => ⟨hp, fun c hc => (expect_ofFn_menu _ _ _).symm.trans_le (h c hc)⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hs⟩
  choose p hp using h1
  have hL : N.Laws p := fun s hs => (hp s hs).1
  have h0 : ∀ s, N.Moves s → N.lotRise R e p s = 0 := fun s hs =>
    le_antisymm (sub_nonpos.2 (lmax_le _ (hR.ne_nil s hs) (hp s hs).2)) (lotRise_nonneg hN hR hL hs)
  refine ⟨p, hL, h0, fun ν hν hU s past => ?_⟩
  have h2 := play_le_lots (e := e) hN hS hR hν hU hL s past
  have h3 := play_sum_le hN hS hR hν hL (Reactions.choices_rank hN hR) le_rfl
    (ℓ := fun s _ => N.lotRise R e p s)
    (fun s hs => ((meanAct_const (hL s hs) _).trans (h0 s hs)).le) s past
  rw [mul_zero] at h3
  linarith

/-! ### Nothing less -/

/-- **The chance of harm, if also the robot's policy may read the past.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`: the data and what the humans may do
* `ν`: how the humans behave
* `σ`: the policy; it may read the past
* `e`: the harm at the edge
* the situation and the past

The result is a number. -/
noncomputable def playPast (N : OpenHier H A Ar ι St) (R : Reactions ι St Ar C)
    (ν : HierPeople ι St Ar C)
    (σ : List (Sit ι St × Option (Ar × C × ℝ)) → Sit ι St → Ar → ℝ) (e : Sit ι St → ℝ) :
    Sit ι St → List (Sit ι St × Option (Ar × C × ℝ)) → ℝ :=
  rankFix N.base.rank (fun s v past => match N.base.hand s with
    | some μ => Meas.expect μ fun s' =>
        if N.base.rank s' < N.base.rank s then v s' ((s, none) :: past) else 0
    | none => if N.base.atEdge s then e s else
        meanAct (N.base.menuAt s) (σ past s) fun a => Meas.expect (ν past s a) fun c =>
          mean (fun i x => R.law i x a c) (fun d s' => if N.base.rank s' < N.base.rank s then
            v s' ((s, some (a, c, d)) :: past) else 0) s) fun _ _ => 0

/-- For a policy that does not read the past this is the chance of harm that is known already.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `e`, `ν`: the data, what the humans may do, the harm at the edge, and how the humans
  behave (implicit)
* `p`: the policy

The result is an equation. -/
theorem playPast_const (p : Sit ι St → Ar → ℝ) :
    N.playPast R ν (fun _ => p) e = N.play R ν p e fun _ _ => 0 := by
  unfold playPast play
  simp only [zero_add]
  rfl

variable {σ : List (Sit ι St × Option (Ar × C × ℝ)) → Sit ι St → Ar → ℝ}

/-- One step of the recursion.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `e`, `ν`, `σ`: the data, what the humans may do, the harm at the edge, how the humans
  behave, and the policy (implicit)
* `s`, `past`: the situation and the past

The result is an equation. -/
theorem playPast_eq (s : Sit ι St) (past : List (Sit ι St × Option (Ar × C × ℝ))) :
    N.playPast R ν σ e s past = match N.base.hand s with
    | some μ => Meas.expect μ fun s' =>
        if N.base.rank s' < N.base.rank s then N.playPast R ν σ e s' ((s, none) :: past) else 0
    | none => if N.base.atEdge s then e s else
        meanAct (N.base.menuAt s) (σ past s) fun a => Meas.expect (ν past s a) fun c =>
          mean (fun i x => R.law i x a c) (fun d s' => if N.base.rank s' < N.base.rank s then
            N.playPast R ν σ e s' ((s, some (a, c, d)) :: past) else 0) s := by
  unfold playPast
  refine congrFun (rankFix_eq (fun s v v' h => funext fun past => ?_) _ s) past
  have h1 : ∀ s' past', (if N.base.rank s' < N.base.rank s then v s' past' else 0) =
      if N.base.rank s' < N.base.rank s then v' s' past' else 0 := fun s' past' => by
    by_cases h' : N.base.rank s' < N.base.rank s
    · simp only [h', ite_true, h s' h']
    · simp only [h', ite_false]
  simp only [h1]

/-- **The humans can bring about at least `V(s)` without seeing the robot's present action**,
against every policy, also against one that reads the past.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `hN`, `hS`, `hR`: the data, what the humans may do, and their laws (the first two
  implicit)
* `e`: the harm at the edge of the hierarchy (implicit)

The result: one way to behave does this against every policy. It is random and reads the present
situation only. -/
theorem hiddenLeast_reached (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) :
    ∃ ν : HierPeople ι St Ar C, R.Within N ν ∧
      (∀ past past' s a a', ν past s a = ν past' s a') ∧
      ∀ σ : List (Sit ι St × Option (Ar × C × ℝ)) → Sit ι St → Ar → ℝ, (∀ past, N.Laws (σ past)) →
        ∀ s past, N.hiddenLeast R e s ≤ N.playPast R ν σ e s past := by
  have h1 : ∀ s, ∃ w : Meas ℝ C, N.Moves s → (Meas.IsProb w ∧ ∀ c ∈ w.support, c ∈ R.may s) ∧
      ∀ a ∈ N.base.menuAt s, N.hiddenLeast R e s ≤
        Meas.expect w (R.after (N.hiddenLeast R e) s a) := fun s => by
    by_cases hs : N.Moves s
    · obtain ⟨_, _, q, hq, _, h⟩ := exists_saddle (menu_ne_nil hN hs) (hR.ne_nil s hs)
        (R.after (N.hiddenLeast R e) s)
      rw [← hiddenLeast_move hN hR hs] at h
      refine ⟨(FinDist.ofFn (R.may s) q).toFinsupp, fun _ => ⟨⟨(lawsOn_isProb hq).toFinsupp,
        fun c hc => (of_charges_ofFn (FinDist.charges_of_mem_support hc)).1⟩, fun a ha => ?_⟩⟩
      rw [FinDist.expect_toFinsupp]
      exact h a (Finset.mem_toList.2 ha)
    · exact ⟨0, fun h => absurd h hs⟩
  choose w hw using h1
  have hν : R.Within N (fun _ s _ => w s) := fun _ s hs _ _ => (hw s hs).1
  refine ⟨fun _ s _ => w s, hν, fun _ _ _ _ _ => rfl, fun σ hσ s => ?_⟩
  refine hier_induction hN (T := fun s => ∀ past, N.hiddenLeast R e s ≤
    N.playPast R (fun _ s _ => w s) σ e s past)
    (fun s μ hμ ih past => ?_) (fun s hs he past => ?_) (fun s hs ih past => ?_) s
  · rw [hiddenLeast_hand hN hμ, playPast_eq]
    simp only [hμ]
    refine Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ?_
    rw [ite_eq_left (hN.hand s μ hμ s' hs')]
    exact ih s' hs' _
  · rw [hiddenLeast_edge hs he, playPast_eq]
    simp only [hs, he, ite_true, le_refl]
  · rw [playPast_eq]
    simp only [hs.1, hs.2, Bool.false_eq_true, ite_false]
    refine (meanAct_const (hσ past s hs) (N.hiddenLeast R e s)).symm.le.trans
      (meanAct_mono (hσ past s hs) fun a ha => ((hw s hs).2 a ha).trans ?_)
    refine Meas.expect_mono (hw s hs).1.1.1 fun c hc => ?_
    refine Reactions.mean_mono hR hs ha ((hw s hs).1.2 c hc) fun d s' h' => ?_
    rw [ite_eq_left h']
    exact ih s' h' _

/-- **`V(s)` is the least number that the robot can promise**, if the humans do not see its present
action. The robot may use a policy that reads the past, and it need not.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `hN`, `hS`, `hR`: the data, what the humans may do, and their laws (the first two
  implicit)
* `e`: the harm at the edge of the hierarchy (implicit)
* `s`, `past`: the situation and the past

The result: `V(s)` is the least element of the set of the numbers `x` for which some policy keeps
the chance of harm at `x` or below, whatever the humans do unseen. -/
theorem hiddenLeast_least (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (s : Sit ι St)
    (past : List (Sit ι St × Option (Ar × C × ℝ))) :
    IsLeast {x : ℝ | ∃ σ : List (Sit ι St × Option (Ar × C × ℝ)) → Sit ι St → Ar → ℝ,
      (∀ past, N.Laws (σ past)) ∧ ∀ ν : HierPeople ι St Ar C, R.Within N ν → Hides ν →
        N.playPast R ν σ e s past ≤ x} (N.hiddenLeast R e s) := by
  constructor
  · obtain ⟨p, hp, _, h⟩ := hiddenLeast_guaranteed (e := e) hN hS hR
    refine ⟨fun _ => p, fun _ => hp, fun ν hν hU => ?_⟩
    rw [playPast_const]
    exact h ν hν hU s past
  · rintro x ⟨σ, hσ, h⟩
    obtain ⟨ν, hν, hU, h1⟩ := hiddenLeast_reached (e := e) hN hS hR
    exact (h1 σ hσ s past).trans (h ν hν fun past s a a' => hU past past s a a')

end OpenHier

end SafeAgents

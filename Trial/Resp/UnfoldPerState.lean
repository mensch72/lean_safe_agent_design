import Trial.Resp.UnfoldCore
import SafeAgents.Examples.Toy

/-!
# Trial: resolution of ambiguity per history and per draw differ (task 4.1, question B6)

`PerDrawAttains` claims that every likelihood that the tree view attains under some resolution of
its ambiguity is attained by a resolution per draw, as the core's path law reads it (a function
of the event type and the pre-event state; the plan says "per state").  The claim
is false (`not_PerDrawAttains`): in the model `Merge` chance draws `l` or `r` with probability
1/2 each, both moves land in the state `z`, and there the ambiguity agent selects `a` or `b`.
For the event "`l` and then `a`, or `r` and then `b`" a resolution per history reaches the
probability 1, and every resolution per draw gives 1/2.  The repair is
`range_like_treeView_treeShaped` (`Trial/Resp/UnfoldCore.lean`): the claim holds on tree-shaped
models.
-/

namespace SafeAgents.Resp

/-- **The claim that resolutions per draw attain every likelihood of the tree view** (question B6;
false, `not_PerDrawAttains`).  It has no parameters.

The result is the proposition: for every well-formed model over `ℚ`, every set of opened movers,
every policy of the closed movers, every start state, outcome set and pure profile of the opened
movers, and every resolution `r` of the ambiguity of the tree view, some resolution `k` per draw
gives the likelihood under `r` as a probability under the core's path law. -/
def PerDrawAttains : Prop :=
  ∀ (S : GameSig) (X : Type) [DecidableEq X] (G : EventGameForm S X ℚ) (opened : S.M → Bool)
    (π : Profile S ℚ) (x₀ : X) (ε : List (Move S X) → Prop) [DecidablePred ε]
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))), G.WF → π.IsPolicy →
    ∀ r : Responsibility.Res (treeView G opened π x₀), ∃ k : S.E → X → ℕ,
      Responsibility.like (treeOwner S (occLabels G opened x₀)) ∅ ε κ κ
          (treeView G opened π x₀) r =
        (G.pathLawFrom (closeStep G opened π (occLabels G opened x₀) κ k) x₀).expect fun H =>
          if ε H then 1 else 0

namespace Merge

/-- the states: the start, the two pre-event states of the chance draw, the common landing state
`z`, and the two terminal states.  The result is a type with six elements. -/
inductive St
  /-- the start -/
  | s0
  /-- the pre-event state of the first chance draw -/
  | l
  /-- the pre-event state of the second chance draw -/
  | r
  /-- the state in which both moves land; the ambiguity agent moves there -/
  | z
  /-- the terminal state after the selection `a` -/
  | ta
  /-- the terminal state after the selection `b` -/
  | tb
  deriving DecidableEq

/-- the list of all states.  The result is the instance `Enum St`. -/
instance : Enum St := ⟨[.s0, .l, .r, .z, .ta, .tb], fun x => by cases x <;> decide, by decide⟩

/-- the list of the two event types `Bool`.  The result is the instance `Enum Bool`. -/
local instance enumBool : Enum Bool := ⟨[true, false], fun x => by cases x <;> decide, by decide⟩

/-- the signature: the movers and the event types are `Bool` (`true` for the ambiguity agent,
`false` for chance), information states are states, the actions are `Bool`; the ambiguity agent
has the menu `[true, false]` (`a` and `b`) at `z`, and all other menus are `[true]`.  It has no
parameters; the result is a game signature. -/
@[reducible] def sig : GameSig where
  M := Bool
  E := Bool
  B := St
  A := Bool
  kind := fun
    | true => .ambiguity
    | false => .chance
  owner := id
  menu := fun
    | true, .z => [true, false]
    | _, _ => [true]

/-- the model (see the module docstring).  It has no parameters; the result is a game form over
`ℚ`. -/
def game : EventGameForm sig St ℚ where
  info := fun _ x => x
  pre := fun
    | .s0 => ⟨[((false, .l), 1 / 2), ((false, .r), 1 / 2)]⟩
    | .z => ⟨[((true, .z), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | false, _, _ => ⟨[(.z, 1)]⟩
    | true, _, true => ⟨[(.ta, 1)]⟩
    | true, _, false => ⟨[(.tb, 1)]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .s0 => 2
    | .z => 1
    | _ => 0

/-- the model is well formed.  The result is `game.WF`. -/
theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- the profile that takes the action `true` everywhere (no player moves in the model).  It has
no parameters; the result is a profile over `ℚ`. -/
def prof : Profile sig ℚ := fun _ _ => FinDist.pure true

/-- `prof` is a policy.  The result is `prof.IsPolicy`. -/
theorem prof_isPolicy : prof.IsPolicy := (Profile.isPolicyB_iff prof).1 (by decide +kernel)

/-- the event "`l` and then `a`, or `r` and then `b`", as a test of histories.

Its unnamed argument is a history; the result is a Boolean. -/
def event : List (Move sig St) → Bool
  | [m, m'] => (decide (m.y = .l) && m'.a) || (decide (m.y = .r) && !m'.a)
  | _ => false

/-- a resolution of ambiguity per history that selects `a` after `l` and `b` after `r`.  The
result is a resolution per history. -/
def res : HistRes sig St := fun h _ _ => if h.any fun m => decide (m.y = .l) then 0 else 1

/-- no mover is opened: the model has no player.  The result is a set of movers. -/
def opened : sig.M → Bool := fun _ => false

/-- the pure profile of the opened movers (there is no label).  The result is a profile on the
signature of the tree view. -/
def noChoice : Responsibility.Profile (treeSig sig (occLabels game opened .s0)) :=
  (treeSig sig (occLabels game opened .s0)).defaultProfile

/-- the closing policy of the model reads a resolution per draw at the draw at `z` only, and
there only whether the position is 0.

* `k`: the resolution per draw

The result is that `k` and the constant resolution `min (k true .z) 1` give the same closing
policy. -/
theorem closeStep_eq (k : Bool → St → ℕ) :
    closeStep game opened prof (occLabels game opened .s0) noChoice k =
      closeStep game opened prof (occLabels game opened .s0) noChoice
        fun _ _ => min (k true .z) 1 := by
  funext e y
  cases e with
  | false => rfl
  | true =>
      cases y with
      | z =>
          show (pointAt [true, false] (k true .z) : FinDist ℚ Bool) =
            pointAt [true, false] (min (k true .z) 1)
          simp [pointAt]
      | _ =>
          show (pointAt [true] _ : FinDist ℚ Bool) = pointAt [true] _
          simp [pointAt]

/-- under the resolution `res` per history the event is certain.

The result is that its probability in the closed model is 1. -/
theorem closedLike_res :
    closedLike game opened prof (occLabels game opened .s0) noChoice
      (fun H => event H = true) res (game.rank .s0) [] .s0 = 1 := by
  decide +kernel

/-- under every resolution per draw the event has the probability 1/2.

* `k`: the resolution per draw

The result is that its probability under the core's path law of the closing policy is 1/2. -/
theorem pathLaw_perDraw (k : Bool → St → ℕ) :
    (game.pathLawFrom (closeStep game opened prof (occLabels game opened .s0) noChoice k)
      .s0).expect (fun H => if event H = true then (1 : ℚ) else 0) = 1 / 2 := by
  rw [closeStep_eq]
  have h : min (k true .z) 1 = 0 ∨ min (k true .z) 1 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> decide +kernel

end Merge

/-- **resolutions per draw do not attain every likelihood of the tree view** (question B6): in
`Merge` a resolution of the tree gives the event the likelihood 1, every resolution per draw
gives it the probability 1/2.  It has no parameters; the result is `¬ PerDrawAttains`. -/
theorem not_PerDrawAttains : ¬ PerDrawAttains := by
  intro h
  obtain ⟨k, hk⟩ := h Merge.sig Merge.St Merge.game Merge.opened Merge.prof .s0
    (fun H => Merge.event H = true) Merge.noChoice Merge.game_wf Merge.prof_isPolicy
    (treeRes Merge.game Merge.opened Merge.prof (occLabels Merge.game Merge.opened .s0)
      (Merge.game.rank .s0) Merge.res [] .s0)
  have h1 := like_treeView_profile Merge.game Merge.opened Merge.prof
    (fun H => Merge.event H = true) Merge.game_wf Merge.prof_isPolicy .s0 ∅ Merge.noChoice
    Merge.res
  rw [Merge.closedLike_res] at h1
  have h2 := Merge.pathLaw_perDraw k
  have h3 : (1 : ℚ) = 1 / 2 := h1.symm.trans (hk.trans h2)
  norm_num at h3

end SafeAgents.Resp

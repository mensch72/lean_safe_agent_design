import SafeAgents.Analyst.Interp
import SafeAgents.Mind.BeliefMarkov

/-!
# Several AI players inside one reality (plan task 8.1; `plan.md`, Section 5.10)

`Mind.withMind` puts the memory of one AI player into the state.  Here a family of AI players
(`Mind.Minds`) lives in one world: each has a sensor, a memory, an update of the memory by its
readings, and a procedure, a rule on its memory (a model code may be a part of the memory).

* **The form** `Minds.form` has the memories of all AI players in the state.  It is `withMind`
  for the joint sensor and the joint memory, so it is well formed and keeps the rank law
  (`form_wf`, `form_rankLaw`); its menus are those of the world (`form_menuAt`).
* **Closing** a group of AI players puts their procedures at their moves (`Minds.close`).  First
  some, then others, is closing at once (`close_close`).
* **Opening** a group again puts any policy at its moves (`Minds.reopen`); closing it once more
  gives the closed model back (`close_reopen`).
* **The law of the world's histories** is that of the world under the behaviour in which every
  AI player acts on the memory that its own readings of the history give (`pathLawFrom_close`).
* **Seen from one AI player** the others and their memories are a part of the world: `seenBy` is
  `withMind` for this player over the world of the others, and a renaming of the states
  (`split_bijective`) carries the dynamics (`split_commutesOpen`) and the closed policy to
  `mindPolicy` (`split_commutes`).  Every theorem on one memory therefore applies.
* **Forgetting** the memories is an interpretation map that commutes (`forgetMind_commutesOpen`).

`S`, `X`, `K`, `D` always name the signature, the states of the world, the scalars and the laws of
waiting times; `ι` the labels of the AI players.
-/

namespace SafeAgents
namespace Mind

/-- **a family of AI players in one world**: their minds and their procedures.  Data only.

* `S`, `X`, `K`: the signature, the states of the world, the scalars
* `ι`: the labels of the AI players

The result is the type of such families. -/
structure Minds (S : GameSig) (X K ι : Type) : Type 1 where
  /-- the readings of each AI player (parameters: those of `Minds`) -/
  Ω : ι → Type
  /-- the memory of each AI player; it may contain a model code (parameters: those of `Minds`) -/
  Mem : ι → Type
  /-- the AI player that moves for a mover, `none` if the mover is not an AI player; so no mover is
  claimed by two AI players (parameters: those of `Minds`) -/
  runs : S.M → Option ι
  /-- the sensor of each AI player (parameters: those of `Minds`) -/
  see : ∀ i, Sensor S X (Ω i)
  /-- the update of each AI player's memory by a reading (parameters: those of `Minds`) -/
  upd : ∀ i, Mem i → Ω i → Mem i
  /-- the procedure of each AI player: from its memory, the event type and the information state of
  the mover to a law of actions (parameters: those of `Minds`) -/
  proc : ∀ i, Mem i → S.E → S.B → FinDist K S.A

/-- **forgetting a memory**: the map from the world with a mind to the world.

* `S`, `X`: the signature and the states of the world
* `Mem`: the memory states

The result is an interpretation map. -/
def forgetMind (S : GameSig) (X Mem : Type) : InterpMap S S (X × Mem) X := ⟨Prod.fst, id, id⟩

/-- **forgetting a memory commutes with the open dynamics**: a mind that only observes does not
change what it observes.

* `S`, `X`, `K`, `D`, `[Semiring K]`: as in the header, with the arithmetic of the scalars
* `Ω`, `Mem`: the readings and the memory states
* `G`: the world
* `see`, `upd`: the sensor and the update of the memory

The result is `CommutesOpen` for `forgetMind`, `withMind G see upd` and `G`. -/
theorem forgetMind_commutesOpen {S : GameSig} {X K D Ω Mem : Type} [Semiring K]
    (G : EventGameForm S X K D) (see : Sensor S X Ω) (upd : Mem → Ω → Mem) :
    (forgetMind S X Mem).CommutesOpen (withMind G see upd) G where
  pre z := by
    rw [← FinDist.toFinsupp_map]
    simp only [withMind, EventGameForm.augment, FD.map_map]
    exact congrArg _ (by simp [forgetMind, FinDist.map])
  land e z a := by
    rw [← FinDist.toFinsupp_map]
    simp only [withMind, EventGameForm.augment, FD.map_map]
    exact congrArg _ (by simp [forgetMind, FinDist.map])
  term z := (G.augment_isTerminal _ _ z).symm
  wp _ _ := rfl
  hold _ := rfl

namespace Minds

variable {S : GameSig} {X K D ι : Type} (A : Minds S X K ι)

/-- the memories of all AI players together

* `S`, `X`, `K`, `ι`: as in `Minds`
* `A`: the family

The result is the type of functions that give each AI player a memory state. -/
abbrev Mems : Type := ∀ i, A.Mem i

/-- the joint sensor: at every move each AI player gets its own reading

* `S`, `X`, `K`, `ι`, `A`: as in `Mems`

The result is a sensor whose readings are families of readings. -/
def jointSee : Sensor S X (∀ i, A.Ω i) := fun e y a x' i => A.see i e y a x'

/-- the joint update: each AI player updates its own memory by its own reading

* `S`, `X`, `K`, `ι`, `A`: as in `Mems`
* `μ`, `ω`: the memories and the readings

The result is the family of the new memories. -/
def jointUpd (μ : A.Mems) (ω : ∀ i, A.Ω i) : A.Mems := fun i => A.upd i (μ i) (ω i)

/-- **reality with all minds in the state**: `withMind` for the joint sensor and memory.

* `S`, `X`, `K`, `D`, `ι`, `A`: as in the header and in `Mems`
* `G`: the world

The result is a form on the pairs of a state of the world and a family of memories. -/
def form (G : EventGameForm S X K D) : EventGameForm S (X × A.Mems) K D :=
  withMind G A.jointSee A.jointUpd

/-- the form with all minds is well formed if the world is

* `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: `K` is a semiring; `K` is ordered; the laws of
  waits of `D`
* `S`, `X`, `K`, `D`, `ι`, `A`, `G`: as in `form`; `[Semiring K]`, `[PartialOrder K]`,
  `[WaitWF D]`: the structures that `WF` needs
* `hG`: the world is well formed

The result is `(A.form G).WF`. -/
theorem form_wf [Semiring K] [PartialOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (hG : G.WF) : (A.form G).WF := withMind_wf G _ _ hG

/-- the form with all minds keeps the rank law

* `[Zero K]`: the 0 of `K`
* `S`, `X`, `K`, `D`, `ι`, `A`, `G`: as in `form`; `[Zero K]`: the scalars have a zero
* `hG`: the rank law of the world

The result is `(A.form G).RankLaw`. -/
theorem form_rankLaw [Zero K] (G : EventGameForm S X K D) (hG : G.RankLaw) :
    (A.form G).RankLaw := withMind_rankLaw G _ _ hG

/-- **the menus are those of the world**, whatever is closed: closing changes the policy and not
the form, so the actions that a closed player does not take are still in the model.

* `S`, `X`, `K`, `D`, `ι`, `A`, `G`: as in `form`
* `e`, `z`: the event type and the state

The result is an equality of menus. -/
theorem form_menuAt (G : EventGameForm S X K D) (e : S.E) (z : X × A.Mems) :
    (A.form G).menuAt e z = G.menuAt e z.1 := rfl

/-- **closing a group of AI players**: at the moves of its members their procedures act, on their
own memories; at all other moves the given policy acts.

* `S`, `X`, `K`, `D`, `ι`, `A`, `G`: as in `form`
* `p`: the group that is closed
* `σ`: the policy at the other moves (of persons, or of AI players that stay open)

The result is a state policy of the form with all minds. -/
def close (G : EventGameForm S X K D) (p : ι → Bool) (σ : StatePolicy S (X × A.Mems) K) :
    StatePolicy S (X × A.Mems) K := fun e z =>
  match A.runs (S.owner e) with
  | some i => if p i then A.proc i (z.2 i) e (G.info (S.owner e) z.1) else σ e z
  | none => σ e z

/-- **opening a group of AI players**: at the moves of its members any policy `σ'` may act, for
example a hypothetical policy model or one action that was not taken; elsewhere nothing changes.
"The model is open for the group" means that `σ'` is a free argument.

* `S`, `X`, `K`, `ι`, `A`: as in `Mems`
* `p`: the group that is opened
* `τ`: the policy of the (partly) closed model
* `σ'`: the policy that is put at the moves of the group

The result is a state policy of the form with all minds. -/
def reopen (p : ι → Bool) (τ σ' : StatePolicy S (X × A.Mems) K) : StatePolicy S (X × A.Mems) K :=
  fun e z => match A.runs (S.owner e) with
  | some i => if p i then σ' e z else τ e z
  | none => τ e z

/-- the closed model has a policy on the menus, if the procedures and the other policy are such

* `[Semiring K]`, `[PartialOrder K]`: `K` is a semiring; `K` is ordered
* `S`, `X`, `K`, `D`, `ι`, `A`, `G`, `p`, `σ`: as in `close`; `[Semiring K]`, `[PartialOrder K]`:
  the structures that policies need
* `hproc`: every procedure is a policy at every memory state
* `hσ`: the other policy is a policy of the form

The result is that `A.close G p σ` is a policy of the form at its draws. -/
theorem close_isPolicyAtDraws [Semiring K] [PartialOrder K] (G : EventGameForm S X K D)
    (p : ι → Bool) {σ : StatePolicy S (X × A.Mems) K} (hproc : ∀ i μ, Profile.IsPolicy (A.proc i μ))
    (hσ : σ.IsPolicyAtDraws (A.form G)) : (A.close G p σ).IsPolicyAtDraws (A.form G) := by
  refine ⟨fun e z a ha => ?_, fun x q hq hne => ?_⟩
  · unfold close at ha
    split at ha
    · split_ifs at ha
      · exact (hproc _ _).onMenu e _ a ha
      · exact hσ.onMenu e z a ha
    · exact hσ.onMenu e z a ha
  · unfold close
    split
    · split_ifs
      · exact (hproc _ _).prob q.1 _ hne
      · exact hσ.prob x q hq hne
    · exact hσ.prob x q hq hne

/-- the opened model has a policy on the menus, if both policies are such

* `[Semiring K]`, `[PartialOrder K]`: `K` is a semiring; `K` is ordered
* `hτ`, `hσ'`: `τ.IsPolicyAtDraws (A.form G)`; `σ'.IsPolicyAtDraws (A.form G)`
* `S`, `X`, `K`, `D`, `ι`, `A`, `G`: as in `form`; `[Semiring K]`, `[PartialOrder K]`: the
  structures that policies need
* `p`, `τ`, `σ'`: as in `reopen`, with `hτ`, `hσ'`: they are policies of the form

The result is that `A.reopen p τ σ'` is a policy of the form at its draws. -/
theorem reopen_isPolicyAtDraws [Semiring K] [PartialOrder K] (G : EventGameForm S X K D)
    (p : ι → Bool) {τ σ' : StatePolicy S (X × A.Mems) K} (hτ : τ.IsPolicyAtDraws (A.form G))
    (hσ' : σ'.IsPolicyAtDraws (A.form G)) : (A.reopen p τ σ').IsPolicyAtDraws (A.form G) := by
  refine ⟨fun e z a ha => ?_, fun x q hq hne => ?_⟩
  · unfold reopen at ha
    split at ha
    · split_ifs at ha
      · exact hσ'.onMenu e z a ha
      · exact hτ.onMenu e z a ha
    · exact hτ.onMenu e z a ha
  · unfold reopen
    split
    · split_ifs
      · exact hσ'.prob x q hq hne
      · exact hτ.prob x q hq hne
    · exact hτ.prob x q hq hne

/-- **closing in two steps is closing at once**: first the group `p`, then the group `p'`, gives
the model that is closed for both.

* `S`, `X`, `K`, `D`, `ι`, `A`, `G`, `σ`: as in `close`
* `p`, `p'`: the two groups; they may overlap

The result is an equality of policies. -/
theorem close_close (G : EventGameForm S X K D) (p p' : ι → Bool)
    (σ : StatePolicy S (X × A.Mems) K) :
    A.close G p' (A.close G p σ) = A.close G (fun i => p i || p' i) σ := by
  funext e z
  simp only [close]
  cases A.runs (S.owner e) with
  | none => rfl
  | some i => cases h : p i <;> cases h' : p' i <;> simp [h, h']

/-- **opening and closing again**: after a group `p` was opened and any policy put at its moves,
closing the group gives the model that is closed for `p` and for all that was closed before.

* `S`, `X`, `K`, `D`, `ι`, `A`, `G`, `σ`: as in `close`
* `p`, `q`: the group that is opened, and the group that was closed
* `σ'`: the policy that was put at the moves of `p`

The result is an equality of policies; for `p` within `q` the right side is the closed model. -/
theorem close_reopen (G : EventGameForm S X K D) (p q : ι → Bool)
    (σ σ' : StatePolicy S (X × A.Mems) K) :
    A.close G p (A.reopen p (A.close G q σ) σ') = A.close G (fun i => p i || q i) σ := by
  funext e z
  simp only [close, reopen]
  cases A.runs (S.owner e) with
  | none => rfl
  | some i => cases h : p i <;> cases h' : q i <;> simp [h, h']

/-! ### The law of the histories of the world -/

/-- the joint memory after a history is, player by player, the memory that its own readings give

* `S`, `X`, `K`, `ι`, `A`: as in `Mems`
* `h`: the history
* `μ₀`: the memories at the start
* `i`: the AI player

The result is an equality of memory states of `i`. -/
theorem memAfter_joint (h : List (Move S X)) : ∀ (μ₀ : A.Mems) (i : ι),
    memAfter A.jointSee A.jointUpd μ₀ h i = memAfter (A.see i) (A.upd i) (μ₀ i) h := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons m h ih => exact fun μ₀ i => ih (A.jointUpd μ₀ (A.jointSee.ofMove m)) i

/-- **the behaviour that the minds give in the world without minds**: after the history `h` a
closed AI player acts by its procedure on the memory that its own readings of `h` give.

* `S`, `X`, `K`, `D`, `ι`, `A`, `G`, `p`: as in `close`
* `σ`: the policy of the other movers, on the states of the world
* `μ₀`: the memories at the start
* `h`: the history

The result is a state policy of the world for every history. -/
def behaviour (G : EventGameForm S X K D) (p : ι → Bool) (σ : StatePolicy S X K) (μ₀ : A.Mems)
    (h : List (Move S X)) : StatePolicy S X K := fun e y =>
  match A.runs (S.owner e) with
  | some i => if p i then
      A.proc i (memAfter (A.see i) (A.upd i) (μ₀ i) h) e (G.info (S.owner e) y) else σ e y
  | none => σ e y

/-- **the law of the closed model**: the histories of the world, read off the model with all minds,
have the law of the world alone under the behaviour that depends on the history.

* `[Semiring K]`: `K` is a semiring
* `S`, `X`, `K`, `D`, `ι`, `A`, `G`, `p`, `σ`, `μ₀`: as in `behaviour`; `[Semiring K]`: the
  arithmetic of the scalars
* `x₀`: the state of the world at the start

The result is an equality of finite laws (not only up to denotation). -/
theorem pathLawFrom_close [Semiring K] (G : EventGameForm S X K D) (p : ι → Bool)
    (σ : StatePolicy S X K) (x₀ : X) (μ₀ : A.Mems) :
    ((A.form G).pathLawFrom (A.close G p fun e z => σ e z.1) (x₀, μ₀)).map (List.map Move.forget)
      = pathLawHist G (A.behaviour G p σ μ₀) (G.rank x₀) [] x₀ := by
  rw [form, pathLawFrom_withMind]
  congr 1
  funext h e y
  unfold close behaviour
  cases A.runs (S.owner e) with
  | none => rfl
  | some i => simp only [memAfter_joint]

/-! ### Seen from one AI player -/

variable [DecidableEq ι] (r : ι)

/-- the family without the AI player `r`

* `[DecidableEq ι]`: equality in `ι` can be decided
* `S`, `X`, `K`, `ι`, `A`: as in `Mems`; `[DecidableEq ι]`: labels can be compared
* `r`: the AI player that is left out

The result is a family over the other labels. -/
def others : Minds S X K {i // i ≠ r} where
  Ω i := A.Ω i
  Mem i := A.Mem i
  runs m := (A.runs m).bind fun i => if h : i ≠ r then some ⟨i, h⟩ else none
  see i := A.see i
  upd i := A.upd i
  proc i := A.proc i

/-- **reality seen from the AI player `r`**: its own mind over a world that contains the minds of
the others.  By definition this is `withMind` for one memory.

* `[DecidableEq ι]`: equality in `ι` can be decided
* `S`, `X`, `K`, `D`, `ι`, `A`, `r`: as in `others`
* `G`: the world

The result is a form whose states are a world with the other minds, and the memory of `r`. -/
def seenBy (G : EventGameForm S X K D) :
    EventGameForm S ((X × (A.others r).Mems) × A.Mem r) K D :=
  withMind ((A.others r).form G) ((A.see r).comap Prod.fst) (A.upd r)

/-- the renaming of the states that takes the memory of `r` out of the family

* `[DecidableEq ι]`: equality in `ι` can be decided
* `S`, `X`, `K`, `ι`, `A`, `r`: as in `others`

The result is an interpretation map that keeps event types and actions. -/
def split : InterpMap S S (X × A.Mems) ((X × (A.others r).Mems) × A.Mem r) :=
  ⟨fun z => ((z.1, fun i => z.2 i), z.2 r), id, id⟩

/-- the renaming loses nothing and misses nothing

* `[DecidableEq ι]`: equality in `ι` can be decided
* `S`, `X`, `K`, `ι`, `A`, `r`: as in `others`

The result is that the map of states is a bijection. -/
theorem split_bijective : Function.Bijective (A.split r).st := by
  constructor
  · intro z z' h
    refine Prod.ext (congrArg (fun y => y.1.1) h) (funext fun i => ?_)
    by_cases hi : i = r
    · subst hi; exact congrArg (fun y => y.2) h
    · exact congrFun (congrArg (fun y => y.1.2) h) ⟨i, hi⟩
  · rintro ⟨⟨x, μ⟩, ν⟩
    refine ⟨(x, fun i => if h : i = r then h ▸ ν else μ ⟨i, h⟩), ?_⟩
    refine Prod.ext (Prod.ext rfl (funext fun i => ?_)) ?_
    · simp [split, i.2]
    · simp [split]

/-- **seen from one AI player the others are a part of the world**: the renaming commutes with the
open dynamics.

* `[DecidableEq ι]`, `[Semiring K]`: equality in `ι` can be decided; `K` is a semiring
* `S`, `X`, `K`, `D`, `ι`, `A`, `r`, `G`: as in `seenBy`; `[Semiring K]`: the arithmetic

The result is `CommutesOpen` for the renaming, the form with all minds and `seenBy`. -/
theorem split_commutesOpen [Semiring K] (G : EventGameForm S X K D) :
    (A.split r).CommutesOpen (A.form G) (A.seenBy r G) where
  pre z := by
    rw [← FinDist.toFinsupp_map]
    simp only [seenBy, form, withMind, EventGameForm.augment, FD.map_map]
    rfl
  land e z a := by
    rw [← FinDist.toFinsupp_map]
    simp only [seenBy, form, withMind, EventGameForm.augment, FD.map_map]
    rfl
  term z := by
    rw [seenBy, form, form, withMind, withMind, withMind, EventGameForm.augment_isTerminal,
      EventGameForm.augment_isTerminal, EventGameForm.augment_isTerminal]
    rfl
  wp _ _ := rfl
  hold _ := rfl

/-- **the closed reality is the model with one mind, closed**: if `r` moves for the mover `m₀` and
for no other, the renaming carries the model in which all AI players are closed to `mindPolicy`:
the procedure of `r` over the world in which the others are closed.

* `[DecidableEq ι]`, `[Semiring K]`: equality in `ι` can be decided; `K` is a semiring
* `hr`: `∀ (m : S.M), A.runs m = some r ↔ m = m₀`
* `S`, `X`, `K`, `D`, `ι`, `A`, `r`, `G`: as in `seenBy`; `[Semiring K]`: the arithmetic
* `m₀`: the mover of `r`, with `hr`
* `σ`: the policy of the movers that are no AI players

The result is `Commutes` for the renaming and the two closed models. -/
theorem split_commutes [Semiring K] (G : EventGameForm S X K D) {m₀ : S.M}
    (hr : ∀ m, A.runs m = some r ↔ m = m₀) (σ : StatePolicy S X K) :
    (A.split r).Commutes (A.form G) (A.close G (fun _ => true) fun e z => σ e z.1) (A.seenBy r G)
      (mindPolicy ((A.others r).form G) m₀ (A.proc r)
        ((A.others r).close G (fun _ => true) fun e z => σ e z.1)) := by
  refine (A.split_commutesOpen r G).commutes fun e z => ?_
  refine Eq.trans (congrArg _ ?_) (Finsupp.mapDomain_id (v := _)).symm
  change mindPolicy _ _ _ _ e _ = _
  unfold mindPolicy close
  by_cases h : S.owner e = m₀
  · rw [ite_eq_left h, (hr _).2 h, h]
    rfl
  · rw [ite_eq_right h]
    simp only [others]
    cases hA : A.runs (S.owner e) with
    | none => rfl
    | some i =>
      have hi : i ≠ r := fun hi => h ((hr _).1 (hA.trans (congrArg some hi)))
      simp only [Option.bind_some, dite_eq_left hi]
      rfl

end Minds
end Mind
end SafeAgents

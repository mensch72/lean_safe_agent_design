import SafeAgents.Mind.CodeInner

/-!
# Models of different make, side by side

In the library all models that codes stand for have the same players, kinds of events and states.
`CodeSpec.Bundled` allows models of different make, for example a coarser one inside a finer one.
This file puts such models side by side: the states, players, kinds of events, actions and states of
knowledge of the new model are pairs of a code and one of the model of this code (`sig`, `form`).  A
play that starts in the part of one code stays there, and its values are those of the model of this
code (`linValue_union`).  The inner values are treated in `Trial/Mind/VersionsUnion.lean`.
-/

namespace SafeAgents

namespace Mind

namespace Union

open EventGameForm

variable {C K D V : Type} [DecidableEq C]

/-- The part of a pair that belongs to a code, if it is a pair for this code.

* `C`: the codes
* `[DecidableEq C]`: codes can be compared
* `T`: the type of the second components for each code
* `c`: the code
* `s`: the pair

The result is `none` for a pair of another code. -/
def part {T : C → Type} (c : C) (s : (c : C) × T c) : Option (T c) :=
  if h : s.1 = c then some (h ▸ s.2) else none

/-- A pair for the code has its second component as its part.

* `C`: the codes
* `[DecidableEq C]`: codes can be compared
* `T`: the type of the second components for each code
* `c`: the code
* `t`: the second component

The result is the equation. -/
theorem part_mk {T : C → Type} (c : C) (t : T c) : part c ⟨c, t⟩ = some t := dite_eq_left rfl

/-- Only a pair for the code has a part.

* `C`: the codes
* `[DecidableEq C]`: codes can be compared
* `T`: the type of the second components for each code
* `c`: the code
* `s`: the pair
* `t`: the part
* `h`: the hypothesis that it is the part

The result is that the pair consists of the code and the part. -/
theorem eq_of_part {T : C → Type} {c : C} {s : (c : C) × T c} {t : T c} (h : part c s = some t) :
    s = ⟨c, t⟩ := by
  obtain ⟨c', t'⟩ := s
  unfold part at h
  split_ifs at h with hc
  obtain rfl : c' = c := hc
  exact congrArg _ (Option.some.inj h)

variable (cs : CodeSpec.Bundled C K D)

/-- The states of all models, side by side.

* `C`, `K`, `D`: the codes, the scalars and the laws of waiting times
* `cs`: the models of the codes

The result is the type of pairs of a code and a state of its model. -/
abbrev State : Type := (c : C) × (cs.mean c).X

/-- The players, kinds of events and actions of all models, side by side.  Somebody may be asked
about a state of a model that they are not in; then they know nothing (`none`).

* `C`, `K`, `D`: the codes, the scalars and the laws of waiting times
* `[DecidableEq C]`: codes can be compared
* `cs`: the models of the codes

The result is a signature. -/
def sig : GameSig where
  M := (c : C) × (cs.mean c).S.M
  E := (c : C) × (cs.mean c).S.E
  B := Option ((c : C) × (cs.mean c).S.B)
  A := (c : C) × (cs.mean c).S.A
  kind i := (cs.mean i.1).S.kind i.2
  owner e := ⟨e.1, (cs.mean e.1).S.owner e.2⟩
  menu e b := ((b.bind (part e.1)).map fun b =>
    ((cs.mean e.1).S.menu e.2 b).map (Sigma.mk e.1)).getD []

/-- A move of the model of a code as a move of the union.

* `C`, `K`, `D`: the codes, the scalars and the laws of waiting times
* `[DecidableEq C]`: codes can be compared
* `cs`: the models of the codes
* `c`: the code
* `m`: the move

The result is the move with the code at each component. -/
def tag (c : C) (m : Move (cs.mean c).S (cs.mean c).X) : Move (sig cs) (State cs) :=
  ⟨⟨c, m.src⟩, (⟨c, m.e⟩ : (c : C) × (cs.mean c).S.E), ⟨c, m.y⟩,
    (⟨c, m.a⟩ : (c : C) × (cs.mean c).S.A), ⟨c, m.dst⟩⟩

/-- What a function on the moves of each model says about a move of the union.

* `C`, `K`, `D`: the codes, the scalars and the laws of waiting times
* `[DecidableEq C]`: codes can be compared
* `cs`, `β`: the models of the codes and the values of the function
* `f`: the function for each code
* `m`: the move of the union

The result is `none` if the components belong to different codes. -/
def onOwn {β : Type} (f : (c : C) → Move (cs.mean c).S (cs.mean c).X → β)
    (m : Move (sig cs) (State cs)) : Option β :=
  let e : (c : C) × (cs.mean c).S.E := m.e
  (part e.1 m.src).bind fun x => (part e.1 m.y).bind fun y =>
    (part e.1 (show (c : C) × (cs.mean c).S.A from m.a)).bind fun a =>
      (part e.1 m.dst).map fun x' => f e.1 ⟨x, e.2, y, a, x'⟩

/-- On a move of one model the function is the one of this model.

* `C`, `K`, `D`: the codes, the scalars and the laws of waiting times
* `[DecidableEq C]`: codes can be compared
* `cs`, `β`: the models of the codes and the values of the function
* `f`: the function for each code
* `c`: the code
* `m`: the move

The result is the equation. -/
theorem onOwn_tag {β : Type} (f : (c : C) → Move (cs.mean c).S (cs.mean c).X → β) (c : C)
    (m : Move (cs.mean c).S (cs.mean c).X) : onOwn cs f (tag cs c m) = some (f c m) := by
  simp only [onOwn, tag, part_mk, Option.bind_some, Option.map_some]

/-- **All models side by side as one model.**

* `C`, `K`, `D`: the codes, the scalars and the laws of waiting times
* `[DecidableEq C]`: codes can be compared
* `[NoWait D]`: the law of no wait, for moves with components of different codes
* `cs`: the models of the codes

The result is one form; the first component of the state says which model is played. -/
def form [NoWait D] : EventGameForm (sig cs) (State cs) K D where
  info i x := (part i.1 x).map fun x => ⟨i.1, (cs.mean i.1).G.info i.2 x⟩
  pre x := ((cs.mean x.1).G.pre x.2).map fun q => (⟨x.1, q.1⟩, ⟨x.1, q.2⟩)
  land e y a := ((part e.1 y).bind fun y => (part e.1 a).map fun a =>
    ((cs.mean e.1).G.land e.2 y a).map (Sigma.mk e.1)).getD FinDist.zero
  hold m := (onOwn cs (fun c => (cs.mean c).G.hold) m).getD NoWait.noWait
  wp e y := ((part e.1 y).map ((cs.mean e.1).G.wp e.2)).getD false
  rank x := (cs.mean x.1).G.rank x.2

variable (M : (c : C) → InnerMetric (cs.mean c).S (cs.mean c).X K V)

/-- The metrics of all models as one.

* `C`, `K`, `D`, `V`: the codes, the scalars, the laws of waiting times and the values
* `[DecidableEq C]`: codes can be compared
* `cs`: the models of the codes
* `[Zero K]`: the weight 0
* `[Zero V]`: the value 0
* `M`: the metric of each model

The result reads each move and state by the metric of its model. -/
def metric [Zero K] [Zero V] : InnerMetric (sig cs) (State cs) K V where
  w m := (onOwn cs (fun c => (M c).w) m).getD 0
  σ e y := ((part e.1 y).map fun y => ((M e.1).σ e.2 y).map (Sigma.mk e.1)).getD FinDist.zero
  cm m v := (onOwn cs (fun c m => (M c).cm m v) m).getD 0
  κ m := (onOwn cs (fun c => (M c).κ) m).getD 0
  cont x := (M x.1).cont x.2

/-- **One step of a play in the union is a step in the model of the code.**

* `C`, `K`, `D`, `V`: the codes, the scalars, the laws of waiting times and the values
* `[DecidableEq C]`: codes can be compared
* `cs`: the models of the codes
* `[Semiring K]`: the arithmetic of the scalars
* `[NoWait D]`: the law of no wait, for moves with components of different codes
* `[Zero V]`: the value 0
* `M`: the metric of each model
* `c`: the code
* `x`: the state

The result is the equality of the laws of the moves. -/
theorem moveLaw_union [Semiring K] [NoWait D] [Zero V] (c : C) (x : (cs.mean c).X) :
    (form cs).moveLaw (metric cs M).σ ⟨c, x⟩
      = ((cs.mean c).G.moveLaw (M c).σ x).map (tag cs c) := by
  simp only [EventGameForm.moveLaw]
  rw [show (form cs).pre ⟨c, x⟩ = ((cs.mean c).G.pre x).map fun q => (⟨c, q.1⟩, ⟨c, q.2⟩) from rfl,
    FD.bind_map, FD.map_bind]
  refine congrArg _ (funext fun q => ?_)
  simp only [Function.comp, metric, part_mk, Option.map_some, Option.getD_some]
  refine (FD.bind_map ..).trans (Eq.trans (congrArg _ (funext fun a => ?_)) (FD.map_bind ..).symm)
  simp only [Function.comp, form, part_mk, Option.map_some, Option.bind_some, Option.getD_some]
  refine (FD.map_map ..).trans ?_
  rw [FD.map_map]
  rfl

/-- The mean over one step of a play in the union.

* `C`, `K`, `D`, `V`: the codes, the scalars, the laws of waiting times and the values
* `[DecidableEq C]`: codes can be compared
* `cs`: the models of the codes
* `[Semiring K]`: the arithmetic of the scalars
* `[NoWait D]`: the law of no wait, for moves with components of different codes
* `[Zero V]`: the value 0
* `W`: the type of what is counted
* `[AddCommMonoid W]`: what is counted can be added
* `[Module K W]`: and multiplied by scalars
* `M`: the metric of each model
* `c`: the code
* `x`: the state
* `F`: what is counted

The result is the mean in the model of the code. -/
theorem expect_moveLaw [Semiring K] [NoWait D] [Zero V] {W : Type} [AddCommMonoid W]
    [Module K W] (c : C) (x : (cs.mean c).X) (F : Move (sig cs) (State cs) → W) :
    ((form cs).moveLaw (metric cs M).σ ⟨c, x⟩).expect F
      = ((cs.mean c).G.moveLaw (M c).σ x).expect fun m => F (tag cs c m) := by
  rw [moveLaw_union, FinDist.expect_map]

/-- A move of the union is a move of one of the models.

* `C`, `K`, `D`: the codes, the scalars and the laws of waiting times
* `[DecidableEq C]`: codes can be compared
* `cs`: the models of the codes
* `[Zero K]`: the weight 0
* `[NoWait D]`: the law of no wait, for moves with components of different codes
* `m`: the move
* `hm`: the hypothesis that it is one

The result is the code and the move of its model. -/
theorem exists_of_isMove [Zero K] [NoWait D] {m : Move (sig cs) (State cs)}
    (hm : (form cs).IsMove m) : ∃ c m', (cs.mean c).G.IsMove m' ∧ m = tag cs c m' := by
  obtain ⟨⟨c, x⟩, e, y, a, z⟩ := m
  obtain ⟨h1, h2, h3⟩ := hm
  change ((form cs).pre ⟨c, x⟩).Charges (e, y) at h1
  change a ∈ (form cs).menuAt e y at h2
  change ((form cs).land e y a).Charges z at h3
  obtain ⟨q, hq, hq'⟩ := FinDist.charges_map_iff.1 h1
  obtain ⟨rfl, h4⟩ := Prod.mk.inj hq'
  obtain rfl : (⟨c, q.2⟩ : State cs) = y := h4
  simp only [EventGameForm.menuAt, EventGameForm.infoAt, form, sig, part_mk, Option.map_some,
    Option.bind_some, Option.getD_some] at h2
  obtain ⟨a', ha', rfl⟩ := List.mem_map.1 h2
  simp only [form, part_mk, Option.map_some, Option.bind_some, Option.getD_some] at h3
  obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 h3
  exact ⟨c, ⟨x, q.1, q.2, a', x'⟩, ⟨hq, ha', hx'⟩, rfl⟩

/-- Every move of the union lowers the rank if this holds in each model.

* `C`, `K`, `D`: the codes, the scalars and the laws of waiting times
* `[DecidableEq C]`: codes can be compared
* `cs`: the models of the codes
* `[Zero K]`: the weight 0
* `[NoWait D]`: the law of no wait, for moves with components of different codes
* `hG`: the hypothesis for each model

The result is the rank law of the union. -/
theorem form_rankLaw [Zero K] [NoWait D] (hG : ∀ c, (cs.mean c).G.RankLaw) :
    (form cs).RankLaw := fun m hm => by
  obtain ⟨c, m', hm', rfl⟩ := exists_of_isMove cs hm
  exact hG c m' hm'

/-- The policies do what is on offer in the union if they do so in each model.

* `C`, `K`, `D`, `V`: the codes, the scalars, the laws of waiting times and the values
* `[DecidableEq C]`: codes can be compared
* `cs`: the models of the codes
* `[Zero K]`: the weight 0
* `[Zero V]`: the value 0
* `[NoWait D]`: the law of no wait, for moves with components of different codes
* `M`: the metric of each model
* `hσ`: the hypothesis for each model

The result is this fact. -/
theorem metric_onMenu [Zero K] [Zero V] [NoWait D] (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c).G) :
    (metric cs M).σ.OnMenu (form cs) := by
  rintro ⟨c, e⟩ y a ha
  change FinDist.Charges (((part c y).map fun y => ((M c).σ e y).map (Sigma.mk c)).getD
    FinDist.zero) a at ha
  cases hy : part c y with
  | none => rw [hy] at ha; obtain ⟨r, hr, -⟩ := ha; cases hr
  | some y' =>
    rw [hy, Option.map_some, Option.getD_some] at ha
    obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
    obtain rfl := eq_of_part hy
    simp only [EventGameForm.menuAt, EventGameForm.infoAt, form, sig, part_mk, Option.map_some,
      Option.bind_some, Option.getD_some]
    exact List.mem_map.2 ⟨a', hσ c e y' a' ha', rfl⟩

section Values

variable [Semiring K] [NoWait D] [AddCommMonoid V] [Module K V]

/-- **The values of the union are the values of the models.**

* `C`, `K`, `D`, `V`: the codes, the scalars, the laws of waiting times and the values
* `[DecidableEq C]`: codes can be compared
* `cs`: the models of the codes
* `[Semiring K]`: the arithmetic of the scalars
* `[NoWait D]`: the law of no wait, for moves with components of different codes
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `M`: the metric of each model
* `hG`: the hypothesis that every move lowers the rank, in each model
* `hσ`: the hypothesis that the policies do what is on offer
* `cm`: what a move of the union brings
* `cm'`: what a move of the model of a code brings
* `c`: the code
* `h`: the hypothesis that both agree on the moves of this model
* `x`: the state

The result is the equality of the values. -/
theorem linValue_union (hG : ∀ c, (cs.mean c).G.RankLaw)
    (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c).G) (cm : Move (sig cs) (State cs) → V) (c : C)
    (cm' : Move (cs.mean c).S (cs.mean c).X → V) (h : ∀ m, cm (tag cs c m) = cm' m)
    (x : (cs.mean c).X) :
    (form cs).linValue (metric cs M).w (metric cs M).σ cm (metric cs M).κ (metric cs M).cont ⟨c, x⟩
      = (cs.mean c).G.linValue (M c).w (M c).σ cm' (M c).κ (M c).cont x := by
  have hw : ∀ c m, (metric cs M).w (tag cs c m) = (M c).w m := fun c m => by
    simp only [metric, onOwn_tag, Option.getD_some]
  have hκ : ∀ c m, (metric cs M).κ (tag cs c m) = (M c).κ m := fun c m => by
    simp only [metric, onOwn_tag, Option.getD_some]
  have hp : ∀ c x, Meas.map (Sigma.mk c) (((cs.mean c).G.linKernel (M c).σ
      fun m => (M c).w m * (M c).κ m).toKern x)
        = ((form cs).linKernel (metric cs M).σ
          fun m => (metric cs M).w m * (metric cs M).κ m).toKern ⟨c, x⟩ := fun c x => by
    refine (FinDist.toFinsupp_map _ _).symm.trans ?_
    simp only [FinKernel.toKern, EventGameForm.linKernel, FinDist.toFinsupp, FinDist.expect_map,
      FinDist.expect_reweight, expect_moveLaw, hw, hκ]
    rfl
  have hk := fun c => ((cs.mean c).G.linKernel_rankDecreasing (hG c) (M c).σ (hσ c)
    fun m => (M c).w m * (M c).κ m).toKern
  have hk' := ((form cs).linKernel_rankDecreasing (form_rankLaw cs hG) (metric cs M).σ
    (metric_onMenu cs M hσ) fun m => (metric cs M).w m * (metric cs M).κ m).toKern
  have hc : (cs.mean c).G.linConst (M c).σ (fun m => (M c).w m • cm' m) (M c).cont
      = (form cs).linConst (metric cs M).σ (fun m => (metric cs M).w m • cm m) (metric cs M).cont
        ∘ Sigma.mk c := funext fun x => by
    have ht : (form cs).isTerminal ⟨c, x⟩ = (cs.mean c).G.isTerminal x := by
      simp [EventGameForm.isTerminal, form, FinDist.map]
    simp only [Function.comp, EventGameForm.linConst, ht, expect_moveLaw, hw, h]
    rfl
  unfold EventGameForm.linValue
  rw [hc]
  exact (congrFun (linSolve_lump (Sigma.mk c) (hk c) hk' _ (hp c)) x).symm

end Values

end Union

end Mind

end SafeAgents

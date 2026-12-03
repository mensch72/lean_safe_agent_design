import Responsibility.Axioms.Paradigmatic
import Responsibility.Results.Lemmas

/-!
# The logic of the axioms

Implications between axioms that the paper's appendix states without proof.

* (NWT) + (FIU) ⇒ (NUT) and (NFT) + (FIU) ⇒ (NUD): the two decision positions of the
  paradigmatic trees carry the same label, so (FIU) identifies their forward values.
* (BIL) + (IAT) + (UFR) ⇒ (CFR): the load-and-shoot tree is the result of pulling the
  ambiguity node "loaded or not" before the decision node "shoot or not" (the decision part
  of (IAT)); in the tree before the pull, the outcomes "shot with an unloaded gun" and "shot
  with a loaded gun" lie below the same decision and differ only in luck, so (BIL)
  identifies their backward values.  The formal derivation also uses (OCon) and (Relabel),
  which encode the paper's "with `T` and `ε` as depicted" convention: `IATdec` needs the two
  "did not shoot" outcomes to be literally equal and the decision node to carry the fresh
  label `none` of an extended signature.

Converses and variants (found by the LP search of `prototype/lp_synth.py`):
* (NUT) + (FIU) ⇒ (NWT), (NUD) + (FIU) ⇒ (NFT), (BIL) + (IAT) + (CFR) ⇒ (UFR);
* (IAT) alone identifies the two decision positions of the load-and-shoot tree (both copies
  of the decision node map back to the same node), so (NUT) + (IAT) ⇒ (NWT) and
  (NWT) + (IAT) ⇒ (NUT) without (FIU).

Not derivable as stated in the paper:
* (AMF) + (Norm) ⇒ (NWT), (NFT) can only give the lower bound `R_f ≥ 1`, since the formal
  (AMF) is an inequality and no axiom bounds responsibility from above;
* the (FCS)-based equivalences (NWT) ⇔ (NFT) and (NUT) ⇔ (NUD) also need (IOAci) (to turn the
  other agent's root decision of the rock-throwing tree into the ambiguity node of the
  load-and-shoot tree, whose event is then the complement) and the dropping of the unused
  label of the other agent from the signature, which the bijective (Relabel) does not allow.
-/

namespace Responsibility

variable {S : Sig} {O : Type} {K : Type}

/-! ### Casting positions along equalities of trees with equal children -/

/-- a cast along an equality of ambiguity nodes with pointwise equal children pushes into
the children -/
theorem Path.cast_cons_amb {ι : Ix} {c c' : ι.T → GTree S O K} (hc : ∀ i, c i = c' i)
    (h : GTree.ambiguity ι c = GTree.ambiguity ι c') (i : ι.T) (q : Path (c i)) :
    (Path.cons (t := .ambiguity ι c) (.amb i) q).cast h = Path.cons (.amb i) (q.cast (hc i)) := by
  have h' := funext hc
  subst h'
  rfl

/-- a cast along an equality of decision nodes with pointwise equal children pushes into
the children -/
theorem Path.cast_cons_dec {y : S.Y} {c c' : S.Act y → GTree S O K} (hc : ∀ a, c a = c' a)
    (h : GTree.decision y c = GTree.decision y c') (a : S.Act y) (q : Path (c a)) :
    (Path.cons (t := .decision y c) (.dec a) q).cast h = Path.cons (.dec a) (q.cast (hc a)) := by
  have h' := funext hc
  subst h'
  rfl

theorem Path.cast_here {t t' : GTree S O K} (h : t = t') : (Path.here : Path t).cast h = Path.here := by
  subst h
  rfl

/-- a position in an outcome node is the node itself -/
theorem Path.eq_here_of_outcome {o : O} (q : Path (.outcome o : GTree S O K)) : q = .here := by
  cases q with
  | here => rfl
  | cons s _ => cases s

theorem Path.eq_here_of_eq_outcome {t : GTree S O K} {o : O} (ht : t = .outcome o) (q : Path t) :
    q = .here := by
  subst ht
  exact Path.eq_here_of_outcome q

/-- an outcome position below a decision node all of whose successors are outcomes is a
single step -/
theorem Path.decision_outcome_cases {y : S.Y} {c : S.Act y → GTree S O K} (q : Path (.decision y c))
    (hq : q.subtree.isOutcome = true) (hc : ∀ a, ∃ o, c a = .outcome o) :
    ∃ a, q = .cons (.dec a) .here := by
  cases q with
  | here => simp [Path.subtree, GTree.isOutcome] at hq
  | cons s q' =>
    cases s with
    | dec a =>
      obtain ⟨o, ho⟩ := hc a
      exact ⟨a, by rw [Path.eq_here_of_eq_outcome ho q']; rfl⟩

/-- the paradigmatic trees are well formed over every ordered field: they have no chance
nodes, so `wfB` only checks the information sets -/
theorem Examples.Shoot.wfK [Field K] [LinearOrder K] : (Examples.Shoot.TK (K := K)).WF := rfl
theorem Examples.Throw.wfK [Field K] [LinearOrder K] : (Examples.Throw.TK (K := K)).WF := rfl

namespace RF

open Examples

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

/-- responsibility values are transported along equalities of trees -/
theorem Rb_cast {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) {I : Type}
    [DecidableEq I] (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε]
    (G : Group I) {T T' : GTree S O K} (h : T = T') (q : Path T) :
    R.Rb S ag T ε G q = R.Rb S ag T' ε G (q.cast h) := by
  subst h
  rfl

theorem Rf_cast {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) {I : Type}
    [DecidableEq I] (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε]
    (G : Group I) {T T' : GTree S O K} (h : T = T') (q : Path T) :
    R.Rf S ag T ε G q = R.Rf S ag T' ε G (q.cast h) := by
  subst h
  rfl

/-! ### (FIU) transfers the paradigmatic forward values across an information set -/

/-- (NWT) + (FIU) ⇒ (NUT): `v1 ∼ v2` in the load-and-shoot tree -/
theorem NUT_of_NWT_FIU (h1 : R.NWT) (h2 : R.FIU) : R.NUT :=
  (h2 Shoot.Sg Shoot.ag Shoot.TK Shoot.wfK Shoot.ε () 0 Shoot.v1K Shoot.v2K rfl rfl rfl).trans h1

/-- (NFT) + (FIU) ⇒ (NUD): `v1 ∼ v2` in the rock-throwing tree -/
theorem NUD_of_NFT_FIU (h1 : R.NFT) (h2 : R.FIU) : R.NUD :=
  (h2 Throw.Sg Throw.ag Throw.TK Throw.wfK Throw.ε 1 1 Throw.v2K Throw.v1K rfl rfl rfl).trans h1

/-- (NUT) + (FIU) ⇒ (NWT) -/
theorem NWT_of_NUT_FIU (h1 : R.NUT) (h2 : R.FIU) : R.NWT :=
  (h2 Shoot.Sg Shoot.ag Shoot.TK Shoot.wfK Shoot.ε () 0 Shoot.v2K Shoot.v1K rfl rfl rfl).trans h1

/-- (NUD) + (FIU) ⇒ (NFT) -/
theorem NFT_of_NUD_FIU (h1 : R.NUD) (h2 : R.FIU) : R.NFT :=
  (h2 Throw.Sg Throw.ag Throw.TK Throw.wfK Throw.ε 1 1 Throw.v1K Throw.v2K rfl rfl rfl).trans h1

/-! ### (BIL) + (IAT) + (UFR) ⇒ (CFR) -/

namespace ShootIAT

/-- the empty signature -/
def S₀ : Sig := { Y := Fin 0, ys := [], mem_ys := fun y => y.elim0, act := fun y => y.elim0 }

/-- the signature with the single label `none`, whose action set is `Option (Fin 1)` as
`Responsibility.IATdec` expects; `none` = shoot, `some 0` = pass -/
abbrev S' : Sig := S₀.addLabel (.opt (.fin 0))

/-- "shoot" (`1`) becomes the action `none` -/
def eqv : Fin 2 ≃ Option (Fin 1) where
  toFun := ![some 0, none]
  invFun b := b.elim 1 fun _ => 0
  left_inv := by intro a; fin_cases a <;> rfl
  right_inv := by
    intro b
    cases b with
    | none => rfl
    | some j => fin_cases j; rfl

/-- the signature morphism from the load-and-shoot signature -/
def φ : SigHom Shoot.Sg S' := ⟨fun _ => none, fun _ => eqv⟩

theorem φ_bij : Function.Bijective φ.f :=
  ⟨fun a b _ => Subsingleton.elim a b,
    fun y => ⟨0, by cases y with | none => rfl | some x => exact x.elim0⟩⟩

/-- the agent assignment on the new signature -/
def ag' : S'.Y → Unit := fun _ => ()

/-- outcomes are collapsed to their membership in the event -/
def g (o : Fin 7) : Bool := decide (o = 6)

/-- the collapsed event -/
def ε' (b : Bool) : Prop := b = true
instance : DecidablePred ε' := fun b => inferInstanceAs (Decidable (b = true))

theorem hg : ∀ o, ε' (g o) ↔ Shoot.ε o := fun _ => ⟨of_decide_eq_true, decide_eq_true⟩

/-- the children of the load-and-shoot tree after collapsing and relabelling -/
def cK {K : Type} : Fin 2 → GTree S' Bool K := fun i =>
  ((![.decision 0 ![.outcome 3, .outcome 4], .decision 0 ![.outcome 5, .outcome 6]] i :
    GTree Shoot.Sg (Fin 7) K).mapO g).relabel φ
abbrev c : Fin 2 → GTree S' Bool ℚ := cK

/-- the outcome of shooting in the two scenarios -/
def innerK {K : Type} : Fin 2 → GTree S' Bool K := ![.outcome false, .outcome true]
abbrev inner : Fin 2 → GTree S' Bool ℚ := innerK
/-- the outcome of passing -/
def otherK {K : Type} : Fin 1 → GTree S' Bool K := fun _ => .outcome false
abbrev other : Fin 1 → GTree S' Bool ℚ := otherK

/-- the copies of the decision node produced by the pull -/
def c'K {K : Type} : Fin 2 → GTree S' Bool K := fun k =>
  .decision none fun a => Option.elim a (innerK k) otherK
abbrev c' : Fin 2 → GTree S' Bool ℚ := c'K

/-- the tree in which the decision comes before the ambiguity -/
def UK {K : Type} : GTree S' Bool K :=
  .decision none fun a => Option.elim a (.ambiguity (.fin 1) innerK) otherK
abbrev U : GTree S' Bool ℚ := UK
/-- the tree after pulling the ambiguity before the decision: the load-and-shoot tree -/
def U'K {K : Type} : GTree S' Bool K := .ambiguity (.fin 1) c'K
abbrev U' : GTree S' Bool ℚ := U'K

/-- the pull, as a derivation -/
def hUK {K : Type} : Ctx (SigHom.id S') (Responsibility.IATdec (K := K) (.fin 0) (.fin 1)) UK U'K :=
  Ctx.here (IATdec.pull (S := S₀) (O := Bool) (ι := .fin 0) (κ := .fin 1) innerK otherK)
abbrev hU : Ctx (SigHom.id S') (Responsibility.IATdec (.fin 0) (.fin 1)) U U' := hUK

theorem wfX : (Shoot.T.mapO g).WF := by decide +kernel
theorem wfU : U.WF := by decide +kernel
theorem wfU' : U'.WF := by decide +kernel
theorem countU : U.countLabel none = 1 := by decide +kernel

theorem wfXK : ((Shoot.TK (K := K)).mapO g).WF := rfl
theorem wfUK : (UK (K := K)).WF := rfl
theorem wfU'K : (U'K (K := K)).WF := rfl
theorem countUK : (UK (K := K)).countLabel none = 1 := rfl

/-- the children agree pointwise -/
theorem hcK {K : Type} : ∀ i : Fin 2, cK (K := K) i = c'K i := by
  intro i
  fin_cases i <;>
    (show GTree.decision (S := S') (O := Bool) none _ = GTree.decision (S := S') (O := Bool) none _
     refine congrArg _ (funext fun a => ?_)
     cases a with
     | none => rfl
     | some j => fin_cases j; rfl)
theorem hc : ∀ i : Fin 2, c i = c' i := hcK

/-- the collapsed, relabelled load-and-shoot tree is the pulled tree -/
theorem hXK {K : Type} : ((Shoot.TK (K := K)).mapO g).relabel φ = U'K :=
  congrArg (GTree.ambiguity (.fin 1)) (funext hcK)
theorem hX : (Shoot.TK.mapO g).relabel φ = U' := hXK

/-- casting the outcome position "not loaded, shot" -/
theorem cast4K {K : Type} :
    (Path.cons (t := ((Shoot.TK (K := K)).mapO g).relabel φ) (.amb 0) (.cons (.dec none) .here)).cast hXK
    = (Path.cons (t := U'K (K := K)) (.amb 0) (.cons (.dec none) .here)) :=
  (Path.cast_cons_amb (hcK (K := K)) (hXK (K := K)) 0 _).trans <| congrArg (Path.cons (.amb 0)) <|
    Path.cast_cons_dec (fun a => by cases a with | none => rfl | some j => fin_cases j; rfl)
      (hcK (K := K) 0) none .here
theorem cast4 : (Path.cons (t := (Shoot.T.mapO g).relabel φ) (.amb 0) (.cons (.dec none) .here)).cast hX
    = (Path.cons (t := U') (.amb 0) (.cons (.dec none) .here)) := cast4K

/-- casting the outcome position "loaded, shot" -/
theorem cast6K {K : Type} :
    (Path.cons (t := ((Shoot.TK (K := K)).mapO g).relabel φ) (.amb 1) (.cons (.dec none) .here)).cast hXK
    = (Path.cons (t := U'K (K := K)) (.amb 1) (.cons (.dec none) .here)) :=
  (Path.cast_cons_amb (hcK (K := K)) (hXK (K := K)) 1 _).trans <| congrArg (Path.cons (.amb 1)) <|
    Path.cast_cons_dec (fun a => by cases a with | none => rfl | some j => fin_cases j; rfl)
      (hcK (K := K) 1) none .here
theorem cast6 : (Path.cons (t := (Shoot.T.mapO g).relabel φ) (.amb 1) (.cons (.dec none) .here)).cast hX
    = (Path.cons (t := U') (.amb 1) (.cons (.dec none) .here)) := cast6K

/-- casting the decision positions -/
theorem cast1K {K : Type} : (Path.cons (t := ((Shoot.TK (K := K)).mapO g).relabel φ) (.amb 0) .here).cast hXK
    = (Path.cons (t := U'K (K := K)) (.amb 0) .here) :=
  (Path.cast_cons_amb (hcK (K := K)) (hXK (K := K)) 0 _).trans <| congrArg (Path.cons (.amb 0)) (Path.cast_here (hcK (K := K) 0))
theorem cast1 : (Path.cons (t := (Shoot.TK.mapO g).relabel φ) (.amb 0) .here).cast hX
    = (Path.cons (t := U') (.amb 0) .here) := cast1K

theorem cast2K {K : Type} : (Path.cons (t := ((Shoot.TK (K := K)).mapO g).relabel φ) (.amb 1) .here).cast hXK
    = (Path.cons (t := U'K (K := K)) (.amb 1) .here) :=
  (Path.cast_cons_amb (hcK (K := K)) (hXK (K := K)) 1 _).trans <| congrArg (Path.cons (.amb 1)) (Path.cast_here (hcK (K := K) 1))
theorem cast2 : (Path.cons (t := (Shoot.TK.mapO g).relabel φ) (.amb 1) .here).cast hX
    = (Path.cons (t := U') (.amb 1) .here) := cast2K

/-- forward values at decision positions of the load-and-shoot tree equal the values at the
corresponding positions of `U`, for any responsibility function satisfying (OCon), (Relabel)
and the decision part of (IAT) -/
theorem toUf (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (v : Path (Shoot.TK (K := K)))
    (q : Path ((Shoot.TK (K := K)).mapO g)) (q' : Path (((Shoot.TK (K := K)).mapO g).relabel φ))
    (q'' : Path (U'K (K := K))) (u : Path (UK (K := K)))
    (h1 : q.mapOBack g = v) (h2 : q'.relabelBack φ = q) (h3 : q'.cast hXK = q'')
    (h4 : q''.subtree.isDecision = true) (h5 : hUK.back IATdec.bk q'' = u) :
    R.Rf Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G v = R.Rf S' ag' UK ε' Shoot.G u := by
  subst h1 h2 h3 h5
  rw [← (hO Shoot.Sg Shoot.ag Shoot.TK Shoot.wfK Shoot.ε ε' g hg Shoot.G _).2,
    ← (hRel Shoot.Sg S' φ φ_bij Shoot.ag ag' (fun _ => rfl) ((Shoot.TK (K := K)).mapO g) wfXK ε' Shoot.G _).2,
    R.Rf_cast ag' ε' Shoot.G hXK]
  exact (hI S₀ (.fin 0) (.fin 1) ag' wfUK wfU'K hUK ε' Shoot.G countUK _).2 h4

/-- backward values at outcomes of the load-and-shoot tree equal the values at the
corresponding outcomes of `U`, for any responsibility function satisfying (OCon), (Relabel)
and the decision part of (IAT) -/
theorem toU (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (v : Path (Shoot.TK (K := K)))
    (q : Path ((Shoot.TK (K := K)).mapO g)) (q' : Path (((Shoot.TK (K := K)).mapO g).relabel φ))
    (q'' : Path (U'K (K := K))) (u : Path (UK (K := K)))
    (h1 : q.mapOBack g = v) (h2 : q'.relabelBack φ = q) (h3 : q'.cast hXK = q'')
    (h4 : q''.subtree.isOutcome = true) (h5 : hUK.back IATdec.bk q'' = u) :
    R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G v = R.Rb S' ag' UK ε' Shoot.G u := by
  subst h1 h2 h3 h5
  rw [← (hO Shoot.Sg Shoot.ag Shoot.TK Shoot.wfK Shoot.ε ε' g hg Shoot.G _).1,
    ← (hRel Shoot.Sg S' φ φ_bij Shoot.ag ag' (fun _ => rfl) ((Shoot.TK (K := K)).mapO g) wfXK ε' Shoot.G _).1,
    R.Rb_cast ag' ε' Shoot.G hXK]
  exact (hI S₀ (.fin 0) (.fin 1) ag' wfUK wfU'K hUK ε' Shoot.G countUK _).1 h4

end ShootIAT

open ShootIAT in
/-- (BIL) + (IAT) + (UFR) ⇒ (CFR); (OCon) and (Relabel) supply the presentation of the
load-and-shoot tree on which the formal `IATdec` acts -/
theorem CFR_of_BIL_IAT_UFR (hO : R.OCon) (hRel : R.Relabel) (hB : R.BIL) (hI : R.IATdec)
    (hU : R.UFR) : R.CFR := by
  have e4 := toU R hO hRel hI Shoot.v4K (.cons (.amb 0) (.cons (.dec 1) .here))
    (.cons (.amb 0) (.cons (.dec none) .here)) (.cons (.amb 0) (.cons (.dec none) .here))
    (.cons (.dec none) (.cons (.amb 0) .here)) rfl rfl cast4K rfl rfl
  have e6 := toU R hO hRel hI Shoot.v6K (.cons (.amb 1) (.cons (.dec 1) .here))
    (.cons (.amb 1) (.cons (.dec none) .here)) (.cons (.amb 1) (.cons (.dec none) .here))
    (.cons (.dec none) (.cons (.amb 1) .here)) rfl rfl cast6K rfl rfl
  have e46 := hB S' ag' UK wfUK ε' Shoot.G (.cons (.dec none) (.cons (.amb 0) .here))
    (.cons (.dec none) (.cons (.amb 1) .here)) rfl rfl rfl
  exact e4.trans (e46.trans (e6.symm.trans hU))

open ShootIAT in
/-- (BIL) + (IAT) + (CFR) ⇒ (UFR), the converse -/
theorem UFR_of_BIL_IAT_CFR (hO : R.OCon) (hRel : R.Relabel) (hB : R.BIL) (hI : R.IATdec)
    (hC : R.CFR) : R.UFR := by
  have e4 := toU R hO hRel hI Shoot.v4K (.cons (.amb 0) (.cons (.dec 1) .here))
    (.cons (.amb 0) (.cons (.dec none) .here)) (.cons (.amb 0) (.cons (.dec none) .here))
    (.cons (.dec none) (.cons (.amb 0) .here)) rfl rfl cast4K rfl rfl
  have e6 := toU R hO hRel hI Shoot.v6K (.cons (.amb 1) (.cons (.dec 1) .here))
    (.cons (.amb 1) (.cons (.dec none) .here)) (.cons (.amb 1) (.cons (.dec none) .here))
    (.cons (.dec none) (.cons (.amb 1) .here)) rfl rfl cast6K rfl rfl
  have e46 := hB S' ag' UK wfUK ε' Shoot.G (.cons (.dec none) (.cons (.amb 0) .here))
    (.cons (.dec none) (.cons (.amb 1) .here)) rfl rfl rfl
  exact e6.trans (e46.symm.trans (e4.symm.trans hC))

/-! ### (IAT) identifies the two decision positions of the load-and-shoot tree -/

open ShootIAT in
/-- both copies of the decision node produced by the pull map back to the same node, so the
decision part of (IAT) alone gives `R_f(v1) = R_f(v2)` (which (FIU) would also give) -/
theorem shoot_Rf_eq_of_IAT (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) :
    R.Rf Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v1K =
      R.Rf Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v2K := by
  have e1 := toUf R hO hRel hI Shoot.v1K (.cons (.amb 0) .here) (.cons (.amb 0) .here)
    (.cons (.amb 0) .here) .here rfl rfl cast1K rfl rfl
  have e2 := toUf R hO hRel hI Shoot.v2K (.cons (.amb 1) .here) (.cons (.amb 1) .here)
    (.cons (.amb 1) .here) .here rfl rfl cast2K rfl rfl
  exact e1.trans e2.symm

/-- (NUT) + (IAT) ⇒ (NWT) -/
theorem NWT_of_NUT_IAT (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (h : R.NUT) : R.NWT :=
  (shoot_Rf_eq_of_IAT R hO hRel hI).symm.trans h

/-- (NWT) + (IAT) ⇒ (NUT) -/
theorem NUT_of_NWT_IAT (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (h : R.NWT) : R.NUT :=
  (shoot_Rf_eq_of_IAT R hO hRel hI).trans h

/-! ### (NUR) + (MBF) bound the paradigmatic values of the load-and-shoot tree -/

/-- if shooting carries nonzero backward responsibility in some scenario, the strategy of
(NUR) is passing, so passing carries none; and (MBF) bounds the forward value at each
decision position by a backward value below it -/
theorem shoot_NUR_MBF (hN : R.NUR) (hM : R.MBF)
    (hnz : R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v4K ≠ 0 ∨
      R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v6K ≠ 0) :
    R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v3K = 0 ∧
    R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v5K = 0 ∧
    (R.Rf Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v1K ≤
        R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v3K ∨
      R.Rf Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v1K ≤
        R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v4K) ∧
    (R.Rf Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v2K ≤
        R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v5K ∨
      R.Rf Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v2K ≤
        R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v6K) := by
  obtain ⟨σ, hσ⟩ := hN Shoot.Sg Shoot.ag Shoot.TK Shoot.wfK Shoot.ε Shoot.G
  have hpass : σ 0 = 0 := by
    by_contra h
    have h1 : σ 0 = 1 := by
      generalize σ 0 = s at h
      fin_cases s
      · exact absurd rfl h
      · rfl
    have hσ1 : σ = fun _ => 1 := funext fun y => by fin_cases y; exact h1
    rcases hnz with h4 | h6
    · exact h4 (hσ Shoot.v4K rfl (by rw [hσ1]; rfl))
    · exact h6 (hσ Shoot.v6K rfl (by rw [hσ1]; rfl))
  have hσ0 : σ = fun _ => 0 := funext fun y => by fin_cases y; exact hpass
  refine ⟨hσ Shoot.v3K rfl (by rw [hσ0]; rfl), hσ Shoot.v5K rfl (by rw [hσ0]; rfl), ?_, ?_⟩
  · obtain ⟨_, q, hq, -, hle⟩ := hM Shoot.Sg Shoot.ag Shoot.TK Shoot.wfK Shoot.ε Shoot.G Shoot.v1K rfl
    obtain ⟨a, rfl⟩ := Path.decision_outcome_cases (y := (0 : Shoot.Sg.Y))
      (c := ![.outcome 3, .outcome 4]) q hq (by intro a; fin_cases a <;> exact ⟨_, rfl⟩)
    fin_cases a
    · exact Or.inl hle
    · exact Or.inr hle
  · obtain ⟨_, q, hq, -, hle⟩ := hM Shoot.Sg Shoot.ag Shoot.TK Shoot.wfK Shoot.ε Shoot.G Shoot.v2K rfl
    obtain ⟨a, rfl⟩ := Path.decision_outcome_cases (y := (0 : Shoot.Sg.Y))
      (c := ![.outcome 5, .outcome 6]) q hq (by intro a; fin_cases a <;> exact ⟨_, rfl⟩)
    fin_cases a
    · exact Or.inl hle
    · exact Or.inr hle

/-- (NUR) + (MBF) + (UFR) ⇒ `R_f(v2) ≤ 1` -/
theorem shoot_Rf_v2_le_one (hN : R.NUR) (hM : R.MBF) (hU : R.UFR) :
    R.Rf Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v2K ≤ 1 := by
  obtain ⟨-, h5, -, h⟩ := shoot_NUR_MBF R hN hM (Or.inr (by rw [hU]; exact one_ne_zero))
  rcases h with h | h
  · rw [h5] at h; exact h.trans zero_le_one
  · rwa [hU] at h

/-- (NUR) + (MBF) + (CFR) ⇒ `R_f(v1) ≤ 1` -/
theorem shoot_Rf_v1_le_one (hN : R.NUR) (hM : R.MBF) (hC : R.CFR) :
    R.Rf Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v1K ≤ 1 := by
  obtain ⟨h3, -, h, -⟩ := shoot_NUR_MBF R hN hM (Or.inl (by rw [hC]; exact one_ne_zero))
  rcases h with h | h
  · rw [h3] at h; exact h.trans zero_le_one
  · rwa [hC] at h

/-- (NUR) + (MBF) + (NWT) + (CFR) ⇒ `R_b(v6) ≥ 1`, half of (UFR) -/
theorem shoot_one_le_Rb_v6 (hN : R.NUR) (hM : R.MBF) (hW : R.NWT) (hC : R.CFR) :
    1 ≤ R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v6K := by
  obtain ⟨-, h5, -, h⟩ := shoot_NUR_MBF R hN hM (Or.inl (by rw [hC]; exact one_ne_zero))
  rcases h with h | h
  · rw [h5, hW] at h; exact absurd h (by norm_num)
  · rwa [hW] at h

/-- (NUR) + (MBF) + (NUT) + (UFR) ⇒ `R_b(v4) ≥ 1`, half of (CFR) -/
theorem shoot_one_le_Rb_v4 (hN : R.NUR) (hM : R.MBF) (hT : R.NUT) (hU : R.UFR) :
    1 ≤ R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v4K := by
  obtain ⟨h3, -, h, -⟩ := shoot_NUR_MBF R hN hM (Or.inr (by rw [hU]; exact one_ne_zero))
  rcases h with h | h
  · rw [h3, hT] at h; exact absurd h (by norm_num)
  · rwa [hT] at h

end RF

end Responsibility

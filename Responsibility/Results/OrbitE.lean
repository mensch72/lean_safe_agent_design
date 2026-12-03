import Responsibility.Results.OrbitB_K
import Responsibility.Results.Sweep12B

/-!
# Orbit 10E: variants 10 and 10h fail (IOAci)

An outsider's complete-information decision node `x` chooses between two identical branches.
Each branch is a fair coin whose first side is the group's node `d` (one agent `i`, three
actions: `s1`, `s2` safe, `b` bad) and whose other side is a harmless outcome.  The two copies
of `d` form one information set of `i` (`i` does not see `x`'s choice).

* Old tree `Told` (the outsider decides): no ambiguity, `i`'s only label occurs twice, so no
  complete-information move applies to `i` and the orbit stays below variant 8, which is
  variant 6 here (one information set; `OrbitB.odrsuw_h_Rb_eq_odrsuw_of_card`).  Variant 6 charges
  `i` with `0` at `s1` (kernel computation).
* New tree `Tnew` ((IOAci): `x`'s node becomes an ambiguity node).  Now the orbit pushes the
  ambiguity node below the coin ((IATchn) read backwards, the two copies of the coin are equal)
  and below `d` ((IATdec) read backwards, the two copies of `d` differ only below `s1`), so `d`
  becomes a complete-information node.  A renaming brings it into the merged form of (IND); the
  unmerger splits it into an outer node (`s2` or go on) and an inner node (`s1` or `b`); the inner
  node is handed to a new agent and (GSM) returns to `i`'s part: variant 6 charges it `1` at
  `s1` (the inner agent might have chosen `b`, while `s2` was safe).

So `odrsuw_h_not_IOAci`, `odrspuw_h_not_IOAci`: `0 ≠ 1` (`OrbitE.odrsuw_h_Told`, `odrsuw_h_Tnew`).  The
failure is not an artefact of index shapes: the outsider's node is never an ambiguity node in
the orbit of `Told`.  It refutes the prototype mark p✓ of (IOAci) for variant 10 (its random
trees do not contain an outsider choosing between identical branches).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitE

open OrbitB

/-! ### The trees -/

/-- base labels: `0` is the outsider's node `x` (two actions) -/
abbrev S0 : Sig := { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 1 }
/-- `none` is the group's node `d` (actions `none` = `s1`, `some 0` = `s2`, `some 1` = `b`) -/
abbrev Sg : Sig := S0.addLabel (.opt (.fin 1))

/-- `i = 0` owns `d`, the outsider `1` owns `x` -/
def ag : Sg.Y → Fin 2 := fun z => z.elim 0 fun _ => 1
def G : Finset (Fin 2) := {0}

/-- outcomes: `0` = `s1`, `1` = `s2`, `2` = `b` (bad), `3` = the coin's other side -/
def ε (o : Fin 4) : Prop := o = 2
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 2))

def pr : (Ix.opt (.fin 0)).T → ℚ := fun _ => 1/2
def oth : (Ix.fin 0).T → GTree Sg (Fin 4) ℚ := fun _ => .outcome 3
def dOther : (Ix.fin 1).T → GTree Sg (Fin 4) ℚ := ![.outcome 1, .outcome 2]
/-- the group's node -/
def d : GTree Sg (Fin 4) ℚ := .decision none fun a => Option.elim a (.outcome 0) dOther
/-- the fair coin with `d` on its first side -/
def C : GTree Sg (Fin 4) ℚ := .chance (.opt (.fin 0)) pr fun j => j.elim d oth
/-- the outsider chooses between two copies of the coin -/
def Told : GTree Sg (Fin 4) ℚ := .decision (some 0) fun _ => C
/-- (IOAci): the outsider's node turned into an ambiguity node -/
def Tnew : GTree Sg (Fin 4) ℚ := .ambiguity (.fin 1) fun _ => C

def hIOA : Ctx (SigHom.id Sg) Responsibility.IOA Told Tnew :=
  .here (show Responsibility.IOA Told Tnew from IOA.toAmb (S := Sg) (O := Fin 4) (some 0) fun _ => C)

/-- `s1` in the first copy -/
def qn : Path Tnew := .cons (.amb 0) (.cons (.chn none) (.cons (.dec none) .here))

theorem wfOld : Told.WF := by decide +kernel
theorem wfNew : Tnew.WF := by decide +kernel

theorem cond : ∀ l ∈ hIOA.locals, ag l.2.2.label ∉ G ∧ Told.countLabel l.2.2.label = 1 ∧
    Tnew.countLabel l.2.2.label = 0 := by
  intro l hl
  simp only [hIOA, Ctx.locals, List.mem_singleton] at hl
  subst hl
  exact ⟨by decide, by decide +kernel, by decide +kernel⟩

/-! ### The old tree: variant 6's value -/

theorem back_qn : hIOA.back IOA.bk qn = .cons (.dec 0) (.cons (.chn none) (.cons (.dec none) .here)) :=
  rfl

theorem Rb_odrsuw_old : (odrsuw (ownerInfos ℚ)).Rb Sg ag Told ε G (hIOA.back IOA.bk qn) = 0 := by
  rw [back_qn]; decide +kernel

theorem Rb_odrspuw_old : (odrspuw (ownerInfos ℚ)).Rb Sg ag Told ε G (hIOA.back IOA.bk qn) = 0 := by
  rw [back_qn]; decide +kernel

theorem kc_old : KC ag G Told := by
  intro y hy hl
  rcases y with _ | y
  · decide +kernel
  · exact absurd hy (by fin_cases y; decide)

theorem card_old : (labelsOf ag G).card ≤ 1 := by decide

theorem odrsuw_h_Told : (odrsuw_h ℚ).Rb Sg ag Told ε G (hIOA.back IOA.bk qn) = 0 :=
  (odrsuw_h_Rb_eq_odrsuw_of_card Sg ag Told ε G wfOld (by decide +kernel) kc_old card_old _).trans Rb_odrsuw_old

theorem odrspuw_h_Told : (odrspuw_h ℚ).Rb Sg ag Told ε G (hIOA.back IOA.bk qn) = 0 := by
  refine le_antisymm ?_ ?_
  · exact (odrspuw_h_Rb_le_odrsuw_of_card Sg ag Told ε G wfOld (by decide +kernel) kc_old card_old _).trans
      (le_of_eq Rb_odrsuw_old)
  · have := le_odrspuw_h_of_deriv (Deriv.refl (Config.mk Sg ag Told ε G (hIOA.back IOA.bk qn) false))
    rw [Config.val_mk_false, Config.val_mk_false, Rb_odrspuw_old] at this
    exact this

/-! ### The new tree: the ambiguity node pushed down -/

/-- (IATchn) backwards: the ambiguity node below the coin -/
def T1 : GTree Sg (Fin 4) ℚ :=
  .chance (.opt (.fin 0)) pr fun j => j.elim (.ambiguity (.fin 1) fun _ => d) oth

def h1 : Ctx (SigHom.id Sg) Responsibility.IATchn T1 Tnew :=
  .here (IATchn.pull (.fin 0) (.fin 1) pr (fun _ => d) oth)

def p1 : Path T1 := .cons (.chn none) (.cons (.amb 0) (.cons (.dec none) .here))
theorem back1 : h1.back IATchn.bk qn = p1 := rfl

/-- (IATdec) backwards: the ambiguity node below `d`, which is now a complete-information node -/
def dm : GTree Sg (Fin 4) ℚ :=
  .decision none fun a => Option.elim a (.ambiguity (.fin 1) fun _ => .outcome 0) dOther
def T2 : GTree Sg (Fin 4) ℚ := .chance (.opt (.fin 0)) pr fun j => j.elim dm oth

def h2 : Ctx (SigHom.id Sg) (Responsibility.IATdec (S := S0) (.fin 1) (.fin 1)) T2 T1 :=
  Ctx.chance (.opt (.fin 0)) pr fun j => match j with
    | none => Ctx.here (IATdec.pull (S := S0) (ι := .fin 1) (κ := .fin 1) (fun _ => .outcome 0) dOther)
    | some _ => Ctx.outcome 3

def p2 : Path T2 := .cons (.chn none) (.cons (.dec none) (.cons (.amb 0) .here))
theorem back2 : h2.back IATdec.bk p1 = p2 := rfl

theorem wfT1 : T1.WF := by decide +kernel
theorem wfT2 : T2.WF := by decide +kernel
theorem c1T2 : T2.countLabel none = 1 := by decide +kernel

/-! ### The renaming into the merged form of (IND) -/

/-- base labels of the (IND) form: `0` the inner node, `1` the outsider's (absent) label -/
abbrev B : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }
/-- `none`: the outer node (go on, or `s2`) -/
abbrev S1 : Sig := B.addLabel (.opt (.fin 0))
/-- `none`: the merged node -/
abbrev D : Sig := S1.addLabel (.sum (B.act 0) (.fin 0))

def ψ : SigHom S1 D := S1.addLabelHom (.sum (B.act 0) (.fin 0))

/-- `d`'s actions: `s1`, `s2`, `b` to `inl 0`, `inr 0`, `inl 1` -/
def eD : Option (Fin 2) ≃ Fin 2 ⊕ Fin 1 where
  toFun := fun a => Option.elim a (.inl 0) ![.inr 0, .inl 1]
  invFun := Sum.elim ![none, some 1] ![some 0]
  left_inv := by decide
  right_inv := by decide

def fφ : Sg.Y → D.Y := fun z => z.elim none fun _ => some (some 1)
def eφ : ∀ z : Sg.Y, Sg.Act z ≃ D.Act (fφ z)
  | none => eD
  | some _ => Equiv.refl _
def φ : SigHom Sg D := ⟨fφ, eφ⟩

theorem fφ_inj : Function.Injective fφ := by decide

/-- the inner node `{s1, b}` (`s1` still with the ambiguity node below) and the outer node's
other action `s2` -/
def innerU : (B.act 0).T → GTree S1 (Fin 4) ℚ := ![.ambiguity (.fin 1) fun _ => .outcome 0, .outcome 2]
def otherU : (Ix.fin 0).T → GTree S1 (Fin 4) ℚ := fun _ => .outcome 1

def Km : GTree D (Fin 4) ℚ :=
  .decision none fun j => Sum.elim (fun c => (innerU c).relabel ψ) (fun i => (otherU i).relabel ψ) j
def othD : (Ix.fin 0).T → GTree D (Fin 4) ℚ := fun _ => .outcome 3
def M : GTree D (Fin 4) ℚ := .chance (.opt (.fin 0)) pr fun j => j.elim Km othD

def isoD : TIso φ id dm Km :=
  TIso.decision (φ := φ) (g := id) (none : Sg.Y) fun (b : Fin 2 ⊕ Fin 1) => match b with
    | .inl 0 => TIso.ambiguity (.fin 1) fun _ => TIso.outcome 0
    | .inl 1 => TIso.outcome 2
    | .inr 0 => TIso.outcome 1

def iso : TIso φ id T2 M :=
  TIso.chance (.opt (.fin 0)) pr fun j => match j with
    | none => isoD
    | some _ => TIso.outcome 3

def qM : Path M := .cons (.chn none) (.cons (.dec (.inl 0)) (.cons (.amb 0) .here))
theorem backM : iso.back qM = p2 := rfl

/-- `i` owns the merged node, the outsider the absent label -/
def agU : S1.Y → Fin 2 := fun z => z.elim 0 ![0, 1]
def agM : D.Y → Fin 2 := fun z => z.elim (agU none) agU

theorem hagφ : ∀ y, agM (φ.f y) = ag y := by decide

/-! ### The (IND) unmerger -/

def Ku : GTree S1 (Fin 4) ℚ := .decision none fun a => Option.elim a (.decision (some 0) innerU) otherU
def othU : (Ix.fin 0).T → GTree S1 (Fin 4) ℚ := fun _ => .outcome 3
def U : GTree S1 (Fin 4) ℚ := .chance (.opt (.fin 0)) pr fun j => j.elim Ku othU

def hInd : Ctx ψ (Responsibility.IND (S := B) 0 (.fin 0)) U M :=
  Ctx.chance (.opt (.fin 0)) pr fun j => match j with
    | none => Ctx.here (IND.merge (S := B) (y' := 0) (ι := .fin 0) innerU otherU)
    | some _ => Ctx.outcome 3

theorem wfU : U.WF := by decide +kernel
theorem wfM : M.WF := by decide +kernel

/-- the inner node handed to a new agent `2` -/
def agU2 : S1.Y → Fin 3 := fun z => z.elim 0 ![2, 1]
def G2 : Finset (Fin 3) := {0, 2}
def Hk : Finset (Fin 3) := {0}

theorem hm2 : ∀ y, agU y ∈ G ↔ agU2 y ∈ G2 := by decide

theorem deriv : Deriv (Config.mk D agM M ε G qM false)
    (Config.mk S1 agU2 U ε Hk (hInd.back IND.bk qM) false) := by
  have s1 := OrbitStep.eq' (EqStep.ind B 0 (.fin 0) agU U M wfU wfM hInd ε G rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) qM rfl)
  have s2 := OrbitStep.eq (EqStep.own S1 agU agU2 U ε G G2 hm2 (hInd.back IND.bk qM) false)
  have s3 := OrbitStep.sub S1 agU2 U wfU ε G2 Hk (by decide) (hInd.back IND.bk qM) false
  exact (Deriv.single s1).trans ((Deriv.single s2).trans (Deriv.single s3))

theorem backInd : hInd.back IND.bk qM =
    .cons (.chn none) (.cons (.dec none) (.cons (.dec 0) (.cons (.amb 0) .here))) := rfl

theorem Rb_odrsuw_U : (odrsuw (ownerInfos ℚ)).Rb S1 agU2 U ε Hk (hInd.back IND.bk qM) = 1 := by
  rw [backInd]; decide +kernel

theorem Rb_odrspuw_U : (odrspuw (ownerInfos ℚ)).Rb S1 agU2 U ε Hk (hInd.back IND.bk qM) = 1 := by
  rw [backInd]; decide +kernel

/-! ### The values on the new tree -/

/-- any function with (IATchn), (IATdec) and invariance under renaming has the same value at `qn`
in `Tnew` as at `qM` in `M` -/
theorem chain (R : RF ℚ) (hA : R.IAT) (hR : R.IsoInv) :
    R.Rb Sg ag Tnew ε G qn = R.Rb D agM M ε G qM := by
  have e1 := (hA.1 Sg ag wfT1 wfNew h1 ε G trivial qn).1 rfl
  have e2 := (hA.2 S0 (.fin 1) (.fin 1) ag wfT2 wfT1 h2 ε G c1T2 p1).1 rfl
  have e3 := (hR Sg D φ fφ_inj id ag agM hagφ iso wfT2 ε ε (fun _ => Iff.rfl) G qM).1
  rw [back1] at e1
  rw [back2] at e2
  rw [backM] at e3
  rw [e1, e2, e3]

theorem odrsuw_h_Tnew : 1 ≤ (odrsuw_h ℚ).Rb Sg ag Tnew ε G qn := by
  rw [chain (odrsuw_h ℚ) (odrsuw_h_IAT hasMax) odrsuw_h_isoInv]
  have X := le_odrsuw_h_of_deriv deriv
  rw [Config.val_mk_false, Config.val_mk_false, Rb_odrsuw_U] at X
  exact X

theorem odrspuw_h_Tnew : 1 ≤ (odrspuw_h ℚ).Rb Sg ag Tnew ε G qn := by
  rw [chain (odrspuw_h ℚ) odrspuw_h_IAT odrspuw_h_IsoInv]
  have X := le_odrspuw_h_of_deriv deriv
  rw [Config.val_mk_false, Config.val_mk_false, Rb_odrspuw_U] at X
  exact X

end OrbitE

open OrbitE in
/-- **variant 10 fails (IOAci)** -/
theorem odrsuw_h_not_IOAci : ¬ (odrsuw_h ℚ).IOAci := by
  intro h
  have e := (h Sg ag wfOld wfNew hIOA ε G cond qn).1 rfl
  have := odrsuw_h_Tnew
  rw [e, odrsuw_h_Told] at this
  norm_num at this

open OrbitE in
/-- **variant 10h fails (IOAci)** -/
theorem odrspuw_h_not_IOAci : ¬ (odrspuw_h ℚ).IOAci := by
  intro h
  have e := (h Sg ag wfOld wfNew hIOA ε G cond qn).1 rfl
  have := odrspuw_h_Tnew
  rw [e, odrspuw_h_Told] at this
  norm_num at this

end Responsibility

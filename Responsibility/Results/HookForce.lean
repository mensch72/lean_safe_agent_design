import Responsibility.Results.Cumulation

/-!
# The hook tree at `q = 1`: what the axioms force

`paper_v2/sec1_hook.tex`: "For `q = 1`, (IZP) and (IST) remove the probability node, and (CFR)
with the invariance axioms charges the engineer at `v3`, `v4` and `v6`, where nothing
happened, as fully as the shooter who fired an unloaded gun", and the clash of group
monotonicity with the safe-plan principle at `v6` is then forced.

This file proves both, for the hook tree with the board at `q = 1`, presented over a
signature built from the load-and-shoot signature `S'` by adding the labels of `j`, `k1`, `k2`
(`HookForce.H`; outcomes collapsed to `Bool`, `true` = harm; `Examples/Hook.lean` has the same
tree over `SgB` with outcomes `Fin 9`).  Actions: the engineer `none` = weak, `some 0` =
strong; the chance node `none` = no flaw (probability `0`), `some 0` = flaw; `j` `none` = stay,
`some 0` = exploit; `k1` `none` = report, `some 0` = stay, `some 1` = exploit; `k2` `none` =
stay, `some 0` = report, `some 1` = exploit (the order of `k2`'s actions is immaterial by
(Relabel); it is chosen so that the clones below are literal).

**The chain** (each step an axiom of the catalogue, read at the positions `v3`, `v4`, `v6`):
`H` —(IZP′)→ `H1` (the branch of probability `0` removed) —(IST)→ `H2` (the chance node with
one successor removed) —(IOAci)→ `H3` (`k1`, `k2` become ambiguity nodes) —(IOAci)→ `H4` (`j`
too) = the load-and-shoot tree `U` of `Results/Logic.lean` with its ambiguity node replaced by
`Xst`, presented over the larger signature —(ULI) ×3, (Anon)→ `top Xst` over `S'` —(ICPs) twice,
(IST)→ `U` (`Xst` arises from `U`'s ambiguity `{safe, harm}` by cloning a possibility in each
of the two inner nodes, cloning the inner node, and inserting a sure-thing ambiguity node);
at `U` the chain of `Results/GSMlimit.lean` ((OCon), (Relabel), (IATdec)) gives (CFR)'s value
`1`.  (INA) is not needed: the nested ambiguity is produced by cloning rather than merged.

**Results.**
* `hook_q1_engineer`: every function with (OCon), (Relabel), (IATdec), (CFR), (Anon), (ULI),
  (IOAci), (ICPs), (IST), (IZP′) charges the engineer `1` at `v3`, `v4`, `v6` of `H`.
* `hook_q1_no_GSM_NSR`: with (GSM) it charges `{i, k}` at least `1` at `v6`, while `{i, k}`
  has complete information and follows a safe plan there (weak containment, `k` reports at
  both nodes): (NSR) fails.  This is `no_GSM_NSR` on the hook tree.
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace HookForce

open Examples RF.ShootIAT

/-! ### Signatures and agents -/

abbrev S1 : Sig := S'.addLabel (.opt (.fin 0))
abbrev S2 : Sig := S1.addLabel (.opt (.fin 1))
abbrev S3 : Sig := S2.addLabel (.opt (.fin 1))
abbrev φ1 : SigHom S' S1 := S'.addLabelHom (.opt (.fin 0))
abbrev φ2 : SigHom S1 S2 := S1.addLabelHom (.opt (.fin 1))
abbrev φ3 : SigHom S2 S3 := S2.addLabelHom (.opt (.fin 1))

/-- relabelling along the three inclusions -/
def rl3 (t : GTree S' Bool K) : GTree S3 Bool K := ((t.relabel φ1).relabel φ2).relabel φ3

/-- the labels of the engineer, `j`, `k1`, `k2` -/
abbrev iL : S3.Y := some (some (some none))
abbrev jL : S3.Y := some (some none)
abbrev k1L : S3.Y := some none
abbrev k2L : S3.Y := none

/-- agents: `0` the engineer, `1` is `j`, `2` is `k` -/
def f0 : Unit → Fin 3 := fun _ => 0
def ag1 : S1.Y → Fin 3 := fun z => z.elim 1 (f0 ∘ ag')
def ag2 : S2.Y → Fin 3 := fun z => z.elim 2 ag1
def ag3 : S3.Y → Fin 3 := fun z => z.elim 2 ag2

def Gi : Finset (Fin 3) := {0}
def Gik : Finset (Fin 3) := {0, 2}

/-! ### The ambiguity trees over `S'` -/

/-- `U`'s ambiguity node `{safe, harm}` -/
def X0 : GTree S' Bool K := .ambiguity (.fin 1) innerK
/-- a sure-thing ambiguity node above it -/
def Xs : GTree S' Bool K := .ambiguity (.fin 0) fun _ => X0
/-- `X0` cloned -/
def Xd : GTree S' Bool K :=
  .ambiguity (.opt (.fin 0)) fun j => j.elim ((fun _ : (Ix.fin 0).T => X0) 0) fun _ => X0
/-- the two innerK nodes: `{safe, safe, harm}` (`k1`) and `{harm, safe, harm}` (`k2`) -/
def A1c : (Ix.opt (.fin 1)).T → GTree S' Bool K := fun j => j.elim (innerK 0) innerK
def A2c : (Ix.opt (.fin 1)).T → GTree S' Bool K := fun j => j.elim (innerK 1) innerK
def A1 : GTree S' Bool K := .ambiguity (.opt (.fin 1)) A1c
def A2 : GTree S' Bool K := .ambiguity (.opt (.fin 1)) A2c
def Xc : (Ix.opt (.fin 0)).T → GTree S' Bool K := fun a => a.elim A1 fun _ => A2
/-- the flaw subtree with all three agents' nodes turned into ambiguity nodes -/
def Xst : GTree S' Bool K := .ambiguity (.opt (.fin 0)) Xc

/-- the engineer's node above an ambiguity tree (`top X0` is `U`) -/
def top (X : GTree S' Bool K) : GTree S' Bool K := .decision none fun a => Option.elim a X otherK

def wrapC {L : GTree S' Bool K → GTree S' Bool K → Type} {X X' : GTree S' Bool K}
    (h : Ctx (SigHom.id S') L X X') : Ctx (SigHom.id S') L (top X) (top X') :=
  Ctx.decision (S := S') (S' := S') (O := Bool) (φ := SigHom.id S') (L := L) none fun b =>
    match b with
    | none => h
    | some _ => Ctx.outcome false

def d1 : Ctx (K := K) (SigHom.id S') Responsibility.IST (top Xs) (top X0) := wrapC (.here (IST.amb X0))
def d2 : Ctx (K := K) (SigHom.id S') Responsibility.ICP (top Xs) (top Xd) :=
  wrapC (.here (ICP.clone (.fin 0) (fun _ => X0) 0))
def d3 : Ctx (K := K) (SigHom.id S') Responsibility.ICP (top Xd) (top Xst) :=
  wrapC (Ctx.ambiguity (S := S') (S' := S') (O := Bool) (φ := SigHom.id S')
    (L := Responsibility.ICP) (.opt (.fin 0)) fun a =>
    match a with
    | none => .here (ICP.clone (.fin 1) innerK 0)
    | some _ => .here (ICP.clone (.fin 1) innerK 1))

/-! ### The hook tree and its reductions over `S3` -/

def c1 : (Ix.opt (.fin 1)).T → GTree S3 Bool K := fun j => rl3 (A1c j)
def c2 : (Ix.opt (.fin 1)).T → GTree S3 Bool K := fun j => rl3 (A2c j)
def cJ : (Ix.opt (.fin 0)).T → GTree S3 Bool K := fun a => rl3 (Xc a)
def cJ2 : (Ix.opt (.fin 0)).T → GTree S3 Bool K :=
  fun a => a.elim (.decision k1L c1) fun _ => .decision k2L c2
/-- `j`'s node -/
def Jt : GTree S3 Bool K := .decision jL cJ2
/-- the chance node: no flaw with probability `0` (`q = 1`), flaw with probability `1` -/
def pz : (Ix.opt (.fin 0)).T → K := fun j => j.elim 0 fun _ => 1
def chch : (Ix.opt (.fin 0)).T → GTree S3 Bool K := fun j => j.elim (.outcome false) fun _ => Jt

/-- **the hook tree with the board at `q = 1`** -/
def H : GTree S3 Bool K := .decision iL fun b => b.elim (.chance (.opt (.fin 0)) pz chch) fun _ => .outcome false
def H1 : GTree S3 Bool K := .decision iL fun b =>
  b.elim (.chance (.fin 0) (fun i => pz (some i)) fun i => chch (some i)) fun _ => .outcome false
def H2 : GTree S3 Bool K := .decision iL fun b => b.elim Jt fun _ => .outcome false
def H3 : GTree S3 Bool K := .decision iL fun b => b.elim (.decision jL cJ) fun _ => .outcome false
def H4 : GTree S3 Bool K := rl3 (top Xst)

def e1 : Ctx (K := K) (SigHom.id S3) Responsibility.IZP H H1 :=
  Ctx.decision (S := S3) (S' := S3) (O := Bool) (φ := SigHom.id S3) (L := Responsibility.IZP) iL
    fun b => match b with
    | none => .here (IZP.zero (.fin 0) pz chch rfl)
    | some _ => Ctx.outcome false

def e2 : Ctx (K := K) (SigHom.id S3) Responsibility.IST H1 H2 :=
  Ctx.decision (S := S3) (S' := S3) (O := Bool) (φ := SigHom.id S3) (L := Responsibility.IST) iL
    fun b => match b with
    | none => .here (IST.chn (fun i => pz (some i)) Jt)
    | some _ => Ctx.outcome false

def e3 : Ctx (K := K) (SigHom.id S3) Responsibility.IOA H2 H3 :=
  Ctx.decision (S := S3) (S' := S3) (O := Bool) (φ := SigHom.id S3) (L := Responsibility.IOA) iL
    fun b => match b with
    | none => Ctx.decision (S := S3) (S' := S3) (O := Bool) (φ := SigHom.id S3)
        (L := Responsibility.IOA) jL fun a => match a with
        | none => .here (IOA.toAmb k1L c1)
        | some _ => .here (IOA.toAmb k2L c2)
    | some _ => Ctx.outcome false

def e4 : Ctx (K := K) (SigHom.id S3) Responsibility.IOA H3 H4 :=
  Ctx.decision (S := S3) (S' := S3) (O := Bool) (φ := SigHom.id S3) (L := Responsibility.IOA) iL
    fun b => match b with
    | none => .here (IOA.toAmb jL cJ)
    | some _ => Ctx.outcome false

/-! ### Positions -/

/-- `v3`: weak, flaw, `j` stays, `k` reports; `v4`: … `k` stays; `v6`: weak, flaw, `j`
exploits, `k` reports -/
def v3 : Path (H (K := K)) := .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec none) (.cons (.dec none) .here)))
def v4 : Path (H (K := K)) := .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec none) (.cons (.dec (some 0)) .here)))
def v6 : Path (H (K := K)) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec (some 0)) (.cons (.dec (some 0)) .here)))

def w3 : Path (H4 (K := K)) := .cons (.dec none) (.cons (.amb none) (.cons (.amb none) .here))
def w4 : Path (H4 (K := K)) := .cons (.dec none) (.cons (.amb none) (.cons (.amb (some 0)) .here))
def w6 : Path (H4 (K := K)) := .cons (.dec none) (.cons (.amb (some 0)) (.cons (.amb (some 0)) .here))

/-- the same positions in `top Xst` over `S'` -/
def x3 : Path (top (Xst (K := K))) := .cons (.dec none) (.cons (.amb none) (.cons (.amb none) .here))
def x4 : Path (top (Xst (K := K))) := .cons (.dec none) (.cons (.amb none) (.cons (.amb (some 0)) .here))
def x6 : Path (top (Xst (K := K))) := .cons (.dec none) (.cons (.amb (some 0)) (.cons (.amb (some 0)) .here))

/-- "weak, safe" in `U` and the common position of `top Xs` -/
def u0 : Path (top (X0 (K := K))) := .cons (.dec none) (.cons (.amb 0) .here)
def xs : Path (top (Xs (K := K))) := .cons (.dec none) (.cons (.amb 0) (.cons (.amb 0) .here))

theorem back_d1 : (d1 (K := K)).back IST.bk u0 = xs := rfl
theorem back_d2_3 : (d2 (K := K)).back ICP.bk (d3.back ICP.bk x3) = xs := rfl
theorem back_d2_4 : (d2 (K := K)).back ICP.bk (d3.back ICP.bk x4) = xs := rfl
theorem back_d2_6 : (d2 (K := K)).back ICP.bk (d3.back ICP.bk x6) = xs := rfl

theorem rb3 : (((w3 (K := K)).relabelBack φ3).relabelBack φ2).relabelBack φ1 = x3 := rfl
theorem rb4 : (((w4 (K := K)).relabelBack φ3).relabelBack φ2).relabelBack φ1 = x4 := rfl
theorem rb6 : (((w6 (K := K)).relabelBack φ3).relabelBack φ2).relabelBack φ1 = x6 := rfl

theorem back_e3 : (e1 (K := K)).back IZP.bk (e2.back IST.bk (e3.back IOA.bk (e4.back IOA.bk w3))) = v3 := rfl
theorem back_e4 : (e1 (K := K)).back IZP.bk (e2.back IST.bk (e3.back IOA.bk (e4.back IOA.bk w4))) = v4 := rfl
theorem back_e6 : (e1 (K := K)).back IZP.bk (e2.back IST.bk (e3.back IOA.bk (e4.back IOA.bk w6))) = v6 := rfl

/-! ### Well-formedness and the side conditions -/

theorem wfX0 : (top (X0 (K := K))).WF := rfl
theorem wfXs : (top (Xs (K := K))).WF := rfl
theorem wfXd : (top (Xd (K := K))).WF := rfl
theorem wfXst : (top (Xst (K := K))).WF := rfl
theorem wfJt : (Jt (K := K)).WF := rfl

theorem wfH : (H (K := K)).WF := by
  refine GTree.wf_decision_iff.2 ⟨fun b => ?_, fun b => ?_⟩
  · rcases b with _ | b
    · rfl
    · rfl
  · rcases b with _ | b
    · refine GTree.wf_chance_iff.2 ⟨fun j => ?_, ?_, fun j => ?_⟩
      · rcases j with _ | j
        · exact le_rfl
        · exact zero_le_one
      · simp [pz, Ix.elems, List.finRange_succ]
      · rcases j with _ | j
        · rfl
        · exact wfJt
    · rfl
theorem wfH1 : (H1 (K := K)).WF := by
  refine GTree.wf_decision_iff.2 ⟨fun b => ?_, fun b => ?_⟩
  · rcases b with _ | b
    · rfl
    · rfl
  · rcases b with _ | b
    · refine GTree.wf_chance_iff.2 ⟨fun j => ?_, ?_, fun j => ?_⟩
      · exact zero_le_one
      · simp [pz, Ix.elems, List.finRange_succ]
      · exact wfJt
    · rfl
theorem wfH2 : (H2 (K := K)).WF := rfl
theorem wfH3 : (H3 (K := K)).WF := rfl
theorem wfH4 : (H4 (K := K)).WF := rfl
theorem wfR1 : ((top (Xst (K := K))).relabel φ1).WF := rfl
theorem wfR2 : (((top (Xst (K := K))).relabel φ1).relabel φ2).WF := rfl

theorem cond_d1 : ∀ l ∈ (d1 (K := K)).locals, ∀ y ∈ l.2.2.label?, (top (X0 (K := K))).countLabel y = 0 := by
  intro l hl y hy
  have : (d1 (K := K)).locals = [⟨_, _, IST.amb X0⟩] := rfl
  rw [this, List.mem_singleton] at hl
  subst hl
  simp [IST.label?] at hy

theorem cond_e1 : ∀ l ∈ (e1 (K := K)).locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 → (H1 (K := K)).countLabel y = 0 := by
  intro l hl y hy
  have : (e1 (K := K)).locals = [⟨_, _, IZP.zero (.fin 0) pz chch rfl⟩] := rfl
  rw [this, List.mem_singleton] at hl
  subst hl
  exact absurd rfl hy

theorem cond_e2 : ∀ l ∈ (e2 (K := K)).locals, ∀ y ∈ l.2.2.label?, (H2 (K := K)).countLabel y = 0 := by
  intro l hl y hy
  have : (e2 (K := K)).locals = [⟨_, _, IST.chn (fun i => pz (some i)) Jt⟩] := rfl
  rw [this, List.mem_singleton] at hl
  subst hl
  simp [IST.label?] at hy

set_option maxHeartbeats 4000000 in
theorem cond_e3 : ∀ l ∈ (e3 (K := K)).locals, ag3 l.2.2.label ∉ Gi ∧ (H2 (K := K)).countLabel l.2.2.label = 1 ∧
    (H3 (K := K)).countLabel l.2.2.label = 0 := by
  have : (e3 (K := K)).locals = [⟨_, _, IOA.toAmb k1L c1⟩, ⟨_, _, IOA.toAmb k2L c2⟩] := rfl
  rw [this]
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact ⟨(by decide : ag3 k1L ∉ Gi), rfl, rfl⟩
  · exact ⟨(by decide : ag3 k2L ∉ Gi), rfl, rfl⟩

set_option maxHeartbeats 4000000 in
theorem cond_e4 : ∀ l ∈ (e4 (K := K)).locals, ag3 l.2.2.label ∉ Gi ∧ (H3 (K := K)).countLabel l.2.2.label = 1 ∧
    (H4 (K := K)).countLabel l.2.2.label = 0 := by
  have : (e4 (K := K)).locals = [⟨_, _, IOA.toAmb jL cJ⟩] := rfl
  rw [this]
  intro l hl
  rw [List.mem_singleton] at hl
  subst hl
  exact ⟨(by decide : ag3 jL ∉ Gi), rfl, rfl⟩

end HookForce

namespace HookForce

open Examples RF.ShootIAT GSMlimit

theorem f0_inj : Function.Injective f0 := fun a b _ => Subsingleton.elim a b
theorem image_G : Shoot.G.image f0 = Gi := by decide

/-- (CFR) carried to the position of `top Xs` that comes from "weak, safe" -/
theorem top_Xs_one (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hC : R.CFR)
    (hIST : R.IST) : R.Rb S' ag' (top Xs) ε' Shoot.G xs = 1 := by
  have e0 : R.Rb S' ag' UK ε' Shoot.G u = 1 :=
    (toU R hO hRel hI Shoot.v4K (.cons (.amb 0) (.cons (.dec 1) .here))
      (.cons (.amb 0) (.cons (.dec none) .here)) (.cons (.amb 0) (.cons (.dec none) .here)) u
      rfl rfl cast4K rfl rfl).symm.trans hC
  have f1 := (hIST S' ag' wfXs wfX0 d1 ε' Shoot.G cond_d1 u0).1 rfl
  rw [back_d1] at f1
  exact f1.symm.trans e0

/-- the chain from a position `w` of `H4` back to `H` and forward to `U` -/
theorem chain_one (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hC : R.CFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hICP : R.ICPs) (hIST : R.IST) (hZ : R.IZP')
    (w : Path H4) (x : Path (top Xst)) (v : Path H)
    (hrb : ((w.relabelBack φ3).relabelBack φ2).relabelBack φ1 = x)
    (hx : d2.back ICP.bk (d3.back ICP.bk x) = xs)
    (hv : e1.back IZP.bk (e2.back IST.bk (e3.back IOA.bk (e4.back IOA.bk w))) = v)
    (o1 : x.subtree.isOutcome = true) (o2 : (d3.back ICP.bk x).subtree.isOutcome = true)
    (o3 : w.subtree.isOutcome = true) (o4 : (e4.back IOA.bk w).subtree.isOutcome = true)
    (o5 : (e3.back IOA.bk (e4.back IOA.bk w)).subtree.isOutcome = true)
    (o6 : (e2.back IST.bk (e3.back IOA.bk (e4.back IOA.bk w))).subtree.isOutcome = true) :
    R.Rb S3 ag3 H ε' Gi v = 1 := by
  -- over `S'`: (ICPs) twice and (IST) to `U`, (CFR)
  have a0 : R.Rb S' ag' (top Xst) ε' Shoot.G x = 1 := by
    have f3 := (hICP S' ag' wfXd wfXst d3 ε' Shoot.G trivial x).1 o1
    have f2 := (hICP S' ag' wfXs wfXd d2 ε' Shoot.G trivial (d3.back ICP.bk x)).1 o2
    rw [hx] at f2
    rw [f3, f2]
    exact top_Xs_one R hO hRel hI hC hIST
  -- (Anon): the agent becomes `0`
  have a1 : R.Rb S' (f0 ∘ ag') (top Xst) ε' Gi x = 1 := by
    have := (hA S' ag' (top Xst) wfXst ε' Shoot.G f0 f0_inj x).1
    rw [image_G] at this
    exact this.trans a0
  -- (ULI) three times: the labels of `j`, `k1`, `k2`
  have a2 := (hL S' (.opt (.fin 0)) (f0 ∘ ag') ag1 (fun _ => rfl) (top Xst) wfXst ε' Gi
    ((w.relabelBack φ3).relabelBack φ2)).1
  have a3 := (hL S1 (.opt (.fin 1)) ag1 ag2 (fun _ => rfl) ((top Xst).relabel φ1) wfR1 ε' Gi
    (w.relabelBack φ3)).1
  have a4 := (hL S2 (.opt (.fin 1)) ag2 ag3 (fun _ => rfl) (((top Xst).relabel φ1).relabel φ2)
    wfR2 ε' Gi w).1
  rw [hrb] at a2
  have a5 : R.Rb S3 ag3 H4 ε' Gi w = 1 := a4.trans (a3.trans (a2.trans a1))
  -- (IOAci) twice, (IST), (IZP′) back to `H`
  have b4 := (hIOAci S3 ag3 wfH3 wfH4 e4 ε' Gi cond_e4 w).1 o3
  have b3 := (hIOAci S3 ag3 wfH2 wfH3 e3 ε' Gi cond_e3 (e4.back IOA.bk w)).1 o4
  have b2 := (hIST S3 ag3 wfH1 wfH2 e2 ε' Gi cond_e2 (e3.back IOA.bk (e4.back IOA.bk w))).1 o5
  have b1 := (hZ S3 ag3 wfH wfH1 e1 ε' Gi cond_e1
    (e2.back IST.bk (e3.back IOA.bk (e4.back IOA.bk w)))).1 o6
  rw [hv] at b1
  rw [← b1, ← b2, ← b3, ← b4]
  exact a5

end HookForce

open Examples RF.ShootIAT GSMlimit HookForce in
/-- **For `q = 1` the axioms force the engineer's value.**  Every responsibility function with
(OCon), (Relabel), (IATdec), (CFR), (Anon), (ULI), (IOAci), (ICPs), (IST) and (IZP′) charges the
engineer `1` at `v3`, `v4` and `v6` of the hook tree with the board at `q = 1`, where nothing
happened: the value of the shooter who fired an unloaded gun -/
theorem hook_q1_engineer (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hC : R.CFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hICP : R.ICPs) (hIST : R.IST) (hZ : R.IZP') :
    R.Rb S3 ag3 H ε' Gi v3 = 1 ∧ R.Rb S3 ag3 H ε' Gi v4 = 1 ∧ R.Rb S3 ag3 H ε' Gi v6 = 1 :=
  ⟨chain_one R hO hRel hI hC hA hL hIOAci hICP hIST hZ w3 x3 v3 rb3 back_d2_3 back_e3
      rfl rfl rfl rfl rfl rfl,
    chain_one R hO hRel hI hC hA hL hIOAci hICP hIST hZ w4 x4 v4 rb4 back_d2_4 back_e4
      rfl rfl rfl rfl rfl rfl,
    chain_one R hO hRel hI hC hA hL hIOAci hICP hIST hZ w6 x6 v6 rb6 back_d2_6 back_e6
      rfl rfl rfl rfl rfl rfl⟩

namespace HookForce

open Examples RF.ShootIAT GSMlimit

/-- the safe plan of `{i, k}`: weak containment, `k` reports at both nodes (`k1`: `none`,
`k2`: `some 0`) -/
def σs : Profile S3 := fun y => match y with
  | none => (some 0 : Option (Fin 2))
  | some none => (none : Option (Fin 2))
  | some (some none) => (none : Option (Fin 1))
  | some (some (some none)) => (none : Option (Fin 1))
  | some (some (some (some x))) => x.elim0

set_option maxHeartbeats 4000000 in
theorem complete_ik : ∀ y, ag3 y ∈ Gik → (H (K := K)).countLabel y ≤ 1 := by
  intro y _
  rcases y with _ | _ | _ | _ | x
  · exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl
  · exact x.elim0

set_option maxHeartbeats 4000000 in
theorem safe_ik : ∀ q : Path (H (K := K)), q.subtree.isOutcome = true → q.follows ag3 Gik σs = true →
    ¬ q.inEvent ε' :=
  Path.forall_of_all (of_decide_eq_true rfl)

theorem follows_v6 : (v6 (K := K)).follows ag3 Gik σs = true := rfl

end HookForce

open Examples RF.ShootIAT GSMlimit HookForce in
/-- **The clash at `v6`, forced for `q = 1`.**  With (GSM) the pair `{i, k}` is charged at least
`1` at `v6`, where it followed a safe plan under complete information: no function has the
axioms of `hook_q1_engineer`, (GSM) and (NSR) -/
theorem hook_q1_no_GSM_NSR (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hC : R.CFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hICP : R.ICPs) (hIST : R.IST) (hZ : R.IZP')
    (hG : R.GSM) (hN : R.NSR) : False := by
  have e := (hook_q1_engineer R hO hRel hI hC hA hL hIOAci hICP hIST hZ).2.2
  have g := (hG S3 ag3 H wfH ε' Gi Gik (by decide) v6).1
  have n := hN S3 ag3 H wfH ε' Gik complete_ik σs safe_ik v6 rfl follows_v6
  rw [e, n] at g
  norm_num at g

open Examples RF.ShootIAT GSMlimit HookForce in
/-- the monotone closures charge the pair: `{i, k}` gets at least `1` at `v6` -/
theorem hook_q1_pair (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hC : R.CFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hICP : R.ICPs) (hIST : R.IST) (hZ : R.IZP')
    (hG : R.GSM) : 1 ≤ R.Rb S3 ag3 H ε' Gik v6 :=
  (hook_q1_engineer R hO hRel hI hC hA hL hIOAci hICP hIST hZ).2.2.symm.le.trans
    (hG S3 ag3 H wfH ε' Gi Gik (by decide) v6).1

end Responsibility

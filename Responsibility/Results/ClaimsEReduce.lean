import Responsibility.Results.HookForceTB

/-!
# The hook tree reduces to Load and shoot for every `q` (`paper_v2/CLAIMS.md`, H5, H6)

`Results/HookForce.lean` reduces the hook tree with the board to Load and shoot at `q = 1`,
where (IZP′) and (IST) first remove the probability node.  Here the same reduction for every
`q ∈ [0, 1]`, keeping the probability node: (IOAci) turns `k1`, `k2` and then `j` into ambiguity
nodes, (ULI) and (Anon) drop their labels, and (ICPs) twice and (IST) reduce the resulting
ambiguity tree `Xst` to Load and shoot's ambiguity node `{safe, harm}`, all inside the branch
"flaw" of the probability node.  What remains is `topq q X0`: *strong* is not firing, *weak*
is firing a gun that goes off with probability `q` (`pq q`) and may be loaded (ambiguity
`{safe, harm}`, resolved after the shot).

* `hook_reduction_q`: for every function with (Anon), (ULI), (IOAci), (ICPs), (IST), the
  engineer's backward responsibility at every outcome after *weak* in the hook tree `Hq q`
  (presented over `HookForce.S3`, as `HookForce.H` at `q = 1`) is its value at the
  corresponding outcome of `topq q X0`: `v2` (no flaw) at "the gun does not go off", `v3`, `v4`,
  `v6` (no harm) at "fired, unloaded", `v5`, `v7`, `v8` (harm) at "fired, loaded".
* `hook_reduction_q_TB`: the same on the tree `Examples.Hook.TB q` itself, with (Reindex),
  (OCon), (Relabel) as in `HookForceTB.lean`.
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace HookForceQ

open Examples RF.ShootIAT GSMlimit HookForce

/-- the probability node: no flaw (`none`) with probability `1 - q`, flaw with probability `q` -/
def pq (q : K) : (Ix.opt (.fin 0)).T → K := fun j => j.elim (1 - q) fun _ => q

/-- the probability node above an ambiguity tree -/
def chq (q : K) (X : GTree S' Bool K) : GTree S' Bool K :=
  .chance (.opt (.fin 0)) (pq q) fun j => j.elim (.outcome false) fun _ => X

/-- **Load and shoot preceded by a probability node** (`topq q X0`) -/
def topq (q : K) (X : GTree S' Bool K) : GTree S' Bool K :=
  .decision none fun a => Option.elim a (chq q X) otherK

def wrapCq {L : GTree S' Bool K → GTree S' Bool K → Type} {X X' : GTree S' Bool K} (q : K)
    (h : Ctx (SigHom.id S') L X X') : Ctx (SigHom.id S') L (topq q X) (topq q X') :=
  Ctx.decision (S := S') (S' := S') (O := Bool) (φ := SigHom.id S') (L := L) none fun b =>
    match b with
    | none => Ctx.chance (S := S') (S' := S') (O := Bool) (φ := SigHom.id S') (L := L)
        (.opt (.fin 0)) (pq q) fun j => match j with
        | none => Ctx.outcome false
        | some _ => h
    | some _ => Ctx.outcome false

def d1 (q : K) : Ctx (SigHom.id S') Responsibility.IST (topq q Xs) (topq q X0) :=
  wrapCq q (.here (IST.amb X0))
def d2 (q : K) : Ctx (SigHom.id S') Responsibility.ICP (topq q Xs) (topq q Xd) :=
  wrapCq q (.here (ICP.clone (.fin 0) (fun _ => X0) 0))
def d3 (q : K) : Ctx (SigHom.id S') Responsibility.ICP (topq q Xd) (topq q Xst) :=
  wrapCq q (Ctx.ambiguity (S := S') (S' := S') (O := Bool) (φ := SigHom.id S')
    (L := Responsibility.ICP) (.opt (.fin 0)) fun a =>
    match a with
    | none => .here (ICP.clone (.fin 1) innerK 0)
    | some _ => .here (ICP.clone (.fin 1) innerK 1))

/-! ### The hook tree for general `q` over `S3` -/

def chch3 : (Ix.opt (.fin 0)).T → GTree S3 Bool K :=
  fun j => j.elim (.outcome false) fun _ => .decision jL cJ

/-- **the hook tree with the board**, flaw with probability `q` (`Hq 1` is `HookForce.H` up to
writing the probability `0` as `1 - 1`) -/
def Hq (q : K) : GTree S3 Bool K :=
  .decision iL fun b => b.elim (.chance (.opt (.fin 0)) (pq q) chch) fun _ => .outcome false
def H3q (q : K) : GTree S3 Bool K :=
  .decision iL fun b => b.elim (.chance (.opt (.fin 0)) (pq q) chch3) fun _ => .outcome false
def H4q (q : K) : GTree S3 Bool K := rl3 (topq q Xst)

def e3 (q : K) : Ctx (SigHom.id S3) Responsibility.IOA (Hq q) (H3q q) :=
  Ctx.decision (S := S3) (S' := S3) (O := Bool) (φ := SigHom.id S3) (L := Responsibility.IOA) iL
    fun b => match b with
    | none => Ctx.chance (S := S3) (S' := S3) (O := Bool) (φ := SigHom.id S3)
        (L := Responsibility.IOA) (.opt (.fin 0)) (pq q) fun j => match j with
        | none => Ctx.outcome false
        | some _ => Ctx.decision (S := S3) (S' := S3) (O := Bool) (φ := SigHom.id S3)
            (L := Responsibility.IOA) jL fun a => match a with
            | none => .here (IOA.toAmb k1L c1)
            | some _ => .here (IOA.toAmb k2L c2)
    | some _ => Ctx.outcome false

def e4 (q : K) : Ctx (SigHom.id S3) Responsibility.IOA (H3q q) (H4q q) :=
  Ctx.decision (S := S3) (S' := S3) (O := Bool) (φ := SigHom.id S3) (L := Responsibility.IOA) iL
    fun b => match b with
    | none => Ctx.chance (S := S3) (S' := S3) (O := Bool) (φ := SigHom.id S3)
        (L := Responsibility.IOA) (.opt (.fin 0)) (pq q) fun j => match j with
        | none => Ctx.outcome false
        | some _ => .here (IOA.toAmb jL cJ)
    | some _ => Ctx.outcome false

/-! ### Well-formedness -/

theorem wf_chq (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (X : GTree S' Bool K) (hX : X.WF)
    (hXc : positionsWithLabel none X = []) : (topq q X).WF := by
  have h2 : 0 ≤ 1 - q := by linarith
  have hX' : X.wfB = true := hX
  show (topq q X).wfB = true
  simp [topq, chq, GTree.wfB, Ix.elems, pq, h0, h2, hX', otherK, RF.ShootIAT.otherK, GTree.countLabel,
    positionsWithLabel, hXc, List.finRange_succ]
  exact ⟨rfl, rfl⟩

theorem wfB_pq {S : Sig} {O : Type} (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (c : (Ix.opt (.fin 0)).T → GTree S O K) (hn : (c none).wfB = true)
    (hs : (c (some 0)).wfB = true) : (GTree.chance (.opt (.fin 0)) (pq q) c).wfB = true := by
  have h2 : 0 ≤ 1 - q := by linarith
  simp [GTree.wfB, Ix.elems, pq, h0, h2, hn, hs, List.finRange_succ]

theorem wfHq (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (Hq q).WF := by
  have hJ : (Jt (K := K)).wfB = true := rfl
  have hc := wfB_pq q h0 h1 chch rfl hJ
  show (Hq q).wfB = true
  simp only [Hq, GTree.wfB, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun a _ => ?_, fun a _ => ?_⟩
  · rcases a with _ | ⟨a⟩
    · exact decide_eq_true rfl
    · exact decide_eq_true rfl
  · rcases a with _ | ⟨a⟩
    · exact hc
    · rfl

theorem wfH3q (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (H3q q).WF := by
  have hJ : (GTree.decision jL (cJ (K := K))).wfB = true := rfl
  have hc := wfB_pq q h0 h1 chch3 rfl hJ
  show (H3q q).wfB = true
  simp only [H3q, GTree.wfB, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun a _ => ?_, fun a _ => ?_⟩
  · rcases a with _ | ⟨a⟩
    · exact decide_eq_true rfl
    · exact decide_eq_true rfl
  · rcases a with _ | ⟨a⟩
    · exact hc
    · rfl

theorem wfH4q (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (H4q q).WF := by
  show GTree.wfB (GTree.decision _ _) = true
  simp only [GTree.wfB, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun a _ => ?_, fun a _ => ?_⟩
  · rcases a with _ | ⟨a⟩
    · exact decide_eq_true rfl
    · exact decide_eq_true rfl
  · rcases a with _ | ⟨a⟩
    · exact wfB_pq q h0 h1 _ rfl rfl
    · rfl

theorem wfR1q (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : ((topq q Xst).relabel φ1).WF := by
  show GTree.wfB (GTree.decision _ _) = true
  simp only [GTree.wfB, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun a _ => ?_, fun a _ => ?_⟩
  · rcases a with _ | ⟨a⟩
    · exact decide_eq_true rfl
    · exact decide_eq_true rfl
  · rcases a with _ | ⟨a⟩
    · exact wfB_pq q h0 h1 _ rfl rfl
    · rfl

theorem wfR2q (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (((topq q Xst).relabel φ1).relabel φ2).WF := by
  show GTree.wfB (GTree.decision _ _) = true
  simp only [GTree.wfB, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun a _ => ?_, fun a _ => ?_⟩
  · rcases a with _ | ⟨a⟩
    · exact decide_eq_true rfl
    · exact decide_eq_true rfl
  · rcases a with _ | ⟨a⟩
    · exact wfB_pq q h0 h1 _ rfl rfl
    · rfl

theorem wfX0q (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (topq q X0).WF :=
  wf_chq q h0 h1 X0 rfl rfl
theorem wfXsq (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (topq q Xs).WF :=
  wf_chq q h0 h1 Xs rfl rfl
theorem wfXdq (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (topq q Xd).WF :=
  wf_chq q h0 h1 Xd rfl rfl
theorem wfXstq (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (topq q Xst).WF :=
  wf_chq q h0 h1 Xst rfl rfl

/-! ### Side conditions -/

theorem cond_d1 (q : K) : ∀ l ∈ (d1 q).locals, ∀ y ∈ l.2.2.label?, (topq q X0).countLabel y = 0 := by
  intro l hl y hy
  have : (d1 q).locals = [⟨_, _, IST.amb X0⟩] := rfl
  rw [this, List.mem_singleton] at hl
  subst hl
  simp [IST.label?] at hy

set_option maxHeartbeats 4000000 in
theorem cond_e3 (q : K) : ∀ l ∈ (e3 q).locals, ag3 l.2.2.label ∉ Gi ∧
    (Hq q).countLabel l.2.2.label = 1 ∧ (H3q q).countLabel l.2.2.label = 0 := by
  have : (e3 q).locals = [⟨_, _, IOA.toAmb k1L c1⟩, ⟨_, _, IOA.toAmb k2L c2⟩] := rfl
  rw [this]
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl
  · exact ⟨(by decide : ag3 k1L ∉ Gi), rfl, rfl⟩
  · exact ⟨(by decide : ag3 k2L ∉ Gi), rfl, rfl⟩

set_option maxHeartbeats 4000000 in
theorem cond_e4 (q : K) : ∀ l ∈ (e4 q).locals, ag3 l.2.2.label ∉ Gi ∧
    (H3q q).countLabel l.2.2.label = 1 ∧ (H4q q).countLabel l.2.2.label = 0 := by
  have : (e4 q).locals = [⟨_, _, IOA.toAmb jL cJ⟩] := rfl
  rw [this]
  intro l hl
  rw [List.mem_singleton] at hl
  subst hl
  exact ⟨(by decide : ag3 jL ∉ Gi), rfl, rfl⟩

/-! ### Positions -/

/-- the outcomes after *weak* in `Hq q`: `v2` no flaw; after the flaw `j` stays (`none`) or
exploits (`some 0`); `k1`: `none` report, `some 0` stay, `some 1` exploit; `k2`: `none` stay,
`some 0` report, `some 1` exploit -/
def v2 (q : K) : Path (Hq q) := .cons (.dec none) (.cons (.chn none) .here)
def v3 (q : K) : Path (Hq q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec none) (.cons (.dec none) .here)))
def v4 (q : K) : Path (Hq q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec none) (.cons (.dec (some 0)) .here)))
def v5 (q : K) : Path (Hq q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec none) (.cons (.dec (some 1)) .here)))
def v6 (q : K) : Path (Hq q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec (some 0)) (.cons (.dec (some 0)) .here)))
def v7 (q : K) : Path (Hq q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec (some 0)) (.cons (.dec none) .here)))
def v8 (q : K) : Path (Hq q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec (some 0)) (.cons (.dec (some 1)) .here)))

def w2 (q : K) : Path (H4q q) := .cons (.dec none) (.cons (.chn none) .here)
def w3 (q : K) : Path (H4q q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb none) (.cons (.amb none) .here)))
def w4 (q : K) : Path (H4q q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb none) (.cons (.amb (some 0)) .here)))
def w5 (q : K) : Path (H4q q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb none) (.cons (.amb (some 1)) .here)))
def w6 (q : K) : Path (H4q q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb (some 0)) (.cons (.amb (some 0)) .here)))
def w7 (q : K) : Path (H4q q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb (some 0)) (.cons (.amb none) .here)))
def w8 (q : K) : Path (H4q q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb (some 0)) (.cons (.amb (some 1)) .here)))

def x2 (q : K) : Path (topq q Xst) := .cons (.dec none) (.cons (.chn none) .here)
def x3 (q : K) : Path (topq q Xst) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb none) (.cons (.amb none) .here)))
def x4 (q : K) : Path (topq q Xst) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb none) (.cons (.amb (some 0)) .here)))
def x5 (q : K) : Path (topq q Xst) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb none) (.cons (.amb (some 1)) .here)))
def x6 (q : K) : Path (topq q Xst) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb (some 0)) (.cons (.amb (some 0)) .here)))
def x7 (q : K) : Path (topq q Xst) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb (some 0)) (.cons (.amb none) .here)))
def x8 (q : K) : Path (topq q Xst) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb (some 0)) (.cons (.amb (some 1)) .here)))

/-- Load and shoot with the probability node: the gun does not go off (`l2`); it fires
unloaded (`ls`) or loaded (`lh`) -/
def l2 (q : K) : Path (topq q X0) := .cons (.dec none) (.cons (.chn none) .here)
def ls (q : K) : Path (topq q X0) := .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb 0) .here))
def lh (q : K) : Path (topq q X0) := .cons (.dec none) (.cons (.chn (some 0)) (.cons (.amb 1) .here))

/-! ### The chain -/

/-- from a position `w` of `H4q q` back to `Hq q` (IOAci twice) and over `S'` to `topq q X0`
((ULI) three times, (Anon), (ICPs) twice, (IST)) -/
theorem chain (R : RF K) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hICP : R.ICPs) (hIST : R.IST)
    (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (w : Path (H4q q)) (x : Path (topq q Xst)) (v : Path (Hq q)) (l : Path (topq q X0))
    (hrb : ((w.relabelBack φ3).relabelBack φ2).relabelBack φ1 = x)
    (hx : (d2 q).back ICP.bk ((d3 q).back ICP.bk x) = (d1 q).back IST.bk l)
    (hv : (e3 q).back IOA.bk ((e4 q).back IOA.bk w) = v)
    (o1 : x.subtree.isOutcome = true) (o2 : ((d3 q).back ICP.bk x).subtree.isOutcome = true)
    (o0 : l.subtree.isOutcome = true)
    (o3 : w.subtree.isOutcome = true) (o4 : ((e4 q).back IOA.bk w).subtree.isOutcome = true) :
    R.Rb S3 ag3 (Hq q) ε' Gi v = R.Rb S' ag' (topq q X0) ε' Shoot.G l := by
  have a0 : R.Rb S' ag' (topq q Xst) ε' Shoot.G x = R.Rb S' ag' (topq q X0) ε' Shoot.G l := by
    have f3 := (hICP S' ag' (wfXdq q h0 h1) (wfXstq q h0 h1) (d3 q) ε' Shoot.G trivial x).1 o1
    have f2 := (hICP S' ag' (wfXsq q h0 h1) (wfXdq q h0 h1) (d2 q) ε' Shoot.G trivial
      ((d3 q).back ICP.bk x)).1 o2
    have f1 := (hIST S' ag' (wfXsq q h0 h1) (wfX0q q h0 h1) (d1 q) ε' Shoot.G (cond_d1 q) l).1 o0
    rw [hx] at f2
    rw [f3, f2, f1]
  have a1 : R.Rb S' (f0 ∘ ag') (topq q Xst) ε' Gi x = R.Rb S' ag' (topq q Xst) ε' Shoot.G x := by
    have := (hA S' ag' (topq q Xst) (wfXstq q h0 h1) ε' Shoot.G f0 f0_inj x).1
    rw [HookForce.image_G] at this
    exact this
  have a2 := (hL S' (.opt (.fin 0)) (f0 ∘ ag') ag1 (fun _ => rfl) (topq q Xst) (wfXstq q h0 h1)
    ε' Gi ((w.relabelBack φ3).relabelBack φ2)).1
  have a3 := (hL S1 (.opt (.fin 1)) ag1 ag2 (fun _ => rfl) ((topq q Xst).relabel φ1)
    (wfR1q q h0 h1) ε' Gi (w.relabelBack φ3)).1
  have a4 := (hL S2 (.opt (.fin 1)) ag2 ag3 (fun _ => rfl) (((topq q Xst).relabel φ1).relabel φ2)
    (wfR2q q h0 h1) ε' Gi w).1
  rw [hrb] at a2
  have a5 : R.Rb S3 ag3 (H4q q) ε' Gi w = R.Rb S' ag' (topq q X0) ε' Shoot.G l :=
    a4.trans (a3.trans (a2.trans (a1.trans a0)))
  have b4 := (hIOAci S3 ag3 (wfH3q q h0 h1) (wfH4q q h0 h1) (e4 q) ε' Gi (cond_e4 q) w).1 o3
  have b3 := (hIOAci S3 ag3 (wfHq q h0 h1) (wfH3q q h0 h1) (e3 q) ε' Gi (cond_e3 q)
    ((e4 q).back IOA.bk w)).1 o4
  rw [hv] at b3
  rw [← b3, ← b4]
  exact a5

end HookForceQ

open Examples RF.ShootIAT GSMlimit HookForce HookForceQ in
/-- **(H5, H6) The hook tree reduces to Load and shoot for every `q ∈ [0, 1]`.**  For every
responsibility function with (Anon), (ULI), (IOAci), (ICPs) and (IST), the engineer's backward
responsibility at each outcome after *weak* of the hook tree with the board `Hq q` equals that
of the shooter in Load and shoot preceded by a probability node `topq q X0` (the gun goes off
with probability `q` and may be loaded; the ambiguity is resolved after the shot): at `v2`
(no flaw) the value at "does not go off", at `v3`, `v4`, `v6` (no harm after the flaw) the value
at "fired, unloaded", at `v5`, `v7`, `v8` (harm) the value at "fired, loaded" -/
theorem hook_reduction_q (R : RF K) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hICP : R.ICPs)
    (hIST : R.IST) (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    R.Rb S3 ag3 (Hq q) ε' Gi (v2 q) = R.Rb S' ag' (topq q X0) ε' Shoot.G (l2 q) ∧
    R.Rb S3 ag3 (Hq q) ε' Gi (v3 q) = R.Rb S' ag' (topq q X0) ε' Shoot.G (ls q) ∧
    R.Rb S3 ag3 (Hq q) ε' Gi (v4 q) = R.Rb S' ag' (topq q X0) ε' Shoot.G (ls q) ∧
    R.Rb S3 ag3 (Hq q) ε' Gi (v6 q) = R.Rb S' ag' (topq q X0) ε' Shoot.G (ls q) ∧
    R.Rb S3 ag3 (Hq q) ε' Gi (v5 q) = R.Rb S' ag' (topq q X0) ε' Shoot.G (lh q) ∧
    R.Rb S3 ag3 (Hq q) ε' Gi (v7 q) = R.Rb S' ag' (topq q X0) ε' Shoot.G (lh q) ∧
    R.Rb S3 ag3 (Hq q) ε' Gi (v8 q) = R.Rb S' ag' (topq q X0) ε' Shoot.G (lh q) :=
  ⟨chain R hA hL hIOAci hICP hIST q h0 h1 (w2 q) (x2 q) _ _ rfl rfl rfl rfl rfl rfl rfl rfl,
    chain R hA hL hIOAci hICP hIST q h0 h1 (w3 q) (x3 q) _ _ rfl rfl rfl rfl rfl rfl rfl rfl,
    chain R hA hL hIOAci hICP hIST q h0 h1 (w4 q) (x4 q) _ _ rfl rfl rfl rfl rfl rfl rfl rfl,
    chain R hA hL hIOAci hICP hIST q h0 h1 (w6 q) (x6 q) _ _ rfl rfl rfl rfl rfl rfl rfl rfl,
    chain R hA hL hIOAci hICP hIST q h0 h1 (w5 q) (x5 q) _ _ rfl rfl rfl rfl rfl rfl rfl rfl,
    chain R hA hL hIOAci hICP hIST q h0 h1 (w7 q) (x7 q) _ _ rfl rfl rfl rfl rfl rfl rfl rfl,
    chain R hA hL hIOAci hICP hIST q h0 h1 (w8 q) (x8 q) _ _ rfl rfl rfl rfl rfl rfl rfl rfl⟩


namespace HookForceQ

open Examples RF.ShootIAT GSMlimit HookForceTB

/-! ### Carried to `Examples.Hook.TBK q` ((Reindex), (OCon), (Relabel), as in `HookForceTB`) -/

theorem wfB_pq' {S : Sig} {O : Type} (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (p : (Ix.opt (.fin 0)).T → K) (hp : p = pq q)
    (c : (Ix.opt (.fin 0)).T → GTree S O K) (hn : (c none).wfB = true)
    (hs : (c (some 0)).wfB = true) : (GTree.chance (.opt (.fin 0)) p c).wfB = true := by
  subst hp; exact wfB_pq q h0 h1 c hn hs

def Cr (q : K) : GTree Hook.SgB (Fin 9) K :=
  .chance (.opt (.fin 0)) (fun j => (![1 - q, q] : Fin 2 → K) (eC j))
    fun j => (![.outcome 2, Hook.JK] : Fin 2 → GTree Hook.SgB (Fin 9) K) (eC j)

def TBr (q : K) : GTree Hook.SgB (Fin 9) K := .decision 0 ![.outcome 1, Cr q]

def hR (q : K) : Ctx (SigHom.id Hook.SgB) Responsibility.Reindex (Hook.TBK q) (TBr q) :=
  Ctx.decision (S := Hook.SgB) (S' := Hook.SgB) (O := Fin 9) (φ := SigHom.id Hook.SgB)
    (L := Responsibility.Reindex) 0 fun (b : Fin 2) =>
    match b with
    | 0 => Ctx.outcome 1
    | 1 => Ctx.here (Reindex.chn (.fin 1) (.opt (.fin 0)) eC ![1 - q, q] ![.outcome 2, Hook.JK])

abbrev TRq (q : K) : GTree HookForce.S3 Bool K := ((TBr q).mapO g9).relabel HookForceTB.φ

theorem hCp (q : K) : (fun j => (![1 - q, q] : Fin 2 → K) (eC j)) = pq q := by
  funext j; rcases j with _ | ⟨j⟩
  · rfl
  · fin_cases j; rfl

theorem hCr (q : K) :
    ((Cr q).mapO g9).relabel HookForceTB.φ = .chance (.opt (.fin 0)) (pq q) HookForce.chch := by
  show GTree.chance (.opt (.fin 0)) (fun j => (![1 - q, q] : Fin 2 → K) (eC j)) _ = _
  rw [hCp]
  exact congrArg _ (funext hCc)

theorem hTop (q : K) : ∀ b, (((![.outcome 1, Cr q] : Fin 2 → GTree Hook.SgB (Fin 9) K)
    (HookForceTB.φ.actBack (y := 0) b)).mapO g9).relabel HookForceTB.φ =
    b.elim (.chance (.opt (.fin 0)) (pq q) HookForce.chch) fun _ => .outcome false := by
  intro b; rcases b with _ | ⟨b⟩
  · exact hCr q
  · fin_cases b; rfl

theorem relabel_eq (q : K) : TRq q = Hq q :=
  congrArg (GTree.decision HookForce.iL) (funext (hTop q))

theorem cast_top (q : K) (x : Path ((Cr q).mapO g9 |>.relabel HookForceTB.φ)) :
    (Path.cons (t := TRq q) (.dec none) x).cast (relabel_eq q) =
      Path.cons (t := Hq q) (.dec none) (x.cast (hTop q none)) :=
  Path.cast_cons_dec (hTop q) (relabel_eq q) none x

theorem cast_chn (q : K) (j : (Ix.opt (.fin 0)).T)
    (x : Path (((![.outcome 2, Hook.JK] : Fin 2 → GTree Hook.SgB (Fin 9) K) (eC j)).mapO g9
      |>.relabel HookForceTB.φ)) :
    (Path.cons (t := ((Cr q).mapO g9).relabel HookForceTB.φ) (.chn j) x).cast (hTop q none) =
      Path.cons (t := .chance (.opt (.fin 0)) (pq q) HookForce.chch) (.chn j)
        (x.cast (hCc j)) :=
  cast_cons_chn (hCp q) hCc (hTop q none) j x

/-- the positions after *weak* in `TRq q` -/
def p2 (q : K) : Path (TRq q) := .cons (.dec none) (.cons (.chn none) .here)
def p3 (q : K) : Path (TRq q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec none) (.cons (.dec none) .here)))
def p4 (q : K) : Path (TRq q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec none) (.cons (.dec (some 0)) .here)))
def p5 (q : K) : Path (TRq q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec none) (.cons (.dec (some 1)) .here)))
def p6 (q : K) : Path (TRq q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec (some 0)) (.cons (.dec (some 0)) .here)))
def p7 (q : K) : Path (TRq q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec (some 0)) (.cons (.dec none) .here)))
def p8 (q : K) : Path (TRq q) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec (some 0)) (.cons (.dec (some 1)) .here)))

theorem cast2 (q : K) : (p2 q).cast (relabel_eq q) = v2 q := by
  refine (cast_top q _).trans ?_
  refine congrArg (Path.cons (t := Hq q) (.dec none)) ?_
  refine (cast_chn q none _).trans ?_
  exact congrArg _ (Path.cast_here _)

theorem cast3 (q : K) : (p3 q).cast (relabel_eq q) = v3 q := by
  refine (cast_top q _).trans ?_
  refine congrArg (Path.cons (t := Hq q) (.dec none)) ?_
  refine (cast_chn q (some 0) _).trans ?_
  refine congrArg (Path.cons (t := .chance (.opt (.fin 0)) (pq q) (HookForce.chch (K := K))) (.chn (some 0))) ?_
  refine (Path.cast_cons_dec (hJ (K := K)) (hCc (K := K) (some 0)) none _).trans ?_
  refine congrArg (Path.cons (t := HookForce.Jt (K := K)) (.dec none)) ?_
  exact (Path.cast_cons_dec (hK1 (K := K)) (hJ (K := K) none) none _).trans (congrArg _ (Path.cast_here _))

theorem cast4 (q : K) : (p4 q).cast (relabel_eq q) = v4 q := by
  refine (cast_top q _).trans ?_
  refine congrArg (Path.cons (t := Hq q) (.dec none)) ?_
  refine (cast_chn q (some 0) _).trans ?_
  refine congrArg (Path.cons (t := .chance (.opt (.fin 0)) (pq q) (HookForce.chch (K := K))) (.chn (some 0))) ?_
  refine (Path.cast_cons_dec (hJ (K := K)) (hCc (K := K) (some 0)) none _).trans ?_
  refine congrArg (Path.cons (t := HookForce.Jt (K := K)) (.dec none)) ?_
  exact (Path.cast_cons_dec (hK1 (K := K)) (hJ (K := K) none) (some 0) _).trans (congrArg _ (Path.cast_here _))

theorem cast5 (q : K) : (p5 q).cast (relabel_eq q) = v5 q := by
  refine (cast_top q _).trans ?_
  refine congrArg (Path.cons (t := Hq q) (.dec none)) ?_
  refine (cast_chn q (some 0) _).trans ?_
  refine congrArg (Path.cons (t := .chance (.opt (.fin 0)) (pq q) (HookForce.chch (K := K))) (.chn (some 0))) ?_
  refine (Path.cast_cons_dec (hJ (K := K)) (hCc (K := K) (some 0)) none _).trans ?_
  refine congrArg (Path.cons (t := HookForce.Jt (K := K)) (.dec none)) ?_
  exact (Path.cast_cons_dec (hK1 (K := K)) (hJ (K := K) none) (some 1) _).trans (congrArg _ (Path.cast_here _))

theorem cast6 (q : K) : (p6 q).cast (relabel_eq q) = v6 q := by
  refine (cast_top q _).trans ?_
  refine congrArg (Path.cons (t := Hq q) (.dec none)) ?_
  refine (cast_chn q (some 0) _).trans ?_
  refine congrArg (Path.cons (t := .chance (.opt (.fin 0)) (pq q) (HookForce.chch (K := K))) (.chn (some 0))) ?_
  refine (Path.cast_cons_dec (hJ (K := K)) (hCc (K := K) (some 0)) (some 0) _).trans ?_
  refine congrArg (Path.cons (t := HookForce.Jt (K := K)) (.dec (some 0))) ?_
  exact (Path.cast_cons_dec (hK2 (K := K)) (hJ (K := K) (some 0)) (some 0) _).trans (congrArg _ (Path.cast_here _))

theorem cast7 (q : K) : (p7 q).cast (relabel_eq q) = v7 q := by
  refine (cast_top q _).trans ?_
  refine congrArg (Path.cons (t := Hq q) (.dec none)) ?_
  refine (cast_chn q (some 0) _).trans ?_
  refine congrArg (Path.cons (t := .chance (.opt (.fin 0)) (pq q) (HookForce.chch (K := K))) (.chn (some 0))) ?_
  refine (Path.cast_cons_dec (hJ (K := K)) (hCc (K := K) (some 0)) (some 0) _).trans ?_
  refine congrArg (Path.cons (t := HookForce.Jt (K := K)) (.dec (some 0))) ?_
  exact (Path.cast_cons_dec (hK2 (K := K)) (hJ (K := K) (some 0)) none _).trans (congrArg _ (Path.cast_here _))

theorem cast8 (q : K) : (p8 q).cast (relabel_eq q) = v8 q := by
  refine (cast_top q _).trans ?_
  refine congrArg (Path.cons (t := Hq q) (.dec none)) ?_
  refine (cast_chn q (some 0) _).trans ?_
  refine congrArg (Path.cons (t := .chance (.opt (.fin 0)) (pq q) (HookForce.chch (K := K))) (.chn (some 0))) ?_
  refine (Path.cast_cons_dec (hJ (K := K)) (hCc (K := K) (some 0)) (some 0) _).trans ?_
  refine congrArg (Path.cons (t := HookForce.Jt (K := K)) (.dec (some 0))) ?_
  exact (Path.cast_cons_dec (hK2 (K := K)) (hJ (K := K) (some 0)) (some 1) _).trans (congrArg _ (Path.cast_here _))

theorem wfTBr (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (TBr q).WF := by
  have hc : (Cr q).wfB = true :=
    wfB_pq' q h0 h1 _ (hCp q) _ rfl rfl
  show (TBr q).wfB = true
  simp only [TBr, GTree.wfB, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun a _ => ?_, fun a _ => ?_⟩
  · fin_cases a
    · exact decide_eq_true rfl
    · exact decide_eq_true rfl
  · fin_cases a
    · rfl
    · exact hc

theorem wfM (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : ((TBr q).mapO g9).WF := by
  have hc : ((Cr q).mapO g9).wfB = true :=
    wfB_pq' q h0 h1 _ (hCp q) _ rfl rfl
  show GTree.wfB (GTree.decision _ _) = true
  simp only [GTree.wfB, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun a _ => ?_, fun a _ => ?_⟩
  · fin_cases a
    · exact decide_eq_true rfl
    · exact decide_eq_true rfl
  · fin_cases a
    · rfl
    · exact hc

/-- the chain from `Hq q` back to `TB q` -/
theorem transfer (R : RF K) (hRe : R.Reindex) (hO : R.OCon) (hRel : R.Relabel) (q : K)
    (h0 : 0 ≤ q) (h1 : q ≤ 1) (G : Finset (Fin 3))
    (p : Path (TRq q)) (w : Path (Hq q)) (hw : p.cast (relabel_eq q) = w) (v : Path (Hook.TBK q))
    (hv : (hR q).back Reindex.bk ((p.relabelBack HookForceTB.φ).mapOBack g9) = v)
    (ho : ((p.relabelBack HookForceTB.φ).mapOBack g9).subtree.isOutcome = true) :
    R.Rb HookForce.S3 HookForce.ag3 (Hq q) ε' G w =
      R.Rb Hook.SgB Hook.agB (Hook.TBK q) Hook.ε G v := by
  rw [← hw, ← R.Rb_cast HookForce.ag3 ε' G (relabel_eq q),
    (hRel Hook.SgB HookForce.S3 HookForceTB.φ φ_bij Hook.agB HookForce.ag3 hag ((TBr q).mapO g9)
      (wfM q h0 h1) ε' G _).1,
    (hO Hook.SgB Hook.agB (TBr q) (wfTBr q h0 h1) Hook.ε ε' g9 hg9 G _).1,
    (hRe Hook.SgB Hook.agB (Hook.wfTB q h0 h1) (wfTBr q h0 h1) (hR q) Hook.ε G trivial _).1 ho, hv]

end HookForceQ

open Examples RF.ShootIAT GSMlimit HookForce HookForceQ in
/-- **(H5, H6) on the hook tree `Examples.Hook.TBK q` itself**, for every `q ∈ [0, 1]`: with
(Reindex), (OCon), (Relabel), (Anon), (ULI), (IOAci), (ICPs), (IST), the engineer's value at
`v2` is Load and shoot's at "does not go off", at `v3`, `v4`, `v6` at "fired, unloaded", at
`v5`, `v7`, `v8` at "fired, loaded" (Load and shoot preceded by a probability node `q`) -/
theorem hook_reduction_q_TB (R : RF K) (hRe : R.Reindex) (hO : R.OCon) (hRel : R.Relabel)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hICP : R.ICPs) (hIST : R.IST)
    (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    R.Rb Hook.SgB Hook.agB (Hook.TBK q) Hook.ε Hook.Gi (Hook.v2K q) =
        R.Rb S' ag' (topq q X0) ε' Shoot.G (l2 q) ∧
    R.Rb Hook.SgB Hook.agB (Hook.TBK q) Hook.ε Hook.Gi (Hook.v3K q) =
        R.Rb S' ag' (topq q X0) ε' Shoot.G (ls q) ∧
    R.Rb Hook.SgB Hook.agB (Hook.TBK q) Hook.ε Hook.Gi (Hook.v4K q) =
        R.Rb S' ag' (topq q X0) ε' Shoot.G (ls q) ∧
    R.Rb Hook.SgB Hook.agB (Hook.TBK q) Hook.ε Hook.Gi (Hook.v6K q) =
        R.Rb S' ag' (topq q X0) ε' Shoot.G (ls q) ∧
    R.Rb Hook.SgB Hook.agB (Hook.TBK q) Hook.ε Hook.Gi (Hook.v5K q) =
        R.Rb S' ag' (topq q X0) ε' Shoot.G (lh q) ∧
    R.Rb Hook.SgB Hook.agB (Hook.TBK q) Hook.ε Hook.Gi (Hook.v7K q) =
        R.Rb S' ag' (topq q X0) ε' Shoot.G (lh q) ∧
    R.Rb Hook.SgB Hook.agB (Hook.TBK q) Hook.ε Hook.Gi (Hook.v8K q) =
        R.Rb S' ag' (topq q X0) ε' Shoot.G (lh q) := by
  obtain ⟨e2, e3, e4, e6, e5, e7, e8⟩ := hook_reduction_q R hA hL hIOAci hICP hIST q h0 h1
  have t := fun (p : Path (TRq q)) w hw v hv ho =>
    HookForceQ.transfer R hRe hO hRel q h0 h1 Hook.Gi p w hw v hv ho
  exact ⟨(t _ _ (cast2 q) (Hook.v2K q) rfl rfl).symm.trans e2, (t _ _ (cast3 q) (Hook.v3K q) rfl rfl).symm.trans e3,
    (t _ _ (cast4 q) (Hook.v4K q) rfl rfl).symm.trans e4, (t _ _ (cast6 q) (Hook.v6K q) rfl rfl).symm.trans e6,
    (t _ _ (cast5 q) (Hook.v5K q) rfl rfl).symm.trans e5, (t _ _ (cast7 q) (Hook.v7K q) rfl rfl).symm.trans e7,
    (t _ _ (cast8 q) (Hook.v8K q) rfl rfl).symm.trans e8⟩

end Responsibility

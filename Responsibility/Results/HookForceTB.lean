import Responsibility.Results.HookForce
import Responsibility.Examples.Hook

/-!
# The forced values on the hook tree of `Examples/Hook.lean`

`Results/HookForce.lean` proves the forcing at `q = 1` on a presentation `HookForce.H` of the
hook tree (labels built from the load-and-shoot signature, actions coded by `Option`, outcomes
collapsed to `Bool`).  Here the result is carried to the tree `Examples.Hook.TB 1` itself
(signature `SgB`, outcomes `Fin 9`), with three more invariance steps: (Reindex) puts the
probability-`0` branch of the chance node at `none`, (OCon) collapses the outcomes to their
membership in the event, and (Relabel) renames the labels and actions; the relabelled tree is
`HookForce.H` (`relabel_eq`).

* `hook_q1_engineer_TB`: every function with (Reindex), (OCon), (Relabel), (IATdec), (CFR),
  (Anon), (ULI), (IOAci), (ICPs), (IST), (IZP′) charges the engineer `1` at `v3`, `v4`, `v6` of
  `TB 1`.
* `hook_q1_no_GSM_NSR_TB`: with (GSM) and (NSR) these are inconsistent, on `TB 1`.
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace HookForceTB

open Examples RF.ShootIAT GSMlimit

/-! ### (Reindex): the zero branch to `none` -/

/-- `none` ↦ no flaw (`0`), `some 0` ↦ flaw (`1`) -/
def eC : (Ix.opt (.fin 0)).T ≃ (Ix.fin 1).T := Cumulation.NormDet.e1

def Cr : GTree Hook.SgB (Fin 9) K :=
  .chance (.opt (.fin 0)) (fun j => (![1 - 1, 1] : Fin 2 → K) (eC j))
    fun j => (![.outcome 2, Hook.JK] : Fin 2 → GTree Hook.SgB (Fin 9) K) (eC j)

def TBr : GTree Hook.SgB (Fin 9) K := .decision 0 ![.outcome 1, Cr]

def hR : Ctx (SigHom.id Hook.SgB) Responsibility.Reindex (Hook.TBK (1 : K)) TBr :=
  Ctx.decision (S := Hook.SgB) (S' := Hook.SgB) (O := Fin 9) (φ := SigHom.id Hook.SgB)
    (L := Responsibility.Reindex) 0 fun (b : Fin 2) =>
    match b with
    | 0 => Ctx.outcome 1
    | 1 => Ctx.here (Reindex.chn (.fin 1) (.opt (.fin 0)) eC ![1 - 1, 1] ![.outcome 2, Hook.JK])

/-! ### (OCon): outcomes collapsed -/

def g9 (o : Fin 9) : Bool := decide (Hook.ε o)
theorem hg9 : ∀ o, ε' (g9 o) ↔ Hook.ε o := fun _ => ⟨of_decide_eq_true, decide_eq_true⟩

/-! ### (Relabel): labels and actions renamed -/

/-- the engineer: strong (`0`) ↦ `some 0`, weak (`1`) ↦ `none` -/
def eI : Fin 2 ≃ Option (Fin 1) where
  toFun := ![some 0, none]
  invFun b := b.elim 1 fun _ => 0
  left_inv := by intro a; fin_cases a <;> rfl
  right_inv := by
    intro b
    cases b with
    | none => rfl
    | some b => fin_cases b; rfl
/-- `j`: stay (`0`) ↦ `none`, exploit (`1`) ↦ `some 0` -/
def eJ : Fin 2 ≃ Option (Fin 1) where
  toFun := ![none, some 0]
  invFun b := b.elim 0 fun _ => 1
  left_inv := by intro a; fin_cases a <;> rfl
  right_inv := by
    intro b
    cases b with
    | none => rfl
    | some b => fin_cases b; rfl
/-- `k` at `k1`: report ↦ `none`, stay ↦ `some 0`, exploit ↦ `some 1` -/
def eK1 : Fin 3 ≃ Option (Fin 2) where
  toFun := ![none, some 0, some 1]
  invFun b := b.elim 0 ![1, 2]
  left_inv := by intro a; fin_cases a <;> rfl
  right_inv := by
    intro b
    cases b with
    | none => rfl
    | some b => fin_cases b <;> rfl
/-- `k` at `k2`: report ↦ `some 0`, stay ↦ `none`, exploit ↦ `some 1` -/
def eK2 : Fin 3 ≃ Option (Fin 2) where
  toFun := ![some 0, none, some 1]
  invFun b := b.elim 1 ![0, 2]
  left_inv := by intro a; fin_cases a <;> rfl
  right_inv := by
    intro b
    cases b with
    | none => rfl
    | some b => fin_cases b <;> rfl

def φ : SigHom Hook.SgB HookForce.S3 where
  f := ![HookForce.iL, HookForce.jL, HookForce.k1L, HookForce.k2L]
  e := fun y => match y with
    | 0 => eI
    | 1 => eJ
    | 2 => eK1
    | 3 => eK2

theorem φ_bij : Function.Bijective φ.f := by
  constructor
  · intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)
  · intro y
    rcases y with _ | _ | _ | _ | x
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
    · exact x.elim0

theorem hag : ∀ y, HookForce.ag3 (φ.f y) = Hook.agB y := by decide

/-! ### The relabelled tree is `HookForce.H` -/

abbrev TR : GTree HookForce.S3 Bool K := (TBr.mapO g9).relabel φ

theorem hK1 : ∀ c, ((![.outcome 3, .outcome 4, .outcome 5] : Fin 3 → GTree Hook.SgB (Fin 9) K)
    (φ.actBack (y := 2) c) |>.mapO g9 |>.relabel φ) = HookForce.c1 c := by
  intro c; rcases c with _ | ⟨c⟩
  · rfl
  · fin_cases c <;> rfl

theorem hK2 : ∀ c, ((![.outcome 6, .outcome 7, .outcome 8] : Fin 3 → GTree Hook.SgB (Fin 9) K)
    (φ.actBack (y := 3) c) |>.mapO g9 |>.relabel φ) = HookForce.c2 c := by
  intro c; rcases c with _ | ⟨c⟩
  · rfl
  · fin_cases c <;> rfl

theorem hJ : ∀ a, ((![Hook.K1K, Hook.K2K] : Fin 2 → GTree Hook.SgB (Fin 9) K)
    (φ.actBack (y := 1) a) |>.mapO g9 |>.relabel φ) = HookForce.cJ2 a := by
  intro a; rcases a with _ | ⟨a⟩
  · exact congrArg (GTree.decision HookForce.k1L) (funext hK1)
  · fin_cases a
    exact congrArg (GTree.decision HookForce.k2L) (funext hK2)

theorem hJt : ((Hook.JK (K := K)).mapO g9).relabel φ = HookForce.Jt :=
  congrArg (GTree.decision HookForce.jL) (funext hJ)

theorem hCp : (fun j => (![1 - 1, 1] : Fin 2 → K) (eC j)) = HookForce.pz := by
  funext j; rcases j with _ | ⟨j⟩
  · show (1 : K) - 1 = 0
    norm_num
  · fin_cases j; rfl

theorem hCc : ∀ j, (((![.outcome 2, Hook.JK] : Fin 2 → GTree Hook.SgB (Fin 9) K) (eC j)).mapO g9).relabel φ =
    HookForce.chch j := by
  intro j; rcases j with _ | ⟨j⟩
  · rfl
  · fin_cases j; exact hJt

theorem hCr : ((Cr (K := K)).mapO g9).relabel φ = .chance (.opt (.fin 0)) HookForce.pz HookForce.chch := by
  show GTree.chance (.opt (.fin 0)) (fun j => (![1 - 1, 1] : Fin 2 → K) (eC j)) _ = _
  rw [hCp]
  exact congrArg _ (funext hCc)

theorem hTop : ∀ b, (((![.outcome 1, Cr] : Fin 2 → GTree Hook.SgB (Fin 9) K) (φ.actBack (y := 0) b)).mapO g9).relabel φ =
    b.elim (.chance (.opt (.fin 0)) HookForce.pz HookForce.chch) fun _ => .outcome false := by
  intro b; rcases b with _ | ⟨b⟩
  · exact hCr
  · fin_cases b; rfl

theorem relabel_eq : (TR (K := K)) = HookForce.H := congrArg (GTree.decision HookForce.iL) (funext hTop)

/-! ### Positions -/

theorem cast_cons_chn {S : Sig} {O : Type} {ι : Ix} {p p' : ι.T → K} {c c' : ι.T → GTree S O K}
    (hp : p = p') (hc : ∀ i, c i = c' i) (h : GTree.chance ι p c = GTree.chance ι p' c') (i : ι.T)
    (q : Path (c i)) :
    (Path.cons (t := .chance ι p c) (.chn i) q).cast h = Path.cons (.chn i) (q.cast (hc i)) := by
  subst hp
  have h' := funext hc
  subst h'
  rfl

/-- the positions weak, flaw, (stay, report) / (stay, stay) / (exploit, report), in `TR` -/
def p3 : Path (TR (K := K)) := .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec none) (.cons (.dec none) .here)))
def p4 : Path (TR (K := K)) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec none) (.cons (.dec (some 0)) .here)))
def p6 : Path (TR (K := K)) :=
  .cons (.dec none) (.cons (.chn (some 0)) (.cons (.dec (some 0)) (.cons (.dec (some 0)) .here)))

theorem cast_top (q : Path ((Cr (K := K)).mapO g9 |>.relabel φ)) :
    (Path.cons (t := TR (K := K)) (.dec none) q).cast relabel_eq =
      Path.cons (t := HookForce.H (K := K)) (.dec none) (q.cast ((hTop (K := K) none))) :=
  Path.cast_cons_dec (hTop (K := K)) relabel_eq none q

theorem cast_chn (q : Path (((Hook.JK (K := K)).mapO g9).relabel φ)) :
    (Path.cons (t := ((Cr (K := K)).mapO g9).relabel φ) (.chn (some 0)) q).cast ((hTop (K := K) none)) =
      Path.cons (t := .chance (.opt (.fin 0)) (HookForce.pz (K := K)) HookForce.chch) (.chn (some 0))
        (q.cast ((hCc (K := K) (some 0)))) :=
  cast_cons_chn (hCp (K := K)) (hCc (K := K)) ((hTop (K := K) none)) (some 0) q

theorem cast3 : (p3 (K := K)).cast relabel_eq = HookForce.v3 := by
  refine (cast_top _).trans ?_
  refine congrArg (Path.cons (t := HookForce.H (K := K)) (.dec none)) ?_
  refine (cast_chn _).trans ?_
  refine congrArg (Path.cons (t := .chance (.opt (.fin 0)) (HookForce.pz (K := K)) HookForce.chch) (.chn (some 0))) ?_
  refine (Path.cast_cons_dec (hJ (K := K)) ((hCc (K := K) (some 0))) none _).trans ?_
  refine congrArg (Path.cons (t := HookForce.Jt (K := K)) (.dec none)) ?_
  exact (Path.cast_cons_dec (hK1 (K := K)) ((hJ (K := K) none)) none _).trans (congrArg _ (Path.cast_here _))

theorem cast4 : (p4 (K := K)).cast relabel_eq = HookForce.v4 := by
  refine (cast_top _).trans ?_
  refine congrArg (Path.cons (t := HookForce.H (K := K)) (.dec none)) ?_
  refine (cast_chn _).trans ?_
  refine congrArg (Path.cons (t := .chance (.opt (.fin 0)) (HookForce.pz (K := K)) HookForce.chch) (.chn (some 0))) ?_
  refine (Path.cast_cons_dec (hJ (K := K)) ((hCc (K := K) (some 0))) none _).trans ?_
  refine congrArg (Path.cons (t := HookForce.Jt (K := K)) (.dec none)) ?_
  exact (Path.cast_cons_dec (hK1 (K := K)) ((hJ (K := K) none)) (some 0) _).trans (congrArg _ (Path.cast_here _))

theorem cast6 : (p6 (K := K)).cast relabel_eq = HookForce.v6 := by
  refine (cast_top _).trans ?_
  refine congrArg (Path.cons (t := HookForce.H (K := K)) (.dec none)) ?_
  refine (cast_chn _).trans ?_
  refine congrArg (Path.cons (t := .chance (.opt (.fin 0)) (HookForce.pz (K := K)) HookForce.chch) (.chn (some 0))) ?_
  refine (Path.cast_cons_dec (hJ (K := K)) ((hCc (K := K) (some 0))) (some 0) _).trans ?_
  refine congrArg (Path.cons (t := HookForce.Jt (K := K)) (.dec (some 0))) ?_
  exact (Path.cast_cons_dec (hK2 (K := K)) ((hJ (K := K) (some 0))) (some 0) _).trans (congrArg _ (Path.cast_here _))

theorem wfCr : (Cr (K := K)).WF := by
  refine GTree.wf_chance_iff.2 ⟨fun j => ?_, ?_, fun j => ?_⟩
  · rcases j with _ | j <;> simp [eC, Cumulation.NormDet.e1]
  · simp [eC, Cumulation.NormDet.e1, Ix.elems, List.finRange_succ]
  · rcases j with _ | j <;> rfl

theorem wfCrM : ((Cr (K := K)).mapO g9).WF := by
  refine GTree.wf_chance_iff.2 ⟨fun j => ?_, ?_, fun j => ?_⟩
  · rcases j with _ | j <;> simp [eC, Cumulation.NormDet.e1]
  · simp [eC, Cumulation.NormDet.e1, Ix.elems, List.finRange_succ]
  · rcases j with _ | j <;> rfl

theorem wfTBr : (TBr (K := K)).WF := by
  refine GTree.wf_decision_iff.2 ⟨fun a => ?_, fun a => ?_⟩
  · fin_cases a <;> rfl
  · fin_cases a
    · rfl
    · exact wfCr
theorem wfTB1 : (Hook.TBK (1 : K)).WF := Hook.wfTB 1 zero_le_one le_rfl
theorem wfM : ((TBr (K := K)).mapO g9).WF := by
  refine GTree.wf_decision_iff.2 ⟨fun a => ?_, fun a => ?_⟩
  · fin_cases a <;> rfl
  · fin_cases a
    · rfl
    · exact wfCrM

/-- the chain from `HookForce.H` back to `TB 1` -/
theorem transfer (R : RF K) (hRe : R.Reindex) (hO : R.OCon) (hRel : R.Relabel) (G : Finset (Fin 3))
    (p : Path TR) (w : Path HookForce.H) (hw : p.cast relabel_eq = w) (v : Path (Hook.TBK (1 : K)))
    (hv : hR.back Reindex.bk ((p.relabelBack φ).mapOBack g9) = v)
    (ho : ((p.relabelBack φ).mapOBack g9).subtree.isOutcome = true) :
    R.Rb HookForce.S3 HookForce.ag3 HookForce.H ε' G w =
      R.Rb Hook.SgB Hook.agB (Hook.TBK (1 : K)) Hook.ε G v := by
  rw [← hw, ← R.Rb_cast HookForce.ag3 ε' G relabel_eq,
    (hRel Hook.SgB HookForce.S3 φ φ_bij Hook.agB HookForce.ag3 hag (TBr.mapO g9) wfM ε' G _).1,
    (hO Hook.SgB Hook.agB TBr wfTBr Hook.ε ε' g9 hg9 G _).1,
    (hRe Hook.SgB Hook.agB wfTB1 wfTBr hR Hook.ε G trivial _).1 ho, hv]

end HookForceTB

open Examples RF.ShootIAT GSMlimit HookForceTB in
/-- **For `q = 1` the axioms force the engineer's value**, on the hook tree `TB 1` of
`Examples/Hook.lean`: `1` at `v3`, `v4`, `v6` -/
theorem hook_q1_engineer_TB (R : RF K) (hRe : R.Reindex) (hO : R.OCon) (hRel : R.Relabel)
    (hI : R.IATdec) (hC : R.CFR) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hICP : R.ICPs)
    (hIST : R.IST) (hZ : R.IZP') :
    R.Rb Hook.SgB Hook.agB (Hook.TBK (1 : K)) Hook.ε Hook.Gi (Hook.v3K 1) = 1 ∧
      R.Rb Hook.SgB Hook.agB (Hook.TBK (1 : K)) Hook.ε Hook.Gi (Hook.v4K 1) = 1 ∧
      R.Rb Hook.SgB Hook.agB (Hook.TBK (1 : K)) Hook.ε Hook.Gi (Hook.v6K 1) = 1 := by
  obtain ⟨h3, h4, h6⟩ := hook_q1_engineer R hO hRel hI hC hA hL hIOAci hICP hIST hZ
  exact ⟨(transfer R hRe hO hRel _ p3 _ cast3 _ rfl rfl).symm.trans h3,
    (transfer R hRe hO hRel _ p4 _ cast4 _ rfl rfl).symm.trans h4,
    (transfer R hRe hO hRel _ p6 _ cast6 _ rfl rfl).symm.trans h6⟩

open Examples in
/-- **the clash at `v6`, forced for `q = 1`, on `TB 1`**: no function has the axioms of
`hook_q1_engineer_TB`, (GSM) and (NSR) -/
theorem hook_q1_no_GSM_NSR_TB (R : RF K) (hRe : R.Reindex) (hO : R.OCon) (hRel : R.Relabel)
    (hI : R.IATdec) (hC : R.CFR) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hICP : R.ICPs)
    (hIST : R.IST) (hZ : R.IZP') (hG : R.GSM) (hN : R.NSR) : False := by
  have e := (hook_q1_engineer_TB R hRe hO hRel hI hC hA hL hIOAci hICP hIST hZ).2.2
  have g := (hG Hook.SgB Hook.agB (Hook.TBK (1 : K)) HookForceTB.wfTB1 Hook.ε Hook.Gi Hook.Gik
    (by decide) (Hook.v6K 1)).1
  have n := hN Hook.SgB Hook.agB (Hook.TBK (1 : K)) HookForceTB.wfTB1 Hook.ε Hook.Gik (Hook.complete_ik 1)
    Hook.σs (Hook.safe_ik 1) (Hook.v6K 1) rfl rfl
  rw [e, n] at g
  norm_num at g

end Responsibility

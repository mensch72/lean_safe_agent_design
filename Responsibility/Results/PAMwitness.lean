import Responsibility.Results.GSMlimit

/-!
# The (PAM) witness: a value forced before a deletion

The one-node tree of `one_node_two_safe` charges the stop action at least `1` for every
responsibility function with the load-and-shoot chain, (GSM), (IGC) and (IND).  In the
two-agent tree `V` (the (GSM) counterexample: `i` stops or hands over to `j`, who chooses
safely or badly) this is the pair's value at the outcome where `i` simply stops: it is forced
although no member did anything risky.

(PAM) carries this value to a tree to which the forcing argument does not apply.  The
witness tree `T` is `V` with a third action at `i`'s root that leads to a second copy of `j`'s
node, so that `j`'s label forms an information set of two nodes: neither (IOAci) (which needs
the converted node to be complete-information) nor (IND) (which needs the inner label to occur
once) can be used on `T`.  Variant 6 and its (GSM) closure charge the pair `0` at the stop
outcome (`odrsuw_witness_stop`, `odrsuw_g_witness_stop`).  Deleting the third action is a (CAM)
rewrite at the root, a complete-information node of a group member, and yields `V` up to the
names of the labels; (PAM) then demands at least `V`'s value before the deletion
(`pam_witness`).

In the prototype (`prototype/variant10.py`, `pam_witness`) the sub-self closure without the
deletion closure, which has (GSM), (IGC), (IND) and (IAT) on all tested instances, charges the
pair `0` at the stop outcome of `T` and `1` at that of `V`: it violates (PAM) on exactly this
pair, which is why variant 10 closes under deletions (and then charges `1` in both trees).
Whether (GSM), (IGC), (IND) and the chain alone force a positive value at the stop outcome
of `T` is not settled; that construction is evidence that they do not.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace PAMwit
open Examples RF.ShootIAT GSMlimit

/-- the signature with a third label (`none`, three actions) for the root of the witness
tree -/
abbrev ST : Sig := S''.addLabel (.opt (.opt (.fin 0)))
/-- the signature after the deletion: the root gets a fresh label with two actions -/
abbrev ST' : Sig := ST.addLabel (.opt (.fin 0))
abbrev φ₃ : SigHom S'' ST := S''.addLabelHom (.opt (.opt (.fin 0)))
abbrev φ₄ : SigHom ST ST' := ST.addLabelHom (.opt (.fin 0))

/-- the agents: the root belongs to `i` (`false`) -/
def agT : ST.Y → Bool := fun z => z.elim false ag''
def agT' : ST'.Y → Bool := fun z => z.elim (agT none) agT

/-- the children of the root: `none` (the action to be deleted) and `some none` (hand over)
lead to copies of `j`'s node, `some (some 0)` stops -/
def childT : (Ix.opt (.opt (.fin 0))).T → GTree ST Bool ℚ := fun a =>
  Option.elim a (J.relabel φ₃) fun b => Option.elim b (J.relabel φ₃) fun _ => .outcome false

/-- the witness tree -/
def T : GTree ST Bool ℚ := .decision none childT

/-- the tree after deleting the action `none` of the root -/
def T' : GTree ST' Bool ℚ :=
  .decision none fun i => (childT ((Equiv.refl _).symm (some i))).relabel φ₄

def lT : CAM (.opt (.fin 0)) T T' := CAM.remove (S := ST) none (Equiv.refl _) childT
def hT : Ctx (ST.addLabelHom (.opt (.fin 0))) (CAM (.opt (.fin 0))) T T' := .here lT

/-- the stop outcome before and after the deletion -/
def stopT : Path T := .cons (.dec (some (some 0))) .here
def stop' : Path T' := .cons (.dec (some 0)) .here
/-- the stop outcome of `V` and its liftings to the larger signatures -/
def ostop : Path (V (K := ℚ)) := .cons (.dec (some 0)) .here
def q₁ : Path ((V (K := ℚ)).relabel φ₃) := .cons (.dec (some 0)) .here
abbrev V₂ : GTree ST' Bool ℚ := (V.relabel φ₃).relabel φ₄
def q₂ : Path V₂ := .cons (.dec (some 0)) .here

theorem wfT : T.WF := by decide +kernel
theorem wfT' : T'.WF := by decide +kernel
theorem wfV₁ : ((V (K := ℚ)).relabel φ₃).WF := by decide +kernel
theorem cT : T.countLabel none = 1 := by decide +kernel
theorem back_stop : hT.back CAM.bk (Path.here.append stop') = stopT := rfl
theorem q₁_back : q₁.relabelBack φ₃ = ostop := by decide
theorem q₂_back : q₂.relabelBack φ₄ = q₁ := by decide

/-- the stop position of the one-node tree, mapped back to the hand-over tree -/
def vHstop : Path (TH (K := ℚ)) := .cons (.dec (some 0)) .here
theorem vHstop_back : hH.back IND.bk vstop = vHstop := rfl
def qφs : Path ((V (K := ℚ)).relabel φH) := .cons (.dec (some 0)) .here
theorem qφs_back : qφs.relabelBack φH = ostop := by decide
theorem qφs_cast : qφs.cast hVφ = vHstop :=
  (Path.cast_cons_dec hcV hVφ (some 0) .here).trans
    (congrArg (Path.cons (t := TH) (.dec (some 0))) (Path.cast_here _))

/-- the relabelling swapping the fresh root label with the label of `V`'s root -/
def ψw : SigHom ST' ST' where
  f := fun z => match z with
    | none => some (some (some none))
    | some (some (some none)) => none
    | z => z
  e := fun z => match z with
    | none => Equiv.refl _
    | some none => Equiv.refl _
    | some (some none) => Equiv.refl _
    | some (some (some none)) => Equiv.refl _
    | some (some (some (some x))) => x.elim0

theorem ψw_bij : Function.Bijective ψw.f := by
  have inv : Function.Involutive ψw.f := by
    intro z
    rcases z with _ | _ | _ | _ | x
    · rfl
    · rfl
    · rfl
    · rfl
    · exact x.elim0
  exact inv.bijective

theorem hagψ : ∀ y, agT' (ψw.f y) = agT' y := by
  intro y
  rcases y with _ | _ | _ | _ | x
  · rfl
  · rfl
  · rfl
  · rfl
  · exact x.elim0

theorem hJ (b : Fin 2) :
    ((((innerV (K := K)) b).relabel φ₃).relabel φ₄).relabel ψw = ((innerV b).relabel φ₃).relabel φ₄ := by
  fin_cases b <;> rfl

theorem hcT' (b : Option (Fin 1)) :
    ((childT ((Equiv.refl _).symm (some (ψw.actBack (y := none) b)))).relabel φ₄).relabel ψw =
      ((Option.elim (φ₃.actBack (y := some none) (φ₄.actBack (y := some (some none)) b)) J
        fun k => (other k).relabel φ₂).relabel φ₃).relabel φ₄ := by
  cases b with
  | none =>
    show GTree.decision (S := ST') (O := Bool) (some (some none))
        (fun b => (((innerV b).relabel φ₃).relabel φ₄).relabel ψw) =
      GTree.decision (some (some none)) (fun b => ((innerV b).relabel φ₃).relabel φ₄)
    exact congrArg _ (funext hJ)
  | some k => rfl

theorem hTψ : T'.relabel ψw = V₂ := congrArg _ (funext hcT')

def qψs : Path (T'.relabel ψw) := .cons (.dec (some 0)) .here
theorem qψs_back : qψs.relabelBack ψw = stop' := by decide
theorem qψs_cast : qψs.cast hTψ = q₂ :=
  (Path.cast_cons_dec hcT' hTψ (some 0) .here).trans
    (congrArg (Path.cons (t := V₂) (.dec (some 0))) (Path.cast_here _))

/-- variant 6 charges the pair nothing at the stop outcome of the witness tree -/
theorem odrsuw_witness_stop : (odrsuw (ownerInfos ℚ)).Rb ST agT T ε' Finset.univ stopT = 0 := by
  decide +kernel

/-- and so does its (GSM) closure, variant 7, which lacks (IGC) -/
theorem odrsuw_g_witness_stop : (odrsuw_g (ownerInfos ℚ)).Rb ST agT T ε' Finset.univ stopT = 0 := by
  decide +kernel

end PAMwit

open Examples RF.ShootIAT GSMlimit PAMwit in
/-- The (PAM) witness: in the tree `T`, where `i` can stop, hand over to `j`, or take a third
action leading to another node of `j`'s information set, every responsibility function with
the load-and-shoot chain, (GSM), (IGC), (IND) and (PAM) charges the pair at least `1` at the
outcome where `i` stops.  Deleting the third action yields the (GSM) counterexample `V`, whose
stop outcome carries the forced value of the one-node tree (`one_node_two_safe`, read backwards
through (IND), (Relabel) and (IGC)), and (PAM) forbids the deletion to raise the value. -/
theorem pam_witness (R : RF ℚ) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hC : R.CFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM) (hIGC : R.IGC) (hIND : R.IND)
    (hP : R.PAM) : 1 ≤ R.Rb ST agT T ε' Finset.univ stopT := by
  have e9 := (one_node_two_safe R hO hRel hI hC hA hL hIOAci hG hIGC hIND).2
  -- (IND) backwards: the stop outcome of the hand-over tree
  have e10 : 1 ≤ R.Rb SgH agH TH ε' Finset.univ vHstop := by
    have := (hIND INDfail.Sg 0 (.fin 0) agH wfTH wfTH' hH ε' Finset.univ rfl cH1 cH2 cH3 cH4 cH5
      vstop).1 rfl
    rw [vHstop_back] at this
    rw [← this]
    exact e9
  -- (Relabel) backwards: the two-agent tree with `j` replaced by `i`
  have e11 : 1 ≤ R.Rb S'' (fun y => if ag'' y = true then false else ag'' y) V ε' Finset.univ
      ostop := by
    have := (hRel S'' SgH φH φH_bij _ agH hagφ V wfV ε' Finset.univ qφs).1
    rw [qφs_back, R.Rb_cast agH ε' Finset.univ hVφ qφs, qφs_cast] at this
    rw [← this]
    exact e10
  -- (IGC) backwards
  have e12 : 1 ≤ R.Rb S'' ag'' V ε' Finset.univ ostop := by
    rw [← (hIGC S'' ag'' V wfV ε' Finset.univ false true (Finset.mem_univ _) (Finset.mem_univ _)
      ostop).1]
    exact e11
  -- (ULI) twice: `V` over the signature of the deleted tree
  have e13 : 1 ≤ R.Rb ST agT (V.relabel φ₃) ε' Finset.univ q₁ := by
    rw [(hL S'' (.opt (.opt (.fin 0))) ag'' agT (fun _ => rfl) V wfV ε' Finset.univ q₁).1, q₁_back]
    exact e12
  have e14 : 1 ≤ R.Rb ST' agT' V₂ ε' Finset.univ q₂ := by
    rw [(hL ST (.opt (.fin 0)) agT agT' (fun _ => rfl) (V.relabel φ₃) wfV₁ ε' Finset.univ q₂).1,
      q₂_back]
    exact e13
  -- (Relabel): the deleted tree is `V` up to the names of the labels
  have e15 : 1 ≤ R.Rb ST' agT' T' ε' Finset.univ stop' := by
    have := (hRel ST' ST' ψw ψw_bij agT' agT' hagψ T' wfT' ε' Finset.univ qψs).1
    rw [qψs_back, R.Rb_cast agT' ε' Finset.univ hTψ qψs, qψs_cast] at this
    rw [← this]
    exact e14
  -- (PAM): the deletion cannot have raised the value
  have e16 := hP ST (.opt (.fin 0)) agT none wfT wfT' hT ε' Finset.univ .here rfl rfl
    (Finset.mem_univ _) cT stop' rfl
  rw [back_stop] at e16
  exact e15.trans e16

end Responsibility

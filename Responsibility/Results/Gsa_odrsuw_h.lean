import Responsibility.Results.OrbitA7
import Responsibility.Results.INDclosureChain
import Responsibility.Results.Sweep12B

/-!
# Variants 10 and 10h fail (GSApgr); 10h fails (GSA)

`i` either takes the safe `s2` or goes on to `j`, who takes the safe `s1` or the bad `b`.  Both
nodes are complete-information nodes, so the pair `{i, j}` has perfect group recall.

* Each member alone is charged `0` at `s2`: the class of `Results/OrbitA7.lean` (one
  complete-information label of the group, two actions, no ambiguity) has variant 10 equal to
  variant 6 (`OrbitA.odrsuw_h_val_eq_odrsuw_C`), and variant 6 charges neither member (for `i` the
  choice `s2` is safe, `j` does not act on the path); 10h lies below 10.
* The pair is charged `1`: in its orbit (IGC) makes `j`'s node `i`'s, (IND) merges the two nodes
  into one node `{s1, b, s2}`, a renaming permutes its actions, and the (IND) unmerger splits it
  the other way, `s1 | go → (s2 | b)`; the inner node is handed to a new agent and (GSM) returns to
  the outer node's owner, who took the risky "go" while `s1` was safe (the one-node tree of §6.2:
  every action of `{s1, s2, b}` is charged `1`).

So `{i, j}` gets `1 > 0 + 0` at `s2`: **10 GSApgr ✗** `odrsuw_h_not_GSApgr`, **10h GSApgr ✗**
`odrspuw_h_not_GSApgr`, and so **10h GSA ✗** `odrspuw_h_not_GSA`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.GsaHier

/-- the base label `0`: `j`'s node (`0` = `s1`, `1` = `b`) -/
abbrev B : Sig := { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 1 }
/-- `none`: `i`'s node (`none` = go on, `some 0` = `s2`) -/
abbrev S1 : Sig := B.addLabel (.opt (.fin 0))
/-- `none`: the merged node -/
abbrev D : Sig := S1.addLabel (.sum (B.act 0) (.fin 0))

abbrev ψ : SigHom S1 D := S1.addLabelHom (.sum (B.act 0) (.fin 0))

/-- outcomes `0` = `s1`, `1` = `b`, `2` = `s2` -/
def ε (o : Fin 3) : Prop := o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))

def ag : S1.Y → Fin 2 := fun z => z.elim 0 fun _ => 1
def Gi : Finset (Fin 2) := {0}
def Gj : Finset (Fin 2) := {1}

def innerJ : (B.act 0).T → GTree S1 (Fin 3) ℚ := ![.outcome 0, .outcome 1]
def otherJ : (Ix.fin 0).T → GTree S1 (Fin 3) ℚ := fun _ => .outcome 2

/-- `i` (`none`): go on (`none`) to `j`'s node, or `s2` -/
abbrev T : GTree S1 (Fin 3) ℚ := .decision none fun a => Option.elim a (.decision (some 0) innerJ) otherJ

/-- `s2` -/
def p : Path T := .cons (.dec (some 0)) .here

theorem wf : T.WF := by decide +kernel

/-! ### The members alone -/

theorem val_i : (odrsuw_h ℚ).Rb S1 ag T ε Gi p = 0 := by
  have e := OrbitA.odrsuw_h_val_eq_odrsuw_C (c := Config.mk S1 ag T ε Gi p false) wf (by decide)
    (by unfold OrbitB.CIm; decide) (by unfold OrbitA.OneMulti; decide)
    (by unfold OrbitA.TwoG; decide)
  rw [Config.val_mk_false, Config.val_mk_false] at e
  rw [e]
  decide +kernel

theorem val_j : (odrsuw_h ℚ).Rb S1 ag T ε Gj p = 0 := by
  have e := OrbitA.odrsuw_h_val_eq_odrsuw_C (c := Config.mk S1 ag T ε Gj p false) wf (by decide)
    (by unfold OrbitB.CIm; decide) (by unfold OrbitA.OneMulti; decide)
    (by unfold OrbitA.TwoG; decide)
  rw [Config.val_mk_false, Config.val_mk_false] at e
  rw [e]
  decide +kernel

/-! ### The pair: merge, permute, split the other way -/

/-- `j` replaced by `i` (the (IGC) move) -/
def ag₁ : S1.Y → Fin 2 := fun y => if ag y = 1 then 0 else ag y
def agm : D.Y → Fin 2 := fun z => z.elim (ag₁ none) ag₁

/-- the merged node: `inl 0` = `s1`, `inl 1` = `b`, `inr 0` = `s2` -/
abbrev Tm : GTree D (Fin 3) ℚ :=
  .decision none fun j => Sum.elim (fun c => (innerJ c).relabel ψ) (fun i => (otherJ i).relabel ψ) j
def hm : Ctx ψ (Responsibility.IND (S := B) 0 (.fin 0)) T Tm := .here (IND.merge innerJ otherJ)

/-- the split the other way: `s1` as the outer node's other action, `{s2, b}` the inner node -/
def innerU : (B.act 0).T → GTree S1 (Fin 3) ℚ := ![.outcome 2, .outcome 1]
def otherU : (Ix.fin 0).T → GTree S1 (Fin 3) ℚ := fun _ => .outcome 0
abbrev U : GTree S1 (Fin 3) ℚ := .decision none fun a => Option.elim a (.decision (some 0) innerU) otherU
abbrev Um : GTree D (Fin 3) ℚ :=
  .decision none fun j => Sum.elim (fun c => (innerU c).relabel ψ) (fun i => (otherU i).relabel ψ) j
def hu : Ctx ψ (Responsibility.IND (S := B) 0 (.fin 0)) U Um := .here (IND.merge innerU otherU)

/-- swapping `inl 0` (`s1`) and `inr 0` (`s2`) -/
def σ : (Ix.sum (B.act 0) (.fin 0)).T ≃ (Ix.sum (B.act 0) (.fin 0)).T where
  toFun := Sum.elim ![Sum.inr (0 : Fin 1), Sum.inl (1 : Fin 2)] ![Sum.inl (0 : Fin 2)]
  invFun := Sum.elim ![Sum.inr (0 : Fin 1), Sum.inl (1 : Fin 2)] ![Sum.inl (0 : Fin 2)]
  left_inv := fun b => by revert b; decide
  right_inv := fun b => by revert b; decide

def isoM : TIso (permHom S1 _ σ) id Tm Um :=
  TIso.decision (φ := permHom S1 _ σ) (g := id) none fun b =>
    match (b : Fin 2 ⊕ Fin 1) with
    | Sum.inl 0 => .outcome 2
    | Sum.inl 1 => .outcome 1
    | Sum.inr 0 => .outcome 0

/-- `s2` in the merged tree and in the permuted one -/
def qm : Path Tm := .cons (.dec (Sum.inr (0 : Fin 1))) .here
def qu : Path Um := .cons (.dec (Sum.inl (0 : Fin 2))) .here

theorem back_qm : hm.back IND.bk qm = p := rfl
theorem isoM_back : isoM.back qu = qm := by decide
theorem back_qu : hu.back IND.bk qu = .cons (.dec none) (.cons (.dec (0 : Fin 2)) .here) := rfl

theorem wfm : Tm.WF := by decide +kernel
theorem wfU : U.WF := by decide +kernel
theorem wfUm : Um.WF := by decide +kernel

/-- the inner node of the new split handed to a new agent `2` -/
def agU2 : S1.Y → Fin 3 := fun z => z.elim 0 fun _ => 2
def G2 : Finset (Fin 3) := {0, 2}
def Hk : Finset (Fin 3) := {0}

theorem hm2 : ∀ y, ag₁ y ∈ Gi ∪ Gj ↔ agU2 y ∈ G2 := by decide

theorem deriv : Deriv (Config.mk S1 ag T ε (Gi ∪ Gj) p false)
    (Config.mk S1 agU2 U ε Hk (.cons (.dec none) (.cons (.dec (0 : Fin 2)) .here)) false) := by
  have s1 := OrbitStep.eq (EqStep.igc S1 ag T wf ε (Gi ∪ Gj) 0 1 (by decide) (by decide) p false)
  have s2 := OrbitStep.eq (EqStep.ind B 0 (.fin 0) ag₁ T Tm wf wfm hm ε (Gi ∪ Gj) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) qm rfl)
  have s3 := OrbitStep.eq (EqStep.iso D D (permHom S1 _ σ) (permHom_injective σ) id agm agm
    (fun _ => rfl) Tm Um isoM wfm ε ε (fun _ => Iff.rfl) (Gi ∪ Gj) qu false)
  have s4 := OrbitStep.eq' (EqStep.ind B 0 (.fin 0) ag₁ U Um wfU wfUm hu ε (Gi ∪ Gj) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) qu rfl)
  have s5 := OrbitStep.eq (EqStep.own S1 ag₁ agU2 U ε (Gi ∪ Gj) G2 hm2
    (hu.back IND.bk qu) false)
  have s6 := OrbitStep.sub S1 agU2 U wfU ε G2 Hk (by decide) (hu.back IND.bk qu) false
  rw [back_qm] at s2
  rw [isoM_back] at s3
  rw [back_qu] at s4 s5 s6
  exact (Deriv.single s1).trans ((Deriv.single s2).trans ((Deriv.single s3).trans
    ((Deriv.single s4).trans ((Deriv.single s5).trans (Deriv.single s6)))))

theorem Rb_odrsuw_U : (odrsuw (ownerInfos ℚ)).Rb S1 agU2 U ε Hk (.cons (.dec none) (.cons (.dec (0 : Fin 2)) .here)) = 1 := by
  decide +kernel

theorem Rb_odrspuw_U : (odrspuw (ownerInfos ℚ)).Rb S1 agU2 U ε Hk (.cons (.dec none) (.cons (.dec (0 : Fin 2)) .here)) = 1 := by
  decide +kernel

theorem val_ij : 1 ≤ (odrsuw_h ℚ).Rb S1 ag T ε (Gi ∪ Gj) p := by
  have X := OrbitB.le_odrsuw_h_of_deriv deriv
  rw [Config.val_mk_false, Config.val_mk_false, Rb_odrsuw_U] at X
  exact X

theorem val_ij_h : 1 ≤ (odrspuw_h ℚ).Rb S1 ag T ε (Gi ∪ Gj) p := by
  have X := OrbitB.le_odrspuw_h_of_deriv deriv
  rw [Config.val_mk_false, Config.val_mk_false, Rb_odrspuw_U] at X
  exact X

theorem pgr : T.PerfectGroupRecall ag (Gi ∪ Gj) :=
  GTree.perfectGroupRecall_of_ci ag _ fun z _ => by revert z; decide

end Examples.GsaHier

open Examples.GsaHier in
/-- **variant 10 fails (GSApgr)** -/
theorem odrsuw_h_not_GSApgr : ¬ (odrsuw_h ℚ).GSApgr := by
  intro h
  have e := (h S1 ag T wf ε Gi Gj pgr p).1
  have := val_ij
  rw [val_i, val_j] at e
  linarith

open Examples.GsaHier in
/-- **variant 10h fails (GSApgr)** -/
theorem odrspuw_h_not_GSApgr : ¬ (odrspuw_h ℚ).GSApgr := by
  intro h
  have e := (h S1 ag T wf ε Gi Gj pgr p).1
  have hi := (odrspuw_h_le_odrsuw_h (Config.mk S1 ag T ε Gi p false) wf).trans (le_of_eq val_i)
  have hj := (odrspuw_h_le_odrsuw_h (Config.mk S1 ag T ε Gj p false) wf).trans (le_of_eq val_j)
  change (odrspuw_h ℚ).Rb S1 ag T ε Gi p ≤ 0 at hi
  change (odrspuw_h ℚ).Rb S1 ag T ε Gj p ≤ 0 at hj
  have := val_ij_h
  linarith

/-- **variant 10h fails (GSA)** -/
theorem odrspuw_h_not_GSA : ¬ (odrspuw_h ℚ).GSA := fun h => odrspuw_h_not_GSApgr (RF.GSA_GSApgr _ h)

end Responsibility

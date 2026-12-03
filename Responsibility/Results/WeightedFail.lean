import Responsibility.Results.WeightedAgree
import Responsibility.Results.Interior

/-!
# Failures of eodpsuw.t (`eodpsuw_t`) and eodpsuw (`eodpsuw`)

The p✗ entries of `paper_v2/WEIGHTED_CLASS.md` §4.3, as Lean theorems.  Three kinds of proof:

* **from the theorems already proved for eodpsuw.t**: (IGC) fails because eodpsuw.t has the
  chain, (GSM) and (NSR) version (b) (`no_chain_GSM_IGC_NSRdom`), hence (OwnOnly) fails
  ((OwnOnly) ⇒ (IGC)); (NSR) fails by `no_GSM_NSR`; (GPA) fails for every function with
  (UFR) (`Interior.not_GPA_of_UFR`); (NUR) fails because eodpsuw.t lies above eodpsuw, which
  fails it (`eodpsuw_not_NUR`).
* **by transfer** (`eodpsuw_t_eq_odrsuw_t_of_noChance`, `eodpsuw_t_eq_odrsuw_t_of_noChanceSplit`): the witness
  of odrsuw.t is a tree without a chance-split information set, so eodpsuw.t takes odrsuw.t's
  values there: (NSR) version (c) (`NSRweak.Ex3`, chance-free), (IZP) (`IZPatom`, a
  19-node tree found with the prototype; the two trees of the instance have no chance node
  with a label below two of its children).
* **by kernel computation on chance-free witnesses**: (GSA), (GA) (`GSAfail`, 11 nodes, found
  with the prototype; also for eodpsuw), (FCS) (the tree of `Results/FCS.lean`; also for
  eodpsuw).

(JFR) is `eodpsuw_t_not_JFR`, `eodpsuw_not_JFR` in `Results/Weighted.lean`.

| axiom | eodpsuw.t | eodpsuw |
|---|---|---|
| (OwnOnly) | `eodpsuw_t_not_OwnOnly` | holds (`eodpsuw_ownOnly`) |
| (IZP) | `eodpsuw_t_not_IZP` | p✓ |
| (IGC) | `eodpsuw_t_not_IGC` | holds (`eodpsuw_IGC`) |
| (GSA) | `eodpsuw_t_not_GSA` | `eodpsuw_not_GSA` |
| (GPA) | `eodpsuw_t_not_GPA` | `eodpsuw_not_GPA` |
| (GA) | `eodpsuw_t_not_GA` | `eodpsuw_not_GA` |
| (NUR) | `eodpsuw_t_not_NUR` | `eodpsuw_not_NUR` |
| (NSR) | `eodpsuw_t_not_NSR` | holds (`eodpsuw_NSR`) |
| (NSR) (c) | `eodpsuw_t_not_NSRmin` | p✓ |
| (FCS) | `eodpsuw_t_not_FCS` | `eodpsuw_not_FCS` |

The same witnesses give odrsuw.t's (IZP), (GSA), (GA), (FCS) failures (`odrsuw_t_not_IZP`,
`odrsuw_t_not_GSA`, `odrsuw_t_not_GA`, `odrsuw_t_not_FCS`), which were prototype evidence only.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### From the theorems -/

/-- eodpsuw.t fails (IGC): it has the chain, (GSM) and (NSR) version (b) -/
theorem eodpsuw_t_not_IGC : ¬ (eodpsuw_t ℚ).IGC := fun h =>
  no_chain_GSM_IGC_NSRdom (eodpsuw_t ℚ) eodpsuw_t_chain eodpsuw_t_GSM h eodpsuw_t_NSRdom

/-- eodpsuw.t fails (OwnOnly), which implies (IGC) -/
theorem eodpsuw_t_not_OwnOnly : ¬ (eodpsuw_t ℚ).OwnOnly := fun h => eodpsuw_t_not_IGC (by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact h S _ ag T ε G G (fun y => (own_iff_merge ag G hi hi' y).symm) p)

/-- eodpsuw.t fails (NSR) (by `no_GSM_NSR`) -/
theorem eodpsuw_t_not_NSR : ¬ (eodpsuw_t ℚ).NSR := fun h => by
  obtain ⟨hO, hRel, hI, hCFR, hA, hL, hIOAci⟩ := eodpsuw_t_chain
  exact no_GSM_NSR (eodpsuw_t ℚ) hO hRel hI hCFR hA hL hIOAci eodpsuw_t_GSM h

/-- (GPA) as printed fails for both (it fails for every function with (UFR)) -/
theorem eodpsuw_t_not_GPA : ¬ (eodpsuw_t ℚ).GPA := Interior.not_GPA_of_UFR eodpsuw_t_UFR
theorem eodpsuw_not_GPA : ¬ (eodpsuw (ownerInfos ℚ)).GPA := Interior.not_GPA_of_UFR eodpsuw_UFR

/-- eodpsuw.t fails (NUR): it lies above the nonnegative eodpsuw, which fails (NUR) -/
theorem eodpsuw_t_not_NUR : ¬ (eodpsuw_t ℚ).NUR := fun h => eodpsuw_not_NUR fun S ag T hT ε _ G => by
  obtain ⟨σ, hσ⟩ := h S ag T hT ε G
  exact ⟨σ, fun q hq hf => le_antisymm
    ((eodpsuw_le_eodpsuw_t S ag T ε G q).1.trans (hσ q hq hf).le) (Rb_eodpsuw_nonneg ownerInfo ag G ε q)⟩

open NSRweak in
/-- eodpsuw.t fails (NSR) version (c): on the chance-free witness `Ex3` it is odrsuw.t, which
lies above odrsuw.g, which charges `{i}` -/
theorem eodpsuw_t_not_NSRmin : ¬ (eodpsuw_t ℚ).NSRmin := fun h => by
  have hz : (eodpsuw_t ℚ).Rb Ex3.Sg Ex3.ag Ex3.T Ex3.ε Ex3.G Ex3.q = 0 :=
    h Ex3.Sg Ex3.ag Ex3.T Ex3.wf Ex3.ε Ex3.G Ex3.complete Ex3.σ Ex3.minSafe Ex3.q rfl Ex3.follows
  rw [(eodpsuw_t_eq_odrsuw_t_of_noChance Ex3.Sg Ex3.ag Ex3.T Ex3.wf (by decide) Ex3.ε Ex3.G Ex3.q).1] at hz
  have h1 := Ex3.one_le_Rb_odrsuw_g.trans (odrsuw_g_le_odrsuw_t Ex3.Sg Ex3.ag Ex3.T Ex3.ε Ex3.G Ex3.q).1
  rw [hz] at h1
  norm_num at h1

/-! ### (GSA) and (GA): a chance-free witness -/

namespace Examples.GSAfail

/-- labels `0` (`j`'s root), `1` (`i`'s information set `{d2, d7}`), `2` (`i` below `d2`),
`3` (`i` below `d7`); actions `0` = x, `1` = y -/
abbrev Sg : Sig := { Y := Fin 4, ys := [0, 1, 2, 3], mem_ys := by decide, act := fun _ => .fin 1 }

/-- agents: `0` is `i`, `1` is `j` -/
def ag : Sg.Y → Fin 2 := ![1, 0, 0, 0]

/-- `j` chooses between two copies of `i`'s information set; outcomes numbered as in the
prototype (`d1 … o11`) -/
def T : GTree Sg (Fin 12) K :=
  .decision 0 ![.decision 1 ![.outcome 3, .decision 2 ![.outcome 5, .outcome 6]],
    .decision 1 ![.decision 3 ![.outcome 9, .outcome 10], .outcome 11]]

def ε (o : Fin 12) : Prop := o = 5 ∨ o = 9 ∨ o = 11
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 5 ∨ o = 9 ∨ o = 11))

/-- `j` chose x, `i` y, then x: harm -/
def o5 : (Path (K := K)) (T (K := K)) := .cons (.dec 0) (.cons (.dec 1) (.cons (.dec 0) .here))

def Gi : Finset (Fin 2) := {0}
def Gj : Finset (Fin 2) := {1}

theorem wf : (T (K := K)).WF := rfl

theorem eodpsuw_i : (eodpsuw (ownerInfos ℚ)).Rb Sg ag T ε Gi o5 = 1 := by decide +kernel
theorem eodpsuw_j : (eodpsuw (ownerInfos ℚ)).Rb Sg ag T ε Gj o5 = 0 := by decide +kernel
theorem eodpsuw_ij : (eodpsuw (ownerInfos ℚ)).Rb Sg ag T ε (Gi ∪ Gj) o5 = 2 := by decide +kernel
theorem eodpsuw_t_i : (eodpsuw_t ℚ).Rb Sg ag T ε Gi o5 = 1 := by decide +kernel
theorem eodpsuw_t_j : (eodpsuw_t ℚ).Rb Sg ag T ε Gj o5 = 0 := by decide +kernel
theorem eodpsuw_t_ij : (eodpsuw_t ℚ).Rb Sg ag T ε (Gi ∪ Gj) o5 = 2 := by decide +kernel

theorem disj : Disjoint Gi Gj := by decide

end Examples.GSAfail

open Examples.GSAfail in
/-- a value of the union above the sum of the parts violates (GSA) -/
theorem not_GSA_of_values (R : RF K) (h1 : R.Rb Sg ag T ε Gi o5 = 1) (h2 : R.Rb Sg ag T ε Gj o5 = 0)
    (h3 : R.Rb Sg ag T ε (Gi ∪ Gj) o5 = 2) : ¬ R.GSA := fun h => by
  have := (h Sg ag T wf ε Gi Gj o5).1
  rw [h1, h2, h3] at this
  norm_num at this

open Examples.GSAfail in
theorem not_GA_of_values (R : RF K) (h1 : R.Rb Sg ag T ε Gi o5 = 1) (h2 : R.Rb Sg ag T ε Gj o5 = 0)
    (h3 : R.Rb Sg ag T ε (Gi ∪ Gj) o5 = 2) : ¬ R.GA := fun h => by
  have := (h Sg ag T wf ε Gi Gj disj o5).1
  rw [h1, h2, h3] at this
  norm_num at this

open Examples.GSAfail in
theorem eodpsuw_t_not_GSA : ¬ (eodpsuw_t ℚ).GSA := not_GSA_of_values _ eodpsuw_t_i eodpsuw_t_j eodpsuw_t_ij
open Examples.GSAfail in
theorem eodpsuw_t_not_GA : ¬ (eodpsuw_t ℚ).GA := not_GA_of_values _ eodpsuw_t_i eodpsuw_t_j eodpsuw_t_ij
open Examples.GSAfail in
theorem eodpsuw_not_GSA : ¬ (eodpsuw (ownerInfos ℚ)).GSA := not_GSA_of_values _ eodpsuw_i eodpsuw_j eodpsuw_ij
open Examples.GSAfail in
theorem eodpsuw_not_GA : ¬ (eodpsuw (ownerInfos ℚ)).GA := not_GA_of_values _ eodpsuw_i eodpsuw_j eodpsuw_ij

open Examples.GSAfail in
/-- and odrsuw.t (prototype evidence only before) -/
theorem odrsuw_t_not_GSA : ¬ (odrsuw_t ℚ).GSA := not_GSA_of_values _
  ((eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T wf (by decide) ε Gi o5).1.symm.trans eodpsuw_t_i)
  ((eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T wf (by decide) ε Gj o5).1.symm.trans eodpsuw_t_j)
  ((eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T wf (by decide) ε _ o5).1.symm.trans eodpsuw_t_ij)
open Examples.GSAfail in
theorem odrsuw_t_not_GA : ¬ (odrsuw_t ℚ).GA := not_GA_of_values _
  ((eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T wf (by decide) ε Gi o5).1.symm.trans eodpsuw_t_i)
  ((eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T wf (by decide) ε Gj o5).1.symm.trans eodpsuw_t_j)
  ((eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T wf (by decide) ε _ o5).1.symm.trans eodpsuw_t_ij)

/-! ### (FCS): the tree of `Results/FCS.lean` -/

namespace Examples.FCSfail'

/-- one agent; label `0` the outer node (`0` = go on, `1` = stop, bad), label `1` the inner
node (`0` = bad, `1` = good) -/
abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Unit := fun _ => ()

def T : GTree Sg (Fin 3) K := .decision 0 ![.decision 1 ![.outcome 0, .outcome 1], .outcome 2]

def ε (o : Fin 3) : Prop := o = 0 ∨ o = 2
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 2))

theorem wf : (T (K := K)).WF := rfl

theorem eodpsuw_t_eps : (eodpsuw_t ℚ).Rf Sg ag T ε {()} .here = 1 := by decide +kernel
theorem eodpsuw_t_compl : (eodpsuw_t ℚ).Rf Sg ag T (fun o => ¬ ε o) {()} .here = 0 := by decide +kernel
theorem eodpsuw_eps : (eodpsuw (ownerInfos ℚ)).Rf Sg ag T ε {()} .here = 1 := by decide +kernel
theorem eodpsuw_compl : (eodpsuw (ownerInfos ℚ)).Rf Sg ag T (fun o => ¬ ε o) {()} .here = 0 := by
  decide +kernel

end Examples.FCSfail'

open Examples.FCSfail' in
theorem not_FCS_of_values (R : RF K) (h1 : R.Rf Sg ag T ε {()} .here = 1)
    (h2 : R.Rf Sg ag T (fun o => ¬ ε o) {()} .here = 0) : ¬ R.FCS := fun h => by
  have e := h Sg ag T wf ε {()} .here
  rw [h1, h2] at e
  norm_num at e

open Examples.FCSfail' in
theorem eodpsuw_t_not_FCS : ¬ (eodpsuw_t ℚ).FCS := not_FCS_of_values _ eodpsuw_t_eps eodpsuw_t_compl
open Examples.FCSfail' in
theorem eodpsuw_not_FCS : ¬ (eodpsuw (ownerInfos ℚ)).FCS := not_FCS_of_values _ eodpsuw_eps eodpsuw_compl
open Examples.FCSfail' in
theorem odrsuw_t_not_FCS : ¬ (odrsuw_t ℚ).FCS := not_FCS_of_values _
  ((eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T wf (by decide) ε _ _).2.symm.trans eodpsuw_t_eps)
  ((eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T wf (by decide) _ _ _).2.symm.trans eodpsuw_t_compl)

/-! ### (IZP): a probability-`0` branch that joins two atoms -/

namespace Examples.IZPatom

/-- labels `0` (`j`'s root), `1` (`i`'s set `{d2, d10}`), `2` (`i`'s set `{d13}`, and the node
`zd` in the zero branch) -/
abbrev Sg : Sig := { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }

/-- agents: `0` is `i`, `1` is `j` -/
def ag : Sg.Y → Fin 2 := ![1, 0, 0]

/-- harm: outcomes `4, 7, 11, 12, 15` and `17` (the bad outcome of `zd`) -/
def ε (o : Fin 18) : Prop := o = 4 ∨ o = 7 ∨ o = 11 ∨ o = 12 ∨ o = 15 ∨ o = 17
instance : DecidablePred ε := fun o =>
  inferInstanceAs (Decidable (o = 4 ∨ o = 7 ∨ o = 11 ∨ o = 12 ∨ o = 15 ∨ o = 17))

def C3 : GTree Sg (Fin 18) K := .chance (.fin 1) ![1/2, 1/2] ![.outcome 4, .outcome 5]
/-- the node of label `2` in the zero branch -/
def zd : GTree Sg (Fin 18) K := .decision 2 ![.outcome 16, .outcome 17]
def pz : (Ix.opt (.fin 0)).T → K := fun j => Option.elim j 0 fun _ => 1
def zch : (Ix.opt (.fin 0)).T → GTree Sg (Fin 18) K := fun j => Option.elim j zd fun _ => .outcome 7
/-- the chance node with the zero branch, and without it -/
def ZU : GTree Sg (Fin 18) K := .chance (.opt (.fin 0)) pz zch
def Z1 : GTree Sg (Fin 18) K := .chance (.fin 0) (fun i => pz (some i)) fun i => zch (some i)
def C6U : GTree Sg (Fin 18) K := .chance (.fin 1) ![3/5, 2/5] ![ZU, .outcome 8]
def C61 : GTree Sg (Fin 18) K := .chance (.fin 1) ![3/5, 2/5] ![Z1, .outcome 8]
def D10 : GTree Sg (Fin 18) K := .decision 1 ![.outcome 11, .outcome 12]
def D13 : GTree Sg (Fin 18) K := .decision 2 ![.outcome 14, .outcome 15]
def C9 : GTree Sg (Fin 18) K := .chance (.fin 1) ![1/4, 3/4] ![D10, D13]
/-- the tree with the zero branch: in it, label `2` lies below label `1` (`zd` below `d2`) -/
def TU : GTree Sg (Fin 18) K := .decision 0 ![.decision 1 ![C3, C6U], C9]
/-- the tree without it: labels `1` and `2` are not nested -/
def T1 : GTree Sg (Fin 18) K := .decision 0 ![.decision 1 ![C3, C61], C9]

/-- the (IZP) derivation -/
def h : Ctx (SigHom.id Sg) Responsibility.IZP (TU (K := K)) T1 :=
  Ctx.decision (S := Sg) (S' := Sg) (O := Fin 18) (φ := SigHom.id Sg) (L := Responsibility.IZP) 0
    fun (b : Fin 2) =>
    match b with
    | 0 => Ctx.decision (S := Sg) (S' := Sg) (O := Fin 18) (φ := SigHom.id Sg)
        (L := Responsibility.IZP) 1 fun (b' : Fin 2) =>
        match b' with
        | 0 => Ctx.refl _ C3
        | 1 => Ctx.chance (S := Sg) (S' := Sg) (O := Fin 18) (φ := SigHom.id Sg)
            (L := Responsibility.IZP) (.fin 1) ![3/5, 2/5] fun (i : Fin 2) =>
            match i with
            | 0 => Ctx.here (IZP.zero (.fin 0) pz zch rfl)
            | 1 => Ctx.outcome 8
    | 1 => Ctx.refl _ C9

/-- `j` chose y, chance led to `d10`, `i` chose y there -/
def o12 : Path (T1 (K := K)) := .cons (.dec 1) (.cons (.chn 0) (.cons (.dec 1) .here))
def o12U : Path (TU (K := K)) := .cons (.dec 1) (.cons (.chn 0) (.cons (.dec 1) .here))

theorem back_o12 : h.back IZP.bk (o12 (K := K)) = o12U := rfl

theorem wfU : (TU (K := ℚ)).WF := by decide +kernel
theorem wf1 : (T1 (K := ℚ)).WF := by decide +kernel
theorem ncsU : (TU (K := ℚ)).noChanceSplit = true := by decide +kernel
theorem ncs1 : (T1 (K := ℚ)).noChanceSplit = true := by decide +kernel

theorem odrsuw_t_1 : (odrsuw_t ℚ).Rb Sg ag T1 ε Finset.univ o12 = 3/5 := by decide +kernel
theorem odrsuw_t_U : (odrsuw_t ℚ).Rb Sg ag TU ε Finset.univ o12U = 1/2 := by decide +kernel

theorem eodpsuw_t_1 : (eodpsuw_t ℚ).Rb Sg ag T1 ε Finset.univ o12 = 3/5 :=
  (eodpsuw_t_eq_odrsuw_t_of_noChanceSplit Sg ag T1 wf1 ncs1 ε _ _).1.trans odrsuw_t_1
theorem eodpsuw_t_U : (eodpsuw_t ℚ).Rb Sg ag TU ε Finset.univ o12U = 1/2 :=
  (eodpsuw_t_eq_odrsuw_t_of_noChanceSplit Sg ag TU wfU ncsU ε _ _).1.trans odrsuw_t_U

end Examples.IZPatom

open Examples.IZPatom in
theorem not_IZP_of_values (R : RF ℚ) (h1 : R.Rb Sg ag T1 ε Finset.univ o12 = 3/5)
    (h2 : R.Rb Sg ag TU ε Finset.univ o12U = 1/2) : ¬ R.IZP := fun hZ => by
  have e := (hZ Sg ag wfU wf1 h ε Finset.univ trivial o12).1 rfl
  rw [back_o12, h1, h2] at e
  norm_num at e

open Examples.IZPatom in
/-- odrsuw.t fails the unrestricted (IZP): the zero branch puts a node of label `2` below one
of label `1`, so `i`'s two labels form one atom; removing the branch splits it, more unions of
atoms are admitted, and the value of `{i, j}` at `o12` rises from `1/2` to `3/5` -/
theorem odrsuw_t_not_IZP : ¬ (odrsuw_t ℚ).IZP := not_IZP_of_values _ odrsuw_t_1 odrsuw_t_U

open Examples.IZPatom in
/-- and so does eodpsuw.t, which agrees with odrsuw.t on both trees -/
theorem eodpsuw_t_not_IZP : ¬ (eodpsuw_t ℚ).IZP := not_IZP_of_values _ eodpsuw_t_1 eodpsuw_t_U

end Responsibility

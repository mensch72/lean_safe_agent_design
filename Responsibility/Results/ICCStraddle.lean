import Responsibility.Results.ICCVerdicts

/-!
# (ICC), (ICCd), (ICP): counterexamples with an information set across the clone

The counterexamples of `Results/ICCVerdicts.lean` leave eodksuw.t, eodpsuw.tv, odquws, odquwns
(and eodksuw, eodksuw.v, eodksuw.tv, eodpsuw.v) with (ICC), and lbods with (ICCd) and (ICP), as the
prototype found no violation for them.  The trees below refute all of these; each places an
information set of the group across the cloned branch, so that the two copies of the branch
(resolved independently, (ICC)) or the fresh label of the copy (chosen independently, (ICCd),
(ICP)) let a scenario or a strategy combine what the merged tree keeps together.

One agent `0` (the group `{0}`), binary actions (`0` = `a`, `1` = `b`), outcomes `Bool`
(harm = `true`).  In every tree the root is `0`'s decision at label `0` between `a` (the rest of
the tree) and `b` (safe); `U`, `V` are `0`'s decisions at one label: `U` harms on `a`, `V` on `b`.

* **(ICC), `TS`:** `a` leads to a fair coin between a safe outcome and an ambiguity node with the
  possibilities `U` and `V` (one information set).  Cloning the ambiguity branch
  (`1/2 = 1/4 + 1/4`) lets a scenario resolve the copies differently (`U` in one, `V` in the
  other), so that every strategy at the shared label has positive risk below `a`:
  forward responsibility at the root rises from `0` to `1/4` for eodksuw, eodksuw.t (and their
  caps), eodpsuw.v, eodpsuw.tv and odquwns; odquws's `R_b` at the harm below `U` rises from `1` to
  `5/4`.
* **(ICCd), `TL`:** `a` leads to a fair coin between `U` and `V`; the copy of `U` gets a fresh
  label, which the group can set independently: lbods's guaranteed likelihood after `a` falls
  from `1/2` to `1/4`, and so does its forward responsibility at the root.
* **(ICP), `TW`:** `a` leads to a fair coin between an ambiguity node (possibilities `U` and a
  harm) and `V`; the copy of `U` with a fresh label lets the group avoid harm in the copy while
  playing safe in `V`: lbods's forward responsibility at the root falls from `1/2` to `0`.

All counterexamples are lifted to every ordered field (`…_K`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

namespace Examples.ICCst

open Examples.ICCex (S2 ag2 ε)

/-- one agent, three labels, binary actions (the distinct-label trees) -/
abbrev S3 : Sig where
  Y := Fin 3
  ys := [0, 1, 2]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

def ag3 : S3.Y → Fin 1 := fun _ => 0

/-- the merge of the fresh label `2` into label `1` -/
def φ3 : SigHom S3 S2 := ⟨![0, 1, 1], fun _ => Equiv.refl _⟩

theorem hag3 : ∀ y, ag2 (φ3.f y) = ag3 y := fun _ => rfl

section trees
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `U` (harm on `a`) and `V` (harm on `b`) at label `1` -/
def U : GTree S2 Bool K := .decision 1 ![.outcome true, .outcome false]
def V : GTree S2 Bool K := .decision 1 ![.outcome false, .outcome true]

def pH : (Ix.opt (.fin 0)).T → K := fun j => j.elim (1/2) fun _ => 1/2
def pH' : (Ix.opt (.opt (.fin 0))).T → K := fun j => j.elim (1/4) fun k => k.elim (1/4) fun i => pH (some i)

theorem hH : (1/4 : K) + 1/4 = pH none := by
  show (1/4 : K) + 1/4 = 1/2
  norm_num

/-! #### (ICC) -/

def AS : GTree S2 Bool K := .ambiguity (.fin 1) ![U, V]
def cS : (Ix.opt (.fin 0)).T → GTree S2 Bool K := fun j => j.elim AS fun _ => .outcome false

def TS : GTree S2 Bool K := .decision 0 ![.chance (.opt (.fin 0)) pH cS, .outcome false]
def TS' : GTree S2 Bool K := .decision 0 ![ICC.tgt (.fin 0) pH cS (1/4) (1/4), .outcome false]

def dS : Ctx (SigHom.id S2) ICC (TS (K := K)) TS' :=
  .decision 0 fun (b : Fin 2) => match b with
    | 0 => .here (.clone (.fin 0) pH cS (1/4) (1/4) hH)
    | 1 => .outcome false

/-- the root, and the harm below `U` in the first copy -/
def rS : Path (TS' (K := K)) := .here
def qS : Path (TS' (K := K)) := .cons (.dec 0) (.cons (.chn none) (.cons (.amb 0) (.cons (.dec 0) .here)))

/-! #### (ICCd) -/

def cL : (Ix.opt (.fin 0)).T → GTree S2 Bool K := fun j => j.elim U fun _ => V
def TL : GTree S2 Bool K := .decision 0 ![.chance (.opt (.fin 0)) pH cL, .outcome false]
def TL' : GTree S2 Bool K := .decision 0 ![ICC.tgt (.fin 0) pH cL (1/4) (1/4), .outcome false]
def dL : Ctx (SigHom.id S2) ICC (TL (K := K)) TL' :=
  .decision 0 fun (b : Fin 2) => match b with
    | 0 => .here (.clone (.fin 0) pH cL (1/4) (1/4) hH)
    | 1 => .outcome false

def U3 : GTree S3 Bool K := .decision 1 ![.outcome true, .outcome false]
def U3' : GTree S3 Bool K := .decision 2 ![.outcome true, .outcome false]
def V3 : GTree S3 Bool K := .decision 1 ![.outcome false, .outcome true]

def isoU : TIso φ3 id (U3 (K := K)) U :=
  .decision 1 fun (c : Fin 2) => match c with
    | 0 => .outcome true
    | 1 => .outcome false
def isoU' : TIso φ3 id (U3' (K := K)) U :=
  .decision 2 fun (c : Fin 2) => match c with
    | 0 => .outcome true
    | 1 => .outcome false
def isoV : TIso φ3 id (V3 (K := K)) V :=
  .decision 1 fun (c : Fin 2) => match c with
    | 0 => .outcome false
    | 1 => .outcome true

/-- the distinct-label tree: the copy of `U` has the fresh label `2` -/
def TL₁ : GTree S3 Bool K :=
  .decision 0 ![.chance (.opt (.opt (.fin 0))) pH' (fun j => j.elim U3 fun k => k.elim U3' fun _ => V3),
    .outcome false]
def mL : TIso φ3 id (TL₁ (K := K)) TL' :=
  .decision 0 fun (c : Fin 2) => match c with
    | 0 => .chance (.opt (.opt (.fin 0))) pH' fun j => match j with
      | none => isoU
      | some none => isoU'
      | some (some _) => isoV
    | 1 => .outcome false

def rL : Path (TL' (K := K)) := .here

/-! #### (ICP) -/

def cW : (Ix.fin 1).T → GTree S2 Bool K := ![U, .outcome true]
def AW : GTree S2 Bool K := .ambiguity (.fin 1) cW
def AW' : GTree S2 Bool K := .ambiguity (.opt (.fin 1)) fun j => j.elim (cW 0) cW
def TW : GTree S2 Bool K := .decision 0 ![.chance (.opt (.fin 0)) pH (fun j => j.elim AW fun _ => V), .outcome false]
def TW' : GTree S2 Bool K := .decision 0 ![.chance (.opt (.fin 0)) pH (fun j => j.elim AW' fun _ => V), .outcome false]

def ctxV : Ctx (SigHom.id S2) ICP (V (K := K)) V :=
  .decision 1 fun (c : Fin 2) => match c with
    | 0 => .outcome false
    | 1 => .outcome true

def dW : Ctx (SigHom.id S2) ICP (TW (K := K)) TW' :=
  .decision 0 fun (b : Fin 2) => match b with
    | 0 => .chance (.opt (.fin 0)) pH fun j => match j with
      | none => .here (.clone (.fin 1) cW 0)
      | some _ => ctxV
    | 1 => .outcome false

def AW₁ : GTree S3 Bool K := .ambiguity (.opt (.fin 1)) fun j => j.elim U3' ![U3, .outcome true]
def TW₁ : GTree S3 Bool K :=
  .decision 0 ![.chance (.opt (.fin 0)) pH (fun j => j.elim AW₁ fun _ => V3), .outcome false]
def mW : TIso φ3 id (TW₁ (K := K)) TW' :=
  .decision 0 fun (c : Fin 2) => match c with
    | 0 => .chance (.opt (.fin 0)) pH fun j => match j with
      | none => .ambiguity (.opt (.fin 1)) fun i => match i with
        | none => isoU'
        | some 0 => isoU
        | some 1 => .outcome true
      | some _ => isoV
    | 1 => .outcome false

def rW : Path (TW' (K := K)) := .here

end trees

/-! #### Well-formedness, freshness -/

theorem wfS : (TS (K := ℚ)).WF := by decide +kernel
theorem wfS' : (TS' (K := ℚ)).WF := by decide +kernel
theorem wfL : (TL (K := ℚ)).WF := by decide +kernel
theorem wfL' : (TL' (K := ℚ)).WF := by decide +kernel
theorem wfL₁ : (TL₁ (K := ℚ)).WF := by decide +kernel
theorem wfW : (TW (K := ℚ)).WF := by decide +kernel
theorem wfW' : (TW' (K := ℚ)).WF := by decide +kernel
theorem wfW₁ : (TW₁ (K := ℚ)).WF := by decide +kernel

theorem freshL : FreshB (mL (K := ℚ)) (dL.mark ICC.inCopy) = true := by decide +kernel
theorem freshW : FreshB (mW (K := ℚ)) (dW.mark ICP.inCopy) = true := by decide +kernel

/-! #### The values -/

section values
local notation "G0" => ({0} : Finset (Fin 1))

-- (ICC): forward responsibility at the root, `0` in the merged tree, `1/4` in the cloned tree
theorem Rf_eodksuw_S' : (eodksuw (ownerInfos ℚ)).Rf S2 ag2 TS' ε G0 rS = 1/4 := by decide +kernel
theorem Rf_eodksuw_S : (eodksuw (ownerInfos ℚ)).Rf S2 ag2 TS ε G0 (dS.back ICC.bk rS) = 0 := by decide +kernel
theorem Rf_eodksuw_t_S' : (eodksuw_t ℚ).Rf S2 ag2 TS' ε G0 rS = 1/4 := by decide +kernel
theorem Rf_eodksuw_t_S : (eodksuw_t ℚ).Rf S2 ag2 TS ε G0 (dS.back ICC.bk rS) = 0 := by decide +kernel
theorem Rf_eodpsuw_S' : (eodpsuw (ownerInfos ℚ)).Rf S2 ag2 TS' ε G0 rS = 1/4 := by decide +kernel
theorem Rf_eodpsuw_S : (eodpsuw (ownerInfos ℚ)).Rf S2 ag2 TS ε G0 (dS.back ICC.bk rS) = 0 := by decide +kernel
theorem Rf_eodpsuw_t_S' : (eodpsuw_t ℚ).Rf S2 ag2 TS' ε G0 rS = 1/4 := by decide +kernel
theorem Rf_eodpsuw_t_S : (eodpsuw_t ℚ).Rf S2 ag2 TS ε G0 (dS.back ICC.bk rS) = 0 := by decide +kernel
theorem Rf_odquwns_S' : (odquwns (ownerInfos ℚ)).Rf S2 ag2 TS' ε G0 rS = 1/4 := by decide +kernel
theorem Rf_odquwns_S : (odquwns (ownerInfos ℚ)).Rf S2 ag2 TS ε G0 (dS.back ICC.bk rS) = 0 := by decide +kernel
-- (ICC): odquws at the harm below `U`, `1` in the merged tree, `5/4` in the cloned tree
theorem Rb_odquws_S' : (odquws (ownerInfos ℚ)).Rb S2 ag2 TS' ε G0 qS = 5/4 := by decide +kernel
theorem Rb_odquws_S : (odquws (ownerInfos ℚ)).Rb S2 ag2 TS ε G0 (dS.back ICC.bk qS) = 1 := by decide +kernel

-- (ICCd): lbods at the root, `1/4` in the distinct-label tree, `1/2` in the merged tree
theorem Rf_lbods_L₁ : (lbods ℚ).Rf S3 ag3 TL₁ ε G0 (mL.back rL) = 1/4 := by decide +kernel
theorem Rf_lbods_L : (lbods ℚ).Rf S2 ag2 TL ε G0 (dL.back ICC.bk rL) = 1/2 := by decide +kernel

-- (ICP): lbods at the root, `0` in the distinct-label tree, `1/2` in the merged tree
theorem Rf_lbods_W₁ : (lbods ℚ).Rf S3 ag3 TW₁ ε G0 (mW.back rW) = 0 := by decide +kernel
theorem Rf_lbods_W : (lbods ℚ).Rf S2 ag2 TW ε G0 (dW.back ICP.bk rW) = 1/2 := by decide +kernel

end values

end Examples.ICCst

open Examples.ICCst
open Examples.ICCex (S2 ag2 ε)

/-! ### The refutations over `ℚ` -/

section refute
variable {R : RF ℚ}

theorem not_ICC_Sf (a b : ℚ) (hab : a ≠ b) (h1 : R.Rf S2 ag2 TS' ε {0} rS = a)
    (h2 : R.Rf S2 ag2 TS ε {0} (dS.back ICC.bk rS) = b) : ¬ R.ICC := fun hax =>
  hab (h1.symm.trans (((hax S2 ag2 wfS wfS' dS ε {0} trivial rS).2 rfl).trans h2))

theorem not_ICC_Sb (a b : ℚ) (hab : a ≠ b) (h1 : R.Rb S2 ag2 TS' ε {0} qS = a)
    (h2 : R.Rb S2 ag2 TS ε {0} (dS.back ICC.bk qS) = b) : ¬ R.ICC := fun hax =>
  hab (h1.symm.trans (((hax S2 ag2 wfS wfS' dS ε {0} trivial qS).1 rfl).trans h2))

theorem not_ICCd_L (a b : ℚ) (hab : a ≠ b) (h1 : R.Rf S3 ag3 TL₁ ε {0} (mL.back rL) = a)
    (h2 : R.Rf S2 ag2 TL ε {0} (dL.back ICC.bk rL) = b) : ¬ R.ICCd := fun hax =>
  hab (h1.symm.trans (((hax S2 S3 φ3 ag2 ag3 hag3 dL mL wfL wfL' wfL₁ rfl freshL ε {0} rL).2
    rfl).trans h2))

theorem not_ICP_W (a b : ℚ) (hab : a ≠ b) (h1 : R.Rf S3 ag3 TW₁ ε {0} (mW.back rW) = a)
    (h2 : R.Rf S2 ag2 TW ε {0} (dW.back ICP.bk rW) = b) : ¬ R.ICP := fun hax =>
  hab (h1.symm.trans (((hax S2 S3 φ3 ag2 ag3 hag3 dW mW wfW wfW' wfW₁ rfl freshW ε {0} rW).2
    rfl).trans h2))

end refute

theorem eodksuw_not_ICC : ¬ (eodksuw (ownerInfos ℚ)).ICC :=
  not_ICC_Sf _ _ (by norm_num) Rf_eodksuw_S' Rf_eodksuw_S
theorem eodksuw_t_not_ICC : ¬ (eodksuw_t ℚ).ICC :=
  not_ICC_Sf _ _ (by norm_num) Rf_eodksuw_t_S' Rf_eodksuw_t_S
theorem odquwns_not_ICC : ¬ (odquwns (ownerInfos ℚ)).ICC :=
  not_ICC_Sf _ _ (by norm_num) Rf_odquwns_S' Rf_odquwns_S
theorem odquws_not_ICC : ¬ (odquws (ownerInfos ℚ)).ICC :=
  not_ICC_Sb _ _ (by norm_num) Rb_odquws_S' Rb_odquws_S
theorem eodksuw_v_not_ICC : ¬ (eodksuw_v ℚ).ICC := not_ICC_Sf _ _ (by norm_num)
  (cap_val _ Rf_eodksuw_S' (by norm_num)) (cap_val _ Rf_eodksuw_S (by norm_num))
theorem eodksuw_tv_not_ICC : ¬ (eodksuw_tv ℚ).ICC := not_ICC_Sf _ _ (by norm_num)
  (cap_val _ Rf_eodksuw_t_S' (by norm_num)) (cap_val _ Rf_eodksuw_t_S (by norm_num))
theorem eodpsuw_v_not_ICC : ¬ (eodpsuw_v ℚ).ICC := not_ICC_Sf _ _ (by norm_num)
  (cap_val _ Rf_eodpsuw_S' (by norm_num)) (cap_val _ Rf_eodpsuw_S (by norm_num))
theorem eodpsuw_tv_not_ICC : ¬ (eodpsuw_tv ℚ).ICC := not_ICC_Sf _ _ (by norm_num)
  (cap_val _ Rf_eodpsuw_t_S' (by norm_num)) (cap_val _ Rf_eodpsuw_t_S (by norm_num))

theorem lbods_not_ICCd : ¬ (lbods ℚ).ICCd := not_ICCd_L _ _ (by norm_num) Rf_lbods_L₁ Rf_lbods_L
theorem lbods_not_ICP : ¬ (lbods ℚ).ICP := not_ICP_W _ _ (by norm_num) Rf_lbods_W₁ Rf_lbods_W

/-! ### … over every ordered field -/

section K
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

local notation "κ" => Rat.castHom K
local notation "hκ" => (castQ_strictMono (K := K))

theorem eodksuw_not_ICC_K : ¬ (eodksuw (ownerInfos K)).ICC :=
  RF.IsCast.not_icc (eodksuw_isCast κ hκ) hκ eodksuw_not_ICC
theorem eodksuw_t_not_ICC_K : ¬ (eodksuw_t K).ICC := RF.IsCast.not_icc (eodksuw_t_isCast κ hκ) hκ eodksuw_t_not_ICC
theorem odquwns_not_ICC_K : ¬ (odquwns (ownerInfos K)).ICC :=
  RF.IsCast.not_icc (odquwns_isCast κ hκ) hκ odquwns_not_ICC
theorem odquws_not_ICC_K : ¬ (odquws (ownerInfos K)).ICC :=
  RF.IsCast.not_icc (odquws_isCast κ hκ) hκ odquws_not_ICC
theorem eodksuw_v_not_ICC_K : ¬ (eodksuw_v K).ICC :=
  RF.IsCast.not_icc (RF.IsCast.cap castQ_monotone (eodksuw_isCast κ hκ)) hκ eodksuw_v_not_ICC
theorem eodksuw_tv_not_ICC_K : ¬ (eodksuw_tv K).ICC :=
  RF.IsCast.not_icc (RF.IsCast.cap castQ_monotone (eodksuw_t_isCast κ hκ)) hκ eodksuw_tv_not_ICC
theorem eodpsuw_v_not_ICC_K : ¬ (eodpsuw_v K).ICC :=
  RF.IsCast.not_icc (RF.IsCast.cap castQ_monotone (eodpsuw_isCast κ hκ)) hκ eodpsuw_v_not_ICC
theorem eodpsuw_tv_not_ICC_K : ¬ (eodpsuw_tv K).ICC :=
  RF.IsCast.not_icc (RF.IsCast.cap castQ_monotone (eodpsuw_t_isCast κ hκ)) hκ eodpsuw_tv_not_ICC

theorem lbods_not_ICCd_K : ¬ (lbods K).ICCd := RF.IsCast.not_iccd (lbods_isCast κ hκ) hκ lbods_not_ICCd
theorem lbods_not_ICP_K : ¬ (lbods K).ICP := RF.IsCast.not_icp (lbods_isCast κ hκ) hκ lbods_not_ICP

end K

end Responsibility

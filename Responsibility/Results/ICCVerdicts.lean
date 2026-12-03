import Responsibility.Results.ICC

/-!
# (ICC), (ICCd), (ICP): counterexamples

One agent `0` (the group `{0}`), binary actions (`0` = `x`, `1` = `y`), outcomes `Bool` (harm =
`true`).  The prototype (`prototype/icc.py`, `paper_v2/ICC.md`) finds no other violations among
the measures tested; the positive verdicts are not proved.

* **(ICC), the ambiguity tree `TE` (9 nodes):** `0` decides at label `0` between `x` (a fair coin:
  harm, or an ambiguity node with possibilities "harm" and `0`'s second decision at label `1`,
  `x` safe, `y` harmful) and `y` (safe).  Cloning the coin's ambiguity branch (`1/2 = 1/4 + 1/4`)
  gives the two copies of the ambiguity node *independent* resolutions: at the harm after `y` in
  the first copy, the scenario may resolve the second copy to "harm", which makes `x` at the root
  a risk of `1/4` more.  odrsuw, odrsuw.t, eodpsuw, eodpsuw.t: `R_b` rises from `3/2` to `7/4`
  (values above `1`, so the caps are unaffected).
* **(ICCd), the member tree `TB` (7 nodes):** a fair coin gives `0` one of two nodes of one
  information set, `d5` (both actions harm) and `d2` (only `y` harms).  The copy of `d5` with a
  fresh label is a node at which `0` knows that harm is sure: at its `y` outcome eodpsuw, eodksuw
  (and `.t`, `.v`, `.tv`) fall from `1/2` to `0`, odrsuw, odrsuw.t, odquws (3), odquwns (4) from
  `1` to `0`.  In the same instance eodpsuw.t *rises* at the original `d5`'s `y` outcome
  (`1/2 → 2/3`, `eodpsuw_t_ICCd_member_up`): both directions.  Cloning `d2` instead (`TC`), quwods (2)
  rises from `0` to `1` at the copy's harm.
* **(ICP), the ambiguity tree `TP`:** the same two nodes as possibilities of an ambiguity node;
  the copy of `d5` with a fresh label: all the measures above fall from `1` to `0` at its `y`
  outcome; the copy of `d2` (`TQ`): quwods (2) rises from `0` to `1`.

All counterexamples are lifted to every ordered field (`…_K`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

namespace Examples.ICCex

/-- one agent, two labels, binary actions -/
abbrev S2 : Sig where
  Y := Fin 2
  ys := [0, 1]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

/-- one agent, one label, binary actions -/
abbrev S1 : Sig where
  Y := Fin 1
  ys := [0]
  mem_ys := fun y => by fin_cases y; simp
  act := fun _ => .fin 1

def ag2 : S2.Y → Fin 1 := fun _ => 0
def ag1 : S1.Y → Fin 1 := fun _ => 0
def ε : Bool → Prop := fun b => b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- the merge of the two labels of `S2` -/
def φ : SigHom S2 S1 := ⟨fun _ => 0, fun _ => Equiv.refl _⟩

theorem hag : ∀ y, ag1 (φ.f y) = ag2 y := fun _ => rfl

section trees
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! #### (ICC): the ambiguity tree -/

/-- the ambiguity node: harm, or `0`'s second decision (`x` safe, `y` harmful) -/
def A : GTree S2 Bool K := .ambiguity (.fin 1) ![.outcome true, .decision 1 ![.outcome false, .outcome true]]
def pE : (Ix.opt (.fin 0)).T → K := fun j => j.elim (1/2) fun _ => 1/2
def cE : (Ix.opt (.fin 0)).T → GTree S2 Bool K := fun j => j.elim A fun _ => .outcome true

def TE : GTree S2 Bool K := .decision 0 ![.chance (.opt (.fin 0)) pE cE, .outcome false]
def TE' : GTree S2 Bool K := .decision 0 ![ICC.tgt (.fin 0) pE cE (1/4) (1/4), .outcome false]

theorem hE : (1/4 : K) + 1/4 = pE none := by
  show (1/4 : K) + 1/4 = 1/2
  norm_num

def dE : Ctx (SigHom.id S2) ICC (TE (K := K)) TE' :=
  .decision 0 fun (b : Fin 2) => match b with
    | 0 => .here (.clone (.fin 0) pE cE (1/4) (1/4) hE)
    | 1 => .outcome false

/-- the harm after `y` at the second decision, in the first copy -/
def qE : Path (TE' (K := K)) := .cons (.dec 0) (.cons (.chn none) (.cons (.amb 1) (.cons (.dec 1) .here)))

/-! #### (ICCd): the member tree -/

def D5 : GTree S1 Bool K := .decision 0 ![.outcome true, .outcome true]
def D2 : GTree S1 Bool K := .decision 0 ![.outcome false, .outcome true]
def D5a : GTree S2 Bool K := .decision 0 ![.outcome true, .outcome true]
def D5b : GTree S2 Bool K := .decision 1 ![.outcome true, .outcome true]
def D2a : GTree S2 Bool K := .decision 0 ![.outcome false, .outcome true]
def D2b : GTree S2 Bool K := .decision 1 ![.outcome false, .outcome true]

def isoD5a : TIso φ id (D5a (K := K)) D5 :=
  .decision 0 fun (c : Fin 2) => match c with
    | 0 => .outcome true
    | 1 => .outcome true
def isoD5b : TIso φ id (D5b (K := K)) D5 :=
  .decision 1 fun (c : Fin 2) => match c with
    | 0 => .outcome true
    | 1 => .outcome true
def isoD2a : TIso φ id (D2a (K := K)) D2 :=
  .decision 0 fun (c : Fin 2) => match c with
    | 0 => .outcome false
    | 1 => .outcome true
def isoD2b : TIso φ id (D2b (K := K)) D2 :=
  .decision 1 fun (c : Fin 2) => match c with
    | 0 => .outcome false
    | 1 => .outcome true

def pB : (Ix.opt (.fin 0)).T → K := fun j => j.elim (1/2) fun _ => 1/2
def cB (u v : GTree S1 Bool K) : (Ix.opt (.fin 0)).T → GTree S1 Bool K := fun j => j.elim u fun _ => v
/-- the split probabilities -/
def pB' : (Ix.opt (.opt (.fin 0))).T → K := fun j => j.elim (1/4) fun k => k.elim (1/4) fun i => pB (some i)

theorem hB : (1/4 : K) + 1/4 = pB none := by
  show (1/4 : K) + 1/4 = 1/2
  norm_num

/-- the merged tree: a fair coin over `d5` and `d2` (one information set) -/
def TB : GTree S1 Bool K := .chance (.opt (.fin 0)) pB (cB D5 D2)
def TB' : GTree S1 Bool K := ICC.tgt (.fin 0) pB (cB D5 D2) (1/4) (1/4)
def dB : Ctx (SigHom.id S1) ICC (TB (K := K)) TB' := .here (.clone (.fin 0) pB (cB D5 D2) (1/4) (1/4) hB)
/-- the distinct-label tree: the copy of `d5` has the fresh label `1` -/
def TB₁ : GTree S2 Bool K := .chance (.opt (.opt (.fin 0))) pB' fun j => j.elim D5a fun k => k.elim D5b fun _ => D2a
def mB : TIso φ id (TB₁ (K := K)) TB' :=
  .chance (.opt (.opt (.fin 0))) pB' fun j => match j with
    | none => isoD5a
    | some none => isoD5b
    | some (some _) => isoD2a

/-- the `y` outcome of the copy of `d5`, and of the original -/
def qB : Path (TB' (K := K)) := .cons (.chn (some none)) (.cons (.dec 1) .here)
def qBo : Path (TB' (K := K)) := .cons (.chn none) (.cons (.dec 1) .here)

/-- the same with `d2` cloned -/
def TC : GTree S1 Bool K := .chance (.opt (.fin 0)) pB (cB D2 D5)
def TC' : GTree S1 Bool K := ICC.tgt (.fin 0) pB (cB D2 D5) (1/4) (1/4)
def dC : Ctx (SigHom.id S1) ICC (TC (K := K)) TC' := .here (.clone (.fin 0) pB (cB D2 D5) (1/4) (1/4) hB)
def TC₁ : GTree S2 Bool K := .chance (.opt (.opt (.fin 0))) pB' fun j => j.elim D2a fun k => k.elim D2b fun _ => D5a
def mC : TIso φ id (TC₁ (K := K)) TC' :=
  .chance (.opt (.opt (.fin 0))) pB' fun j => match j with
    | none => isoD2a
    | some none => isoD2b
    | some (some _) => isoD5a
def qC : Path (TC' (K := K)) := .cons (.chn (some none)) (.cons (.dec 1) .here)

/-! #### (ICP): the ambiguity tree -/

def cP : (Ix.fin 1).T → GTree S1 Bool K := ![D2, D5]
def TP : GTree S1 Bool K := .ambiguity (.fin 1) cP
def TP' : GTree S1 Bool K := .ambiguity (.opt (.fin 1)) fun j => j.elim (cP 1) cP
def dP : Ctx (SigHom.id S1) ICP (TP (K := K)) TP' := .here (.clone (.fin 1) cP 1)
def TP₁ : GTree S2 Bool K := .ambiguity (.opt (.fin 1)) fun j => j.elim D5b ![D2a, D5a]
def mP : TIso φ id (TP₁ (K := K)) TP' :=
  .ambiguity (.opt (.fin 1)) fun j => match j with
    | none => isoD5b
    | some 0 => isoD2a
    | some 1 => isoD5a
def qP : Path (TP' (K := K)) := .cons (.amb none) (.cons (.dec 1) .here)

def TQ' : GTree S1 Bool K := .ambiguity (.opt (.fin 1)) fun j => j.elim (cP 0) cP
def dQ : Ctx (SigHom.id S1) ICP (TP (K := K)) TQ' := .here (.clone (.fin 1) cP 0)
def TQ₁ : GTree S2 Bool K := .ambiguity (.opt (.fin 1)) fun j => j.elim D2b ![D2a, D5a]
def mQ : TIso φ id (TQ₁ (K := K)) TQ' :=
  .ambiguity (.opt (.fin 1)) fun j => match j with
    | none => isoD2b
    | some 0 => isoD2a
    | some 1 => isoD5a
def qQ : Path (TQ' (K := K)) := .cons (.amb none) (.cons (.dec 1) .here)

end trees

/-! #### Well-formedness, freshness -/

theorem wfE : (TE (K := ℚ)).WF := by decide +kernel
theorem wfE' : (TE' (K := ℚ)).WF := by decide +kernel
theorem wfB : (TB (K := ℚ)).WF := by decide +kernel
theorem wfB' : (TB' (K := ℚ)).WF := by decide +kernel
theorem wfB₁ : (TB₁ (K := ℚ)).WF := by decide +kernel
theorem wfC : (TC (K := ℚ)).WF := by decide +kernel
theorem wfC' : (TC' (K := ℚ)).WF := by decide +kernel
theorem wfC₁ : (TC₁ (K := ℚ)).WF := by decide +kernel
theorem wfP : (TP (K := ℚ)).WF := by decide +kernel
theorem wfP' : (TP' (K := ℚ)).WF := by decide +kernel
theorem wfP₁ : (TP₁ (K := ℚ)).WF := by decide +kernel
theorem wfQ' : (TQ' (K := ℚ)).WF := by decide +kernel
theorem wfQ₁ : (TQ₁ (K := ℚ)).WF := by decide +kernel

theorem freshB : FreshB (mB (K := ℚ)) (dB.mark ICC.inCopy) = true := by decide +kernel
theorem freshC : FreshB (mC (K := ℚ)) (dC.mark ICC.inCopy) = true := by decide +kernel
theorem freshP : FreshB (mP (K := ℚ)) (dP.mark ICP.inCopy) = true := by decide +kernel
theorem freshQ : FreshB (mQ (K := ℚ)) (dQ.mark ICP.inCopy) = true := by decide +kernel

/-! #### The values -/

section values
local notation "G0" => ({0} : Finset (Fin 1))

-- (ICC): `3/2` in the merged tree, `7/4` in the cloned tree
theorem Rb_odrsuw_E' : (odrsuw (ownerInfos ℚ)).Rb S2 ag2 TE' ε G0 qE = 7/4 := by decide +kernel
theorem Rb_odrsuw_E : (odrsuw (ownerInfos ℚ)).Rb S2 ag2 TE ε G0 (dE.back ICC.bk qE) = 3/2 := by decide +kernel
theorem Rb_odrsuw_t_E' : (odrsuw_t ℚ).Rb S2 ag2 TE' ε G0 qE = 7/4 := by decide +kernel
theorem Rb_odrsuw_t_E : (odrsuw_t ℚ).Rb S2 ag2 TE ε G0 (dE.back ICC.bk qE) = 3/2 := by decide +kernel
theorem Rb_eodpsuw_E' : (eodpsuw (ownerInfos ℚ)).Rb S2 ag2 TE' ε G0 qE = 7/4 := by decide +kernel
theorem Rb_eodpsuw_E : (eodpsuw (ownerInfos ℚ)).Rb S2 ag2 TE ε G0 (dE.back ICC.bk qE) = 3/2 := by decide +kernel
theorem Rb_eodpsuw_t_E' : (eodpsuw_t ℚ).Rb S2 ag2 TE' ε G0 qE = 7/4 := by decide +kernel
theorem Rb_eodpsuw_t_E : (eodpsuw_t ℚ).Rb S2 ag2 TE ε G0 (dE.back ICC.bk qE) = 3/2 := by decide +kernel

-- (ICCd), the copy of `d5`: distinct-label value, merged value
theorem Rb_eodpsuw_B₁ : (eodpsuw (ownerInfos ℚ)).Rb S2 ag2 TB₁ ε G0 (mB.back qB) = 0 := by decide +kernel
theorem Rb_eodpsuw_B : (eodpsuw (ownerInfos ℚ)).Rb S1 ag1 TB ε G0 (dB.back ICC.bk qB) = 1/2 := by decide +kernel
theorem Rb_eodpsuw_t_B₁ : (eodpsuw_t ℚ).Rb S2 ag2 TB₁ ε G0 (mB.back qB) = 0 := by decide +kernel
theorem Rb_eodpsuw_t_B : (eodpsuw_t ℚ).Rb S1 ag1 TB ε G0 (dB.back ICC.bk qB) = 1/2 := by decide +kernel
theorem Rb_eodksuw_B₁ : (eodksuw (ownerInfos ℚ)).Rb S2 ag2 TB₁ ε G0 (mB.back qB) = 0 := by decide +kernel
theorem Rb_eodksuw_B : (eodksuw (ownerInfos ℚ)).Rb S1 ag1 TB ε G0 (dB.back ICC.bk qB) = 1/2 := by decide +kernel
theorem Rb_eodksuw_t_B₁ : (eodksuw_t ℚ).Rb S2 ag2 TB₁ ε G0 (mB.back qB) = 0 := by decide +kernel
theorem Rb_eodksuw_t_B : (eodksuw_t ℚ).Rb S1 ag1 TB ε G0 (dB.back ICC.bk qB) = 1/2 := by decide +kernel
theorem Rb_odrsuw_B₁ : (odrsuw (ownerInfos ℚ)).Rb S2 ag2 TB₁ ε G0 (mB.back qB) = 0 := by decide +kernel
theorem Rb_odrsuw_B : (odrsuw (ownerInfos ℚ)).Rb S1 ag1 TB ε G0 (dB.back ICC.bk qB) = 1 := by decide +kernel
theorem Rb_odrsuw_t_B₁ : (odrsuw_t ℚ).Rb S2 ag2 TB₁ ε G0 (mB.back qB) = 0 := by decide +kernel
theorem Rb_odrsuw_t_B : (odrsuw_t ℚ).Rb S1 ag1 TB ε G0 (dB.back ICC.bk qB) = 1 := by decide +kernel
theorem Rb_odquws_B₁ : (odquws (ownerInfos ℚ)).Rb S2 ag2 TB₁ ε G0 (mB.back qB) = 0 := by decide +kernel
theorem Rb_odquws_B : (odquws (ownerInfos ℚ)).Rb S1 ag1 TB ε G0 (dB.back ICC.bk qB) = 1 := by decide +kernel
theorem Rb_odquwns_B₁ : (odquwns (ownerInfos ℚ)).Rb S2 ag2 TB₁ ε G0 (mB.back qB) = 0 := by decide +kernel
theorem Rb_odquwns_B : (odquwns (ownerInfos ℚ)).Rb S1 ag1 TB ε G0 (dB.back ICC.bk qB) = 1 := by decide +kernel
-- the other direction in the same instance, at the original's `y` outcome
theorem Rb_eodpsuw_t_B₁o : (eodpsuw_t ℚ).Rb S2 ag2 TB₁ ε G0 (mB.back qBo) = 2/3 := by decide +kernel
theorem Rb_eodpsuw_t_Bo : (eodpsuw_t ℚ).Rb S1 ag1 TB ε G0 (dB.back ICC.bk qBo) = 1/2 := by decide +kernel
-- the copy of `d2`
theorem Rb_quwods_C₁ : (quwods (ownerInfos ℚ)).Rb S2 ag2 TC₁ ε G0 (mC.back qC) = 1 := by decide +kernel
theorem Rb_quwods_C : (quwods (ownerInfos ℚ)).Rb S1 ag1 TC ε G0 (dC.back ICC.bk qC) = 0 := by decide +kernel

-- (ICP), the copy of `d5`
theorem Rb_eodpsuw_P₁ : (eodpsuw (ownerInfos ℚ)).Rb S2 ag2 TP₁ ε G0 (mP.back qP) = 0 := by decide +kernel
theorem Rb_eodpsuw_P : (eodpsuw (ownerInfos ℚ)).Rb S1 ag1 TP ε G0 (dP.back ICP.bk qP) = 1 := by decide +kernel
theorem Rb_eodpsuw_t_P₁ : (eodpsuw_t ℚ).Rb S2 ag2 TP₁ ε G0 (mP.back qP) = 0 := by decide +kernel
theorem Rb_eodpsuw_t_P : (eodpsuw_t ℚ).Rb S1 ag1 TP ε G0 (dP.back ICP.bk qP) = 1 := by decide +kernel
theorem Rb_eodksuw_P₁ : (eodksuw (ownerInfos ℚ)).Rb S2 ag2 TP₁ ε G0 (mP.back qP) = 0 := by decide +kernel
theorem Rb_eodksuw_P : (eodksuw (ownerInfos ℚ)).Rb S1 ag1 TP ε G0 (dP.back ICP.bk qP) = 1 := by decide +kernel
theorem Rb_eodksuw_t_P₁ : (eodksuw_t ℚ).Rb S2 ag2 TP₁ ε G0 (mP.back qP) = 0 := by decide +kernel
theorem Rb_eodksuw_t_P : (eodksuw_t ℚ).Rb S1 ag1 TP ε G0 (dP.back ICP.bk qP) = 1 := by decide +kernel
theorem Rb_odrsuw_P₁ : (odrsuw (ownerInfos ℚ)).Rb S2 ag2 TP₁ ε G0 (mP.back qP) = 0 := by decide +kernel
theorem Rb_odrsuw_P : (odrsuw (ownerInfos ℚ)).Rb S1 ag1 TP ε G0 (dP.back ICP.bk qP) = 1 := by decide +kernel
theorem Rb_odrsuw_t_P₁ : (odrsuw_t ℚ).Rb S2 ag2 TP₁ ε G0 (mP.back qP) = 0 := by decide +kernel
theorem Rb_odrsuw_t_P : (odrsuw_t ℚ).Rb S1 ag1 TP ε G0 (dP.back ICP.bk qP) = 1 := by decide +kernel
theorem Rb_odquws_P₁ : (odquws (ownerInfos ℚ)).Rb S2 ag2 TP₁ ε G0 (mP.back qP) = 0 := by decide +kernel
theorem Rb_odquws_P : (odquws (ownerInfos ℚ)).Rb S1 ag1 TP ε G0 (dP.back ICP.bk qP) = 1 := by decide +kernel
theorem Rb_odquwns_P₁ : (odquwns (ownerInfos ℚ)).Rb S2 ag2 TP₁ ε G0 (mP.back qP) = 0 := by decide +kernel
theorem Rb_odquwns_P : (odquwns (ownerInfos ℚ)).Rb S1 ag1 TP ε G0 (dP.back ICP.bk qP) = 1 := by decide +kernel
-- the copy of `d2`
theorem Rb_quwods_Q₁ : (quwods (ownerInfos ℚ)).Rb S2 ag2 TQ₁ ε G0 (mQ.back qQ) = 1 := by decide +kernel
theorem Rb_quwods_Q : (quwods (ownerInfos ℚ)).Rb S1 ag1 TP ε G0 (dQ.back ICP.bk qQ) = 0 := by decide +kernel

end values

end Examples.ICCex

open Examples.ICCex

/-! ### The refutations over `ℚ` -/

section refute
variable {R : RF ℚ}

theorem not_ICC_E (a b : ℚ) (hab : a ≠ b) (h1 : R.Rb S2 ag2 TE' ε {0} qE = a)
    (h2 : R.Rb S2 ag2 TE ε {0} (dE.back ICC.bk qE) = b) : ¬ R.ICC := fun hax =>
  hab (h1.symm.trans (((hax S2 ag2 wfE wfE' dE ε {0} trivial qE).1 rfl).trans h2))

theorem not_ICCd_B (a b : ℚ) (hab : a ≠ b) (h1 : R.Rb S2 ag2 TB₁ ε {0} (mB.back qB) = a)
    (h2 : R.Rb S1 ag1 TB ε {0} (dB.back ICC.bk qB) = b) : ¬ R.ICCd := fun hax =>
  hab (h1.symm.trans (((hax S1 S2 φ ag1 ag2 hag dB mB wfB wfB' wfB₁ rfl freshB ε {0} qB).1
    rfl).trans h2))

theorem not_ICCd_C (a b : ℚ) (hab : a ≠ b) (h1 : R.Rb S2 ag2 TC₁ ε {0} (mC.back qC) = a)
    (h2 : R.Rb S1 ag1 TC ε {0} (dC.back ICC.bk qC) = b) : ¬ R.ICCd := fun hax =>
  hab (h1.symm.trans (((hax S1 S2 φ ag1 ag2 hag dC mC wfC wfC' wfC₁ rfl freshC ε {0} qC).1
    rfl).trans h2))

theorem not_ICP_P (a b : ℚ) (hab : a ≠ b) (h1 : R.Rb S2 ag2 TP₁ ε {0} (mP.back qP) = a)
    (h2 : R.Rb S1 ag1 TP ε {0} (dP.back ICP.bk qP) = b) : ¬ R.ICP := fun hax =>
  hab (h1.symm.trans (((hax S1 S2 φ ag1 ag2 hag dP mP wfP wfP' wfP₁ rfl freshP ε {0} qP).1
    rfl).trans h2))

theorem not_ICP_Q (a b : ℚ) (hab : a ≠ b) (h1 : R.Rb S2 ag2 TQ₁ ε {0} (mQ.back qQ) = a)
    (h2 : R.Rb S1 ag1 TP ε {0} (dQ.back ICP.bk qQ) = b) : ¬ R.ICP := fun hax =>
  hab (h1.symm.trans (((hax S1 S2 φ ag1 ag2 hag dQ mQ wfP wfQ' wfQ₁ rfl freshQ ε {0} qQ).1
    rfl).trans h2))

/-- a cap at `1` of values below `1` -/
theorem cap_val {x : ℚ} (v : ℚ) (h : x = v) (hv : v ≤ 1) : min x 1 = v := by rw [h, min_eq_left hv]

end refute

theorem odrsuw_not_ICC : ¬ (odrsuw (ownerInfos ℚ)).ICC := not_ICC_E _ _ (by norm_num) Rb_odrsuw_E' Rb_odrsuw_E
theorem odrsuw_t_not_ICC : ¬ (odrsuw_t ℚ).ICC := not_ICC_E _ _ (by norm_num) Rb_odrsuw_t_E' Rb_odrsuw_t_E
theorem eodpsuw_not_ICC : ¬ (eodpsuw (ownerInfos ℚ)).ICC := not_ICC_E _ _ (by norm_num) Rb_eodpsuw_E' Rb_eodpsuw_E
theorem eodpsuw_t_not_ICC : ¬ (eodpsuw_t ℚ).ICC := not_ICC_E _ _ (by norm_num) Rb_eodpsuw_t_E' Rb_eodpsuw_t_E

theorem eodpsuw_not_ICCd : ¬ (eodpsuw (ownerInfos ℚ)).ICCd := not_ICCd_B _ _ (by norm_num) Rb_eodpsuw_B₁ Rb_eodpsuw_B
theorem eodpsuw_t_not_ICCd : ¬ (eodpsuw_t ℚ).ICCd := not_ICCd_B _ _ (by norm_num) Rb_eodpsuw_t_B₁ Rb_eodpsuw_t_B
theorem eodksuw_not_ICCd : ¬ (eodksuw (ownerInfos ℚ)).ICCd := not_ICCd_B _ _ (by norm_num) Rb_eodksuw_B₁ Rb_eodksuw_B
theorem eodksuw_t_not_ICCd : ¬ (eodksuw_t ℚ).ICCd := not_ICCd_B _ _ (by norm_num) Rb_eodksuw_t_B₁ Rb_eodksuw_t_B
theorem odrsuw_not_ICCd : ¬ (odrsuw (ownerInfos ℚ)).ICCd := not_ICCd_B _ _ (by norm_num) Rb_odrsuw_B₁ Rb_odrsuw_B
theorem odrsuw_t_not_ICCd : ¬ (odrsuw_t ℚ).ICCd := not_ICCd_B _ _ (by norm_num) Rb_odrsuw_t_B₁ Rb_odrsuw_t_B
theorem odquws_not_ICCd : ¬ (odquws (ownerInfos ℚ)).ICCd := not_ICCd_B _ _ (by norm_num) Rb_odquws_B₁ Rb_odquws_B
theorem odquwns_not_ICCd : ¬ (odquwns (ownerInfos ℚ)).ICCd := not_ICCd_B _ _ (by norm_num) Rb_odquwns_B₁ Rb_odquwns_B
theorem quwods_not_ICCd : ¬ (quwods (ownerInfos ℚ)).ICCd := not_ICCd_C _ _ (by norm_num) Rb_quwods_C₁ Rb_quwods_C
theorem eodpsuw_v_not_ICCd : ¬ (eodpsuw_v ℚ).ICCd := not_ICCd_B _ _ (by norm_num)
  (cap_val _ Rb_eodpsuw_B₁ (by norm_num)) (cap_val _ Rb_eodpsuw_B (by norm_num))
theorem eodpsuw_tv_not_ICCd : ¬ (eodpsuw_tv ℚ).ICCd := not_ICCd_B _ _ (by norm_num)
  (cap_val _ Rb_eodpsuw_t_B₁ (by norm_num)) (cap_val _ Rb_eodpsuw_t_B (by norm_num))
theorem eodksuw_v_not_ICCd : ¬ (eodksuw_v ℚ).ICCd := not_ICCd_B _ _ (by norm_num)
  (cap_val _ Rb_eodksuw_B₁ (by norm_num)) (cap_val _ Rb_eodksuw_B (by norm_num))
theorem eodksuw_tv_not_ICCd : ¬ (eodksuw_tv ℚ).ICCd := not_ICCd_B _ _ (by norm_num)
  (cap_val _ Rb_eodksuw_t_B₁ (by norm_num)) (cap_val _ Rb_eodksuw_t_B (by norm_num))

/-- the member form of (ICCd) fails both ways in one instance (eodpsuw.t): the fresh-label copy
of `d5` lowers the value at its `y` outcome from `1/2` to `0` and raises it at the original's
`y` outcome from `1/2` to `2/3` -/
theorem eodpsuw_t_ICCd_member_down :
    (eodpsuw_t ℚ).Rb S1 ag1 TB ε {0} (dB.back ICC.bk qB) = 1/2 ∧
      (eodpsuw_t ℚ).Rb S2 ag2 TB₁ ε {0} (mB.back qB) = 0 := ⟨Rb_eodpsuw_t_B, Rb_eodpsuw_t_B₁⟩
theorem eodpsuw_t_ICCd_member_up :
    (eodpsuw_t ℚ).Rb S1 ag1 TB ε {0} (dB.back ICC.bk qBo) = 1/2 ∧
      (eodpsuw_t ℚ).Rb S2 ag2 TB₁ ε {0} (mB.back qBo) = 2/3 := ⟨Rb_eodpsuw_t_Bo, Rb_eodpsuw_t_B₁o⟩

theorem eodpsuw_not_ICP : ¬ (eodpsuw (ownerInfos ℚ)).ICP := not_ICP_P _ _ (by norm_num) Rb_eodpsuw_P₁ Rb_eodpsuw_P
theorem eodpsuw_t_not_ICP : ¬ (eodpsuw_t ℚ).ICP := not_ICP_P _ _ (by norm_num) Rb_eodpsuw_t_P₁ Rb_eodpsuw_t_P
theorem eodksuw_not_ICP : ¬ (eodksuw (ownerInfos ℚ)).ICP := not_ICP_P _ _ (by norm_num) Rb_eodksuw_P₁ Rb_eodksuw_P
theorem eodksuw_t_not_ICP : ¬ (eodksuw_t ℚ).ICP := not_ICP_P _ _ (by norm_num) Rb_eodksuw_t_P₁ Rb_eodksuw_t_P
theorem odrsuw_not_ICP : ¬ (odrsuw (ownerInfos ℚ)).ICP := not_ICP_P _ _ (by norm_num) Rb_odrsuw_P₁ Rb_odrsuw_P
theorem odrsuw_t_not_ICP : ¬ (odrsuw_t ℚ).ICP := not_ICP_P _ _ (by norm_num) Rb_odrsuw_t_P₁ Rb_odrsuw_t_P
theorem odquws_not_ICP : ¬ (odquws (ownerInfos ℚ)).ICP := not_ICP_P _ _ (by norm_num) Rb_odquws_P₁ Rb_odquws_P
theorem odquwns_not_ICP : ¬ (odquwns (ownerInfos ℚ)).ICP := not_ICP_P _ _ (by norm_num) Rb_odquwns_P₁ Rb_odquwns_P
theorem quwods_not_ICP : ¬ (quwods (ownerInfos ℚ)).ICP := not_ICP_Q _ _ (by norm_num) Rb_quwods_Q₁ Rb_quwods_Q
theorem eodpsuw_v_not_ICP : ¬ (eodpsuw_v ℚ).ICP := not_ICP_P _ _ (by norm_num)
  (cap_val _ Rb_eodpsuw_P₁ (by norm_num)) (cap_val _ Rb_eodpsuw_P (by norm_num))
theorem eodpsuw_tv_not_ICP : ¬ (eodpsuw_tv ℚ).ICP := not_ICP_P _ _ (by norm_num)
  (cap_val _ Rb_eodpsuw_t_P₁ (by norm_num)) (cap_val _ Rb_eodpsuw_t_P (by norm_num))
theorem eodksuw_v_not_ICP : ¬ (eodksuw_v ℚ).ICP := not_ICP_P _ _ (by norm_num)
  (cap_val _ Rb_eodksuw_P₁ (by norm_num)) (cap_val _ Rb_eodksuw_P (by norm_num))
theorem eodksuw_tv_not_ICP : ¬ (eodksuw_tv ℚ).ICP := not_ICP_P _ _ (by norm_num)
  (cap_val _ Rb_eodksuw_t_P₁ (by norm_num)) (cap_val _ Rb_eodksuw_t_P (by norm_num))

/-! ### … over every ordered field -/

section K
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

local notation "κ" => Rat.castHom K
local notation "hκ" => (castQ_strictMono (K := K))

theorem odrsuw_not_ICC_K : ¬ (odrsuw (ownerInfos K)).ICC := RF.IsCast.not_icc (odrsuw_isCast κ hκ) hκ odrsuw_not_ICC
theorem odrsuw_t_not_ICC_K : ¬ (odrsuw_t K).ICC := RF.IsCast.not_icc (odrsuw_t_isCast κ hκ) hκ odrsuw_t_not_ICC
theorem eodpsuw_not_ICC_K : ¬ (eodpsuw (ownerInfos K)).ICC :=
  RF.IsCast.not_icc (eodpsuw_isCast κ hκ) hκ eodpsuw_not_ICC
theorem eodpsuw_t_not_ICC_K : ¬ (eodpsuw_t K).ICC := RF.IsCast.not_icc (eodpsuw_t_isCast κ hκ) hκ eodpsuw_t_not_ICC

theorem eodpsuw_not_ICCd_K : ¬ (eodpsuw (ownerInfos K)).ICCd :=
  RF.IsCast.not_iccd (eodpsuw_isCast κ hκ) hκ eodpsuw_not_ICCd
theorem eodpsuw_t_not_ICCd_K : ¬ (eodpsuw_t K).ICCd := RF.IsCast.not_iccd (eodpsuw_t_isCast κ hκ) hκ eodpsuw_t_not_ICCd
theorem eodksuw_not_ICCd_K : ¬ (eodksuw (ownerInfos K)).ICCd :=
  RF.IsCast.not_iccd (eodksuw_isCast κ hκ) hκ eodksuw_not_ICCd
theorem eodksuw_t_not_ICCd_K : ¬ (eodksuw_t K).ICCd := RF.IsCast.not_iccd (eodksuw_t_isCast κ hκ) hκ eodksuw_t_not_ICCd
theorem odrsuw_not_ICCd_K : ¬ (odrsuw (ownerInfos K)).ICCd :=
  RF.IsCast.not_iccd (odrsuw_isCast κ hκ) hκ odrsuw_not_ICCd
theorem odrsuw_t_not_ICCd_K : ¬ (odrsuw_t K).ICCd := RF.IsCast.not_iccd (odrsuw_t_isCast κ hκ) hκ odrsuw_t_not_ICCd
theorem odquws_not_ICCd_K : ¬ (odquws (ownerInfos K)).ICCd :=
  RF.IsCast.not_iccd (odquws_isCast κ hκ) hκ odquws_not_ICCd
theorem odquwns_not_ICCd_K : ¬ (odquwns (ownerInfos K)).ICCd :=
  RF.IsCast.not_iccd (odquwns_isCast κ hκ) hκ odquwns_not_ICCd
theorem quwods_not_ICCd_K : ¬ (quwods (ownerInfos K)).ICCd :=
  RF.IsCast.not_iccd (quwods_isCast κ hκ) hκ quwods_not_ICCd
theorem eodpsuw_v_not_ICCd_K : ¬ (eodpsuw_v K).ICCd :=
  RF.IsCast.not_iccd (RF.IsCast.cap castQ_monotone (eodpsuw_isCast κ hκ)) hκ eodpsuw_v_not_ICCd
theorem eodpsuw_tv_not_ICCd_K : ¬ (eodpsuw_tv K).ICCd :=
  RF.IsCast.not_iccd (RF.IsCast.cap castQ_monotone (eodpsuw_t_isCast κ hκ)) hκ eodpsuw_tv_not_ICCd
theorem eodksuw_v_not_ICCd_K : ¬ (eodksuw_v K).ICCd :=
  RF.IsCast.not_iccd (RF.IsCast.cap castQ_monotone (eodksuw_isCast κ hκ)) hκ eodksuw_v_not_ICCd
theorem eodksuw_tv_not_ICCd_K : ¬ (eodksuw_tv K).ICCd :=
  RF.IsCast.not_iccd (RF.IsCast.cap castQ_monotone (eodksuw_t_isCast κ hκ)) hκ eodksuw_tv_not_ICCd

theorem eodpsuw_not_ICP_K : ¬ (eodpsuw (ownerInfos K)).ICP :=
  RF.IsCast.not_icp (eodpsuw_isCast κ hκ) hκ eodpsuw_not_ICP
theorem eodpsuw_t_not_ICP_K : ¬ (eodpsuw_t K).ICP := RF.IsCast.not_icp (eodpsuw_t_isCast κ hκ) hκ eodpsuw_t_not_ICP
theorem eodksuw_not_ICP_K : ¬ (eodksuw (ownerInfos K)).ICP :=
  RF.IsCast.not_icp (eodksuw_isCast κ hκ) hκ eodksuw_not_ICP
theorem eodksuw_t_not_ICP_K : ¬ (eodksuw_t K).ICP := RF.IsCast.not_icp (eodksuw_t_isCast κ hκ) hκ eodksuw_t_not_ICP
theorem odrsuw_not_ICP_K : ¬ (odrsuw (ownerInfos K)).ICP :=
  RF.IsCast.not_icp (odrsuw_isCast κ hκ) hκ odrsuw_not_ICP
theorem odrsuw_t_not_ICP_K : ¬ (odrsuw_t K).ICP := RF.IsCast.not_icp (odrsuw_t_isCast κ hκ) hκ odrsuw_t_not_ICP
theorem odquws_not_ICP_K : ¬ (odquws (ownerInfos K)).ICP :=
  RF.IsCast.not_icp (odquws_isCast κ hκ) hκ odquws_not_ICP
theorem odquwns_not_ICP_K : ¬ (odquwns (ownerInfos K)).ICP :=
  RF.IsCast.not_icp (odquwns_isCast κ hκ) hκ odquwns_not_ICP
theorem quwods_not_ICP_K : ¬ (quwods (ownerInfos K)).ICP :=
  RF.IsCast.not_icp (quwods_isCast κ hκ) hκ quwods_not_ICP
theorem eodpsuw_v_not_ICP_K : ¬ (eodpsuw_v K).ICP :=
  RF.IsCast.not_icp (RF.IsCast.cap castQ_monotone (eodpsuw_isCast κ hκ)) hκ eodpsuw_v_not_ICP
theorem eodpsuw_tv_not_ICP_K : ¬ (eodpsuw_tv K).ICP :=
  RF.IsCast.not_icp (RF.IsCast.cap castQ_monotone (eodpsuw_t_isCast κ hκ)) hκ eodpsuw_tv_not_ICP
theorem eodksuw_v_not_ICP_K : ¬ (eodksuw_v K).ICP :=
  RF.IsCast.not_icp (RF.IsCast.cap castQ_monotone (eodksuw_isCast κ hκ)) hκ eodksuw_v_not_ICP
theorem eodksuw_tv_not_ICP_K : ¬ (eodksuw_tv K).ICP :=
  RF.IsCast.not_icp (RF.IsCast.cap castQ_monotone (eodksuw_t_isCast κ hκ)) hκ eodksuw_tv_not_ICP

end K

end Responsibility

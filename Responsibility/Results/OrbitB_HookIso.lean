import Responsibility.Results.OrbitB_HookM
import Responsibility.Results.TreeIso

/-!
# The hook tree with the board: values of variants 10 and 10h at `v3`, `v4`
(`paper_v2/CLAIMS.md` X8, X9)

With renamings in the orbit (`EqStep.iso`), the presentations `M3 q`, `M4 q` of
`Results/OrbitB_HookM.lean` are in the orbit of `Examples.Hook.TB q`: `M3 q` is `TB q` with the
labels renamed (`i`, `j`, `k2` to `some (some 0)`, `some (some 1)`, `some (some 3)`, `k1` to the
merged label `none` of the (IND) signature) and `k1`'s actions renamed (`report`, `stay`, `exploit`
to `inl 0`, `inr 0`, `inl 1`; for `M4 q`: to `inr 0`, `inl 0`, `inl 1`).  Renamings leave variants
10 and 10h unchanged (`odrsuw_h_isoInv`, `odrspuw_h_IsoInv`), so on `TB (1/4)` itself `k` is charged `1`
at `v3` (reported after `j` stayed) and at `v4` (stayed): `hookB_k_v3_v4`.  Variant 6 gives `0`
at both (`Rb_odrsuw_B_q_v3`, `Rb_odrsuw_B_q_v4`).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitB

namespace HookB
open Examples.Hook

/-- the label map: `i`, `j`, `k2` to the old labels of the (IND) signature, `k1` to the merged
label -/
def fB : SgB.Y → D.Y
  | 0 => some (some 0)
  | 1 => some (some 1)
  | 2 => none
  | 3 => some (some 3)

/-- `k1`'s actions for `M3`: report, stay, exploit to `inl 0`, `inr 0`, `inl 1` -/
def e3 : Fin 3 ≃ Fin 2 ⊕ Fin 1 where
  toFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1]
  invFun := Sum.elim ![0, 2] ![1]
  left_inv := by decide
  right_inv := by decide

/-- `k1`'s actions for `M4`: report, stay, exploit to `inr 0`, `inl 0`, `inl 1` -/
def e4 : Fin 3 ≃ Fin 2 ⊕ Fin 1 where
  toFun := ![Sum.inr 0, Sum.inl 0, Sum.inl 1]
  invFun := Sum.elim ![1, 2] ![0]
  left_inv := by decide
  right_inv := by decide

def eB (e : Fin 3 ≃ Fin 2 ⊕ Fin 1) : ∀ y : SgB.Y, SgB.Act y ≃ D.Act (fB y)
  | 0 => Equiv.refl _
  | 1 => Equiv.refl _
  | 2 => e
  | 3 => Equiv.refl _

def φB (e : Fin 3 ≃ Fin 2 ⊕ Fin 1) : SigHom SgB D := ⟨fB, eB e⟩

theorem fB_inj : Function.Injective fB := by decide

theorem hagB : ∀ y, agM (fB y) = agB y := by decide

/-- the renaming of `k2` (the same for both presentations) -/
def isoK2 (e : Fin 3 ≃ Fin 2 ⊕ Fin 1) : TIso (φB e) id (K2K (K := K)) (K2u.relabel φ) :=
  TIso.decision (3 : SgB.Y) fun (b : Fin 3) => match b with
    | 0 => TIso.outcome 6
    | 1 => TIso.outcome 7
    | 2 => TIso.outcome 8

/-- the renaming of `k1` onto the merged node of `M3` -/
def isoK1_3 : TIso (φB e3) id (K1K (K := K)) (K1m inner3 other3) :=
  TIso.decision (2 : SgB.Y) fun (b : Fin 2 ⊕ Fin 1) => match b with
    | .inl 0 => TIso.outcome 3
    | .inl 1 => TIso.outcome 5
    | .inr 0 => TIso.outcome 4

/-- the renaming of `k1` onto the merged node of `M4` -/
def isoK1_4 : TIso (φB e4) id (K1K (K := K)) (K1m inner4 other4) :=
  TIso.decision (2 : SgB.Y) fun (b : Fin 2 ⊕ Fin 1) => match b with
    | .inl 0 => TIso.outcome 4
    | .inl 1 => TIso.outcome 5
    | .inr 0 => TIso.outcome 3

/-- `TBK q` renamed is `M inner other q`, given the renaming of `k1` -/
def isoTB (e : Fin 3 ≃ Fin 2 ⊕ Fin 1) (inner : Fin 2 → GTree S1 (Fin 9) K)
    (other : Fin 1 → GTree S1 (Fin 9) K) (k1 : TIso (φB e) id (K1K (K := K)) (K1m inner other)) (q : K) :
    TIso (φB e) id (TBK q) (M inner other q) :=
  TIso.decision (0 : SgB.Y) fun (b : Fin 2) => match b with
    | 0 => TIso.outcome 1
    | 1 => TIso.chance (.fin 1) ![1 - q, q] fun (i : Fin 2) => match i with
      | 0 => TIso.outcome 2
      | 1 => TIso.decision (1 : SgB.Y) fun (b : Fin 2) => match b with
        | 0 => k1
        | 1 => isoK2 e

theorem back3 (q : K) : (isoTB e3 inner3 other3 isoK1_3 q).back (vM inner3 other3 q) = v3K q := rfl
theorem back4 (q : K) : (isoTB e4 inner4 other4 isoK1_4 q).back (vM inner4 other4 q) = v4K q := rfl

/-- **X8, X9 on the hook tree itself** (`q = 1/4`): with the board, variants 10 and 10h charge `k`
with `1` at `v3K` (reported after `j` stayed) and at `v4K` (stayed), the values of the
presentations `M3`, `M4` (renamings are orbit moves) -/
theorem hookB_k_v3_v4 :
    (odrsuw_h K).Rb SgB agB (TBK (1/4)) ε Gk (v3K _) = 1 ∧ (odrspuw_h K).Rb SgB agB (TBK (1/4)) ε Gk (v3K _) = 1 ∧
    (odrsuw_h K).Rb SgB agB (TBK (1/4)) ε Gk (v4K _) = 1 ∧ (odrspuw_h K).Rb SgB agB (TBK (1/4)) ε Gk (v4K _) = 1 := by
  have hw : (TBK (1/4 : K)).WF := wfTB _ (by norm_num) (by norm_num)
  obtain ⟨m3, m3h, m4, m4h⟩ := hookM_k_v3_v4_K (K := K)
  have i3 := fun (R : RF K) (hR : R.IsoInv) => (hR SgB D (φB e3) fB_inj id agB agM hagB
    (isoTB e3 inner3 other3 isoK1_3 (1/4)) hw ε ε (fun _ => Iff.rfl) Gk (vM inner3 other3 _)).1
  have i4 := fun (R : RF K) (hR : R.IsoInv) => (hR SgB D (φB e4) fB_inj id agB agM hagB
    (isoTB e4 inner4 other4 isoK1_4 (1/4)) hw ε ε (fun _ => Iff.rfl) Gk (vM inner4 other4 _)).1
  rw [back3] at i3
  rw [back4] at i4
  exact ⟨(i3 (odrsuw_h K) odrsuw_h_isoInv).symm.trans m3, (i3 (odrspuw_h K) odrspuw_h_IsoInv).symm.trans m3h,
    (i4 (odrsuw_h K) odrsuw_h_isoInv).symm.trans m4, (i4 (odrspuw_h K) odrspuw_h_IsoInv).symm.trans m4h⟩

end HookB

end OrbitB

end Responsibility

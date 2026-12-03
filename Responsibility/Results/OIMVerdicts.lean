import Responsibility.Results.OIM
import Responsibility.Results.OCMVerdicts
import Responsibility.Results.ClaimsHookQik

/-!
# (OIM): counterexamples, the cast, the running example

**Cast.**  `TIso.mapPC` carries a merge along a ring hom of the scalar fields, so (OIM) over `L`
gives (OIM) over `K` for an order embedding (`RF.IsCast.oim`); a counterexample over `ℚ`
refutes (OIM) over every ordered field (`RF.IsCast.not_oim`).

**Counterexamples** (agent `0` the group, agent `1` the outsider whose set is split; labels of
the coarse tree `0`, `1`; the split tree gives the second node of label `1` the label `2`):
* `TL b` (**the lottery tree**, 9 nodes): `0` either hands over to a fair coin (`x`) or stops
  (`y`: harm iff `b`); the coin gives the move to one of two nodes of one information set of the
  outsider, at which the harmful action is swapped.  With one set the outsider harms with
  probability `1/2` whatever it does; split, it can avoid the harm (or cause it) surely.
  - `b = false`: lbods (1) charges `0` at the harmful outcome `1/2` before the split and `0`
    after it (the guaranteed likelihood after `x` falls from `1/2` to `0`).
  - `b = true`: quwods (2) charges `0` at the harm after `y` `1/2` before the split and `0`
    after it.
  The forward values at the root fall in the same way (`lbods_not_OIMf`, `quwods_not_OIMf`).
* `TW` (**the normaliser tree**, 11 nodes): a fair coin gives the move to the outsider at `ka`
  or `kb` (one set); at `ka` the outsider can pass to the group's node `d1`, at `kb` it can
  harm or pass to the group's node `d2` (one set of the group, harmful action only at `d2`).
  eodksuw and eodksuw.t charge the group `1` at the harm after `d2` before the split and `1/2`
  after it: the split lets the outsider reach both of the group's nodes (prototype: the normaliser `Z*`
  rises from `1/2` to `1`).
  The forward values at the group's node `d2` fall from `1` to `1/2` as well.
* odquwns (4): the running example (below), `{j}` at `v6`: `1` without the board, `0` with it;
  `j`'s forward value: `1` without, `0` with it.

**The running example** (`Examples.Hook`).  The board splits `k`'s information set: `hookIso q`
renames `TB q` onto `TN q` along `φB` (labels `2`, `3` of `k` merged), which spares every group
without `k` (`hook_GInj`).  The observation (Proposition `prop:watched`), `{j}` charged `0` at
`v3` without the board and `1` with it, is an instance of a split raising `R_b`
(`eodpsuw_t_watched_split`).  For a member's set (`k ∈ G`) the same split moves values both ways
(`eodpsuw_t_member_split_down`, `eodpsuw_t_member_split_up`): there is no member form of (OIM).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

open GTree.SameShape

/-! ### Carrying a merge along a ring hom -/

section cast
variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L] (κ : K →+* L)
variable {S S' : Sig} {O : Type} {φ : SigHom S S'}

/-- a merge of the image trees -/
def TIso.mapPC : {t : GTree S O K} → {t' : GTree S' O K} → TIso φ id t t' →
    TIso φ id (t.mapP κ) (t'.mapP κ)
  | _, _, .outcome o => .outcome o
  | _, _, .decision y h => .decision y fun b => (h b).mapPC
  | _, _, .ambiguity ι h => .ambiguity ι fun i => (h i).mapPC
  | _, _, .chance ι p h => .chance ι (fun i => κ (p i)) fun i => (h i).mapPC

theorem TIso.mapPC_back : ∀ {t : GTree S O K} {t' : GTree S' O K} (h : TIso φ id t t')
    (q : Path t'), (h.mapPC κ).back ((ofMapP κ t').transport q) = (ofMapP κ t).transport (h.back q)
  | _, _, .outcome _, .here => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec b) q => congrArg (Path.cons _) ((h b).mapPC_back q)
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ h, .cons (.amb i) q => congrArg (Path.cons _) ((h i).mapPC_back q)
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ h, .cons (.chn i) q => congrArg (Path.cons _) ((h i).mapPC_back q)

end cast

namespace RF.IsCast

variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]
variable {κ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast κ R') (hκ : StrictMono κ)
include hc hκ

/-- (OIM) over `L` gives (OIM) over `K` -/
theorem oim (h' : R'.OIM) : R.OIM := by
  intro I O _ S S' φ ag ag' hag G hG T₁ T h hT₁ hT ε _ q hq
  have e := h' S S' φ ag ag' hag G hG (h.mapPC κ) (wf hκ hT₁) (wf hκ hT) ε
    ((ofMapP κ T).transport q) ((isOutcome_transport _ q).trans hq)
  rw [h.mapPC_back κ q, hc.rb hκ _ _ hT, hc.rb hκ _ _ hT₁] at e
  exact hκ.le_iff_le.1 e

theorem not_oim (h : ¬ R.OIM) : ¬ R'.OIM := fun h' => h (hc.oim hκ h')

omit hc hκ in
theorem isGdec_of_label_eq {I O : Type} [DecidableEq I] {S : Sig} {ag : OwnerMap S I} {G : Group I}
    {t : GTree S O K} {t' : GTree S O L} (e : t'.label? = t.label?) (h : t.isGdec ag G = true) :
    t'.isGdec ag G = true := by
  cases t <;> cases t' <;> simp_all [GTree.label?, GTree.isGdec]

/-- (OIMf) over `L` gives (OIMf) over `K` -/
theorem oimf (h' : R'.OIMf) : R.OIMf := by
  intro I O _ S S' φ ag ag' hag G hG T₁ T h hT₁ hT ε _ q hq
  have e := h' S S' φ ag ag' hag G hG (h.mapPC κ) (wf hκ hT₁) (wf hκ hT) ε
    ((ofMapP κ T).transport q) (isGdec_of_label_eq (label_transport _ q) hq)
  rw [h.mapPC_back κ q, hc.rf hκ _ _ hT, hc.rf hκ _ _ hT₁] at e
  exact hκ.le_iff_le.1 e

theorem not_oimf (h : ¬ R.OIMf) : ¬ R'.OIMf := fun h' => h (hc.oimf hκ h')

end RF.IsCast

/-! ### The counterexamples -/

namespace Examples.OIMex

/-- the coarse signature: labels `0` (the group's agent `0`), `1` (the outsider, agent `1`) -/
abbrev Sc : Sig where
  Y := Fin 2
  ys := [0, 1]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

/-- the split signature: the outsider's set `1` is split into `1` and `2` -/
abbrev Sf : Sig where
  Y := Fin 3
  ys := [0, 1, 2]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

/-- the merge: `2 ↦ 1` -/
def φ : SigHom Sf Sc := ⟨![0, 1, 1], fun _ => Equiv.refl _⟩

def agc : Sc.Y → Fin 2 := ![0, 1]
def agf : Sf.Y → Fin 2 := ![0, 1, 1]
def ε : Bool → Prop := fun b => b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

theorem hag : ∀ y, agc (φ.f y) = agf y := by decide
theorem hG : φ.GInj agf {0} := by unfold SigHom.GInj; decide

section trees
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! #### The lottery tree `TL b` -/

/-- the outsider's two nodes, harmful action swapped -/
def U1 : GTree Sc Bool K := .decision 1 ![.outcome true, .outcome false]
def U2 : GTree Sc Bool K := .decision 1 ![.outcome false, .outcome true]
def U2f : GTree Sf Bool K := .decision 2 ![.outcome false, .outcome true]
def U1f : GTree Sf Bool K := .decision 1 ![.outcome true, .outcome false]

/-- coarse: `0` hands over to a fair coin over the outsider's two nodes (`x`) or stops (`y`,
harm iff `b`) -/
def TL (b : Bool) : GTree Sc Bool K :=
  .decision 0 ![.chance (.fin 1) ![1/2, 1/2] ![U1, U2], .outcome b]
/-- split -/
def TLf (b : Bool) : GTree Sf Bool K :=
  .decision 0 ![.chance (.fin 1) ![1/2, 1/2] ![U1f, U2f], .outcome b]

def isoU1 : TIso φ id (U1f (K := K)) U1 :=
  .decision 1 fun (c : Fin 2) => match c with
    | 0 => .outcome true
    | 1 => .outcome false
def isoU2 : TIso φ id (U2f (K := K)) U2 :=
  .decision 2 fun (c : Fin 2) => match c with
    | 0 => .outcome false
    | 1 => .outcome true

def isoL (b : Bool) : TIso φ id (TLf (K := K) b) (TL b) :=
  .decision 0 fun (a : Fin 2) => match a with
    | 0 => .chance (.fin 1) ![1/2, 1/2] fun (i : Fin 2) => match i with
      | 0 => isoU1
      | 1 => isoU2
    | 1 => .outcome b

/-- "hand over, coin to the first node, harmful action" -/
def qL (b : Bool) : Path (TL (K := K) b) := .cons (.dec 0) (.cons (.chn 0) (.cons (.dec 0) .here))
/-- "stop" -/
def qS (b : Bool) : Path (TL (K := K) b) := .cons (.dec 1) .here

/-! #### The normaliser tree `TW` -/

/-- the group's nodes (one set, label `0`): harmful action only at `d2` -/
def D1 : GTree Sc Bool K := .decision 0 ![.outcome false, .outcome false]
def D2 : GTree Sc Bool K := .decision 0 ![.outcome false, .outcome true]
def D1f : GTree Sf Bool K := .decision 0 ![.outcome false, .outcome false]
def D2f : GTree Sf Bool K := .decision 0 ![.outcome false, .outcome true]

/-- coarse: a fair coin over the outsider's nodes `ka` (pass to `d1` or stop) and `kb` (harm or
pass to `d2`), one set -/
def TW : GTree Sc Bool K :=
  .chance (.fin 1) ![1/2, 1/2] ![.decision 1 ![D1, .outcome false], .decision 1 ![.outcome true, D2]]
/-- split: `kb` gets the label `2` -/
def TWf : GTree Sf Bool K :=
  .chance (.fin 1) ![1/2, 1/2] ![.decision 1 ![D1f, .outcome false], .decision 2 ![.outcome true, D2f]]

def isoD1 : TIso φ id (D1f (K := K)) D1 :=
  .decision 0 fun (c : Fin 2) => match c with
    | 0 => .outcome false
    | 1 => .outcome false
def isoD2 : TIso φ id (D2f (K := K)) D2 :=
  .decision 0 fun (c : Fin 2) => match c with
    | 0 => .outcome false
    | 1 => .outcome true

def isoW : TIso φ id (TWf (K := K)) TW :=
  .chance (.fin 1) ![1/2, 1/2] fun (i : Fin 2) => match i with
    | 0 => .decision 1 fun (a : Fin 2) => match a with
      | 0 => isoD1
      | 1 => .outcome false
    | 1 => .decision 2 fun (a : Fin 2) => match a with
      | 0 => .outcome true
      | 1 => isoD2

/-- the harm at `d2` -/
def qW : Path (TW (K := K)) := .cons (.chn 1) (.cons (.dec 1) (.cons (.dec 1) .here))

end trees

theorem wfL (b : Bool) : (TL (K := ℚ) b).WF := by cases b <;> decide +kernel
theorem wfLf (b : Bool) : (TLf (K := ℚ) b).WF := by cases b <;> decide +kernel
theorem wfW : (TW (K := ℚ)).WF := by decide +kernel
theorem wfWf : (TWf (K := ℚ)).WF := by decide +kernel

/-! #### The values -/

theorem Rb_lbods_L : (lbods ℚ).Rb Sc agc (TL false) ε {0} (qL false) = 1/2 := by decide +kernel
theorem Rb_lbods_Lf : (lbods ℚ).Rb Sf agf (TLf false) ε {0} ((isoL false).back (qL false)) = 0 := by
  decide +kernel

theorem Rb_quwods_L : (quwods (ownerInfos ℚ)).Rb Sc agc (TL true) ε {0} (qS true) = 1/2 := by decide +kernel
theorem Rb_quwods_Lf : (quwods (ownerInfos ℚ)).Rb Sf agf (TLf true) ε {0} ((isoL true).back (qS true)) = 0 := by
  decide +kernel

theorem Rb_eodksuw_W : (eodksuw (ownerInfos ℚ)).Rb Sc agc TW ε {0} qW = 1 := by decide +kernel
theorem Rb_eodksuw_Wf : (eodksuw (ownerInfos ℚ)).Rb Sf agf TWf ε {0} (isoW.back qW) = 1/2 := by decide +kernel
theorem Rb_eodksuw_t_W : (eodksuw_t ℚ).Rb Sc agc TW ε {0} qW = 1 := by decide +kernel
theorem Rb_eodksuw_t_Wf : (eodksuw_t ℚ).Rb Sf agf TWf ε {0} (isoW.back qW) = 1/2 := by decide +kernel

/-! #### Forward values -/

/-- the group's node of `TW` with the harmful action -/
def pW : Path (TW (K := ℚ)) := .cons (.chn 1) (.cons (.dec 1) .here)

theorem Rf_lbods_L : (lbods ℚ).Rf Sc agc (TL false) ε {0} .here = 1/2 := by decide +kernel
theorem Rf_lbods_Lf : (lbods ℚ).Rf Sf agf (TLf false) ε {0} ((isoL false).back .here) = 0 := by
  decide +kernel
theorem Rf_quwods_L : (quwods (ownerInfos ℚ)).Rf Sc agc (TL true) ε {0} .here = 1/2 := by decide +kernel
theorem Rf_quwods_Lf : (quwods (ownerInfos ℚ)).Rf Sf agf (TLf true) ε {0} ((isoL true).back .here) = 0 := by
  decide +kernel
theorem Rf_eodksuw_W : (eodksuw (ownerInfos ℚ)).Rf Sc agc TW ε {0} pW = 1 := by decide +kernel
theorem Rf_eodksuw_Wf : (eodksuw (ownerInfos ℚ)).Rf Sf agf TWf ε {0} (isoW.back pW) = 1/2 := by decide +kernel
theorem Rf_eodksuw_t_W : (eodksuw_t ℚ).Rf Sc agc TW ε {0} pW = 1 := by decide +kernel
theorem Rf_eodksuw_t_Wf : (eodksuw_t ℚ).Rf Sf agf TWf ε {0} (isoW.back pW) = 1/2 := by decide +kernel

end Examples.OIMex

open Examples.OIMex

/-- a value that falls under a merge sparing the group refutes (OIM) -/
theorem not_OIM_of {R : RF ℚ} {T₁ : GTree Sf Bool ℚ} {T : GTree Sc Bool ℚ} (h : TIso φ id T₁ T)
    (hT₁ : T₁.WF) (hT : T.WF) (q : Path T) (hq : q.subtree.isOutcome = true) (a b : ℚ) (hab : b < a)
    (h1 : R.Rb Sc agc T ε {0} q = a) (h2 : R.Rb Sf agf T₁ ε {0} (h.back q) = b) : ¬ R.OIM := by
  intro hax
  have := hax Sf Sc φ agf agc hag {0} hG h hT₁ hT ε q hq
  rw [h1, h2] at this
  exact absurd this (not_le.2 hab)

theorem lbods_not_OIM : ¬ (lbods ℚ).OIM :=
  not_OIM_of (isoL false) (wfLf false) (wfL false) (qL false) rfl _ _ (by norm_num) Rb_lbods_L Rb_lbods_Lf
theorem quwods_not_OIM : ¬ (quwods (ownerInfos ℚ)).OIM :=
  not_OIM_of (isoL true) (wfLf true) (wfL true) (qS true) rfl _ _ (by norm_num) Rb_quwods_L Rb_quwods_Lf
theorem eodksuw_not_OIM : ¬ (eodksuw (ownerInfos ℚ)).OIM :=
  not_OIM_of isoW wfWf wfW qW rfl _ _ (by norm_num) Rb_eodksuw_W Rb_eodksuw_Wf
theorem eodksuw_t_not_OIM : ¬ (eodksuw_t ℚ).OIM :=
  not_OIM_of isoW wfWf wfW qW rfl _ _ (by norm_num) Rb_eodksuw_t_W Rb_eodksuw_t_Wf

/-- a forward value that falls under a merge sparing the group refutes (OIMf) -/
theorem not_OIMf_of {R : RF ℚ} {T₁ : GTree Sf Bool ℚ} {T : GTree Sc Bool ℚ} (h : TIso φ id T₁ T)
    (hT₁ : T₁.WF) (hT : T.WF) (q : Path T) (hq : q.subtree.isGdec agc {0} = true) (a b : ℚ)
    (hab : b < a) (h1 : R.Rf Sc agc T ε {0} q = a) (h2 : R.Rf Sf agf T₁ ε {0} (h.back q) = b) :
    ¬ R.OIMf := by
  intro hax
  have := hax Sf Sc φ agf agc hag {0} hG h hT₁ hT ε q hq
  rw [h1, h2] at this
  exact absurd this (not_le.2 hab)

theorem lbods_not_OIMf : ¬ (lbods ℚ).OIMf :=
  not_OIMf_of (isoL false) (wfLf false) (wfL false) .here rfl _ _ (by norm_num) Rf_lbods_L Rf_lbods_Lf
theorem quwods_not_OIMf : ¬ (quwods (ownerInfos ℚ)).OIMf :=
  not_OIMf_of (isoL true) (wfLf true) (wfL true) .here rfl _ _ (by norm_num) Rf_quwods_L Rf_quwods_Lf
theorem eodksuw_not_OIMf : ¬ (eodksuw (ownerInfos ℚ)).OIMf :=
  not_OIMf_of isoW wfWf wfW pW rfl _ _ (by norm_num) Rf_eodksuw_W Rf_eodksuw_Wf
theorem eodksuw_t_not_OIMf : ¬ (eodksuw_t ℚ).OIMf :=
  not_OIMf_of isoW wfWf wfW pW rfl _ _ (by norm_num) Rf_eodksuw_t_W Rf_eodksuw_t_Wf

/-! ### The running example: the board splits `k`'s information set -/

namespace Examples.Hook

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the merge of `k`'s two labels (`2`, `3` with the board) into one (`2` without it) -/
def φB : SigHom SgB SgN where
  f := ![0, 1, 2, 2]
  e := fun y => finCongr (by fin_cases y <;> rfl)

theorem hagB : ∀ y, agN (φB.f y) = agB y := by decide

/-- the merge spares every group without `k` -/
theorem hook_GInj (G : Finset (Fin 3)) (hk : 2 ∉ G) : φB.GInj agB G := by
  intro y z e hy
  fin_cases y <;> fin_cases z <;> simp_all [φB, agB]

/-- the hook tree with the board, renamed onto the hook tree without it -/
def hookIso (q : K) : TIso φB id (TBK q) (TNK q) :=
  .decision 0 fun (b : Fin 2) => match b with
    | 0 => .outcome 1
    | 1 => .chance (.fin 1) ![1 - q, q] fun (i : Fin 2) => match i with
      | 0 => .outcome 2
      | 1 => .decision 1 fun (c : Fin 2) => match c with
        | 0 => .decision 2 fun (d : Fin 3) => match d with
          | 0 => .outcome 3 | 1 => .outcome 4 | 2 => .outcome 5
        | 1 => .decision 3 fun (d : Fin 3) => match d with
          | 0 => .outcome 6 | 1 => .outcome 7 | 2 => .outcome 8

theorem back_v3 (q : K) : (hookIso q).back (v3NK q) = v3K q := rfl
theorem back_v4 (q : K) : (hookIso q).back (v4NK q) = v4K q := rfl
theorem back_v6 (q : K) : (hookIso q).back (v6NK q) = v6K q := rfl

/-- **the observation as an instance of (OIM)**: the board is a split of `k`'s information set,
which spares `{j}`; it raises `j`'s backward responsibility at `v3` from `0` to `1` (for every
`q ∈ (0, 1]`), in accordance with `eodpsuw_t_OIM` -/
theorem eodpsuw_t_watched_split (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    φB.GInj agB Gj ∧
    (eodpsuw_t K).Rb SgN agN (TNK q) ε Gj (v3NK q) = 0 ∧
    (eodpsuw_t K).Rb SgB agB (TBK q) ε Gj ((hookIso q).back (v3NK q)) = 1 ∧
    (eodpsuw_t K).Rb SgN agN (TNK q) ε Gj (v3NK q) ≤
      (eodpsuw_t K).Rb SgB agB (TBK q) ε Gj ((hookIso q).back (v3NK q)) := by
  have hG := hook_GInj Gj (by decide)
  obtain ⟨a, b⟩ := eodpsuw_t_j_v3_q q h0 h1
  refine ⟨hG, b, by rw [back_v3]; exact a, ?_⟩
  exact eodpsuw_t_OIM SgB SgN φB agB agN hagB Gj hG (hookIso q) (wfTB q h0.le h1) (wfTN q h0.le h1) ε
    (v3NK q) rfl

/-! #### The member form: splitting `k`'s own set moves `k`'s values both ways -/

theorem odrsuw_t_k_v4_B : (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gk (v4 _) = 0 := by decide +kernel
theorem odrsuw_t_k_v4_N : (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gk (v4NK _) = 1 := by decide +kernel
theorem odrsuw_t_jk_v3_B : (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε {1, 2} (v3 _) = 1 := by decide +kernel
theorem odrsuw_t_jk_v3_N : (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε {1, 2} (v3N _) = 0 := by decide +kernel

/-- the board lowers `{k}`'s value at `v4` (`k` stayed after `j` stayed) from `1` to `0` -/
theorem eodpsuw_t_member_split_down :
    (eodpsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gk (v4NK _) = 1 ∧
      (eodpsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gk ((hookIso (1/4)).back (v4NK _)) = 0 :=
  ⟨(eodpsuw_t_eq_N (1/4) (by norm_num) (by norm_num) _ _).1.trans odrsuw_t_k_v4_N,
    (eodpsuw_t_eq_B (1/4) (by norm_num) (by norm_num) _ _).1.trans odrsuw_t_k_v4_B⟩

/-- the board raises `{j, k}`'s value at `v3` from `0` to `1` -/
theorem eodpsuw_t_member_split_up :
    (eodpsuw_t ℚ).Rb SgN agN (TN (1/4)) ε {1, 2} (v3N _) = 0 ∧
      (eodpsuw_t ℚ).Rb SgB agB (TB (1/4)) ε {1, 2} ((hookIso (1/4)).back (v3NK _)) = 1 :=
  ⟨(eodpsuw_t_eq_N (1/4) (by norm_num) (by norm_num) _ _).1.trans odrsuw_t_jk_v3_N,
    (eodpsuw_t_eq_B (1/4) (by norm_num) (by norm_num) _ _).1.trans odrsuw_t_jk_v3_B⟩

/-! #### odquwns (4) fails (OIM) on the running example -/

theorem odquwns_j_v6_N : (odquwns (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gj (v6N _) = 1 := by
  decide +kernel
theorem odquwns_j_v6_B : (odquwns (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gj (v6 _) = 0 := by
  decide +kernel

/-- `j`'s node -/
def pJN : Path (TN (1/4)) := .cons (.dec 1) (.cons (.chn 1) .here)

theorem odquwns_j_fwd_N : (odquwns (ownerInfos ℚ)).Rf SgN agN (TN (1/4)) ε Gj pJN = 1 := by
  decide +kernel
theorem odquwns_j_fwd_B : (odquwns (ownerInfos ℚ)).Rf SgB agB (TB (1/4)) ε Gj ((hookIso (1/4)).back pJN) = 0 := by
  decide +kernel

end Examples.Hook

open Examples.Hook in
/-- variant (4) violates (OIMf) on the running example: the board lowers `j`'s forward
responsibility from `1` to `0` -/
theorem odquwns_not_OIMf : ¬ (odquwns (ownerInfos ℚ)).OIMf := by
  intro hax
  have := hax SgB SgN φB agB agN hagB Gj (hook_GInj Gj (by decide)) (hookIso (1/4))
    (wfTB (1/4) (by norm_num) (by norm_num)) (wfTN (1/4) (by norm_num) (by norm_num)) ε
    pJN rfl
  rw [odquwns_j_fwd_N, odquwns_j_fwd_B] at this
  norm_num at this

open Examples.Hook in
/-- variant (4) violates (OIM) on the running example: the board lowers `{j}`'s value at `v6`
from `1` to `0` -/
theorem odquwns_not_OIM : ¬ (odquwns (ownerInfos ℚ)).OIM := by
  intro hax
  have := hax SgB SgN φB agB agN hagB Gj (hook_GInj Gj (by decide)) (hookIso (1/4))
    (wfTB (1/4) (by norm_num) (by norm_num)) (wfTN (1/4) (by norm_num) (by norm_num)) ε
    (v6N _) rfl
  rw [back_v6, odquwns_j_v6_N] at this
  have e : (odquwns (ownerInfos ℚ)).Rb SgB agB (TBK (1/4 : ℚ)) ε Gj (v6K (1/4 : ℚ)) = 0 := odquwns_j_v6_B
  rw [e] at this
  norm_num at this

/-! ### … over every ordered field -/

section K
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

local notation "κ" => Rat.castHom K
local notation "hκ" => (castQ_strictMono (K := K))

theorem lbods_not_OIM_K : ¬ (lbods K).OIM := RF.IsCast.not_oim (lbods_isCast κ hκ) hκ lbods_not_OIM
theorem quwods_not_OIM_K : ¬ (quwods (ownerInfos K)).OIM :=
  RF.IsCast.not_oim (quwods_isCast κ hκ) hκ quwods_not_OIM
theorem odquwns_not_OIM_K : ¬ (odquwns (ownerInfos K)).OIM :=
  RF.IsCast.not_oim (odquwns_isCast κ hκ) hκ odquwns_not_OIM
theorem eodksuw_not_OIM_K : ¬ (eodksuw (ownerInfos K)).OIM :=
  RF.IsCast.not_oim (eodksuw_isCast κ hκ) hκ eodksuw_not_OIM
theorem eodksuw_t_not_OIM_K : ¬ (eodksuw_t K).OIM := RF.IsCast.not_oim (eodksuw_t_isCast κ hκ) hκ eodksuw_t_not_OIM

theorem lbods_not_OIMf_K : ¬ (lbods K).OIMf := RF.IsCast.not_oimf (lbods_isCast κ hκ) hκ lbods_not_OIMf
theorem quwods_not_OIMf_K : ¬ (quwods (ownerInfos K)).OIMf :=
  RF.IsCast.not_oimf (quwods_isCast κ hκ) hκ quwods_not_OIMf
theorem odquwns_not_OIMf_K : ¬ (odquwns (ownerInfos K)).OIMf :=
  RF.IsCast.not_oimf (odquwns_isCast κ hκ) hκ odquwns_not_OIMf
theorem eodksuw_not_OIMf_K : ¬ (eodksuw (ownerInfos K)).OIMf :=
  RF.IsCast.not_oimf (eodksuw_isCast κ hκ) hκ eodksuw_not_OIMf
theorem eodksuw_t_not_OIMf_K : ¬ (eodksuw_t K).OIMf := RF.IsCast.not_oimf (eodksuw_t_isCast κ hκ) hκ eodksuw_t_not_OIMf

end K

end Responsibility

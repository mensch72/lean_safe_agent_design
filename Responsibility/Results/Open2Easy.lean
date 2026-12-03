import Responsibility.Results.SweepDom
import Responsibility.Results.SweepHHfail
import Responsibility.Results.Table1
import Responsibility.Results.GapsBIZP1

/-!
# Round 2: the cheap entries of the main radar

* **Strict causation's forward part.**  Lean's `clbodm` has forward value `0` (the paper defines
  none).  The example axioms (NWT), (NUT), (NFT), (NUD) prescribe forward value `1`, and (OPR)
  a strict increase of the forward value; with the constant `0` all five fail
  (`clbodm_not_NWT`, `clbodm_not_NUT`, `clbodm_not_NFT`, `clbodm_not_NUD`, `clbodm_not_OPR`).  They are
  statements about a forward part that variant 0 does not have, hence "n/a" in the tables;
  the theorems record what the convention gives.
* **(MAR) for strict causation** (`clbodm_MAR`): `R_b⁰` reads no probabilities, so the values `1`
  (missing the second chance) and `0` (outcome 6) hold for every `p`.
* **(GPA) fails for every function with (UFR)** (`not_GPA_of_UFR`): Lean's (GPA) does not
  require disjoint groups, and with `G = G'` it says `2 R_b ≤ R_b`.  Instances `clbodm_not_GPA` …
  `odquwns_not_GPA`.  (GA) is stated for disjoint groups, so it does not imply this (GPA); the
  radar's "GA ⇒ GPA" (`pareto_radar.EXTRA_IMPL`) holds only for the disjoint form.
* **(JFRpgr), (JFRci)**: `R_b⁰ ∈ {0, 1}` (`clbodm_JFRpgr`, `clbodm_JFRci`); the caps are `≤ 1`
  everywhere (`RF.cap_JFRpgr`, `RF.cap_JFRci`; `odrsuw_tv_JFRpgr` … `eodksuw_tv_JFRci`).
* **(DomZero) fails for strict causation** (`clbodm_not_DomZeroCI`, hence `clbodm_not_DomZeroPGR`):
  in `Examples.DomZero_clbodm` the alternative to the certain harm is a chance node whose safe
  branch has probability `0`; both actions have likelihood `1`, so the certain harm is
  root-dominant, but it makes the event certain (the node was not certain, by its shape).
  Under the positive-probability convention the witness is excluded (as for `clbodm_not_SEQ`).
* **(CALb⁰) fails for strict causation** (`clbodm_not_CALb0`): a risky lottery (`½`) against a
  safe one: (CALb⁰) asks `½`, `R_b⁰ = 0`.
* **(IZP1′) fails for strict causation** (`clbodm_not_IZP1'`): the witness of `clbodm_not_IZP'`
  removes one branch without decision nodes.
* **(PAMci) fails for odquws, odquwns** (`odquws_not_PAMci`, `odquwns_not_PAMci`): the witness of
  `odquws_not_PAM`, `odquwns_not_PAM` (`Examples.PAMfail_odquws_odquwns`) has every label once.
* **(DomZeroPGR) fails for odrsuw.tv** (`odrsuw_tv_not_DomZeroPGR`): on `Examples.DomCoin`
  odrsuw.t has `≥ 1`, so the cap has `1`.
* **(Loc) fails for odrsuw, eodpsuw, eodksuw, their atom closures and caps** (`odrsuw_not_Loc`,
  `eodpsuw_not_Loc`, `eodksuw_not_Loc`, `odrsuw_t_not_Loc`, `eodpsuw_t_not_Loc`, `eodksuw_t_not_Loc`,
  `odrsuw_tv_not_Loc`, `eodpsuw_tv_not_Loc`, `eodksuw_tv_not_Loc`): in the zero-reach tree `L 0` the
  lone node `U1` is reached with probability `0`, so it is in no scenario's reachable set and
  its forward value is `0`; as a tree of its own it has `1`.  (LocPos), the form on trees with
  positive probabilities, holds for all of them.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Strict causation: forward axioms (n/a; with the convention `R_f⁰ = 0` they fail) -/

theorem clbodm_not_NWT : ¬ (clbodm K).NWT := fun h => by
  have h' : (0 : K) = 1 := h
  norm_num at h'
theorem clbodm_not_NUT : ¬ (clbodm K).NUT := fun h => by
  have h' : (0 : K) = 1 := h
  norm_num at h'
theorem clbodm_not_NFT : ¬ (clbodm K).NFT := fun h => by
  have h' : (0 : K) = 1 := h
  norm_num at h'
theorem clbodm_not_NUD : ¬ (clbodm K).NUD := fun h => by
  have h' : (0 : K) = 1 := h
  norm_num at h'

theorem clbodm_not_OPR : ¬ (clbodm K).OPR := fun h =>
  lt_irrefl (0 : K) (h 0 (1 / 2) 0 1 le_rfl (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, le_rfl, rfl⟩)).1

/-! ### (MAR) for strict causation -/

open Examples in
theorem clbodm_MAR : (clbodm ℚ).MAR := by
  intro p _ _
  have h5 : Rb_clbodm Multiple.ag Multiple.G Multiple.ε (Multiple.T p) (Multiple.v5 p) = 1 := by
    unfold Rb_clbodm; rfl
  have h6 : Rb_clbodm Multiple.ag Multiple.G Multiple.ε (Multiple.T p) (Multiple.v6 p) = 0 := by
    unfold Rb_clbodm; rfl
  show Rb_clbodm Multiple.ag Multiple.G Multiple.ε (Multiple.T p) (Multiple.v6 p) <
    Rb_clbodm Multiple.ag Multiple.G Multiple.ε (Multiple.T p) (Multiple.v5 p)
  rw [h5, h6]
  norm_num

/-! ### (GPA) without disjointness -/

open Examples in
theorem not_GPA_of_UFR (R : RF ℚ) (hU : R.UFR) : ¬ R.GPA := by
  intro h
  have := (h Shoot.Sg Shoot.ag Shoot.T (by decide +kernel) Shoot.ε Shoot.G Shoot.G Shoot.v6).1
  rw [Finset.union_self, show R.Rb Shoot.Sg Shoot.ag Shoot.T Shoot.ε Shoot.G Shoot.v6 = 1 from hU]
    at this
  norm_num at this

theorem clbodm_not_GPA : ¬ (clbodm ℚ).GPA := not_GPA_of_UFR _ clbodm_UFR
theorem lbods_not_GPA : ¬ (lbods ℚ).GPA := not_GPA_of_UFR _ lbods_UFR
theorem quwods_not_GPA : ¬ (quwods (ownerInfos ℚ)).GPA := not_GPA_of_UFR _ quwods_UFR
theorem odquws_not_GPA : ¬ (odquws (ownerInfos ℚ)).GPA := not_GPA_of_UFR _ odquws_UFR
theorem odquwns_not_GPA : ¬ (odquwns (ownerInfos ℚ)).GPA := not_GPA_of_UFR _ odquwns_UFR

/-! ### (JFRpgr), (JFRci) -/

theorem Rb_clbodm_le_one {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (G : Group I)
    (ε : Event O) [DecidablePred ε] (T : GTree S O K) (p : Path T) : Rb_clbodm ag G ε T p ≤ 1 := by
  unfold Rb_clbodm; split <;> norm_num

theorem clbodm_JFRpgr : (clbodm K).JFRpgr := fun _ ag T _ ε _ G _ _ q _ => Rb_clbodm_le_one ag G ε T q
theorem clbodm_JFRci : (clbodm K).JFRci := fun _ ag T _ ε _ G _ q _ _ => Rb_clbodm_le_one ag G ε T q

namespace RF

theorem cap_JFRpgr (R : RF K) : R.cap.JFRpgr := fun _ _ _ _ _ _ _ _ _ _ _ => min_le_right _ _
theorem cap_JFRci (R : RF K) : R.cap.JFRci := fun _ _ _ _ _ _ _ _ _ _ _ => min_le_right _ _

end RF

theorem odrsuw_tv_JFRpgr : (odrsuw_tv K).JFRpgr := (odrsuw_t K).cap_JFRpgr
theorem odrsuw_tv_JFRci : (odrsuw_tv K).JFRci := (odrsuw_t K).cap_JFRci
theorem eodpsuw_tv_JFRpgr : (eodpsuw_tv K).JFRpgr := (eodpsuw_t K).cap_JFRpgr
theorem eodpsuw_tv_JFRci : (eodpsuw_tv K).JFRci := (eodpsuw_t K).cap_JFRci
theorem eodksuw_tv_JFRpgr : (eodksuw_tv K).JFRpgr := (eodksuw_t K).cap_JFRpgr
theorem eodksuw_tv_JFRci : (eodksuw_tv K).JFRci := (eodksuw_t K).cap_JFRci

/-! ### (DomZero) for strict causation -/

namespace Examples.DomZero_clbodm

abbrev Sg : Sig := { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Unit := fun _ => ()
def ε : Fin 2 → Prop := fun o => o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))
def G : Finset Unit := {()}

/-- action `0`: the harmful outcome; action `1`: a chance node, safe with probability `0` -/
def T : GTree Sg (Fin 2) ℚ := .decision 0 ![.outcome 1, .chance (.fin 1) ![0, 1] ![.outcome 0, .outcome 1]]

def σ : Profile Sg := fun _ => 0
def o : Path T := .cons (.dec 0) .here

theorem wf : T.WF := by decide +kernel
theorem dom : RootDom ag ε T G σ := rootDom_of_check (by decide +kernel)
theorem Rb_clbodm_o : Rb_clbodm ag G ε T o = 1 := by decide +kernel

end Examples.DomZero_clbodm

open Examples.DomZero_clbodm in
theorem clbodm_not_DomZeroCI : ¬ (clbodm ℚ).DomZeroCI := by
  intro h
  have := h Sg ag T wf ε G (by decide +kernel) σ (fun H hH hne => by
    rw [(Finset.Nonempty.subset_singleton_iff hne).1 hH]; exact dom) o rfl (by decide +kernel)
  have e : Rb_clbodm ag G ε T o = 0 := this
  rw [Rb_clbodm_o] at e
  norm_num at e

theorem clbodm_not_DomZeroPGR : ¬ (clbodm ℚ).DomZeroPGR := fun h =>
  clbodm_not_DomZeroCI (RF.DomZeroPGR_DomZeroCI _ h)

/-! ### (CALb⁰) for strict causation -/

namespace Examples.Calb0_clbodm

abbrev Sg : Sig := { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Unit := fun _ => ()
def ε : Fin 2 → Prop := fun o => o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))

def child : Fin 2 → GTree Sg (Fin 2) ℚ :=
  ![.chance (.fin 1) ![1 / 2, 1 / 2] ![.outcome 1, .outcome 0], .outcome 0]

theorem wf : (GTree.decision (S := Sg) 0 child).WF := by decide +kernel

end Examples.Calb0_clbodm

open Examples.Calb0_clbodm in
theorem clbodm_not_CALb0 : ¬ (clbodm ℚ).CALb0 := by
  intro h
  have e := h Sg ag 0 child ε {()} wf (by decide) (Finset.mem_singleton_self _) 0
    (.cons (.chn 0) .here) rfl
  exact absurd e (by decide +kernel)

/-! ### (IZP1′) for strict causation -/

open Examples.IZPfail_clbodm in
theorem clbodm_not_IZP1' : ¬ (clbodm ℚ).IZP1' := by
  intro hax
  have := (hax Sg ag wf wf' h ε {()} (by decide +kernel) q).1 rfl
  have h1 : (Rb_clbodm (K := ℚ)) ag {()} ε T' q = Rb_clbodm ag {()} ε T (h.back IZP.bk q) := this
  rw [Rb_clbodm_T', Rb_clbodm_T] at h1
  norm_num at h1

/-! ### (PAMci) for odquws, odquwns -/

open Examples.PAMfail_odquws_odquwns in
theorem odquws_not_PAMci : ¬ (odquws (ownerInfos ℚ)).PAMci := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {1} q hlab hloc (by decide) rfl (by decide +kernel) r hr
  have h1 : (Rb_odquws (K := ℚ)) ownerInfo ag' {1} ε T' (q.append r) ≤
      Rb_odquws ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_odquws_T', Rb_odquws_T] at h1
  norm_num at h1

open Examples.PAMfail_odquws_odquwns in
theorem odquwns_not_PAMci : ¬ (odquwns (ownerInfos ℚ)).PAMci := by
  intro hax
  have := hax Sg (.fin 0) ag 1 wf wf' h ε {1} q hlab hloc (by decide) rfl (by decide +kernel) r hr
  have h1 : (Rb_odquwns (K := ℚ)) ownerInfo ag' {1} ε T' (q.append r) ≤
      Rb_odquwns ownerInfo ag {1} ε T (h.back CAM.bk (q.append r)) := this
  rw [Rb_odquwns_T', Rb_odquwns_T] at h1
  norm_num at h1

/-! ### (DomZeroPGR) for odrsuw.tv -/

open Examples.DomCoin in
theorem odrsuw_tv_not_DomZeroPGR : ¬ (odrsuw_tv ℚ).DomZeroPGR := by
  intro h
  have := h Sg ag T wf ε G pgr σ (fun H hH hne => by
    rw [(Finset.Nonempty.subset_singleton_iff hne).1 hH]; exact dom) o o_outcome o_follows
  have hle : (odrsuw (ownerInfos ℚ)).Rb Sg ag T ε G o ≤ (odrsuw_t ℚ).Rb Sg ag T ε G o :=
    RF.le_atomClosure_Rb_self (odrsuw (ownerInfos ℚ)) ag T ε odrsuw_ownOnly o
  have e : (odrsuw (ownerInfos ℚ)).Rb Sg ag T ε G o = 1 := Rb_odrsuw_o
  have e2 : min ((odrsuw_t ℚ).Rb Sg ag T ε G o) 1 = 0 := this
  rw [min_eq_right (by rw [← e]; exact hle)] at e2
  norm_num at e2

/-! ### (Loc) for the variant-6 family -/

open Examples Examples.ZeroReach in
theorem not_Loc_of_zeroReach (R : RF ℚ)
    (h : R.Rf Sg ag (L (0 : ℚ)) MinProb.ε G (vU1L (0 : ℚ)) ≠ R.Rf Sg ag U1 MinProb.ε G .here) : ¬ R.Loc :=
  fun hL => h (hL Sg ag (L (0 : ℚ)) (wfL 0 le_rfl zero_le_one) MinProb.ε G (vU1L (0 : ℚ)) (some 0) rfl
    (by decide) (countL_i 0))

open Examples Examples.ZeroReach in
theorem odrsuw_not_Loc : ¬ (odrsuw (ownerInfos ℚ)).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem eodpsuw_not_Loc : ¬ (eodpsuw (ownerInfos ℚ)).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem eodksuw_not_Loc : ¬ (eodksuw (ownerInfos ℚ)).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem odrsuw_t_not_Loc : ¬ (odrsuw_t ℚ).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem eodpsuw_t_not_Loc : ¬ (eodpsuw_t ℚ).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem eodksuw_t_not_Loc : ¬ (eodksuw_t ℚ).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem odrsuw_tv_not_Loc : ¬ (odrsuw_tv ℚ).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem eodpsuw_tv_not_Loc : ¬ (eodpsuw_tv ℚ).Loc := not_Loc_of_zeroReach _ (by decide +kernel)
open Examples Examples.ZeroReach in
theorem eodksuw_tv_not_Loc : ¬ (eodksuw_tv ℚ).Loc := not_Loc_of_zeroReach _ (by decide +kernel)

end Responsibility

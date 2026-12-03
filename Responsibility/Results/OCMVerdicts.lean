import Responsibility.Results.OCM
import Responsibility.Results.LiftK
import Responsibility.Results.WeightedAgree
import Responsibility.Results.GapsBGSA
import Responsibility.Results.Cap
import Responsibility.Results.ClaimsDCap

/-!
# (OCM) and (OCMci): verdicts

Variant 0 has both (`clbodm_OCM`, `Results/OCM.lean`).  Every other function examined fails
(OCMci), hence (OCM), on one of three small trees with complete information everywhere
(agent `0` = the group, agent `1` the outsider whose node `v` becomes a fair coin):

* `TA` (**the reliance tree**): `0` either stops (safe) or goes on to `v`; there the outsider
  either hands back to `0`, who then chooses between a fair lottery over harm and safety and a
  safe outcome, or passes to a fair lottery.  At the harmful outcome after "go on, hand back,
  lottery", the worst-case scenario functions charge `1/2` with the outsider deciding (the
  scenario in which the outsider hands back charges only the lottery; the one in which it
  passes charges only "go on"), and `3/4` when the outsider is a fair coin: both partial
  risks now count in the same scenario.  Values for lbods (1), odrsuw, odrsuw.t, eodpsuw,
  eodpsuw.t, eodksuw, eodksuw.t, all `≤ 1`, so the caps fail too.
* `TB` (**the blind tree**): `0` goes on to `v` or stops; the outsider chooses one of two nodes of
  one information set of `0`, at which the harmful action is swapped.  At "go on, left, L",
  odquws (3) goes from `1` to `3/2` and odquwns (4) from `0` to `1/2`: under the coin,
  going on is already a risk because `0` cannot tell the two nodes apart.
* `TC`: `0` harms directly or leaves it to `v` (harm or not).  quwods (2) charges the direct
  harm `0` while the outsider might harm anyway (worst case), and `1/2` under the coin.

All values are kernel computations over `ℚ`; the refutations are carried to every ordered
field by `RF.IsCast.not_ocmci` (`…_K`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

namespace Examples.OCMex

/-- labels `0`, `2` (agent `0`) and `1` (agent `1`), two actions each -/
abbrev Sg : Sig where
  Y := Fin 3
  ys := [0, 1, 2]
  mem_ys := fun y => by fin_cases y <;> simp
  act := fun _ => .fin 1

def ag : Sg.Y → Fin 2 := ![0, 1, 0]
def ε : Bool → Prop := fun b => b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

section trees
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! #### The reliance tree `TA` -/

/-- a fair lottery, harm first -/
def lotH : GTree Sg Bool K := .chance (.fin 1) ![1/2, 1/2] ![.outcome true, .outcome false]
/-- a fair lottery, safe first -/
def lotS : GTree Sg Bool K := .chance (.fin 1) ![1/2, 1/2] ![.outcome false, .outcome true]
/-- the group's second node: the lottery or safety -/
def D4 : GTree Sg Bool K := .decision 2 ![lotH, .outcome false]

abbrev TA : GTree Sg Bool K := .decision 0 ![.outcome false, .decision 1 ![D4, lotS]]
abbrev TA' : GTree Sg Bool K :=
  .decision 0 ![.outcome false, .chance (Sg.act 1) ![1/2, 1/2] ![D4, lotS]]

def dA : Ctx (SigHom.id Sg) OCM (TA (K := K)) TA' :=
  @Ctx.decision Sg Sg Bool K (SigHom.id Sg) OCM 0 _ _ fun (a : Fin 2) =>
    match a with
    | 0 => Ctx.outcome false
    | 1 => .here (OCM.toChn (S := Sg) 1 ![1/2, 1/2] ![D4, lotS])

/-- the harmful outcome after "go on, hand back, lottery" -/
def qA : Path (TA' (K := K)) :=
  .cons (.dec 1) (.cons (.chn 0) (.cons (.dec 0) (.cons (.chn 0) .here)))

/-! #### The blind tree `TB` -/

def V1 : GTree Sg Bool K := .decision 2 ![.outcome true, .outcome false]
def V2 : GTree Sg Bool K := .decision 2 ![.outcome false, .outcome true]

abbrev TB : GTree Sg Bool K := .decision 0 ![.decision 1 ![V1, V2], .outcome false]
abbrev TB' : GTree Sg Bool K := .decision 0 ![.chance (Sg.act 1) ![1/2, 1/2] ![V1, V2], .outcome false]

def dB : Ctx (SigHom.id Sg) OCM (TB (K := K)) TB' :=
  @Ctx.decision Sg Sg Bool K (SigHom.id Sg) OCM 0 _ _ fun (a : Fin 2) =>
    match a with
    | 0 => .here (OCM.toChn (S := Sg) 1 ![1/2, 1/2] ![V1, V2])
    | 1 => Ctx.outcome false

/-- the harmful outcome after "go on, left, L" -/
def qB : Path (TB' (K := K)) := .cons (.dec 0) (.cons (.chn 0) (.cons (.dec 0) .here))

/-! #### The direct-harm tree `TC` -/

abbrev TC : GTree Sg Bool K := .decision 0 ![.outcome true, .decision 1 ![.outcome false, .outcome true]]
abbrev TC' : GTree Sg Bool K :=
  .decision 0 ![.outcome true, .chance (Sg.act 1) ![1/2, 1/2] ![.outcome false, .outcome true]]

def dC : Ctx (SigHom.id Sg) OCM (TC (K := K)) TC' :=
  @Ctx.decision Sg Sg Bool K (SigHom.id Sg) OCM 0 _ _ fun (a : Fin 2) =>
    match a with
    | 0 => Ctx.outcome true
    | 1 => .here (OCM.toChn (S := Sg) 1 ![1/2, 1/2] ![.outcome false, .outcome true])

/-- the direct harm -/
def qC : Path (TC' (K := K)) := .cons (.dec 0) .here

end trees

theorem wfA : (TA (K := ℚ)).WF := by decide +kernel
theorem wfA' : (TA' (K := ℚ)).WF := by decide +kernel
theorem wfB : (TB (K := ℚ)).WF := by decide +kernel
theorem wfB' : (TB' (K := ℚ)).WF := by decide +kernel
theorem wfC : (TC (K := ℚ)).WF := by decide +kernel
theorem wfC' : (TC' (K := ℚ)).WF := by decide +kernel

theorem condA : ∀ l ∈ (dA (K := ℚ)).locals, ag l.2.2.label ∉ ({0} : Finset (Fin 2)) ∧ l.2.2.Pos ∧
    (TA (K := ℚ)).countLabel l.2.2.label = 1 ∧ (TA' (K := ℚ)).countLabel l.2.2.label = 0 := by
  decide +kernel
theorem condB : ∀ l ∈ (dB (K := ℚ)).locals, ag l.2.2.label ∉ ({0} : Finset (Fin 2)) ∧ l.2.2.Pos ∧
    (TB (K := ℚ)).countLabel l.2.2.label = 1 ∧ (TB' (K := ℚ)).countLabel l.2.2.label = 0 := by
  decide +kernel
theorem condC : ∀ l ∈ (dC (K := ℚ)).locals, ag l.2.2.label ∉ ({0} : Finset (Fin 2)) ∧ l.2.2.Pos ∧
    (TC (K := ℚ)).countLabel l.2.2.label = 1 ∧ (TC' (K := ℚ)).countLabel l.2.2.label = 0 := by
  decide +kernel

/-! #### The values -/

theorem Rb_lbods_A' : (lbods ℚ).Rb Sg ag TA' ε {0} qA = 3/4 := by decide +kernel
theorem Rb_lbods_A : (lbods ℚ).Rb Sg ag TA ε {0} (dA.back OCM.bk qA) = 1/2 := by decide +kernel
theorem Rb_odrsuw_A' : (odrsuw (ownerInfos ℚ)).Rb Sg ag TA' ε {0} qA = 3/4 := by decide +kernel
theorem Rb_odrsuw_A : (odrsuw (ownerInfos ℚ)).Rb Sg ag TA ε {0} (dA.back OCM.bk qA) = 1/2 := by decide +kernel
theorem Rb_odrsuw_t_A' : (odrsuw_t ℚ).Rb Sg ag TA' ε {0} qA = 3/4 := by decide +kernel
theorem Rb_odrsuw_t_A : (odrsuw_t ℚ).Rb Sg ag TA ε {0} (dA.back OCM.bk qA) = 1/2 := by decide +kernel

theorem Rb_quwods_C' : (quwods (ownerInfos ℚ)).Rb Sg ag TC' ε {0} qC = 1/2 := by decide +kernel
theorem Rb_quwods_C : (quwods (ownerInfos ℚ)).Rb Sg ag TC ε {0} (dC.back OCM.bk qC) = 0 := by decide +kernel

theorem Rb_odquws_B' : (odquws (ownerInfos ℚ)).Rb Sg ag TB' ε {0} qB = 3/2 := by decide +kernel
theorem Rb_odquws_B : (odquws (ownerInfos ℚ)).Rb Sg ag TB ε {0} (dB.back OCM.bk qB) = 1 := by decide +kernel
theorem Rb_odquwns_B' : (odquwns (ownerInfos ℚ)).Rb Sg ag TB' ε {0} qB = 1/2 := by decide +kernel
theorem Rb_odquwns_B : (odquwns (ownerInfos ℚ)).Rb Sg ag TB ε {0} (dB.back OCM.bk qB) = 0 := by decide +kernel

/-! The weighted functions agree with odrsuw (resp. odrsuw.t) on `TA` and `TA'`: the group has
complete information, no chance node splits a label. -/

theorem ciA (y : Fin 3) (_ : ag y ∈ ({0} : Finset (Fin 2))) : (TA (K := ℚ)).countLabel y ≤ 1 := by
  revert y; decide +kernel
theorem ciA' (y : Fin 3) (_ : ag y ∈ ({0} : Finset (Fin 2))) : (TA' (K := ℚ)).countLabel y ≤ 1 := by
  revert y; decide +kernel
theorem ncsA : (TA (K := ℚ)).noChanceSplit = true := by decide +kernel
theorem ncsA' : (TA' (K := ℚ)).noChanceSplit = true := by decide +kernel
theorem prA : ∀ y, ∀ q ∈ positionsWithLabel y (TA (K := ℚ)), ∀ q' ∈ positionsWithLabel y TA,
    q.prob = q'.prob := by decide +kernel
theorem prA' : ∀ y, ∀ q ∈ positionsWithLabel y (TA' (K := ℚ)), ∀ q' ∈ positionsWithLabel y TA',
    q.prob = q'.prob := by decide +kernel

theorem Rb_eodpsuw_A' : (eodpsuw (ownerInfos ℚ)).Rb Sg ag TA' ε {0} qA = 3/4 :=
  (eodpsuw_eq_odrsuw_of_ci Sg ag _ wfA' ε {0} ciA' qA).1.trans Rb_odrsuw_A'
theorem Rb_eodpsuw_A : (eodpsuw (ownerInfos ℚ)).Rb Sg ag TA ε {0} (dA.back OCM.bk qA) = 1/2 :=
  (eodpsuw_eq_odrsuw_of_ci Sg ag _ wfA ε {0} ciA _).1.trans Rb_odrsuw_A
theorem Rb_eodpsuw_t_A' : (eodpsuw_t ℚ).Rb Sg ag TA' ε {0} qA = 3/4 :=
  (eodpsuw_t_eq_odrsuw_t_of_noChanceSplit Sg ag _ wfA' ncsA' ε {0} qA).1.trans Rb_odrsuw_t_A'
theorem Rb_eodpsuw_t_A : (eodpsuw_t ℚ).Rb Sg ag TA ε {0} (dA.back OCM.bk qA) = 1/2 :=
  (eodpsuw_t_eq_odrsuw_t_of_noChanceSplit Sg ag _ wfA ncsA ε {0} _).1.trans Rb_odrsuw_t_A
theorem Rb_eodksuw_A' : (eodksuw (ownerInfos ℚ)).Rb Sg ag TA' ε {0} qA = 3/4 :=
  (eodksuw_eq_odrsuw_of_ncs Sg ag _ wfA' ncsA' prA' ε {0} qA).1.trans Rb_odrsuw_A'
theorem Rb_eodksuw_A : (eodksuw (ownerInfos ℚ)).Rb Sg ag TA ε {0} (dA.back OCM.bk qA) = 1/2 :=
  (eodksuw_eq_odrsuw_of_ncs Sg ag _ wfA ncsA prA ε {0} _).1.trans Rb_odrsuw_A
theorem Rb_eodksuw_t_A' : (eodksuw_t ℚ).Rb Sg ag TA' ε {0} qA = 3/4 :=
  (eodksuw_t_eq_odrsuw_t_of_ncs Sg ag _ wfA' ncsA' prA' ε {0} qA).1.trans Rb_odrsuw_t_A'
theorem Rb_eodksuw_t_A : (eodksuw_t ℚ).Rb Sg ag TA ε {0} (dA.back OCM.bk qA) = 1/2 :=
  (eodksuw_t_eq_odrsuw_t_of_ncs Sg ag _ wfA ncsA prA ε {0} _).1.trans Rb_odrsuw_t_A

end Examples.OCMex

open Examples.OCMex

/-- values `1/2` before and `3/4` after the conversion on the reliance tree refute (OCMci) -/
theorem not_OCMci_of_A (R : RF ℚ) (h1 : R.Rb Sg ag TA' ε {0} qA = 3/4)
    (h2 : R.Rb Sg ag TA ε {0} (dA.back OCM.bk qA) = 1/2) : ¬ R.OCMci := by
  intro hax
  have := hax Sg ag wfA wfA' dA ε {0} condA qA rfl
  rw [h1, h2] at this
  norm_num at this

/-- the same for the cap `min(·, 1)` (both values are below `1`) -/
theorem not_OCMci_cap_of_A (R : RF ℚ) (h1 : R.Rb Sg ag TA' ε {0} qA = 3/4)
    (h2 : R.Rb Sg ag TA ε {0} (dA.back OCM.bk qA) = 1/2) : ¬ R.cap.OCMci := by
  refine not_OCMci_of_A _ ?_ ?_
  · show min (R.Rb _ _ _ _ _ _) 1 = 3/4
    rw [h1]; norm_num
  · show min (R.Rb _ _ _ _ _ _) 1 = 1/2
    rw [h2]; norm_num

theorem not_OCMci_of_B (R : RF ℚ) (a b : ℚ) (hab : b < a) (h1 : R.Rb Sg ag TB' ε {0} qB = a)
    (h2 : R.Rb Sg ag TB ε {0} (dB.back OCM.bk qB) = b) : ¬ R.OCMci := by
  intro hax
  have := hax Sg ag wfB wfB' dB ε {0} condB qB rfl
  rw [h1, h2] at this
  exact absurd this (not_le.2 hab)

theorem not_OCMci_of_C (R : RF ℚ) (h1 : R.Rb Sg ag TC' ε {0} qC = 1/2)
    (h2 : R.Rb Sg ag TC ε {0} (dC.back OCM.bk qC) = 0) : ¬ R.OCMci := by
  intro hax
  have := hax Sg ag wfC wfC' dC ε {0} condC qC rfl
  rw [h1, h2] at this
  norm_num at this

theorem not_OCM_of_not_OCMci {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R : RF K) (h : ¬ R.OCMci) : ¬ R.OCM := fun h' => h (R.OCMci_of_OCM h')

/-! ### The verdicts over `ℚ` -/

theorem lbods_not_OCMci : ¬ (lbods ℚ).OCMci := not_OCMci_of_A _ Rb_lbods_A' Rb_lbods_A
theorem quwods_not_OCMci : ¬ (quwods (ownerInfos ℚ)).OCMci := not_OCMci_of_C _ Rb_quwods_C' Rb_quwods_C
theorem odquws_not_OCMci : ¬ (odquws (ownerInfos ℚ)).OCMci :=
  not_OCMci_of_B _ (3/2) 1 (by norm_num) Rb_odquws_B' Rb_odquws_B
theorem odquwns_not_OCMci : ¬ (odquwns (ownerInfos ℚ)).OCMci :=
  not_OCMci_of_B _ (1/2) 0 (by norm_num) Rb_odquwns_B' Rb_odquwns_B
theorem odrsuw_not_OCMci : ¬ (odrsuw (ownerInfos ℚ)).OCMci := not_OCMci_of_A _ Rb_odrsuw_A' Rb_odrsuw_A
theorem odrsuw_t_not_OCMci : ¬ (odrsuw_t ℚ).OCMci := not_OCMci_of_A _ Rb_odrsuw_t_A' Rb_odrsuw_t_A
theorem eodpsuw_not_OCMci : ¬ (eodpsuw (ownerInfos ℚ)).OCMci := not_OCMci_of_A _ Rb_eodpsuw_A' Rb_eodpsuw_A
theorem eodpsuw_t_not_OCMci : ¬ (eodpsuw_t ℚ).OCMci := not_OCMci_of_A _ Rb_eodpsuw_t_A' Rb_eodpsuw_t_A
theorem eodksuw_not_OCMci : ¬ (eodksuw (ownerInfos ℚ)).OCMci := not_OCMci_of_A _ Rb_eodksuw_A' Rb_eodksuw_A
theorem eodksuw_t_not_OCMci : ¬ (eodksuw_t ℚ).OCMci := not_OCMci_of_A _ Rb_eodksuw_t_A' Rb_eodksuw_t_A
theorem eodpsuw_v_not_OCMci : ¬ (eodpsuw_v ℚ).OCMci := not_OCMci_cap_of_A _ Rb_eodpsuw_A' Rb_eodpsuw_A
theorem eodpsuw_tv_not_OCMci : ¬ (eodpsuw_tv ℚ).OCMci := not_OCMci_cap_of_A _ Rb_eodpsuw_t_A' Rb_eodpsuw_t_A
theorem eodksuw_v_not_OCMci : ¬ (eodksuw_v ℚ).OCMci := not_OCMci_cap_of_A _ Rb_eodksuw_A' Rb_eodksuw_A
theorem eodksuw_tv_not_OCMci : ¬ (eodksuw_tv ℚ).OCMci := not_OCMci_cap_of_A _ Rb_eodksuw_t_A' Rb_eodksuw_t_A

theorem lbods_not_OCM : ¬ (lbods ℚ).OCM := not_OCM_of_not_OCMci _ lbods_not_OCMci
theorem quwods_not_OCM : ¬ (quwods (ownerInfos ℚ)).OCM := not_OCM_of_not_OCMci _ quwods_not_OCMci
theorem odquws_not_OCM : ¬ (odquws (ownerInfos ℚ)).OCM := not_OCM_of_not_OCMci _ odquws_not_OCMci
theorem odquwns_not_OCM : ¬ (odquwns (ownerInfos ℚ)).OCM := not_OCM_of_not_OCMci _ odquwns_not_OCMci
theorem odrsuw_not_OCM : ¬ (odrsuw (ownerInfos ℚ)).OCM := not_OCM_of_not_OCMci _ odrsuw_not_OCMci
theorem odrsuw_t_not_OCM : ¬ (odrsuw_t ℚ).OCM := not_OCM_of_not_OCMci _ odrsuw_t_not_OCMci
theorem eodpsuw_not_OCM : ¬ (eodpsuw (ownerInfos ℚ)).OCM := not_OCM_of_not_OCMci _ eodpsuw_not_OCMci
theorem eodpsuw_t_not_OCM : ¬ (eodpsuw_t ℚ).OCM := not_OCM_of_not_OCMci _ eodpsuw_t_not_OCMci
theorem eodksuw_not_OCM : ¬ (eodksuw (ownerInfos ℚ)).OCM := not_OCM_of_not_OCMci _ eodksuw_not_OCMci
theorem eodksuw_t_not_OCM : ¬ (eodksuw_t ℚ).OCM := not_OCM_of_not_OCMci _ eodksuw_t_not_OCMci
theorem eodpsuw_v_not_OCM : ¬ (eodpsuw_v ℚ).OCM := not_OCM_of_not_OCMci _ eodpsuw_v_not_OCMci
theorem eodpsuw_tv_not_OCM : ¬ (eodpsuw_tv ℚ).OCM := not_OCM_of_not_OCMci _ eodpsuw_tv_not_OCMci
theorem eodksuw_v_not_OCM : ¬ (eodksuw_v ℚ).OCM := not_OCM_of_not_OCMci _ eodksuw_v_not_OCMci
theorem eodksuw_tv_not_OCM : ¬ (eodksuw_tv ℚ).OCM := not_OCM_of_not_OCMci _ eodksuw_tv_not_OCMci

/-! ### … over every ordered field -/

section K
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

local notation "φ" => Rat.castHom K
local notation "hφ" => (castQ_strictMono (K := K))

theorem lbods_not_OCMci_K : ¬ (lbods K).OCMci := RF.IsCast.not_ocmci (lbods_isCast φ hφ) hφ lbods_not_OCMci
theorem quwods_not_OCMci_K : ¬ (quwods (ownerInfos K)).OCMci :=
  RF.IsCast.not_ocmci (quwods_isCast φ hφ) hφ quwods_not_OCMci
theorem odquws_not_OCMci_K : ¬ (odquws (ownerInfos K)).OCMci :=
  RF.IsCast.not_ocmci (odquws_isCast φ hφ) hφ odquws_not_OCMci
theorem odquwns_not_OCMci_K : ¬ (odquwns (ownerInfos K)).OCMci :=
  RF.IsCast.not_ocmci (odquwns_isCast φ hφ) hφ odquwns_not_OCMci
theorem odrsuw_not_OCMci_K : ¬ (odrsuw (ownerInfos K)).OCMci :=
  RF.IsCast.not_ocmci (odrsuw_isCast φ hφ) hφ odrsuw_not_OCMci
theorem odrsuw_t_not_OCMci_K : ¬ (odrsuw_t K).OCMci := RF.IsCast.not_ocmci (odrsuw_t_isCast φ hφ) hφ odrsuw_t_not_OCMci
theorem eodpsuw_not_OCMci_K : ¬ (eodpsuw (ownerInfos K)).OCMci :=
  RF.IsCast.not_ocmci (eodpsuw_isCast φ hφ) hφ eodpsuw_not_OCMci
theorem eodpsuw_t_not_OCMci_K : ¬ (eodpsuw_t K).OCMci := RF.IsCast.not_ocmci (eodpsuw_t_isCast φ hφ) hφ eodpsuw_t_not_OCMci
theorem eodksuw_not_OCMci_K : ¬ (eodksuw (ownerInfos K)).OCMci :=
  RF.IsCast.not_ocmci (eodksuw_isCast φ hφ) hφ eodksuw_not_OCMci
theorem eodksuw_t_not_OCMci_K : ¬ (eodksuw_t K).OCMci := RF.IsCast.not_ocmci (eodksuw_t_isCast φ hφ) hφ eodksuw_t_not_OCMci
theorem eodpsuw_v_not_OCMci_K : ¬ (eodpsuw_v K).OCMci :=
  RF.IsCast.not_ocmci (RF.IsCast.cap castQ_monotone (eodpsuw_isCast φ hφ)) hφ eodpsuw_v_not_OCMci
theorem eodpsuw_tv_not_OCMci_K : ¬ (eodpsuw_tv K).OCMci :=
  RF.IsCast.not_ocmci (RF.IsCast.cap castQ_monotone (eodpsuw_t_isCast φ hφ)) hφ eodpsuw_tv_not_OCMci
theorem eodksuw_v_not_OCMci_K : ¬ (eodksuw_v K).OCMci :=
  RF.IsCast.not_ocmci (RF.IsCast.cap castQ_monotone (eodksuw_isCast φ hφ)) hφ eodksuw_v_not_OCMci
theorem eodksuw_tv_not_OCMci_K : ¬ (eodksuw_tv K).OCMci :=
  RF.IsCast.not_ocmci (RF.IsCast.cap castQ_monotone (eodksuw_t_isCast φ hφ)) hφ eodksuw_tv_not_OCMci

theorem lbods_not_OCM_K : ¬ (lbods K).OCM := not_OCM_of_not_OCMci _ lbods_not_OCMci_K
theorem quwods_not_OCM_K : ¬ (quwods (ownerInfos K)).OCM := not_OCM_of_not_OCMci _ quwods_not_OCMci_K
theorem odquws_not_OCM_K : ¬ (odquws (ownerInfos K)).OCM := not_OCM_of_not_OCMci _ odquws_not_OCMci_K
theorem odquwns_not_OCM_K : ¬ (odquwns (ownerInfos K)).OCM := not_OCM_of_not_OCMci _ odquwns_not_OCMci_K
theorem odrsuw_not_OCM_K : ¬ (odrsuw (ownerInfos K)).OCM := not_OCM_of_not_OCMci _ odrsuw_not_OCMci_K
theorem odrsuw_t_not_OCM_K : ¬ (odrsuw_t K).OCM := not_OCM_of_not_OCMci _ odrsuw_t_not_OCMci_K
theorem eodpsuw_not_OCM_K : ¬ (eodpsuw (ownerInfos K)).OCM := not_OCM_of_not_OCMci _ eodpsuw_not_OCMci_K
theorem eodpsuw_t_not_OCM_K : ¬ (eodpsuw_t K).OCM := not_OCM_of_not_OCMci _ eodpsuw_t_not_OCMci_K
theorem eodksuw_not_OCM_K : ¬ (eodksuw (ownerInfos K)).OCM := not_OCM_of_not_OCMci _ eodksuw_not_OCMci_K
theorem eodksuw_t_not_OCM_K : ¬ (eodksuw_t K).OCM := not_OCM_of_not_OCMci _ eodksuw_t_not_OCMci_K
theorem eodpsuw_v_not_OCM_K : ¬ (eodpsuw_v K).OCM := not_OCM_of_not_OCMci _ eodpsuw_v_not_OCMci_K
theorem eodpsuw_tv_not_OCM_K : ¬ (eodpsuw_tv K).OCM := not_OCM_of_not_OCMci _ eodpsuw_tv_not_OCMci_K
theorem eodksuw_v_not_OCM_K : ¬ (eodksuw_v K).OCM := not_OCM_of_not_OCMci _ eodksuw_v_not_OCMci_K
theorem eodksuw_tv_not_OCM_K : ¬ (eodksuw_tv K).OCM := not_OCM_of_not_OCMci _ eodksuw_tv_not_OCMci_K

end K

end Responsibility

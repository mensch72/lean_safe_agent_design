import Responsibility.RF

/-!
# Trees used as counterexamples

* `Hesitation` — Fig. 3 (hesitation II), the counterexample to (IND) for variants 3, 4,
  together with its merged version.
* `DmuNeg` — the tree of finding F2 of the plan: with the paper's formula for `Δμ`, the
  group `{i, j}` would get `Δμ = −1`; with the corrected formula used here it gets `0`,
  before and after removing the sure-thing chance nodes.
-/

namespace Responsibility.Examples

/-! ### Fig. 3: hesitation II -/
namespace Hesitation

/-- node 1 (label 0): `0` = don't hesitate, `1` = hesitate; node 2 (label 1): `0` = try after
all, `1` = pass -/
abbrev Sg : Sig :=
  { Y := Fin 2, ys := [0, 1], mem_ys := by decide,
    act := fun _ => .fin 1 }

/-- the agent acting in each information set -/
def ag : Sg.Y → Unit := fun _ => ()

def T : GTree Sg (Fin 7) K :=
  .decision 0 ![.outcome 3, .decision 1 ![.ambiguity (.fin 1) ![.outcome 4, .outcome 6], .outcome 5]]

def ε (o : Fin 7) : Prop := o = 5 ∨ o = 6
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 5 ∨ o = 6))

def v1 : (Path (K := K)) (T (K := K)) := .here
def v5 : (Path (K := K)) (T (K := K)) := .cons (.dec 1) (.cons (.dec 1) .here)
def v6 : (Path (K := K)) (T (K := K)) := .cons (.dec 1) (.cons (.dec 0) (.cons (.amb 1) .here))

def G : Finset Unit := {()}

/-- the merged tree of (IND): node 2 pulled back into node 1; actions `0` = don't hesitate,
`1` = hesitate & try, `2` = hesitate & pass -/
abbrev Sg' : Sig :=
  { Y := Fin 1, ys := [0], mem_ys := by decide,
    act := fun _ => .fin 2 }

/-- the agent acting in each information set of the merged tree -/
def ag' : Sg'.Y → Unit := fun _ => ()

def T' : GTree Sg' (Fin 7) K :=
  .decision 0 ![.outcome 3, .ambiguity (.fin 1) ![.outcome 4, .outcome 6], .outcome 5]

def v1' : (Path (K := K)) (T' (K := K)) := .here
def v5' : (Path (K := K)) (T' (K := K)) := .cons (.dec 2) .here
def v6' : (Path (K := K)) (T' (K := K)) := .cons (.dec 1) (.cons (.amb 1) .here)

/-- variants 3 and 4 count two failures before merging, one after: (IND) fails -/
theorem Rb_odquws_v5 : (Rb_odquws (K := ℚ)) ownerInfo ag G ε T v5 = 2 := by decide +kernel
theorem Rb_odquws_v5' : (Rb_odquws (K := ℚ)) ownerInfo ag' G ε T' v5' = 1 := by decide +kernel
theorem Rb_odquwns_v5 : (Rb_odquwns (K := ℚ)) ownerInfo ag G ε T v5 = 2 := by decide +kernel
theorem Rb_odquwns_v5' : (Rb_odquwns (K := ℚ)) ownerInfo ag' G ε T' v5' = 1 := by decide +kernel
/-- variants 0, 1, 2 agree on backward responsibility before and after merging -/
theorem Rb_clbodm_v5 : (Rb_clbodm (K := ℚ)) ag G ε T v5 = 1 := by decide +kernel
theorem Rb_clbodm_v5' : (Rb_clbodm (K := ℚ)) ag' G ε T' v5' = 1 := by decide +kernel
theorem Rb_lbods_v5 : (Rb_lbods (K := ℚ)) ag G ε T v5 = 1 := by decide +kernel
theorem Rb_lbods_v5' : (Rb_lbods (K := ℚ)) ag' G ε T' v5' = 1 := by decide +kernel
theorem Rb_lbods_v6 : (Rb_lbods (K := ℚ)) ag G ε T v6 = 0 := by decide +kernel
theorem Rb_lbods_v6' : (Rb_lbods (K := ℚ)) ag' G ε T' v6' = 0 := by decide +kernel
theorem Rb_quwods_v5 : (Rb_quwods (K := ℚ)) ownerInfo ag G ε T v5 = 1 := by decide +kernel
theorem Rb_quwods_v5' : (Rb_quwods (K := ℚ)) ownerInfo ag' G ε T' v5' = 1 := by decide +kernel
/-- but forward responsibility of variant 1 at the merged node changes (plan, F7) -/
theorem Rf_lbods_v1 : (Rf_lbods (K := ℚ)) ag G ε T v1 = 0 := by decide +kernel
theorem Rf_lbods_v1' : (Rf_lbods (K := ℚ)) ag' G ε T' v1' = 1 := by decide +kernel

end Hesitation

/-! ### The Δμ counterexample (plan, F2) -/
namespace DmuNeg

/-- agents `0 = i`, `1 = j`; label `0` = `i`'s set `{vd, vd'}` (one action), label `1` = `j`'s
set `{u, u'}` (actions `0 = x`, `1 = y`) -/
abbrev Sg : Sig :=
  { Y := Fin 2, ys := [0, 1], mem_ys := by decide,
    act := fun y => .fin y.val }

/-- the agent acting in each information set -/
def ag : Sg.Y → (Fin 2) := ![0, 1]

/-- with sure-thing chance nodes between `i`'s and `j`'s moves -/
def T : GTree Sg (Fin 4) ℚ :=
  .ambiguity (.fin 1)
    ![.decision 0 ![.chance (.fin 0) ![1] ![.decision 1 ![.outcome 0, .outcome 1]]],
      .decision 0 ![.chance (.fin 0) ![1] ![.decision 1 ![.outcome 2, .outcome 3]]]]

/-- the same tree with the sure-thing nodes removed (an (IST) step) -/
def T' : GTree Sg (Fin 4) K :=
  .ambiguity (.fin 1)
    ![.decision 0 ![.decision 1 ![.outcome 0, .outcome 1]],
      .decision 0 ![.decision 1 ![.outcome 2, .outcome 3]]]

/-- outcome `0` (`x` in the first state) and `3` (`y` in the second state) are bad -/
def ε (o : Fin 4) : Prop := o = 0 ∨ o = 3
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 3))

/-- the only action of `i` -/
def a0 : Sg.Act 0 := (0 : Fin 1)
/-- `j`'s action `x` -/
def x0 : Sg.Act 1 := (0 : Fin 2)

def vd : Path T := .cons (.amb 0) .here
def o0 : Path T := .cons (.amb 0) (.cons (.dec a0) (.cons (.chn 0) (.cons (.dec x0) .here)))
def vd' : (Path (K := K)) (T' (K := K)) := .cons (.amb 0) .here
def o0' : (Path (K := K)) (T' (K := K)) := .cons (.amb 0) (.cons (.dec a0) (.cons (.dec x0) .here))

def Gij : Finset (Fin 2) := {0, 1}

theorem wf : T.WF := by decide +kernel

/-- the group's minimax likelihood at `vd` is `1` … -/
theorem mu_vd : mu ownerInfo ag Gij ε T vd = 1 := by decide +kernel
/-- … and (with the corrected formula) committing to the only action does not change it -/
theorem dmu_vd : dmu ownerInfo ag Gij ε T vd (.dec a0) = 0 := by decide +kernel
theorem dmu_vd' : (dmu (K := ℚ)) ownerInfo ag Gij ε T' vd' (.dec a0) = 0 := by decide +kernel
/-- the paper's formula would give `max_{v' ~ vd} μ(c_{v'}(a)) − μ(vd) = 0 − 1 = −1`: -/
theorem mu_after : mu ownerInfo ag Gij ε T (vd.snoc (.dec a0)) = 0 := by decide +kernel
/-- backward responsibility of variant 2 is `0` before and after the (IST) step -/
theorem Rb_quwods_o0 : Rb_quwods ownerInfo ag Gij ε T o0 = 0 := by decide +kernel
theorem Rb_quwods_o0' : (Rb_quwods (K := ℚ)) ownerInfo ag Gij ε T' o0' = 0 := by decide +kernel
theorem Rb_odquws_o0 : Rb_odquws ownerInfo ag Gij ε T o0 = 1 := by decide +kernel
theorem Rb_odquws_o0' : (Rb_odquws (K := ℚ)) ownerInfo ag Gij ε T' o0' = 1 := by decide +kernel
theorem Rb_odquwns_o0 : Rb_odquwns ownerInfo ag Gij ε T o0 = 0 := by decide +kernel

end DmuNeg

/-! ### A two-agent counterexample to (GSM) for variants 2, 3, 4 -/
namespace GSMfail

/-- `i` (label 0) moves first: action `0` ends the game (outcome 0, fine); action `1` hands
over to `j` (label 1), whose action `0` is fine (outcome 1) and action `1` bad (outcome 2) -/
abbrev Sg : Sig :=
  { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 2 := ![0, 1]

def T : GTree Sg (Fin 3) K := .decision 0 ![.outcome 0, .decision 1 ![.outcome 1, .outcome 2]]

def ε (o : Fin 3) : Prop := o = 2
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 2))

/-- outcome 1: `i` handed over, `j` chose well -/
def o1 : (Path (K := K)) (T (K := K)) := .cons (.dec 1) (.cons (.dec 0) .here)

def Gi : Finset (Fin 2) := {0}
def Gij : Finset (Fin 2) := {0, 1}

theorem wf : (T (K := ℚ)).WF := by decide

theorem Gi_subset : Gi ⊆ Gij := by decide

/-- `i` alone took a risk (`j` might have chosen badly) … -/
theorem Rb_quwods_i : (Rb_quwods (K := ℚ)) ownerInfo ag Gi ε T (o1 (K := ℚ)) = 1 := by decide +kernel
theorem Rb_odquws_i : (Rb_odquws (K := ℚ)) ownerInfo ag Gi ε T (o1 (K := ℚ)) = 1 := by decide +kernel
theorem Rb_odquwns_i : (Rb_odquwns (K := ℚ)) ownerInfo ag Gi ε T (o1 (K := ℚ)) = 1 := by decide +kernel
/-- … but the group `{i, j}` is not responsible at all -/
theorem Rb_quwods_ij : (Rb_quwods (K := ℚ)) ownerInfo ag Gij ε T (o1 (K := ℚ)) = 0 := by decide +kernel
theorem Rb_odquws_ij : (Rb_odquws (K := ℚ)) ownerInfo ag Gij ε T (o1 (K := ℚ)) = 0 := by decide +kernel
theorem Rb_odquwns_ij : (Rb_odquwns (K := ℚ)) ownerInfo ag Gij ε T (o1 (K := ℚ)) = 0 := by decide +kernel

end GSMfail

end Responsibility.Examples

import Responsibility.RF

/-!
# Fig. 2: the stylised climate decision, without and with learning

* `Climate` — Fig. 2(a): humanity (`i`) must choose between heating up Earth or not, not
  knowing whether there is a risk of warming (node 4) or of cooling (node 5).
  Also the variant `ClimateAgent` in which the initial ambiguity is replaced by a second
  agent `j` choosing the state (the (IOAci) transformation), used for (NRV) and (NUR).
* `Learn` — Fig. 2(b): additionally `i` may first learn the state.

These trees witness several discrepancies with the paper's Table 1 (see the plan, F5, F6,
F8): (NUR) fails for variants 0 and 1 in Fig. 2(a); after (IOAci), (NRV) fails for variant 4
and — with the corrected `Δμ` — also for variant 2 under the paper's information model,
whereas under group recall both variants hold the grand coalition responsible.
-/

namespace Responsibility.Examples

/-! ### Fig. 2(a) -/
namespace Climate

/-- one agent, one information set `{4, 5}` with actions `0` = don't heat up, `1` = heat up -/
abbrev Sg : Sig :=
  { Y := Fin 1, ys := [0], mem_ys := by decide,
    act := fun _ => .fin 1 }

/-- the agent acting in each information set -/
def ag : Sg.Y → Unit := fun _ => ()

def T : GTree Sg (Fin 13) K :=
  .ambiguity (.fin 1) ![.decision 0 ![.outcome 9, .outcome 10], .decision 0 ![.outcome 11, .outcome 12]]

/-- large-scale climate change -/
def ε (o : Fin 13) : Prop := o = 10 ∨ o = 11
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 10 ∨ o = 11))

def v4 : (Path (K := K)) (T (K := K)) := .cons (.amb 0) .here
def v5 : (Path (K := K)) (T (K := K)) := .cons (.amb 1) .here
def v9 : (Path (K := K)) (T (K := K)) := .cons (.amb 0) (.cons (.dec 0) .here)
def v10 : (Path (K := K)) (T (K := K)) := .cons (.amb 0) (.cons (.dec 1) .here)
def v11 : (Path (K := K)) (T (K := K)) := .cons (.amb 1) (.cons (.dec 0) .here)
def v12 : (Path (K := K)) (T (K := K)) := .cons (.amb 1) (.cons (.dec 1) .here)

def G : Finset Unit := {()}

theorem wf : (T (K := ℚ)).WF := by decide

theorem Rf_odquws_v4 : (Rf_odquws (K := ℚ)) ownerInfo ag G ε T v4 = 1 := by decide +kernel
theorem Rf_quwods_v4 : (Rf_quwods (K := ℚ)) ownerInfo ag G ε T v4 = 0 := by decide +kernel

/-- variants 0, 1, 3 assign responsibility 1 at node 10 (heated up under warming) … -/
theorem Rb_clbodm_v10 : (Rb_clbodm (K := ℚ)) ag G ε T v10 = 1 := by decide +kernel
theorem Rb_lbods_v10 : (Rb_lbods (K := ℚ)) ag G ε T v10 = 1 := by decide +kernel
theorem Rb_odquws_v10 : (Rb_odquws (K := ℚ)) ownerInfo ag G ε T v10 = 1 := by decide +kernel
/-- … and at node 11 (did not heat up under cooling), so no strategy of `i` avoids
responsibility under variants 0 and 1: (NUR) fails for them, contrary to Table 1 -/
theorem Rb_clbodm_v11 : (Rb_clbodm (K := ℚ)) ag G ε T v11 = 1 := by decide +kernel
theorem Rb_lbods_v11 : (Rb_lbods (K := ℚ)) ag G ε T v11 = 1 := by decide +kernel
theorem Rb_odquws_v11 : (Rb_odquws (K := ℚ)) ownerInfo ag G ε T v11 = 1 := by decide +kernel
/-- variant 3 blames even the lucky outcomes -/
theorem Rb_odquws_v9 : (Rb_odquws (K := ℚ)) ownerInfo ag G ε T v9 = 1 := by decide +kernel
theorem Rb_odquws_v12 : (Rb_odquws (K := ℚ)) ownerInfo ag G ε T v12 = 1 := by decide +kernel
/-- variants 2 and 4 assign nothing -/
theorem Rb_quwods_v10 : (Rb_quwods (K := ℚ)) ownerInfo ag G ε T v10 = 0 := by decide +kernel
theorem Rb_quwods_v11 : (Rb_quwods (K := ℚ)) ownerInfo ag G ε T v11 = 0 := by decide +kernel
theorem Rb_odquwns_v10 : (Rb_odquwns (K := ℚ)) ownerInfo ag G ε T v10 = 0 := by decide +kernel
theorem Rb_odquwns_v11 : (Rb_odquwns (K := ℚ)) ownerInfo ag G ε T v11 = 0 := by decide +kernel
theorem Rb_clbodm_v9 : (Rb_clbodm (K := ℚ)) ag G ε T v9 = 0 := by decide +kernel
theorem Rb_lbods_v9 : (Rb_lbods (K := ℚ)) ag G ε T v9 = 0 := by decide +kernel

end Climate

/-! ### Fig. 2(a) with the ambiguity replaced by an agent `j` -/
namespace ClimateAgent

/-- agents `0 = j` (chooses the state), `1 = i`; labels `0` = `j`'s root, `1` = `i`'s set -/
abbrev Sg : Sig :=
  { Y := Fin 2, ys := [0, 1], mem_ys := by decide,
    act := fun _ => .fin 1 }

/-- the agent acting in each information set -/
def ag : Sg.Y → (Fin 2) := ![0, 1]

def T : GTree Sg (Fin 13) K :=
  .decision 0 ![.decision 1 ![.outcome 9, .outcome 10], .decision 1 ![.outcome 11, .outcome 12]]

def ε (o : Fin 13) : Prop := o = 10 ∨ o = 11
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 10 ∨ o = 11))

def v9 : (Path (K := K)) (T (K := K)) := .cons (.dec 0) (.cons (.dec 0) .here)
def v10 : (Path (K := K)) (T (K := K)) := .cons (.dec 0) (.cons (.dec 1) .here)
def v11 : (Path (K := K)) (T (K := K)) := .cons (.dec 1) (.cons (.dec 0) .here)
def v12 : (Path (K := K)) (T (K := K)) := .cons (.dec 1) (.cons (.dec 1) .here)

def Gi : Finset (Fin 2) := {1}
def Gj : Finset (Fin 2) := {0}
def Gij : Finset (Fin 2) := {0, 1}

theorem wf : (T (K := ℚ)).WF := by decide

/-- With the corrected `Δμ` and the paper's information model, variant 2 has a total void at
node 10: no group is responsible (the paper's formula for `Δμ` would give `1` for the grand
coalition, see `prototype/check_paper.py`). -/
theorem Rb_quwods_v10_ij : (Rb_quwods (K := ℚ)) ownerInfo ag Gij ε T v10 = 0 := by decide +kernel
theorem Rb_quwods_v10_i : (Rb_quwods (K := ℚ)) ownerInfo ag Gi ε T v10 = 0 := by decide +kernel
theorem Rb_quwods_v10_j : (Rb_quwods (K := ℚ)) ownerInfo ag Gj ε T v10 = 0 := by decide +kernel
/-- (NRV) fails for variant 4: a total void at node 10 -/
theorem Rb_odquwns_v10_ij : (Rb_odquwns (K := ℚ)) ownerInfo ag Gij ε T v10 = 0 := by decide +kernel
theorem Rb_odquwns_v10_i : (Rb_odquwns (K := ℚ)) ownerInfo ag Gi ε T v10 = 0 := by decide +kernel
theorem Rb_odquwns_v10_j : (Rb_odquwns (K := ℚ)) ownerInfo ag Gj ε T v10 = 0 := by decide +kernel
/-- variants 0, 1 and 3 hold `i` (and hence `{i, j}`) responsible at node 10 -/
theorem Rb_clbodm_v10_i : (Rb_clbodm (K := ℚ)) ag Gi ε T v10 = 1 := by decide +kernel
theorem Rb_lbods_v10_i : (Rb_lbods (K := ℚ)) ag Gi ε T v10 = 1 := by decide +kernel
theorem Rb_odquws_v10_i : (Rb_odquws (K := ℚ)) ownerInfo ag Gi ε T v10 = 1 := by decide +kernel
theorem Rb_odquws_v10_j : (Rb_odquws (K := ℚ)) ownerInfo ag Gj ε T v10 = 1 := by decide +kernel
/-- under the paper's information model the group `{i, j}` carries no variant-2
responsibility at any outcome (so (NUR) holds trivially, but so does the void) … -/
theorem Rb_quwods_v9_ij : (Rb_quwods (K := ℚ)) ownerInfo ag Gij ε T v9 = 0 := by decide +kernel
theorem Rb_quwods_v11_ij : (Rb_quwods (K := ℚ)) ownerInfo ag Gij ε T v11 = 0 := by decide +kernel
theorem Rb_quwods_v12_ij : (Rb_quwods (K := ℚ)) ownerInfo ag Gij ε T v12 = 0 := by decide +kernel
/-- … whereas under group recall the grand coalition is responsible exactly at the bad
outcomes, for variants 2 and 4 alike: no void, and `(warming, don't heat)` avoids all
responsibility -/
theorem Rb_quwods_v9_ij_recall : (Rb_quwods (K := ℚ)) groupRecall ag Gij ε T v9 = 0 := by decide +kernel
theorem Rb_quwods_v10_ij_recall : (Rb_quwods (K := ℚ)) groupRecall ag Gij ε T v10 = 1 := by decide +kernel
theorem Rb_quwods_v11_ij_recall : (Rb_quwods (K := ℚ)) groupRecall ag Gij ε T v11 = 1 := by decide +kernel
theorem Rb_quwods_v12_ij_recall : (Rb_quwods (K := ℚ)) groupRecall ag Gij ε T v12 = 0 := by decide +kernel
theorem Rb_odquwns_v9_ij_recall : (Rb_odquwns (K := ℚ)) groupRecall ag Gij ε T v9 = 0 := by decide +kernel
theorem Rb_odquwns_v10_ij_recall : (Rb_odquwns (K := ℚ)) groupRecall ag Gij ε T v10 = 1 := by decide +kernel
theorem Rb_odquwns_v11_ij_recall : (Rb_odquwns (K := ℚ)) groupRecall ag Gij ε T v11 = 1 := by decide +kernel
theorem Rb_odquwns_v12_ij_recall : (Rb_odquwns (K := ℚ)) groupRecall ag Gij ε T v12 = 0 := by decide +kernel

end ClimateAgent

/-! ### Fig. 2(b): with the option to learn -/
namespace Learn

/-- labels: `0` = `{1, 2}` (learn/pass), `1` = node 3, `2` = `{4, 5}`, `3` = node 6;
actions in `{1,2}`: `0` = learn, `1` = pass; elsewhere `0` = don't heat up, `1` = heat up -/
abbrev Sg : Sig :=
  { Y := Fin 4, ys := [0, 1, 2, 3], mem_ys := by decide,
    act := fun _ => .fin 1 }

/-- the agent acting in each information set -/
def ag : Sg.Y → Unit := fun _ => ()

def T : GTree Sg (Fin 15) K :=
  .ambiguity (.fin 1)
    ![.decision 0 ![.decision 1 ![.outcome 7, .outcome 8], .decision 2 ![.outcome 9, .outcome 10]],
      .decision 0 ![.decision 3 ![.outcome 13, .outcome 14], .decision 2 ![.outcome 11, .outcome 12]]]

def ε (o : Fin 15) : Prop := o = 8 ∨ o = 10 ∨ o = 11 ∨ o = 13
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 8 ∨ o = 10 ∨ o = 11 ∨ o = 13))

def v1 : (Path (K := K)) (T (K := K)) := .cons (.amb 0) .here
def v3 : (Path (K := K)) (T (K := K)) := .cons (.amb 0) (.cons (.dec 0) .here)
def v4 : (Path (K := K)) (T (K := K)) := .cons (.amb 0) (.cons (.dec 1) .here)
def v7 : (Path (K := K)) (T (K := K)) := .cons (.amb 0) (.cons (.dec 0) (.cons (.dec 0) .here))
def v8 : (Path (K := K)) (T (K := K)) := .cons (.amb 0) (.cons (.dec 0) (.cons (.dec 1) .here))
def v9 : (Path (K := K)) (T (K := K)) := .cons (.amb 0) (.cons (.dec 1) (.cons (.dec 0) .here))
def v10 : (Path (K := K)) (T (K := K)) := .cons (.amb 0) (.cons (.dec 1) (.cons (.dec 1) .here))
def v11 : (Path (K := K)) (T (K := K)) := .cons (.amb 1) (.cons (.dec 1) (.cons (.dec 0) .here))
def v14 : (Path (K := K)) (T (K := K)) := .cons (.amb 1) (.cons (.dec 0) (.cons (.dec 1) .here))

def G : Finset Unit := {()}

theorem wf : (T (K := ℚ)).WF := by decide

/-- learning is a minimax strategy: forward responsibility 1 at node 1 for variants 2, 3 -/
theorem Rf_quwods_v1 : (Rf_quwods (K := ℚ)) ownerInfo ag G ε T v1 = 1 := by decide +kernel
theorem Rf_odquws_v1 : (Rf_odquws (K := ℚ)) ownerInfo ag G ε T v1 = 1 := by decide +kernel
/-- passing is now blamed by variant 2, also at the lucky outcome 9 -/
theorem Rb_quwods_v10 : (Rb_quwods (K := ℚ)) ownerInfo ag G ε T v10 = 1 := by decide +kernel
theorem Rb_quwods_v9 : (Rb_quwods (K := ℚ)) ownerInfo ag G ε T v9 = 1 := by decide +kernel
theorem Rb_quwods_v11 : (Rb_quwods (K := ℚ)) ownerInfo ag G ε T v11 = 1 := by decide +kernel
theorem Rb_quwods_v7 : (Rb_quwods (K := ℚ)) ownerInfo ag G ε T v7 = 0 := by decide +kernel
theorem Rb_quwods_v14 : (Rb_quwods (K := ℚ)) ownerInfo ag G ε T v14 = 0 := by decide +kernel
theorem Rb_odquws_v9 : (Rb_odquws (K := ℚ)) ownerInfo ag G ε T v9 = 1 := by decide +kernel
theorem Rb_odquws_v7 : (Rb_odquws (K := ℚ)) ownerInfo ag G ε T v7 = 0 := by decide +kernel
/-- variant 0 only cares about causation -/
theorem Rb_clbodm_v8 : (Rb_clbodm (K := ℚ)) ag G ε T v8 = 1 := by decide +kernel
theorem Rb_clbodm_v9 : (Rb_clbodm (K := ℚ)) ag G ε T v9 = 0 := by decide +kernel
theorem Rb_clbodm_v10 : (Rb_clbodm (K := ℚ)) ag G ε T v10 = 1 := by decide +kernel
/-- variant 4 does not blame passing (heating up under warming after passing is not
negligent, since no action at `{4,5}` reduces the risk) -/
theorem Rb_odquwns_v10 : (Rb_odquwns (K := ℚ)) ownerInfo ag G ε T v10 = 0 := by decide +kernel
theorem Rb_odquwns_v8 : (Rb_odquwns (K := ℚ)) ownerInfo ag G ε T v8 = 1 := by decide +kernel

end Learn

end Responsibility.Examples

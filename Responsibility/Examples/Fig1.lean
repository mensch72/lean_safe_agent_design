import Responsibility.RF

/-!
# The paradigmatic examples of Fig. 1

* `Shoot` — Fig. 1(a), *load and shoot*: agent `i` may shoot a prisoner, not knowing whether
  the gun is loaded (node `v2`) or not (`v1`).
* `Throw` — Fig. 1(b), *rock throwing*: agent `j` may throw a stone; agent `i` then may throw
  one too, not seeing `j`'s action.

Node numbers follow the figures (`v3 … v6` are outcomes).  The values established here are
exactly those of the prototype `prototype/check_paper.py`.
-/

namespace Responsibility.Examples

/-! ### Fig. 1(a): load and shoot -/
namespace Shoot

/-- one agent, one information set with two actions (`0` = pass, `1` = shoot) -/
abbrev Sg : Sig :=
  { Y := Fin 1, ys := [0], mem_ys := by decide,
    act := fun _ => .fin 1 }

/-- the agent acting in each information set -/
def ag : Sg.Y → Unit := fun _ => ()

/-- the tree; outcomes are numbered as in the figure -/
def TK {K : Type} : GTree Sg (Fin 7) K :=
  .ambiguity (.fin 1) ![.decision 0 ![.outcome 3, .outcome 4], .decision 0 ![.outcome 5, .outcome 6]]
/-- the rational instance of `TK` -/
abbrev T : GTree Sg (Fin 7) ℚ := TK

/-- the prisoner is dead -/
def ε (o : Fin 7) : Prop := o = 6
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 6))

def v1K {K : Type} : Path (TK (K := K)) := .cons (.amb 0) .here
/-- the rational instance of `v1K` -/
abbrev v1 : Path T := v1K
def v2K {K : Type} : Path (TK (K := K)) := .cons (.amb 1) .here
/-- the rational instance of `v2K` -/
abbrev v2 : Path T := v2K
def v3K {K : Type} : Path (TK (K := K)) := .cons (.amb 0) (.cons (.dec 0) .here)
/-- the rational instance of `v3K` -/
abbrev v3 : Path T := v3K
def v4K {K : Type} : Path (TK (K := K)) := .cons (.amb 0) (.cons (.dec 1) .here)
/-- the rational instance of `v4K` -/
abbrev v4 : Path T := v4K
def v5K {K : Type} : Path (TK (K := K)) := .cons (.amb 1) (.cons (.dec 0) .here)
/-- the rational instance of `v5K` -/
abbrev v5 : Path T := v5K
def v6K {K : Type} : Path (TK (K := K)) := .cons (.amb 1) (.cons (.dec 1) .here)
/-- the rational instance of `v6K` -/
abbrev v6 : Path T := v6K

def G : Finset Unit := {()}

theorem wf : T.WF := by decide

/-- (NUT) fails for variant 1: `R_f^1(v1) = 0` -/
theorem Rf_lbods_v1 : Rf_lbods ag G ε T v1 = 0 := by decide +kernel
/-- (NWT) holds for variant 1 -/
theorem Rf_lbods_v2 : Rf_lbods ag G ε T v2 = 1 := by decide +kernel
/-- (CFR) fails for variant 1 -/
theorem Rb_lbods_v4 : Rb_lbods ag G ε T v4 = 0 := by decide +kernel
/-- (UFR) holds for variant 1 -/
theorem Rb_lbods_v6 : Rb_lbods ag G ε T v6 = 1 := by decide +kernel
/-- (CFR) fails for variant 0 -/
theorem Rb_clbodm_v4 : Rb_clbodm ag G ε T v4 = 0 := by decide +kernel
theorem Rb_clbodm_v6 : Rb_clbodm ag G ε T v6 = 1 := by decide +kernel

theorem Rf_quwods_v1 : Rf_quwods ownerInfo ag G ε T v1 = 1 := by decide +kernel
theorem Rf_quwods_v2 : Rf_quwods ownerInfo ag G ε T v2 = 1 := by decide +kernel
theorem Rb_quwods_v4 : Rb_quwods ownerInfo ag G ε T v4 = 1 := by decide +kernel
theorem Rb_quwods_v6 : Rb_quwods ownerInfo ag G ε T v6 = 1 := by decide +kernel

theorem Rf_odquws_v1 : Rf_odquws ownerInfo ag G ε T v1 = 1 := by decide +kernel
theorem Rf_odquws_v2 : Rf_odquws ownerInfo ag G ε T v2 = 1 := by decide +kernel
theorem Rb_odquws_v4 : Rb_odquws ownerInfo ag G ε T v4 = 1 := by decide +kernel
theorem Rb_odquws_v6 : Rb_odquws ownerInfo ag G ε T v6 = 1 := by decide +kernel

theorem Rf_odquwns_v1 : Rf_odquwns ownerInfo ag G ε T v1 = 1 := by decide +kernel
theorem Rf_odquwns_v2 : Rf_odquwns ownerInfo ag G ε T v2 = 1 := by decide +kernel
theorem Rb_odquwns_v4 : Rb_odquwns ownerInfo ag G ε T v4 = 1 := by decide +kernel
theorem Rb_odquwns_v6 : Rb_odquwns ownerInfo ag G ε T v6 = 1 := by decide +kernel

end Shoot

/-! ### Fig. 1(b): rock throwing -/
namespace Throw

/-- agents `0 = j` (moves first) and `1 = i`; label `0` is `j`'s root node, label `1` is
`i`'s information set `{v1, v2}`; action `0` = don't throw, `1` = throw -/
abbrev Sg : Sig :=
  { Y := Fin 2, ys := [0, 1], mem_ys := by decide,
    act := fun _ => .fin 1 }

/-- the agent acting in each information set -/
def ag : Sg.Y → (Fin 2) := ![0, 1]

def TK {K : Type} : GTree Sg (Fin 7) K :=
  .decision 0 ![.decision 1 ![.outcome 3, .outcome 4], .decision 1 ![.outcome 5, .outcome 6]]
/-- the rational instance of `TK` -/
abbrev T : GTree Sg (Fin 7) ℚ := TK

/-- the window is broken -/
def ε (o : Fin 7) : Prop := o = 4 ∨ o = 5 ∨ o = 6
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 4 ∨ o = 5 ∨ o = 6))

def v1K {K : Type} : Path (TK (K := K)) := .cons (.dec 0) .here
/-- the rational instance of `v1K` -/
abbrev v1 : Path T := v1K
def v2K {K : Type} : Path (TK (K := K)) := .cons (.dec 1) .here
/-- the rational instance of `v2K` -/
abbrev v2 : Path T := v2K
def v4K {K : Type} : Path (TK (K := K)) := .cons (.dec 0) (.cons (.dec 1) .here)
/-- the rational instance of `v4K` -/
abbrev v4 : Path T := v4K
def v5K {K : Type} : Path (TK (K := K)) := .cons (.dec 1) (.cons (.dec 0) .here)
/-- the rational instance of `v5K` -/
abbrev v5 : Path T := v5K
def v6K {K : Type} : Path (TK (K := K)) := .cons (.dec 1) (.cons (.dec 1) .here)
/-- the rational instance of `v6K` -/
abbrev v6 : Path T := v6K

/-- the group `{i}` -/
def Gi : Finset (Fin 2) := {1}
/-- the group `{j}` -/
def Gj : Finset (Fin 2) := {0}
/-- the group `{i, j}` -/
def Gij : Finset (Fin 2) := {0, 1}

theorem wf : T.WF := by decide

/-- (NFT) holds for variant 1 -/
theorem Rf_lbods_v1 : Rf_lbods ag Gi ε T v1 = 1 := by decide +kernel
/-- (NUD) fails for variant 1 -/
theorem Rf_lbods_v2 : Rf_lbods ag Gi ε T v2 = 0 := by decide +kernel
/-- (MFR) fails for variant 1 (the event is already certain at `v2`); the paper's Table 1
claims it holds -/
theorem Rb_lbods_v6 : Rb_lbods ag Gi ε T v6 = 0 := by decide +kernel
/-- (MFR) fails for variant 0 as well -/
theorem Rb_clbodm_v6 : Rb_clbodm ag Gi ε T v6 = 0 := by decide +kernel
theorem Rb_clbodm_v6_j : Rb_clbodm ag Gj ε T v6 = 1 := by decide +kernel

/-- (NFT) fails for variant 2 -/
theorem Rf_quwods_v1 : Rf_quwods ownerInfo ag Gi ε T v1 = 0 := by decide +kernel
/-- (NUD) fails for variant 2 -/
theorem Rf_quwods_v2 : Rf_quwods ownerInfo ag Gi ε T v2 = 0 := by decide +kernel
/-- (MFR) fails for variant 2 -/
theorem Rb_quwods_v6 : Rb_quwods ownerInfo ag Gi ε T v6 = 0 := by decide +kernel

theorem Rf_odquws_v1 : Rf_odquws ownerInfo ag Gi ε T v1 = 1 := by decide +kernel
theorem Rf_odquws_v2 : Rf_odquws ownerInfo ag Gi ε T v2 = 1 := by decide +kernel
theorem Rb_odquws_v6 : Rb_odquws ownerInfo ag Gi ε T v6 = 1 := by decide +kernel
/-- the group of both agents took two risks -/
theorem Rb_odquws_v6_ij : Rb_odquws ownerInfo ag Gij ε T v6 = 2 := by decide +kernel

theorem Rf_odquwns_v1 : Rf_odquwns ownerInfo ag Gi ε T v1 = 1 := by decide +kernel
theorem Rf_odquwns_v2 : Rf_odquwns ownerInfo ag Gi ε T v2 = 1 := by decide +kernel
theorem Rb_odquwns_v6 : Rb_odquwns ownerInfo ag Gi ε T v6 = 1 := by decide +kernel
theorem Rb_odquwns_v6_ij : Rb_odquwns ownerInfo ag Gij ε T v6 = 2 := by decide +kernel

end Throw

end Responsibility.Examples

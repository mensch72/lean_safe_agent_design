import Responsibility.RF

/-!
# Fig. 1(c) and 1(d): choosing probabilities, and hesitation

* `MinProb` — Fig. 1(c): agent `i` chooses between an option with probability `p` of the bad
  outcome and one with probability `q`.  Used by (Norm), (OPR).
* `Multiple` — Fig. 1(d): agent `i` may rescue now (node 1) or pass, in which case with
  probability `p` a second chance (node 2) arises.  Used by (MAR).
-/

namespace Responsibility.Examples

/-! ### Fig. 1(c): choosing probabilities -/
namespace MinProb

abbrev Sg : Sig :=
  { Y := Fin 1, ys := [0], mem_ys := by decide,
    act := fun _ => .fin 1 }

/-- the agent acting in each information set -/
def ag : Sg.Y → Unit := fun _ => ()

/-- the tree with parameters `p`, `q` (probabilities of the bad outcome) -/
def TK {K : Type} [Field K] (p q : K) : GTree Sg (Fin 6) K :=
  .decision 0 ![.chance (.fin 1) ![1 - p, p] ![.outcome 2, .outcome 3],
                .chance (.fin 1) ![1 - q, q] ![.outcome 4, .outcome 5]]
/-- the rational instance of `TK` -/
abbrev T (p q : ℚ) : GTree Sg (Fin 6) ℚ := TK p q

def ε (o : Fin 6) : Prop := o = 3 ∨ o = 5
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 3 ∨ o = 5))

def v1K {K : Type} [Field K] (p q : K) : Path (TK p q) := .here
/-- the rational instance of `v1K` -/
abbrev v1 (p q : ℚ) : Path (T p q) := v1K p q
def v2K {K : Type} [Field K] (p q : K) : Path (TK p q) := .cons (.dec 0) (.cons (.chn 0) .here)
/-- the rational instance of `v2K` -/
abbrev v2 (p q : ℚ) : Path (T p q) := v2K p q
def v5K {K : Type} [Field K] (p q : K) : Path (TK p q) := .cons (.dec 1) (.cons (.chn 1) .here)
/-- the rational instance of `v5K` -/
abbrev v5 (p q : ℚ) : Path (T p q) := v5K p q

def G : Finset Unit := {()}

theorem wf : (T (1/4) (3/4)).WF := by decide +kernel

/-- (Norm) with `p = 0`, `q = 1` -/
theorem norm_Rf_lbods : Rf_lbods ag G ε (T 0 1) (v1 0 1) = 1 := by decide +kernel
theorem norm_Rb_lbods : Rb_lbods ag G ε (T 0 1) (v5 0 1) = 1 := by decide +kernel
theorem norm_Rb_lbods' : Rb_lbods ag G ε (T 0 1) (v2 0 1) = 0 := by decide +kernel
theorem norm_Rf_quwods : Rf_quwods ownerInfo ag G ε (T 0 1) (v1 0 1) = 1 := by decide +kernel
theorem norm_Rb_quwods : Rb_quwods ownerInfo ag G ε (T 0 1) (v5 0 1) = 1 := by decide +kernel
theorem norm_Rb_quwods' : Rb_quwods ownerInfo ag G ε (T 0 1) (v2 0 1) = 0 := by decide +kernel
theorem norm_Rf_odquws : Rf_odquws ownerInfo ag G ε (T 0 1) (v1 0 1) = 1 := by decide +kernel
theorem norm_Rb_odquws : Rb_odquws ownerInfo ag G ε (T 0 1) (v5 0 1) = 1 := by decide +kernel
theorem norm_Rb_odquws' : Rb_odquws ownerInfo ag G ε (T 0 1) (v2 0 1) = 0 := by decide +kernel
theorem norm_Rf_odquwns : Rf_odquwns ownerInfo ag G ε (T 0 1) (v1 0 1) = 1 := by decide +kernel
theorem norm_Rb_odquwns : Rb_odquwns ownerInfo ag G ε (T 0 1) (v5 0 1) = 1 := by decide +kernel
theorem norm_Rb_odquwns' : Rb_odquwns ownerInfo ag G ε (T 0 1) (v2 0 1) = 0 := by decide +kernel

/-- a probabilistic instance: responsibility is the difference `q − p` of probabilities -/
theorem Rf_lbods_quarter : Rf_lbods ag G ε (T (1/4) (3/4)) (v1 _ _) = 1/2 := by decide +kernel
theorem Rb_quwods_quarter : Rb_quwods ownerInfo ag G ε (T (1/4) (3/4)) (v5 _ _) = 1/2 := by decide +kernel
theorem Rb_odquws_quarter : Rb_odquws ownerInfo ag G ε (T (1/4) (3/4)) (v5 _ _) = 1/2 := by decide +kernel
theorem Rf_odquwns_quarter : Rf_odquwns ownerInfo ag G ε (T (1/4) (3/4)) (v1 _ _) = 1/2 := by decide +kernel

end MinProb

/-! ### Fig. 1(d): hesitation I -/
namespace Multiple

/-- two decision nodes of `i`, each its own information set, two actions each
(`0` = rescue, `1` = pass) -/
abbrev Sg : Sig :=
  { Y := Fin 2, ys := [0, 1], mem_ys := by decide,
    act := fun _ => .fin 1 }

/-- the agent acting in each information set -/
def ag : Sg.Y → Unit := fun _ => ()

/-- node 1: rescue → 3, pass → chance: with prob. `p` node 2 (rescue → 4, pass → 5),
with prob. `1 − p` outcome 6 -/
def TK {K : Type} [Field K] (p : K) : GTree Sg (Fin 7) K :=
  .decision 0 ![.outcome 3,
                .chance (.fin 1) ![p, 1 - p] ![.decision 1 ![.outcome 4, .outcome 5], .outcome 6]]
/-- the rational instance of `TK` -/
abbrev T (p : ℚ) : GTree Sg (Fin 7) ℚ := TK p

def ε (o : Fin 7) : Prop := o = 5 ∨ o = 6
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 5 ∨ o = 6))

def v5K {K : Type} [Field K] (p : K) : Path (TK p) := .cons (.dec 1) (.cons (.chn 0) (.cons (.dec 1) .here))
/-- the rational instance of `v5K` -/
abbrev v5 (p : ℚ) : Path (T p) := v5K p
def v6K {K : Type} [Field K] (p : K) : Path (TK p) := .cons (.dec 1) (.cons (.chn 1) .here)
/-- the rational instance of `v6K` -/
abbrev v6 (p : ℚ) : Path (T p) := v6K p

def G : Finset Unit := {()}

theorem wf : (T (1/2)).WF := by decide +kernel

/-- (MAR) for `p = 1/2`: missing the second chance adds responsibility -/
theorem Rb_lbods_v5 : Rb_lbods ag G ε (T (1/2)) (v5 _) = 3/2 := by decide +kernel
theorem Rb_lbods_v6 : Rb_lbods ag G ε (T (1/2)) (v6 _) = 1/2 := by decide +kernel
theorem Rb_odquws_v5 : Rb_odquws ownerInfo ag G ε (T (1/2)) (v5 _) = 3/2 := by decide +kernel
theorem Rb_odquws_v6 : Rb_odquws ownerInfo ag G ε (T (1/2)) (v6 _) = 1/2 := by decide +kernel
theorem Rb_odquwns_v5 : Rb_odquwns ownerInfo ag G ε (T (1/2)) (v5 _) = 3/2 := by decide +kernel
theorem Rb_odquwns_v6 : Rb_odquwns ownerInfo ag G ε (T (1/2)) (v6 _) = 1/2 := by decide +kernel
/-- variant 0 also satisfies (MAR) here, contrary to the paper's Proposition 2 -/
theorem Rb_clbodm_v5 : Rb_clbodm ag G ε (T (1/2)) (v5 _) = 1 := by decide +kernel
theorem Rb_clbodm_v6 : Rb_clbodm ag G ε (T (1/2)) (v6 _) = 0 := by decide +kernel

end Multiple

end Responsibility.Examples

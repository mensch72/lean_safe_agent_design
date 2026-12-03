import Responsibility.Results.Diffusion
import Responsibility.Results.RecallJFR

/-!
# Diffusion: the firing squad, simultaneous two keys, and a form without (DetBound)

`Results/Diffusion.lean` proves diffusion for sequential two keys with (IGC), (IND) and
(DetBound) (`GA_diffusion`).  Here:

* **Firing squad** (Rock throwing, Fig. 1(b): `j` throws or not, `i` throws or not without
  seeing `j`; harm iff at least one throws).  (GA), (MFR) and (JFR) force `R_b({j}) = 0` where
  both threw (`GA_diffusion_throw`): `j`'s throw alone would have broken the window, yet it is
  charged nothing.  No (DetBound), (IGC), (IND) or invariance axiom is used.  With any positive
  value for `j` the three are inconsistent (`no_GA_MFR_JFR_throw`).
* **Simultaneous two keys** (`TwoKeys.KT`: `j` loads or not, `i` shoots or passes without seeing
  `j`; harm iff both).  The load-and-shoot chain with (UFR) and (IOAci) charges `i` with `1` at
  "loaded, shot" (`TwoKeys.shooter_simul`: (IOAci) turns `j`'s node into the ambiguity of the
  load-and-shoot tree).  Hence (GA) with any bound `R_b({i, j}) ≤ 1` there leaves `j` at most `0`
  (`GA_diffusion_simul`).  The catalogue supplies no such bound here: (IND) does not apply
  (`i`'s node is an information set) and the pair has no perfect group recall
  (`TwoKeys.K_not_pgr`), so neither (JFRpgr) nor (JFRci) applies.  odrsuw.t and eodpsuw.t give
  `1, 1, 1` (`odrsuw_t_twoKeys_simul`, `eodpsuw_t_twoKeys_simul`).
* **Sequential two keys without (DetBound), (IGC), (IND)**: the pair has complete information
  and no chance in the hand-over tree, so (JFRci) bounds it by `1` directly
  (`GA_diffusion_JFRci`, also `GA_diffusion_JFRpgr`).  (JFRci) implies (DetBound) on the trees
  of (DetBound), so this replaces three hypotheses by one stronger bound.  Whether the bound can
  be dropped altogether (a function with the chain, (UFR), (IGC), (IND), (GA) and a positive
  value for the second key holder) is not settled here.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Examples

/-! ### The firing squad -/

theorem Throw_union : Throw.Gj ∪ Throw.Gi = Throw.Gij := by decide
theorem Throw_disj : Disjoint Throw.Gj Throw.Gi := by decide

/-- **Additivity forces diffusion in the firing squad**: with (GA), (MFR) and (JFR), the
first thrower `j` (whose throw `i` cannot see) gets `0` where both threw -/
theorem GA_diffusion_throw (R : RF K) (hGA : R.GA) (hM : R.MFR) (hJ : R.JFR) :
    R.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gj Throw.v6K = 0 := by
  have e := (hGA Throw.Sg Throw.ag Throw.TK (rfl : (Throw.TK (K := K)).WF) Throw.ε Throw.Gj Throw.Gi
    Throw_disj Throw.v6K).1
  rw [Throw_union] at e
  rw [RF.JFR] at hJ
  rw [RF.MFR] at hM
  linarith

theorem no_GA_MFR_JFR_throw (R : RF K) (hGA : R.GA) (hM : R.MFR) (hJ : R.JFR)
    (hpos : 0 < R.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gj Throw.v6K) : False := by
  rw [GA_diffusion_throw R hGA hM hJ] at hpos
  exact lt_irrefl _ hpos

/-! ### Simultaneous two keys -/

namespace TwoKeys

open RF.ShootIAT GSMlimit

/-- `j` (label `none`) loads (`1`) or not (`0`); then `i` (label `some none`, the copies of the
load-and-shoot decision) shoots (`none`) or passes, without seeing `j` -/
def KT {K : Type} : GTree S'' Bool K := .decision (none : S''.Y) fun k => (c'K k).relabel φ₂

/-- `j`'s node turned into an ambiguity node: the load-and-shoot tree over `S''` -/
def KT' {K : Type} : GTree S'' Bool K := U'K.relabel φ₂

def hK {K : Type} : Ctx (SigHom.id S'') (Responsibility.IOA (K := K)) KT KT' :=
  Ctx.here (IOA.toAmb (S := S'') (O := Bool) (none : S''.Y) fun k => (c'K k).relabel φ₂)

/-- "loaded, shot" -/
def k6 {K : Type} : Path (KT (K := K)) := .cons (.dec 1) (.cons (.dec none) .here)
def k6' {K : Type} : Path (KT' (K := K)) := .cons (.amb 1) (.cons (.dec none) .here)
def u6' {K : Type} : Path (U'K (K := K)) := .cons (.amb 1) (.cons (.dec none) .here)

theorem wfK : (KT (K := K)).WF := rfl
theorem wfK' : (KT' (K := K)).WF := rfl
theorem back_k6' : (hK (K := K)).back IOA.bk k6' = k6 := rfl
theorem relabelBack_k6' : (k6' (K := K)).relabelBack φ₂ = u6' := rfl
theorem back_u6' : (hUK (K := K)).back IATdec.bk u6' = u2 := rfl

theorem condK : ∀ l ∈ (hK (K := K)).locals, ag'' l.2.2.label ∉ ({false} : Finset Bool) ∧
    (KT (K := K)).countLabel l.2.2.label = 1 ∧ (KT' (K := K)).countLabel l.2.2.label = 0 := by
  intro l hl
  have : (hK (K := K)).locals = [⟨_, _, IOA.toAmb (S := S'') (O := Bool) (none : S''.Y)
    fun k => (c'K k).relabel φ₂⟩] := rfl
  rw [this] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  exact ⟨of_decide_eq_true rfl, rfl, rfl⟩

/-- **the shooter in the simultaneous two-key situation is charged `1`** at "loaded, shot":
(UFR), moved to `U` and back to the load-and-shoot tree `U'` by (OCon), (Relabel), (IATdec), to
two agents by (Anon), to `S''` by (ULI), and through (IOAci) backwards to `K` -/
theorem shooter_simul (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hU : R.UFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) : R.Rb S'' ag'' KT ε' {false} k6 = 1 := by
  have e1 : R.Rb S' ag' UK ε' Shoot.G u2 = 1 :=
    (toU R hO hRel hI Shoot.v6K (.cons (.amb 1) (.cons (.dec 1) .here))
      (.cons (.amb 1) (.cons (.dec none) .here)) (.cons (.amb 1) (.cons (.dec none) .here)) u2
      rfl rfl cast6K rfl rfl).symm.trans hU
  have e1' : R.Rb S' ag' U'K ε' Shoot.G u6' = 1 := by
    have := (hI S₀ (.fin 0) (.fin 1) ag' wfUK wfU'K RF.ShootIAT.hUK ε' Shoot.G countUK u6').1 rfl
    rw [back_u6'] at this
    exact this.trans e1
  have e2 : R.Rb S' ((fun _ : Unit => false) ∘ ag') U'K ε' {false} u6' = 1 := by
    have := (hA S' ag' U'K wfU'K ε' Shoot.G (fun _ : Unit => false) (fun _ _ _ => rfl) u6').1
    rw [image_G] at this
    exact this.trans e1'
  have e3 : R.Rb S'' ag'' KT' ε' {false} k6' = 1 := by
    have := (hL S' (.fin 1) ((fun _ : Unit => false) ∘ ag') ag'' (fun _ => rfl) U'K wfU'K ε'
      {false} k6').1
    rw [relabelBack_k6'] at this
    exact this.trans e2
  have := (hIOAci S'' ag'' wfK wfK' hK ε' {false} condK k6').1 rfl
  rw [back_k6'] at this
  exact this.symm.trans e3

/-- the pair has no perfect group recall in `K` (`i`'s two nodes follow different choices of
`j`), so (JFRpgr) and (JFRci) do not bound it -/
theorem K_not_pgr : ¬ (KT (K := ℚ)).PerfectGroupRecall ag'' Finset.univ := by
  intro h
  have := h (.cons (.dec 0) .here) (.cons (.dec 1) .here) (some none) (Finset.mem_univ _) rfl rfl
  revert this
  decide

theorem K_not_ci : ¬ ∀ y, ag'' y ∈ (Finset.univ : Finset Bool) → (KT (K := ℚ)).countLabel y ≤ 1 := by
  intro h
  have := h (some none) (Finset.mem_univ _)
  revert this
  decide +kernel

end TwoKeys

open TwoKeys GSMlimit RF.ShootIAT in
/-- **Diffusion with simultaneous keys**: (GA) and a bound `1` for the pair at "loaded, shot"
leave the key holder `j` at most `0` -/
theorem GA_diffusion_simul (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec)
    (hU : R.UFR) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hGA : R.GA)
    (hpair : R.Rb S'' ag'' KT ε' Finset.univ k6 ≤ 1) : R.Rb S'' ag'' KT ε' {true} k6 ≤ 0 := by
  have h1 := shooter_simul R hO hRel hI hU hA hL hIOAci
  have e := (hGA S'' ag'' KT wfK ε' {false} {true} Diffusion.disj k6).1
  rw [Diffusion.union_univ] at e
  linarith

open TwoKeys GSMlimit RF.ShootIAT in
theorem odrsuw_t_twoKeys_simul : (odrsuw_t ℚ).Rb S'' ag'' (KT (K := ℚ)) ε' {false} k6 = 1 ∧
    (odrsuw_t ℚ).Rb S'' ag'' (KT (K := ℚ)) ε' {true} k6 = 1 ∧ (odrsuw_t ℚ).Rb S'' ag'' (KT (K := ℚ)) ε' Finset.univ k6 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

open TwoKeys GSMlimit RF.ShootIAT in
theorem eodpsuw_t_twoKeys_simul : (eodpsuw_t ℚ).Rb S'' ag'' (KT (K := ℚ)) ε' {false} k6 = 1 ∧
    (eodpsuw_t ℚ).Rb S'' ag'' (KT (K := ℚ)) ε' {true} k6 = 1 ∧ (eodpsuw_t ℚ).Rb S'' ag'' (KT (K := ℚ)) ε' Finset.univ k6 = 1 := by
  have hc : (KT (K := ℚ)).hasChance = false := by decide
  simp only [(eodpsuw_t_eq_odrsuw_t_of_noChance S'' ag'' KT wfK hc ε' _ k6).1]
  exact odrsuw_t_twoKeys_simul

/-! ### Sequential two keys with (JFRci) in place of (IGC), (IND), (DetBound) -/

open GSMlimit RF.ShootIAT in
theorem pair_le_one_JFRci (R : RF K) (hJ : R.JFRci) : R.Rb S'' ag'' V ε' Finset.univ o2 ≤ 1 :=
  hJ S'' ag'' V wfV ε' Finset.univ complete o2 rfl (by
    intro x hx _
    simp only [o2, Path.prefixes, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl <;> rfl)

open GSMlimit RF.ShootIAT in
/-- **Diffusion without (DetBound), (IGC), (IND)**: (JFRci) bounds the pair -/
theorem GA_diffusion_JFRci (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec)
    (hU : R.UFR) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hJ : R.JFRci) (hGA : R.GA) :
    R.Rb S'' ag'' V ε' {true} o2 ≤ 0 := by
  have h1 := shooter_bad R hO hRel hI hU hA hL hIOAci
  have h2 := pair_le_one_JFRci R hJ
  have e := (hGA S'' ag'' V wfV ε' {false} {true} Diffusion.disj o2).1
  rw [Diffusion.union_univ] at e
  linarith

open GSMlimit RF.ShootIAT in
/-- the same with (JFRpgr) -/
theorem GA_diffusion_JFRpgr (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec)
    (hU : R.UFR) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hJ : R.JFRpgr) (hGA : R.GA) :
    R.Rb S'' ag'' V ε' {true} o2 ≤ 0 := by
  have h1 := shooter_bad R hO hRel hI hU hA hL hIOAci
  have h2 : R.Rb S'' ag'' V ε' Finset.univ o2 ≤ 1 :=
    hJ S'' ag'' V wfV ε' Finset.univ (GTree.perfectGroupRecall_of_ci ag'' _ complete)
      rfl o2 rfl
  have e := (hGA S'' ag'' V wfV ε' {false} {true} Diffusion.disj o2).1
  rw [Diffusion.union_univ] at e
  linarith

end Responsibility

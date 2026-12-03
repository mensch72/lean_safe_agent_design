import Responsibility.Results.PastWeightedAMFatom
import Responsibility.Results.GapsBAMF
import Responsibility.Results.GapsBAMF_odrsuw_t
import Responsibility.Results.WeightedInv
import Responsibility.Results.ClaimsDCap
import Responsibility.Results.SweepHHfail
import Responsibility.Results.ClosureInstances
import Responsibility.Results.Interior
import Responsibility.Results.LabelClosure
import Responsibility.Results.Variant_odrspuw

/-!
# (AMFa): the appendix version of (AMF)

H&H state (AMF) twice.  Main text (`eap_responsibility.tex`, l. 579): removing a possibility
`v′` of an ambiguity node `v_a` does not raise `R_f(v)` "in any remaining node `v ∉ B(v′)`"
(`RF.AMF`).  Appendix (l. 1588): the same only at nodes `v ∉ B(v_a)`, i.e. not below `v_a`
(`RF.AMFa`, `Axioms/Axioms.lean`).  So

  (AMF) ⇒ (AMFa) ⇒ (AMFf) ⇒ (AMFfn)

(`RF.AMFa_of_AMF`, `RF.AMFf_of_AMFa`; no (FIU) is needed: if the label of `v` does not occur
below `v_a`, then `v` itself is not below `v_a`, `Ctx.occ_of_below`).

Status:
* ✓ from (AMF): 0, 3, 5, 6, 6^c, 6^n, 6h, 6^o, 6^l, 3^c, 5^c, eodpsuw, eodpsuw.v, odrsuw.t,
  odrsuw.tv.
* ✗ from ✗ (AMFf): 1, 2, 4, eodpsuw.t, eodksuw.t, eodpsuw.tv, eodksuw.tv (atom splitting for the
  closures: the removed possibility lies outside the past of the evaluated information set and
  joins two atoms).
* ✗ new: eodksuw (`eodksuw_not_AMFa`) and eodksuw.v (`eodksuw_v_not_AMFa`): a chance node leads with
  probability `1/2` to `v` (label `y`; `x` harmful, `y` safe) and with `1/2` to an ambiguity node
  `w` whose possibilities are `v2` (label `y`; `x` safe, `y` harmful) and a safe outcome.  `v` is
  not below `w`.  Removing the possibility `v2` lowers `Z*` from `1` to `1/2`, so the membership of
  the scenario in which `w` ends safely rises from `1/2` to `1`: `R_f(v)` goes from `1/2` to `1`
  (`AMFaW`).  (eodksuw's (AMF) witness `eodksuw_not_AMF` has `w` above the whole information set,
  where (AMFa) asks nothing; this one has `w` above part of it.)  eodpsuw keeps `1` (it has (AMF)).
* ✗ new: 2^c, 4^c (`quwods_g_not_AMFf`, `odquwns_g_not_AMFf`): their (AMF) witness evaluates the root,
  which is above the removed ambiguity node.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### The implications -/

namespace Ctx

/-- a decision position below the position of a removal carries a label that occurs in the old
local tree -/
theorem occ_of_below : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.AMF T T')
    (r : Path T'), r ∈ h.localPositions → ∀ (s : Path r.subtree) (y : S.Y),
    (r.append s).subtree.label? = some y → ∃ l ∈ h.locals, l.1.countLabel y ≠ 0
  | _, _, .outcome _, _, hr, _, _, _ => by simp [localPositions] at hr
  | _, _, .here l, r, hr, s, y, hy => by
      have hr' : r = .here := by simpa [localPositions] using hr
      subst hr'
      refine ⟨⟨_, _, l⟩, List.mem_cons_self, ?_⟩
      exact (occ_iff_countLabel_ne_zero y _).1 (AMF.occ_of_occ l y ⟨s, hy⟩)
  | _, _, .decision _ h, r, hr, s, y, hy => by
      obtain ⟨b, -, hb⟩ := List.mem_flatMap.1 hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hb
      obtain ⟨l, hl, hc⟩ := occ_of_below (h b) r' hr' s y hy
      exact ⟨l, List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩, hc⟩
  | _, _, .ambiguity _ h, r, hr, s, y, hy => by
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hi
      obtain ⟨l, hl, hc⟩ := occ_of_below (h i) r' hr' s y hy
      exact ⟨l, List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩, hc⟩
  | _, _, .chance _ _ h, r, hr, s, y, hy => by
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hr
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hi
      obtain ⟨l, hl, hc⟩ := occ_of_below (h i) r' hr' s y hy
      exact ⟨l, List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩, hc⟩

end Ctx

namespace RF

variable (R : RF K)

/-- the main-text (AMF) implies the appendix version -/
theorem AMFa_of_AMF (h : R.AMF) : R.AMFa :=
  fun S ag _ _ hT hT' d ε _ G q hq _ => h S ag hT hT' d ε G q hq

/-- the appendix version implies (AMFf): a node whose label does not occur below the removed
ambiguity node is not below it -/
theorem AMFf_of_AMFa (h : R.AMFa) : R.AMFf := by
  intro I O _ S ag T T' hT hT' d ε _ G q y hy hl
  refine h S ag hT hT' d ε G q ?_ fun r hr s he => ?_
  · cases hq : q.subtree with
    | decision _ _ => rfl
    | _ => rw [hq] at hy; simp [GTree.label?] at hy
  · subst he
    obtain ⟨l, hl', hc⟩ := Ctx.occ_of_below d r hr s y hy
    exact hc (hl l hl')

theorem AMFfn_of_AMFa (h : R.AMFa) : R.AMFfn := R.AMFfn_of_AMFf (R.AMFf_of_AMFa h)

/-- a failure of (AMFf) is a failure of (AMFa) -/
theorem not_AMFa_of_not_AMFf (h : ¬ R.AMFf) : ¬ R.AMFa := fun h' => h (R.AMFf_of_AMFa h')

end RF

/-! ### ✓ from (AMF) -/

theorem clbodm_AMFa : (clbodm K).AMFa := (clbodm K).AMFa_of_AMF clbodm_AMF
theorem odquws_AMFa : (odquws (ownerInfos K)).AMFa := RF.AMFa_of_AMF _ odquws_AMF
theorem odqsuw_AMFa : (odqsuw (ownerInfos K)).AMFa := RF.AMFa_of_AMF _ odqsuw_AMF
theorem odrsuw_AMFa : (odrsuw (ownerInfos K)).AMFa := RF.AMFa_of_AMF _ odrsuw_AMF
theorem odrsuw_g_AMFa : (odrsuw_g (ownerInfos K)).AMFa := RF.AMFa_of_AMF _ odrsuw_g_AMF
theorem odrsuw_i_AMFa : (odrsuw_i K).AMFa := RF.AMFa_of_AMF _ odrsuw_i_AMF
theorem odrspuw_AMFa : (odrspuw (ownerInfos K)).AMFa := RF.AMFa_of_AMF _ odrspuw_AMF
theorem odrsuw_o_AMFa : (odrsuw_o (K := ℚ)).AMFa := RF.AMFa_of_AMF _ odrsuw_o_AMF
theorem odrsuw_l_AMFa : (odrsuw_l (K := ℚ)).AMFa := RF.AMFa_of_AMF _ odrsuw_l_AMF
theorem odquws_g_AMFa : (odquws (ownerInfos K)).closure.AMFa := RF.AMFa_of_AMF _ odquws_g_AMF
theorem odqsuw_g_AMFa : (odqsuw (ownerInfos K)).closure.AMFa := RF.AMFa_of_AMF _ odqsuw_g_AMF
theorem eodpsuw_AMFa : (eodpsuw (ownerInfos K)).AMFa := RF.AMFa_of_AMF _ eodpsuw_AMF
theorem eodpsuw_v_AMFa : (eodpsuw_v K).AMFa := RF.AMFa_of_AMF _ eodpsuw_v_AMF
theorem odrsuw_t_AMFa : (odrsuw_t K).AMFa := RF.AMFa_of_AMF _ odrsuw_t_AMF
theorem odrsuw_tv_AMFa : (odrsuw_tv K).AMFa := RF.AMFa_of_AMF _ odrsuw_tv_AMF

/-! ### ✗ from (AMFf) -/

theorem lbods_not_AMFa : ¬ (lbods ℚ).AMFa := RF.not_AMFa_of_not_AMFf _ lbods_not_AMFf
theorem quwods_not_AMFa : ¬ (quwods (ownerInfos ℚ)).AMFa := RF.not_AMFa_of_not_AMFf _ quwods_not_AMFf
theorem odquwns_not_AMFa : ¬ (odquwns (ownerInfos ℚ)).AMFa := RF.not_AMFa_of_not_AMFf _ odquwns_not_AMFf
theorem eodpsuw_t_not_AMFa : ¬ (eodpsuw_t ℚ).AMFa := RF.not_AMFa_of_not_AMFf _ eodpsuw_t_not_AMFf
theorem eodksuw_t_not_AMFa : ¬ (eodksuw_t ℚ).AMFa := RF.not_AMFa_of_not_AMFf _ eodksuw_t_not_AMFf
theorem eodpsuw_tv_not_AMFa : ¬ (eodpsuw_tv ℚ).AMFa := RF.not_AMFa_of_not_AMFf _ eodpsuw_tv_not_AMFf
theorem eodksuw_tv_not_AMFa : ¬ (eodksuw_tv ℚ).AMFa := RF.not_AMFa_of_not_AMFf _ eodksuw_tv_not_AMFf

/-! ### 2^c and 4^c: the (AMF) witness evaluates the root, above the removed node -/

open Examples.AMFfail in
theorem quwods_g_not_AMFf : ¬ (quwods (ownerInfos ℚ)).closure.AMFf := by
  intro hax
  have := hax Sg ag wf2 wf2' h2 ε {()} .here 0 rfl (by decide +kernel)
  rw [RF.closure_Rf_singleton _ _ _ _ (quwods_tame _), RF.closure_Rf_singleton _ _ _ _ (quwods_tame _)]
    at this
  have h : Rf_quwods ownerInfo ag {()} ε T2' .here ≤ Rf_quwods ownerInfo ag {()} ε T2 (h2.back AMF.bk .here) :=
    this
  rw [Rf_quwods_T2', Rf_quwods_T2] at h
  norm_num at h

open Examples.AMFfail in
theorem odquwns_g_not_AMFf : ¬ (odquwns (ownerInfos ℚ)).closure.AMFf := by
  intro hax
  have := hax Sg ag wf2 wf2' h2 ε {()} .here 0 rfl (by decide +kernel)
  rw [RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _), RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _)]
    at this
  have h : Rf_odquwns ownerInfo ag {()} ε T2' .here ≤ Rf_odquwns ownerInfo ag {()} ε T2 (h2.back AMF.bk .here) :=
    this
  rw [Rf_odquwns_T2', Rf_odquwns_T2] at h
  norm_num at h

theorem quwods_g_not_AMFa : ¬ (quwods (ownerInfos ℚ)).closure.AMFa :=
  RF.not_AMFa_of_not_AMFf _ quwods_g_not_AMFf
theorem odquwns_g_not_AMFa : ¬ (odquwns (ownerInfos ℚ)).closure.AMFa :=
  RF.not_AMFa_of_not_AMFf _ odquwns_g_not_AMFf

/-! ### eodksuw: an ambiguity node above part of the information set, not above `v` -/

namespace Examples.AMFaW

open Examples.PastW

/-- the other member of the information set: `x` safe, `y` harmful -/
def v2 : GTree Sg1 Bool ℚ := .decision 0 ![.outcome false, .outcome true]

/-- the ambiguity node `w`: `none` = `v2`, `some 0` = a safe outcome -/
def wChild : (Ix.opt (.fin 0)).T → GTree Sg1 Bool ℚ := fun j => Option.elim j v2 fun _ => .outcome false

def W : GTree Sg1 Bool ℚ := .ambiguity (.opt (.fin 0)) wChild
def W' : GTree Sg1 Bool ℚ := .ambiguity (.fin 0) fun i => wChild (some i)

/-- the chance node: `1/2 → v` (`= q2`: `x` harmful, `y` safe), `1/2 → w` -/
def T : GTree Sg1 Bool ℚ := .chance (.fin 1) ![1 / 2, 1 / 2] ![q2, W]
/-- the possibility `v2` removed -/
def T' : GTree Sg1 Bool ℚ := .chance (.fin 1) ![1 / 2, 1 / 2] ![q2, W']

def h : Ctx (SigHom.id Sg1) Responsibility.AMF T T' :=
  Ctx.chance (S := Sg1) (S' := Sg1) (O := Bool) (φ := SigHom.id Sg1) (L := Responsibility.AMF)
    (.fin 1) ![1 / 2, 1 / 2] fun k => match k with
    | 0 => Ctx.refl _ q2
    | 1 => Ctx.here (AMF.remove (.fin 0) wChild)

theorem wfT : T.WF := by decide +kernel
theorem wfT' : T'.WF := by decide +kernel

/-- `v` in the new tree -/
def v' : Path T' := .cons (.chn 0) .here
/-- `v` in the old tree -/
def v : Path T := .cons (.chn 0) .here

theorem back_v : h.back AMF.bk v' = v := rfl

theorem localPositions_h : h.localPositions = [.cons (.chn 1) .here] := rfl

/-- whether a position of `T'` lies behind the first chance branch -/
def first : Path T' → Bool
  | .here => false
  | .cons (.chn i) _ => decide (i = 0)

/-- `v` is not below `w` -/
theorem v_not_below : ∀ r ∈ h.localPositions, ∀ s : Path r.subtree, v' ≠ r.append s := by
  intro r hr s he
  rw [localPositions_h, List.mem_singleton] at hr
  subst hr
  have h1 : first ((Path.cons (.chn 1) .here : Path T').append s) = false := rfl
  have h0 : first v' = true := rfl
  rw [← he, h0] at h1
  exact Bool.noConfusion h1

theorem Rf_eodksuw_before : Rf_eodksuw ownerInfo ag1 G1 ε T v = 1 / 2 := by decide +kernel
theorem Rf_eodksuw_after : Rf_eodksuw ownerInfo ag1 G1 ε T' v' = 1 := by decide +kernel
/-- eodpsuw keeps `1` -/
theorem Rf_eodpsuw_before : Rf_eodpsuw ownerInfo ag1 G1 ε T v = 1 := by decide +kernel
theorem Rf_eodpsuw_after : Rf_eodpsuw ownerInfo ag1 G1 ε T' v' = 1 := by decide +kernel

end Examples.AMFaW

open Examples.PastW Examples.AMFaW in
/-- **eodksuw violates (AMFa)**: removing the possibility `v2` of `w`, which is not above `v`,
raises `R_f(v)` from `1/2` to `1` -/
theorem eodksuw_not_AMFa : ¬ (eodksuw (ownerInfos ℚ)).AMFa := by
  intro hR
  have := hR Sg1 ag1 wfT wfT' h ε G1 v' rfl v_not_below
  change Rf_eodksuw ownerInfo ag1 G1 ε T' v' ≤ Rf_eodksuw ownerInfo ag1 G1 ε T (h.back AMF.bk v') at this
  rw [back_v, Rf_eodksuw_after, Rf_eodksuw_before] at this
  norm_num at this

open Examples.PastW Examples.AMFaW in
/-- so does eodksuw.v (both values are at most `1`) -/
theorem eodksuw_v_not_AMFa : ¬ (eodksuw_v ℚ).AMFa := by
  intro hR
  have := hR Sg1 ag1 wfT wfT' h ε G1 v' rfl v_not_below
  change min (Rf_eodksuw ownerInfo ag1 G1 ε T' v') 1 ≤
    min (Rf_eodksuw ownerInfo ag1 G1 ε T (h.back AMF.bk v')) 1 at this
  rw [back_v, Rf_eodksuw_after, Rf_eodksuw_before] at this
  norm_num at this

end Responsibility

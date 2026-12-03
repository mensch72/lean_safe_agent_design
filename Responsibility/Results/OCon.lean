import Responsibility.Results.TreeIso

/-!
# (OCon): outcomes matter only through the event

(OCon) asks that renaming the outcomes along `g : O → O'` with `ε' (g o) ↔ ε o` changes no
value: on `T.mapO g` at `q` the values are those on `T` at `q.mapOBack g`.  Every ingredient
of variants 0–6 and 6h sees an outcome only through `decide (ε o)` (in the likelihood and in
`GTree.certain`), and `mapO` changes neither the shape of the tree nor its labels; so
positions, resolutions, likelihoods, reachability, classes and path sums correspond term by
term (`Results/TreeIso.lean`, the case `φ = SigHom.id`).

* Variants 0–6, 6h (with `ownerInfos`) satisfy (OCon); so do variant 7 (the subgroup
  closure of 6) and variant 8 (its information-set closure).
* (OCon) is inherited by the subgroup closure (`RF.closure_OCon`), the information-set
  closure (`RF.labelClosure_OCon`) and the (NUR) correction (`RF.nurCorrect_OCon`): the
  possible outcomes of a strategy on `T.mapO g` are those on `T`, renamed, so the
  unavoidable responsibility does not change.  Hence the closures 2^c–5^c and the corrected
  variants 6, 7, 8 satisfy (OCon).

Variant 10 (`odrsuw_h`, the maximum of variant 6 over the orbit of a configuration) is not
covered, and the natural argument does not give it.  Renaming a derivation from `T` step by
step gives one from `T.mapO g` (by inspection; not formalised), but not conversely: the
converse (IAT) steps (`OrbitStep.eq'` of `EqStep.iat`, `EqStep.iatc`) need the copies of the
pulled node to carry literally the same branches `other`, and a non-injective `g` can make
copies equal that differ only in the names of their outcomes.  The renamed configuration then
has an unpull step that the original one lacks, so its orbit may be larger.  Whether (OCon)
holds for variant 10 is open.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

variable (R : RF K)

/-- (OCon) is inherited by the subgroup closure -/
theorem closure_OCon (hR : R.OCon) : R.closure.OCon := by
  intro I O O' _ S ag T hT ε _ ε' _ g hg G q
  exact ⟨R.closure_Rb_eq_closure_Rb _ _ G _ _ fun H _ => (hR S ag T hT ε ε' g hg H q).1,
    R.closure_Rf_eq_closure_Rf _ _ G _ _ fun H _ => (hR S ag T hT ε ε' g hg H q).2⟩

/-- (OCon) is inherited by the information-set closure -/
theorem labelClosure_OCon (hR : R.OCon) : R.labelClosure.OCon := by
  intro I O O' _ S ag T hT ε _ ε' _ g hg G q
  exact ⟨R.labelClosure_Rb_eq_of ag G ε' ε fun M _ =>
      (hR S (agFict ag M) T hT ε ε' g hg {none} q).1,
    R.labelClosure_Rf_eq_of ag G ε' ε fun M _ => (hR S (agFict ag M) T hT ε ε' g hg {none} q).2⟩

/-- (OCon) is inherited by the (NUR) correction: the possible outcomes of every strategy
correspond, so the unavoidable responsibility is unchanged -/
theorem nurCorrect_OCon (hR : R.OCon) : R.nurCorrect.OCon := by
  intro I O O' _ S ag T hT ε _ ε' _ g hg G q
  refine ⟨?_, (hR S ag T hT ε ε' g hg G q).2⟩
  rw [nurCorrect_Rb, nurCorrect_Rb, (hR S ag T hT ε ε' g hg G q).1,
    R.unavoidable_eq_of_iso (φ := SigHom.id S) (ag := ag) (ag' := ag) (fun _ _ e => e)
      (fun _ => rfl) (TIso.ofMapO g T) ε ε' G fun q' => by
        rw [TIso.back_ofMapO]; exact (hR S ag T hT ε ε' g hg G q').1]

end RF

/-! ### The variants -/

theorem clbodm_OCon : (clbodm K).OCon := clbodm_IsoInv.OCon
theorem lbods_OCon : (lbods K).OCon := lbods_IsoInv.OCon
theorem quwods_OCon : (quwods (ownerInfos K)).OCon := quwods_IsoInv.OCon
theorem odquws_OCon : (odquws (ownerInfos K)).OCon := odquws_IsoInv.OCon
theorem odquwns_OCon : (odquwns (ownerInfos K)).OCon := odquwns_IsoInv.OCon
theorem odqsuw_OCon : (odqsuw (ownerInfos K)).OCon := odqsuw_IsoInv.OCon
theorem odrsuw_OCon : (odrsuw (ownerInfos K)).OCon := odrsuw_IsoInv.OCon
theorem odrspuw_OCon : (odrspuw (ownerInfos K)).OCon := odrspuw_IsoInv.OCon
theorem odrsuw_g_OCon : (odrsuw_g (ownerInfos K)).OCon := odrsuw_g_IsoInv.OCon
theorem odrsuw_i_OCon : (odrsuw_i K).OCon := odrsuw_i_IsoInv.OCon

/-! ### The closures of variants 2–5 and the corrected variants -/

theorem quwods_g_OCon : (quwods (ownerInfos K)).closure.OCon := RF.closure_OCon _ quwods_OCon
theorem odquws_g_OCon : (odquws (ownerInfos K)).closure.OCon := RF.closure_OCon _ odquws_OCon
theorem odquwns_g_OCon : (odquwns (ownerInfos K)).closure.OCon := RF.closure_OCon _ odquwns_OCon
theorem odqsuw_g_OCon : (odqsuw (ownerInfos K)).closure.OCon := RF.closure_OCon _ odqsuw_OCon

theorem odrsuw_c_OCon : (odrsuw (ownerInfos K)).nurCorrect.OCon := RF.nurCorrect_OCon _ odrsuw_OCon
theorem odrsuw_gc_OCon : (odrsuw_gc ℚ).OCon := RF.nurCorrect_OCon _ odrsuw_g_OCon
theorem odrsuw_ic_OCon : (odrsuw_i K).nurCorrect.OCon := RF.nurCorrect_OCon _ odrsuw_i_OCon

end Responsibility

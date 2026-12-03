import Responsibility.Results.GapsA2
import Responsibility.Results.Variant_odrspuw_Inv
import Responsibility.Results.Atom_odrspuw
import Responsibility.Results.WeightedInv

/-!
# Sweep, round 3: (Reindex) for odrspuw (6h) and odrspuw.t (7h)

The re-indexing rewrite keeps every path's decisions, so following a plan is unchanged along
the back map (`Reindex.bk_follows'`), and the correspondence of `odrsuw_Reindex` serves odrspuw's
coherent histories (`odrspuw_eq_of_reachSpec`); the forward part is odrsuw's.  odrspuw.t inherits
(Reindex) by `RF.atomClosure_Reindex`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

theorem Reindex.bk_follows' (ag : OwnerMap S I) (G : Group I) (π : Profile S) {t t' : GTree S O K}
    (l : Reindex t t') (q' : Path t') :
    (Reindex.bk l q').follows ag G π = q'.follows ag G π := by
  cases l with
  | amb ι ι' e child =>
    cases q' with
    | here => rfl
    | cons s q => cases s with | amb j => rfl
  | chn ι ι' e p child =>
    cases q' with
    | here => rfl
    | cons s q => cases s with | chn j => rfl

/-- **odrspuw satisfies (Reindex)** -/
theorem odrspuw_Reindex : (odrspuw (ownerInfos K)).Reindex := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM Reindex.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (Reindex.localSpec (K := K) ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => odrspuw_eq_of_reachSpec (Reindex.reachSpec ag G ε)
      (fun l π q' => Reindex.bk_follows' ag G π l q') h hT hs q',
    fun hd => (Reindex.reachSpec ag G ε).Rf_odrsuw_eq h hT (fun _ _ => trivial) hs
      (fun _ _ => trivial) q' hd⟩

/-- **odrspuw.t satisfies (Reindex)** -/
theorem odrspuw_t_Reindex : (odrspuw_t K).Reindex := RF.atomClosure_Reindex _ odrspuw_Reindex

end Responsibility

import Responsibility.Results.Sweep12C
import Responsibility.Results.GapsA2

/-!
# Sweep, round 3: (Reindex) for the (NUR)-corrected variant 6 and odrsuw.ck

Re-indexing keeps outcomes and plans (`Reindex.followSpec`), so the (NUR) correction keeps
(Reindex) (`RF.nurCorrect_InvariantUnder`), and the atom maximum keeps it as well
(`RF.atomMax_Reindex`): odrsuw.ck has (Reindex).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} [DecidableEq I] {O : Type}

theorem Reindex.followSpec {S : Sig} (ag : OwnerMap S I) (G : Group I) :
    FollowSpec (SigHom.id S) Reindex.bk (fun _ => True) ag ag G (O := O) (K := K) id where
  out l _ q' := by
    cases l with
    | amb ι ι' e child =>
      cases q' with
      | here => rfl
      | cons s q => cases s with | amb j => rfl
    | chn ι ι' e p child =>
      cases q' with
      | here => rfl
      | cons s q => cases s with | chn j => rfl
  fol l _ σ _ q' hq' := by
    cases l with
    | amb ι ι' e child =>
      cases q' with
      | here => rfl
      | cons s q => cases s with | amb j => exact hq'
    | chn ι ι' e p child =>
      cases q' with
      | here => rfl
      | cons s q => cases s with | chn j => exact hq'
  surj l _ σ _ q hq hf := by
    cases l with
    | amb ι ι' e child =>
      cases q with
      | here => simp [GTree.isOutcome] at hq
      | cons s q =>
        cases s with
        | amb i =>
          obtain ⟨j, rfl⟩ := e.surjective i
          exact ⟨.cons (.amb j) q, rfl, hf⟩
    | chn ι ι' e p child =>
      cases q with
      | here => simp [GTree.isOutcome] at hq
      | cons s q =>
        cases s with
        | chn i =>
          obtain ⟨j, rfl⟩ := e.surjective i
          exact ⟨.cons (.chn j) q, rfl, hf⟩

theorem RF.nurCorrect_Reindex (R : RF K) (hR : R.Reindex) : R.nurCorrect.Reindex :=
  R.nurCorrect_InvariantUnder _ _ _ hR fun _ ag G _ _ _ _ h _ =>
    Ctx.outcomeCorr (Reindex.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem odrsuw_ck_Reindex : (odrsuw_ck (K := K)).Reindex :=
  RF.atomMax_Reindex _ (RF.nurCorrect_Reindex _ odrsuw_Reindex)

end Responsibility

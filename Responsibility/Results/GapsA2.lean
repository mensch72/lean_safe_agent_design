import Responsibility.Results.Cap

/-!
# Gaps A2: (Reindex) for odrsuw (variant 6) and its closures

(Reindex) (re-indexing the successors of an ambiguity or chance node) for variant 6, through
the reachability correspondence of `Results/ReachSim.lean` (`ReachSpec`): the scenario relation
`Reindex.Rel` and the data `ex`, `ex'`, `root`, `pos` are those of eodpsuw
(`Reindex.reachSpecE`, `Results/WeightedInv.lean`); reachability under a scenario is transported
in both directions as reachability under a full profile is there.  The class field of
`SimSpecIM` comes from `Reindex.localSpec` (`Results/Prop2.lean`).

Results: `odrsuw_Reindex`; by the transfer lemmas `odrsuw_g_Reindex` (6^c, `RF.closure_Reindex`),
`odrsuw_i_Reindex` (6^n), `odrsuw_t_Reindex` (odrsuw.t, `RF.atomClosure_Reindex`), `odrsuw_tv_Reindex`
(odrsuw.tv), `odrsuw_o_Reindex`, `odrsuw_l_Reindex` (the interiors).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Sig} {O : Type}

section reindex6
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem Reindex.reachable_local : ∀ {t t' : GTree S O K} (l : Reindex t t') {r : Res t} {r' : Res t'},
    Reindex.Rel l r r' → ∀ (τ : Profile S) (q' : Path t'), Path.reachable ag G τ r' q' = true →
    Path.reachable ag G τ r (Reindex.bk l q') = true := by
  intro t t' l r r' hrel τ q' hq'
  cases l with
  | amb ι ι' e child =>
    obtain ⟨i, f⟩ := r
    obtain ⟨j, g⟩ := r'
    obtain ⟨rfl, h2⟩ := hrel
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb j' =>
        obtain ⟨hj, hq⟩ := (Bool.and_eq_true _ _).mp hq'
        obtain rfl : j = j' := of_decide_eq_true hj
        exact (Bool.and_eq_true _ _).mpr ⟨by simp, by rw [← h2]; exact hq⟩
  | chn ι ι' e p child =>
    replace hrel : ∀ j, r' j = r (e j) := hrel
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | chn j =>
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hq'
        exact (Bool.and_eq_true _ _).mpr ⟨h1, by rw [← hrel j]; exact h2⟩

theorem Reindex.surjReach_local : ∀ {t t' : GTree S O K} (l : Reindex t t') {r : Res t} {r' : Res t'},
    Reindex.Rel l r r' → ∀ (τ : Profile S) (q : Path t) (y : S.Y), q.subtree.label? = some y →
    Path.reachable ag G τ r q = true →
    ∃ q' : Path t', Reindex.bk l q' = q ∧ q'.subtree.label? = some y ∧
      Path.reachable ag G τ r' q' = true := by
  intro t t' l r r' hrel τ q y hy hq
  cases l with
  | amb ι ι' e child =>
    obtain ⟨i, f⟩ := r
    obtain ⟨j, g⟩ := r'
    obtain ⟨rfl, h2⟩ := hrel
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q₀ =>
      cases s with
      | amb i₀ =>
        obtain ⟨hi, hq⟩ := (Bool.and_eq_true _ _).mp hq
        obtain rfl : e j = i₀ := of_decide_eq_true hi
        exact ⟨.cons (.amb j) q₀, rfl, hy,
          (Bool.and_eq_true _ _).mpr ⟨by simp, by rw [h2]; exact hq⟩⟩
  | chn ι ι' e p child =>
    replace hrel : ∀ j, r' j = r (e j) := hrel
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q₀ =>
      cases s with
      | chn i₀ =>
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hq
        obtain ⟨j, rfl⟩ := e.surjective i₀
        exact ⟨.cons (.chn j) q₀, rfl, hy,
          (Bool.and_eq_true _ _).mpr ⟨h1, by rw [hrel j]; exact h2⟩⟩

/-- the reachability correspondence of (Reindex) for variant 6 -/
theorem Reindex.reachSpec :
    ReachSpec (K := K) ag G ε Reindex.bk (fun _ => True) (fun _ => True) Reindex.Rel where
  ex := (Reindex.reachSpecE ag G ε).ex
  root := (Reindex.reachSpecE ag G ε).root
  pos := (Reindex.reachSpecE ag G ε).pos
  reach l _ _ _ _ hrel τ q' hq' := Reindex.reachable_local ag G l hrel τ q' hq'
  ex' := (Reindex.reachSpecE ag G ε).ex'
  surj l _ _ _ _ hrel τ q y _ hy hq := Reindex.surjReach_local ag G l hrel τ q y hy hq

end reindex6

/-- **odrsuw (variant 6) satisfies (Reindex)** -/
theorem odrsuw_Reindex : (odrsuw (ownerInfos K)).Reindex := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM Reindex.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (Reindex.localSpec (K := K) ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (Reindex.reachSpec ag G ε).Rb_odrsuw_eq h hT (fun _ _ => trivial) hs
      (fun _ _ => trivial) q',
    fun hd => (Reindex.reachSpec ag G ε).Rf_odrsuw_eq h hT (fun _ _ => trivial) hs
      (fun _ _ => trivial) q' hd⟩

/-- 6^c = variant 7 has (Reindex) -/
theorem odrsuw_g_Reindex : (odrsuw_g (ownerInfos K)).Reindex := RF.closure_Reindex _ odrsuw_Reindex
/-- 6^n = variant 8 has (Reindex) -/
theorem odrsuw_i_Reindex : (odrsuw_i K).Reindex := RF.labelClosure_Reindex _ odrsuw_Reindex
/-- odrsuw.t has (Reindex) -/
theorem odrsuw_t_Reindex : (odrsuw_t K).Reindex := RF.atomClosure_Reindex _ odrsuw_Reindex
/-- odrsuw.tv has (Reindex) -/
theorem odrsuw_tv_Reindex : (odrsuw_tv K).Reindex := (odrsuw_t K).cap_Reindex odrsuw_t_Reindex
/-- the interiors 6^o, 6^l have (Reindex) -/
theorem odrsuw_o_Reindex : (odrsuw_o (K := K)).Reindex := RF.interior_Reindex _ odrsuw_Reindex
theorem odrsuw_l_Reindex : (odrsuw_l (K := K)).Reindex := RF.labelInterior_Reindex _ odrsuw_Reindex

end Responsibility

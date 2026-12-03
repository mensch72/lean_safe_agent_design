import Responsibility.Results.LabelClosure
import Responsibility.Results.Variant_odrspuw_CI

/-!
# Forward complementation symmetry (FCS)

(FCS) asks that forward responsibility does not change when the event `ε` is replaced by its
complement (`RF.FCS`).  On well-formed trees the likelihood of the complement is one minus the
likelihood (`like_compl`), because the probabilities of a chance node sum to one.

* Variant 3: its forward responsibility is the influence `max_σ ℓ − min_σ ℓ`, which is invariant
  under `ℓ ↦ 1 − ℓ` (`odquws_FCS`, for every information model).  Both closures inherit (FCS) from
  any base that has it (`RF.closure_FCS`, `RF.labelClosure_FCS`), so `3^c` has it (`odquws_g_FCS`).
* Variant 8: variant 6 fails (FCS), but its information-set closure has it (`odrsuw_i_FCS`).  At a
  node of the group, variant 8's value is variant 6's value for the fictitious agent that owns
  the node's information set and nothing else (`odrsuw_i_Rf_eq_single`): a larger set of the
  group's information sets never gives more (`Rf_odrsuw_le_single`; the others' profile is replaced
  by the minimising strategy of the larger set and the actions along the path, which keeps the
  node reachable).  For a group owning a single information set, the risk of the riskiest action
  in a scenario is `max_a ℓ_a − min_a ℓ_a`, invariant under complementation
  (`Rf_odrsuw_single_FCS`).
* Variants 1, 2, 4, 5, 6, 7, 6h and the closures `2^c`, `4^c`, `5^c` fail (FCS)
  (`RFk_not_FCS`), all on one tree with one agent and two nested nodes (`Examples.FCSfail`):
  at the outer node the agent goes on to the inner node (bad or good) or stops (bad).  For the
  bad event, stopping is a risk (`R_f = 1`); for its complement neither action is, since after
  either one the complement can still be avoided (`R_f = 0`).  Variants 3 and 8 give `1` for
  both events (`Examples.FCSfail.Rf_odquws_eps`, …, `Examples.FCSfail.odrsuw_i_compl`).

Generic helper lemmas are in the namespace `FCS`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace FCS

/-! ### The likelihood of the complement -/

theorem list_sum_mul_one_sub {α : Type} (p f : α → K) : ∀ l : List α,
    (l.map fun i => p i * (1 - f i)).sum = (l.map p).sum - (l.map fun i => p i * f i).sum
  | [] => by simp
  | a :: l => by
      simp only [List.map_cons, List.sum_cons, list_sum_mul_one_sub p f l]
      ring

section compl
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε] (σ τ : Profile S)

/-- on well-formed trees the likelihood of the complement is one minus the likelihood -/
theorem like_compl : ∀ (t : GTree S O K), t.WF → ∀ r : Res t,
    like ag G (fun o => ¬ ε o) σ τ t r = 1 - like ag G ε σ τ t r
  | .outcome o, _, _ => by
      simp only [like]
      by_cases h : ε o <;> simp [h]
  | .decision y child, h, r => by
      simp only [like]
      exact like_compl (child _) (h.decision _) (r _)
  | .ambiguity ι child, h, (i, r) => by
      simp only [like]
      exact like_compl (child i) (h.ambiguity i) (r i)
  | .chance ι p child, h, r => by
      simp only [like]
      obtain ⟨-, hsum, hc⟩ := h.chance
      have e : (ι.elems.map fun i => p i * like ag G (fun o => ¬ ε o) σ τ (child i) (r i)) =
          ι.elems.map fun i => p i * (1 - like ag G ε σ τ (child i) (r i)) :=
        List.map_congr_left fun i _ => by rw [like_compl (child i) (hc i) (r i)]
      rw [e, list_sum_mul_one_sub, hsum]

theorem likeAt_compl {T : GTree S O K} (hT : T.WF) (r : Res T) (q : Path T) :
    likeAt ag G (fun o => ¬ ε o) σ τ T r q = 1 - likeAt ag G ε σ τ T r q :=
  like_compl ag G ε σ τ _ (hT.subtree q) _

end compl

section minmax
variable {S : Sig}

theorem pmax_one_sub (f : Profile S → K) : (pmax fun σ => 1 - f σ) = 1 - pmin f := by
  apply le_antisymm
  · exact pmax_le fun σ => by linarith [pmin_le f σ]
  · obtain ⟨σ, hσ⟩ := exists_pmin_eq f
    rw [hσ]
    exact le_pmax (fun σ => 1 - f σ) σ

theorem pmin_one_sub (f : Profile S → K) : (pmin fun σ => 1 - f σ) = 1 - pmax f := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_pmax_eq f
    rw [hσ]
    exact pmin_le (fun σ => 1 - f σ) σ
  · exact le_pmin fun σ => by linarith [le_pmax f σ]

end minmax

/-! ### Variant 3 and the closures -/

section v3
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} (IM : InfoModel I S O ℚ) (ag : OwnerMap S I)
  (G : Group I) (ε : Event O) [DecidablePred ε]

/-- the influence is the same for an event and its complement -/
theorem influence_compl {T : GTree S O ℚ} (hT : T.WF) (p : Path T) :
    influence IM ag G (fun o => ¬ ε o) T p = influence IM ag G ε T p := by
  unfold influence
  refine pmax_congr fun τ => rmax_congr fun r => cmax_congr IM ag G fun q _ => ?_
  have e : ∀ σ, likeAt ag G (fun o => ¬ ε o) σ τ T r q = 1 - likeAt ag G ε σ τ T r q :=
    fun σ => likeAt_compl ag G ε σ τ hT r q
  rw [pmax_congr e, pmin_congr e, pmax_one_sub, pmin_one_sub]
  ring

end v3

end FCS

/-- variant 3 satisfies (FCS), for every information model -/
theorem odquws_FCS (IM : (InfoModels ℚ)) : (odquws IM).FCS :=
  fun S ag _ hT ε _ G p => FCS.influence_compl (IM S _) ag G ε hT p

/-- the subgroup closure inherits (FCS) -/
theorem RF.closure_FCS (R : RF K) (hR : R.FCS) : R.closure.FCS :=
  fun S ag T hT ε _ G p =>
    R.closure_Rf_eq_closure_Rf ag ag G (fun o => ¬ ε o) ε fun H _ => hR S ag T hT ε H p

/-- the information-set closure inherits (FCS) -/
theorem RF.labelClosure_FCS (R : RF K) (hR : R.FCS) : R.labelClosure.FCS :=
  fun S ag T hT ε _ G p =>
    R.labelClosure_Rf_eq_of ag G (fun o => ¬ ε o) ε fun M _ => hR S (agFict ag M) T hT ε {none} p

theorem odquws_g_FCS : (odquws (ownerInfos ℚ)).closure.FCS := RF.closure_FCS _ (odquws_FCS _)

/-- the information-set closure of variant 3 (not a variant of the tables) -/
theorem odquws_labelClosure_FCS : (odquws (ownerInfos ℚ)).labelClosure.FCS :=
  RF.labelClosure_FCS _ (odquws_FCS _)

/-! ### Variant 8 -/

namespace FCS

section single
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

/-- no label occurring below a position is the label of a decision above it -/
theorem Path.prefix_label_ne_occ :
    ∀ {t : GTree S O K}, t.WF → ∀ (x : Path t) {z : S.Y}, Occ z x.subtree →
      ∀ w ∈ x.prefixes, w.1.subtree.label? ≠ some z
  | _, _, .here, _, _, w, hw => by simp [Path.prefixes] at hw
  | .decision y₀ child, hT, .cons (.dec a) x, z, hz, w, hw => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨w', hw', rfl⟩
      · intro he
        have he' : y₀ = z := Option.some.inj he
        subst he'
        exact (occ_iff_countLabel_ne_zero _ _).1 (Occ.of_path x hz) (hT.countLabel_child a)
      · exact Path.prefix_label_ne_occ (hT.decision a) x hz w' hw'
  | .ambiguity _ _, hT, .cons (.amb i) x, z, hz, w, hw => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨w', hw', rfl⟩
      · simp [GTree.label?]
      · exact Path.prefix_label_ne_occ (hT.ambiguity i) x hz w' hw'
  | .chance _ _ _, hT, .cons (.chn i) x, z, hz, w, hw => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hw
      rcases hw with rfl | ⟨w', hw', rfl⟩
      · simp [GTree.label?]
      · exact Path.prefix_label_ne_occ (hT.chance.2.2 i) x hz w' hw'

/-- a position reachable for some group stays reachable, for any group, when the others play
its history -/
theorem Path.reachable_histProfile {I' : Type} [DecidableEq I'] (ag : OwnerMap S I) (G : Group I)
    (ag' : OwnerMap S I') (G' : Group I') (τ π₀ : Profile S) :
    ∀ {t : GTree S O ℚ}, t.WF → ∀ (r : Res t) (q : Path t), Path.reachable ag G τ r q = true →
      Path.reachable ag' G' (q.histProfile π₀) r q = true
  | _, _, _, .here, _ => rfl
  | .decision y child, hT, r, .cons (.dec a) q, h => by
      have h2 : Path.reachable ag G τ (r a) q = true := by
        simp only [Path.reachable, Bool.and_eq_true] at h
        exact h.2
      have ih := Path.reachable_histProfile ag G ag' G' τ π₀ (hT.decision a) (r a) q h2
      show ((decide (ag' y ∈ G') || decide (Function.update (q.histProfile π₀) y a y = a)) &&
          Path.reachable ag' G' (Function.update (q.histProfile π₀) y a) (r a) q) = true
      rw [Function.update_self, Path.reachable_congr_labels ag' G' (τ' := q.histProfile π₀)
        (fun z hz => Function.update_of_ne (fun e => by
          subst e
          exact (occ_iff_countLabel_ne_zero _ _).1 hz (hT.countLabel_child a)) _ _) (r a) q]
      simp only [decide_true, Bool.or_true, Bool.true_and]
      exact ih
  | .ambiguity _ _, hT, (i, r), .cons (.amb j) q, h => by
      simp only [Path.reachable, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, Path.reachable_histProfile ag G ag' G' τ π₀ (hT.ambiguity j) (r j) q h.2⟩
  | .chance _ _ _, hT, r, .cons (.chn j) q, h => by
      simp only [Path.reachable, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, Path.reachable_histProfile ag G ag' G' τ π₀ (hT.chance.2.2 j) (r j) q h.2⟩

theorem combine_of_mem (ag : OwnerMap S I) (G : Group I) (σ τ : Profile S) {z : S.Y} (h : ag z ∈ G) :
    combine ag G σ τ z = σ z := by simp [combine, h]

theorem combine_of_not_mem (ag : OwnerMap S I) (G : Group I) (σ τ : Profile S) {z : S.Y}
    (h : ag z ∉ G) : combine ag G σ τ z = τ z := by simp [combine, h]

/-- likelihoods agree when the combined profiles agree on the labels of the subtree -/
theorem like_congr_combine {I' : Type} [DecidableEq I'] (ag : OwnerMap S I) (G : Group I)
    (ag' : OwnerMap S I') (G' : Group I') (ε : Event O) [DecidablePred ε] {σ τ σ' τ' : Profile S}
    (t : GTree S O K) (h : ∀ z, Occ z t → combine ag G σ τ z = combine ag' G' σ' τ' z)
    (r : Res t) : like ag G ε σ τ t r = like ag' G' ε σ' τ' t r := by
  rw [like_combine ag G ε σ τ t r, like_combine ag' G' ε σ' τ' t r,
    like_congr_own (ag := ag) (ag' := ag') (G := ∅) (G' := ∅) (fun _ => by simp) ε σ _ t r,
    like_empty_group ag' ε σ σ' _ t r]
  exact like_congr_labels ag' ∅ ε t (fun z hz => ⟨rfl, h z hz⟩) r

/-- the shortfall of committing to `a` at `y`, for a group owning `y`, is at most the shortfall
for a group owning only `y`, in a scenario that keeps the position reachable: the others play
the minimising strategy of the first group and, above the position, its history -/
theorem shortfall_le_single {I' : Type} [DecidableEq I'] (ag : OwnerMap S I) (G : Group I)
    (ag₁ : OwnerMap S I') (G₁ : Group I') (ε : Event O) [DecidablePred ε] {T : GTree S O ℚ}
    (hT : T.WF) {y : S.Y} (hy : ag y ∈ G) (hy₁ : ∀ z, ag₁ z ∈ G₁ ↔ z = y) (a : S.Act y)
    (τ : Profile S) (r : Res T) (q : Path T) :
    ∃ τ₁ : Profile S, (Path.reachable ag G τ r q = true → Path.reachable ag₁ G₁ τ₁ r q = true) ∧
      (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
          (pmin fun σ => likeAt ag G ε σ τ T r q) ≤
        (pmin fun σ => likeAt ag₁ G₁ ε (Function.update σ y a) τ₁ T r q) -
          (pmin fun σ => likeAt ag₁ G₁ ε σ τ₁ T r q) := by
  obtain ⟨σ₀, hσ₀⟩ := exists_pmin_eq fun σ => likeAt ag G ε σ τ T r q
  refine ⟨q.histProfile (combine ag G σ₀ τ),
    fun h => Path.reachable_histProfile ag G ag₁ G₁ τ _ hT r q h, ?_⟩
  have hocc : ∀ z, Occ z q.subtree →
      q.histProfile (combine ag G σ₀ τ) z = combine ag G σ₀ τ z := fun z hz =>
    Path.histProfile_of_not_label _ q (Path.prefix_label_ne_occ hT q hz)
  have h1 : (pmin fun σ => likeAt ag₁ G₁ ε σ (q.histProfile (combine ag G σ₀ τ)) T r q) ≤
      likeAt ag G ε σ₀ τ T r q := by
    refine (pmin_le _ (combine ag G σ₀ τ)).trans (le_of_eq ?_)
    refine like_congr_combine ag₁ G₁ ag G ε _ (fun z hz => ?_) _
    by_cases hz1 : ag₁ z ∈ G₁
    · rw [combine_of_mem ag₁ G₁ _ _ hz1]
    · rw [combine_of_not_mem ag₁ G₁ _ _ hz1, hocc z hz]
  have h2 : (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) ≤
      pmin fun σ => likeAt ag₁ G₁ ε (Function.update σ y a)
        (q.histProfile (combine ag G σ₀ τ)) T r q := by
    refine le_pmin fun σ => (pmin_le _ σ₀).trans (le_of_eq ?_)
    refine like_congr_combine ag G ag₁ G₁ ε _ (fun z hz => ?_) _
    by_cases hzy : z = y
    · subst hzy
      rw [combine_of_mem ag G _ _ hy, combine_of_mem ag₁ G₁ _ _ ((hy₁ _).2 rfl),
        Function.update_self, Function.update_self]
    · have e1 : combine ag G (Function.update σ₀ y a) τ z = combine ag G σ₀ τ z := by
        simp only [combine, Function.update_of_ne hzy]
      rw [e1, combine_of_not_mem ag₁ G₁ _ _ (fun h => hzy ((hy₁ z).1 h)), hocc z hz]
  rw [hσ₀]
  linarith

theorem rho_odrsuw_Dec_nonneg (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
    [DecidablePred ε] {T : GTree S O K} (p : Path T) (y : S.Y) (a : S.Act y) :
    0 ≤ rho_odrsuw_Dec IM ag G ε p y a :=
  (lmax_nonneg' _ fun q _ =>
      shortfall_nonneg ag G ε y a S.defaultProfile (Res.default T) q).trans
    (le_pmax_rmax (fun τ r => riskZ_odrsuw_Dec IM ag G ε τ r p y a) S.defaultProfile (Res.default T))

end single

end FCS

section v8
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

open FCS

/-- variant 6 at a node of the group never exceeds variant 6 for a group that owns the node's
information set and nothing else -/
theorem Rf_odrsuw_le_single {I' : Type} [DecidableEq I'] (ag : OwnerMap S I) (G : Group I)
    (ag₁ : OwnerMap S I') (G₁ : Group I') (ε : Event O) [DecidablePred ε] {T : GTree S O ℚ}
    (hT : T.WF) {p : Path T} {y : S.Y} (hp : p.subtree.label? = some y) (hy : ag y ∈ G)
    (hy₁ : ∀ z, ag₁ z ∈ G₁ ↔ z = y) :
    Rf_odrsuw ownerInfo ag G ε T p ≤ Rf_odrsuw ownerInfo ag₁ G₁ ε T p := by
  rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε p hp, Rf_odrsuw_eq_lmax ownerInfo ag₁ G₁ ε p hp]
  refine lmax_mono _ (Ix.elems_ne_nil _) fun a _ => ?_
  refine pmax_le fun τ => rmax_le fun r => ?_
  refine lmax_le' _ (rho_odrsuw_Dec_nonneg ownerInfo ag₁ G₁ ε p y a) fun q hq => ?_
  rw [List.mem_filter] at hq
  obtain ⟨τ₁, hreach, hle⟩ := shortfall_le_single ag G ag₁ G₁ ε hT hy hy₁ a τ r q
  refine hle.trans ?_
  refine le_trans ?_ (le_pmax_rmax (fun τ r => riskZ_odrsuw_Dec ownerInfo ag₁ G₁ ε τ r p y a) τ₁ r)
  exact le_lmax (fun q => (pmin fun σ => likeAt ag₁ G₁ ε (Function.update σ y a) τ₁ T r q) -
      (pmin fun σ => likeAt ag₁ G₁ ε σ τ₁ T r q)) (List.mem_filter.2 ⟨hq.1, hreach hq.2⟩)

/-- for a group owning at most the label of the node, the forward responsibility of variant 6
for an event whose likelihoods are one minus those of `ε` is at most that for `ε` -/
theorem Rf_odrsuw_compl_le_single (ag : OwnerMap S I) (G : Group I) (ε ε' : Event O) [DecidablePred ε]
    [DecidablePred ε'] {T : GTree S O K} {p : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hy : ∀ z, ag z ∈ G → z = y)
    (hc : ∀ σ τ r q, likeAt ag G ε' σ τ T r q = 1 - likeAt ag G ε σ τ T r q) :
    Rf_odrsuw ownerInfo ag G ε' T p ≤ Rf_odrsuw ownerInfo ag G ε T p := by
  rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε' p hp]
  refine lmax_le _ (Ix.elems_ne_nil _) fun a _ => ?_
  refine pmax_le fun τ => rmax_le fun r => ?_
  refine lmax_le' _ (Rf_odrsuw_nonneg ownerInfo ag G ε p) fun q hq => ?_
  obtain ⟨σ₁, hσ₁⟩ := exists_pmax_eq fun σ => likeAt ag G ε σ τ T r q
  have e : ∀ σ, likeAt ag G ε (Function.update σ y (σ₁ y)) τ T r q = likeAt ag G ε σ₁ τ T r q :=
    fun σ => likeAt_congr_mem ag G ε τ (fun z hz => by
      obtain rfl := hy z hz
      exact Function.update_self _ _ _) r q
  have h1 := pmin_le (fun σ => likeAt ag G ε' (Function.update σ y a) τ T r q) S.defaultProfile
  have h2 : (pmin fun σ => likeAt ag G ε' σ τ T r q) = 1 - likeAt ag G ε σ₁ τ T r q := by
    rw [pmin_congr fun σ => hc σ τ r q, pmin_one_sub, hσ₁]
  have h3 : (pmin fun σ => likeAt ag G ε (Function.update σ y (σ₁ y)) τ T r q) =
      likeAt ag G ε σ₁ τ T r q := by
    rw [pmin_congr e, Voting.pmin_const]
  have h4 := pmin_le (fun σ => likeAt ag G ε σ τ T r q) (Function.update S.defaultProfile y a)
  have hD : (pmin fun σ => likeAt ag G ε' (Function.update σ y a) τ T r q) -
        (pmin fun σ => likeAt ag G ε' σ τ T r q) ≤
      (pmin fun σ => likeAt ag G ε (Function.update σ y (σ₁ y)) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q) := by
    rw [hc] at h1
    rw [h2, h3]
    linarith
  refine hD.trans ?_
  refine le_trans ?_ ((le_lmax (rho_odrsuw_Dec ownerInfo ag G ε p y) (Ix.mem_elems _ (σ₁ y))).trans
    (Rf_odrsuw_eq_lmax ownerInfo ag G ε p hp).ge)
  refine le_trans ?_ (le_pmax_rmax (fun τ r => riskZ_odrsuw_Dec ownerInfo ag G ε τ r p y (σ₁ y)) τ r)
  exact le_lmax (fun q => (pmin fun σ => likeAt ag G ε (Function.update σ y (σ₁ y)) τ T r q) -
      (pmin fun σ => likeAt ag G ε σ τ T r q)) hq

/-- (FCS) for variant 6 and a group owning at most the label of the node -/
theorem Rf_odrsuw_single_FCS (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    {T : GTree S O K} (hT : T.WF) {p : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hy : ∀ z, ag z ∈ G → z = y) :
    Rf_odrsuw ownerInfo ag G (fun o => ¬ ε o) T p = Rf_odrsuw ownerInfo ag G ε T p :=
  le_antisymm
    (Rf_odrsuw_compl_le_single ag G ε (fun o => ¬ ε o) hp hy fun σ τ r q =>
      likeAt_compl ag G ε σ τ hT r q)
    (Rf_odrsuw_compl_le_single ag G (fun o => ¬ ε o) ε hp hy fun σ τ r q => by
      linarith [likeAt_compl ag G ε σ τ hT r q])

variable (ag : OwnerMap S I) {G : Group I} (ε : Event O) [DecidablePred ε] {T : GTree S O ℚ}

/-- at a node of the group, variant 8 is variant 6 for the fictitious agent owning the node's
information set alone -/
theorem odrsuw_i_Rf_eq_single (hT : T.WF) {p : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hy : ag y ∈ G) : (odrsuw_i ℚ).Rf S ag T ε G p = Rf_odrsuw ownerInfo (agFict ag {y}) {none} ε T p := by
  have hy₁ : ∀ z, agFict ag {y} z ∈ ({none} : Finset (Option I)) ↔ z = y := fun z => by
    rw [agFict_mem_iff, Finset.mem_singleton]
  apply le_antisymm
  · refine (odrsuw (ownerInfos ℚ)).labelClosure_Rf_le ag T ε fun M _ => ?_
    show Rf_odrsuw ownerInfo (agFict ag M) {none} ε T p ≤ _
    by_cases hyM : y ∈ M
    · exact Rf_odrsuw_le_single (agFict ag M) {none} (agFict ag {y}) {none} ε hT hp
        ((agFict_mem_iff ag M y).2 hyM) hy₁
    · rw [Rf_odrsuw_eq_zero_of_not_mem ownerInfo (agFict ag M) {none} ε p fun z hz => by
        rw [hp, Option.some.injEq] at hz
        subst hz
        rw [agFict_mem_iff]
        exact hyM]
      exact Rf_odrsuw_nonneg ownerInfo _ _ ε p
  · exact (odrsuw (ownerInfos ℚ)).le_labelClosure_Rf ag T ε
      (Finset.singleton_subset_iff.2 (mem_labelsOf.2 hy)) p

/-- variant 8 vanishes at nodes the group does not own -/
theorem odrsuw_i_Rf_eq_zero {p : Path T} (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) :
    (odrsuw_i ℚ).Rf S ag T ε G p = 0 := by
  apply le_antisymm
  · refine (odrsuw (ownerInfos ℚ)).labelClosure_Rf_le ag T ε fun M hM => ?_
    show Rf_odrsuw ownerInfo (agFict ag M) {none} ε T p ≤ 0
    refine le_of_eq (Rf_odrsuw_eq_zero_of_not_mem ownerInfo (agFict ag M) {none} ε p fun z hz hzM => ?_)
    exact h z hz (mem_labelsOf.1 (hM ((agFict_mem_iff ag M z).1 hzM)))
  · exact (Rf_odrsuw_nonneg ownerInfo (agFict ag ∅) {none} ε p).trans
      ((odrsuw (ownerInfos ℚ)).le_labelClosure_Rf ag T ε (Finset.empty_subset _) p)

end v8

/-- variant 8 satisfies (FCS) -/
theorem odrsuw_i_FCS : (odrsuw_i ℚ).FCS := by
  intro I O _ S ag T hT ε _ G p
  by_cases h : ∃ y, p.subtree.label? = some y ∧ ag y ∈ G
  · obtain ⟨y, hp, hy⟩ := h
    rw [odrsuw_i_Rf_eq_single ag (fun o => ¬ ε o) hT hp hy, odrsuw_i_Rf_eq_single ag ε hT hp hy]
    exact Rf_odrsuw_single_FCS (agFict ag {y}) {none} ε hT hp fun z hz =>
      Finset.mem_singleton.1 ((agFict_mem_iff ag {y} z).1 hz)
  · have h' : ∀ y, p.subtree.label? = some y → ag y ∉ G := fun y hp hy => h ⟨y, hp, hy⟩
    rw [odrsuw_i_Rf_eq_zero ag (fun o => ¬ ε o) h', odrsuw_i_Rf_eq_zero ag ε h']

/-! ### The counterexample: one agent, two nested nodes -/

namespace Examples.FCSfail

/-- one agent; label `0` is the outer node (`0` = go on, `1` = stop, bad), label `1` the inner
node (`0` = bad, `1` = good) -/
abbrev Sg : Sig :=
  { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Unit := fun _ => ()

def T : GTree Sg (Fin 3) ℚ := .decision 0 ![.decision 1 ![.outcome 0, .outcome 1], .outcome 2]

/-- outcomes `0` and `2` are bad -/
def ε (o : Fin 3) : Prop := o = 0 ∨ o = 2
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 2))

theorem wf : T.WF := by decide

theorem Rf_lbods_eps : Rf_lbods ag {()} ε T .here = 1 := by decide +kernel
theorem Rf_lbods_compl : Rf_lbods ag {()} (fun o => ¬ ε o) T .here = 0 := by decide +kernel
theorem Rf_quwods_eps : Rf_quwods ownerInfo ag {()} ε T .here = 1 := by decide +kernel
theorem Rf_quwods_compl : Rf_quwods ownerInfo ag {()} (fun o => ¬ ε o) T .here = 0 := by decide +kernel
theorem Rf_odquwns_eps : Rf_odquwns ownerInfo ag {()} ε T .here = 1 := by decide +kernel
theorem Rf_odquwns_compl : Rf_odquwns ownerInfo ag {()} (fun o => ¬ ε o) T .here = 0 := by decide +kernel
theorem Rf_odqsuw_eps : Rf_odqsuw ownerInfo ag {()} ε T .here = 1 := by decide +kernel
theorem Rf_odqsuw_compl : Rf_odqsuw ownerInfo ag {()} (fun o => ¬ ε o) T .here = 0 := by decide +kernel
theorem Rf_odrsuw_eps : Rf_odrsuw ownerInfo ag {()} ε T .here = 1 := by decide +kernel
theorem Rf_odrsuw_compl : Rf_odrsuw ownerInfo ag {()} (fun o => ¬ ε o) T .here = 0 := by decide +kernel

/-- variant 3 charges `1` for both events -/
theorem Rf_odquws_eps : Rf_odquws ownerInfo ag {()} ε T .here = 1 := by decide +kernel
theorem Rf_odquws_compl : Rf_odquws ownerInfo ag {()} (fun o => ¬ ε o) T .here = 1 := by decide +kernel

/-- so does variant 8: the fictitious owner of the outer node alone treats the inner node as
an adversary, who may choose the complement -/
theorem odrsuw_i_eps : (odrsuw_i ℚ).Rf Sg ag T ε {()} .here = 1 := by
  rw [odrsuw_i_Rf_eq_single ag ε wf (p := .here) (y := 0) rfl (by decide)]
  decide +kernel
theorem odrsuw_i_compl : (odrsuw_i ℚ).Rf Sg ag T (fun o => ¬ ε o) {()} .here = 1 := by
  rw [odrsuw_i_Rf_eq_single ag (fun o => ¬ ε o) wf (p := .here) (y := 0) rfl (by decide)]
  decide +kernel

end Examples.FCSfail

open Examples.FCSfail

theorem lbods_not_FCS : ¬ (lbods ℚ).FCS := by
  intro h
  have e : Rf_lbods ag {()} (fun o => ¬ ε o) T .here = Rf_lbods ag {()} ε T .here := h Sg ag T wf ε {()} .here
  rw [Rf_lbods_compl, Rf_lbods_eps] at e
  norm_num at e

theorem quwods_not_FCS : ¬ (quwods (ownerInfos ℚ)).FCS := by
  intro h
  have e : Rf_quwods ownerInfo ag {()} (fun o => ¬ ε o) T .here = Rf_quwods ownerInfo ag {()} ε T .here :=
    h Sg ag T wf ε {()} .here
  rw [Rf_quwods_compl, Rf_quwods_eps] at e
  norm_num at e

theorem odquwns_not_FCS : ¬ (odquwns (ownerInfos ℚ)).FCS := by
  intro h
  have e : Rf_odquwns ownerInfo ag {()} (fun o => ¬ ε o) T .here = Rf_odquwns ownerInfo ag {()} ε T .here :=
    h Sg ag T wf ε {()} .here
  rw [Rf_odquwns_compl, Rf_odquwns_eps] at e
  norm_num at e

theorem odqsuw_not_FCS : ¬ (odqsuw (ownerInfos ℚ)).FCS := by
  intro h
  have e : Rf_odqsuw ownerInfo ag {()} (fun o => ¬ ε o) T .here = Rf_odqsuw ownerInfo ag {()} ε T .here :=
    h Sg ag T wf ε {()} .here
  rw [Rf_odqsuw_compl, Rf_odqsuw_eps] at e
  norm_num at e

theorem odrsuw_not_FCS : ¬ (odrsuw (ownerInfos ℚ)).FCS := by
  intro h
  have e : Rf_odrsuw ownerInfo ag {()} (fun o => ¬ ε o) T .here = Rf_odrsuw ownerInfo ag {()} ε T .here :=
    h Sg ag T wf ε {()} .here
  rw [Rf_odrsuw_compl, Rf_odrsuw_eps] at e
  norm_num at e

/-- variant 6h has variant 6's forward responsibility -/
theorem odrspuw_not_FCS : ¬ (odrspuw (ownerInfos ℚ)).FCS := fun h => odrsuw_not_FCS h

theorem odrsuw_g_not_FCS : ¬ (odrsuw_g (ownerInfos ℚ)).FCS := by
  intro h
  have e : Rf_odrsuw_g ownerInfo ag {()} (fun o => ¬ ε o) T .here = Rf_odrsuw_g ownerInfo ag {()} ε T .here :=
    h Sg ag T wf ε {()} .here
  rw [Rf_odrsuw_g_singleton, Rf_odrsuw_g_singleton, Rf_odrsuw_compl, Rf_odrsuw_eps] at e
  norm_num at e

theorem quwods_g_not_FCS : ¬ (quwods (ownerInfos ℚ)).closure.FCS := by
  intro h
  have e := h Sg ag T wf ε {()} .here
  rw [RF.closure_Rf_singleton _ _ _ _ (quwods_tame _), RF.closure_Rf_singleton _ _ _ _ (quwods_tame _)]
    at e
  have e' : Rf_quwods ownerInfo ag {()} (fun o => ¬ ε o) T .here = Rf_quwods ownerInfo ag {()} ε T .here := e
  rw [Rf_quwods_compl, Rf_quwods_eps] at e'
  norm_num at e'

theorem odquwns_g_not_FCS : ¬ (odquwns (ownerInfos ℚ)).closure.FCS := by
  intro h
  have e := h Sg ag T wf ε {()} .here
  rw [RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _), RF.closure_Rf_singleton _ _ _ _ (odquwns_tame _)]
    at e
  have e' : Rf_odquwns ownerInfo ag {()} (fun o => ¬ ε o) T .here = Rf_odquwns ownerInfo ag {()} ε T .here := e
  rw [Rf_odquwns_compl, Rf_odquwns_eps] at e'
  norm_num at e'

theorem odqsuw_g_not_FCS : ¬ (odqsuw (ownerInfos ℚ)).closure.FCS := by
  intro h
  have e := h Sg ag T wf ε {()} .here
  rw [RF.closure_Rf_singleton _ _ _ _ (odqsuw_tame _), RF.closure_Rf_singleton _ _ _ _ (odqsuw_tame _)]
    at e
  have e' : Rf_odqsuw ownerInfo ag {()} (fun o => ¬ ε o) T .here = Rf_odqsuw ownerInfo ag {()} ε T .here := e
  rw [Rf_odqsuw_compl, Rf_odqsuw_eps] at e'
  norm_num at e'

end Responsibility

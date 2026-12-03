import Responsibility.Results.PContPos
import Responsibility.Results.PCont_odrsuw
import Responsibility.Results.Separation
import Responsibility.Results.CalbSeq
import Responsibility.Results.JFR

/-!
# The chance-weighted class: eodpsuw (`eodpsuw`) and its atom closure eodpsuw.t (`eodpsuw_t`)

Variant 6 (odrsuw) takes, within a scenario `ζ = (τ, r)`, the *maximum* of the per-node
shortfall over the members of the information set that are reachable under `ζ`.  Where that
uncertainty about the position comes from chance with known probabilities, the maximum treats
a probability like ambiguity: a member behind a branch of probability `p` counts fully for
every `p > 0` and not at all at `p = 0` (`odrsuw_not_PContJ`).  The chance-weighted class
(`paper_v2/WEIGHTED_CLASS.md` §2; prototype `prototype/weighted_class.py`) evaluates the
decision at the level of the information set instead:

* an *own past* `h` is a strategy of the group; the *cell* of `(ζ, h)` consists of the members
  `q` of the information set whose path follows `τ` at the others' nodes, `h` at the group's
  nodes, `r` at the ambiguity nodes and only chance branches of positive probability
  (`Path.reachP (combine ag G h τ) r q`), weighted by the product `Path.prob q` of the chance
  probabilities on the path, normalised over the cell (`cellLike`);
* `ω_I(ζ, h) = min_σ Σ_q P(q | ζ, h) ℓ(ε | q, σ, ζ)` and `ω_{I,a}` the same with `σ(y) = a`: one
  strategy for the whole information set;
* the term of `a` at `v` in `ζ` is `max_h [ω_{I,a}(ζ, h) − ω_I(ζ, h)]` over the own pasts with
  a nonempty cell, and `0` if every cell is empty (the edge case of the note: no contribution
  from members of probability `0`, which keeps (IZP)).

The rest is variant 6: `Rb_eodpsuw` sums the terms along the path within a scenario and takes the
maximum over scenarios, `Rf_eodpsuw` is the maximum over the actions, `eodpsuw` the pair, and `eodpsuw_t`
the atom closure (`RF.atomClosure`) of `eodpsuw ownerInfos`.  The structure mirrors
`Results/Variant_odrsuw.lean` and `Results/Variant_odrsuw_General.lean`, so that the proof patterns of
variant 6 transfer.
-/

namespace Responsibility

variable {I : Type} {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Path probabilities and reachability under a full profile -/

/-- the product of the chance probabilities along a path -/
def Path.prob : {t : GTree S O K} → Path t → K
  | _, .here => 1
  | .decision _ _, .cons (.dec _) q => Path.prob q
  | .ambiguity _ _, .cons (.amb _) q => Path.prob q
  | .chance _ p _, .cons (.chn j) q => p j * Path.prob q

/-- is `q` reached when all decision nodes play `π`, ambiguity is resolved by `r` and only
chance branches of positive probability are taken? -/
def Path.reachP (π : Profile S) : {t : GTree S O K} → Res t → Path t → Bool
  | _, _, .here => true
  | .decision y _, r, .cons (.dec a) q => decide (π y = a) && Path.reachP π (r a) q
  | .ambiguity _ _, (i, r), .cons (.amb j) q => decide (i = j) && Path.reachP π (r j) q
  | .chance _ p _, r, .cons (.chn j) q => decide (0 < p j) && Path.reachP π (r j) q

/-- a reached position has positive path probability -/
theorem Path.prob_pos_of_reachP (π : Profile S) :
    ∀ {t : GTree S O K} (r : Res t) (q : Path t), Path.reachP π r q = true → 0 < q.prob
  | _, _, .here, _ => one_pos
  | .decision _ _, r, .cons (.dec a) q, h => by
      simp only [Path.reachP, Bool.and_eq_true] at h
      exact Path.prob_pos_of_reachP π (r a) q h.2
  | .ambiguity _ _, (i, r), .cons (.amb j) q, h => by
      simp only [Path.reachP, Bool.and_eq_true] at h
      exact Path.prob_pos_of_reachP π (r j) q h.2
  | .chance _ p _, r, .cons (.chn j) q, h => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at h
      exact mul_pos h.1 (Path.prob_pos_of_reachP π (r j) q h.2)

/-- decidable equality of positions, without assuming decidable equality of the outcomes
(the derived instance needs it, because it compares the tree indices as well) -/
def Path.decEq : {t : GTree S O K} → (p q : Path t) → Decidable (p = q)
  | _, .here, .here => isTrue rfl
  | _, .here, .cons _ _ => isFalse fun h => by cases h
  | _, .cons _ _, .here => isFalse fun h => by cases h
  | .decision _ _, .cons (.dec a) p, .cons (.dec b) q =>
      if h : a = b then by
        subst h
        exact match Path.decEq p q with
          | isTrue e => isTrue (e ▸ rfl)
          | isFalse ne => isFalse fun e => ne (eq_of_heq (Path.cons.inj e).2)
      else isFalse fun e => h (by cases e; rfl)
  | .ambiguity _ _, .cons (.amb i) p, .cons (.amb j) q =>
      if h : i = j then by
        subst h
        exact match Path.decEq p q with
          | isTrue e => isTrue (e ▸ rfl)
          | isFalse ne => isFalse fun e => ne (eq_of_heq (Path.cons.inj e).2)
      else isFalse fun e => h (by cases e; rfl)
  | .chance _ _ _, .cons (.chn i) p, .cons (.chn j) q =>
      if h : i = j then by
        subst h
        exact match Path.decEq p q with
          | isTrue e => isTrue (e ▸ rfl)
          | isFalse ne => isFalse fun e => ne (eq_of_heq (Path.cons.inj e).2)
      else isFalse fun e => h (by cases e; rfl)

instance (t : GTree S O K) : DecidableEq (Path t) := Path.decEq

section defs
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O K)

/-- the cell of the scenario `(τ, r)` and the own past `h` at `p`: the members of the
information class of `p` (without repetitions) reached when the group plays `h`, the others
`τ`, ambiguity is resolved by `r` and only positive chance branches are taken -/
def cellE (τ h : Profile S) (r : Res T) (p : Path T) : List (Path T) :=
  (IM.cls T ag G p).dedup.filter fun q => Path.reachP (combine ag G h τ) r q

/-- the total path probability of a cell -/
def cellMass (τ h : Profile S) (r : Res T) (p : Path T) : K :=
  ((cellE IM ag G T τ h r p).map Path.prob).sum

/-- the chance-weighted likelihood of `σ` over the cell: `Σ_q P(q | ζ, h) ℓ(ε | q, σ, ζ)` -/
def cellLike (τ h : Profile S) (r : Res T) (p : Path T) (σ : Profile S) : K :=
  ((cellE IM ag G T τ h r p).map fun q => q.prob * likeAt ag G ε σ τ T r q).sum /
    cellMass IM ag G T τ h r p

/-- the own pasts with a nonempty cell -/
def pastsE (τ : Profile S) (r : Res T) (p : Path T) : List (Profile S) :=
  S.allProfiles.filter fun h => !(cellE IM ag G T τ h r p).isEmpty

/-- the weighted per-scenario term of the action `a` of label `y` at `p`: the largest, over
the own pasts with a nonempty cell, excess of the best weighted likelihood when committed to
`a` over the best weighted likelihood (`0` if every cell is empty) -/
def riskZ_eodpsuw_Dec (τ : Profile S) (r : Res T) (p : Path T) (y : S.Y) (a : S.Act y) : K :=
  lmax (fun h =>
      (pmin fun σ => cellLike IM ag G ε T τ h r p (Function.update σ y a)) -
        (pmin fun σ => cellLike IM ag G ε T τ h r p σ))
    (pastsE IM ag G T τ r p)

/-- the weighted per-scenario term of the step `s` at `p` -/
def riskZ_eodpsuw (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) : K :=
  match s.actAt with
  | some ⟨y, a⟩ => riskZ_eodpsuw_Dec IM ag G ε T τ r p y a
  | none => 0

/-- eodpsuw, backward -/
def Rb_eodpsuw (p : Path T) : K := pmax fun τ => rmax T fun r => pathSum ag G T (riskZ_eodpsuw IM ag G ε T τ r) p

/-- the weighted risk of a step: the scenario maximum of the weighted per-scenario term -/
def rho_eodpsuw (p : Path T) (s : Step p.subtree) : K :=
  pmax fun τ => rmax T fun r => riskZ_eodpsuw IM ag G ε T τ r p s

/-- eodpsuw, forward -/
def Rf_eodpsuw (p : Path T) : K := stepMax T (rho_eodpsuw IM ag G ε T) p

end defs

/-- eodpsuw, relative to an information model -/
def eodpsuw {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (IM : InfoModels K) :
    RF K where
  Rb S ag T ε _ G p := Rb_eodpsuw (IM S _) ag G ε T p
  Rf S ag T ε _ G p := Rf_eodpsuw (IM S _) ag G ε T p

/-- eodpsuw.t: the atom closure of eodpsuw -/
def eodpsuw_t (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K :=
  (eodpsuw (ownerInfos K)).atomClosure

/-! ### The paradigmatic situations (the values of variant 6 throughout) -/

namespace Examples

namespace Shoot
theorem Rf_eodpsuw_v1 : Rf_eodpsuw ownerInfo ag G ε T v1 = 1 := by decide +kernel
theorem Rf_eodpsuw_v2 : Rf_eodpsuw ownerInfo ag G ε T v2 = 1 := by decide +kernel
theorem Rb_eodpsuw_v4 : Rb_eodpsuw ownerInfo ag G ε T v4 = 1 := by decide +kernel
theorem Rb_eodpsuw_v6 : Rb_eodpsuw ownerInfo ag G ε T v6 = 1 := by decide +kernel
end Shoot

namespace Throw
theorem Rf_eodpsuw_v1 : Rf_eodpsuw ownerInfo ag Gi ε T v1 = 1 := by decide +kernel
theorem Rf_eodpsuw_v2 : Rf_eodpsuw ownerInfo ag Gi ε T v2 = 1 := by decide +kernel
theorem Rb_eodpsuw_v6 : Rb_eodpsuw ownerInfo ag Gi ε T v6 = 1 := by decide +kernel
theorem Rb_eodpsuw_v6_ij : Rb_eodpsuw ownerInfo ag Gij ε T v6 = 2 := by decide +kernel
end Throw

namespace MinProb
theorem norm_Rf_eodpsuw : Rf_eodpsuw ownerInfo ag G ε (T 0 1) (v1 0 1) = 1 := by decide +kernel
theorem norm_Rb_eodpsuw : Rb_eodpsuw ownerInfo ag G ε (T 0 1) (v5 0 1) = 1 := by decide +kernel
theorem norm_Rb_eodpsuw' : Rb_eodpsuw ownerInfo ag G ε (T 0 1) (v2 0 1) = 0 := by decide +kernel
theorem Rf_eodpsuw_quarter : Rf_eodpsuw ownerInfo ag G ε (T (1/4) (3/4)) (v1 _ _) = 1/2 := by decide +kernel
theorem Rb_eodpsuw_quarter : Rb_eodpsuw ownerInfo ag G ε (T (1/4) (3/4)) (v5 _ _) = 1/2 := by decide +kernel
end MinProb

namespace Climate
theorem Rb_eodpsuw_v10 : (Rb_eodpsuw (K := ℚ)) ownerInfo ag G ε T v10 = 1 := by decide +kernel
theorem Rb_eodpsuw_v11 : (Rb_eodpsuw (K := ℚ)) ownerInfo ag G ε T v11 = 1 := by decide +kernel
end Climate

namespace GSMfail
theorem Rb_eodpsuw_i : (Rb_eodpsuw (K := ℚ)) ownerInfo ag Gi ε T o1 = 1 := by decide +kernel
theorem Rb_eodpsuw_ij : (Rb_eodpsuw (K := ℚ)) ownerInfo ag Gij ε T o1 = 0 := by decide +kernel
end GSMfail

/-! The (PContJ) counterexample of variant 6: eodpsuw gives `p` instead of `1` -/
namespace ZeroProb
theorem Rf_eodpsuw_quarter : (Rf_eodpsuw (K := ℚ)) ownerInfo ag G ε (Tp (1/4)) (pu2 (1/4)) = 1/4 := by decide +kernel
/-- the outcome "`u1`, `x`" -/
def o1 (p : ℚ) : Path (Tp p) := .cons (.chn 0) (.cons (.dec 0) .here)
theorem vec_one : (![u1, u2] : Fin 2 → GTree Sg Bool ℚ) 1 = u2 := by simp
/-- the outcome "`u2`, `x`" (the second child is `u2`, which the elaborator does not see
through the vector notation; hence the cast) -/
def o3 (p : ℚ) : Path (Tp p) :=
  .cons (.chn 1) ((Path.cons (t := u2) (.dec 0) .here).cast vec_one.symm)
theorem Rb_eodpsuw_quarter_u2 : (Rb_eodpsuw (K := ℚ)) ownerInfo ag G ε (Tp (1/4)) (o3 (1/4)) = 1/4 := by decide +kernel
theorem Rb_eodpsuw_quarter_u1 : (Rb_eodpsuw (K := ℚ)) ownerInfo ag G ε (Tp (1/4)) (o1 (1/4)) = 1/4 := by decide +kernel
theorem Rf_eodpsuw_zero : (Rf_eodpsuw (K := ℚ)) ownerInfo ag G ε (Tp 0) (pu2 0) = 0 := by decide +kernel
end ZeroProb

end Examples

/-! ### Nodup lists -/

section lists
variable {α : Type}

/-- a list without repetitions all of whose members are equal is a singleton or empty -/
theorem List.eq_singleton_of_nodup_of_subsingleton {l : List α} (hn : l.Nodup)
    (hs : ∀ x ∈ l, ∀ y ∈ l, x = y) (hne : l ≠ []) : ∃ a, l = [a] := by
  match l, hn, hne with
  | [a], _, _ => exact ⟨a, rfl⟩
  | a :: b :: l, hn, _ =>
    have hab : a = b := hs a List.mem_cons_self b (List.mem_cons_of_mem _ List.mem_cons_self)
    exact absurd (by rw [hab]; exact List.mem_cons_self) (List.nodup_cons.1 hn).1

end lists

/-! ### Reachability under a full profile versus reachability under a scenario -/

section reach
variable [DecidableEq I] (ag : OwnerMap S I) (G : Group I)

/-- a position reached when the group plays `h` is reachable under the scenario -/
theorem Path.reachable_of_reachP (τ h : Profile S) :
    ∀ {t : GTree S O K} (r : Res t) (q : Path t), Path.reachP (combine ag G h τ) r q = true →
      Path.reachable ag G τ r q = true
  | _, _, .here, _ => rfl
  | .decision y _, r, .cons (.dec a) q, hq => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hq
      simp only [Path.reachable, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨?_, Path.reachable_of_reachP τ h (r a) q hq.2⟩
      by_cases hy : ag y ∈ G
      · exact Or.inl hy
      · exact Or.inr (by simpa [combine, hy] using hq.1)
  | .ambiguity _ _, (i, r), .cons (.amb j) q, hq => by
      simp only [Path.reachP, Bool.and_eq_true] at hq
      exact (Bool.and_eq_true _ _).mpr ⟨hq.1, Path.reachable_of_reachP τ h (r j) q hq.2⟩
  | .chance _ p _, r, .cons (.chn j) q, hq => by
      simp only [Path.reachP, Bool.and_eq_true] at hq
      exact (Bool.and_eq_true _ _).mpr ⟨hq.1, Path.reachable_of_reachP τ h (r j) q hq.2⟩

omit [DecidableEq I] in
/-- a label that does not occur below a step does not occur below its target -/
theorem GTree.countLabel_step_eq_zero {t : GTree S O K} {y : S.Y} (h : t.countLabel y = 0)
    (s : Step t) : s.target.countLabel y = 0 := by
  rw [countLabel_eq_zero_iff] at h ⊢
  cases s with
  | dec a => exact (positionsWithLabel_decision_eq_nil.1 h).2 a
  | amb i =>
    simp only [positionsWithLabel, List.flatMap_eq_nil_iff] at h
    exact List.map_eq_nil_iff.1 (h i (Ix.mem_elems _ i))
  | chn i =>
    simp only [positionsWithLabel, List.flatMap_eq_nil_iff] at h
    exact List.map_eq_nil_iff.1 (h i (Ix.mem_elems _ i))

omit [DecidableEq I] in
/-- reachability under a full profile only depends on the profile at the labels of the tree -/
theorem Path.reachP_congr {π π' : Profile S} {y : S.Y} (hπ : ∀ z, z ≠ y → π z = π' z) :
    ∀ {t : GTree S O K}, t.countLabel y = 0 → ∀ (r : Res t) (q : Path t),
      Path.reachP π r q = Path.reachP π' r q
  | _, _, _, .here => rfl
  | .decision z _, h, r, .cons (.dec a) q => by
      have hz : z ≠ y := (positionsWithLabel_decision_eq_nil.1 (countLabel_eq_zero_iff.1 h)).1
      show (decide (π z = a) && Path.reachP π (r a) q) = (decide (π' z = a) && Path.reachP π' (r a) q)
      rw [hπ z hz]
      exact congrArg (decide (π' z = a) && ·)
        (Path.reachP_congr hπ (GTree.countLabel_step_eq_zero h (.dec a)) (r a) q)
  | .ambiguity _ _, h, (i, r), .cons (.amb j) q => by
      show (decide (i = j) && Path.reachP π (r j) q) = (decide (i = j) && Path.reachP π' (r j) q)
      exact congrArg (decide (i = j) && ·)
        (Path.reachP_congr hπ (GTree.countLabel_step_eq_zero h (.amb j)) (r j) q)
  | .chance _ p _, h, r, .cons (.chn j) q => by
      show (decide (0 < p j) && Path.reachP π (r j) q) = (decide (0 < p j) && Path.reachP π' (r j) q)
      exact congrArg (decide (0 < p j) && ·)
        (Path.reachP_congr hπ (GTree.countLabel_step_eq_zero h (.chn j)) (r j) q)

/-- in a well-formed tree, a reachable position is reached when the group plays some own
past -/
theorem Path.exists_reachP_of_reachable (τ : Profile S) :
    ∀ {t : GTree S O K}, t.WF → ∀ (r : Res t) (q : Path t), Path.reachable ag G τ r q = true →
      ∃ h : Profile S, Path.reachP (combine ag G h τ) r q = true
  | _, _, _, .here, _ => ⟨S.defaultProfile, rfl⟩
  | .decision y _, hT, r, .cons (.dec a) q, hq => by
      simp only [Path.reachable, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq
      obtain ⟨h, hh⟩ := Path.exists_reachP_of_reachable τ (hT.decision a) (r a) q hq.2
      refine ⟨Function.update h y a, ?_⟩
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · by_cases hy : ag y ∈ G
        · simp [combine, hy]
        · simp [combine, hy, hq.1.resolve_left hy]
      · rw [Path.reachP_congr (π' := combine ag G h τ) (y := y) ?_ (hT.countLabel_child a) (r a) q]
        · exact hh
        · intro z hz
          simp [combine, Function.update_of_ne hz]
  | .ambiguity _ _, hT, (i, r), .cons (.amb j) q, hq => by
      simp only [Path.reachable, Bool.and_eq_true] at hq
      obtain ⟨h, hh⟩ := Path.exists_reachP_of_reachable τ (hT.ambiguity j) (r j) q hq.2
      exact ⟨h, (Bool.and_eq_true _ _).mpr ⟨hq.1, hh⟩⟩
  | .chance _ p _, hT, r, .cons (.chn j) q, hq => by
      simp only [Path.reachable, Bool.and_eq_true] at hq
      obtain ⟨h, hh⟩ := Path.exists_reachP_of_reachable τ (hT.chance.2.2 j) (r j) q hq.2
      exact ⟨h, (Bool.and_eq_true _ _).mpr ⟨hq.1, hh⟩⟩

end reach

/-! ### General properties of eodpsuw -/

section general
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K}

theorem mem_cellE {τ h : Profile S} {r : Res T} {p q : Path T} :
    q ∈ cellE IM ag G T τ h r p ↔ q ∈ IM.cls T ag G p ∧ Path.reachP (combine ag G h τ) r q = true := by
  simp only [cellE, List.mem_filter, List.mem_dedup]

theorem cellE_nodup (τ h : Profile S) (r : Res T) (p : Path T) : (cellE IM ag G T τ h r p).Nodup :=
  (List.nodup_dedup _).filter _

theorem mem_pastsE {τ : Profile S} {r : Res T} {p : Path T} {h : Profile S} :
    h ∈ pastsE IM ag G T τ r p ↔ cellE IM ag G T τ h r p ≠ [] := by
  simp only [pastsE, List.mem_filter, S.mem_allProfiles, true_and, Bool.not_eq_eq_eq_not,
    Bool.not_true, List.isEmpty_eq_false_iff]

theorem cellMass_pos {τ h : Profile S} {r : Res T} {p : Path T} (hne : cellE IM ag G T τ h r p ≠ []) :
    0 < cellMass IM ag G T τ h r p := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
  unfold cellMass
  obtain ⟨l₁, l₂, e⟩ := List.append_of_mem hq
  rw [e, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  have h1 : ∀ x ∈ cellE IM ag G T τ h r p, 0 ≤ x.prob := fun x hx =>
    (Path.prob_pos_of_reachP _ r x ((mem_cellE IM ag G).1 hx).2).le
  have h2 : 0 ≤ (l₁.map Path.prob).sum := List.sum_nonneg fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h1 y (e ▸ List.mem_append_left _ hy)
  have h3 : 0 ≤ (l₂.map Path.prob).sum := List.sum_nonneg fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h1 y (e ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  have h4 := Path.prob_pos_of_reachP _ r q ((mem_cellE IM ag G).1 hq).2
  linarith

/-- the weighted likelihood lies between the least and the largest likelihood in the cell; in
particular it is `0` when the cell is empty -/
theorem cellLike_eq_zero_of_nil {τ h : Profile S} {r : Res T} {p : Path T}
    (hc : cellE IM ag G T τ h r p = []) (σ : Profile S) : cellLike IM ag G ε T τ h r p σ = 0 := by
  simp [cellLike, hc]

/-- a cell with a single member gives the likelihood at that member -/
theorem cellLike_singleton {τ h : Profile S} {r : Res T} {p q : Path T}
    (hc : cellE IM ag G T τ h r p = [q]) (σ : Profile S) :
    cellLike IM ag G ε T τ h r p σ = likeAt ag G ε σ τ T r q := by
  have hq : 0 < q.prob := Path.prob_pos_of_reachP _ r q ((mem_cellE IM ag G).1 (hc ▸ List.mem_singleton_self q)).2
  simp only [cellLike, cellMass, hc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact mul_div_cancel_left₀ _ hq.ne'

/-- the weighted per-scenario term of a decision step -/
theorem riskZ_eodpsuw_eq_dec (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) {y : S.Y}
    {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) :
    riskZ_eodpsuw IM ag G ε T τ r p s = riskZ_eodpsuw_Dec IM ag G ε T τ r p y a := by
  unfold riskZ_eodpsuw
  rw [hs]

theorem riskZ_eodpsuw_eq_zero_of_actAt_none (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree)
    (hs : s.actAt = none) : riskZ_eodpsuw IM ag G ε T τ r p s = 0 := by
  unfold riskZ_eodpsuw
  rw [hs]

/-- the weighted risk of a decision step, as a function of its label and action -/
def rho_eodpsuw_Dec (p : Path T) (y : S.Y) (a : S.Act y) : K :=
  pmax fun τ => rmax T fun r => riskZ_eodpsuw_Dec IM ag G ε T τ r p y a

theorem rho_eodpsuw_eq_dec (p : Path T) (s : Step p.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) : rho_eodpsuw IM ag G ε T p s = rho_eodpsuw_Dec IM ag G ε p y a := by
  unfold rho_eodpsuw rho_eodpsuw_Dec
  exact pmax_congr fun τ => rmax_congr fun r => riskZ_eodpsuw_eq_dec IM ag G ε τ r p s hs

theorem riskZ_eodpsuw_Dec_nonneg (τ : Profile S) (r : Res T) (p : Path T) (y : S.Y) (a : S.Act y) :
    0 ≤ riskZ_eodpsuw_Dec IM ag G ε T τ r p y a :=
  lmax_nonneg' _ fun h _ =>
    sub_nonneg.2 (le_pmin fun σ => pmin_le (fun σ => cellLike IM ag G ε T τ h r p σ) _)

/-- the weighted per-scenario term is nonnegative -/
theorem riskZ_eodpsuw_nonneg (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) :
    0 ≤ riskZ_eodpsuw IM ag G ε T τ r p s := by
  unfold riskZ_eodpsuw
  split
  · exact riskZ_eodpsuw_Dec_nonneg IM ag G ε τ r p _ _
  · exact le_rfl

/-- a step with a single action carries no weighted risk -/
theorem riskZ_eodpsuw_eq_zero_of_single (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree)
    (h : ∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y, b = a) :
    riskZ_eodpsuw IM ag G ε T τ r p s = 0 := by
  unfold riskZ_eodpsuw
  cases hs : s.actAt with
  | none => rfl
  | some ya =>
    obtain ⟨y, a⟩ := ya
    simp only
    have hz : ∀ h' : Profile S, (pmin fun σ => cellLike IM ag G ε T τ h' r p (Function.update σ y a)) -
        (pmin fun σ => cellLike IM ag G ε T τ h' r p σ) = 0 := fun h' => by
      rw [sub_eq_zero]
      exact pmin_congr fun σ => by rw [← h y a hs (σ y), Function.update_eq_self]
    exact le_antisymm (lmax_le' _ le_rfl fun h' _ => (hz h').le) (lmax_nonneg' _ fun h' _ => (hz h').ge)

/-- the weighted per-scenario term of a step at a node of a non-member is zero -/
theorem riskZ_eodpsuw_eq_zero_of_not_mem (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree)
    (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) : riskZ_eodpsuw IM ag G ε T τ r p s = 0 := by
  match hs : s.actAt with
  | none => exact riskZ_eodpsuw_eq_zero_of_actAt_none IM ag G ε τ r p s hs
  | some ⟨y, a⟩ =>
    have hy := h y (Step.label_of_actAt s hs)
    rw [riskZ_eodpsuw_eq_dec IM ag G ε τ r p s hs]
    unfold riskZ_eodpsuw_Dec
    have h0 : ∀ h' : Profile S, (pmin fun σ => cellLike IM ag G ε T τ h' r p (Function.update σ y a)) -
        (pmin fun σ => cellLike IM ag G ε T τ h' r p σ) = 0 := fun h' => by
      rw [sub_eq_zero]
      refine pmin_congr fun σ => ?_
      unfold cellLike
      congr 2
      refine List.map_congr_left fun q _ => ?_
      rw [likeAt_congr_mem ag G ε τ (fun y' hy' =>
        Function.update_of_ne (fun h : y' = y => hy (h ▸ hy')) a σ) r q]
    exact le_antisymm (lmax_le' _ le_rfl fun h' _ => (h0 h').le) (lmax_nonneg' _ fun h' _ => (h0 h').ge)

theorem rho_eodpsuw_eq_zero_of_not_mem (p : Path T) (s : Step p.subtree)
    (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) : rho_eodpsuw IM ag G ε T p s = 0 := by
  unfold rho_eodpsuw
  rw [pmax_congr fun τ => rmax_congr fun r => riskZ_eodpsuw_eq_zero_of_not_mem IM ag G ε τ r p s h,
    Voting.rmax_const, Voting.pmax_const]

theorem rho_eodpsuw_nonneg (p : Path T) (s : Step p.subtree) : 0 ≤ rho_eodpsuw IM ag G ε T p s := by
  unfold rho_eodpsuw
  obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r => riskZ_eodpsuw IM ag G ε T τ r p s
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => riskZ_eodpsuw IM ag G ε T τ r p s
  rw [hτ, hr]
  exact riskZ_eodpsuw_nonneg IM ag G ε τ r p s

theorem Rf_eodpsuw_nonneg (p : Path T) : 0 ≤ Rf_eodpsuw IM ag G ε T p :=
  lmax_nonneg' _ fun s _ => rho_eodpsuw_nonneg IM ag G ε p s

theorem Rb_eodpsuw_nonneg (p : Path T) : 0 ≤ Rb_eodpsuw IM ag G ε T p := by
  unfold Rb_eodpsuw
  obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r =>
    pathSum ag G T (riskZ_eodpsuw IM ag G ε T τ r) p
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => pathSum ag G T (riskZ_eodpsuw IM ag G ε T τ r) p
  rw [hτ, hr]
  exact pathSum_nonneg ag G _ (fun q s _ => riskZ_eodpsuw_nonneg IM ag G ε τ r q s) p

theorem Rf_eodpsuw_eq_zero_of_not_mem (p : Path T) (h : ∀ y, p.subtree.label? = some y → ag y ∉ G) :
    Rf_eodpsuw IM ag G ε T p = 0 :=
  le_antisymm (lmax_le' _ le_rfl fun s _ => (rho_eodpsuw_eq_zero_of_not_mem IM ag G ε p s h).le)
    (Rf_eodpsuw_nonneg IM ag G ε p)

theorem Rb_eodpsuw_empty (p : Path T) : Rb_eodpsuw IM ag ∅ ε T p = 0 := by
  unfold Rb_eodpsuw
  rw [pmax_congr fun τ => rmax_congr fun r => pathSum_empty ag _ p, Voting.rmax_const,
    Voting.pmax_const]

theorem Rf_eodpsuw_empty (p : Path T) : Rf_eodpsuw IM ag ∅ ε T p = 0 :=
  Rf_eodpsuw_eq_zero_of_not_mem IM ag ∅ ε p fun _ _ => by simp

/-- (BIL) for eodpsuw -/
theorem Rb_eodpsuw_eq_of_decPrefixes {p q : Path T} (h : p.decPrefixes = q.decPrefixes) :
    Rb_eodpsuw IM ag G ε T p = Rb_eodpsuw IM ag G ε T q := by
  unfold Rb_eodpsuw
  exact pmax_congr fun τ => rmax_congr fun r => by
    rw [pathSum_eq_decPrefixes, pathSum_eq_decPrefixes, h]

/-- (MBF) for eodpsuw -/
theorem Rf_eodpsuw_le_Rb_eodpsuw (p : Path T) (hp : p.subtree.isGdec ag G = true) :
    ∃ (σ : Profile S) (q : Path p.subtree), q.subtree.isOutcome = true ∧
      q.follows ag G σ = true ∧ Rf_eodpsuw IM ag G ε T p ≤ Rb_eodpsuw IM ag G ε T (p.append q) := by
  obtain ⟨s, -, hmax⟩ := exists_lmax_eq (rho_eodpsuw IM ag G ε T p) (Step.all_ne_nil_of_isGdec p hp)
  refine ⟨s.profile S.defaultProfile, .cons s (Path.followTo (s.profile S.defaultProfile) s.target),
    Path.followTo_isOutcome _ _, Step.follows_cons_profile ag G s _, ?_⟩
  unfold Rf_eodpsuw stepMax
  rw [hmax]
  unfold rho_eodpsuw
  obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r => riskZ_eodpsuw IM ag G ε T τ r p s
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => riskZ_eodpsuw IM ag G ε T τ r p s
  rw [hτ, hr]
  unfold Rb_eodpsuw
  refine le_trans ?_ (le_pmax _ τ)
  refine le_trans ?_ (le_rmax _ r)
  exact le_pathSum_of_mem ag G _ (fun q s _ => riskZ_eodpsuw_nonneg IM ag G ε τ r q s) _
    (Path.mem_prefixes_append_cons p s _) hp

/-- forward responsibility of eodpsuw as a maximum over the actions of the label -/
theorem Rf_eodpsuw_eq_lmax (p : Path T) {y : S.Y} (hp : p.subtree.label? = some y) :
    Rf_eodpsuw IM ag G ε T p = lmax (rho_eodpsuw_Dec IM ag G ε p y) (S.act y).elems :=
  stepMax_eq_lmax_act _ (fun y a => rho_eodpsuw_Dec IM ag G ε p y a) p hp fun s _ hs =>
    rho_eodpsuw_eq_dec IM ag G ε p s hs

/-! #### Cells of positions with the same class -/

/-- the cells of two positions with the same class members are permutations of each other -/
theorem cellE_perm_of_cls {p q : Path T} (hc : ∀ x, x ∈ IM.cls T ag G p ↔ x ∈ IM.cls T ag G q)
    (τ h : Profile S) (r : Res T) : (cellE IM ag G T τ h r p).Perm (cellE IM ag G T τ h r q) :=
  (List.perm_ext_iff_of_nodup (cellE_nodup IM ag G τ h r p) (cellE_nodup IM ag G τ h r q)).2
    fun x => by rw [mem_cellE, mem_cellE, hc]

theorem cellLike_congr_cls {p q : Path T} (hc : ∀ x, x ∈ IM.cls T ag G p ↔ x ∈ IM.cls T ag G q)
    (τ h : Profile S) (r : Res T) (σ : Profile S) :
    cellLike IM ag G ε T τ h r p σ = cellLike IM ag G ε T τ h r q σ := by
  have hp := cellE_perm_of_cls IM ag G hc τ h r
  unfold cellLike cellMass
  rw [(hp.map _).sum_eq, (hp.map _).sum_eq]

theorem riskZ_eodpsuw_Dec_congr_cls {p q : Path T} (hc : ∀ x, x ∈ IM.cls T ag G p ↔ x ∈ IM.cls T ag G q)
    (τ : Profile S) (r : Res T) (y : S.Y) (a : S.Act y) :
    riskZ_eodpsuw_Dec IM ag G ε T τ r p y a = riskZ_eodpsuw_Dec IM ag G ε T τ r q y a := by
  unfold riskZ_eodpsuw_Dec
  have e : pastsE IM ag G T τ r p = pastsE IM ag G T τ r q := by
    unfold pastsE
    refine List.filter_congr fun h _ => ?_
    rw [(cellE_perm_of_cls IM ag G hc τ h r).isEmpty_eq]
  rw [e]
  exact lmax_congr _ fun h _ => by
    rw [pmin_congr fun σ => cellLike_congr_cls IM ag G ε hc τ h r _,
      pmin_congr fun σ => cellLike_congr_cls IM ag G ε hc τ h r σ]

theorem rho_eodpsuw_Dec_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) (y' : S.Y) (a : S.Act y') :
    rho_eodpsuw_Dec ownerInfo ag G ε p y' a = rho_eodpsuw_Dec ownerInfo ag G ε q y' a := by
  unfold rho_eodpsuw_Dec
  exact pmax_congr fun τ => rmax_congr fun r => riskZ_eodpsuw_Dec_congr_cls ownerInfo ag G ε
    (fun x => by rw [ownerInfo_mem_cls ag G hp, ownerInfo_mem_cls ag G hq]) τ r y' a

/-- (FIU) for eodpsuw under the paper's information model -/
theorem Rf_eodpsuw_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) : Rf_eodpsuw ownerInfo ag G ε T p = Rf_eodpsuw ownerInfo ag G ε T q := by
  rw [Rf_eodpsuw_eq_lmax ownerInfo ag G ε p hp, Rf_eodpsuw_eq_lmax ownerInfo ag G ε q hq]
  exact lmax_congr _ fun a _ => rho_eodpsuw_Dec_ownerInfo_congr ag G ε hp hq y a

/-! #### Agreement with variant 6 when no cell has two members -/

/-- the member of a cell with at most one member (`p` if the cell is empty) -/
def cellHead (τ h : Profile S) (r : Res T) (p : Path T) : Path T :=
  (cellE IM ag G T τ h r p).headD p

/-- if no cell at `p` has two members, the weighted term equals variant 6's class maximum
over the reachable members (every one-member cell gives the term of its member, and every
reachable member is the cell of some own past) -/
theorem riskZ_eodpsuw_Dec_eq_riskZ_odrsuw_Dec_of_single (hT : T.WF) (τ : Profile S) (r : Res T) (p : Path T)
    (hs : ∀ h : Profile S, ∀ q ∈ cellE IM ag G T τ h r p, ∀ q' ∈ cellE IM ag G T τ h r p, q = q')
    (y : S.Y) (a : S.Act y) :
    riskZ_eodpsuw_Dec IM ag G ε T τ r p y a = riskZ_odrsuw_Dec IM ag G ε τ r p y a := by
  unfold riskZ_eodpsuw_Dec riskZ_odrsuw_Dec
  have key : ∀ h ∈ pastsE IM ag G T τ r p, cellE IM ag G T τ h r p = [cellHead IM ag G τ h r p] := by
    intro h hh
    obtain ⟨q, hq⟩ := List.eq_singleton_of_nodup_of_subsingleton (cellE_nodup IM ag G τ h r p)
      (hs h) ((mem_pastsE IM ag G).1 hh)
    unfold cellHead
    rw [hq]; rfl
  refine lmax_eq_of_surj _ (fun h => cellHead IM ag G τ h r p) (fun h hh => ?_) (fun h hh => ?_)
    (fun q hq => ?_)
  · rw [pmin_congr fun σ => cellLike_singleton IM ag G ε (key h hh) _,
      pmin_congr fun σ => cellLike_singleton IM ag G ε (key h hh) σ]
  · have hm : cellHead IM ag G τ h r p ∈ cellE IM ag G T τ h r p := by
      rw [key h hh]; exact List.mem_singleton_self _
    obtain ⟨h1, h2⟩ := (mem_cellE IM ag G).1 hm
    exact List.mem_filter.2 ⟨h1, Path.reachable_of_reachP ag G τ h r _ h2⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 hq
    obtain ⟨h, hh⟩ := Path.exists_reachP_of_reachable ag G τ hT r q h2
    have hm : q ∈ cellE IM ag G T τ h r p := (mem_cellE IM ag G).2 ⟨h1, hh⟩
    have hne : h ∈ pastsE IM ag G T τ r p := (mem_pastsE IM ag G).2 (List.ne_nil_of_mem hm)
    refine ⟨h, hne, ?_⟩
    have := key h hne
    rw [this] at hm
    exact (List.mem_singleton.1 hm).symm

/-- every cell at a position whose class is `{p}` has at most one member -/
theorem cell_single_of_cls_single (p : Path T) (hc : ∀ q ∈ IM.cls T ag G p, q = p) (τ h : Profile S)
    (r : Res T) : ∀ q ∈ cellE IM ag G T τ h r p, ∀ q' ∈ cellE IM ag G T τ h r p, q = q' :=
  fun q hq q' hq' => by
    rw [hc q ((mem_cellE IM ag G).1 hq).1, hc q' ((mem_cellE IM ag G).1 hq').1]

/-- under the paper's information model, the class of a position whose label occurs at most
once is that position alone -/
theorem ownerInfo_cls_single {p : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (h1 : T.countLabel y ≤ 1) : ∀ q ∈ (ownerInfo : InfoModel I S O K).cls T ag G p, q = p :=
  fun q hq => UniqM.of_countLabel (M := fun z => z = y) (fun _ hz => hz ▸ h1) y rfl q p
    ((ownerInfo_mem_cls ag G hp q).1 hq) hp

/-- at a decision node whose label occurs at most once, the weighted term is variant 6's -/
theorem riskZ_eodpsuw_eq_riskZ_odrsuw_of_ci (hT : T.WF) (τ : Profile S) (r : Res T) (p : Path T)
    (s : Step p.subtree) {y : S.Y} (hp : p.subtree.label? = some y) (h1 : T.countLabel y ≤ 1) :
    riskZ_eodpsuw ownerInfo ag G ε T τ r p s = riskZ_odrsuw ownerInfo ag G ε T τ r p s := by
  rcases hs : s.actAt with _ | ⟨y', a⟩
  · rw [riskZ_eodpsuw_eq_zero_of_actAt_none ownerInfo ag G ε τ r p s hs,
      riskZ_odrsuw_eq_zero_of_actAt_none ownerInfo ag G ε τ r p s hs]
  · rw [riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ r p s hs, riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r p s hs]
    exact riskZ_eodpsuw_Dec_eq_riskZ_odrsuw_Dec_of_single ownerInfo ag G ε hT τ r p
      (fun h => cell_single_of_cls_single ownerInfo ag G p (ownerInfo_cls_single ag G hp h1) τ h r) y' a

/-- under complete information of the group (each of its labels occurs at most once), eodpsuw's
backward responsibility is variant 6's -/
theorem Rb_eodpsuw_eq_Rb_odrsuw_of_ci (hT : T.WF) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1) (p : Path T) :
    Rb_eodpsuw ownerInfo ag G ε T p = Rb_odrsuw ownerInfo ag G ε T p := by
  unfold Rb_eodpsuw Rb_odrsuw
  refine pmax_congr fun τ => rmax_congr fun r => pathSum_congr ag G (fun q s hq => ?_) p
  obtain ⟨y, _, hpy, hy⟩ := (GTree.isGdec_eq_true_iff ag G _).mp hq
  exact riskZ_eodpsuw_eq_riskZ_odrsuw_of_ci ag G ε hT τ r q s (by rw [hpy]; rfl) (hci y hy)

/-- and so is its forward responsibility -/
theorem Rf_eodpsuw_eq_Rf_odrsuw_of_ci (hT : T.WF) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1) (p : Path T) :
    Rf_eodpsuw ownerInfo ag G ε T p = Rf_odrsuw ownerInfo ag G ε T p := by
  unfold Rf_eodpsuw Rf_odrsuw stepMax
  refine lmax_congr _ fun s _ => ?_
  by_cases hG : ∀ y, p.subtree.label? = some y → ag y ∉ G
  · rw [rho_eodpsuw_eq_zero_of_not_mem ownerInfo ag G ε p s hG, rho_odrsuw_eq_zero_of_not_mem ownerInfo ag G ε p s hG]
  · simp only [not_forall, not_not] at hG
    obtain ⟨y, hy, hyG⟩ := hG
    unfold rho_eodpsuw rho_odrsuw
    exact pmax_congr fun τ => rmax_congr fun r =>
      riskZ_eodpsuw_eq_riskZ_odrsuw_of_ci ag G ε hT τ r p s hy (hci y hyG)

/-! #### Dependence on the assignment through membership only -/

section own
variable {I' : Type} [DecidableEq I'] {ag' : OwnerMap S I'} {G' : Group I'}
  (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G')
include h

theorem combine_congr_own (σ τ : Profile S) : combine ag G σ τ = combine ag' G' σ τ := by
  funext y
  simp only [combine, h y]

theorem cellE_congr_own (τ h' : Profile S) (r : Res T) (p : Path T) :
    cellE ownerInfo ag G T τ h' r p = cellE ownerInfo ag' G' T τ h' r p := by
  unfold cellE
  rw [combine_congr_own ag G h]
  rfl

theorem cellLike_congr_own (τ h' : Profile S) (r : Res T) (p : Path T) (σ : Profile S) :
    cellLike ownerInfo ag G ε T τ h' r p σ = cellLike ownerInfo ag' G' ε T τ h' r p σ := by
  unfold cellLike cellMass
  rw [cellE_congr_own ag G h]
  congr 2
  exact List.map_congr_left fun q _ => by rw [likeAt_congr_own h ε σ τ T r q]

theorem riskZ_eodpsuw_congr_own (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) :
    riskZ_eodpsuw ownerInfo ag G ε T τ r p s = riskZ_eodpsuw ownerInfo ag' G' ε T τ r p s := by
  rcases hs : s.actAt with _ | ⟨y, a⟩
  · rw [riskZ_eodpsuw_eq_zero_of_actAt_none ownerInfo ag G ε τ r p s hs,
      riskZ_eodpsuw_eq_zero_of_actAt_none ownerInfo ag' G' ε τ r p s hs]
  · rw [riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ r p s hs, riskZ_eodpsuw_eq_dec ownerInfo ag' G' ε τ r p s hs]
    unfold riskZ_eodpsuw_Dec pastsE
    simp only [cellE_congr_own ag G h]
    exact lmax_congr _ fun h' _ => by
      rw [pmin_congr fun σ => cellLike_congr_own ag G ε h τ h' r p _,
        pmin_congr fun σ => cellLike_congr_own ag G ε h τ h' r p σ]

theorem rho_eodpsuw_congr_own (p : Path T) (s : Step p.subtree) :
    rho_eodpsuw ownerInfo ag G ε T p s = rho_eodpsuw ownerInfo ag' G' ε T p s :=
  pmax_congr fun τ => rmax_congr fun r => riskZ_eodpsuw_congr_own ag G ε h τ r p s

theorem Rb_eodpsuw_congr_own (p : Path T) : Rb_eodpsuw ownerInfo ag G ε T p = Rb_eodpsuw ownerInfo ag' G' ε T p := by
  unfold Rb_eodpsuw
  exact pmax_congr fun τ => rmax_congr fun r =>
    (pathSum_congr ag G (fun q s _ => riskZ_eodpsuw_congr_own ag G ε h τ r q s) p).trans
      (pathSum_congr_own ag G h _ p)

theorem Rf_eodpsuw_congr_own (p : Path T) : Rf_eodpsuw ownerInfo ag G ε T p = Rf_eodpsuw ownerInfo ag' G' ε T p :=
  lmax_congr _ fun s _ => rho_eodpsuw_congr_own ag G ε h p s

end own

end general

/-! ### The axiom table of eodpsuw: example axioms, (GSM), (NUR), structural axioms -/

open Examples in
theorem eodpsuw_NWT : (eodpsuw (ownerInfos ℚ)).NWT := Shoot.Rf_eodpsuw_v2
open Examples in
theorem eodpsuw_NUT : (eodpsuw (ownerInfos ℚ)).NUT := Shoot.Rf_eodpsuw_v1
open Examples in
theorem eodpsuw_UFR : (eodpsuw (ownerInfos ℚ)).UFR := Shoot.Rb_eodpsuw_v6
open Examples in
theorem eodpsuw_CFR : (eodpsuw (ownerInfos ℚ)).CFR := Shoot.Rb_eodpsuw_v4
open Examples in
theorem eodpsuw_NFT : (eodpsuw (ownerInfos ℚ)).NFT := Throw.Rf_eodpsuw_v1
open Examples in
theorem eodpsuw_NUD : (eodpsuw (ownerInfos ℚ)).NUD := Throw.Rf_eodpsuw_v2
open Examples in
theorem eodpsuw_MFR : (eodpsuw (ownerInfos ℚ)).MFR := Throw.Rb_eodpsuw_v6
open Examples in
theorem eodpsuw_Norm : (eodpsuw (ownerInfos ℚ)).Norm := ⟨MinProb.norm_Rf_eodpsuw, MinProb.norm_Rb_eodpsuw, MinProb.norm_Rb_eodpsuw'⟩

/-- eodpsuw fails (GSM), as variant 6 does (the hand-over tree) -/
theorem eodpsuw_not_GSM : ¬ (eodpsuw (ownerInfos ℚ)).GSM := by
  intro h
  have := (h Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T Examples.GSMfail.wf
    Examples.GSMfail.ε Examples.GSMfail.Gi Examples.GSMfail.Gij Examples.GSMfail.Gi_subset
    Examples.GSMfail.o1).1
  have h1 : (1 : ℚ) ≤ 0 := by
    simpa [eodpsuw, ownerInfos, Examples.GSMfail.Rb_eodpsuw_i, Examples.GSMfail.Rb_eodpsuw_ij] using this
  norm_num at h1

/-- eodpsuw fails (NUR), as variant 6 does (Climate) -/
theorem eodpsuw_not_NUR : ¬ (eodpsuw (ownerInfos ℚ)).NUR := by
  intro h
  obtain ⟨σ, hσ⟩ := h Examples.Climate.Sg Examples.Climate.ag Examples.Climate.T Examples.Climate.wf
    Examples.Climate.ε Examples.Climate.G
  exact climate_no_avoiding (fun q => Rb_eodpsuw ownerInfo Examples.Climate.ag Examples.Climate.G
    Examples.Climate.ε Examples.Climate.T q) Examples.Climate.Rb_eodpsuw_v10 Examples.Climate.Rb_eodpsuw_v11 σ hσ

theorem eodpsuw_FIU : (eodpsuw (ownerInfos K)).FIU := fun _ ag _ _ ε _ i _ _ _ hp hq _ =>
  Rf_eodpsuw_ownerInfo_congr ag {i} ε hp hq

theorem eodpsuw_BIL (IM : (InfoModels K)) : (eodpsuw IM).BIL := fun _ ag _ _ ε _ G _ _ _ _ hpq =>
  Rb_eodpsuw_eq_of_decPrefixes (IM _ _) ag G ε hpq

theorem eodpsuw_MBF (IM : (InfoModels K)) : (eodpsuw IM).MBF := fun _ ag _ _ ε _ G p hp =>
  Rf_eodpsuw_le_Rb_eodpsuw (IM _ _) ag G ε p hp

theorem eodpsuw_ownOnly : (eodpsuw (ownerInfos K)).OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' h p
  exact ⟨Rb_eodpsuw_congr_own ag G ε h p, Rf_eodpsuw_congr_own ag G ε h p⟩

theorem eodpsuw_Anon : (eodpsuw (ownerInfos K)).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  exact ⟨(Rb_eodpsuw_congr_own ag G ε (own_iff_image ag G f hf) p).symm,
    (Rf_eodpsuw_congr_own ag G ε (own_iff_image ag G f hf) p).symm⟩

theorem eodpsuw_IGC : (eodpsuw (ownerInfos K)).IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact ⟨(Rb_eodpsuw_congr_own ag G ε (own_iff_merge ag G hi hi') p).symm,
    (Rf_eodpsuw_congr_own ag G ε (own_iff_merge ag G hi hi') p).symm⟩

theorem eodpsuw_IGCminus : (eodpsuw (ownerInfos K)).IGCminus := (eodpsuw (ownerInfos K)).IGCminus_of_IGC eodpsuw_IGC

theorem eodpsuw_tame (IM : (InfoModels K)) : (eodpsuw IM).Tame where
  Rb_nonneg S ag _ ε _ G p := Rb_eodpsuw_nonneg (IM S _) ag G ε p
  Rf_nonneg S ag _ ε _ G p := Rf_eodpsuw_nonneg (IM S _) ag G ε p
  Rb_empty S ag _ ε _ p := Rb_eodpsuw_empty (IM S _) ag ε p
  Rf_empty S ag _ ε _ p := Rf_eodpsuw_empty (IM S _) ag ε p

/-- under complete information of the group, eodpsuw is variant 6 -/
theorem eodpsuw_eq_odrsuw_of_ci {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (hT : T.WF) (ε : Event O) [DecidablePred ε] (G : Group I)
    (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1) (p : Path T) :
    (eodpsuw (ownerInfos K)).Rb S ag T ε G p = (odrsuw (ownerInfos K)).Rb S ag T ε G p ∧
      (eodpsuw (ownerInfos K)).Rf S ag T ε G p = (odrsuw (ownerInfos K)).Rf S ag T ε G p :=
  ⟨Rb_eodpsuw_eq_Rb_odrsuw_of_ci ag G ε hT hci p, Rf_eodpsuw_eq_Rf_odrsuw_of_ci ag G ε hT hci p⟩

/-- (NSR): inherited from variant 6, whose hypothesis is complete information of the group -/
theorem eodpsuw_NSR : (eodpsuw (ownerInfos K)).NSR := by
  intro I O _ S ag T hT ε _ G hci σ hsafe q hq hf
  rw [(eodpsuw_eq_odrsuw_of_ci S ag T hT ε G hci q).1]
  exact odrsuw_NSR S ag T hT ε G hci σ hsafe q hq hf

theorem eodpsuw_DomZero : (eodpsuw (ownerInfos K)).DomZero := by
  intro I O _ S ag T hT ε _ G hci σ q hq hf hd
  rw [(eodpsuw_eq_odrsuw_of_ci S ag T hT ε G hci q).1]
  exact odrsuw_DomZero S ag T hT ε G hci σ q hq hf hd

theorem eodpsuw_NSRdom : (eodpsuw (ownerInfos K)).NSRdom := (eodpsuw (ownerInfos K)).NSR_NSRdom eodpsuw_NSR

/-! ### The atom closure eodpsuw.t -/

theorem eodpsuw_t_GSM : (eodpsuw_t K).GSM := RF.atomClosure_GSM _
theorem eodpsuw_t_IGCminus : (eodpsuw_t K).IGCminus := RF.atomClosure_IGCminus _ eodpsuw_ownOnly
theorem eodpsuw_t_Anon : (eodpsuw_t K).Anon := RF.atomClosure_Anon _ eodpsuw_ownOnly
theorem eodpsuw_t_ASM : (eodpsuw_t K).ASM := RF.atomClosure_ASM _ eodpsuw_ownOnly
theorem eodpsuw_t_NSRdom : (eodpsuw_t K).NSRdom := RF.atomClosure_NSRdom _ eodpsuw_DomZero

theorem eodpsuw_t_Norm : (eodpsuw_t ℚ).Norm := (RF.atomClosure_Norm_iff _ eodpsuw_ownOnly (eodpsuw_tame _)).2 eodpsuw_Norm
theorem eodpsuw_t_NWT : (eodpsuw_t ℚ).NWT := (RF.atomClosure_NWT_iff _ eodpsuw_ownOnly (eodpsuw_tame _)).2 eodpsuw_NWT
theorem eodpsuw_t_NUT : (eodpsuw_t ℚ).NUT := (RF.atomClosure_NUT_iff _ eodpsuw_ownOnly (eodpsuw_tame _)).2 eodpsuw_NUT
theorem eodpsuw_t_NFT : (eodpsuw_t ℚ).NFT := (RF.atomClosure_NFT_iff _ eodpsuw_ownOnly (eodpsuw_tame _)).2 eodpsuw_NFT
theorem eodpsuw_t_NUD : (eodpsuw_t ℚ).NUD := (RF.atomClosure_NUD_iff _ eodpsuw_ownOnly (eodpsuw_tame _)).2 eodpsuw_NUD
theorem eodpsuw_t_UFR : (eodpsuw_t ℚ).UFR := (RF.atomClosure_UFR_iff _ eodpsuw_ownOnly (eodpsuw_tame _)).2 eodpsuw_UFR
theorem eodpsuw_t_MFR : (eodpsuw_t ℚ).MFR := (RF.atomClosure_MFR_iff _ eodpsuw_ownOnly (eodpsuw_tame _)).2 eodpsuw_MFR
theorem eodpsuw_t_CFR : (eodpsuw_t ℚ).CFR := (RF.atomClosure_CFR_iff _ eodpsuw_ownOnly (eodpsuw_tame _)).2 eodpsuw_CFR

/-- eodpsuw lies below eodpsuw.t -/
theorem eodpsuw_le_eodpsuw_t {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (eodpsuw (ownerInfos K)).Rb S ag T ε G p ≤ (eodpsuw_t K).Rb S ag T ε G p ∧
      (eodpsuw (ownerInfos K)).Rf S ag T ε G p ≤ (eodpsuw_t K).Rf S ag T ε G p :=
  ⟨RF.le_atomClosure_Rb_self _ ag T ε eodpsuw_ownOnly p, RF.le_atomClosure_Rf_self _ ag T ε eodpsuw_ownOnly p⟩

/-! ### Scenario correspondences for the weighted class

The invariance proofs of variant 6 (`Results/ReachSim.lean`) relate the scenarios of the two
trees so that likelihoods agree at the reachable positions and reachable positions correspond.
For the weighted class the cells must correspond as well: a position reached under a full
profile `π` must be mapped to a position reached under `π`, every reached position of the old
tree must be hit, and the fibre of the map over a reached position `x` must carry the path
probability of `x` (`fiberMass`).  Then the chance-weighted sums over corresponding cells agree
(`ScenCorrE.cell_sum_eq`), and with them the weighted terms. -/

section fiber

/-- the positions with label `y` reached under `π` and `r`, without repetitions -/
def reachLab (π : Profile S) (y : S.Y) {t : GTree S O K} (r : Res t) : List (Path t) :=
  ((positionsWithLabel y t).filter fun x => Path.reachP π r x).dedup

theorem mem_reachLab {π : Profile S} {y : S.Y} {t : GTree S O K} {r : Res t} {x : Path t} :
    x ∈ reachLab π y r ↔ x.subtree.label? = some y ∧ Path.reachP π r x = true := by
  simp only [reachLab, List.mem_dedup, List.mem_filter, mem_positionsWithLabel]

theorem reachLab_nodup (π : Profile S) (y : S.Y) {t : GTree S O K} (r : Res t) :
    (reachLab π y r).Nodup :=
  List.nodup_dedup _

/-- the total path probability of the reached positions with label `y` of `t'` lying over `x` -/
def fiberMass {t t' : GTree S O K} (f : Path t' → Path t) (π : Profile S) (y : S.Y) (r' : Res t')
    (x : Path t) : K :=
  (((reachLab π y r').filter fun x' => decide (f x' = x)).map Path.prob).sum

/-- if `f` is injective on the reached positions with label `y` and preserves path
probabilities, the fibre over a hit position carries that position's probability -/
theorem fiberMass_of_inj {t t' : GTree S O K} (f : Path t' → Path t) (π : Profile S) (y : S.Y)
    (r' : Res t') (x : Path t)
    (hinj : ∀ x₁ ∈ reachLab π y r', ∀ x₂ ∈ reachLab π y r', f x₁ = f x₂ → x₁ = x₂)
    (hprob : ∀ x' ∈ reachLab π y r', (f x').prob = x'.prob)
    (hx : ∃ x' ∈ reachLab π y r', f x' = x) : fiberMass f π y r' x = x.prob := by
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  obtain ⟨a, ha⟩ := List.eq_singleton_of_nodup_of_subsingleton
    ((reachLab_nodup π y r').filter _)
    (fun x₁ h₁ x₂ h₂ => by
      obtain ⟨m₁, e₁⟩ := List.mem_filter.1 h₁
      obtain ⟨m₂, e₂⟩ := List.mem_filter.1 h₂
      have e₁' : f x₁ = f x₀ := of_decide_eq_true e₁
      have e₂' : f x₂ = f x₀ := of_decide_eq_true e₂
      exact hinj x₁ m₁ x₂ m₂ (e₁'.trans e₂'.symm))
    (List.ne_nil_of_mem (List.mem_filter.2 ⟨hx₀, decide_eq_true rfl⟩))
  have hm : a ∈ (reachLab π y r').filter fun x' => decide (f x' = f x₀) :=
    ha ▸ List.mem_singleton_self a
  obtain ⟨ma, ea⟩ := List.mem_filter.1 hm
  have ea' : f a = f x₀ := of_decide_eq_true ea
  unfold fiberMass
  rw [ha]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [← ea', hprob a ma]

/-- a sum over a list without repetitions, grouped by the fibres of a map into a second list
without repetitions -/
theorem sum_fiberwise_list {α β : Type} [DecidableEq α] [DecidableEq β] (g : α → K) (f : α → β)
    {L' : List α} {L : List β} (hL' : L'.Nodup) (hL : L.Nodup) (hmaps : ∀ a ∈ L', f a ∈ L) :
    (L'.map g).sum = (L.map fun b => ((L'.filter fun a => decide (f a = b)).map g).sum).sum := by
  rw [← List.sum_toFinset g hL', ← List.sum_toFinset _ hL,
    ← Finset.sum_fiberwise_of_maps_to (t := L.toFinset) (g := f)
      (fun a ha => List.mem_toFinset.2 (hmaps a (List.mem_toFinset.1 ha)))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← List.sum_toFinset g (hL'.filter _), List.toFinset_filter]
  simp only [decide_eq_true_eq]

/-- the fibre over the root, for a map sending the root to the root and nothing else -/
theorem fiberMass_here_of {t t' : GTree S O K} (F : Path t' → Path t) (π : Profile S) (y : S.Y)
    (r' : Res t') (hF : F .here = .here) (hcons : ∀ (s : Step t') (q : Path s.target), F (.cons s q) ≠ .here)
    (hy : t'.label? = some y) : fiberMass F π y r' .here = 1 := by
  unfold fiberMass
  have hperm : ((reachLab π y r').filter fun x' => decide (F x' = .here)).Perm [.here] := by
    refine (List.perm_ext_iff_of_nodup ((reachLab_nodup π y r').filter _)
      (List.nodup_singleton _)).2 fun x' => ?_
    rw [List.mem_filter, List.mem_singleton, mem_reachLab]
    constructor
    · rintro ⟨-, e⟩
      have e' : F x' = .here := of_decide_eq_true e
      cases x' with
      | here => rfl
      | cons s q => exact absurd e' (hcons s q)
    · rintro rfl
      exact ⟨⟨hy, rfl⟩, decide_eq_true hF⟩
  rw [(hperm.map Path.prob).sum_eq]
  simp [Path.prob]

/-- the fibre over a position below a decision step, for a map compatible with the step -/
theorem fiberMass_cons_dec {z : S.Y} {child child' : S.Act z → GTree S O K}
    (F : Path (.decision z child') → Path (.decision z child))
    (Fb : ∀ b, Path (child' b) → Path (child b)) (hF0 : F .here = .here)
    (hF : ∀ b (q : Path (child' b)), F (.cons (.dec b) q) = .cons (.dec b) (Fb b q)) (π : Profile S)
    (y : S.Y) (r' : Res (.decision z child')) (b : S.Act z) (x₀ : Path (child b))
    (hb : π z = b) :
    fiberMass F π y r' (.cons (.dec b) x₀) = fiberMass (Fb b) π y (r' b) x₀ := by
  unfold fiberMass
  have hperm : ((reachLab π y r').filter fun x' => decide (F x' = .cons (.dec b) x₀)).Perm
      (((reachLab π y (r' b)).filter fun q => decide (Fb b q = x₀)).map (Path.cons (.dec b))) := by
    refine (List.perm_ext_iff_of_nodup ((reachLab_nodup π y r').filter _)
      (((reachLab_nodup π y (r' b)).filter _).map fun q₁ q₂ e => eq_of_heq (Path.cons.inj e).2)).2
      fun x' => ?_
    rw [List.mem_filter, List.mem_map, mem_reachLab]
    constructor
    · rintro ⟨⟨hl, hr⟩, e⟩
      have e' : F x' = .cons (.dec b) x₀ := of_decide_eq_true e
      cases x' with
      | here => rw [hF0] at e'; cases e'
      | cons s q =>
        cases s with
        | dec b' =>
          obtain ⟨e1, e2⟩ := Path.cons.inj ((hF b' q).symm.trans e')
          cases e1
          simp only [Path.reachP, Bool.and_eq_true] at hr
          exact ⟨q, List.mem_filter.2 ⟨mem_reachLab.2 ⟨hl, hr.2⟩, decide_eq_true (eq_of_heq e2)⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hq, e⟩ := List.mem_filter.1 hq
      obtain ⟨hl, hr⟩ := mem_reachLab.1 hq
      have e' : Fb b q = x₀ := of_decide_eq_true e
      refine ⟨⟨hl, ?_⟩, ?_⟩
      · show (decide (π z = b) && Path.reachP π (r' b) q) = true
        simp [hb, hr]
      · exact decide_eq_true ((hF b q).trans (congrArg _ e'))
  rw [(hperm.map Path.prob).sum_eq]
  exact congrArg List.sum (List.map_map.trans (List.map_congr_left fun q _ => rfl))

/-- the fibre over a position below an ambiguity step -/
theorem fiberMass_cons_amb {ι : Ix} {child child' : ι.T → GTree S O K}
    (F : Path (.ambiguity ι child') → Path (.ambiguity ι child))
    (Fj : ∀ j, Path (child' j) → Path (child j)) (hF0 : F .here = .here)
    (hF : ∀ j (q : Path (child' j)), F (.cons (.amb j) q) = .cons (.amb j) (Fj j q)) (π : Profile S)
    (y : S.Y) (r' : Res (.ambiguity ι child')) (j : ι.T) (x₀ : Path (child j)) (hi : r'.1 = j) :
    fiberMass F π y r' (.cons (.amb j) x₀) = fiberMass (Fj j) π y (r'.2 j) x₀ := by
  have hre : ∀ (j' : ι.T) (q : Path (child' j')),
      Path.reachP π r' (.cons (.amb j') q) = (decide (r'.1 = j') && Path.reachP π (r'.2 j') q) := by
    obtain ⟨i, r'⟩ := r'
    intro j' q
    rfl
  unfold fiberMass
  have hperm : ((reachLab π y r').filter fun x' => decide (F x' = .cons (.amb j) x₀)).Perm
      (((reachLab π y (r'.2 j)).filter fun q => decide (Fj j q = x₀)).map (Path.cons (.amb j))) := by
    refine (List.perm_ext_iff_of_nodup ((reachLab_nodup π y r').filter _)
      (((reachLab_nodup π y (r'.2 j)).filter _).map fun q₁ q₂ e => eq_of_heq (Path.cons.inj e).2)).2
      fun x' => ?_
    rw [List.mem_filter, List.mem_map, mem_reachLab]
    constructor
    · rintro ⟨⟨hl, hr⟩, e⟩
      have e' : F x' = .cons (.amb j) x₀ := of_decide_eq_true e
      cases x' with
      | here => rw [hF0] at e'; cases e'
      | cons s q =>
        cases s with
        | amb j' =>
          obtain ⟨e1, e2⟩ := Path.cons.inj ((hF j' q).symm.trans e')
          cases e1
          have hr2 := (Bool.and_eq_true _ _).mp ((hre j q).symm.trans hr)
          exact ⟨q, List.mem_filter.2 ⟨mem_reachLab.2 ⟨hl, hr2.2⟩, decide_eq_true (eq_of_heq e2)⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hq, e⟩ := List.mem_filter.1 hq
      obtain ⟨hl, hr⟩ := mem_reachLab.1 hq
      have e' : Fj j q = x₀ := of_decide_eq_true e
      refine ⟨⟨hl, ?_⟩, ?_⟩
      · rw [hre]
        simp [hi, hr]
      · exact decide_eq_true ((hF j q).trans (congrArg _ e'))
  rw [(hperm.map Path.prob).sum_eq]
  exact congrArg List.sum (List.map_map.trans (List.map_congr_left fun q _ => rfl))

/-- the fibre over a position below a chance step picks up the step's probability -/
theorem fiberMass_cons_chn {ι : Ix} {p : ι.T → K} {child child' : ι.T → GTree S O K}
    (F : Path (.chance ι p child') → Path (.chance ι p child))
    (Fj : ∀ j, Path (child' j) → Path (child j)) (hF0 : F .here = .here)
    (hF : ∀ j (q : Path (child' j)), F (.cons (.chn j) q) = .cons (.chn j) (Fj j q)) (π : Profile S)
    (y : S.Y) (r' : Res (.chance ι p child')) (j : ι.T) (x₀ : Path (child j)) (hj : 0 < p j) :
    fiberMass F π y r' (.cons (.chn j) x₀) = p j * fiberMass (Fj j) π y (r' j) x₀ := by
  unfold fiberMass
  have hperm : ((reachLab π y r').filter fun x' => decide (F x' = .cons (.chn j) x₀)).Perm
      (((reachLab π y (r' j)).filter fun q => decide (Fj j q = x₀)).map (Path.cons (.chn j))) := by
    refine (List.perm_ext_iff_of_nodup ((reachLab_nodup π y r').filter _)
      (((reachLab_nodup π y (r' j)).filter _).map fun q₁ q₂ e => eq_of_heq (Path.cons.inj e).2)).2
      fun x' => ?_
    rw [List.mem_filter, List.mem_map, mem_reachLab]
    constructor
    · rintro ⟨⟨hl, hr⟩, e⟩
      have e' : F x' = .cons (.chn j) x₀ := of_decide_eq_true e
      cases x' with
      | here => rw [hF0] at e'; cases e'
      | cons s q =>
        cases s with
        | chn j' =>
          obtain ⟨e1, e2⟩ := Path.cons.inj ((hF j' q).symm.trans e')
          cases e1
          simp only [Path.reachP, Bool.and_eq_true] at hr
          exact ⟨q, List.mem_filter.2 ⟨mem_reachLab.2 ⟨hl, hr.2⟩, decide_eq_true (eq_of_heq e2)⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hq, e⟩ := List.mem_filter.1 hq
      obtain ⟨hl, hr⟩ := mem_reachLab.1 hq
      have e' : Fj j q = x₀ := of_decide_eq_true e
      refine ⟨⟨hl, ?_⟩, ?_⟩
      · show (decide (0 < p j) && Path.reachP π (r' j) q) = true
        simp [hj, hr]
      · exact decide_eq_true ((hF j q).trans (congrArg _ e'))
  rw [(hperm.map Path.prob).sum_eq, ← List.sum_map_mul_left]
  exact congrArg List.sum (List.map_map.trans (List.map_congr_left fun q _ => rfl))

end fiber

section wcorr
variable [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {T T' : GTree S O K} (f : Path T' → Path T) (P : S.Y → Prop)

/-- the scenarios `(τ, r')` of the new tree and `(τ, r)` of the old tree correspond along `f`
for the weighted class: the likelihoods agree at the reachable positions of the new tree and
their images, positions reached under any full profile are mapped to such positions, every
position of the old tree reached under a full profile and carrying a label with `P` is hit,
and the fibres over such positions carry their path probability -/
structure ScenCorrE (τ : Profile S) (r : Res T) (r' : Res T') : Prop where
  pos : ∀ (σ : Profile S) (q' : Path T'), Path.reachable ag G τ r' q' = true →
    likeAt ag G ε σ τ T' r' q' = likeAt ag G ε σ τ T r (f q')
  reachP : ∀ (π : Profile S) (q' : Path T'), Path.reachP π r' q' = true →
    Path.reachP π r (f q') = true
  surjP : ∀ (π : Profile S) (q : Path T) (y : S.Y), P y → q.subtree.label? = some y →
    Path.reachP π r q = true →
    ∃ q' : Path T', f q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true
  fiber : ∀ (π : Profile S) (y : S.Y) (x : Path T), P y → x.subtree.label? = some y →
    Path.reachP π r x = true → fiberMass f π y r' x = x.prob

variable {ag G ε f P}

/-- under the paper's information model, the cell of a position with label `y` consists of the
reached positions with label `y` -/
theorem cellE_perm_reachLab {q : Path T} {y : S.Y} (hq : q.subtree.label? = some y)
    (τ h : Profile S) (r : Res T) :
    (cellE ownerInfo ag G T τ h r q).Perm (reachLab (combine ag G h τ) y r) :=
  (List.perm_ext_iff_of_nodup (cellE_nodup ownerInfo ag G τ h r q) (reachLab_nodup _ y r)).2
    fun x => by rw [mem_cellE, mem_reachLab, ownerInfo_mem_cls ag G hq]

variable {M M' : S.Y → Prop} (hs : SimSpecIM ag G ε f M M') (hP : ∀ y, Occ y T' → P y)
include hs hP

/-- the chance-weighted sums over corresponding cells agree -/
theorem ScenCorrE.cell_sum_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) (g : Path T → K) :
    ((cellE ownerInfo ag G T' τ h r' q').map fun x' => x'.prob * g (f x')).sum =
      ((cellE ownerInfo ag G T τ h r (f q')).map fun x => x.prob * g x).sum := by
  have hPy : P y := hP y ⟨q', hq'⟩
  set π := combine ag G h τ
  rw [((cellE_perm_reachLab hq' τ h r').map _).sum_eq,
    ((cellE_perm_reachLab (hs.lab q' y hq') τ h r).map _).sum_eq]
  rw [sum_fiberwise_list _ f (reachLab_nodup π y r') (reachLab_nodup π y r) fun x' hx' => by
    obtain ⟨h1, h2⟩ := mem_reachLab.1 hx'
    exact mem_reachLab.2 ⟨hs.lab x' y h1, hc.reachP π x' h2⟩]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  obtain ⟨h1, h2⟩ := mem_reachLab.1 hx
  have e : ((reachLab π y r').filter fun x' => decide (f x' = x)).map (fun x' => x'.prob * g (f x')) =
      ((reachLab π y r').filter fun x' => decide (f x' = x)).map fun x' => x'.prob * g x :=
    List.map_congr_left fun x' hx' => by
      have e' : f x' = x := of_decide_eq_true (List.mem_filter.1 hx').2
      rw [e']
  rw [e, List.sum_map_mul_right]
  exact congrArg (· * g x) (hc.fiber π y x hPy h1 h2)

theorem ScenCorrE.cellE_eq_nil_iff {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) : cellE ownerInfo ag G T' τ h r' q' = [] ↔ cellE ownerInfo ag G T τ h r (f q') = [] := by
  rw [List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro H x hx
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx
    have hl := (ownerInfo_mem_cls ag G (hs.lab q' y hq') x).1 h1
    obtain ⟨x', -, hl', hr'⟩ := hc.surjP _ x y (hP y ⟨q', hq'⟩) hl h2
    exact H x' ((mem_cellE ownerInfo ag G).2 ⟨(ownerInfo_mem_cls ag G hq' x').2 hl', hr'⟩)
  · intro H x' hx'
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx'
    have hl := (ownerInfo_mem_cls ag G hq' x').1 h1
    exact H (f x') ((mem_cellE ownerInfo ag G).2
      ⟨(ownerInfo_mem_cls ag G (hs.lab q' y hq') _).2 (hs.lab x' y hl), hc.reachP _ x' h2⟩)

theorem ScenCorrE.cellLike_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) (σ : Profile S) :
    cellLike ownerInfo ag G ε T' τ h r' q' σ = cellLike ownerInfo ag G ε T τ h r (f q') σ := by
  unfold cellLike cellMass
  have e1 : ((cellE ownerInfo ag G T' τ h r' q').map fun x' => x'.prob * likeAt ag G ε σ τ T' r' x').sum =
      ((cellE ownerInfo ag G T' τ h r' q').map fun x' => x'.prob * likeAt ag G ε σ τ T r (f x')).sum :=
    congrArg List.sum (List.map_congr_left fun x' hx' => by
      rw [hc.pos σ x' (Path.reachable_of_reachP ag G τ h r' x' ((mem_cellE ownerInfo ag G).1 hx').2)])
  have e3 := hc.cell_sum_eq hs hP q' hq' h (fun _ => 1)
  simp only [mul_one] at e3
  rw [e1, hc.cell_sum_eq hs hP q' hq' h, e3]

theorem ScenCorrE.pastsE_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y) :
    pastsE ownerInfo ag G T' τ r' q' = pastsE ownerInfo ag G T τ r (f q') := by
  unfold pastsE
  refine List.filter_congr fun h _ => ?_
  congr 1
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, hc.cellE_eq_nil_iff hs hP q' hq' h]

/-- the weighted terms of corresponding decision positions agree in corresponding scenarios -/
theorem ScenCorrE.riskZ_eodpsuw_Dec_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z) (y : S.Y) (a : S.Act y) :
    riskZ_eodpsuw_Dec ownerInfo ag G ε T' τ r' q' y a = riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (f q') y a := by
  unfold riskZ_eodpsuw_Dec
  rw [hc.pastsE_eq hs hP q' hq']
  exact lmax_congr _ fun h _ => by
    rw [pmin_congr fun σ => hc.cellLike_eq hs hP q' hq' h _,
      pmin_congr fun σ => hc.cellLike_eq hs hP q' hq' h σ]

/-- the path sums of the weighted terms agree in corresponding scenarios -/
theorem ScenCorrE.pathSum_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrE ag G ε f P τ r r') (q' : Path T') :
    pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') q' =
      pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) (f q') := by
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_eodpsuw_eq_zero_of_single ownerInfo ag G ε τ r q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  rw [riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ r _ s hs1, riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ r' q' s' hs2]
  exact (hc.riskZ_eodpsuw_Dec_eq hs hP q' hy y a).symm

variable (H1 : ∀ (τ : Profile S) (r' : Res T'), ∃ r : Res T, ScenCorrE ag G ε f P τ r r')
  (H2 : ∀ (τ : Profile S) (r : Res T), ∃ r' : Res T', ScenCorrE ag G ε f P τ r r')
include H1 H2

/-- backward responsibility of eodpsuw is invariant if every scenario of either tree has a
corresponding scenario of the other -/
theorem Rb_eodpsuw_eq_of_corr (q' : Path T') :
    Rb_eodpsuw ownerInfo ag G ε T' q' = Rb_eodpsuw ownerInfo ag G ε T (f q') := by
  unfold Rb_eodpsuw
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.pathSum_eq hs hP q']
    exact le_pmax_rmax (fun τ r => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) (f q')) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.pathSum_eq hs hP q']
    exact le_pmax_rmax (fun τ r' => pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') q') τ r'

theorem rho_eodpsuw_Dec_eq_of_corr (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) (y : S.Y)
    (a : S.Act y) :
    rho_eodpsuw_Dec ownerInfo ag G ε q' y a = rho_eodpsuw_Dec ownerInfo ag G ε (f q') y a := by
  unfold rho_eodpsuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.riskZ_eodpsuw_Dec_eq hs hP q' hq' y a]
    exact le_pmax_rmax (fun τ r => riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (f q') y a) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.riskZ_eodpsuw_Dec_eq hs hP q' hq' y a]
    exact le_pmax_rmax (fun τ r' => riskZ_eodpsuw_Dec ownerInfo ag G ε T' τ r' q' y a) τ r'

/-- forward responsibility of eodpsuw is invariant under the same conditions -/
theorem Rf_eodpsuw_eq_of_corr (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodpsuw ownerInfo ag G ε T' q' = Rf_eodpsuw ownerInfo ag G ε T (f q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_eodpsuw_eq_lmax ownerInfo ag G ε q' hz, Rf_eodpsuw_eq_lmax ownerInfo ag G ε (f q') (hs.lab q' z hz)]
  exact lmax_congr _ fun a _ => rho_eodpsuw_Dec_eq_of_corr hs hP H1 H2 q' hz z a

end wcorr

/-! ### Local data for the weighted class, lifted along derivations -/

section wspec
variable [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {L : GTree S O K → GTree S O K → Type}
variable (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)
variable (Good : ∀ {t t' : GTree S O K}, L t t' → Prop) (P : S.Y → Prop)

/-- the local data of a scenario correspondence for the weighted class: the data of
`ReachSpec` with reachability under full profiles in place of reachability under the scenario,
plus the fibre condition -/
structure ReachSpecE (Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop) : Prop where
  ex : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ r' : Res t', ∃ r, Rel l r r'
  ex' : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ r : Res t, ∃ r', Rel l r r'
  root : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ σ τ : Profile S, like ag G ε σ τ t' r' = like ag G ε σ τ t r
  pos : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (σ τ : Profile S) (q' : Path t'), Path.reachable ag G τ r' q' = true →
    likeAt ag G ε σ τ t' r' q' = likeAt ag G ε σ τ t r (bk l q')
  reachP : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (π : Profile S) (q' : Path t'), Path.reachP π r' q' = true →
    Path.reachP π r (bk l q') = true
  surjP : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (π : Profile S) (q : Path t) (y : S.Y), P y → q.subtree.label? = some y →
    Path.reachP π r q = true →
    ∃ q' : Path t', bk l q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true
  fiber : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (π : Profile S) (y : S.Y) (x : Path t), P y → x.subtree.label? = some y →
    Path.reachP π r x = true → fiberMass (bk l) π y r' x = x.prob

variable {ag G ε bk Good P} {Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop}

namespace ReachSpecE

variable (hR : ReachSpecE ag G ε bk Good P Rel)
include hR

/-- the one-sided reachability data of `ReachSpecLe` are not needed; the two lemmas of that
structure that the weighted class uses are reproved here -/
theorem relRes_ex : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ r' : Res T', ∃ r : Res T, Ctx.RelRes Rel h r r'
  | _, _, .outcome _, _, _, _ => ⟨(), trivial⟩
  | _, _, .here l, hwf, hg, r' => hR.ex l hwf (hg _ List.mem_cons_self) r'
  | _, _, .decision _ hc, hwf, hg, r' =>
      have ih := fun a => relRes_ex (hc a) (hwf.decision a)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hx⟩)) (r' a)
      ⟨fun a => Classical.choose (ih a), fun a => Classical.choose_spec (ih a)⟩
  | _, _, .ambiguity _ hc, hwf, hg, (i, r') =>
      have ih := fun j => relRes_ex (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r' j)
      ⟨(i, fun j => Classical.choose (ih j)), rfl, fun j => Classical.choose_spec (ih j)⟩
  | _, _, .chance _ _ hc, hwf, hg, r' =>
      have ih := fun j => relRes_ex (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r' j)
      ⟨fun j => Classical.choose (ih j), fun j => Classical.choose_spec (ih j)⟩

theorem relRes_ex' : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ r : Res T, ∃ r' : Res T', Ctx.RelRes Rel h r r'
  | _, _, .outcome _, _, _, _ => ⟨(), trivial⟩
  | _, _, .here l, hwf, hg, r => hR.ex' l hwf (hg _ List.mem_cons_self) r
  | _, _, .decision _ hc, hwf, hg, r =>
      have ih := fun a => relRes_ex' (hc a) (hwf.decision a)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hx⟩)) (r a)
      ⟨fun a => Classical.choose (ih a), fun a => Classical.choose_spec (ih a)⟩
  | _, _, .ambiguity _ hc, hwf, hg, (i, r) =>
      have ih := fun j => relRes_ex' (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j)
      ⟨(i, fun j => Classical.choose (ih j)), rfl, fun j => Classical.choose_spec (ih j)⟩
  | _, _, .chance _ _ hc, hwf, hg, r =>
      have ih := fun j => relRes_ex' (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j)
      ⟨fun j => Classical.choose (ih j), fun j => Classical.choose_spec (ih j)⟩

theorem like_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ σ τ : Profile S, like ag G ε σ τ T' r' = like ag G ε σ τ T r
  | _, _, .outcome _, _, _, _, _, _, _, _ => rfl
  | _, _, .here l, hwf, hg, r, r', hrel, σ, τ => hR.root l hwf (hg _ List.mem_cons_self) hrel σ τ
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ => by
      show like ag G ε σ τ (.decision y _) r' = like ag G ε σ τ (.decision y _) r
      simp only [like]
      exact like_rel (hc _) (hwf.decision _)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨_, Ix.mem_elems _ _, hx⟩)) (r _) (r' _) (hrel _) σ τ
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ => by
      obtain ⟨rfl, hrel⟩ := hrel
      exact like_rel (hc i) (hwf.ambiguity i)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)) (r i) (r' i) (hrel i) σ τ
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ => by
      show like ag G ε σ τ (.chance κ p _) r' = like ag G ε σ τ (.chance κ p _) r
      simp only [like]
      congr 1
      exact List.map_congr_left fun j _ =>
        congrArg (p j * ·) (like_rel (hc j) (hwf.chance.2.2 j)
          (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j) σ τ)

theorem likeAt_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (σ τ : Profile S) (q' : Path T'),
      Path.reachable ag G τ r' q' = true →
      likeAt ag G ε σ τ T' r' q' = likeAt ag G ε σ τ T r (h.back bk q')
  | _, _, .outcome _, _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .here l, hwf, hg, r, r', hrel, σ, τ, q', hq' =>
      hR.pos l hwf (hg _ List.mem_cons_self) hrel σ τ q' hq'
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ, .here, _ =>
      (likeAt_here ag G ε σ τ _ r').trans
        ((hR.like_rel (.decision y hc) hwf hg r r' hrel σ τ).trans
          (likeAt_here ag G ε σ τ _ r).symm)
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ, .cons (.dec b) q', hq' => by
      simp only [Path.reachable, Bool.and_eq_true] at hq'
      exact likeAt_rel (hc b) (hwf.decision b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
        σ τ q' hq'.2
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ, .here, _ =>
      (likeAt_here ag G ε σ τ (.ambiguity κ _) (i', r')).trans
        ((hR.like_rel (.ambiguity κ hc) hwf hg (i, r) (i', r') hrel σ τ).trans
          (likeAt_here ag G ε σ τ (.ambiguity κ _) (i, r)).symm)
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ, .cons (.amb j) q', hq' => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachable, Bool.and_eq_true] at hq'
      exact likeAt_rel (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        σ τ q' hq'.2
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ, .here, _ =>
      (likeAt_here ag G ε σ τ _ r').trans
        ((hR.like_rel (.chance κ p hc) hwf hg r r' hrel σ τ).trans
          (likeAt_here ag G ε σ τ _ r).symm)
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ, .cons (.chn j) q', hq' => by
      simp only [Path.reachable, Bool.and_eq_true] at hq'
      exact likeAt_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        σ τ q' hq'.2

/-- positions reached under a full profile are mapped to such positions -/
theorem reachP_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (π : Profile S) (q' : Path T'),
      Path.reachP π r' q' = true → Path.reachP π r (h.back bk q') = true
  | _, _, .outcome _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .here l, hwf, hg, r, r', hrel, π, q', hq' =>
      hR.reachP l hwf (hg _ List.mem_cons_self) hrel π q' hq'
  | _, _, .decision _ _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .decision y hc, hwf, hg, r, r', hrel, π, .cons (.dec b) q', hq' => by
      simp only [Path.reachP, Bool.and_eq_true] at hq'
      have ih := reachP_rel (hc b) (hwf.decision b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
        π q' hq'.2
      exact (Bool.and_eq_true _ _).mpr ⟨hq'.1, ih⟩
  | _, _, .ambiguity _ _, _, _, (_, _), (_, _), _, _, .here, _ => rfl
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, π, .cons (.amb j) q', hq' => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachP, Bool.and_eq_true] at hq'
      show (decide (i = j) && Path.reachP π (r j) ((hc j).back bk q')) = true
      simp only [Bool.and_eq_true]
      exact ⟨hq'.1, reachP_rel (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π q' hq'.2⟩
  | _, _, .chance _ _ _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, π, .cons (.chn j) q', hq' => by
      simp only [Path.reachP, Bool.and_eq_true] at hq'
      show (decide (0 < p j) && Path.reachP π (r j) ((hc j).back bk q')) = true
      simp only [Bool.and_eq_true]
      exact ⟨hq'.1, reachP_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π q' hq'.2⟩

/-- every position of the old tree reached under a full profile and carrying a label with `P`
is the image of such a position of the new tree -/
theorem surjP_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (π : Profile S) (q : Path T) (y : S.Y), P y →
      q.subtree.label? = some y → Path.reachP π r q = true →
      ∃ q' : Path T', h.back bk q' = q ∧ q'.subtree.label? = some y ∧
        Path.reachP π r' q' = true
  | _, _, .outcome _, _, _, _, _, _, _, .here, _, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .here l, hwf, hg, r, r', hrel, π, q, y, hP, hy, hq =>
      hR.surjP l hwf (hg _ List.mem_cons_self) hrel π q y hP hy hq
  | _, _, .decision _ _, _, _, _, _, _, _, .here, _, _, hy, _ => ⟨.here, rfl, hy, rfl⟩
  | _, _, .decision y₀ hc, hwf, hg, r, r', hrel, π, .cons (.dec b) q, y, hP, hy, hq => by
      simp only [Path.reachP, Bool.and_eq_true] at hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := surjP_rel (hc b) (hwf.decision b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
        π q y hP hy hq.2
      refine ⟨.cons (.dec b) q', congrArg _ hq'b, hq'y, ?_⟩
      exact (Bool.and_eq_true _ _).mpr ⟨hq.1, hq'r⟩
  | _, _, .ambiguity _ _, _, _, (_, _), (_, _), _, _, .here, _, _, hy, _ => by
      simp [GTree.label?] at hy
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, π, .cons (.amb j) q, y, hP, hy, hq => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachP, Bool.and_eq_true] at hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := surjP_rel (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π q y hP hy hq.2
      refine ⟨.cons (.amb j) q', congrArg _ hq'b, hq'y, ?_⟩
      show (decide (i = j) && Path.reachP π (r' j) q') = true
      simp only [Bool.and_eq_true]
      exact ⟨hq.1, hq'r⟩
  | _, _, .chance _ _ _, _, _, _, _, _, _, .here, _, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, π, .cons (.chn j) q, y, hP, hy, hq => by
      simp only [Path.reachP, Bool.and_eq_true] at hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := surjP_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π q y hP hy hq.2
      refine ⟨.cons (.chn j) q', congrArg _ hq'b, hq'y, ?_⟩
      show (decide (0 < p j) && Path.reachP π (r' j) q') = true
      simp only [Bool.and_eq_true]
      exact ⟨hq.1, hq'r⟩

/-- the fibres over reached positions carry their path probability -/
theorem fiber_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (π : Profile S) (y : S.Y) (x : Path T), P y →
      x.subtree.label? = some y → Path.reachP π r x = true →
      fiberMass (h.back bk) π y r' x = x.prob
  | _, _, .outcome _, _, _, _, _, _, _, _, .here, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .here l, hwf, hg, r, r', hrel, π, y, x, hP, hy, hx =>
      hR.fiber l hwf (hg _ List.mem_cons_self) hrel π y x hP hy hx
  | _, _, .decision z hc, _, _, _, _, _, π, y, .here, _, hy, _ => by
      have hz : z = y := Option.some.inj hy
      subst hz
      exact fiberMass_here_of _ π z _ rfl (fun s q e => by cases s; cases e) rfl
  | _, _, .decision z hc, hwf, hg, r, r', hrel, π, y, .cons (.dec b) x₀, hP, hy, hx => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact (fiberMass_cons_dec ((Ctx.decision z hc).back bk) (fun b q => (hc b).back bk q) rfl
        (fun _ _ => rfl) π y r' b x₀ hx.1).trans (fiber_rel (hc b) (hwf.decision b)
          (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
          π y x₀ hP hy hx.2)
  | _, _, .ambiguity _ _, _, _, (_, _), (_, _), _, _, _, .here, _, hy, _ => by
      simp [GTree.label?] at hy
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, π, y, .cons (.amb j) x₀, hP, hy, hx => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact (fiberMass_cons_amb ((Ctx.ambiguity κ hc).back bk) (fun j q => (hc j).back bk q) rfl
        (fun _ _ => rfl) π y (i, r') j x₀ hx.1).trans (fiber_rel (hc j) (hwf.ambiguity j)
          (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
          π y x₀ hP hy hx.2)
  | _, _, .chance _ _ _, _, _, _, _, _, _, _, .here, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, π, y, .cons (.chn j) x₀, hP, hy, hx => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact (fiberMass_cons_chn ((Ctx.chance κ p hc).back bk) (fun j q => (hc j).back bk q) rfl
        (fun _ _ => rfl) π y r' j x₀ hx.1).trans (congrArg (p j * ·) (fiber_rel (hc j)
          (hwf.chance.2.2 j) (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩))
          (r j) (r' j) (hrel j) π y x₀ hP hy hx.2))

/-- related scenarios correspond for the weighted class -/
theorem scenCorrE {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T') (hwf : T.WF)
    (hg : ∀ x ∈ h.locals, Good x.2.2) {r : Res T} {r' : Res T'}
    (hrel : Ctx.RelRes Rel h r r') (τ : Profile S) :
    ScenCorrE ag G ε (h.back bk) P τ r r' where
  pos σ q' hq' := hR.likeAt_rel h hwf hg r r' hrel σ τ q' hq'
  reachP π q' hq' := hR.reachP_rel h hwf hg r r' hrel π q' hq'
  surjP π q y hP hy hq := hR.surjP_rel h hwf hg r r' hrel π q y hP hy hq
  fiber π y x hP hy hx := hR.fiber_rel h hwf hg r r' hrel π y x hP hy hx

variable {T T' : GTree S O K} {M M' : S.Y → Prop} (h : Ctx (SigHom.id S) L T T') (hwf : T.WF)
  (hg : ∀ x ∈ h.locals, Good x.2.2) (hs : SimSpecIM ag G ε (h.back bk) M M')
  (hP : ∀ y, Occ y T' → P y)
include hwf hg hs hP

theorem Rb_eodpsuw_eq (q' : Path T') :
    Rb_eodpsuw ownerInfo ag G ε T' q' = Rb_eodpsuw ownerInfo ag G ε T (h.back bk q') :=
  Rb_eodpsuw_eq_of_corr hs hP
    (fun τ r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨r, hR.scenCorrE h hwf hg hrel τ⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorrE h hwf hg hrel τ⟩) q'

theorem Rf_eodpsuw_eq (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodpsuw ownerInfo ag G ε T' q' = Rf_eodpsuw ownerInfo ag G ε T (h.back bk q') :=
  Rf_eodpsuw_eq_of_corr hs hP
    (fun τ r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨r, hR.scenCorrE h hwf hg hrel τ⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorrE h hwf hg hrel τ⟩) q' hd

end ReachSpecE

end wspec

/-! ### The local rewrites: (IAT), (IST), (IZP′), (ICPs), (INA), (INP) for eodpsuw -/

/-! #### (IAT), decision case -/

section iatdec
variable [DecidableEq I] {ι κ : Ix} (ag' : (S.addLabel (Ix.opt ι)).Y → I) (G : Group I)
  (ε : Event O) [DecidablePred ε]

theorem IATdec.reachP_local : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K} (l : IATdec ι κ t t')
    {r : Res t} {r' : Res t'}, IATdec.Rel l r r' → ∀ (π : Profile _) (q' : Path t'),
    Path.reachP π r' q' = true → Path.reachP π r (IATdec.bk l q') = true := by
  intro t t' l r r' hrel π q' hq'
  cases l with
  | pull inner other =>
    obtain ⟨k, r'⟩ := r'
    obtain ⟨h1, h2⟩ := hrel
    cases q' with
    | here => rfl
    | cons s q₂ =>
      cases s with
      | amb k' =>
        simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hq'
        obtain ⟨rfl, hq'⟩ := hq'
        cases q₂ with
        | here => rfl
        | cons s q₃ =>
          cases s with
          | dec a =>
            obtain ⟨ha, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            refine (Bool.and_eq_true _ _).mpr ⟨ha, ?_⟩
            cases a with
            | none =>
              show Path.reachP π (r (none : Option ι.T)) (.cons (.amb k) q₃) = true
              rw [h1]
              exact (Bool.and_eq_true _ _).mpr ⟨by simp, hq'⟩
            | some i =>
              show Path.reachP π (r (some i)) q₃ = true
              rw [h2 i]
              exact hq'

theorem IATdec.surjP_local : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K} (l : IATdec ι κ t t')
    {r : Res t} {r' : Res t'}, IATdec.Rel l r r' → ∀ (π : Profile _) (q : Path t) (y : _),
    q.subtree.label? = some y → Path.reachP π r q = true →
    ∃ q' : Path t', IATdec.bk l q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true := by
  intro t t' l r r' hrel π q y hy hq
  cases l with
  | pull inner other =>
    obtain ⟨k, r'⟩ := r'
    obtain ⟨h1, h2⟩ := hrel
    cases q with
    | here => exact ⟨.cons (.amb k) .here, rfl, hy, by simp [Path.reachP]⟩
    | cons s q₁ =>
      cases s with
      | dec a =>
        simp only [Path.reachP, Bool.and_eq_true] at hq
        cases a with
        | none =>
          cases q₁ with
          | here => exact (Option.some_ne_none y hy.symm).elim
          | cons s q₂ =>
            cases s with
            | amb k₂ =>
              have h3 := hq.2
              rw [h1] at h3
              obtain ⟨hk, h3⟩ := (Bool.and_eq_true _ _).mp h3
              obtain rfl := of_decide_eq_true hk
              exact ⟨.cons (.amb k) (Path.cons (t := (.decision none fun a => Option.elim a (inner k) other : GTree (S.addLabel (.opt ι)) O K)) (.dec none) q₂), rfl, hy,
                (Bool.and_eq_true _ _).mpr ⟨by simp, (Bool.and_eq_true _ _).mpr ⟨hq.1, h3⟩⟩⟩
        | some i =>
          have h3 := hq.2
          rw [h2 i] at h3
          exact ⟨.cons (.amb k) (Path.cons (t := (.decision none fun a => Option.elim a (inner k) other : GTree (S.addLabel (.opt ι)) O K)) (.dec (some i)) q₁), rfl, hy,
            (Bool.and_eq_true _ _).mpr ⟨by simp, (Bool.and_eq_true _ _).mpr ⟨hq.1, h3⟩⟩⟩

theorem IATdec.bk_prob : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K} (l : IATdec ι κ t t') (q' : Path t'),
    (IATdec.bk l q').prob = q'.prob := by
  intro t t' l q'
  cases l with
  | pull inner other =>
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb k =>
        cases q with
        | here => rfl
        | cons s q =>
          cases s with
          | dec a => cases a <;> rfl

/-- the back map of the decision case of (IAT) is injective on the positions reached under
a resolution (which all lie in one copy) -/
theorem IATdec.bk_inj {inner : κ.T → GTree (S.addLabel (.opt ι)) O K}
    {other : ι.T → GTree (S.addLabel (.opt ι)) O K} (k : κ.T)
    (r₂ : (k : κ.T) → Res ((.decision none fun a => Option.elim a (inner k) other :
      GTree (S.addLabel (.opt ι)) O K))) (π : Profile _) (y : (S.addLabel (.opt ι)).Y) :
    ∀ x₁ ∈ reachLab π y (t := .ambiguity κ fun k => .decision none fun a => Option.elim a (inner k) other)
      (k, r₂), ∀ x₂ ∈ reachLab π y (t := .ambiguity κ fun k => .decision none fun a =>
        Option.elim a (inner k) other) (k, r₂),
      IATdec.bk (.pull inner other) x₁ = IATdec.bk (.pull inner other) x₂ → x₁ = x₂ := by
  intro x₁ h₁ x₂ h₂ e
  obtain ⟨hl₁, hr₁⟩ := mem_reachLab.1 h₁
  obtain ⟨hl₂, hr₂⟩ := mem_reachLab.1 h₂
  cases x₁ with
  | here => simp [GTree.label?] at hl₁
  | cons s₁ q₁ =>
    cases s₁ with
    | amb k₁ =>
      obtain ⟨hk₁, hr₁⟩ := (Bool.and_eq_true _ _).mp hr₁
      obtain rfl : k = k₁ := of_decide_eq_true hk₁
      cases x₂ with
      | here => simp [GTree.label?] at hl₂
      | cons s₂ q₂ =>
        cases s₂ with
        | amb k₂ =>
          obtain ⟨hk₂, hr₂⟩ := (Bool.and_eq_true _ _).mp hr₂
          obtain rfl : k = k₂ := of_decide_eq_true hk₂
          suffices hq : q₁ = q₂ by rw [hq]
          cases q₁ with
          | here =>
            cases q₂ with
            | here => rfl
            | cons s₂ q₂ =>
              cases s₂ with
              | dec a₂ => cases a₂ <;> cases e
          | cons s₁ q₁ =>
            cases s₁ with
            | dec a₁ =>
              cases q₂ with
              | here => cases a₁ <;> cases e
              | cons s₂ q₂ =>
                cases s₂ with
                | dec a₂ =>
                  have e' : Path.cons (t := (.decision none fun a => Option.elim a (.ambiguity κ inner) other : GTree (S.addLabel (.opt ι)) O K)) (Step.dec a₁) (IATdec.liftOpt k a₁ q₁) =
                    Path.cons (t := (.decision none fun a => Option.elim a (.ambiguity κ inner) other : GTree (S.addLabel (.opt ι)) O K)) (Step.dec a₂) (IATdec.liftOpt k a₂ q₂) := e
                  obtain ⟨e1, e2⟩ := Path.cons.inj e'
                  cases e1
                  cases a₁ with
                  | none => exact congrArg _ (eq_of_heq (Path.cons.inj (eq_of_heq e2)).2)
                  | some i => exact congrArg _ (eq_of_heq e2)

theorem IATdec.reachSpecE :
    ReachSpecE (K := K) ag' G ε IATdec.bk (fun _ => True) (fun _ => True) (IATdec.Rel (ι := ι) (κ := κ)) where
  ex := (IATdec.reachSpec ag' G ε).ex
  ex' := (IATdec.reachSpec ag' G ε).ex'
  root := (IATdec.reachSpec ag' G ε).root
  pos := (IATdec.reachSpec ag' G ε).pos
  reachP l _ _ _ _ hrel π q' hq' := IATdec.reachP_local l hrel π q' hq'
  surjP l _ _ _ _ hrel π q y _ hy hq := IATdec.surjP_local l hrel π q y hy hq
  fiber := by
    intro t t' l _ _ r r' hrel π y x _ hy hx
    obtain ⟨q', hb, hq'y, hq'r⟩ := IATdec.surjP_local l hrel π x y hy hx
    refine fiberMass_of_inj _ π y r' x ?_ (fun x' _ => IATdec.bk_prob l x')
      ⟨q', mem_reachLab.2 ⟨hq'y, hq'r⟩, hb⟩
    cases l with
    | pull inner other =>
      obtain ⟨k, r'⟩ := r'
      exact IATdec.bk_inj k r' π y

variable {T T' : GTree (S.addLabel (.opt ι)) O K}

theorem IATdec.Rb_eodpsuw_eq (hT : T.WF) (h : Ctx (SigHom.id _) (IATdec ι κ) T T') (q' : Path T') :
    Rb_eodpsuw ownerInfo ag' G ε T' q' = Rb_eodpsuw ownerInfo ag' G ε T (h.back IATdec.bk q') :=
  (IATdec.reachSpecE ag' G ε).Rb_eodpsuw_eq h hT (fun _ _ => trivial)
    (IATdec.simSpecIM (ag := ag') (G := G) (ε := ε) hT h) (fun _ _ => trivial) q'

theorem IATdec.Rf_eodpsuw_eq (hT : T.WF) (h : Ctx (SigHom.id _) (IATdec ι κ) T T') (q' : Path T')
    (hd : q'.subtree.isDecision = true) :
    Rf_eodpsuw ownerInfo ag' G ε T' q' = Rf_eodpsuw ownerInfo ag' G ε T (h.back IATdec.bk q') :=
  (IATdec.reachSpecE ag' G ε).Rf_eodpsuw_eq h hT (fun _ _ => trivial)
    (IATdec.simSpecIM (ag := ag') (G := G) (ε := ε) hT h) (fun _ _ => trivial) q' hd

end iatdec

section instances
variable [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]


/-! #### (IAT), chance case -/

section iatchn
variable {ι κ : Ix} {p : (Ix.opt ι).T → K} {inner : κ.T → GTree S O K} {other : ι.T → GTree S O K}

theorem IATchn.reachP_local : ∀ {t t' : GTree S O K} (l : IATchn t t') {r : Res t} {r' : Res t'},
    IATchn.Rel l r r' → ∀ (π : Profile S) (q' : Path t'),
    Path.reachP π r' q' = true → Path.reachP π r (IATchn.bk l q') = true := by
  intro t t' l r r' hrel π q' hq'
  cases l with
  | pull ι κ p inner other =>
    obtain ⟨k, r'⟩ := r'
    obtain ⟨h1, h2⟩ := hrel
    cases q' with
    | here => rfl
    | cons s q₂ =>
      cases s with
      | amb k' =>
        simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hq'
        obtain ⟨rfl, hq'⟩ := hq'
        cases q₂ with
        | here => rfl
        | cons s q₃ =>
          cases s with
          | chn j =>
            obtain ⟨ha, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            cases j with
            | none =>
              refine (Bool.and_eq_true _ _).mpr ⟨ha, ?_⟩
              show Path.reachP π (r (none : Option ι.T)) (.cons (.amb k) q₃) = true
              rw [h1]
              exact (Bool.and_eq_true _ _).mpr ⟨by simp, hq'⟩
            | some i =>
              refine (Bool.and_eq_true _ _).mpr ⟨ha, ?_⟩
              show Path.reachP π (r (some i)) q₃ = true
              rw [h2 i]
              exact hq'

theorem IATchn.surjP_local : ∀ {t t' : GTree S O K} (l : IATchn t t') {r : Res t} {r' : Res t'},
    IATchn.Rel l r r' → ∀ (π : Profile S) (q : Path t) (y : S.Y),
    q.subtree.label? = some y → Path.reachP π r q = true →
    ∃ q' : Path t', IATchn.bk l q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true := by
  intro t t' l r r' hrel π q y hy hq
  cases l with
  | pull ι κ p inner other =>
    obtain ⟨k, r'⟩ := r'
    obtain ⟨h1, h2⟩ := hrel
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q₁ =>
      cases s with
      | chn j =>
        simp only [Path.reachP, Bool.and_eq_true] at hq
        cases j with
        | none =>
          cases q₁ with
          | here => exact (Option.some_ne_none y hy.symm).elim
          | cons s q₂ =>
            cases s with
            | amb k₂ =>
              have h3 := hq.2
              rw [h1] at h3
              obtain ⟨hk, h3⟩ := (Bool.and_eq_true _ _).mp h3
              obtain rfl := of_decide_eq_true hk
              exact ⟨.cons (.amb k) (Path.cons (t := .chance (.opt ι) p fun j => j.elim (inner k) other)
                (Step.chn (p := p) (child := fun j => j.elim (inner k) other) none) q₂), rfl, hy,
                (Bool.and_eq_true _ _).mpr ⟨by simp, (Bool.and_eq_true _ _).mpr ⟨hq.1, h3⟩⟩⟩
        | some i =>
          have h3 := hq.2
          rw [h2 i] at h3
          exact ⟨.cons (.amb k) (Path.cons (t := .chance (.opt ι) p fun j => j.elim (inner k) other)
            (Step.chn (p := p) (child := fun j => j.elim (inner k) other) (some i)) q₁), rfl, hy,
            (Bool.and_eq_true _ _).mpr ⟨by simp, (Bool.and_eq_true _ _).mpr ⟨hq.1, h3⟩⟩⟩

theorem IATchn.bk_prob : ∀ {t t' : GTree S O K} (l : IATchn t t') (q' : Path t'),
    (IATchn.bk l q').prob = q'.prob := by
  intro t t' l q'
  cases l with
  | pull ι κ p inner other =>
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb k =>
        cases q with
        | here => rfl
        | cons s q =>
          cases s with
          | chn j => cases j <;> rfl

theorem IATchn.bk_inj (k : κ.T)
    (r₂ : (k : κ.T) → Res ((.chance (.opt ι) p fun j => j.elim (inner k) other : GTree S O K)))
    (π : Profile S) (y : S.Y) :
    ∀ x₁ ∈ reachLab π y (t := .ambiguity κ fun k => .chance (.opt ι) p fun j => j.elim (inner k) other)
      (k, r₂), ∀ x₂ ∈ reachLab π y (t := .ambiguity κ fun k => .chance (.opt ι) p fun j =>
        j.elim (inner k) other) (k, r₂),
      IATchn.bk (.pull ι κ p inner other) x₁ = IATchn.bk (.pull ι κ p inner other) x₂ → x₁ = x₂ := by
  intro x₁ h₁ x₂ h₂ e
  obtain ⟨hl₁, hr₁⟩ := mem_reachLab.1 h₁
  obtain ⟨hl₂, hr₂⟩ := mem_reachLab.1 h₂
  cases x₁ with
  | here => simp [GTree.label?] at hl₁
  | cons s₁ q₁ =>
    cases s₁ with
    | amb k₁ =>
      obtain ⟨hk₁, hr₁⟩ := (Bool.and_eq_true _ _).mp hr₁
      obtain rfl : k = k₁ := of_decide_eq_true hk₁
      cases x₂ with
      | here => simp [GTree.label?] at hl₂
      | cons s₂ q₂ =>
        cases s₂ with
        | amb k₂ =>
          obtain ⟨hk₂, hr₂⟩ := (Bool.and_eq_true _ _).mp hr₂
          obtain rfl : k = k₂ := of_decide_eq_true hk₂
          suffices hq : q₁ = q₂ by rw [hq]
          cases q₁ with
          | here =>
            cases q₂ with
            | here => rfl
            | cons s₂ q₂ =>
              cases s₂ with
              | chn j₂ => cases j₂ <;> cases e
          | cons s₁ q₁ =>
            cases s₁ with
            | chn j₁ =>
              cases q₂ with
              | here => cases j₁ <;> cases e
              | cons s₂ q₂ =>
                cases s₂ with
                | chn j₂ =>
                  cases j₁ with
                  | none =>
                    cases j₂ with
                    | none =>
                      have e' : Path.cons (t := .chance (.opt ι) p fun j => j.elim (.ambiguity κ inner) other) (Step.chn none) (Path.cons (Step.amb k) q₁) =
                          Path.cons (t := .chance (.opt ι) p fun j => j.elim (.ambiguity κ inner) other) (Step.chn none) (Path.cons (Step.amb k) q₂) := e
                      exact congrArg _ (eq_of_heq (Path.cons.inj (eq_of_heq (Path.cons.inj e').2)).2)
                    | some i₂ =>
                      have e' : Path.cons (t := .chance (.opt ι) p fun j => j.elim (.ambiguity κ inner) other) (Step.chn none) (Path.cons (Step.amb k) q₁) =
                          Path.cons (t := .chance (.opt ι) p fun j => j.elim (.ambiguity κ inner) other) (Step.chn (some i₂)) q₂ := e
                      cases (Path.cons.inj e').1
                  | some i₁ =>
                    cases j₂ with
                    | none =>
                      have e' : Path.cons (t := .chance (.opt ι) p fun j => j.elim (.ambiguity κ inner) other) (Step.chn (some i₁)) q₁ =
                          Path.cons (t := .chance (.opt ι) p fun j => j.elim (.ambiguity κ inner) other) (Step.chn none) (Path.cons (Step.amb k) q₂) := e
                      cases (Path.cons.inj e').1
                    | some i₂ =>
                      have e' : Path.cons (t := .chance (.opt ι) p fun j => j.elim (.ambiguity κ inner) other) (Step.chn (some i₁)) q₁ =
                          Path.cons (t := .chance (.opt ι) p fun j => j.elim (.ambiguity κ inner) other) (Step.chn (some i₂)) q₂ := e
                      obtain ⟨e1, e2⟩ := Path.cons.inj e'
                      cases e1
                      exact congrArg _ (eq_of_heq e2)

theorem IATchn.reachSpecE :
    ReachSpecE (K := K) ag G ε IATchn.bk (fun _ => True) (fun _ => True) IATchn.Rel where
  ex := (IATchn.reachSpec ag G ε).ex
  ex' := (IATchn.reachSpec ag G ε).ex'
  root := (IATchn.reachSpec ag G ε).root
  pos := (IATchn.reachSpec ag G ε).pos
  reachP l _ _ _ _ hrel π q' hq' := IATchn.reachP_local l hrel π q' hq'
  surjP l _ _ _ _ hrel π q y _ hy hq := IATchn.surjP_local l hrel π q y hy hq
  fiber := by
    intro t t' l _ _ r r' hrel π y x _ hy hx
    obtain ⟨q', hb, hq'y, hq'r⟩ := IATchn.surjP_local l hrel π x y hy hx
    refine fiberMass_of_inj _ π y r' x ?_ (fun x' _ => IATchn.bk_prob l x')
      ⟨q', mem_reachLab.2 ⟨hq'y, hq'r⟩, hb⟩
    cases l with
    | pull ι κ p inner other =>
      obtain ⟨k, r'⟩ := r'
      exact IATchn.bk_inj k r' π y

end iatchn

/-! #### (IST) -/

theorem IST.reachP_local : ∀ {t t' : GTree S O K} (l : IST t t'), t.WF → ∀ {r : Res t} {r' : Res t'},
    IST.Rel l r r' → ∀ (π : Profile S) (q' : Path t'),
    Path.reachP π r' q' = true → Path.reachP π r (IST.bk l q') = true := by
  intro t t' l hwf r r' hrel π q' hq'
  cases l with
  | amb u =>
    obtain ⟨i, r⟩ := r
    obtain rfl := Fin.one_eq_zero' i
    replace hrel : r 0 = r' := hrel
    exact (Bool.and_eq_true _ _).mpr ⟨by simp, by rw [hrel]; exact hq'⟩
  | chn p u =>
    replace hrel : r 0 = r' := hrel
    exact (Bool.and_eq_true _ _).mpr ⟨by simp [IST.prob_eq_one p hwf], by rw [hrel]; exact hq'⟩
  | dec y hy child =>
    replace hrel : r (S.act y).default = r' := hrel
    exact (Bool.and_eq_true _ _).mpr
      ⟨by simp [hy (π y) (S.act y).default], by rw [hrel]; exact hq'⟩

theorem IST.surjP_local (P : S.Y → Prop) : ∀ {t t' : GTree S O K} (l : IST t t'),
    (∀ y ∈ l.label?, ¬ P y) → ∀ {r : Res t} {r' : Res t'}, IST.Rel l r r' →
    ∀ (π : Profile S) (q : Path t) (y : S.Y), P y → q.subtree.label? = some y →
    Path.reachP π r q = true →
    ∃ q' : Path t', IST.bk l q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true := by
  intro t t' l hg r r' hrel π q y hP hy hq
  cases l with
  | amb u =>
    obtain ⟨i, r⟩ := r
    replace hrel : r 0 = r' := hrel
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q =>
      cases s with
      | amb j =>
        obtain rfl := Fin.one_eq_zero' j
        refine ⟨q, rfl, hy, ?_⟩
        rw [← hrel]
        exact ((Bool.and_eq_true _ _).mp hq).2
  | chn p u =>
    replace hrel : r 0 = r' := hrel
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q =>
      cases s with
      | chn j =>
        obtain rfl := Fin.one_eq_zero' j
        refine ⟨q, rfl, hy, ?_⟩
        rw [← hrel]
        exact ((Bool.and_eq_true _ _).mp hq).2
  | dec y₀ hy₀ child =>
    replace hrel : r (S.act y₀).default = r' := hrel
    cases q with
    | here =>
      exfalso
      simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at hy
      subst hy
      exact hg _ rfl hP
    | cons s q =>
      cases s with
      | dec a =>
        obtain rfl := hy₀ a (S.act y₀).default
        refine ⟨q, rfl, hy, ?_⟩
        rw [← hrel]
        exact ((Bool.and_eq_true _ _).mp hq).2

theorem IST.bk_prob : ∀ {t t' : GTree S O K} (l : IST t t'), t.WF → ∀ (q' : Path t'),
    (IST.bk l q').prob = q'.prob
  | _, _, .amb _, _, _ => rfl
  | _, _, .chn p _, hwf, q' => by
      show p 0 * q'.prob = q'.prob
      rw [IST.prob_eq_one p hwf, one_mul]
  | _, _, .dec _ _ _, _, _ => rfl

theorem IST.bk_inj : ∀ {t t' : GTree S O K} (l : IST t t') (x₁ x₂ : Path t'),
    IST.bk l x₁ = IST.bk l x₂ → x₁ = x₂
  | _, _, .amb _, _, _, e => eq_of_heq (Path.cons.inj e).2
  | _, _, .chn _ _, _, _, e => eq_of_heq (Path.cons.inj e).2
  | _, _, .dec _ _ _, _, _, e => eq_of_heq (Path.cons.inj e).2

theorem IST.reachSpecE (P : S.Y → Prop) :
    ReachSpecE (K := K) ag G ε IST.bk (fun l => ∀ y ∈ l.label?, ¬ P y) P IST.Rel where
  ex := (IST.reachSpec ag G ε P).ex
  ex' := (IST.reachSpec ag G ε P).ex'
  root := (IST.reachSpec ag G ε P).root
  pos := (IST.reachSpec ag G ε P).pos
  reachP l hwf _ _ _ hrel π q' hq' := IST.reachP_local l hwf hrel π q' hq'
  surjP l _ hg _ _ hrel π q y hP hy hq := IST.surjP_local P l hg hrel π q y hP hy hq
  fiber := by
    intro t t' l hwf hg r r' hrel π y x hP hy hx
    obtain ⟨q', hb, hq'y, hq'r⟩ := IST.surjP_local P l hg hrel π x y hP hy hx
    exact fiberMass_of_inj _ π y r' x (fun x₁ _ x₂ _ e => IST.bk_inj l x₁ x₂ e)
      (fun x' _ => IST.bk_prob l hwf x') ⟨q', mem_reachLab.2 ⟨hq'y, hq'r⟩, hb⟩

/-! #### (IZP) -/

theorem IZP.reachP_local : ∀ {t t' : GTree S O K} (l : IZP t t') {r : Res t} {r' : Res t'},
    IZP.Rel l r r' → ∀ (π : Profile S) (q' : Path t'),
    Path.reachP π r' q' = true → Path.reachP π r (IZP.bk l q') = true := by
  intro t t' l r r' hrel π q' hq'
  cases l with
  | zero ι p child h =>
    replace hrel : ∀ i, r (some i) = r' i := hrel
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | chn i =>
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hq'
        exact (Bool.and_eq_true _ _).mpr ⟨h1, by rw [hrel i]; exact h2⟩

theorem IZP.surjP_local : ∀ {t t' : GTree S O K} (l : IZP t t') {r : Res t} {r' : Res t'},
    IZP.Rel l r r' → ∀ (π : Profile S) (q : Path t) (y : S.Y), q.subtree.label? = some y →
    Path.reachP π r q = true →
    ∃ q' : Path t', IZP.bk l q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true := by
  intro t t' l r r' hrel π q y hy hq
  cases l with
  | zero ι p child h =>
    replace hrel : ∀ i, r (some i) = r' i := hrel
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q =>
      cases s with
      | chn j =>
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hq
        cases j with
        | none =>
          exfalso
          have := of_decide_eq_true h1
          rw [h] at this
          exact lt_irrefl _ this
        | some i =>
          refine ⟨.cons (.chn i) q, rfl, hy, ?_⟩
          exact (Bool.and_eq_true _ _).mpr ⟨h1, by rw [← hrel i]; exact h2⟩

theorem IZP.bk_prob : ∀ {t t' : GTree S O K} (l : IZP t t') (q' : Path t'),
    (IZP.bk l q').prob = q'.prob
  | _, _, .zero _ _ _ _, .here => rfl
  | _, _, .zero _ _ _ _, .cons (.chn _) _ => rfl

theorem IZP.bk_inj : ∀ {t t' : GTree S O K} (l : IZP t t') (x₁ x₂ : Path t'),
    IZP.bk l x₁ = IZP.bk l x₂ → x₁ = x₂
  | _, _, .zero _ _ _ _, .here, .here, _ => rfl
  | _, _, .zero _ _ _ _, .here, .cons (.chn _) _, e => by cases e
  | _, _, .zero _ _ _ _, .cons (.chn _) _, .here, e => by cases e
  | _, _, .zero ι p child _, .cons (.chn i₁) q₁, .cons (.chn i₂) q₂, e => by
      have e' : Path.cons (t := .chance (.opt ι) p child) (Step.chn (some i₁)) q₁ =
          Path.cons (t := .chance (.opt ι) p child) (Step.chn (some i₂)) q₂ := e
      obtain ⟨e1, e2⟩ := Path.cons.inj e'
      cases e1
      exact congrArg _ (eq_of_heq e2)

theorem IZP.reachSpecE : ReachSpecE (K := K) ag G ε IZP.bk (fun _ => True) (fun _ => True) IZP.Rel where
  ex := (IZP.reachSpec ag G ε).ex
  ex' := (IZP.reachSpec ag G ε).ex'
  root := (IZP.reachSpec ag G ε).root
  pos := (IZP.reachSpec ag G ε).pos
  reachP l _ _ _ _ hrel π q' hq' := IZP.reachP_local l hrel π q' hq'
  surjP l _ _ _ _ hrel π q y _ hy hq := IZP.surjP_local l hrel π q y hy hq
  fiber := by
    intro t t' l _ _ r r' hrel π y x _ hy hx
    obtain ⟨q', hb, hq'y, hq'r⟩ := IZP.surjP_local l hrel π x y hy hx
    exact fiberMass_of_inj _ π y r' x (fun x₁ _ x₂ _ e => IZP.bk_inj l x₁ x₂ e)
      (fun x' _ => IZP.bk_prob l x') ⟨q', mem_reachLab.2 ⟨hq'y, hq'r⟩, hb⟩

/-! #### (ICPs) -/

theorem ICP.reachP_local : ∀ {t t' : GTree S O K} (l : ICP t t') {r : Res t} {r' : Res t'},
    ICP.Rel l r r' → ∀ (π : Profile S) (q' : Path t'),
    Path.reachP π r' q' = true → Path.reachP π r (ICP.bk l q') = true := by
  intro t t' l r r' hrel π q' hq'
  cases l with
  | clone ι child i =>
    obtain ⟨k, f⟩ := r
    obtain ⟨j', g⟩ := r'
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb j =>
        obtain ⟨hj, hq⟩ := (Bool.and_eq_true _ _).mp hq'
        cases j' with
        | none =>
          obtain ⟨hk, h2⟩ := hrel
          subst k
          cases j with
          | none => exact (Bool.and_eq_true _ _).mpr ⟨by simp, by rw [h2]; exact hq⟩
          | some j => simp at hj
        | some k' =>
          obtain ⟨hk, h2⟩ := hrel
          subst k
          cases j with
          | none => simp at hj
          | some j =>
            have hj' : k' = j := Option.some.inj (of_decide_eq_true hj)
            subst j
            exact (Bool.and_eq_true _ _).mpr ⟨by simp, by rw [h2]; exact hq⟩

theorem ICP.surjP_local : ∀ {t t' : GTree S O K} (l : ICP t t') {r : Res t} {r' : Res t'},
    ICP.Rel l r r' → ∀ (π : Profile S) (q : Path t) (y : S.Y), q.subtree.label? = some y →
    Path.reachP π r q = true →
    ∃ q' : Path t', ICP.bk l q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true := by
  intro t t' l r r' hrel π q y hy hq
  cases l with
  | clone ι child i =>
    obtain ⟨k, f⟩ := r
    obtain ⟨j', g⟩ := r'
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q₀ =>
      cases s with
      | amb k₀ =>
        obtain ⟨hk₀, hq⟩ := (Bool.and_eq_true _ _).mp hq
        have hk₀ : k = k₀ := of_decide_eq_true hk₀
        subst k₀
        cases j' with
        | none =>
          obtain ⟨hk, h2⟩ := hrel
          subst k
          refine ⟨.cons (.amb none) q₀, rfl, hy, ?_⟩
          exact (Bool.and_eq_true _ _).mpr ⟨by simp, by rw [← h2]; exact hq⟩
        | some k' =>
          obtain ⟨hk, h2⟩ := hrel
          subst k
          refine ⟨.cons (.amb (some k')) q₀, rfl, hy, ?_⟩
          exact (Bool.and_eq_true _ _).mpr ⟨by simp, by rw [← h2]; exact hq⟩

theorem ICP.bk_prob : ∀ {t t' : GTree S O K} (l : ICP t t') (q' : Path t'),
    (ICP.bk l q').prob = q'.prob
  | _, _, .clone _ _ _, .here => rfl
  | _, _, .clone _ _ _, .cons (.amb none) _ => rfl
  | _, _, .clone _ _ _, .cons (.amb (some _)) _ => rfl

/-- the back map of (ICPs) is injective on the positions reached under a resolution (which all
lie in the selected branch) -/
theorem ICP.bk_inj {ι : Ix} (child : ι.T → GTree S O K) (i : ι.T) (j' : Option ι.T)
    (g : (j : Option ι.T) → Res (j.elim (child i) child)) (π : Profile S) (y : S.Y) :
    ∀ x₁ ∈ reachLab π y (t := .ambiguity (.opt ι) fun j => j.elim (child i) child) (j', g),
    ∀ x₂ ∈ reachLab π y (t := .ambiguity (.opt ι) fun j => j.elim (child i) child) (j', g),
      ICP.bk (.clone ι child i) x₁ = ICP.bk (.clone ι child i) x₂ → x₁ = x₂ := by
  intro x₁ h₁ x₂ h₂ e
  obtain ⟨hl₁, hr₁⟩ := mem_reachLab.1 h₁
  obtain ⟨hl₂, hr₂⟩ := mem_reachLab.1 h₂
  cases x₁ with
  | here => simp [GTree.label?] at hl₁
  | cons s₁ q₁ =>
    cases s₁ with
    | amb k₁ =>
      obtain ⟨hk₁, -⟩ := (Bool.and_eq_true _ _).mp hr₁
      obtain rfl : j' = k₁ := of_decide_eq_true hk₁
      cases x₂ with
      | here => simp [GTree.label?] at hl₂
      | cons s₂ q₂ =>
        cases s₂ with
        | amb k₂ =>
          obtain ⟨hk₂, -⟩ := (Bool.and_eq_true _ _).mp hr₂
          obtain rfl : j' = k₂ := of_decide_eq_true hk₂
          cases j' with
          | none =>
            have e' : Path.cons (t := .ambiguity ι child) (Step.amb i) q₁ =
                Path.cons (t := .ambiguity ι child) (Step.amb i) q₂ := e
            exact congrArg _ (eq_of_heq (Path.cons.inj e').2)
          | some j =>
            have e' : Path.cons (t := .ambiguity ι child) (Step.amb j) q₁ =
                Path.cons (t := .ambiguity ι child) (Step.amb j) q₂ := e
            exact congrArg _ (eq_of_heq (Path.cons.inj e').2)

theorem ICP.reachSpecE : ReachSpecE (K := K) ag G ε ICP.bk (fun _ => True) (fun _ => True) ICP.Rel where
  ex := (ICP.reachSpec ag G ε).ex
  ex' := (ICP.reachSpec ag G ε).ex'
  root := (ICP.reachSpec ag G ε).root
  pos := (ICP.reachSpec ag G ε).pos
  reachP l _ _ _ _ hrel π q' hq' := ICP.reachP_local l hrel π q' hq'
  surjP l _ _ _ _ hrel π q y _ hy hq := ICP.surjP_local l hrel π q y hy hq
  fiber := by
    intro t t' l _ _ r r' hrel π y x _ hy hx
    obtain ⟨q', hb, hq'y, hq'r⟩ := ICP.surjP_local l hrel π x y hy hx
    refine fiberMass_of_inj _ π y r' x ?_ (fun x' _ => ICP.bk_prob l x')
      ⟨q', mem_reachLab.2 ⟨hq'y, hq'r⟩, hb⟩
    cases l with
    | clone ι child i =>
      obtain ⟨j', g⟩ := r'
      exact ICP.bk_inj child i j' g π y

/-! #### (INA) -/

theorem INA.reachP_local : ∀ {t t' : GTree S O K} (l : INA t t') {r : Res t} {r' : Res t'},
    INA.Rel l r r' → ∀ (π : Profile S) (q' : Path t'),
    Path.reachP π r' q' = true → Path.reachP π r (INA.bk l q') = true := by
  intro t t' l r r' hrel π q' hq'
  cases l with
  | flat ι κ inner other =>
    obtain ⟨j, g⟩ := r
    obtain ⟨j', g'⟩ := r'
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | amb j₁ =>
        obtain ⟨hj, hq⟩ := (Bool.and_eq_true _ _).mp hq'
        cases j' with
        | inl k =>
          obtain ⟨f, rfl, h1, h2⟩ := hrel
          cases j₁ with
          | inl k₁ =>
            have hk : k = k₁ := Sum.inl.inj (of_decide_eq_true hj)
            subst k₁
            refine (Bool.and_eq_true _ _).mpr ⟨by simp, ?_⟩
            show Path.reachP π (g none) (.cons (.amb k) q) = true
            rw [h1]
            exact (Bool.and_eq_true _ _).mpr ⟨by simp, by rw [h2]; exact hq⟩
          | inr i₁ => simp at hj
        | inr i =>
          obtain ⟨rfl, h2⟩ := hrel
          cases j₁ with
          | inl k₁ => simp at hj
          | inr i₁ =>
            have hi : i = i₁ := Sum.inr.inj (of_decide_eq_true hj)
            subst i₁
            exact (Bool.and_eq_true _ _).mpr ⟨by simp, by rw [h2]; exact hq⟩

theorem INA.surjP_local : ∀ {t t' : GTree S O K} (l : INA t t') {r : Res t} {r' : Res t'},
    INA.Rel l r r' → ∀ (π : Profile S) (q : Path t) (y : S.Y), q.subtree.label? = some y →
    Path.reachP π r q = true →
    ∃ q' : Path t', INA.bk l q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true := by
  intro t t' l r r' hrel π q y hy hq
  cases l with
  | flat ι κ inner other =>
    obtain ⟨j, g⟩ := r
    obtain ⟨j', g'⟩ := r'
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q₀ =>
      cases s with
      | amb j₀ =>
        obtain ⟨hj₀, hq₀⟩ := (Bool.and_eq_true _ _).mp hq
        clear hq
        cases j' with
        | inl k =>
          obtain ⟨f, rfl, h1, h2⟩ := hrel
          cases j₀ with
          | some i₀ => simp at hj₀
          | none =>
            cases q₀ with
            | here => exact (Option.some_ne_none y hy.symm).elim
            | cons s q₁ =>
              cases s with
              | amb k₀ =>
                rw [h1] at hq₀
                obtain ⟨hk, hq₁⟩ := (Bool.and_eq_true _ _).mp hq₀
                have hk : k = k₀ := of_decide_eq_true hk
                subst k₀
                refine ⟨.cons (.amb (.inl k)) q₁, rfl, hy, ?_⟩
                exact (Bool.and_eq_true _ _).mpr ⟨by simp, by rw [← h2]; exact hq₁⟩
        | inr i =>
          obtain ⟨rfl, h2⟩ := hrel
          cases j₀ with
          | none => simp at hj₀
          | some i₀ =>
            have hi : i = i₀ := Option.some.inj (of_decide_eq_true hj₀)
            subst i₀
            refine ⟨.cons (.amb (.inr i)) q₀, rfl, hy, ?_⟩
            exact (Bool.and_eq_true _ _).mpr ⟨by simp, by rw [← h2]; exact hq₀⟩

theorem INA.bk_prob : ∀ {t t' : GTree S O K} (l : INA t t') (q' : Path t'),
    (INA.bk l q').prob = q'.prob
  | _, _, .flat _ _ _ _, .here => rfl
  | _, _, .flat _ _ _ _, .cons (.amb (.inl _)) _ => rfl
  | _, _, .flat _ _ _ _, .cons (.amb (.inr _)) _ => rfl

theorem INA.bk_inj : ∀ {t t' : GTree S O K} (l : INA t t') (x₁ x₂ : Path t'),
    INA.bk l x₁ = INA.bk l x₂ → x₁ = x₂
  | _, _, .flat _ _ _ _, .here, .here, _ => rfl
  | _, _, .flat _ _ _ _, .here, .cons (.amb (.inl _)) _, e => by cases e
  | _, _, .flat _ _ _ _, .here, .cons (.amb (.inr _)) _, e => by cases e
  | _, _, .flat _ _ _ _, .cons (.amb (.inl _)) _, .here, e => by cases e
  | _, _, .flat _ _ _ _, .cons (.amb (.inr _)) _, .here, e => by cases e
  | _, _, .flat ι κ inner other, .cons (.amb (.inl k₁)) q₁, .cons (.amb (.inl k₂)) q₂, e => by
      have e' : Path.cons (t := .ambiguity (.opt ι) fun j => j.elim (.ambiguity κ inner) other) (Step.amb none) (Path.cons (Step.amb k₁) q₁) =
          Path.cons (t := .ambiguity (.opt ι) fun j => j.elim (.ambiguity κ inner) other) (Step.amb none) (Path.cons (Step.amb k₂) q₂) := e
      obtain ⟨e1, e2⟩ := Path.cons.inj (eq_of_heq (Path.cons.inj e').2)
      cases e1
      exact congrArg _ (eq_of_heq e2)
  | _, _, .flat ι κ inner other, .cons (.amb (.inl k₁)) q₁, .cons (.amb (.inr i₂)) q₂, e => by
      have e' : Path.cons (t := .ambiguity (.opt ι) fun j => j.elim (.ambiguity κ inner) other) (Step.amb none) (Path.cons (Step.amb k₁) q₁) =
          Path.cons (t := .ambiguity (.opt ι) fun j => j.elim (.ambiguity κ inner) other) (Step.amb (some i₂)) q₂ := e
      cases (Path.cons.inj e').1
  | _, _, .flat ι κ inner other, .cons (.amb (.inr i₁)) q₁, .cons (.amb (.inl k₂)) q₂, e => by
      have e' : Path.cons (t := .ambiguity (.opt ι) fun j => j.elim (.ambiguity κ inner) other) (Step.amb (some i₁)) q₁ =
          Path.cons (t := .ambiguity (.opt ι) fun j => j.elim (.ambiguity κ inner) other) (Step.amb none) (Path.cons (Step.amb k₂) q₂) := e
      cases (Path.cons.inj e').1
  | _, _, .flat ι κ inner other, .cons (.amb (.inr i₁)) q₁, .cons (.amb (.inr i₂)) q₂, e => by
      have e' : Path.cons (t := .ambiguity (.opt ι) fun j => j.elim (.ambiguity κ inner) other) (Step.amb (some i₁)) q₁ = Path.cons (t := .ambiguity (.opt ι) fun j => j.elim (.ambiguity κ inner) other) (Step.amb (some i₂)) q₂ := e
      obtain ⟨e1, e2⟩ := Path.cons.inj e'
      cases e1
      exact congrArg _ (eq_of_heq e2)

theorem INA.reachSpecE : ReachSpecE (K := K) ag G ε INA.bk (fun _ => True) (fun _ => True) INA.Rel where
  ex := (INA.reachSpec ag G ε).ex
  ex' := (INA.reachSpec ag G ε).ex'
  root := (INA.reachSpec ag G ε).root
  pos := (INA.reachSpec ag G ε).pos
  reachP l _ _ _ _ hrel π q' hq' := INA.reachP_local l hrel π q' hq'
  surjP l _ _ _ _ hrel π q y _ hy hq := INA.surjP_local l hrel π q y hy hq
  fiber := by
    intro t t' l _ _ r r' hrel π y x _ hy hx
    obtain ⟨q', hb, hq'y, hq'r⟩ := INA.surjP_local l hrel π x y hy hx
    exact fiberMass_of_inj _ π y r' x (fun x₁ _ x₂ _ e => INA.bk_inj l x₁ x₂ e)
      (fun x' _ => INA.bk_prob l x') ⟨q', mem_reachLab.2 ⟨hq'y, hq'r⟩, hb⟩

/-! #### (INP) -/

theorem INP.reachP_local : ∀ {t t' : GTree S O K} (l : INP t t'), t.WF → ∀ {r : Res t} {r' : Res t'},
    INP.Rel l r r' → ∀ (π : Profile S) (q' : Path t'),
    Path.reachP π r' q' = true → Path.reachP π r (INP.bk l q') = true := by
  intro t t' l hwf r r' hrel π q' hq'
  cases l with
  | flat ι κ p p' inner other =>
    obtain ⟨h1, h2⟩ := hrel
    have hp : 0 ≤ p none := hwf.chance.1 none
    have hp' : ∀ k, 0 ≤ p' k := (hwf.chance.2.2 none).chance.1
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | chn j =>
        obtain ⟨ha, hq⟩ := (Bool.and_eq_true _ _).mp hq'
        cases j with
        | inl k =>
          obtain ⟨hpa, hpb⟩ := (INP.pos_mul_iff hp (hp' k)).1 (of_decide_eq_true ha)
          refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hpa, ?_⟩
          refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hpb, ?_⟩
          rw [h1 k]; exact hq
        | inr i =>
          refine (Bool.and_eq_true _ _).mpr ⟨ha, ?_⟩
          rw [h2 i]; exact hq

theorem INP.surjP_local : ∀ {t t' : GTree S O K} (l : INP t t') {r : Res t} {r' : Res t'},
    INP.Rel l r r' → ∀ (π : Profile S) (q : Path t) (y : S.Y), q.subtree.label? = some y →
    Path.reachP π r q = true →
    ∃ q' : Path t', INP.bk l q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true := by
  intro t t' l r r' hrel π q y hy hq
  cases l with
  | flat ι κ p p' inner other =>
    obtain ⟨h1, h2⟩ := hrel
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q₀ =>
      cases s with
      | chn j =>
        obtain ⟨ha, hq⟩ := (Bool.and_eq_true _ _).mp hq
        cases j with
        | none =>
          cases q₀ with
          | here => exact (Option.some_ne_none y hy.symm).elim
          | cons s q₁ =>
            cases s with
            | chn k =>
              obtain ⟨hb, hq⟩ := (Bool.and_eq_true _ _).mp hq
              refine ⟨.cons (.chn (.inl k)) q₁, rfl, hy, ?_⟩
              refine (Bool.and_eq_true _ _).mpr
                ⟨decide_eq_true (mul_pos (of_decide_eq_true ha) (of_decide_eq_true hb)), ?_⟩
              rw [← h1 k]; exact hq
        | some i =>
          refine ⟨.cons (.chn (.inr i)) q₀, rfl, hy, ?_⟩
          exact (Bool.and_eq_true _ _).mpr ⟨ha, by rw [← h2 i]; exact hq⟩

theorem INP.bk_prob : ∀ {t t' : GTree S O K} (l : INP t t') (q' : Path t'),
    (INP.bk l q').prob = q'.prob
  | _, _, .flat _ _ _ _ _ _, .here => rfl
  | _, _, .flat _ _ p p' _ _, .cons (.chn (.inl k)) q => by
      show p none * (p' k * q.prob) = p none * p' k * q.prob
      rw [mul_assoc]
  | _, _, .flat _ _ _ _ _ _, .cons (.chn (.inr _)) _ => rfl

theorem INP.bk_inj : ∀ {t t' : GTree S O K} (l : INP t t') (x₁ x₂ : Path t'),
    INP.bk l x₁ = INP.bk l x₂ → x₁ = x₂
  | _, _, .flat _ _ _ _ _ _, .here, .here, _ => rfl
  | _, _, .flat _ _ _ _ _ _, .here, .cons (.chn (.inl _)) _, e => by cases e
  | _, _, .flat _ _ _ _ _ _, .here, .cons (.chn (.inr _)) _, e => by cases e
  | _, _, .flat _ _ _ _ _ _, .cons (.chn (.inl _)) _, .here, e => by cases e
  | _, _, .flat _ _ _ _ _ _, .cons (.chn (.inr _)) _, .here, e => by cases e
  | _, _, .flat ι κ p p' inner other, .cons (.chn (.inl k₁)) q₁, .cons (.chn (.inl k₂)) q₂, e => by
      have e' : Path.cons (t := .chance (.opt ι) p fun j => j.elim (.chance κ p' inner) other) (Step.chn none) (Path.cons (Step.chn k₁) q₁) =
          Path.cons (t := .chance (.opt ι) p fun j => j.elim (.chance κ p' inner) other) (Step.chn none) (Path.cons (Step.chn k₂) q₂) := e
      obtain ⟨e1, e2⟩ := Path.cons.inj (eq_of_heq (Path.cons.inj e').2)
      cases e1
      exact congrArg _ (eq_of_heq e2)
  | _, _, .flat ι κ p p' inner other, .cons (.chn (.inl k₁)) q₁, .cons (.chn (.inr i₂)) q₂, e => by
      have e' : Path.cons (t := .chance (.opt ι) p fun j => j.elim (.chance κ p' inner) other) (Step.chn none) (Path.cons (Step.chn k₁) q₁) =
          Path.cons (t := .chance (.opt ι) p fun j => j.elim (.chance κ p' inner) other) (Step.chn (some i₂)) q₂ := e
      cases (Path.cons.inj e').1
  | _, _, .flat ι κ p p' inner other, .cons (.chn (.inr i₁)) q₁, .cons (.chn (.inl k₂)) q₂, e => by
      have e' : Path.cons (t := .chance (.opt ι) p fun j => j.elim (.chance κ p' inner) other) (Step.chn (some i₁)) q₁ =
          Path.cons (t := .chance (.opt ι) p fun j => j.elim (.chance κ p' inner) other) (Step.chn none) (Path.cons (Step.chn k₂) q₂) := e
      cases (Path.cons.inj e').1
  | _, _, .flat ι κ p p' inner other, .cons (.chn (.inr i₁)) q₁, .cons (.chn (.inr i₂)) q₂, e => by
      have e' : Path.cons (t := .chance (.opt ι) p fun j => j.elim (.chance κ p' inner) other) (Step.chn (some i₁)) q₁ = Path.cons (t := .chance (.opt ι) p fun j => j.elim (.chance κ p' inner) other) (Step.chn (some i₂)) q₂ := e
      obtain ⟨e1, e2⟩ := Path.cons.inj e'
      cases e1
      exact congrArg _ (eq_of_heq e2)

theorem INP.reachSpecE : ReachSpecE (K := K) ag G ε INP.bk (fun _ => True) (fun _ => True) INP.Rel where
  ex := (INP.reachSpec ag G ε).ex
  ex' := (INP.reachSpec ag G ε).ex'
  root := (INP.reachSpec ag G ε).root
  pos := (INP.reachSpec ag G ε).pos
  reachP l hwf _ _ _ hrel π q' hq' := INP.reachP_local l hwf hrel π q' hq'
  surjP l _ _ _ _ hrel π q y _ hy hq := INP.surjP_local l hrel π q y hy hq
  fiber := by
    intro t t' l _ _ r r' hrel π y x _ hy hx
    obtain ⟨q', hb, hq'y, hq'r⟩ := INP.surjP_local l hrel π x y hy hx
    exact fiberMass_of_inj _ π y r' x (fun x₁ _ x₂ _ e => INP.bk_inj l x₁ x₂ e)
      (fun x' _ => INP.bk_prob l x') ⟨q', mem_reachLab.2 ⟨hq'y, hq'r⟩, hb⟩

end instances

/-! ### The derivation-level invariances of eodpsuw -/

/-- eodpsuw satisfies the decision case of (IAT) -/
theorem eodpsuw_IATdec : (eodpsuw (ownerInfos K)).IATdec := by
  intro I O _ S ι κ ag T T' hT _ h ε _ G _ q'
  exact ⟨fun _ => IATdec.Rb_eodpsuw_eq ag G ε hT h q', fun hd => IATdec.Rf_eodpsuw_eq ag G ε hT h q' hd⟩

/-- eodpsuw satisfies the chance case of (IAT) -/
theorem eodpsuw_IATchn : (eodpsuw (ownerInfos K)).IATchn := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM IATchn.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (IATchn.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (IATchn.reachSpecE ag G ε).Rb_eodpsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (IATchn.reachSpecE ag G ε).Rf_eodpsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- eodpsuw satisfies (IAT) -/
theorem eodpsuw_IAT : (eodpsuw (ownerInfos K)).IAT := ⟨eodpsuw_IATchn, eodpsuw_IATdec⟩

/-- eodpsuw satisfies (IST) -/
theorem eodpsuw_IST : (eodpsuw (ownerInfos K)).IST := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IST.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  have hg : ∀ x ∈ h.locals, ∀ y ∈ x.2.2.label?, ¬ Occ y T' :=
    fun x hx y hy hocc => (occ_iff_countLabel_ne_zero y T').1 hocc (hcond x hx y hy)
  exact ⟨fun _ => (IST.reachSpecE ag G ε (Occ · T')).Rb_eodpsuw_eq h hT hg hs (fun _ h => h) q',
    fun hd => (IST.reachSpecE ag G ε (Occ · T')).Rf_eodpsuw_eq h hT hg hs (fun _ h => h) q' hd⟩

/-- eodpsuw satisfies (IZP′) -/
theorem eodpsuw_IZP' : (eodpsuw (ownerInfos K)).IZP' := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IZP'.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => (IZP.reachSpecE ag G ε).Rb_eodpsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (IZP.reachSpecE ag G ε).Rf_eodpsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- eodpsuw satisfies (ICPs) -/
theorem eodpsuw_ICPs : (eodpsuw (ownerInfos K)).ICPs := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM ICP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (ICP.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (ICP.reachSpecE ag G ε).Rb_eodpsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (ICP.reachSpecE ag G ε).Rf_eodpsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- eodpsuw satisfies (INA) -/
theorem eodpsuw_INA : (eodpsuw (ownerInfos K)).INA := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INA.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INA.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (INA.reachSpecE ag G ε).Rb_eodpsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (INA.reachSpecE ag G ε).Rf_eodpsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- eodpsuw satisfies (INP) -/
theorem eodpsuw_INP : (eodpsuw (ownerInfos K)).INP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INP.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (INP.reachSpecE ag G ε).Rb_eodpsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (INP.reachSpecE ag G ε).Rf_eodpsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- eodpsuw.t satisfies the decision case of (IAT) -/
theorem eodpsuw_t_IATdec : (eodpsuw_t K).IATdec := RF.atomClosure_IATdec _ eodpsuw_IATdec

/-! ### (PCont⁺): continuity on trees with positive probabilities

With all chance probabilities positive, the cells (positions reached under a full profile) and
the lists of own pasts with a nonempty cell depend only on the shape of the tree
(`reachP_transport`, `cellE_transport`), and the weighted terms are maxima and minima of
quotients whose numerators and denominators are sums of products of path probabilities and
likelihoods; the denominators (cell masses) are positive at the limit tree.  Path
probabilities are Lipschitz in the probabilities (`prob_transport_lipschitz`), likelihoods too
(`likeAt_lipschitz`), so the terms converge (`tendsto_riskLE`) and (PCont⁺) follows as for
variant 6 (`Results/PContPos.lean`). -/

section pcont

open Filter Topology

/-- the number of steps of a path -/
def Path.len : {t : GTree S O K} → Path t → ℕ
  | _, .here => 0
  | _, .cons _ q => q.len + 1

theorem GTree.WF.prob_le_one {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K}
    (h : (GTree.chance ι p child).WF) (j : ι.T) : p j ≤ 1 := by
  obtain ⟨hp, hs, -⟩ := h.chance
  rw [← hs]
  exact List.single_le_sum (fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact hp i) _ (List.mem_map_of_mem (Ix.mem_elems _ j))

theorem Path.prob_nonneg : ∀ {t : GTree S O K}, t.WF → ∀ q : Path t, 0 ≤ q.prob
  | _, _, .here => zero_le_one
  | .decision _ _, ht, .cons (.dec a) q => Path.prob_nonneg (ht.decision a) q
  | .ambiguity _ _, ht, .cons (.amb i) q => Path.prob_nonneg (ht.ambiguity i) q
  | .chance _ _ _, ht, .cons (.chn j) q =>
      mul_nonneg (ht.chance.1 j) (Path.prob_nonneg (ht.chance.2.2 j) q)

theorem Path.prob_le_one : ∀ {t : GTree S O K}, t.WF → ∀ q : Path t, q.prob ≤ 1
  | _, _, .here => le_rfl
  | .decision _ _, ht, .cons (.dec a) q => Path.prob_le_one (ht.decision a) q
  | .ambiguity _ _, ht, .cons (.amb i) q => Path.prob_le_one (ht.ambiguity i) q
  | .chance _ _ _, ht, .cons (.chn j) q =>
      (mul_le_mul (ht.prob_le_one j) (Path.prob_le_one (ht.chance.2.2 j) q)
        (Path.prob_nonneg (ht.chance.2.2 j) q) zero_le_one).trans (by norm_num)

namespace GTree.SameShape

/-- path probabilities are Lipschitz in the probabilities -/
theorem prob_transport_lipschitz : ∀ {t t' : GTree S O K} (h : t.SameShape t'), t.WF → t'.WF →
    ∀ q : Path t, |(h.transport q).prob - q.prob| ≤ q.len * h.dist
  | _, _, .outcome _, _, _, .here => by
      show |(1 : K) - 1| ≤ ((0 : ℕ) : K) * _
      simp
  | _, _, .decision _ _, _, _, .here => by
      show |(1 : K) - 1| ≤ ((0 : ℕ) : K) * _
      simp
  | _, _, .ambiguity _ _, _, _, .here => by
      show |(1 : K) - 1| ≤ ((0 : ℕ) : K) * _
      simp
  | _, _, .chance _ _ _ _, _, _, .here => by
      show |(1 : K) - 1| ≤ ((0 : ℕ) : K) * _
      simp
  | _, _, .decision _ h, ht, ht', .cons (.dec a) q => by
      have ih := prob_transport_lipschitz (h a) (ht.decision a) (ht'.decision a) q
      show |((h a).transport q).prob - q.prob| ≤ ((q.len + 1 : ℕ) : K) * _
      refine ih.trans (mul_le_mul (by exact_mod_cast Nat.le_succ _) (dist_dec h a) (dist_nonneg _)
        (by positivity))
  | _, _, .ambiguity _ h, ht, ht', .cons (.amb i) q => by
      have ih := prob_transport_lipschitz (h i) (ht.ambiguity i) (ht'.ambiguity i) q
      show |((h i).transport q).prob - q.prob| ≤ ((q.len + 1 : ℕ) : K) * _
      refine ih.trans (mul_le_mul (by exact_mod_cast Nat.le_succ _) (dist_amb h i) (dist_nonneg _)
        (by positivity))
  | _, _, @SameShape.chance _ _ _ _ ι p p' child child' h, ht, ht', .cons (.chn j) q => by
      have ih := prob_transport_lipschitz (h j) (ht.chance.2.2 j) (ht'.chance.2.2 j) q
      show |p' j * ((h j).transport q).prob - p j * q.prob| ≤ ((q.len + 1 : ℕ) : K) * _
      set D := (SameShape.chance ι p p' h).dist
      have hD : 0 ≤ D := dist_nonneg _
      have h1 : |p' j - p j| ≤ D := by rw [abs_sub_comm]; exact dist_prob h j
      have h2 : (h j).dist ≤ D := dist_chn h j
      have hP' := Path.prob_nonneg (ht'.chance.2.2 j) ((h j).transport q)
      have hP'1 := Path.prob_le_one (ht'.chance.2.2 j) ((h j).transport q)
      have hpj := ht.chance.1 j
      have hpj1 := ht.prob_le_one j
      have hlen : (0 : K) ≤ q.len := Nat.cast_nonneg _
      calc |p' j * ((h j).transport q).prob - p j * q.prob|
          = |(p' j - p j) * ((h j).transport q).prob + p j * (((h j).transport q).prob - q.prob)| := by
            ring_nf
        _ ≤ |p' j - p j| * ((h j).transport q).prob + p j * |((h j).transport q).prob - q.prob| := by
            refine (abs_add_le _ _).trans (le_of_eq ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg hP', abs_of_nonneg hpj]
        _ ≤ D * 1 + 1 * (q.len * D) := by
            refine add_le_add (mul_le_mul h1 hP'1 hP' hD) (mul_le_mul hpj1 (ih.trans ?_) (abs_nonneg _)
              zero_le_one)
            exact mul_le_mul_of_nonneg_left h2 hlen
        _ = ((q.len + 1 : ℕ) : K) * D := by push_cast; ring

theorem transport_inj : ∀ {t t' : GTree S O K} (h : t.SameShape t') (q₁ q₂ : Path t),
    h.transport q₁ = h.transport q₂ → q₁ = q₂
  | _, _, .outcome _, .here, .here, _ => rfl
  | _, _, .decision _ _, .here, .here, _ => rfl
  | _, _, .decision _ _, .here, .cons (.dec _) _, e => by cases e
  | _, _, .decision _ _, .cons (.dec _) _, .here, e => by cases e
  | _, _, .decision _ h, .cons (.dec a) q₁, .cons (.dec b) q₂, e => by
      obtain ⟨e1, e2⟩ := Path.cons.inj e
      cases e1
      exact congrArg _ (transport_inj (h a) q₁ q₂ (eq_of_heq e2))
  | _, _, .ambiguity _ _, .here, .here, _ => rfl
  | _, _, .ambiguity _ _, .here, .cons (.amb _) _, e => by cases e
  | _, _, .ambiguity _ _, .cons (.amb _) _, .here, e => by cases e
  | _, _, .ambiguity _ h, .cons (.amb i) q₁, .cons (.amb j) q₂, e => by
      obtain ⟨e1, e2⟩ := Path.cons.inj e
      cases e1
      exact congrArg _ (transport_inj (h i) q₁ q₂ (eq_of_heq e2))
  | _, _, .chance _ _ _ _, .here, .here, _ => rfl
  | _, _, .chance _ _ _ _, .here, .cons (.chn _) _, e => by cases e
  | _, _, .chance _ _ _ _, .cons (.chn _) _, .here, e => by cases e
  | _, _, .chance _ _ _ h, .cons (.chn i) q₁, .cons (.chn j) q₂, e => by
      obtain ⟨e1, e2⟩ := Path.cons.inj e
      cases e1
      exact congrArg _ (transport_inj (h i) q₁ q₂ (eq_of_heq e2))

/-- with all probabilities positive, reachability under a full profile does not depend on
their values -/
theorem reachP_transport (π : Profile S) :
    ∀ {t t' : GTree S O K} (h : t.SameShape t'), t.PosProb → t'.PosProb → ∀ (r : Res t) (q : Path t),
      Path.reachP π (h.resFwd r) (h.transport q) = Path.reachP π r q
  | _, _, .outcome _, _, _, _, .here => rfl
  | _, _, .decision _ _, _, _, _, .here => rfl
  | _, _, .ambiguity _ _, _, _, _, .here => rfl
  | _, _, .chance _ _ _ _, _, _, _, .here => rfl
  | _, _, @SameShape.decision _ _ _ _ y _ _ h, ht, ht', r, .cons (.dec a) q => by
      have ih := reachP_transport π (h a) (ht.decision a) (ht'.decision a) (r a) q
      show (decide (π y = a) && Path.reachP π ((h a).resFwd (r a)) ((h a).transport q)) =
        (decide (π y = a) && Path.reachP π (r a) q)
      rw [ih]
  | _, _, .ambiguity _ h, ht, ht', (i, r), .cons (.amb j) q => by
      have ih := reachP_transport π (h j) (ht.ambiguity j) (ht'.ambiguity j) (r j) q
      show (decide (i = j) && Path.reachP π ((h j).resFwd (r j)) ((h j).transport q)) =
        (decide (i = j) && Path.reachP π (r j) q)
      rw [ih]
  | _, _, @SameShape.chance _ _ _ _ ι p p' _ _ h, ht, ht', r, .cons (.chn j) q => by
      have ih := reachP_transport π (h j) (ht.chance.2 j) (ht'.chance.2 j) (r j) q
      show (decide (0 < p' j) && Path.reachP π ((h j).resFwd (r j)) ((h j).transport q)) =
        (decide (0 < p j) && Path.reachP π (r j) q)
      rw [ih, decide_eq_true (ht.chance.1 j), decide_eq_true (ht'.chance.1 j)]

end GTree.SameShape

variable [TopologicalSpace K] [OrderTopology K] in
theorem tendsto_prob_transport {T : GTree S O K} (hT : T.WF) (q : Path T) :
    Tendsto (fun x : Nbr T => (x.1.2.transport q).prob) (nbhd T) (𝓝 q.prob) := by
  rw [tendsto_nbhd_iff]
  intro δ hδ
  have hl : (0 : K) ≤ q.len := Nat.cast_nonneg _
  refine ⟨δ / (q.len + 1), div_pos hδ (by linarith), fun x hx => ?_⟩
  have hd := x.1.2.dist_nonneg
  calc _ ≤ q.len * x.1.2.dist := x.1.2.prob_transport_lipschitz hT x.2.1 q
    _ ≤ (q.len + 1) * x.1.2.dist := by nlinarith
    _ < (q.len + 1) * (δ / (q.len + 1)) := mul_lt_mul_of_pos_left hx (by linarith)
    _ = δ := by field_simp

variable [DecidableEq I] (ag : OwnerMap S I) (G : Group I)

section generic
variable {T : GTree S O K}

/-- the weighted likelihood with the likelihoods given by `lk` and the path probabilities by
`pr`, over the cells of `T` -/
def wlikeL (lk : Profile S → Profile S → Res T → Path T → K) (pr : Path T → K) (τ h : Profile S)
    (r : Res T) (p : Path T) (σ : Profile S) : K :=
  ((cellE ownerInfo ag G T τ h r p).map fun q => pr q * lk σ τ r q).sum /
    ((cellE ownerInfo ag G T τ h r p).map pr).sum

/-- the weighted per-scenario term with the likelihoods `lk` and the path probabilities `pr` -/
def riskLE (lk : Profile S → Profile S → Res T → Path T → K) (pr : Path T → K) (τ : Profile S)
    (r : Res T) (p : Path T) (s : Step p.subtree) : K :=
  match s.actAt with
  | some ⟨y, a⟩ => lmax (fun h =>
      (pmin fun σ => wlikeL ag G lk pr τ h r p (Function.update σ y a)) -
        (pmin fun σ => wlikeL ag G lk pr τ h r p σ))
      (pastsE ownerInfo ag G T τ r p)
  | none => 0

theorem riskZ_eodpsuw_eq_riskLE (ε : Event O) [DecidablePred ε] (τ : Profile S) (r : Res T) :
    riskZ_eodpsuw ownerInfo ag G ε T τ r =
      riskLE ag G (fun σ τ r q => likeAt ag G ε σ τ T r q) Path.prob τ r := by
  funext p s
  unfold riskZ_eodpsuw riskLE
  rcases s.actAt with _ | ⟨y, a⟩ <;> rfl

variable [TopologicalSpace K] [OrderTopology K] in
theorem tendsto_riskLE {β : Type*} {L : Filter β}
    (lk : β → Profile S → Profile S → Res T → Path T → K)
    (lk0 : Profile S → Profile S → Res T → Path T → K) (pr : β → Path T → K) (pr0 : Path T → K)
    (Hl : ∀ σ τ r q, Tendsto (fun b => lk b σ τ r q) L (𝓝 (lk0 σ τ r q)))
    (Hp : ∀ q, Tendsto (fun b => pr b q) L (𝓝 (pr0 q)))
    (hpos : ∀ τ h r p, h ∈ pastsE ownerInfo ag G T τ r p →
      ((cellE ownerInfo ag G T τ h r p).map pr0).sum ≠ 0)
    (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) :
    Tendsto (fun b => riskLE ag G (lk b) (pr b) τ r p s) L (𝓝 (riskLE ag G lk0 pr0 τ r p s)) := by
  unfold riskLE
  rcases s.actAt with _ | ⟨y, a⟩
  · exact tendsto_const_nhds
  · refine tendsto_lmax _ _ _ fun h hh => ?_
    have hw : ∀ σ, Tendsto (fun b => wlikeL ag G (lk b) (pr b) τ h r p σ) L
        (𝓝 (wlikeL ag G lk0 pr0 τ h r p σ)) := fun σ =>
      (tendsto_list_sum _ fun q _ => (Hp q).mul (Hl σ τ r q)).div
        (tendsto_list_sum _ fun q _ => Hp q) (hpos τ h r p hh)
    exact (tendsto_pmin _ _ fun σ => hw _).sub (tendsto_pmin _ _ fun σ => hw σ)

end generic

section transport
variable (ε : Event O) [DecidablePred ε] {T T' : GTree S O K} (h : T.SameShape T')
  (hP : T.PosProb) (hP' : T'.PosProb)
include hP hP'

theorem cellE_transport (τ π : Profile S) (r : Res T) (x : Path T) :
    (cellE ownerInfo ag G T' τ π (h.resFwd r) (h.transport x)).Perm
      ((cellE ownerInfo ag G T τ π r x).map h.transport) := by
  have hinj : Function.Injective h.transport := fun a b e => h.transport_inj a b e
  refine (List.perm_ext_iff_of_nodup (cellE_nodup _ ag G τ π _ _)
    ((cellE_nodup _ ag G τ π r x).map hinj)).2 fun q' => ?_
  obtain ⟨q, rfl⟩ := h.transport_surj q'
  rw [List.mem_map_of_injective hinj, mem_cellE, mem_cellE, h.reachP_transport _ hP hP' r q,
    mem_ownerInfo_cls_iff, mem_ownerInfo_cls_iff, h.label_transport, h.label_transport]
  refine and_congr_left fun _ => or_congr ⟨fun e => h.transport_inj _ _ e, fun e => e ▸ rfl⟩
    Iff.rfl

theorem riskZ_eodpsuw_transport (τ : Profile S) (r : Res T) (x : Path T) (s : Step x.subtree) :
    riskZ_eodpsuw ownerInfo ag G ε T' τ (h.resFwd r) (h.transport x) ((h.sub x).stepFwd s) =
      riskLE ag G (lkT ag G ε h) (fun q => (h.transport q).prob) τ r x s := by
  unfold riskZ_eodpsuw riskLE
  rw [(h.sub x).actAt_stepFwd s]
  rcases s.actAt with _ | ⟨y, a⟩
  · rfl
  · show riskZ_eodpsuw_Dec ownerInfo ag G ε T' τ (h.resFwd r) (h.transport x) y a = _
    unfold riskZ_eodpsuw_Dec
    have hpast : pastsE ownerInfo ag G T' τ (h.resFwd r) (h.transport x) =
        pastsE ownerInfo ag G T τ r x := by
      unfold pastsE
      refine List.filter_congr fun π _ => ?_
      rw [(cellE_transport ag G h hP hP' τ π r x).isEmpty_eq, List.isEmpty_map]
    rw [hpast]
    have hw : ∀ π σ, cellLike ownerInfo ag G ε T' τ π (h.resFwd r) (h.transport x) σ =
        wlikeL ag G (lkT ag G ε h) (fun q => (h.transport q).prob) τ π r x σ := by
      intro π σ
      unfold cellLike cellMass wlikeL
      rw [((cellE_transport ag G h hP hP' τ π r x).map _).sum_eq,
        ((cellE_transport ag G h hP hP' τ π r x).map _).sum_eq, List.map_map, List.map_map]
      rfl
    exact lmax_congr _ fun π _ => by simp only [hw]

theorem Rb_eodpsuw_transport (p : Path T) :
    Rb_eodpsuw ownerInfo ag G ε T' (h.transport p) =
      pmax fun τ => rmax T fun r =>
        pathSum ag G T (riskLE ag G (lkT ag G ε h) (fun q => (h.transport q).prob) τ r) p := by
  unfold Rb_eodpsuw
  refine pmax_congr fun τ => ?_
  rw [← rmax_comp_surj h.resFwd_surj]
  refine rmax_congr fun r => ?_
  rw [pathSum_transport]
  congr 1
  funext x s
  exact riskZ_eodpsuw_transport ag G ε h hP hP' τ r x s

theorem Rf_eodpsuw_transport (p : Path T) :
    Rf_eodpsuw ownerInfo ag G ε T' (h.transport p) =
      lmax (fun s => pmax fun τ => rmax T fun r =>
        riskLE ag G (lkT ag G ε h) (fun q => (h.transport q).prob) τ r p s) (Step.all p.subtree) := by
  unfold Rf_eodpsuw stepMax
  rw [(h.sub p).stepAll_eq, lmax_map']
  refine lmax_congr _ fun s _ => ?_
  show (pmax fun τ => rmax T' fun r' => riskZ_eodpsuw ownerInfo ag G ε T' τ r' (h.transport p) _) = _
  refine pmax_congr fun τ => ?_
  rw [← rmax_comp_surj h.resFwd_surj]
  exact rmax_congr fun r => riskZ_eodpsuw_transport ag G ε h hP hP' τ r p s

end transport

section limits
variable [TopologicalSpace K] [OrderTopology K]
variable (ε : Event O) [DecidablePred ε] {T : GTree S O K} (hT : T.WF)
include hT

theorem tendsto_riskLE_nbhd (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) :
    Tendsto (fun x : Nbr T => riskLE ag G (lkT ag G ε x.1.2) (fun q => (x.1.2.transport q).prob)
        τ r p s) (nbhd T) (𝓝 (riskZ_eodpsuw ownerInfo ag G ε T τ r p s)) := by
  rw [riskZ_eodpsuw_eq_riskLE ag G ε τ r]
  exact tendsto_riskLE ag G _ _ _ _ (tendsto_lkT ag G ε hT) (tendsto_prob_transport hT)
    (fun τ π r p hπ => (cellMass_pos ownerInfo ag G ((mem_pastsE ownerInfo ag G).1 hπ)).ne') τ r p s

theorem tendsto_Rb_eodpsuw (hP : T.PosProb) (p : Path T) :
    Tendsto (fun x : Nbr T => Rb_eodpsuw ownerInfo ag G ε x.1.1 (x.1.2.transport p)) (nbhd T)
      (𝓝 (Rb_eodpsuw ownerInfo ag G ε T p)) := by
  have e : (fun x : Nbr T => Rb_eodpsuw ownerInfo ag G ε x.1.1 (x.1.2.transport p)) = fun x =>
      pmax fun τ => rmax T fun r =>
        pathSum ag G T (riskLE ag G (lkT ag G ε x.1.2) (fun q => (x.1.2.transport q).prob) τ r) p :=
    funext fun x => Rb_eodpsuw_transport ag G ε x.1.2 hP x.2.2 p
  rw [e]
  unfold Rb_eodpsuw
  exact tendsto_pmax _ _ fun τ => tendsto_rmax _ _ fun r => tendsto_pathSum ag G _ _
    (fun q s => tendsto_riskLE_nbhd ag G ε hT τ r q s) p

theorem tendsto_Rf_eodpsuw (hP : T.PosProb) (p : Path T) :
    Tendsto (fun x : Nbr T => Rf_eodpsuw ownerInfo ag G ε x.1.1 (x.1.2.transport p)) (nbhd T)
      (𝓝 (Rf_eodpsuw ownerInfo ag G ε T p)) := by
  have e : (fun x : Nbr T => Rf_eodpsuw ownerInfo ag G ε x.1.1 (x.1.2.transport p)) = fun x =>
      lmax (fun s => pmax fun τ => rmax T fun r =>
        riskLE ag G (lkT ag G ε x.1.2) (fun q => (x.1.2.transport q).prob) τ r p s)
        (Step.all p.subtree) :=
    funext fun x => Rf_eodpsuw_transport ag G ε x.1.2 hP x.2.2 p
  rw [e]
  unfold Rf_eodpsuw stepMax rho_eodpsuw
  exact tendsto_lmax _ _ _ fun s _ => tendsto_pmax _ _ fun τ => tendsto_rmax _ _ fun r =>
    tendsto_riskLE_nbhd ag G ε hT τ r p s

end limits

end pcont

/-- eodpsuw has (PContJ) on trees with positive probabilities -/
theorem eodpsuw_PContPos : (eodpsuw (ownerInfos K)).PContPos := by
  letI := Preorder.topology K
  haveI : OrderTopology K := ⟨rfl⟩
  refine @RF.PContPos_of_tendsto K _ _ _ _ _ _ ?_
  intro I O _ S ag T hT hP ε _ G p
  exact ⟨tendsto_Rb_eodpsuw ag G ε hT hP p, tendsto_Rf_eodpsuw ag G ε hT hP p⟩

/-- so does its atom closure eodpsuw.t -/
theorem eodpsuw_t_PContPos : (eodpsuw_t K).PContPos := (eodpsuw (ownerInfos K)).atomClosure_PContPos eodpsuw_PContPos

theorem eodpsuw_PContPos_real : (eodpsuw (ownerInfos ℝ)).PContPos := eodpsuw_PContPos
theorem eodpsuw_t_PContPos_real : (eodpsuw_t ℝ).PContPos := eodpsuw_t_PContPos

/-! ### Agreement with variant 6 without chance-straddled cells; chance-free trees -/

section agree
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K}

/-- if no cell of `T` has two members, eodpsuw's backward responsibility is variant 6's -/
theorem Rb_eodpsuw_eq_Rb_odrsuw_of_single (hT : T.WF)
    (hs : ∀ (τ h : Profile S) (r : Res T) (p : Path T), ∀ q ∈ cellE IM ag G T τ h r p,
      ∀ q' ∈ cellE IM ag G T τ h r p, q = q') (p : Path T) :
    Rb_eodpsuw IM ag G ε T p = Rb_odrsuw IM ag G ε T p := by
  unfold Rb_eodpsuw Rb_odrsuw
  refine pmax_congr fun τ => rmax_congr fun r => pathSum_congr ag G (fun q s _ => ?_) p
  rcases hsa : s.actAt with _ | ⟨y, a⟩
  · rw [riskZ_eodpsuw_eq_zero_of_actAt_none IM ag G ε τ r q s hsa,
      riskZ_odrsuw_eq_zero_of_actAt_none IM ag G ε τ r q s hsa]
  · rw [riskZ_eodpsuw_eq_dec IM ag G ε τ r q s hsa, riskZ_odrsuw_eq_dec IM ag G ε τ r q s hsa]
    exact riskZ_eodpsuw_Dec_eq_riskZ_odrsuw_Dec_of_single IM ag G ε hT τ r q (fun h => hs τ h r q) y a

/-- and so is its forward responsibility -/
theorem Rf_eodpsuw_eq_Rf_odrsuw_of_single (hT : T.WF)
    (hs : ∀ (τ h : Profile S) (r : Res T) (p : Path T), ∀ q ∈ cellE IM ag G T τ h r p,
      ∀ q' ∈ cellE IM ag G T τ h r p, q = q') (p : Path T) :
    Rf_eodpsuw IM ag G ε T p = Rf_odrsuw IM ag G ε T p := by
  unfold Rf_eodpsuw Rf_odrsuw stepMax
  refine lmax_congr _ fun s _ => ?_
  unfold rho_eodpsuw rho_odrsuw
  refine pmax_congr fun τ => rmax_congr fun r => ?_
  rcases hsa : s.actAt with _ | ⟨y, a⟩
  · rw [riskZ_eodpsuw_eq_zero_of_actAt_none IM ag G ε τ r p s hsa,
      riskZ_odrsuw_eq_zero_of_actAt_none IM ag G ε τ r p s hsa]
  · rw [riskZ_eodpsuw_eq_dec IM ag G ε τ r p s hsa, riskZ_odrsuw_eq_dec IM ag G ε τ r p s hsa]
    exact riskZ_eodpsuw_Dec_eq_riskZ_odrsuw_Dec_of_single IM ag G ε hT τ r p (fun h => hs τ h r p) y a

end agree

/-- the chance-free trees -/
theorem GTree.hasChance_decision {y : S.Y} {child : S.Act y → GTree S O K}
    (h : (GTree.decision y child).hasChance = false) (a : S.Act y) : (child a).hasChance = false := by
  simp only [GTree.hasChance, List.any_eq_false, Bool.not_eq_true] at h
  exact h a (Ix.mem_elems _ a)

theorem GTree.hasChance_ambiguity {ι : Ix} {child : ι.T → GTree S O K}
    (h : (GTree.ambiguity ι child).hasChance = false) (i : ι.T) : (child i).hasChance = false := by
  simp only [GTree.hasChance, List.any_eq_false, Bool.not_eq_true] at h
  exact h i (Ix.mem_elems _ i)

theorem GTree.hasChance_of_noUncertainty : ∀ {t : GTree S O K}, t.noUncertainty = true →
    t.hasChance = false
  | .outcome _, _ => rfl
  | .decision y child, h => by
      simp only [GTree.hasChance, List.any_eq_false, Bool.not_eq_true]
      exact fun a _ => GTree.hasChance_of_noUncertainty (GTree.noUncertainty_decision h a)
  | .ambiguity _ _, h => by simp [GTree.noUncertainty] at h
  | .chance _ _ _, h => by simp [GTree.noUncertainty] at h

/-- in a well-formed chance-free tree, a full profile and a resolution reach at most one
position of each label (they select one path, and no label occurs twice on a path) -/
theorem Path.reachP_label_unique (π : Profile S) : ∀ {t : GTree S O K}, t.WF → t.hasChance = false →
    ∀ (r : Res t) (q q' : Path t) (y : S.Y), q.subtree.label? = some y →
      q'.subtree.label? = some y → Path.reachP π r q = true → Path.reachP π r q' = true → q = q'
  | _, _, _, _, .here, .here, _, _, _, _, _ => rfl
  | .decision z child, hT, _, _, .here, .cons (.dec a) q', y, hy, hy', _, _ => by
      have hz : z = y := Option.some.inj hy
      subst hz
      exact absurd (hT.countLabel_child a) ((occ_iff_countLabel_ne_zero z (child a)).1 ⟨q', hy'⟩)
  | .decision z child, hT, _, _, .cons (.dec a) q, .here, y, hy, hy', _, _ => by
      have hz : z = y := Option.some.inj hy'
      subst hz
      exact absurd (hT.countLabel_child a) ((occ_iff_countLabel_ne_zero z (child a)).1 ⟨q, hy⟩)
  | .decision z child, hT, hc, r, .cons (.dec a) q, .cons (.dec b) q', y, hy, hy', h1, h2 => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      obtain rfl : a = b := h1.1.symm.trans h2.1
      exact congrArg _ (Path.reachP_label_unique π (hT.decision a) (GTree.hasChance_decision hc a)
        (r a) q q' y hy hy' h1.2 h2.2)
  | .ambiguity _ _, _, _, _, .here, .cons _ _, _, hy, _, _, _ => by simp [GTree.label?] at hy
  | .ambiguity _ _, _, _, _, .cons _ _, .here, _, _, hy', _, _ => by simp [GTree.label?] at hy'
  | .ambiguity ι child, hT, hc, (i, r), .cons (.amb j) q, .cons (.amb k) q', y, hy, hy', h1, h2 => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      obtain rfl : j = k := h1.1.symm.trans h2.1
      exact congrArg _ (Path.reachP_label_unique π (hT.ambiguity j) (GTree.hasChance_ambiguity hc j)
        (r j) q q' y hy hy' h1.2 h2.2)
  | .chance _ _ _, _, hc, _, .cons _ _, _, _, _, _, _, _ => by simp [GTree.hasChance] at hc
  | .chance _ _ _, _, hc, _, .here, .cons _ _, _, _, _, _, _ => by simp [GTree.hasChance] at hc

/-- so no cell of a chance-free tree has two members -/
theorem cellE_single_of_noChance [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {T : GTree S O K}
    (hT : T.WF) (hc : T.hasChance = false) (τ h : Profile S) (r : Res T) (p : Path T) :
    ∀ q ∈ cellE ownerInfo ag G T τ h r p, ∀ q' ∈ cellE ownerInfo ag G T τ h r p, q = q' := by
  intro q hq q' hq'
  obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hq
  obtain ⟨h1', h2'⟩ := (mem_cellE ownerInfo ag G).1 hq'
  rcases (mem_ownerInfo_cls_iff ag G p q).1 h1 with rfl | ⟨y, hp, hy⟩
  · rcases (mem_ownerInfo_cls_iff ag G q q').1 h1' with rfl | ⟨y', hp', hy'⟩
    · rfl
    · exact Path.reachP_label_unique _ hT hc r q q' y' hp' hy' h2 h2'
  · rcases (mem_ownerInfo_cls_iff ag G p q').1 h1' with rfl | ⟨y', hp', hy'⟩
    · exact Path.reachP_label_unique _ hT hc r q q' y hy hp h2 h2'
    · rw [hp] at hp'
      cases hp'
      exact Path.reachP_label_unique _ hT hc r q q' y hy hy' h2 h2'

/-- **Agreement**: on a well-formed tree in which no cell has two members (in particular on
every chance-free tree, `eodpsuw_eq_odrsuw_of_noChance`), eodpsuw is odrsuw -/
theorem eodpsuw_eq_odrsuw_of_noStraddle {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (hT : T.WF) (ε : Event O) [DecidablePred ε] (G : Group I)
    (hs : ∀ (τ h : Profile S) (r : Res T) (p : Path T), ∀ q ∈ cellE ownerInfo ag G T τ h r p,
      ∀ q' ∈ cellE ownerInfo ag G T τ h r p, q = q') (p : Path T) :
    (eodpsuw (ownerInfos K)).Rb S ag T ε G p = (odrsuw (ownerInfos K)).Rb S ag T ε G p ∧
      (eodpsuw (ownerInfos K)).Rf S ag T ε G p = (odrsuw (ownerInfos K)).Rf S ag T ε G p :=
  ⟨Rb_eodpsuw_eq_Rb_odrsuw_of_single ownerInfo ag G ε hT hs p, Rf_eodpsuw_eq_Rf_odrsuw_of_single ownerInfo ag G ε hT hs p⟩

theorem eodpsuw_eq_odrsuw_of_noChance {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (hT : T.WF) (hc : T.hasChance = false) (ε : Event O) [DecidablePred ε]
    (G : Group I) (p : Path T) :
    (eodpsuw (ownerInfos K)).Rb S ag T ε G p = (odrsuw (ownerInfos K)).Rb S ag T ε G p ∧
      (eodpsuw (ownerInfos K)).Rf S ag T ε G p = (odrsuw (ownerInfos K)).Rf S ag T ε G p :=
  eodpsuw_eq_odrsuw_of_noStraddle S ag T hT ε G (cellE_single_of_noChance ag G hT hc) p

/-- on chance-free trees eodpsuw.t is odrsuw.t -/
theorem eodpsuw_t_eq_odrsuw_t_of_noChance {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (hT : T.WF) (hc : T.hasChance = false) (ε : Event O) [DecidablePred ε]
    (G : Group I) (p : Path T) :
    (eodpsuw_t K).Rb S ag T ε G p = (odrsuw_t K).Rb S ag T ε G p ∧ (eodpsuw_t K).Rf S ag T ε G p = (odrsuw_t K).Rf S ag T ε G p := by
  refine ⟨Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T G⟩ rfl fun M _ => ?_,
    Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T G⟩ rfl fun M _ => ?_⟩
  · exact (eodpsuw_eq_odrsuw_of_noChance S (agFict ag M) T hT hc ε {none} p).1
  · exact (eodpsuw_eq_odrsuw_of_noChance S (agFict ag M) T hT hc ε {none} p).2

/-- (NRV) for eodpsuw: on trees without uncertainty it is odrsuw -/
theorem eodpsuw_NRV : (eodpsuw (ownerInfos K)).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨G, hG, hpos⟩ := odrsuw_NRV S ag T hT ε hnu hε q hq
  refine ⟨G, hG, ?_⟩
  rw [(eodpsuw_eq_odrsuw_of_noChance S ag T hT (GTree.hasChance_of_noUncertainty hnu) ε G q).1]
  exact hpos

/-- (NRV) for eodpsuw.t, which lies above eodpsuw -/
theorem eodpsuw_t_NRV : (eodpsuw_t K).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨G, hG, hpos⟩ := eodpsuw_NRV S ag T hT ε hnu hε q hq
  exact ⟨G, hG, hpos.trans_le (eodpsuw_le_eodpsuw_t S ag T ε G q).1⟩

/-! ### (CALb), (JFR) -/

/-- eodpsuw vanishes on trees without decision nodes of the group -/
theorem Rb_eodpsuw_eq_zero_of_noG {I : Type} [DecidableEq I] (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (h : ∀ z ∈ T.decLabels, ag z ∉ G)
    (q : Path T) : Rb_eodpsuw ownerInfo ag G ε T q = 0 := by
  unfold Rb_eodpsuw
  have e : ∀ τ (r : Res T), pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) q = 0 :=
    fun τ r => pathSum_eq_zero_of_noG ag G h _ q
  rw [pmax_congr fun τ => rmax_congr fun r => e τ r, ForwardF.rmax_const, ForwardF.pmax_const]

/-- (CALb) for eodpsuw: the group's only node is the root, so the group has complete
information and eodpsuw is odrsuw -/
theorem eodpsuw_CALb : (eodpsuw (ownerInfos K)).CALb := by
  intro I O _ S ag y child ε _ G hwf hy hno a q hq
  have hci : ∀ z, ag z ∈ G → (GTree.decision y child).countLabel z ≤ 1 := by
    intro z hz
    rw [ForwardF.countLabel_decision]
    have h0 : ((S.act y).elems.map fun c => (child c).countLabel z).sum = 0 :=
      List.sum_eq_zero fun n hn => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hn
        exact List.length_eq_zero_iff.2 (positionsWithLabel_eq_nil fun hz' => hno c z hz' hz)
    rw [h0]
    split_ifs <;> norm_num
  rw [(eodpsuw_eq_odrsuw_of_ci S ag _ hwf ε G hci _).1]
  exact odrsuw_CALb S ag y child ε G hwf hy hno a q hq

theorem eodpsuw_t_CALb : (eodpsuw_t K).CALb :=
  RF.atomClosure_CALb _ eodpsuw_CALb fun _ ag T ε _ G h q => Rb_eodpsuw_eq_zero_of_noG ag T ε G h q

theorem eodpsuw_t_CALb0 : (eodpsuw_t K).CALb0 := RF.CALb_CALb0 _ eodpsuw_t_CALb
theorem eodpsuw_CALb0 : (eodpsuw (ownerInfos K)).CALb0 := RF.CALb_CALb0 _ eodpsuw_CALb

/-- eodpsuw fails (JFR): the pair in Rock throwing gets `2`, as for odrsuw -/
theorem eodpsuw_throw_pair : (eodpsuw (ownerInfos ℚ)).Rb Examples.Throw.Sg Examples.Throw.ag
    Examples.Throw.T Examples.Throw.ε Examples.Throw.Gij Examples.Throw.v6 = 2 :=
  Examples.Throw.Rb_eodpsuw_v6_ij

theorem eodpsuw_not_JFR : ¬ (eodpsuw (ownerInfos ℚ)).JFR := by
  unfold RF.JFR
  rw [eodpsuw_throw_pair]
  norm_num

/-- so does eodpsuw.t, which lies above it -/
theorem eodpsuw_t_not_JFR : ¬ (eodpsuw_t ℚ).JFR := by
  unfold RF.JFR
  intro h
  have h2 := (eodpsuw_le_eodpsuw_t Examples.Throw.Sg Examples.Throw.ag Examples.Throw.T Examples.Throw.ε
    Examples.Throw.Gij Examples.Throw.v6).1
  rw [h, eodpsuw_throw_pair] at h2
  norm_num at h2

/-! ### Checks against the prototype on chance-straddled information sets

Values of `prototype/weighted_class.py values` / `weighted_audit.py values`
(`paper_v2/WEIGHTED_CLASS.md` §3, §4.1). -/

namespace Examples.WeightedChecks

/-- two labels with two actions each, both of agent `0` -/
abbrev Sg2 : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag2 : Sg2.Y → Fin 1 := fun _ => 0
def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-! #### The coin-split set: chance `1/4 → u1`, `3/4 → u2`, `u1 ∼ u2`; `x` harmful at `u1`,
`y` at `u2` (odrsuw `1, 1, 1`; eodpsuw `1/2, 0, 1/2`) -/

def cA : GTree Sg2 Bool K := .decision 0 ![.outcome true, .outcome false]
def cB : GTree Sg2 Bool K := .decision 0 ![.outcome false, .outcome true]
def coin : GTree Sg2 Bool K := .chance (.fin 1) ![1/4, 3/4] ![cA, cB]

def cu1 : Path (coin (K := K)) := .cons (.chn 0) .here
def co1 : Path (coin (K := K)) := .cons (.chn 0) (.cons (.dec 0) .here)
def co2 : Path (coin (K := K)) := .cons (.chn 0) (.cons (.dec 1) .here)

theorem coin_Rf_eodpsuw : (Rf_eodpsuw (K := ℚ)) ownerInfo ag2 {0} ε coin cu1 = 1/2 := by decide +kernel
theorem coin_Rb_eodpsuw_x : (Rb_eodpsuw (K := ℚ)) ownerInfo ag2 {0} ε coin co1 = 0 := by decide +kernel
theorem coin_Rb_eodpsuw_y : (Rb_eodpsuw (K := ℚ)) ownerInfo ag2 {0} ε coin co2 = 1/2 := by decide +kernel
theorem coin_Rf_odrsuw : (Rf_odrsuw (K := ℚ)) ownerInfo ag2 {0} ε coin cu1 = 1 := by decide +kernel
theorem coin_Rb_odrsuw_x : (Rb_odrsuw (K := ℚ)) ownerInfo ag2 {0} ε coin co1 = 1 := by decide +kernel

/-! #### The later set: chance `1/2, 1/2` to `u1 ∼ u2` (label `0`: `a = 0` to `z1` resp. `z2`,
`b = 1` safe); `z1 ∼ z2` (label `1`): `c = 0` safe at `z1`, harmful at `z2`, `d = 1` the
converse (odrsuw `R_f(u1) = 0`, `R_f(z1) = 1`, `R_b(a, c) = 1`; eodpsuw `1/2, 0, 1/2`) -/

def z1 : GTree Sg2 Bool K := .decision 1 ![.outcome false, .outcome true]
def z2 : GTree Sg2 Bool K := .decision 1 ![.outcome true, .outcome false]
def lu1 : GTree Sg2 Bool K := .decision 0 ![z1, .outcome false]
def lu2 : GTree Sg2 Bool K := .decision 0 ![z2, .outcome false]
def later : GTree Sg2 Bool K := .chance (.fin 1) ![1/2, 1/2] ![lu1, lu2]

def pu1 : Path (later (K := K)) := .cons (.chn 0) .here
def pz1 : Path (later (K := K)) := .cons (.chn 0) (.cons (.dec 0) .here)
def pac : Path (later (K := K)) := .cons (.chn 0) (.cons (.dec 0) (.cons (.dec 0) .here))

theorem wf_later : (later.WF (K := ℚ)) := by decide +kernel

theorem later_Rf_eodpsuw_u1 : (Rf_eodpsuw (K := ℚ)) ownerInfo ag2 {0} ε later pu1 = 1/2 := by decide +kernel
theorem later_Rf_eodpsuw_z1 : (Rf_eodpsuw (K := ℚ)) ownerInfo ag2 {0} ε later pz1 = 0 := by decide +kernel
theorem later_Rb_eodpsuw_ac : (Rb_eodpsuw (K := ℚ)) ownerInfo ag2 {0} ε later pac = 1/2 := by decide +kernel
theorem later_Rf_odrsuw_u1 : (Rf_odrsuw (K := ℚ)) ownerInfo ag2 {0} ε later pu1 = 0 := by decide +kernel
theorem later_Rf_odrsuw_z1 : (Rf_odrsuw (K := ℚ)) ownerInfo ag2 {0} ε later pz1 = 1 := by decide +kernel
theorem later_Rb_odrsuw_ac : (Rb_odrsuw (K := ℚ)) ownerInfo ag2 {0} ε later pac = 1 := by decide +kernel

/-! #### The (PAM(u)) witness of the audit (11 nodes, `G = {i, k}`): chance `1/4 → c2` (chance
`1/3` safe, `2/3 → d4`: label `k1`, `x` safe, `y` harmful), `3/4 → d7` (label `i0`: `x` safe,
`y → d9`: label `k1`, `x` harmful, `y` safe).  At "`d7: y`, `d9: x`" eodpsuw gives `7/11` (cell
`{d4: 2/11, d9: 9/11}`), odrsuw `1` -/

/-- label `0` = `i0` (agent `0` = `i`), label `1` = `k1` (agent `1` = `k`) -/
def ag3 : Sg2.Y → Fin 2 := id

def d4 : GTree Sg2 Bool K := .decision 1 ![.outcome false, .outcome true]
def d9 : GTree Sg2 Bool K := .decision 1 ![.outcome true, .outcome false]
def d7 : GTree Sg2 Bool K := .decision 0 ![.outcome false, d9]
def pam : GTree Sg2 Bool K :=
  .chance (.fin 1) ![1/4, 3/4] ![.chance (.fin 1) ![1/3, 2/3] ![.outcome false, d4], d7]

def pyx9 : (Path (K := K)) (d9 (K := K)) := .cons (.dec 0) .here
def pyx7 : (Path (K := K)) (d7 (K := K)) := .cons (.dec 1) (pyx9.cast (by rfl))
def pyx : Path (pam (K := K)) := .cons (.chn 1) (pyx7.cast (by rfl))

theorem wf_pam : (pam (K := ℚ)).WF := by decide +kernel

theorem pam_Rb_eodpsuw : (Rb_eodpsuw (K := ℚ)) ownerInfo ag3 Finset.univ ε pam pyx = 7/11 := by decide +kernel
theorem pam_Rb_odrsuw : (Rb_odrsuw (K := ℚ)) ownerInfo ag3 Finset.univ ε pam pyx = 1 := by decide +kernel

end Examples.WeightedChecks

open Examples.WeightedChecks in
/-- eodpsuw is not below odrsuw: in the later set it charges the first decision `1/2` where
odrsuw charges `0` (odrsuw instead charges the later decision, at which no action is better) -/
theorem eodpsuw_not_le_odrsuw : ¬ ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ),
    T.WF → ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      (eodpsuw (ownerInfos ℚ)).Rf S ag T ε G p ≤ (odrsuw (ownerInfos ℚ)).Rf S ag T ε G p := by
  intro h
  have := h Sg2 ag2 later wf_later ε {0} pu1
  rw [show (eodpsuw (ownerInfos ℚ)).Rf Sg2 ag2 later ε {0} pu1 = 1/2 from later_Rf_eodpsuw_u1,
    show (odrsuw (ownerInfos ℚ)).Rf Sg2 ag2 later ε {0} pu1 = 0 from later_Rf_odrsuw_u1] at this
  norm_num at this

open Examples.WeightedChecks in
/-- nor conversely (the coin-split set) -/
theorem odrsuw_not_le_eodpsuw : ¬ ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ),
    T.WF → ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      (odrsuw (ownerInfos ℚ)).Rf S ag T ε G p ≤ (eodpsuw (ownerInfos ℚ)).Rf S ag T ε G p := by
  intro h
  have := h Sg2 ag2 coin (by decide +kernel) ε {0} cu1
  rw [show (eodpsuw (ownerInfos ℚ)).Rf Sg2 ag2 coin ε {0} cu1 = 1/2 from coin_Rf_eodpsuw,
    show (odrsuw (ownerInfos ℚ)).Rf Sg2 ag2 coin ε {0} cu1 = 1 from coin_Rf_odrsuw] at this
  norm_num at this

/-! ### Renaming invariance: (OCon), (Relabel), (ULI) -/

namespace TIso

variable {S' : Sig} {O' : Type} {φ : SigHom S S'} {g : O → O'}

theorem back_inj : ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') (q₁ q₂ : Path t'),
    h.back q₁ = h.back q₂ → q₁ = q₂
  | _, _, .outcome _, .here, .here, _ => rfl
  | _, _, .decision _ _, .here, .here, _ => rfl
  | _, _, .decision _ _, .here, .cons (.dec _) _, e => by cases e
  | _, _, .decision _ _, .cons (.dec _) _, .here, e => by cases e
  | _, _, .decision _ h, .cons (.dec a) q₁, .cons (.dec b) q₂, e => by
      obtain ⟨e1, e2⟩ := Path.cons.inj e
      obtain rfl := φ.actBack_inj.1 (Step.dec.inj e1)
      exact congrArg _ (back_inj (h a) q₁ q₂ (eq_of_heq e2))
  | _, _, .ambiguity _ _, .here, .here, _ => rfl
  | _, _, .ambiguity _ _, .here, .cons (.amb _) _, e => by cases e
  | _, _, .ambiguity _ _, .cons (.amb _) _, .here, e => by cases e
  | _, _, .ambiguity _ h, .cons (.amb i) q₁, .cons (.amb j) q₂, e => by
      obtain ⟨e1, e2⟩ := Path.cons.inj e
      cases e1
      exact congrArg _ (back_inj (h i) q₁ q₂ (eq_of_heq e2))
  | _, _, .chance _ _ _, .here, .here, _ => rfl
  | _, _, .chance _ _ _, .here, .cons (.chn _) _, e => by cases e
  | _, _, .chance _ _ _, .cons (.chn _) _, .here, e => by cases e
  | _, _, .chance _ _ h, .cons (.chn i) q₁, .cons (.chn j) q₂, e => by
      obtain ⟨e1, e2⟩ := Path.cons.inj e
      cases e1
      exact congrArg _ (back_inj (h i) q₁ q₂ (eq_of_heq e2))

theorem prob_back : ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') (q : Path t'),
    (h.back q).prob = q.prob
  | _, _, .outcome _, .here => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec b) q => prob_back (h b) q
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ h, .cons (.amb i) q => prob_back (h i) q
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ p h, .cons (.chn i) q => by
      show p i * ((h i).back q).prob = p i * q.prob
      rw [prob_back (h i) q]
      rfl

theorem reachP_resFwd (π' : Profile S') :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') (r : Res t) (q : Path t'),
      Path.reachP π' (h.resFwd r) q = Path.reachP (φ.pull π') r (h.back q)
  | _, _, .outcome _, _, .here => rfl
  | _, _, .decision _ _, _, .here => rfl
  | _, _, .decision y h, r, .cons (.dec b) q => by
      have ih := reachP_resFwd π' (h b) (r (φ.actBack b)) q
      have e : decide (π' (φ.f y) = b) = decide (φ.actBack (π' (φ.f y)) = φ.actBack b) :=
        decide_eq_decide.2 φ.actBack_inj.symm
      show (decide (π' (φ.f y) = b) && Path.reachP π' ((h b).resFwd (r (φ.actBack b))) q) =
        (decide (φ.actBack (π' (φ.f y)) = φ.actBack b) &&
          Path.reachP (φ.pull π') (r (φ.actBack b)) ((h b).back q))
      rw [e, ih]
  | _, _, .ambiguity _ _, _, .here => rfl
  | _, _, .ambiguity _ h, (i, r), .cons (.amb j) q => by
      have ih := reachP_resFwd π' (h j) (r j) q
      show (decide (i = j) && Path.reachP π' ((h j).resFwd (r j)) q) =
        (decide (i = j) && Path.reachP (φ.pull π') (r j) ((h j).back q))
      rw [ih]
  | _, _, .chance _ _ _, _, .here => rfl
  | _, _, .chance _ p h, r, .cons (.chn j) q => by
      have ih := reachP_resFwd π' (h j) (r j) q
      show (decide (0 < p j) && Path.reachP π' ((h j).resFwd (r j)) q) =
        (decide (0 < p j) && Path.reachP (φ.pull π') (r j) ((h j).back q))
      rw [ih]

section values6e
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {ag' : OwnerMap S' I} (G : Group I)
  {ε : Event O} [DecidablePred ε] {ε' : Event O'} [DecidablePred ε']
  (hf : Function.Injective φ.f) (hag : ∀ y, ag' (φ.f y) = ag y) (hε : ∀ o, ε' (g o) ↔ ε o)
  {T : GTree S O K} {T' : GTree S' O' K}

include hag in
theorem pull_combine (h' τ' : Profile S') :
    φ.pull (combine ag' G h' τ') = combine ag G (φ.pull h') (φ.pull τ') := by
  funext y
  simp only [SigHom.pull, combine, hag y]
  split_ifs <;> rfl

include hf in
theorem mem_cls_back (h : TIso φ g T T') (p x : Path T') :
    x ∈ (ownerInfo : InfoModel I S' O' K).cls T' ag' G p ↔
      h.back x ∈ (ownerInfo : InfoModel I S O K).cls T ag G (h.back p) := by
  rw [mem_ownerInfo_cls_iff, mem_ownerInfo_cls_iff, (h.atPos p).label_eq, (h.atPos x).label_eq]
  refine or_congr ⟨fun e => e ▸ rfl, fun e => h.back_inj _ _ e⟩ ?_
  constructor
  · rintro ⟨y', hp, hx⟩
    cases hb : (h.back p).subtree.label? with
    | none => rw [hb] at hp; cases hp
    | some y =>
      rw [hb] at hp
      cases hb' : (h.back x).subtree.label? with
      | none => rw [hb'] at hx; cases hx
      | some z =>
        rw [hb'] at hx
        have : z = y := hf ((Option.some.inj hx).trans (Option.some.inj hp).symm)
        exact ⟨y, rfl, this ▸ rfl⟩
  · rintro ⟨y, hp, hx⟩
    exact ⟨φ.f y, by rw [hp]; rfl, by rw [hx]; rfl⟩

include hf hag in
theorem cellE_back (h : TIso φ g T T') (τ' h' : Profile S') (r : Res T) (p : Path T') :
    ((cellE ownerInfo ag' G T' τ' h' (h.resFwd r) p).map h.back).Perm
      (cellE ownerInfo ag G T (φ.pull τ') (φ.pull h') r (h.back p)) := by
  have hinj : Function.Injective h.back := fun a b e => h.back_inj a b e
  refine (List.perm_ext_iff_of_nodup ((cellE_nodup _ ag' G τ' h' _ p).map hinj)
    (cellE_nodup _ ag G _ _ r _)).2 fun x => ?_
  obtain ⟨x', rfl⟩ := h.back_surj x
  rw [List.mem_map_of_injective hinj, mem_cellE, mem_cellE, h.mem_cls_back (ag := ag) G hf p x',
    h.reachP_resFwd, pull_combine (φ := φ) G hag]

include hf hag hε in
theorem cellLike_eq (h : TIso φ g T T') (τ' h' : Profile S') (r : Res T) (p : Path T')
    (σ' : Profile S') :
    cellLike ownerInfo ag' G ε' T' τ' h' (h.resFwd r) p σ' =
      cellLike ownerInfo ag G ε T (φ.pull τ') (φ.pull h') r (h.back p) (φ.pull σ') := by
  unfold cellLike cellMass
  have hp := h.cellE_back G hf hag τ' h' r p
  have e1 : ((cellE ownerInfo ag' G T' τ' h' (h.resFwd r) p).map fun x' =>
      x'.prob * likeAt ag' G ε' σ' τ' T' (h.resFwd r) x') =
      ((cellE ownerInfo ag' G T' τ' h' (h.resFwd r) p).map h.back).map fun x =>
        x.prob * likeAt ag G ε (φ.pull σ') (φ.pull τ') T r x := by
    rw [List.map_map]
    exact List.map_congr_left fun x' _ => by
      show _ = (h.back x').prob * _
      rw [h.prob_back, h.likeAt_resFwd G hag hε]
  have e2 : ((cellE ownerInfo ag' G T' τ' h' (h.resFwd r) p).map Path.prob) =
      ((cellE ownerInfo ag' G T' τ' h' (h.resFwd r) p).map h.back).map Path.prob := by
    rw [List.map_map]
    exact List.map_congr_left fun x' _ => (h.prob_back x').symm
  rw [e1, e2, (hp.map _).sum_eq, (hp.map _).sum_eq]

include hf hag in
theorem cellE_eq_nil_iff (h : TIso φ g T T') (τ' h' : Profile S') (r : Res T) (p : Path T') :
    cellE ownerInfo ag' G T' τ' h' (h.resFwd r) p = [] ↔
      cellE ownerInfo ag G T (φ.pull τ') (φ.pull h') r (h.back p) = [] := by
  rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, ← (h.cellE_back G hf hag τ' h' r p).length_eq,
    List.length_map]

include hf hag hε in
theorem riskZ_eodpsuw_Dec_eq (h : TIso φ g T T') (τ' : Profile S') (r : Res T) (p : Path T') (y : S.Y)
    (b : S'.Act (φ.f y)) :
    riskZ_eodpsuw_Dec ownerInfo ag' G ε' T' τ' (h.resFwd r) p (φ.f y) b =
      riskZ_eodpsuw_Dec ownerInfo ag G ε T (φ.pull τ') r (h.back p) y (φ.actBack b) := by
  unfold riskZ_eodpsuw_Dec
  refine lmax_eq_of_surj _ φ.pull (fun h' _ => ?_) (fun h' hh' => ?_) (fun h₀ hh₀ => ?_)
  · rw [← pmin_comp_surj (φ.pull_surj hf), ← pmin_comp_surj (φ.pull_surj hf)]
    congr 1
    · exact pmin_congr fun σ' => by
        rw [h.cellLike_eq G hf hag hε, φ.pull_update hf]
    · exact pmin_congr fun σ' => h.cellLike_eq G hf hag hε τ' h' r p σ'
  · rw [mem_pastsE] at hh' ⊢
    exact fun e => hh' ((h.cellE_eq_nil_iff G hf hag τ' h' r p).2 e)
  · obtain ⟨h', rfl⟩ := φ.pull_surj hf h₀
    rw [mem_pastsE] at hh₀
    exact ⟨h', (mem_pastsE _ ag' G).2 fun e => hh₀ ((h.cellE_eq_nil_iff G hf hag τ' h' r p).1 e), rfl⟩

include hf hag hε in
theorem riskZ_eodpsuw_eq (h : TIso φ g T T') (τ' : Profile S') (r : Res T) (p : Path T')
    (s : Step p.subtree) :
    riskZ_eodpsuw ownerInfo ag' G ε' T' τ' (h.resFwd r) p s =
      riskZ_eodpsuw ownerInfo ag G ε T (φ.pull τ') r (h.back p) ((h.atPos p).stepBack s) := by
  rcases (h.atPos p).actAt_stepBack s with ⟨h1, h2⟩ | ⟨y, b, h1, h2, -⟩
  · rw [riskZ_eodpsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h1,
      riskZ_eodpsuw_eq_zero_of_actAt_none _ _ _ _ _ _ _ _ h2]
  · rw [riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ h1, riskZ_eodpsuw_eq_dec _ _ _ _ _ _ _ _ h2]
    exact h.riskZ_eodpsuw_Dec_eq G hf hag hε τ' r p y b

include hf hag hε in
theorem Rb_eodpsuw_eq (h : TIso φ g T T') (q : Path T') :
    Rb_eodpsuw ownerInfo ag' G ε' T' q = Rb_eodpsuw ownerInfo ag G ε T (h.back q) := by
  unfold Rb_eodpsuw
  exact h.pmax_rmax_eq hf _ _ fun τ' r =>
    h.pathSum_eq G hag _ _ (fun x s _ => h.riskZ_eodpsuw_eq G hf hag hε τ' r x s) q

include hf hag hε in
theorem rho_eodpsuw_eq (h : TIso φ g T T') (p : Path T') (s : Step p.subtree) :
    rho_eodpsuw ownerInfo ag' G ε' T' p s = rho_eodpsuw ownerInfo ag G ε T (h.back p) ((h.atPos p).stepBack s) := by
  unfold rho_eodpsuw
  exact h.pmax_rmax_eq hf _ _ fun τ' r => h.riskZ_eodpsuw_eq G hf hag hε τ' r p s

include hf hag hε in
theorem Rf_eodpsuw_eq (h : TIso φ g T T') (q : Path T') :
    Rf_eodpsuw ownerInfo ag' G ε' T' q = Rf_eodpsuw ownerInfo ag G ε T (h.back q) :=
  h.stepMax_eq _ _ q fun s => h.rho_eodpsuw_eq G hf hag hε q s

end values6e

end TIso

/-- eodpsuw is invariant under renaming labels, actions and outcomes -/
theorem eodpsuw_IsoInv : (eodpsuw (ownerInfos K)).IsoInv := fun _ _ _ hf _ _ _ hag _ _ h _ _ _ _ _ hε G q =>
  ⟨h.Rb_eodpsuw_eq G hf hag hε q, h.Rf_eodpsuw_eq G hf hag hε q⟩

theorem eodpsuw_OCon : (eodpsuw (ownerInfos K)).OCon := eodpsuw_IsoInv.OCon
theorem eodpsuw_Relabel : (eodpsuw (ownerInfos K)).Relabel := eodpsuw_IsoInv.Relabel
theorem eodpsuw_ULI : (eodpsuw (ownerInfos K)).ULI := eodpsuw_IsoInv.ULI

theorem eodpsuw_t_IsoInv : (eodpsuw_t K).IsoInv := RF.atomClosure_IsoInv eodpsuw_IsoInv
theorem eodpsuw_t_OCon : (eodpsuw_t K).OCon := eodpsuw_t_IsoInv.OCon
theorem eodpsuw_t_Relabel : (eodpsuw_t K).Relabel := eodpsuw_t_IsoInv.Relabel
theorem eodpsuw_t_ULI : (eodpsuw_t K).ULI := eodpsuw_t_IsoInv.ULI

/-- eodpsuw depends on the assignment only through membership at the labels occurring in the
tree (restrict the signature to those labels) -/
theorem eodpsuw_occOnly : (eodpsuw (ownerInfos K)).OccOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' hm p
  have h := TIso.restrictTo T.decLabels T fun _ hz => hz
  have hf : Function.Injective (S.restrictHom T.decLabels).f := Subtype.val_injective
  have k := eodpsuw_ownOnly (S.restrict T.decLabels) (ag ∘ Subtype.val) (ag' ∘ Subtype.val)
    (T.restrictTo T.decLabels fun _ hz => hz) ε G G' (fun y => hm y.1 y.2) (h.back p)
  refine ⟨?_, ?_⟩
  · show Rb_eodpsuw ownerInfo ag G ε T p = Rb_eodpsuw ownerInfo ag' G' ε T p
    rw [h.Rb_eodpsuw_eq (ag := ag ∘ Subtype.val) G hf (fun _ => rfl) (fun _ => Iff.rfl) p,
      h.Rb_eodpsuw_eq (ag := ag' ∘ Subtype.val) G' hf (fun _ => rfl) (fun _ => Iff.rfl) p]
    exact k.1
  · show Rf_eodpsuw ownerInfo ag G ε T p = Rf_eodpsuw ownerInfo ag' G' ε T p
    rw [h.Rf_eodpsuw_eq (ag := ag ∘ Subtype.val) G hf (fun _ => rfl) (fun _ => Iff.rfl) p,
      h.Rf_eodpsuw_eq (ag := ag' ∘ Subtype.val) G' hf (fun _ => rfl) (fun _ => Iff.rfl) p]
    exact k.2


/-! ### (IOAci) for eodpsuw and eodpsuw.t

As for variant 6 (`Results/IOA_odrsuw.lean`): a scenario `(τ', (i, r'))` of the new tree (the
former decision node of the non-member resolved to `i`) corresponds to `(update τ' y i, r')`
of the old tree, and `(τ, r)` to `(τ, (τ y, r))`.  For the weighted class the correspondence
must also transport reachability under every full profile `combine h τ` (own past `h`), and
the back map is injective and keeps path probabilities, so cells correspond one to one. -/

section ioa

theorem Path.reachP_congr_labels {π π' : Profile S} :
    ∀ {t : GTree S O K}, (∀ y, Occ y t → π y = π' y) → ∀ (r : Res t) (q : Path t),
      Path.reachP π r q = Path.reachP π' r q
  | _, _, _, .here => rfl
  | .decision y child, h, r, .cons (.dec a) q => by
      show (decide (π y = a) && Path.reachP π (r a) q) = (decide (π' y = a) && Path.reachP π' (r a) q)
      rw [h y Occ.decision_self]
      exact congrArg (decide (π' y = a) && ·)
        (Path.reachP_congr_labels (t := child a) (fun z hz => h z (Occ.of_step (.dec a) hz)) (r a) q)
  | .ambiguity _ child, h, (i, r), .cons (.amb j) q => by
      show (decide (i = j) && Path.reachP π (r j) q) = (decide (i = j) && Path.reachP π' (r j) q)
      exact congrArg (decide (i = j) && ·)
        (Path.reachP_congr_labels (t := child j) (fun z hz => h z (Occ.of_step (.amb j) hz)) (r j) q)
  | .chance _ p child, h, r, .cons (.chn j) q => by
      show (decide (0 < p j) && Path.reachP π (r j) q) = (decide (0 < p j) && Path.reachP π' (r j) q)
      exact congrArg (decide (0 < p j) && ·)
        (Path.reachP_congr_labels (t := child j) (fun z hz => h z (Occ.of_step (.chn j) hz)) (r j) q)

/-- the back map of a derivation is injective if the local back maps are -/
theorem Ctx.back_inj' {L : GTree S O K → GTree S O K → Type}
    (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)
    (hinj : ∀ {t t'} (l : L t t') (q₁ q₂ : Path t'), bk l q₁ = bk l q₂ → q₁ = q₂) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T') (q₁ q₂ : Path T'),
      h.back bk q₁ = h.back bk q₂ → q₁ = q₂
  | _, _, .outcome _, .here, .here, _ => rfl
  | _, _, .here l, q₁, q₂, e => hinj l q₁ q₂ e
  | _, _, .decision _ _, .here, .here, _ => rfl
  | _, _, .decision _ _, .here, .cons (.dec _) _, e => by cases e
  | _, _, .decision _ _, .cons (.dec _) _, .here, e => by cases e
  | _, _, .decision _ hc, .cons (.dec a) q₁, .cons (.dec b) q₂, e => by
      obtain ⟨e1, e2⟩ := Path.cons.inj e
      have hab : a = b := Step.dec.inj e1
      subst hab
      exact congrArg _ (Ctx.back_inj' bk hinj (hc a) q₁ q₂ (eq_of_heq e2))
  | _, _, .ambiguity _ _, .here, .here, _ => rfl
  | _, _, .ambiguity _ _, .here, .cons (.amb _) _, e => by cases e
  | _, _, .ambiguity _ _, .cons (.amb _) _, .here, e => by cases e
  | _, _, .ambiguity _ hc, .cons (.amb i) q₁, .cons (.amb j) q₂, e => by
      obtain ⟨e1, e2⟩ := Path.cons.inj e
      cases e1
      exact congrArg _ (Ctx.back_inj' bk hinj (hc i) q₁ q₂ (eq_of_heq e2))
  | _, _, .chance _ _ _, .here, .here, _ => rfl
  | _, _, .chance _ _ _, .here, .cons (.chn _) _, e => by cases e
  | _, _, .chance _ _ _, .cons (.chn _) _, .here, e => by cases e
  | _, _, .chance _ _ hc, .cons (.chn i) q₁, .cons (.chn j) q₂, e => by
      obtain ⟨e1, e2⟩ := Path.cons.inj e
      cases e1
      exact congrArg _ (Ctx.back_inj' bk hinj (hc i) q₁ q₂ (eq_of_heq e2))

/-- the back map of a derivation keeps path probabilities if the local back maps do -/
theorem Ctx.back_prob {L : GTree S O K → GTree S O K → Type}
    (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)
    (hprob : ∀ {t t'} (l : L t t') (q : Path t'), (bk l q).prob = q.prob) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T') (q : Path T'), (h.back bk q).prob = q.prob
  | _, _, .outcome _, .here => rfl
  | _, _, .here l, q => hprob l q
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ hc, .cons (.dec b) q => Ctx.back_prob bk hprob (hc b) q
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ hc, .cons (.amb i) q => Ctx.back_prob bk hprob (hc i) q
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ p hc, .cons (.chn i) q => by
      show p i * ((hc i).back bk q).prob = p i * q.prob
      rw [Ctx.back_prob bk hprob (hc i) q]
      rfl

theorem IOA.bk_inj' : ∀ {t t' : GTree S O K} (l : IOA t t') (q₁ q₂ : Path t'),
    IOA.bk l q₁ = IOA.bk l q₂ → q₁ = q₂
  | _, _, .toAmb _ _, .here, .here, _ => rfl
  | _, _, .toAmb _ _, .here, .cons (.amb _) _, e => by cases e
  | _, _, .toAmb _ _, .cons (.amb _) _, .here, e => by cases e
  | _, _, .toAmb y child, .cons (.amb a) q₁, .cons (.amb b) q₂, e => by
      have e' : Path.cons (t := .decision y child) (.dec a) q₁ = .cons (.dec b) q₂ := e
      obtain ⟨e1, e2⟩ := Path.cons.inj e'
      have hab : a = b := Step.dec.inj e1
      subst hab
      exact congrArg _ (eq_of_heq e2)

theorem IOA.bk_prob' : ∀ {t t' : GTree S O K} (l : IOA t t') (q : Path t'), (IOA.bk l q).prob = q.prob
  | _, _, .toAmb _ _, .here => rfl
  | _, _, .toAmb _ _, .cons (.amb _) _ => rfl

variable [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem combine_congr_labels {t : GTree S O K} {τ τ' : Profile S} (h : ∀ y, Occ y t → τ y = τ' y)
    (π : Profile S) : ∀ y, Occ y t → combine ag G π τ y = combine ag G π τ' y := fun y hy => by
  simp only [combine]
  rw [h y hy]

section corr2
variable {T T' : GTree S O K} (f : Path T' → Path T) (P : S.Y → Prop)

/-- the scenario `(τ', r')` of the new tree and `(τ, r)` of the old tree correspond for the
weighted class: likelihoods agree at the reachable positions, and reachability under every own
past is transported in both directions -/
structure ScenCorrE2 (τ : Profile S) (r : Res T) (τ' : Profile S) (r' : Res T') : Prop where
  pos : ∀ (σ : Profile S) (q' : Path T'), Path.reachable ag G τ' r' q' = true →
    likeAt ag G ε σ τ' T' r' q' = likeAt ag G ε σ τ T r (f q')
  reachH : ∀ (h : Profile S) (q' : Path T'), Path.reachP (combine ag G h τ') r' q' = true →
    Path.reachP (combine ag G h τ) r (f q') = true
  surjH : ∀ (h : Profile S) (q : Path T) (y : S.Y), P y → q.subtree.label? = some y →
    Path.reachP (combine ag G h τ) r q = true →
    ∃ q' : Path T', f q' = q ∧ q'.subtree.label? = some y ∧
      Path.reachP (combine ag G h τ') r' q' = true

variable {ag G ε f P}
variable {M M' : S.Y → Prop} (hs : SimSpecIM ag G ε f M M') (hP : ∀ y, Occ y T' → P y)
  (hinj : ∀ q₁ q₂ : Path T', f q₁ = f q₂ → q₁ = q₂) (hprob : ∀ q', (f q').prob = q'.prob)
include hs hP hinj

theorem ScenCorrE2.cellE_perm {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorrE2 ag G ε f P τ r τ' r') (q' : Path T') {y : S.Y}
    (hq' : q'.subtree.label? = some y) (h : Profile S) :
    ((cellE ownerInfo ag G T' τ' h r' q').map f).Perm (cellE ownerInfo ag G T τ h r (f q')) := by
  refine (List.perm_ext_iff_of_nodup ((cellE_nodup _ ag G τ' h r' q').map fun a b e => hinj a b e)
    (cellE_nodup _ ag G τ h r _)).2 fun x => ?_
  rw [List.mem_map, mem_cellE]
  constructor
  · rintro ⟨x', hx', rfl⟩
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx'
    exact ⟨(ownerInfo_mem_cls ag G (hs.lab q' y hq') _).2
      (hs.lab x' y ((ownerInfo_mem_cls ag G hq' x').1 h1)), hc.reachH h x' h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨x', hb, hl, hr⟩ := hc.surjH h x y (hP y ⟨q', hq'⟩)
      ((ownerInfo_mem_cls ag G (hs.lab q' y hq') x).1 h1) h2
    exact ⟨x', (mem_cellE ownerInfo ag G).2 ⟨(ownerInfo_mem_cls ag G hq' x').2 hl, hr⟩, hb⟩

include hprob in
theorem ScenCorrE2.cellLike_eq {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorrE2 ag G ε f P τ r τ' r') (q' : Path T') {y : S.Y}
    (hq' : q'.subtree.label? = some y) (h σ : Profile S) :
    cellLike ownerInfo ag G ε T' τ' h r' q' σ = cellLike ownerInfo ag G ε T τ h r (f q') σ := by
  have hp := hc.cellE_perm hs hP hinj q' hq' h
  unfold cellLike cellMass
  have e1 : ((cellE ownerInfo ag G T' τ' h r' q').map fun x' =>
      x'.prob * likeAt ag G ε σ τ' T' r' x') =
      ((cellE ownerInfo ag G T' τ' h r' q').map f).map fun x =>
        x.prob * likeAt ag G ε σ τ T r x := by
    rw [List.map_map]
    exact List.map_congr_left fun x' hx' => by
      show _ = (f x').prob * _
      rw [hprob, hc.pos σ x' (Path.reachable_of_reachP ag G τ' h r' x'
        ((mem_cellE ownerInfo ag G).1 hx').2)]
  have e2 : (cellE ownerInfo ag G T' τ' h r' q').map Path.prob =
      ((cellE ownerInfo ag G T' τ' h r' q').map f).map Path.prob := by
    rw [List.map_map]
    exact List.map_congr_left fun x' _ => (hprob x').symm
  rw [e1, e2, (hp.map _).sum_eq, (hp.map _).sum_eq]

theorem ScenCorrE2.pastsE_eq {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorrE2 ag G ε f P τ r τ' r') (q' : Path T') {y : S.Y}
    (hq' : q'.subtree.label? = some y) :
    pastsE ownerInfo ag G T' τ' r' q' = pastsE ownerInfo ag G T τ r (f q') := by
  unfold pastsE
  refine List.filter_congr fun h _ => ?_
  rw [← (hc.cellE_perm hs hP hinj q' hq' h).isEmpty_eq, List.isEmpty_map]

include hprob in
theorem ScenCorrE2.riskZ_eodpsuw_Dec_eq {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorrE2 ag G ε f P τ r τ' r') (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z) (y : S.Y) (a : S.Act y) :
    riskZ_eodpsuw_Dec ownerInfo ag G ε T' τ' r' q' y a = riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (f q') y a := by
  unfold riskZ_eodpsuw_Dec
  rw [hc.pastsE_eq hs hP hinj q' hq']
  exact lmax_congr _ fun h _ => by
    rw [pmin_congr fun σ => hc.cellLike_eq hs hP hinj hprob q' hq' h _,
      pmin_congr fun σ => hc.cellLike_eq hs hP hinj hprob q' hq' h σ]

include hprob in
theorem ScenCorrE2.pathSum_eq {τ : Profile S} {r : Res T} {τ' : Profile S} {r' : Res T'}
    (hc : ScenCorrE2 ag G ε f P τ r τ' r') (q' : Path T') :
    pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ' r') q' =
      pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) (f q') := by
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_eodpsuw_eq_zero_of_single ownerInfo ag G ε τ r q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  rw [riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ r _ s hs1, riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ' r' q' s' hs2]
  exact (hc.riskZ_eodpsuw_Dec_eq hs hP hinj hprob q' hy y a).symm

variable (H1 : ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
    ScenCorrE2 ag G ε f P τ r τ' r')
  (H2 : ∀ (τ : Profile S) (r : Res T), ∃ (τ' : Profile S) (r' : Res T'),
    ScenCorrE2 ag G ε f P τ r τ' r')
include hprob H1 H2

theorem Rb_eodpsuw_eq_of_corr2 (q' : Path T') :
    Rb_eodpsuw ownerInfo ag G ε T' q' = Rb_eodpsuw ownerInfo ag G ε T (f q') := by
  unfold Rb_eodpsuw
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    obtain ⟨τ, r, hc⟩ := H1 τ' r'
    rw [hc.pathSum_eq hs hP hinj hprob q']
    exact le_pmax_rmax (fun τ r => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) (f q')) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨τ', r', hc⟩ := H2 τ r
    rw [← hc.pathSum_eq hs hP hinj hprob q']
    exact le_pmax_rmax (fun τ r' => pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') q') τ' r'

theorem rho_eodpsuw_Dec_eq_of_corr2 (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z)
    (y : S.Y) (a : S.Act y) :
    rho_eodpsuw_Dec ownerInfo ag G ε q' y a = rho_eodpsuw_Dec ownerInfo ag G ε (f q') y a := by
  unfold rho_eodpsuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    obtain ⟨τ, r, hc⟩ := H1 τ' r'
    rw [hc.riskZ_eodpsuw_Dec_eq hs hP hinj hprob q' hq' y a]
    exact le_pmax_rmax (fun τ r => riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (f q') y a) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨τ', r', hc⟩ := H2 τ r
    rw [← hc.riskZ_eodpsuw_Dec_eq hs hP hinj hprob q' hq' y a]
    exact le_pmax_rmax (fun τ r' => riskZ_eodpsuw_Dec ownerInfo ag G ε T' τ r' q' y a) τ' r'

theorem Rf_eodpsuw_eq_of_corr2 (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodpsuw ownerInfo ag G ε T' q' = Rf_eodpsuw ownerInfo ag G ε T (f q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_eodpsuw_eq_lmax ownerInfo ag G ε q' hz, Rf_eodpsuw_eq_lmax ownerInfo ag G ε (f q') (hs.lab q' z hz)]
  exact lmax_congr _ fun a _ => rho_eodpsuw_Dec_eq_of_corr2 hs hP hinj hprob H1 H2 q' hz z a

end corr2

/-! #### Lifting along derivations, with profile changes at the rewritten labels -/

/-- every scenario of the new tree has a corresponding scenario of the old tree, with the
others' profile changed only at `M`-labels occurring in the old tree -/
def GCorrME (M P : S.Y → Prop) {T T' : GTree S O K} (f : Path T' → Path T) : Prop :=
  ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
    (∀ y, τ y ≠ τ' y → M y ∧ Occ y T) ∧ ScenCorrE2 ag G ε f P τ r τ' r'

/-- the converse, with the same others' profile -/
def GCorrE' (P : S.Y → Prop) {T T' : GTree S O K} (f : Path T' → Path T) : Prop :=
  ∀ (τ : Profile S) (r : Res T), ∃ r' : Res T', ScenCorrE2 ag G ε f P τ r τ r'

variable {L : GTree S O K → GTree S O K → Type}
  (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)

theorem Ctx.gcorrME (hroot : ∀ {t t' : GTree S O K} (l : L t t'), bk l .here = .here)
    (M P : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        GCorrME ag G ε M P (bk l)) →
      T.WF → UniqM M T → GCorrME ag G ε M P (h.back bk)
  | _, _, .outcome o, _, _, _ => fun τ' r' =>
      ⟨τ', (), fun _ h => absurd rfl h,
        { pos := fun σ q' _ => by
            cases q' with
            | here => rfl
            | cons s _ => cases s
          reachH := fun _ q' _ => by
            cases q' with
            | here => rfl
            | cons s _ => cases s
          surjH := fun _ q y _ hy _ => by
            cases q with
            | here => simp [GTree.label?] at hy
            | cons s _ => cases s }⟩
  | _, _, .here l, hL, hwf, hU => hL l List.mem_cons_self hwf hU
  | _, _, .decision y hc, hL, hwf, hU => fun τ' r' => by
      choose τ r hτ hl using fun a => Ctx.gcorrME hroot M P (hc a)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩)) (hwf.decision a)
        (hU.step (.dec a)) τ' (r' a)
      obtain ⟨τ₀, h₁, h₂⟩ := exists_combine_profile _ M τ' τ hτ (fun i j y' hM hi hj => by
        obtain ⟨q, hq⟩ := hi
        obtain ⟨q', hq'⟩ := hj
        have := hU y' hM (.cons (.dec i) q) (.cons (.dec j) q') hq hq'
        exact Step.dec.inj (Path.cons.inj this).1)
      have hy : τ₀ y = τ' y := by
        by_contra hne
        obtain ⟨hM, a, q, hq⟩ := h₁ y hne
        have := hU y hM .here (.cons (.dec a) q) rfl hq
        cases this
      have hre : ∀ (a : S.Act y) (π : Profile S) (r : Res _) (q : Path _),
          Path.reachP (combine ag G π (τ a)) r q = Path.reachP (combine ag G π τ₀) r q :=
        fun a π r q => Path.reachP_congr_labels
          (combine_congr_labels ag G (fun z hz => (h₂ a z hz).symm) π) r q
      have hcy : ∀ π : Profile S, combine ag G π τ₀ y = combine ag G π τ' y := fun π => by
        simp only [combine, hy]
      refine ⟨τ₀, fun a => r a, fun y' hy' => ?_, ⟨fun σ q' hq' => ?_, fun π q' hq' => ?_,
        fun π q z hP hz hq => ?_⟩⟩
      · obtain ⟨hM, a, ha⟩ := h₁ y' hy'
        exact ⟨hM, Occ.of_step (.dec a) ha⟩
      · cases q' with
        | here =>
          show like ag G ε σ τ' (.decision y _) r' = like ag G ε σ τ₀ (.decision y _) (fun a => r a)
          simp only [like]
          rw [hy]
          generalize (if ag y ∈ G then σ y else τ' y) = a
          have := (hl a).pos σ .here rfl
          rw [likeAt_here, Ctx.back_here bk hroot, likeAt_here] at this
          exact this.trans (like_congr_labels ag G ε _ (fun y hy => ⟨rfl, (h₂ a y hy).symm⟩) _)
        | cons s q' =>
          cases s with
          | dec b =>
            obtain ⟨-, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            exact ((hl b).pos σ q' hq').trans
              (likeAt_congr_labels ag G ε _ (fun y hy => ⟨rfl, (h₂ b y hy).symm⟩) _ _)
      · cases q' with
        | here => rfl
        | cons s q' =>
          cases s with
          | dec b =>
            obtain ⟨h1, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
            · rw [hcy]; exact h1
            · exact (hre b π (r b) _).symm.trans ((hl b).reachH π q' hq')
      · cases q with
        | here => exact ⟨.here, rfl, hz, rfl⟩
        | cons s q₁ =>
          cases s with
          | dec b =>
            obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
            obtain ⟨q', hq'b, hq'y, hq'r⟩ := (hl b).surjH π q₁ z hP hz ((hre b π (r b) q₁).trans hq)
            have h1' : decide (combine ag G π τ' y = b) = true := by rw [← hcy]; exact h1
            exact ⟨.cons (.dec b) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1', hq'r⟩⟩
  | _, _, .ambiguity κ hc, hL, hwf, hU => fun τ' r' => by
      obtain ⟨i, r'⟩ := r'
      choose τ r hτ hl using fun j => Ctx.gcorrME hroot M P (hc j)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.ambiguity j)
        (hU.step (.amb j)) τ' (r' j)
      obtain ⟨τ₀, h₁, h₂⟩ := exists_combine_profile _ M τ' τ hτ (fun i j y' hM hi hj => by
        obtain ⟨q, hq⟩ := hi
        obtain ⟨q', hq'⟩ := hj
        have := hU y' hM (.cons (.amb i) q) (.cons (.amb j) q') hq hq'
        exact Step.amb.inj (Path.cons.inj this).1)
      have hre : ∀ (j : κ.T) (π : Profile S) (r : Res _) (q : Path _),
          Path.reachP (combine ag G π (τ j)) r q = Path.reachP (combine ag G π τ₀) r q :=
        fun j π r q => Path.reachP_congr_labels
          (combine_congr_labels ag G (fun z hz => (h₂ j z hz).symm) π) r q
      refine ⟨τ₀, (i, fun j => r j), fun y' hy' => ?_, ⟨fun σ q' hq' => ?_, fun π q' hq' => ?_,
        fun π q z hP hz hq => ?_⟩⟩
      · obtain ⟨hM, j, hj⟩ := h₁ y' hy'
        exact ⟨hM, Occ.of_step (.amb j) hj⟩
      · cases q' with
        | here =>
          show like ag G ε σ τ' (.ambiguity κ _) (i, r') =
            like ag G ε σ τ₀ (.ambiguity κ _) (i, fun j => r j)
          simp only [like]
          have := (hl i).pos σ .here rfl
          rw [likeAt_here, Ctx.back_here bk hroot, likeAt_here] at this
          exact this.trans (like_congr_labels ag G ε _ (fun y hy => ⟨rfl, (h₂ i y hy).symm⟩) _)
        | cons s q' =>
          cases s with
          | amb j =>
            obtain ⟨-, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            exact ((hl j).pos σ q' hq').trans
              (likeAt_congr_labels ag G ε _ (fun y hy => ⟨rfl, (h₂ j y hy).symm⟩) _ _)
      · cases q' with
        | here => rfl
        | cons s q' =>
          cases s with
          | amb j =>
            obtain ⟨h1, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            exact (Bool.and_eq_true _ _).mpr ⟨h1, (hre j π (r j) _).symm.trans ((hl j).reachH π q' hq')⟩
      · cases q with
        | here => simp [GTree.label?] at hz
        | cons s q₁ =>
          cases s with
          | amb j =>
            obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
            obtain ⟨q', hq'b, hq'y, hq'r⟩ := (hl j).surjH π q₁ z hP hz ((hre j π (r j) q₁).trans hq)
            exact ⟨.cons (.amb j) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1, hq'r⟩⟩
  | _, _, .chance κ p hc, hL, hwf, hU => fun τ' r' => by
      choose τ r hτ hl using fun j => Ctx.gcorrME hroot M P (hc j)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.chance.2.2 j)
        (hU.step (.chn j)) τ' (r' j)
      obtain ⟨τ₀, h₁, h₂⟩ := exists_combine_profile _ M τ' τ hτ (fun i j y' hM hi hj => by
        obtain ⟨q, hq⟩ := hi
        obtain ⟨q', hq'⟩ := hj
        have := hU y' hM (.cons (.chn i) q) (.cons (.chn j) q') hq hq'
        exact Step.chn.inj (Path.cons.inj this).1)
      have hre : ∀ (j : κ.T) (π : Profile S) (r : Res _) (q : Path _),
          Path.reachP (combine ag G π (τ j)) r q = Path.reachP (combine ag G π τ₀) r q :=
        fun j π r q => Path.reachP_congr_labels
          (combine_congr_labels ag G (fun z hz => (h₂ j z hz).symm) π) r q
      refine ⟨τ₀, fun j => r j, fun y' hy' => ?_, ⟨fun σ q' hq' => ?_, fun π q' hq' => ?_,
        fun π q z hP hz hq => ?_⟩⟩
      · obtain ⟨hM, j, hj⟩ := h₁ y' hy'
        exact ⟨hM, Occ.of_step (.chn j) hj⟩
      · cases q' with
        | here =>
          show like ag G ε σ τ' (.chance κ p _) r' = like ag G ε σ τ₀ (.chance κ p _) (fun j => r j)
          simp only [like]
          congr 1
          refine List.map_congr_left fun j _ => ?_
          have := (hl j).pos σ .here rfl
          rw [likeAt_here, Ctx.back_here bk hroot, likeAt_here] at this
          rw [this, like_congr_labels ag G ε _ (fun y hy => ⟨rfl, (h₂ j y hy).symm⟩) (r j)]
        | cons s q' =>
          cases s with
          | chn j =>
            obtain ⟨-, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            exact ((hl j).pos σ q' hq').trans
              (likeAt_congr_labels ag G ε _ (fun y hy => ⟨rfl, (h₂ j y hy).symm⟩) _ _)
      · cases q' with
        | here => rfl
        | cons s q' =>
          cases s with
          | chn j =>
            obtain ⟨h1, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            exact (Bool.and_eq_true _ _).mpr ⟨h1, (hre j π (r j) _).symm.trans ((hl j).reachH π q' hq')⟩
      · cases q with
        | here => simp [GTree.label?] at hz
        | cons s q₁ =>
          cases s with
          | chn j =>
            obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
            obtain ⟨q', hq'b, hq'y, hq'r⟩ := (hl j).surjH π q₁ z hP hz ((hre j π (r j) q₁).trans hq)
            exact ⟨.cons (.chn j) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1, hq'r⟩⟩

theorem Ctx.gcorrE' (hroot : ∀ {t t' : GTree S O K} (l : L t t'), bk l .here = .here)
    (P : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → GCorrE' ag G ε P (bk l)) →
      GCorrE' ag G ε P (h.back bk)
  | _, _, .outcome o, _ => fun τ r =>
      ⟨(),
        { pos := fun σ q' _ => by
            cases q' with
            | here => rfl
            | cons s _ => cases s
          reachH := fun _ q' _ => by
            cases q' with
            | here => rfl
            | cons s _ => cases s
          surjH := fun _ q y _ hy _ => by
            cases q with
            | here => simp [GTree.label?] at hy
            | cons s _ => cases s }⟩
  | _, _, .here l, hL => hL l List.mem_cons_self
  | _, _, .decision y hc, hL => fun τ r => by
      choose r' hl using fun a => Ctx.gcorrE' hroot P (hc a)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩)) τ (r a)
      refine ⟨fun a => r' a, ⟨fun σ q' hq' => ?_, fun π q' hq' => ?_, fun π q z hP hz hq => ?_⟩⟩
      · cases q' with
        | here =>
          show like ag G ε σ τ (.decision y _) (fun a => r' a) = like ag G ε σ τ (.decision y _) r
          simp only [like]
          generalize (if ag y ∈ G then σ y else τ y) = a
          exact (likeAt_here ag G ε σ τ _ (r' a)).symm.trans (((hl a).pos σ .here rfl).trans
            (by rw [Ctx.back_here bk hroot]; exact likeAt_here ag G ε σ τ _ (r a)))
        | cons s q' =>
          cases s with
          | dec b =>
            obtain ⟨-, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            exact (hl b).pos σ q' hq'
      · cases q' with
        | here => rfl
        | cons s q' =>
          cases s with
          | dec b =>
            obtain ⟨h1, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            exact (Bool.and_eq_true _ _).mpr ⟨h1, (hl b).reachH π q' hq'⟩
      · cases q with
        | here => exact ⟨.here, rfl, hz, rfl⟩
        | cons s q₁ =>
          cases s with
          | dec b =>
            obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
            obtain ⟨q', hq'b, hq'y, hq'r⟩ := (hl b).surjH π q₁ z hP hz hq
            exact ⟨.cons (.dec b) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1, hq'r⟩⟩
  | _, _, .ambiguity κ hc, hL => fun τ r => by
      obtain ⟨i, r⟩ := r
      choose r' hl using fun j => Ctx.gcorrE' hroot P (hc j)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) τ (r j)
      refine ⟨(i, fun j => r' j), ⟨fun σ q' hq' => ?_, fun π q' hq' => ?_, fun π q z hP hz hq => ?_⟩⟩
      · cases q' with
        | here =>
          show like ag G ε σ τ (.ambiguity κ _) (i, fun j => r' j) =
            like ag G ε σ τ (.ambiguity κ _) (i, r)
          simp only [like]
          exact (likeAt_here ag G ε σ τ _ (r' i)).symm.trans (((hl i).pos σ .here rfl).trans
            (by rw [Ctx.back_here bk hroot]; exact likeAt_here ag G ε σ τ _ (r i)))
        | cons s q' =>
          cases s with
          | amb j =>
            obtain ⟨-, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            exact (hl j).pos σ q' hq'
      · cases q' with
        | here => rfl
        | cons s q' =>
          cases s with
          | amb j =>
            obtain ⟨h1, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            exact (Bool.and_eq_true _ _).mpr ⟨h1, (hl j).reachH π q' hq'⟩
      · cases q with
        | here => simp [GTree.label?] at hz
        | cons s q₁ =>
          cases s with
          | amb j =>
            obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
            obtain ⟨q', hq'b, hq'y, hq'r⟩ := (hl j).surjH π q₁ z hP hz hq
            exact ⟨.cons (.amb j) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1, hq'r⟩⟩
  | _, _, .chance κ p hc, hL => fun τ r => by
      choose r' hl using fun j => Ctx.gcorrE' hroot P (hc j)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) τ (r j)
      refine ⟨fun j => r' j, ⟨fun σ q' hq' => ?_, fun π q' hq' => ?_, fun π q z hP hz hq => ?_⟩⟩
      · cases q' with
        | here =>
          show like ag G ε σ τ (.chance κ p _) (fun j => r' j) = like ag G ε σ τ (.chance κ p _) r
          simp only [like]
          congr 1
          refine List.map_congr_left fun j _ => ?_
          exact congrArg (p j * ·) ((likeAt_here ag G ε σ τ _ (r' j)).symm.trans
            (((hl j).pos σ .here rfl).trans
              (by rw [Ctx.back_here bk hroot]; exact likeAt_here ag G ε σ τ _ (r j))))
        | cons s q' =>
          cases s with
          | chn j =>
            obtain ⟨-, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            exact (hl j).pos σ q' hq'
      · cases q' with
        | here => rfl
        | cons s q' =>
          cases s with
          | chn j =>
            obtain ⟨h1, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            exact (Bool.and_eq_true _ _).mpr ⟨h1, (hl j).reachH π q' hq'⟩
      · cases q with
        | here => simp [GTree.label?] at hz
        | cons s q₁ =>
          cases s with
          | chn j =>
            obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
            obtain ⟨q', hq'b, hq'y, hq'r⟩ := (hl j).surjH π q₁ z hP hz hq
            exact ⟨.cons (.chn j) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1, hq'r⟩⟩

/-! #### The local correspondences of (IOAci) -/

theorem IOA.gcorrME_local {t t' : GTree S O K} (l : IOA t t') (M P : S.Y → Prop) (hM : M l.label)
    (hP : ¬ P l.label) (hG : ag l.label ∉ G) (hwf : t.WF) : GCorrME ag G ε M P (IOA.bk l) := by
  cases l with
  | toAmb y child =>
    rintro τ' ⟨i, r'⟩
    have hG' : ag y ∉ G := hG
    have hP' : ¬ P y := hP
    have hfresh : ∀ a y', Occ y' (child a) → y' ≠ y := fun a y' hy' hne => by
      subst hne
      exact (occ_iff_countLabel_ne_zero y' (child a)).1 hy' (hwf.countLabel_child a)
    have hre : ∀ (a : S.Act y) (π : Profile S) (r : Res (child a)) (q : Path (child a)),
        Path.reachP (combine ag G π τ') r q =
          Path.reachP (combine ag G π (Function.update τ' y i)) r q :=
      fun a π r q => Path.reachP_congr_labels (combine_congr_labels ag G
        (fun y' hy' => (Function.update_of_ne (hfresh a y' hy') i τ').symm) π) r q
    have hcy : ∀ π : Profile S, combine ag G π (Function.update τ' y i) y = i := fun π => by
      simp [combine, hG']
    refine ⟨Function.update τ' y i, r', fun y' hy' => ?_, ⟨fun σ q' _ => ?_, fun π q' hq' => ?_,
      fun π q z hPz hz hq => ?_⟩⟩
    · by_cases h : y' = y
      · subst h; exact ⟨hM, Occ.decision_self⟩
      · exact absurd (Function.update_of_ne h i τ') hy'
    · cases q' with
      | here =>
        show like ag G ε σ τ' (.ambiguity _ child) (i, r') =
          like ag G ε σ (Function.update τ' y i) (.decision y child) r'
        simp only [like]
        rw [ite_eq_right hG', Function.update_self]
        exact like_congr_labels ag G ε (child i)
          (fun y' hy' => ⟨rfl, (Function.update_of_ne (hfresh i y' hy') i τ').symm⟩) (r' i)
      | cons s q =>
        cases s with
        | amb a =>
          exact likeAt_congr_labels ag G ε (child a)
            (fun y' hy' => ⟨rfl, (Function.update_of_ne (hfresh a y' hy') i τ').symm⟩) (r' a) q
    · cases q' with
      | here => rfl
      | cons s q =>
        cases s with
        | amb a =>
          obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq'
          have hia : i = a := of_decide_eq_true h1
          refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
          · rw [hcy, hia]; exact decide_eq_true rfl
          · exact (hre a π (r' a) _).symm.trans hq
    · cases q with
      | here =>
        simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at hz
        subst hz
        exact absurd hPz hP'
      | cons s q₁ =>
        cases s with
        | dec a =>
          obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
          have hia : i = a := by
            have := of_decide_eq_true h1
            rwa [hcy] at this
          exact ⟨.cons (.amb a) q₁, rfl, hz,
            (Bool.and_eq_true _ _).mpr ⟨by simp [hia], (hre a π (r' a) q₁).trans hq⟩⟩

theorem IOA.gcorrE'_local {t t' : GTree S O K} (l : IOA t t') (P : S.Y → Prop) (hP : ¬ P l.label)
    (hG : ag l.label ∉ G) : GCorrE' ag G ε P (IOA.bk l) := by
  cases l with
  | toAmb y child =>
    intro τ r
    have hG' : ag y ∉ G := hG
    have hP' : ¬ P y := hP
    have hcy : ∀ π : Profile S, combine ag G π τ y = τ y := fun π => by simp [combine, hG']
    refine ⟨(τ y, r), ⟨fun σ q' _ => ?_, fun π q' hq' => ?_, fun π q z hPz hz hq => ?_⟩⟩
    · cases q' with
      | here =>
        show like ag G ε σ τ (.ambiguity _ child) (τ y, r) = like ag G ε σ τ (.decision y child) r
        simp only [like]
        rw [ite_eq_right hG']
      | cons s q =>
        cases s with
        | amb a => rfl
    · cases q' with
      | here => rfl
      | cons s q =>
        cases s with
        | amb a =>
          obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq'
          have hya : τ y = a := of_decide_eq_true h1
          exact (Bool.and_eq_true _ _).mpr ⟨by rw [hcy, hya]; exact decide_eq_true rfl, hq⟩
    · cases q with
      | here =>
        simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at hz
        subst hz
        exact absurd hPz hP'
      | cons s q₁ =>
        cases s with
        | dec a =>
          obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
          have hya : τ y = a := by
            have := of_decide_eq_true h1
            rwa [hcy] at this
          exact ⟨.cons (.amb a) q₁, rfl, hz, (Bool.and_eq_true _ _).mpr ⟨by simp [hya], hq⟩⟩

end ioa

/-- **eodpsuw satisfies (IOAci)** -/
theorem eodpsuw_IOAci : (eodpsuw (ownerInfos K)).IOAci := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IOA.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  have hinj := Ctx.back_inj' IOA.bk (fun l => IOA.bk_inj' l) h
  have hprob := Ctx.back_prob IOA.bk (fun l => IOA.bk_prob' l) h
  have H1 : ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
      ScenCorrE2 ag G ε (h.back IOA.bk) (Occ · T') τ r τ' r' := fun τ' r' =>
    let ⟨τ, r, _, hc⟩ := Ctx.gcorrME ag G ε IOA.bk IOA.bk_here _ _ h
      (fun l hl hwf _ => IOA.gcorrME_local ag G ε l _ _ ⟨_, hl, rfl⟩
        (fun hocc => (occ_iff_countLabel_ne_zero _ T').1 hocc (hcond _ hl).2.2) (hcond _ hl).1 hwf)
      hT (IOA.uniq h fun x hx => (hcond x hx).2.1) τ' r'
    ⟨τ, r, hc⟩
  have H2 : ∀ (τ : Profile S) (r : Res T), ∃ (τ' : Profile S) (r' : Res T'),
      ScenCorrE2 ag G ε (h.back IOA.bk) (Occ · T') τ r τ' r' := fun τ r =>
    let ⟨r', hc⟩ := Ctx.gcorrE' ag G ε IOA.bk IOA.bk_here _ h (fun l hl => IOA.gcorrE'_local ag G ε l _
      (fun hocc => (occ_iff_countLabel_ne_zero _ T').1 hocc (hcond _ hl).2.2) (hcond _ hl).1) τ r
    ⟨τ, r', hc⟩
  exact ⟨fun _ => Rb_eodpsuw_eq_of_corr2 hs (fun _ hy => hy) hinj hprob H1 H2 q',
    fun hd => Rf_eodpsuw_eq_of_corr2 hs (fun _ hy => hy) hinj hprob H1 H2 q' hd⟩

/-- **eodpsuw.t satisfies (IOAci)** -/
theorem eodpsuw_t_IOAci : (eodpsuw_t K).IOAci := RF.atomClosure_IOAci _ eodpsuw_IOAci

/-- the load-and-shoot chain of `shooter_one`: (OCon), (Relabel), (IAT) decision part, (CFR),
(Anon), (ULI), (IOAci) -/
theorem eodpsuw_chain : (eodpsuw (ownerInfos ℚ)).Chain :=
  ⟨eodpsuw_OCon, eodpsuw_Relabel, eodpsuw_IATdec, eodpsuw_CFR, eodpsuw_Anon, eodpsuw_ULI, eodpsuw_IOAci⟩

theorem eodpsuw_t_chain : (eodpsuw_t ℚ).Chain :=
  ⟨eodpsuw_t_OCon, eodpsuw_t_Relabel, eodpsuw_t_IATdec, eodpsuw_t_CFR, eodpsuw_t_Anon, eodpsuw_t_ULI, eodpsuw_t_IOAci⟩

/-- eodpsuw.t has the chain, (GSM), (IGC⁻), (ASM), (NSR) version (b) and (PCont⁺) -/
theorem eodpsuw_t_chain_GSM_IGCminus_ASM_NSRdom_PContPos :
    (eodpsuw_t ℚ).Chain ∧ (eodpsuw_t ℚ).GSM ∧ (eodpsuw_t ℚ).IGCminus ∧ (eodpsuw_t ℚ).ASM ∧ (eodpsuw_t ℚ).NSRdom ∧ (eodpsuw_t ℚ).PContPos :=
  ⟨eodpsuw_t_chain, eodpsuw_t_GSM, eodpsuw_t_IGCminus, eodpsuw_t_ASM, eodpsuw_t_NSRdom, eodpsuw_t_PContPos⟩

end Responsibility

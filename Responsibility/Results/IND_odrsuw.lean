import Responsibility.Results.ReachSimA
import Responsibility.Results.IND_odqsuw

set_option linter.unusedSectionVars false

/-!
# Variant 6 satisfies (IND)

The variant 5 proof (`Results/IND_odqsuw.lean`) with the reachability data added: scenarios are
related by the transports `IND.fwd`/`IND.bkRes` (relation `IND.Rel`), reachability is
transported back along the derivation (`Ctx.reach_relA`), every reachable position of the old
tree with an ordinary label is hit by a reachable one of the merged tree (`Ctx.surj_relA`),
and at the merged node reachability is equivalent to that of the outer node
(`Ctx.reach_local_iff`).  The term identities of variant 5 then apply to the reachable
nodes; an unreachable merged node contributes `0` on both sides.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Preliminaries -/

section prelim
variable {ι : Ix}

theorem Res.relabelBackA_relabelA : ∀ {t : GTree S O K} (r : Res t),
    (r.relabelA (ι := ι)).relabelBackA = r
  | .outcome _, _ => rfl
  | .decision _ _, r => funext fun b => Res.relabelBackA_relabelA (r b)
  | .ambiguity _ _, (_, r) => Prod.ext rfl (funext fun j => Res.relabelBackA_relabelA (r j))
  | .chance _ _ _, r => funext fun j => Res.relabelBackA_relabelA (r j)

variable (ag : OwnerMap S I) (G : Group I)

/-- reachability of a path extended by one step -/
theorem Path.reachable_snoc (τ : Profile S) :
    ∀ {t : GTree S O K} (p : Path t) (r : Res t) (s : Step p.subtree),
      Path.reachable ag G τ r (p.snoc s) =
        (Path.reachable ag G τ r p && Path.reachable ag G τ (r.restrict p) (.cons s .here))
  | _, .here, _, _ => (Bool.true_and _).symm
  | .decision _ child, .cons (.dec a) p, r, s => by
      have ih := Path.reachable_snoc τ (t := child a) p (r a) s
      show (_ && Path.reachable ag G τ (t := child a) (r a) (p.snoc s)) =
        ((_ && Path.reachable ag G τ (t := child a) (r a) p) && _)
      exact (congrArg (fun x => _ && x) ih).trans (Bool.and_assoc _ _ _).symm
  | .ambiguity _ child, .cons (.amb i) p, (_, r), s => by
      have ih := Path.reachable_snoc τ (t := child i) p (r i) s
      show (_ && Path.reachable ag G τ (t := child i) (r i) (p.snoc s)) =
        ((_ && Path.reachable ag G τ (t := child i) (r i) p) && _)
      exact (congrArg (fun x => _ && x) ih).trans (Bool.and_assoc _ _ _).symm
  | .chance _ _ child, .cons (.chn i) p, r, s => by
      have ih := Path.reachable_snoc τ (t := child i) p (r i) s
      show (_ && Path.reachable ag G τ (t := child i) (r i) (p.snoc s)) =
        ((_ && Path.reachable ag G τ (t := child i) (r i) p) && _)
      exact (congrArg (fun x => _ && x) ih).trans (Bool.and_assoc _ _ _).symm

/-- a step of the group is always reachable -/
theorem Path.reachable_cons_here_of_mem {t : GTree S O K} (s : Step t) {z : S.Y} {a : S.Act z}
    (hs : s.actAt = some ⟨z, a⟩) (hG : ag z ∈ G) (τ : Profile S) (ρ : Res t) :
    Path.reachable ag G τ ρ (.cons s .here) = true := by
  cases s with
  | dec a' =>
    have hz := Step.label_of_actAt _ hs
    simp only [GTree.label?, Option.some.injEq] at hz
    subst hz
    exact (Bool.and_eq_true _ _).mpr ⟨(Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true hG)), rfl⟩
  | amb _ => simp [Step.actAt] at hs
  | chn _ => simp [Step.actAt] at hs

end prelim

/-! ### The local step -/

section INDlocal
variable {y' : S.Y} {ι : Ix}

/-- the scenario relation of (IND): the resolutions are transported forward or back -/
def IND.Rel : ∀ {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K},
    IND y' ι t t' → Res t → Res t' → Prop
  | _, _, l, r, r' => r = IND.bkRes l r' ∨ r' = IND.fwd l r

variable {child' : S.Act y' → GTree (S.addLabel (Ix.opt ι)) O K}
  {other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K}
variable (ag : Option S.Y → I) (G : Group I)

/-- reachability through one of the relabelled subtrees below the merged node -/
theorem IND.reach_sub {t : GTree (S.addLabel (Ix.opt ι)) O K}
    (τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)))
    (ht : ∀ z, Occ z t → IND.Φ y' ι τ' z = τ' (some z)) (r₁ : Res t)
    (r₁' : Res (t.relabel (IND.φ y' ι))) (hrel : r₁ = r₁'.relabelBackA ∨ r₁' = r₁.relabelA)
    (q₃ : Path (t.relabel (IND.φ y' ι))) :
    Path.reachable (IND.ag' ag) G τ' r₁' q₃ =
      Path.reachable ag G (IND.Φ y' ι τ') r₁ (q₃.relabelBack (IND.φ y' ι)) :=
  calc Path.reachable (IND.ag' ag) G τ' r₁' q₃
      = Path.reachable ag G (Profile.pullA τ') r₁'.relabelBackA (q₃.relabelBack (IND.φ y' ι)) :=
        Path.reachable_relabelBack ag (IND.ag' ag) G (IND.hag ag) τ' r₁' q₃
    _ = Path.reachable ag G (IND.Φ y' ι τ') r₁'.relabelBackA (q₃.relabelBack (IND.φ y' ι)) :=
        Path.reachable_congr_labels ag G (fun z hz => (ht z hz).symm) _ _
    _ = Path.reachable ag G (IND.Φ y' ι τ') r₁ (q₃.relabelBack (IND.φ y' ι)) := by
        rcases hrel with rfl | rfl
        · rfl
        · rw [Res.relabelBackA_relabelA]

/-- the first conjuncts of reachability below the merged node -/
theorem IND.Φ_none_of (τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)))
    (c : S.Act y') (h : τ' none = Sum.inl c) :
    IND.Φ y' ι τ' none = none ∧ IND.Φ y' ι τ' (some y') = c := by
  rw [IND.Φ_none, IND.Φ_inner, h]
  exact ⟨rfl, rfl⟩

theorem IND.Φ_some_of (τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)))
    (i : ι.T) (h : τ' none = Sum.inr i) : IND.Φ y' ι τ' none = some i := by
  rw [IND.Φ_none, h]
  rfl

theorem IND.inl_of_Φ (τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)))
    (c : S.Act y') (h₁ : IND.Φ y' ι τ' none = none) (h₂ : IND.Φ y' ι τ' (some y') = c) :
    τ' none = Sum.inl c := by
  rw [IND.Φ_none] at h₁
  rw [IND.Φ_inner] at h₂
  cases hτ : τ' none with
  | inl c' =>
    rw [hτ] at h₂
    exact congrArg Sum.inl h₂
  | inr i =>
    rw [hτ] at h₁
    cases h₁

theorem IND.inr_of_Φ (τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)))
    (i : ι.T) (h₁ : IND.Φ y' ι τ' none = some i) : τ' none = Sum.inr i := by
  rw [IND.Φ_none] at h₁
  cases hτ : τ' none with
  | inl c' =>
    rw [hτ] at h₁
    cases h₁
  | inr i' =>
    rw [hτ] at h₁
    exact congrArg Sum.inr (Option.some.inj h₁)

variable (hy : ag none = ag (some y')) (hF : IND.Fresh y' ι child' other)
include hy hF

/-- reachability inside the merged node is transported back -/
theorem IND.reach_local {r : Res (IND.T₀ child' other)} {r' : Res (IND.T₁ child' other)}
    (hrel : IND.Rel (.merge child' other) r r')
    (τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) :
    ∀ q' : Path (IND.T₁ child' other), Path.reachable (IND.ag' ag) G τ' r' q' = true →
      Path.reachable ag G (IND.Φ y' ι τ') r (IND.bk (.merge child' other) q') = true
  | .here, _ => rfl
  | .cons (.dec (.inl c)) q₃, hq => by
      obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
      have hrel' : r none c = (r' (.inl c)).relabelBackA ∨ r' (.inl c) = (r none c).relabelA := by
        rcases hrel with h | h
        · exact Or.inl (by rw [h]; rfl)
        · exact Or.inr (by rw [h]; rfl)
      have hsub := IND.reach_sub ag G τ' (fun z hz => (IND.hΦ hF).1 c τ' z hz) (r none c)
        (r' (.inl c)) hrel' q₃
      have hAB : (decide (ag none ∈ G) || decide (IND.Φ y' ι τ' none = none)) = true ∧
          (decide (ag (some y') ∈ G) || decide (IND.Φ y' ι τ' (some y') = c)) = true := by
        rcases (Bool.or_eq_true _ _).mp h1 with h | h
        · have hG : ag none ∈ G := of_decide_eq_true h
          exact ⟨(Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true hG)),
            (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true (hy ▸ hG)))⟩
        · obtain ⟨e1, e2⟩ := IND.Φ_none_of τ' c (of_decide_eq_true h)
          exact ⟨(Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true e1)),
            (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true e2))⟩
      exact (Bool.and_eq_true _ _).mpr ⟨hAB.1, (Bool.and_eq_true _ _).mpr ⟨hAB.2, hsub.symm.trans hq⟩⟩
  | .cons (.dec (.inr i)) q₃, hq => by
      obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
      have hrel' : r (some i) = (r' (.inr i)).relabelBackA ∨ r' (.inr i) = (r (some i)).relabelA := by
        rcases hrel with h | h
        · exact Or.inl (by rw [h]; rfl)
        · exact Or.inr (by rw [h]; rfl)
      have hsub := IND.reach_sub ag G τ' (fun z hz => (IND.hΦ hF).2 i τ' z hz) (r (some i))
        (r' (.inr i)) hrel' q₃
      have hA : (decide (ag none ∈ G) || decide (IND.Φ y' ι τ' none = some i)) = true := by
        rcases (Bool.or_eq_true _ _).mp h1 with h | h
        · exact (Bool.or_eq_true _ _).mpr (Or.inl h)
        · exact (Bool.or_eq_true _ _).mpr
            (Or.inr (decide_eq_true (IND.Φ_some_of τ' i (of_decide_eq_true h))))
      exact (Bool.and_eq_true _ _).mpr ⟨hA, hsub.symm.trans hq⟩

/-- every reachable position with an ordinary label below the two old nodes is hit by a
reachable position of the merged node -/
theorem IND.surj_local {r : Res (IND.T₀ child' other)} {r' : Res (IND.T₁ child' other)}
    (hrel : IND.Rel (.merge child' other) r r')
    (τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) :
    ∀ (q : Path (IND.T₀ child' other)) (z : (S.addLabel (Ix.opt ι)).Y),
      (z ≠ none ∧ z ≠ some y') → q.subtree.label? = some z →
      Path.reachable ag G (IND.Φ y' ι τ') r q = true →
      ∃ q' : Path (IND.T₁ child' other), IND.bk (.merge child' other) q' = q ∧
        q'.subtree.label? = some (some z) ∧ Path.reachable (IND.ag' ag) G τ' r' q' = true
  | .here, z, hP, hz, _ => absurd (Option.some.inj hz).symm hP.1
  | .cons (.dec none) .here, z, hP, hz, _ => absurd (Option.some.inj hz).symm hP.2
  | .cons (.dec none) (.cons (.dec c) q₂), z, _, hz, hq => by
      obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
      obtain ⟨h2, hq⟩ := (Bool.and_eq_true _ _).mp hq
      have hrel' : r none c = (r' (.inl c)).relabelBackA ∨ r' (.inl c) = (r none c).relabelA := by
        rcases hrel with h | h
        · exact Or.inl (by rw [h]; rfl)
        · exact Or.inr (by rw [h]; rfl)
      have hsub := (IND.reach_sub ag G τ' (fun z hz => (IND.hΦ hF).1 c τ' z hz) (r none c)
        (r' (.inl c)) hrel' q₂.relabelA).trans
        (congrArg (Path.reachable ag G (IND.Φ y' ι τ') (r none c)) (Path.relabelBack_relabelA q₂))
      refine ⟨.cons (.dec (.inl c)) q₂.relabelA,
        congrArg (fun p : Path (child' c) =>
          (Path.cons (.dec none) (Path.cons (.dec c) p) : Path (IND.T₀ child' other)))
          (Path.relabelBack_relabelA q₂), ?_, (Bool.and_eq_true _ _).mpr ⟨?_, hsub.trans hq⟩⟩
      · show q₂.relabelA.subtree.label? = _
        rw [Path.label_relabelA]
        have hq₂ : q₂.subtree.label? = some z := hz
        rw [hq₂]
        rfl
      · by_cases hG : ag none ∈ G
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true hG))
        · have e1 : IND.Φ y' ι τ' none = none := by
            rcases (Bool.or_eq_true _ _).mp h1 with h | h
            · exact absurd (of_decide_eq_true h) hG
            · exact of_decide_eq_true h
          have e2 : IND.Φ y' ι τ' (some y') = c := by
            rcases (Bool.or_eq_true _ _).mp h2 with h | h
            · exact absurd (hy ▸ of_decide_eq_true h) hG
            · exact of_decide_eq_true h
          exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (IND.inl_of_Φ τ' c e1 e2)))
  | .cons (.dec (some i)) q₂, z, _, hz, hq => by
      obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
      have hrel' : r (some i) = (r' (.inr i)).relabelBackA ∨ r' (.inr i) = (r (some i)).relabelA := by
        rcases hrel with h | h
        · exact Or.inl (by rw [h]; rfl)
        · exact Or.inr (by rw [h]; rfl)
      have hsub := (IND.reach_sub ag G τ' (fun z hz => (IND.hΦ hF).2 i τ' z hz) (r (some i))
        (r' (.inr i)) hrel' q₂.relabelA).trans
        (congrArg (Path.reachable ag G (IND.Φ y' ι τ') (r (some i))) (Path.relabelBack_relabelA q₂))
      refine ⟨.cons (.dec (.inr i)) q₂.relabelA,
        congrArg (fun p : Path (other i) =>
          (Path.cons (.dec (some i)) p : Path (IND.T₀ child' other)))
          (Path.relabelBack_relabelA q₂), ?_, (Bool.and_eq_true _ _).mpr ⟨?_, hsub.trans hq⟩⟩
      · show q₂.relabelA.subtree.label? = _
        rw [Path.label_relabelA]
        have hq₂ : q₂.subtree.label? = some z := hz
        rw [hq₂]
        rfl
      · by_cases hG : ag none ∈ G
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true hG))
        · have e1 : IND.Φ y' ι τ' none = some i := by
            rcases (Bool.or_eq_true _ _).mp h1 with h | h
            · exact absurd (of_decide_eq_true h) hG
            · exact of_decide_eq_true h
          exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (IND.inr_of_Φ τ' i e1)))

end INDlocal

/-! ### Scenario data along a derivation -/

section scen
variable {y' : S.Y} {ι : Ix} (ag : Option S.Y → I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}

/-- a pair of scenarios corresponding on the reachable positions along a derivation of
(IND): likelihoods agree everywhere, reachability is transported back, reachable positions
with an ordinary label are hit, and at the local positions reachability is equivalent -/
structure IND.Scen_odrsuw (h : Ctx (IND.φ y' ι) (IND y' ι) T T') (τ : Profile (S.addLabel (Ix.opt ι)))
    (r : Res T) (τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)))
    (r' : Res T') : Prop where
  pos : ∀ σ' q'', likeAt (IND.ag' ag) G ε σ' τ' T' r' q'' =
    likeAt ag G ε (IND.Φ y' ι σ') τ T r (h.back IND.bk q'')
  reach : ∀ q'', Path.reachable (IND.ag' ag) G τ' r' q'' = true →
    Path.reachable ag G τ r (h.back IND.bk q'') = true
  surj : ∀ (q : Path T) (z : (S.addLabel (Ix.opt ι)).Y), (z ≠ none ∧ z ≠ some y') →
    q.subtree.label? = some z → Path.reachable ag G τ r q = true →
    ∃ q' : Path T', h.back IND.bk q' = q ∧ q'.subtree.label? = some (some z) ∧
      Path.reachable (IND.ag' ag) G τ' r' q' = true
  loc : ∀ q'' ∈ h.localPositions, (Path.reachable (IND.ag' ag) G τ' r' q'' = true ↔
    Path.reachable ag G τ r (h.back IND.bk q'') = true)

end scen

section facts
variable {y' : S.Y} {ι : Ix} {ag : Option S.Y → I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}
variable {h : Ctx (IND.φ y' ι) (IND y' ι) T T'}
variable {τ : Profile (S.addLabel (Ix.opt ι))} {r : Res T}
  {τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))} {r' : Res T'}

/-- the per-scenario risk of an ordinary decision position -/
theorem IND.Scen_odrsuw.term_eq (F : IND.Facts ag G ε h) (D : IND.Scen_odrsuw ag G ε h τ r τ' r') (q' : Path T')
    {z : (S.addLabel (Ix.opt ι)).Y} (hq' : q'.subtree.label? = some (some z))
    (a : (S.addLabel (Ix.opt ι)).Act z) :
    riskZ_odrsuw_Dec ownerInfo (IND.ag' ag) G ε τ' r' q' (some z) a =
      riskZ_odrsuw_Dec ownerInfo ag G ε τ r (h.back IND.bk q') z a := by
  have hz := F.fresh' z ⟨q', hq'⟩
  have hb := F.lab q' z hq'
  unfold riskZ_odrsuw_Dec
  refine lmax_eq_of_surj _ (h.back IND.bk) (fun x' _ => ?_) (fun x' hx' => ?_) (fun x hx => ?_)
  · congr 1
    · rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
        (fun σ => likeAt ag G ε (Function.update σ z a) τ T r (h.back IND.bk x'))]
      exact pmin_congr fun σ' => by rw [D.pos, IND.Φ_update σ' hz.1 hz.2 a]
    · rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
        (fun σ => likeAt ag G ε σ τ T r (h.back IND.bk x'))]
      exact pmin_congr fun σ' => D.pos σ' x'
  · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx'
    exact List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hb _).2
      (F.lab x' z ((ownerInfo_mem_cls (IND.ag' ag) G hq' x').1 hm)), D.reach x' hr⟩
  · obtain ⟨hm, hr⟩ := List.mem_filter.1 hx
    obtain ⟨x', hx'b, hx'y, hx'r⟩ := D.surj x z hz ((ownerInfo_mem_cls ag G hb x).1 hm) hr
    exact ⟨x', List.mem_filter.2 ⟨(ownerInfo_mem_cls (IND.ag' ag) G hq' x').2 hx'y, hx'r⟩, hx'b⟩

set_option maxHeartbeats 800000 in
/-- the per-scenario risk of the step `some i` at the outer node, matched with `inr i` at the
merged node: both classes are singletons, both nodes are reachable or both are not -/
theorem IND.Scen_odrsuw.term_inr (F : IND.Facts ag G ε h) (D : IND.Scen_odrsuw ag G ε h τ r τ' r')
    (hU : UniqM (IND.M y' ι) T) (hU' : UniqM (fun w => w = none) T')
    {x1' : Path T'} {x2' : Step x1'.subtree} {x2 : Step (h.back IND.bk x1').subtree}
    {child' : S.Act y' → GTree (S.addLabel (Ix.opt ι)) O K}
    {other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K} {i : ι.T} (hF : IND.Fresh y' ι child' other)
    (h4 : (h.back IND.bk x1').subtree = IND.T₀ child' other) (h5 : x1'.subtree = IND.T₁ child' other)
    (h6 : x2.actAt = some ⟨none, some i⟩) (h7 : x2'.actAt = some ⟨none, Sum.inr i⟩)
    (h8 : x2.target = other i) (hG : ag none ∈ G) :
    riskZ_odrsuw ownerInfo ag G ε T τ r (h.back IND.bk x1') x2 =
      riskZ_odrsuw ownerInfo (IND.ag' ag) G ε T' τ' r' x1' x2' := by
  have hs1 : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T ag G (h.back IND.bk x1'),
      q = h.back IND.bk x1' :=
    ownerInfo_cls_singleton ag G hU (by simp [h4, GTree.label?]) (Or.inl rfl)
  have hs1' : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T' (IND.ag' ag) G x1', q = x1' :=
    ownerInfo_cls_singleton (IND.ag' ag) G hU' (by simp [h5, GTree.label?]) rfl
  have hloc : x1' ∈ h.localPositions := F.loc x1' (by rw [h5]; rfl)
  have hocc : ∀ z, Occ z x2.target → z ≠ none ∧ z ≠ some y' := fun z hz =>
    hF.2 i z (by rw [← h8]; exact hz)
  rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r _ x2 h6,
    riskZ_odrsuw_eq_dec ownerInfo (IND.ag' ag) G ε τ' r' x1' x2' h7]
  unfold riskZ_odrsuw_Dec
  rw [lmax_filter_singleton _ _ hs1 ((ownerInfo : InfoModel I _ O K).self_mem T ag G _),
    lmax_filter_singleton _ _ hs1' ((ownerInfo : InfoModel I _ O K).self_mem T' (IND.ag' ag) G _)]
  by_cases hr : Path.reachable (IND.ag' ag) G τ' r' x1' = true
  · rw [if_pos hr, if_pos ((D.loc x1' hloc).1 hr)]
    have hB : (pmin fun σ' => likeAt (IND.ag' ag) G ε σ' τ' T' r' x1') =
        pmin fun σ => likeAt ag G ε σ τ T r (h.back IND.bk x1') := by
      rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
        (fun σ => likeAt ag G ε σ τ T r (h.back IND.bk x1'))]
      exact pmin_congr fun σ' => D.pos σ' x1'
    rw [hB]
    congr 1
    have e1 : ∀ ρ : Profile (S.addLabel (Ix.opt ι)), ρ none = some i →
        likeAt ag G ε ρ τ T r (h.back IND.bk x1') =
          like ag G ε ρ τ x2.target ((r.restrict (h.back IND.bk x1')).step x2) :=
      fun ρ hρ => like_step_of_actAt_mem (S := S.addLabel (Ix.opt ι)) ag G ε x2 h6 hG _ hρ
    calc (pmin fun σ => likeAt ag G ε (Function.update σ none (some i)) τ T r (h.back IND.bk x1'))
        = pmin fun σ => like ag G ε σ τ x2.target ((r.restrict (h.back IND.bk x1')).step x2) :=
          pmin_congr fun σ => by
            rw [e1 _ (Function.update_self _ _ _)]
            exact like_congr_labels ag G ε (σ := Function.update σ none (some i)) (σ' := σ)
              (τ := τ) (τ' := τ) x2.target
              (fun z hz => ⟨Function.update_of_ne (hocc z hz).1 _ _, rfl⟩) _
      _ = pmin fun σ' => like ag G ε (IND.Φ y' ι σ') τ x2.target
            ((r.restrict (h.back IND.bk x1')).step x2) :=
          (pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
            (fun σ => like ag G ε σ τ x2.target ((r.restrict (h.back IND.bk x1')).step x2))).symm
      _ = pmin fun σ' => likeAt (IND.ag' ag) G ε (Function.update σ' none (Sum.inr i)) τ' T' r' x1' :=
          pmin_congr fun σ' => by
            rw [D.pos, e1 _ (by rw [IND.Φ_none, Function.update_self]; rfl)]
            exact like_congr_labels ag G ε (σ := IND.Φ y' ι σ')
              (σ' := IND.Φ y' ι (Function.update σ' none (Sum.inr i))) (τ := τ) (τ' := τ) x2.target
              (fun z hz => ⟨by
                rw [IND.Φ_of_ne _ (hocc z hz).1 (hocc z hz).2,
                  IND.Φ_of_ne _ (hocc z hz).1 (hocc z hz).2, Function.update_of_ne (by simp)],
                rfl⟩) _
  · have hr2 : ¬ Path.reachable ag G τ r (h.back IND.bk x1') = true := fun h2 =>
      hr ((D.loc x1' hloc).2 h2)
    rw [if_neg hr2, if_neg hr]

/-- the per-scenario risks of the steps `none` at the outer node and `c` at the inner node add
up to that of the step `inl c` at the merged node -/
theorem IND.Scen_odrsuw.term_merge (F : IND.Facts ag G ε h) (D : IND.Scen_odrsuw ag G ε h τ r τ' r')
    (hU : UniqM (IND.M y' ι) T) (hU' : UniqM (fun w => w = none) T') (hy : ag none = ag (some y'))
    {x1' : Path T'} {x2' : Step x1'.subtree} {x2 : Step (h.back IND.bk x1').subtree}
    {x4 : Step ((h.back IND.bk x1').snoc x2).subtree}
    {child' : S.Act y' → GTree (S.addLabel (Ix.opt ι)) O K}
    {other : ι.T → GTree (S.addLabel (Ix.opt ι)) O K} {c : S.Act y'} (hF : IND.Fresh y' ι child' other)
    (h3 : (h.back IND.bk x1').subtree = IND.T₀ child' other) (h4 : x1'.subtree = IND.T₁ child' other)
    (h5 : x2.actAt = some ⟨none, none⟩) (h6 : x4.actAt = some ⟨some y', c⟩)
    (h7 : x2'.actAt = some ⟨none, Sum.inl c⟩) (h8 : x2.target = .decision (some y') child')
    (h9 : x4.target = child' c) (hG : ag none ∈ G) :
    riskZ_odrsuw ownerInfo ag G ε T τ r (h.back IND.bk x1') x2 +
        riskZ_odrsuw ownerInfo ag G ε T τ r ((h.back IND.bk x1').snoc x2) x4 =
      riskZ_odrsuw ownerInfo (IND.ag' ag) G ε T' τ' r' x1' x2' := by
  have hG' : ag (some y') ∈ G := hy ▸ hG
  have hs1 : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T ag G (h.back IND.bk x1'),
      q = h.back IND.bk x1' :=
    ownerInfo_cls_singleton ag G hU (by simp [h3, GTree.label?]) (Or.inl rfl)
  have e3 : ((h.back IND.bk x1').snoc x2).subtree.label? = some (some y') := by
    rw [Path.subtree_snoc, h8]; rfl
  have hs3 : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T ag G ((h.back IND.bk x1').snoc x2),
      q = (h.back IND.bk x1').snoc x2 :=
    ownerInfo_cls_singleton ag G hU e3 (Or.inr rfl)
  have hs1' : ∀ q ∈ (ownerInfo : InfoModel I _ O K).cls T' (IND.ag' ag) G x1', q = x1' :=
    ownerInfo_cls_singleton (IND.ag' ag) G hU' (by simp [h4, GTree.label?]) rfl
  have hloc : x1' ∈ h.localPositions := F.loc x1' (by rw [h4]; rfl)
  have hocc2 : ∀ z, Occ z x2.target → z ≠ none := fun z hz hz0 =>
    hF.not_occ_none_inner (by rw [← h8, ← hz0]; exact hz)
  have hocc4 : ∀ z, Occ z x4.target → z ≠ none ∧ z ≠ some y' := fun z hz =>
    hF.1 c z (by rw [← h9]; exact hz)
  have hsnoc : Path.reachable ag G τ r ((h.back IND.bk x1').snoc x2) =
      Path.reachable ag G τ r (h.back IND.bk x1') := by
    rw [Path.reachable_snoc ag G τ, Path.reachable_cons_here_of_mem ag G x2 h5 hG, Bool.and_true]
  rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r _ x2 h5, riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r _ x4 h6,
    riskZ_odrsuw_eq_dec ownerInfo (IND.ag' ag) G ε τ' r' x1' x2' h7]
  unfold riskZ_odrsuw_Dec
  rw [lmax_filter_singleton _ _ hs1 ((ownerInfo : InfoModel I _ O K).self_mem T ag G _),
    lmax_filter_singleton _ _ hs3 ((ownerInfo : InfoModel I _ O K).self_mem T ag G _),
    lmax_filter_singleton _ _ hs1' ((ownerInfo : InfoModel I _ O K).self_mem T' (IND.ag' ag) G _),
    hsnoc]
  by_cases hr : Path.reachable (IND.ag' ag) G τ' r' x1' = true
  · have hr2 := (D.loc x1' hloc).1 hr
    rw [if_pos hr, if_pos hr2, if_pos hr2]
    have e2 : ∀ ρ : Profile (S.addLabel (Ix.opt ι)), ρ none = none →
        likeAt ag G ε ρ τ T r (h.back IND.bk x1') =
          likeAt ag G ε ρ τ T r ((h.back IND.bk x1').snoc x2) := fun ρ hρ => by
      rw [likeAt_snoc]
      exact like_step_of_actAt_mem (S := S.addLabel (Ix.opt ι)) ag G ε x2 h5 hG _ hρ
    have e4 : ∀ ρ : Profile (S.addLabel (Ix.opt ι)), ρ (some y') = c →
        likeAt ag G ε ρ τ T r ((h.back IND.bk x1').snoc x2) =
          like ag G ε ρ τ x4.target ((r.restrict ((h.back IND.bk x1').snoc x2)).step x4) :=
      fun ρ hρ => like_step_of_actAt_mem (S := S.addLabel (Ix.opt ι)) ag G ε x4 h6 hG' _ hρ
    have hB : (pmin fun σ' => likeAt (IND.ag' ag) G ε σ' τ' T' r' x1') =
        pmin fun σ => likeAt ag G ε σ τ T r (h.back IND.bk x1') := by
      rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι))
        (fun σ => likeAt ag G ε σ τ T r (h.back IND.bk x1'))]
      exact pmin_congr fun σ' => D.pos σ' x1'
    have hAD : (pmin fun σ => likeAt ag G ε (Function.update σ none none) τ T r (h.back IND.bk x1')) =
        pmin fun σ => likeAt ag G ε σ τ T r ((h.back IND.bk x1').snoc x2) :=
      pmin_congr fun σ => by
        rw [e2 _ (Function.update_self _ _ _), likeAt_snoc, likeAt_snoc]
        exact like_congr_labels ag G ε (σ := Function.update σ none none) (σ' := σ) (τ := τ) (τ' := τ)
          x2.target (fun z hz => ⟨Function.update_of_ne (hocc2 z hz) _ _, rfl⟩) _
    have hC : (pmin fun σ' => likeAt (IND.ag' ag) G ε (Function.update σ' none (Sum.inl c)) τ' T' r' x1') =
        pmin fun σ => likeAt ag G ε (Function.update σ (some y') c) τ T r ((h.back IND.bk x1').snoc x2) := by
      rw [← pmin_comp_surj (IND.Φ_surj (y' := y') (ι := ι)) (fun σ =>
        likeAt ag G ε (Function.update σ (some y') c) τ T r ((h.back IND.bk x1').snoc x2))]
      exact pmin_congr fun σ' => by
        rw [D.pos, e2 _ (by rw [IND.Φ_none, Function.update_self]; rfl),
          e4 _ (by rw [IND.Φ_inner, Function.update_self]; rfl), e4 _ (Function.update_self _ _ _)]
        exact like_congr_labels ag G ε (σ := IND.Φ y' ι (Function.update σ' none (Sum.inl c)))
          (σ' := Function.update (IND.Φ y' ι σ') (some y') c) (τ := τ) (τ' := τ) x4.target
          (fun z hz => ⟨by
            rw [IND.Φ_of_ne _ (hocc4 z hz).1 (hocc4 z hz).2, Function.update_of_ne (by simp),
              Function.update_of_ne (hocc4 z hz).2, IND.Φ_of_ne _ (hocc4 z hz).1 (hocc4 z hz).2],
            rfl⟩) _
    rw [hB, hAD, hC]
    ring
  · have hr2 : ¬ Path.reachable ag G τ r (h.back IND.bk x1') = true := fun h2 =>
      hr ((D.loc x1' hloc).2 h2)
    rw [if_neg hr, if_neg hr2, if_neg hr2]
    norm_num

/-- the path sums of the per-scenario risks agree along corresponding paths -/
theorem IND.Scen_odrsuw.pathSum_eq (F : IND.Facts ag G ε h) (D : IND.Scen_odrsuw ag G ε h τ r τ' r')
    (hy : ag none = ag (some y')) (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc3 : T'.countLabel none = 1) (q' : Path T') :
    pathSum (IND.ag' ag) G T' (riskZ_odrsuw ownerInfo (IND.ag' ag) G ε T' τ' r') q' =
      pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) (h.back IND.bk q') := by
  have hU : UniqM (IND.M y' ι) T := UniqM.of_countLabel fun z hz => by
    rcases hz with rfl | rfl
    · exact hc1.le
    · exact hc2.le
  have hU' : UniqM (fun w => w = none) T' := UniqM.of_countLabel fun w hw => by
    subst hw
    exact hc3.le
  unfold pathSum
  refine ((F.corr q').sum_eq ?_ ?_).symm
  · rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ ⟨h1, h2, -, hact⟩
    simp only at h1 h2 hact
    subst h1
    simp only [h2]
    split_ifs with hg
    · rcases hact with hact | ⟨child', other, i, hF, h4, h5, h6, h7, h8, h9⟩
      · obtain ⟨z, a, ha⟩ := Step.exists_actAt_of_isGdec (h2.trans hg) x2
        rw [ha] at hact
        have hact' : x2'.actAt = some ⟨some z, a⟩ := hact
        have hq' := Step.label_of_actAt x2' hact'
        rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r _ x2 ha,
          riskZ_odrsuw_eq_dec ownerInfo (IND.ag' ag) G ε τ' r' x1' x2' hact']
        exact (D.term_eq F x1' hq' a).symm
      · have hG : ag none ∈ G := by
          rw [h5] at hg
          exact of_decide_eq_true hg
        exact D.term_inr F hU hU' hF h4 h5 h6 h7 h8 hG
    · rfl
  · rintro ⟨x1, x2⟩ ⟨x3, x4⟩ ⟨x1', x2'⟩ ⟨child', other, c, hF, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    subst h1
    subst h2
    have e3 : ((h.back IND.bk x1').snoc x2).subtree = GTree.decision (some y') child' := by
      rw [Path.subtree_snoc, h8]
    by_cases hG : ag none ∈ G
    · have hg1 : (h.back IND.bk x1').subtree.isGdec ag G = true := by
        rw [h3]; exact decide_eq_true hG
      have hg2 : ((h.back IND.bk x1').snoc x2).subtree.isGdec ag G = true := by
        rw [e3]; exact decide_eq_true (hy ▸ hG)
      have hg3 : x1'.subtree.isGdec (IND.ag' ag) G = true := by
        rw [h4]; exact decide_eq_true hG
      rw [if_pos hg1, if_pos hg2, if_pos hg3]
      exact D.term_merge F hU hU' hy hF h3 h4 h5 h6 h7 h8 h9 hG
    · simp [h3, e3, h4, GTree.isGdec, IND.ag', ← hy, hG]

end facts

/-! ### The scenario correspondences and the invariance -/

section main
variable {y' : S.Y} {ι : Ix} {ag : Option S.Y → I} {G : Group I} {ε : Event O} [DecidablePred ε]
variable {T : GTree (S.addLabel (Ix.opt ι)) O K}
  {T' : GTree ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι)) O K}
  {h : Ctx (IND.φ y' ι) (IND y' ι) T T'}

theorem IND.bk_here : ∀ {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t'),
    IND.bk l .here = .here := by
  intro t t' l
  cases l
  rfl

theorem IND.hΦocc (F : IND.Facts ag G ε h) :
    ∀ (σ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) z, Occ (some z) T' →
      IND.Φ y' ι σ' z = σ' (some z) :=
  fun σ' z hz => IND.Φ_of_ne σ' (F.fresh' z hz).1 (F.fresh' z hz).2

theorem IND.uniqM (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1) :
    UniqM (IND.M y' ι) T := UniqM.of_countLabel fun z hz => by
  rcases hz with rfl | rfl
  · exact hc1.le
  · exact hc2.le

/-- the scenario of the old tree matching a scenario of the merged tree -/
theorem IND.scen_odrsuw_bk (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0)
    (τ' : Profile ((S.addLabel (Ix.opt ι)).addLabel (Ix.sum (S.act y') ι))) (r' : Res T') :
    IND.Scen_odrsuw ag G ε h (IND.Φ y' ι τ') (h.resBk IND.R r') τ' r' where
  pos σ' q'' := IND.likeAt_resBk ag G ε h hT hy hc1 hc2 hc4 hc5 r' σ' τ' q''
  reach q'' hq'' :=
    Ctx.reach_relA ag (IND.ag' ag) G IND.bk (IND.M y' ι) (IND.hag ag) h (IND.hΦocc F)
      (by
        intro t t' l hl hwf hU₀ r r' hrel τ' q' hq'
        cases l with
        | merge child' other => exact IND.reach_local ag G hy (IND.fresh_of_uniq hU₀) hrel τ' q' hq')
      hT (IND.uniqM hc1 hc2) _ r' (Ctx.relResA_resBk (Rel := IND.Rel) IND.R (fun _ _ => Or.inl rfl) h r') τ' q'' hq''
  surj q z hP hz hq :=
    Ctx.surj_relA ag (IND.ag' ag) G IND.bk (IND.M y' ι) (IND.hag ag)
      (fun z => z ≠ none ∧ z ≠ some y') h (IND.hΦocc F)
      (by
        intro t t' l hl hwf hU₀ r r' hrel τ' q z hP hz hq
        cases l with
        | merge child' other => exact IND.surj_local ag G hy (IND.fresh_of_uniq hU₀) hrel τ' q z hP hz hq)
      hT (IND.uniqM hc1 hc2) _ r' (Ctx.relResA_resBk (Rel := IND.Rel) IND.R (fun _ _ => Or.inl rfl) h r') τ' q z hP hz hq
  loc q'' hq'' :=
    Ctx.reach_local_iff ag (IND.ag' ag) G IND.bk IND.bk_here (IND.hag ag) h (IND.hΦocc F) _ r'
      (Ctx.relResA_resBk (Rel := IND.Rel) IND.R (fun _ _ => Or.inl rfl) h r') τ' q'' hq''

/-- the scenario of the merged tree matching a scenario of the old tree -/
theorem IND.scen_odrsuw_fwd (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0)
    (τ : Profile (S.addLabel (Ix.opt ι))) (r : Res T) :
    IND.Scen_odrsuw ag G ε h τ r (IND.Ψ y' ι τ) (h.resFwd IND.R r) where
  pos σ' q'' := by
    rw [IND.likeAt_resFwd ag G ε h hT hy hc1 hc2 hc4 hc5 r σ' (IND.Ψ y' ι τ) q'', IND.Φ_Ψ]
  reach q'' hq'' := by
    have := Ctx.reach_relA ag (IND.ag' ag) G IND.bk (IND.M y' ι) (IND.hag ag) h (IND.hΦocc F)
      (by
        intro t t' l hl hwf hU₀ r r' hrel τ' q' hq'
        cases l with
        | merge child' other => exact IND.reach_local ag G hy (IND.fresh_of_uniq hU₀) hrel τ' q' hq')
      hT (IND.uniqM hc1 hc2) r _ (Ctx.relResA_resFwd (Rel := IND.Rel) IND.R (fun _ _ => Or.inr rfl) h r)
      (IND.Ψ y' ι τ) q'' hq''
    rwa [IND.Φ_Ψ] at this
  surj q z hP hz hq := by
    have := Ctx.surj_relA ag (IND.ag' ag) G IND.bk (IND.M y' ι) (IND.hag ag)
      (fun z => z ≠ none ∧ z ≠ some y') h (IND.hΦocc F)
      (by
        intro t t' l hl hwf hU₀ r r' hrel τ' q z hP hz hq
        cases l with
        | merge child' other => exact IND.surj_local ag G hy (IND.fresh_of_uniq hU₀) hrel τ' q z hP hz hq)
      hT (IND.uniqM hc1 hc2) r _ (Ctx.relResA_resFwd (Rel := IND.Rel) IND.R (fun _ _ => Or.inr rfl) h r)
      (IND.Ψ y' ι τ) q z hP hz
    rw [IND.Φ_Ψ] at this
    exact this hq
  loc q'' hq'' := by
    have := Ctx.reach_local_iff ag (IND.ag' ag) G IND.bk IND.bk_here (IND.hag ag) h (IND.hΦocc F) r _
      (Ctx.relResA_resFwd (Rel := IND.Rel) IND.R (fun _ _ => Or.inr rfl) h r) (IND.Ψ y' ι τ) q'' hq''
    rwa [IND.Φ_Ψ] at this

theorem IND.Rb_odrsuw_eq (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1) (hc3 : T'.countLabel none = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0) (q' : Path T') :
    Rb_odrsuw ownerInfo (IND.ag' ag) G ε T' q' = Rb_odrsuw ownerInfo ag G ε T (h.back IND.bk q') := by
  unfold Rb_odrsuw
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    have D := IND.scen_odrsuw_bk F hT hy hc1 hc2 hc4 hc5 τ' r'
    have e := IND.Scen_odrsuw.pathSum_eq F D hy hc1 hc2 hc3 q'
    calc pathSum (IND.ag' ag) G T' (riskZ_odrsuw ownerInfo (IND.ag' ag) G ε T' τ' r') q'
        = pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T (IND.Φ y' ι τ') (h.resBk IND.R r'))
            (h.back IND.bk q') := e
      _ ≤ rmax T fun r => pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T (IND.Φ y' ι τ') r)
            (h.back IND.bk q') := le_rmax _ _
      _ ≤ pmax fun τ => rmax T fun r => pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r)
            (h.back IND.bk q') := le_pmax _ _
  · refine pmax_le fun τ => rmax_le fun r => ?_
    have D := IND.scen_odrsuw_fwd F hT hy hc1 hc2 hc4 hc5 τ r
    have e := IND.Scen_odrsuw.pathSum_eq F D hy hc1 hc2 hc3 q'
    calc pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ r) (h.back IND.bk q')
        = pathSum (IND.ag' ag) G T' (riskZ_odrsuw ownerInfo (IND.ag' ag) G ε T' (IND.Ψ y' ι τ)
            (h.resFwd IND.R r)) q' := e.symm
      _ ≤ rmax T' fun r' => pathSum (IND.ag' ag) G T'
            (riskZ_odrsuw ownerInfo (IND.ag' ag) G ε T' (IND.Ψ y' ι τ) r') q' := le_rmax _ _
      _ ≤ pmax fun τ' => rmax T' fun r' => pathSum (IND.ag' ag) G T'
            (riskZ_odrsuw ownerInfo (IND.ag' ag) G ε T' τ' r') q' := le_pmax _ _

theorem IND.Rf_odrsuw_eq (F : IND.Facts ag G ε h) (hT : T.WF) (hy : ag none = ag (some y'))
    (hc1 : T.countLabel none = 1) (hc2 : T.countLabel (some y') = 1)
    (hc4 : T'.countLabel (some none) = 0) (hc5 : T'.countLabel (some (some y')) = 0) (q' : Path T')
    (hq' : q'.subtree.isDecision = true) (hloc : q' ∉ h.localPositions) :
    Rf_odrsuw ownerInfo (IND.ag' ag) G ε T' q' = Rf_odrsuw ownerInfo ag G ε T (h.back IND.bk q') := by
  obtain ⟨w, hw⟩ := GTree.label?_of_isDecision hq'
  obtain ⟨z, rfl⟩ : ∃ z, w = some z := by
    cases w with
    | none => exact absurd (F.loc q' hw) hloc
    | some z => exact ⟨z, rfl⟩
  rw [Rf_odrsuw_eq_lmax ownerInfo (IND.ag' ag) G ε q' hw,
    Rf_odrsuw_eq_lmax ownerInfo ag G ε (h.back IND.bk q') (F.lab q' z hw)]
  refine lmax_congr _ fun a _ => ?_
  unfold rho_odrsuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ' => rmax_le fun r' => ?_
    have D := IND.scen_odrsuw_bk F hT hy hc1 hc2 hc4 hc5 τ' r'
    have e := IND.Scen_odrsuw.term_eq F D q' hw a
    calc riskZ_odrsuw_Dec ownerInfo (IND.ag' ag) G ε τ' r' q' (some z) a
        = riskZ_odrsuw_Dec ownerInfo ag G ε (IND.Φ y' ι τ') (h.resBk IND.R r') (h.back IND.bk q') z a := e
      _ ≤ rmax T fun r => riskZ_odrsuw_Dec ownerInfo ag G ε (IND.Φ y' ι τ') r (h.back IND.bk q') z a :=
          le_rmax _ _
      _ ≤ pmax fun τ => rmax T fun r => riskZ_odrsuw_Dec ownerInfo ag G ε τ r (h.back IND.bk q') z a :=
          le_pmax _ _
  · refine pmax_le fun τ => rmax_le fun r => ?_
    have D := IND.scen_odrsuw_fwd F hT hy hc1 hc2 hc4 hc5 τ r
    have e := IND.Scen_odrsuw.term_eq F D q' hw a
    calc riskZ_odrsuw_Dec ownerInfo ag G ε τ r (h.back IND.bk q') z a
        = riskZ_odrsuw_Dec ownerInfo (IND.ag' ag) G ε (IND.Ψ y' ι τ) (h.resFwd IND.R r) q' (some z) a :=
          e.symm
      _ ≤ rmax T' fun r' => riskZ_odrsuw_Dec ownerInfo (IND.ag' ag) G ε (IND.Ψ y' ι τ) r' q' (some z) a :=
          le_rmax _ _
      _ ≤ pmax fun τ' => rmax T' fun r' => riskZ_odrsuw_Dec ownerInfo (IND.ag' ag) G ε τ' r' q' (some z) a :=
          le_pmax _ _

end main

/-- variant 6 satisfies (IND) -/
theorem odrsuw_IND : (odrsuw (ownerInfos K)).IND := by
  intro I O _ S y' ι ag T T' hT _ h ε _ G hy hc1 hc2 hc3 hc4 hc5 q'
  have F := IND.facts ag G ε h hT hy hc1 hc2 hc4 hc5
  exact ⟨fun _ => IND.Rb_odrsuw_eq F hT hy hc1 hc2 hc3 hc4 hc5 q',
    fun hd hloc => IND.Rf_odrsuw_eq F hT hy hc1 hc2 hc4 hc5 q' hd hloc⟩

end Responsibility

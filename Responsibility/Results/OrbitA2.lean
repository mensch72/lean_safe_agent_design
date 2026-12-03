import Responsibility.Results.OrbitA
import Responsibility.Results.Variant_odrsuw_g

/-!
# Orbit maxima: (MBF) by a backward induction along forward derivations (variant 10)

(MBF) asks for an outcome below a decision node of the group, reachable by a strategy of
the group, at which backward responsibility is at least the forward responsibility at the
node.  For the orbit maximum `RF.subself B`, the forward value at `c` is `B` at some forward
configuration `d` of the orbit.  We use a strong form of (MBF) for the base (`RF.MBFi`): there
is an action `a` of the node's label `y` such that *every* outcome whose decision history
contains `⟨y, a⟩` carries at least the forward value (variant 6 has it, `odrsuw_MBFi`: the
maximising action's risk is counted, with the same value, at every node of the information
set).  The invariant `MBFInv` ("some action of the current label is such that every outcome
taking it has orbit maximum at least `v`") is carried back from `d` to `c` along the
derivation, one move at a time (`MBFInv.step`).  The moves act on decision histories in a
controlled way:

* (IATdec), (IATchn) keep them; (IND) replaces the merged pair by one entry and renames the
  others; a deletion (CAM/PAM) renames the node's entry and the others
  (`Ctx.decHist_back_flatMap`, a history of the old tree is a `flatMap` image of the new one);
* (IST) only drops entries of the eliminated labels (`Ctx.decHist_back_sub`);
* every outcome of the old tree is hit (`Ctx.back_surj_outcome`; for a deletion, every outcome
  that avoids the deleted action).

Every path of a well-formed tree takes each label at most once (`decHist_unique`), so the
deleted action is avoided by the outcomes that take another action at the node.  Result:
`RF.subself_MBF`, and `odrsuw_h_MBF`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
section dech
variable {S S' : Sig} {O : Type}

/-! ### Decision histories -/

theorem Path.exists_prefix_of_mem_decHist :
    ∀ {t : GTree S O K} (o : Path t) {x : Σ y : S.Y, S.Act y},
      x ∈ o.decHist → ∃ z ∈ o.prefixes, z.2.actAt = some x
  | _, .here, _, h => by simp [Path.decHist] at h
  | .decision y _, .cons (.dec a) q, x, h => by
      simp only [Path.decHist, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨⟨.here, .dec a⟩, List.mem_cons_self, by rw [h]; rfl⟩
      · obtain ⟨z, hz, hza⟩ := Path.exists_prefix_of_mem_decHist q h
        exact ⟨⟨.cons (.dec a) z.1, z.2⟩, List.mem_cons_of_mem _ (List.mem_map_of_mem hz), hza⟩
  | .ambiguity _ _, .cons (.amb _) q, x, h => by
      obtain ⟨z, hz, hza⟩ := Path.exists_prefix_of_mem_decHist q h
      exact ⟨⟨.cons (.amb _) z.1, z.2⟩, List.mem_cons_of_mem _ (List.mem_map_of_mem hz), hza⟩
  | .chance _ _ _, .cons (.chn _) q, x, h => by
      obtain ⟨z, hz, hza⟩ := Path.exists_prefix_of_mem_decHist q h
      exact ⟨⟨.cons (.chn _) z.1, z.2⟩, List.mem_cons_of_mem _ (List.mem_map_of_mem hz), hza⟩

theorem Path.mem_decHist_of_prefix :
    ∀ {t : GTree S O K} (o : Path t) {z : Σ q : Path t, Step q.subtree} {x : Σ y : S.Y, S.Act y},
      z ∈ o.prefixes → z.2.actAt = some x → x ∈ o.decHist
  | _, .here, _, _, h, _ => by simp [Path.prefixes] at h
  | .decision y _, .cons (.dec a) q, z, x, h, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨w, hw, rfl⟩
      · simp only [Step.actAt, Option.some.injEq] at hx
        rw [← hx]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (Path.mem_decHist_of_prefix q hw hx)
  | .ambiguity _ _, .cons (.amb _) q, z, x, h, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨w, hw, rfl⟩
      · simp [Step.actAt] at hx
      · exact Path.mem_decHist_of_prefix q hw hx
  | .chance _ _ _, .cons (.chn _) q, z, x, h, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨w, hw, rfl⟩
      · simp [Step.actAt] at hx
      · exact Path.mem_decHist_of_prefix q hw hx

/-- a prefix position of a path is the start of a decomposition -/
theorem Path.eq_append_of_mem_prefixes :
    ∀ {t : GTree S O K} (o : Path t) {z : Σ q : Path t, Step q.subtree},
      z ∈ o.prefixes → ∃ r : Path z.1.subtree, o = z.1.append r
  | _, .here, _, h => by simp [Path.prefixes] at h
  | _, .cons s q, z, h => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨w, hw, rfl⟩
      · exact ⟨.cons s q, rfl⟩
      · obtain ⟨r, hr⟩ := Path.eq_append_of_mem_prefixes q hw
        exact ⟨r, by rw [hr]; rfl⟩

theorem countLabel_ne_zero_of_mem_decHist {t : GTree S O K} {o : Path t} {y : S.Y} {a : S.Act y}
    (h : (⟨y, a⟩ : Σ z : S.Y, S.Act z) ∈ o.decHist) : t.countLabel y ≠ 0 := by
  obtain ⟨z, -, hz⟩ := Path.exists_prefix_of_mem_decHist o h
  exact countLabel_ne_zero_of_label (Step.label_of_actAt z.2 hz)

/-- on a well-formed tree a path takes each label at most once -/
theorem decHist_unique :
    ∀ {t : GTree S O K}, t.WF → ∀ (o : Path t) {y : S.Y} {a b : S.Act y},
      (⟨y, a⟩ : Σ z : S.Y, S.Act z) ∈ o.decHist → (⟨y, b⟩ : Σ z : S.Y, S.Act z) ∈ o.decHist →
        a = b
  | _, _, .here, _, _, _, h, _ => by simp [Path.decHist] at h
  | .decision y₁ child, hT, .cons (.dec a₁) q, y, a, b, ha, hb => by
      simp only [Path.decHist, List.mem_cons] at ha hb
      have hc : (child a₁).countLabel y₁ = 0 := hT.countLabel_child a₁
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact eq_of_heq ((Sigma.mk.inj_iff.1 ha).2.trans (Sigma.mk.inj_iff.1 hb).2.symm)
      · obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 ha
        exact absurd hc (countLabel_ne_zero_of_mem_decHist hb)
      · obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 hb
        exact absurd hc (countLabel_ne_zero_of_mem_decHist ha)
      · exact decHist_unique (hT.decision a₁) q ha hb
  | .ambiguity _ _, hT, .cons (.amb i) q, _, _, _, ha, hb =>
      decHist_unique (hT.ambiguity i) q ha hb
  | .chance _ _ _, hT, .cons (.chn i) q, _, _, _, ha, hb =>
      decHist_unique (hT.chance.2.2 i) q ha hb

/-- histories along a relabelling -/
theorem Path.decHist_relabel (φ : SigHom S S') :
    ∀ {t : GTree S O K} (q : Path (t.relabel φ)),
      q.decHist = (q.relabelBack φ).decHist.map fun x => ⟨φ.f x.1, φ.act x.2⟩
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision y child, .cons (.dec b) q => by
      refine congrArg₂ List.cons ?_ (Path.decHist_relabel φ q)
      show (⟨φ.f y, b⟩ : Σ y', S'.Act y') = ⟨φ.f y, φ.act (φ.actBack b)⟩
      rw [φ.act_actBack]
  | .ambiguity _ _, .cons (.amb _) q => Path.decHist_relabel φ q
  | .chance _ _ _, .cons (.chn _) q => Path.decHist_relabel φ q

/-- histories along a renaming -/
theorem TIso.decHist_back {O' : Type} {φ : SigHom S S'} {g : O → O'} :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') (q : Path t'),
      q.decHist = (h.back q).decHist.map fun x => ⟨φ.f x.1, φ.act x.2⟩
  | _, _, .outcome _, .here => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .chance _ _ _, .here => rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y _ _ h, .cons (.dec b) q => by
      refine congrArg₂ List.cons ?_ (TIso.decHist_back (h b) q)
      show (⟨φ.f y, b⟩ : Σ y', S'.Act y') = ⟨φ.f y, φ.act (φ.actBack b)⟩
      rw [φ.act_actBack]
  | _, _, .ambiguity _ h, .cons (.amb i) q => TIso.decHist_back (h i) q
  | _, _, .chance _ _ h, .cons (.chn i) q => TIso.decHist_back (h i) q

theorem TIso.mem_decHist_back {O' : Type} {φ : SigHom S S'} {g : O → O'}
    (hf : Function.Injective φ.f) {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t')
    (q : Path t') {x : S.Y} {a : S.Act x} :
    (⟨φ.f x, φ.act a⟩ : Σ y, S'.Act y) ∈ q.decHist ↔ (⟨x, a⟩ : Σ y, S.Act y) ∈ (h.back q).decHist := by
  rw [h.decHist_back q, List.mem_map]
  constructor
  · rintro ⟨⟨x', a'⟩, hm, he⟩
    simp only [Sigma.mk.inj_iff] at he
    obtain ⟨e1, e2⟩ := he
    obtain rfl := hf e1
    have : φ.act a' = φ.act a := eq_of_heq e2
    rw [show a' = a from (φ.e x').injective this] at hm
    exact hm
  · exact fun hm => ⟨_, hm, rfl⟩

theorem exists_step_of_label_A2 {t : GTree S O K} {y : S.Y} (h : t.label? = some y) (a : S.Act y) :
    ∃ s : Step t, s.actAt = some ⟨y, a⟩ := by
  cases t with
  | decision y' child =>
    simp only [GTree.label?, Option.some.injEq] at h
    subst h
    exact ⟨.dec a, rfl⟩
  | _ => simp [GTree.label?] at h

/-! ### Histories along derivations -/

variable {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type}
  (bk : ∀ {t : GTree S O K} {t' : GTree S' O K}, L t t' → Path t' → Path t)

theorem Ctx.back_isOutcome' :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → ∀ q' : Path t',
        (bk l q').subtree.isOutcome = q'.subtree.isOutcome) →
      ∀ q' : Path T', (h.back bk q').subtree.isOutcome = q'.subtree.isOutcome
  | _, _, .outcome _, _, .here => rfl
  | _, _, .here l, hl, q' => hl l List.mem_cons_self q'
  | _, _, .decision _ _, _, .here => rfl
  | _, _, .decision _ hc, hl, .cons (.dec b) q' =>
      Ctx.back_isOutcome' (hc b) (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)) q'
  | _, _, .ambiguity _ _, _, .here => rfl
  | _, _, .ambiguity _ hc, hl, .cons (.amb i) q' =>
      Ctx.back_isOutcome' (hc i) (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q'
  | _, _, .chance _ _ _, _, .here => rfl
  | _, _, .chance _ _ hc, hl, .cons (.chn i) q' =>
      Ctx.back_isOutcome' (hc i) (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q'

/-- every outcome of the old tree whose history satisfies `Q` is hit, if this holds locally -/
theorem Ctx.back_surj_outcome (Q : (Σ y : S.Y, S.Act y) → Prop) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → ∀ o : Path t, o.subtree.isOutcome = true →
        (∀ x ∈ o.decHist, Q x) → ∃ o' : Path t', bk l o' = o) →
      ∀ o : Path T, o.subtree.isOutcome = true → (∀ x ∈ o.decHist, Q x) →
        ∃ o' : Path T', h.back bk o' = o
  | _, _, .outcome _, _, .here, _, _ => ⟨.here, rfl⟩
  | _, _, .here l, hl, o, ho, hQ => hl l List.mem_cons_self o ho hQ
  | _, _, .decision _ _, _, .here, ho, _ => by simp [GTree.isOutcome] at ho
  | _, _, .decision y hc, hl, .cons (.dec a) o, ho, hQ => by
      obtain ⟨b, rfl⟩ : ∃ b, φ.actBack b = a := ⟨φ.act a, φ.actBack_act a⟩
      obtain ⟨o', ho'⟩ := Ctx.back_surj_outcome Q (hc b)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)) o ho
        (fun x hx => hQ x (List.mem_cons_of_mem _ hx))
      exact ⟨.cons (.dec b) o', congrArg _ ho'⟩
  | _, _, .ambiguity _ _, _, .here, ho, _ => by simp [GTree.isOutcome] at ho
  | _, _, .ambiguity _ hc, hl, .cons (.amb i) o, ho, hQ => by
      obtain ⟨o', ho'⟩ := Ctx.back_surj_outcome Q (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) o ho hQ
      exact ⟨.cons (.amb i) o', congrArg _ ho'⟩
  | _, _, .chance _ _ _, _, .here, ho, _ => by simp [GTree.isOutcome] at ho
  | _, _, .chance _ _ hc, hl, .cons (.chn i) o, ho, hQ => by
      obtain ⟨o', ho'⟩ := Ctx.back_surj_outcome Q (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) o ho hQ
      exact ⟨.cons (.chn i) o', congrArg _ ho'⟩

/-- the history of a back-mapped path is a `flatMap` image of the history, if this holds
locally and `F` undoes the relabelling -/
theorem Ctx.decHist_back_flatMap (F : (Σ y : S'.Y, S'.Act y) → List (Σ y : S.Y, S.Act y))
    (hF : ∀ (y : S.Y) (a : S.Act y), F ⟨φ.f y, φ.act a⟩ = [⟨y, a⟩]) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → ∀ q' : Path t',
        (bk l q').decHist = q'.decHist.flatMap F) →
      ∀ q' : Path T', (h.back bk q').decHist = q'.decHist.flatMap F
  | _, _, .outcome _, _, .here => rfl
  | _, _, .here l, hl, q' => hl l List.mem_cons_self q'
  | _, _, .decision _ _, _, .here => rfl
  | _, _, .decision y hc, hl, .cons (.dec b) q' => by
      have ih := Ctx.decHist_back_flatMap F hF (hc b)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)) q'
      have hb : F ⟨φ.f y, b⟩ = [⟨y, φ.actBack b⟩] := by
        have := hF y (φ.actBack b)
        rwa [φ.act_actBack] at this
      show ⟨y, φ.actBack b⟩ :: ((hc b).back bk q').decHist = (⟨φ.f y, b⟩ :: q'.decHist).flatMap F
      rw [List.flatMap_cons, hb, ih]
      rfl
  | _, _, .ambiguity _ _, _, .here => rfl
  | _, _, .ambiguity _ hc, hl, .cons (.amb i) q' =>
      Ctx.decHist_back_flatMap F hF (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q'
  | _, _, .chance _ _ _, _, .here => rfl
  | _, _, .chance _ _ hc, hl, .cons (.chn i) q' =>
      Ctx.decHist_back_flatMap F hF (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q'

end dech

section dechId
variable {S : Sig} {O : Type} {L : GTree S O K → GTree S O K → Type}
  (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)

/-- for signature-preserving rewrites: the old history contains the new one, and its other
entries satisfy `C`, if this holds locally -/
theorem Ctx.decHist_back_sub (C : (Σ y : S.Y, S.Act y) → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → ∀ q' : Path t',
        (∀ x ∈ (bk l q').decHist, x ∈ q'.decHist ∨ C x) ∧ ∀ x ∈ q'.decHist, x ∈ (bk l q').decHist) →
      ∀ q' : Path T',
        (∀ x ∈ (h.back bk q').decHist, x ∈ q'.decHist ∨ C x) ∧ ∀ x ∈ q'.decHist, x ∈ (h.back bk q').decHist
  | _, _, .outcome _, _, .here => ⟨fun _ h => by simp [Ctx.back, Path.decHist] at h, fun _ h => by simp [Path.decHist] at h⟩
  | _, _, .here l, hl, q' => hl l List.mem_cons_self q'
  | _, _, .decision _ _, _, .here => ⟨fun _ h => by simp [Ctx.back, Path.decHist] at h, fun _ h => by simp [Path.decHist] at h⟩
  | _, _, .decision y hc, hl, .cons (.dec b) q' => by
      have ih := Ctx.decHist_back_sub C (hc b)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)) q'
      show (∀ x ∈ (⟨y, b⟩ :: ((hc b).back bk q').decHist), x ∈ (⟨y, b⟩ :: q'.decHist) ∨ C x) ∧
        ∀ x ∈ (⟨y, b⟩ :: q'.decHist), x ∈ (⟨y, b⟩ :: ((hc b).back bk q').decHist)
      constructor
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Or.inl List.mem_cons_self
        · rcases ih.1 x hx with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih.2 x hx)
  | _, _, .ambiguity _ _, _, .here => ⟨fun _ h => by simp [Ctx.back, Path.decHist] at h, fun _ h => by simp [Path.decHist] at h⟩
  | _, _, .ambiguity _ hc, hl, .cons (.amb i) q' =>
      Ctx.decHist_back_sub C (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q'
  | _, _, .chance _ _ _, _, .here => ⟨fun _ h => by simp [Ctx.back, Path.decHist] at h, fun _ h => by simp [Path.decHist] at h⟩
  | _, _, .chance _ _ hc, hl, .cons (.chn i) q' =>
      Ctx.decHist_back_sub C (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) q'

end dechId

theorem flatMap_map_eq {α β : Type} (g : α → β) (F : β → List α) (hF : ∀ x, F (g x) = [x]) :
    ∀ l : List α, (l.map g).flatMap F = l
  | [] => rfl
  | x :: l => by rw [List.map_cons, List.flatMap_cons, hF, flatMap_map_eq g F hF l]; rfl

/-! ### The local rewrites -/

section IATdecLoc
variable {S : Sig} {O : Type} {ι κ : Ix}

theorem IATdec.decHist_bk {t t' : GTree (S.addLabel (.opt ι)) O K} (l : IATdec ι κ t t')
    (q' : Path t') : (IATdec.bk l q').decHist = q'.decHist := by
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
          | dec a =>
            cases a with
            | none => rfl
            | some i => rfl

theorem IATdec.isOutcome_bk {t t' : GTree (S.addLabel (.opt ι)) O K} (l : IATdec ι κ t t')
    (q' : Path t') : (IATdec.bk l q').subtree.isOutcome = q'.subtree.isOutcome := by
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
          | dec a =>
            cases a with
            | none => rfl
            | some i => rfl

theorem IATdec.surj_out {t t' : GTree (S.addLabel (.opt ι)) O K} (l : IATdec ι κ t t')
    (o : Path t) (ho : o.subtree.isOutcome = true) : ∃ o' : Path t', IATdec.bk l o' = o := by
  cases l with
  | pull inner other =>
    cases o with
    | here => simp [GTree.isOutcome] at ho
    | cons s o =>
      cases s with
      | dec a =>
        cases a with
        | none =>
          cases o with
          | here => exact Bool.noConfusion ho
          | cons s o =>
            cases s with
            | amb k => exact ⟨.cons (.amb k) (.cons (.dec none) o), rfl⟩
        | some i => exact ⟨.cons (.amb κ.default) (.cons (.dec (some i)) o), rfl⟩

end IATdecLoc

section IATchnLoc
variable {S : Sig} {O : Type}

theorem IATchn.decHist_bk {t t' : GTree S O K} (l : IATchn t t') (q' : Path t') :
    (IATchn.bk l q').decHist = q'.decHist := by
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
          | chn j =>
            cases j with
            | none => rfl
            | some i => rfl

theorem IATchn.isOutcome_bk {t t' : GTree S O K} (l : IATchn t t') (q' : Path t') :
    (IATchn.bk l q').subtree.isOutcome = q'.subtree.isOutcome := by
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
          | chn j =>
            cases j with
            | none => rfl
            | some i => rfl

theorem IATchn.surj_out {t t' : GTree S O K} (l : IATchn t t') (o : Path t)
    (ho : o.subtree.isOutcome = true) : ∃ o' : Path t', IATchn.bk l o' = o := by
  cases l with
  | pull ι κ p inner other =>
    cases o with
    | here => simp [GTree.isOutcome] at ho
    | cons s o =>
      cases s with
      | chn j =>
        cases j with
        | none =>
          cases o with
          | here => exact Bool.noConfusion ho
          | cons s o =>
            cases s with
            | amb k => exact ⟨.cons (.amb k) (.cons (.chn none) o), rfl⟩
        | some i => exact ⟨.cons (.amb κ.default) (.cons (.chn (some i)) o), rfl⟩

end IATchnLoc

section ReindexLoc
variable {S : Sig} {O : Type}

theorem Reindex.decHist_bk {t t' : GTree S O K} (l : Reindex t t') (q' : Path t') :
    (Reindex.bk l q').decHist = q'.decHist := by
  cases l with
  | amb ι ι' e child =>
    cases q' with
    | here => rfl
    | cons s q => cases s with | amb j => rfl
  | chn ι ι' e p child =>
    cases q' with
    | here => rfl
    | cons s q => cases s with | chn j => rfl

theorem Reindex.isOutcome_bk {t t' : GTree S O K} (l : Reindex t t') (q' : Path t') :
    (Reindex.bk l q').subtree.isOutcome = q'.subtree.isOutcome := by
  cases l with
  | amb ι ι' e child =>
    cases q' with
    | here => rfl
    | cons s q => cases s with | amb j => rfl
  | chn ι ι' e p child =>
    cases q' with
    | here => rfl
    | cons s q => cases s with | chn j => rfl

theorem Reindex.surj_out {t t' : GTree S O K} (l : Reindex t t') (o : Path t)
    (_ : o.subtree.isOutcome = true) : ∃ o' : Path t', Reindex.bk l o' = o := by
  cases l with
  | amb ι ι' e child =>
    cases o with
    | here => exact ⟨.here, rfl⟩
    | cons s o =>
      cases s with
      | amb i =>
        obtain ⟨j, rfl⟩ := e.surjective i
        exact ⟨.cons (.amb j) o, rfl⟩
  | chn ι ι' e p child =>
    cases o with
    | here => exact ⟨.here, rfl⟩
    | cons s o =>
      cases s with
      | chn i =>
        obtain ⟨j, rfl⟩ := e.surjective i
        exact ⟨.cons (.chn j) o, rfl⟩

end ReindexLoc

section ISTLoc
variable {S : Sig} {O : Type}

theorem IST.isOutcome_bk {t t' : GTree S O K} (l : IST t t') (q' : Path t') :
    (IST.bk l q').subtree.isOutcome = q'.subtree.isOutcome := by
  cases l <;> rfl

theorem IST.decHist_bk {t t' : GTree S O K} (l : IST t t') (q' : Path t') :
    (∀ x ∈ (IST.bk l q').decHist, x ∈ q'.decHist ∨ ∃ y ∈ l.label?, x.1 = y) ∧
      ∀ x ∈ q'.decHist, x ∈ (IST.bk l q').decHist := by
  cases l with
  | amb u => exact ⟨fun x hx => Or.inl hx, fun x hx => hx⟩
  | chn p u => exact ⟨fun x hx => Or.inl hx, fun x hx => hx⟩
  | dec y hy child =>
    refine ⟨fun x hx => ?_, fun x hx => List.mem_cons_of_mem _ hx⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Or.inr ⟨y, rfl, rfl⟩
    · exact Or.inl hx

theorem IST.surj_out {t t' : GTree S O K} (l : IST t t') (o : Path t)
    (ho : o.subtree.isOutcome = true) : ∃ o' : Path t', IST.bk l o' = o := by
  cases l with
  | amb u =>
    cases o with
    | here => simp [GTree.isOutcome] at ho
    | cons s o =>
      cases s with
      | amb i =>
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        exact ⟨o, rfl⟩
  | chn p u =>
    cases o with
    | here => simp [GTree.isOutcome] at ho
    | cons s o =>
      cases s with
      | chn i =>
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        exact ⟨o, rfl⟩
  | dec y hy child =>
    cases o with
    | here => simp [GTree.isOutcome] at ho
    | cons s o =>
      cases s with
      | dec a =>
        obtain rfl : a = (S.act y).default := hy _ _
        exact ⟨o, rfl⟩

end ISTLoc

section INDLoc
variable {S : Sig} {O : Type} {y' : S.Y} {ι : Ix}

/-- the history map of (IND): the merged entry becomes the two old ones -/
def IND.F (y' : S.Y) (ι : Ix) :
    (Σ z : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y,
      ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Act z) →
      List (Σ z : (S.addLabel (.opt ι)).Y, (S.addLabel (.opt ι)).Act z)
  | ⟨none, .inl c⟩ => [⟨none, none⟩, ⟨some y', c⟩]
  | ⟨none, .inr i⟩ => [⟨none, some i⟩]
  | ⟨some z, b⟩ => [⟨z, b⟩]

theorem IND.F_some (z : (S.addLabel (.opt ι)).Y) (b : (S.addLabel (.opt ι)).Act z) :
    IND.F y' ι ⟨some z, b⟩ = [⟨z, b⟩] := rfl

theorem decHist_relabelBack_IND {t : GTree (S.addLabel (.opt ι)) O K}
    (q : Path (t.relabel (IND.φ y' ι))) :
    (q.relabelBack (IND.φ y' ι)).decHist = q.decHist.flatMap (IND.F y' ι) := by
  rw [Path.decHist_relabel _ q, flatMap_map_eq _ _ (fun x => rfl)]

theorem isOutcome_relabelBack {S' : Sig} (φ : SigHom S S') {t : GTree S O K} (q : Path (t.relabel φ)) :
    (q.relabelBack φ).subtree.isOutcome = q.subtree.isOutcome := by
  rw [Path.subtree_relabelBack]
  cases (q.relabelBack φ).subtree <;> rfl

theorem IND.decHist_bk {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t')
    (q' : Path t') : (IND.bk l q').decHist = q'.decHist.flatMap (IND.F y' ι) := by
  cases l with
  | merge child' other =>
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | dec j =>
        cases j with
        | inl c =>
          exact congrArg (fun l => (⟨none, none⟩ : Σ z : (S.addLabel (.opt ι)).Y,
            (S.addLabel (.opt ι)).Act z) :: ⟨some y', c⟩ :: l) (decHist_relabelBack_IND q)
        | inr i =>
          exact congrArg (fun l => (⟨none, some i⟩ : Σ z : (S.addLabel (.opt ι)).Y,
            (S.addLabel (.opt ι)).Act z) :: l) (decHist_relabelBack_IND q)

theorem IND.isOutcome_bk {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t')
    (q' : Path t') : (IND.bk l q').subtree.isOutcome = q'.subtree.isOutcome := by
  cases l with
  | merge child' other =>
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | dec j =>
        cases j with
        | inl c => exact isOutcome_relabelBack _ q
        | inr i => exact isOutcome_relabelBack _ q

theorem IND.surj_out {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t')
    (o : Path t) (ho : o.subtree.isOutcome = true) : ∃ o' : Path t', IND.bk l o' = o := by
  cases l with
  | merge child' other =>
    cases o with
    | here => simp [GTree.isOutcome] at ho
    | cons s o =>
      cases s with
      | dec a =>
        cases a with
        | none =>
          cases o with
          | here => exact Bool.noConfusion ho
          | cons s o =>
            cases s with
            | dec c =>
              exact ⟨.cons (.dec (.inl c)) o.relabelA, congrArg
                (fun p : Path (child' c) =>
                  (Path.cons (.dec none) (Path.cons (.dec c) p) : Path (IND.T₀ child' other)))
                (Path.relabelBack_relabelA o)⟩
        | some i =>
          exact ⟨.cons (.dec (.inr i)) o.relabelA, congrArg
            (fun p : Path (other i) => (Path.cons (.dec (some i)) p : Path (IND.T₀ child' other)))
            (Path.relabelBack_relabelA o)⟩

end INDLoc

theorem flatMap_singleton_eq {α : Type} : ∀ l : List α, l.flatMap (fun x => [x]) = l
  | [] => rfl
  | x :: l => by rw [List.flatMap_cons, flatMap_singleton_eq l]; rfl

section CAMLoc
variable {S : Sig} {O : Type} {ι : Ix}

/-- the history map of a deletion: the node's new label goes back to its old one -/
def CAM.F (y₀ : S.Y) (e : S.Act y₀ ≃ (Ix.opt ι).T) :
    (Σ z : (S.addLabel ι).Y, (S.addLabel ι).Act z) → List (Σ z : S.Y, S.Act z)
  | ⟨none, i⟩ => [⟨y₀, e.symm (some i)⟩]
  | ⟨some z, b⟩ => [⟨z, b⟩]

theorem decHist_relabelBack_CAM (y₀ : S.Y) (e : S.Act y₀ ≃ (Ix.opt ι).T) {t : GTree S O K}
    (q : Path (t.relabel (S.addLabelHom ι))) :
    (q.relabelBack (S.addLabelHom ι)).decHist = q.decHist.flatMap (CAM.F y₀ e) := by
  rw [Path.decHist_relabel _ q, flatMap_map_eq _ _ (fun x => rfl)]

theorem CAM.decHist_bk' (y₀ : S.Y) (e : S.Act y₀ ≃ (Ix.opt ι).T) (child : S.Act y₀ → GTree S O K)
    (q' : Path (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι))) :
    (CAM.bk (.remove y₀ e child) q').decHist = q'.decHist.flatMap (CAM.F y₀ e) := by
  cases q' with
  | here => rfl
  | cons s q =>
    cases s with
    | dec i =>
      exact congrArg (fun l => (⟨y₀, e.symm (some i)⟩ : Σ z : S.Y, S.Act z) :: l)
        (decHist_relabelBack_CAM y₀ e q)

theorem CAM.isOutcome_bk' (y₀ : S.Y) (e : S.Act y₀ ≃ (Ix.opt ι).T) (child : S.Act y₀ → GTree S O K)
    (q' : Path (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι))) :
    (CAM.bk (.remove y₀ e child) q').subtree.isOutcome = q'.subtree.isOutcome := by
  cases q' with
  | here => rfl
  | cons s q =>
    cases s with
    | dec i => exact isOutcome_relabelBack _ q

theorem CAM.surj_out' (y₀ : S.Y) (e : S.Act y₀ ≃ (Ix.opt ι).T) (child : S.Act y₀ → GTree S O K)
    (o : Path (GTree.decision y₀ child)) (ho : o.subtree.isOutcome = true)
    (hQ : ∀ x ∈ o.decHist, x ≠ ⟨y₀, e.symm none⟩) :
    ∃ o' : Path (GTree.decision none fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)),
      CAM.bk (.remove y₀ e child) o' = o := by
  cases o with
  | here => exact Bool.noConfusion ho
  | cons s o =>
    cases s with
    | dec a =>
      have ha : e a ≠ none := fun h => hQ ⟨y₀, a⟩ List.mem_cons_self (by
        rw [show a = e.symm none by rw [← h, e.symm_apply_apply]])
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 ha
      have hai : e.symm (some i) = a := by rw [← hi, e.symm_apply_apply]
      subst hai
      exact ⟨.cons (.dec i) o.relabelA, congrArg
        (fun p => (Path.cons (.dec (e.symm (some i))) p : Path (GTree.decision y₀ child)))
        (Path.relabelBack_relabelA o)⟩

end CAMLoc

/-! ### The invariant and its propagation -/

namespace RF

/-- (MBF), strong form: some action of the node's label is such that every outcome whose
history takes it carries at least the forward value -/
def MBFi (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) (y : S.Y),
    p.subtree.label? = some y → ∃ a : S.Act y, ∀ o : Path T, o.subtree.isOutcome = true →
      (⟨y, a⟩ : Σ z : S.Y, S.Act z) ∈ o.decHist → R.Rf S ag T ε G p ≤ R.Rb S ag T ε G o

end RF

/-- variant 6 has the strong form of (MBF): the risk of the maximising action is counted, with
the same value, at every node of the information set; outside the group there is no risk -/
theorem odrsuw_MBFi : (odrsuw (ownerInfos K)).MBFi := by
  intro I O _ S ag T hT ε _ G p y hp
  show ∃ a : S.Act y, ∀ o : Path T, _ → _ → Rf_odrsuw ownerInfo ag G ε T p ≤ Rb_odrsuw ownerInfo ag G ε T o
  by_cases hG : ag y ∈ G
  · have hne : (S.act y).elems ≠ [] := List.ne_nil_of_mem (Ix.mem_elems _ (S.act y).default)
    obtain ⟨a, -, ha⟩ := exists_lmax_eq (rho_odrsuw_Dec ownerInfo ag G ε p y) hne
    refine ⟨a, fun o _ hm => ?_⟩
    rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε p hp, ha]
    unfold rho_odrsuw_Dec
    obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r => riskZ_odrsuw_Dec ownerInfo ag G ε τ r p y a
    obtain ⟨r, hr⟩ := exists_rmax_eq fun r => riskZ_odrsuw_Dec ownerInfo ag G ε τ r p y a
    rw [hτ, hr]
    obtain ⟨z, hz, hza⟩ := Path.exists_prefix_of_mem_decHist o hm
    have hzl := Step.label_of_actAt z.2 hza
    have hgd : z.1.subtree.isGdec ag G = true := by
      revert hzl
      generalize z.1.subtree = t
      intro hzl
      cases t <;> simp_all [GTree.label?, GTree.isGdec]
    unfold Rb_odrsuw
    refine le_trans ?_ (le_pmax _ τ)
    refine le_trans ?_ (le_rmax _ r)
    calc riskZ_odrsuw_Dec ownerInfo ag G ε τ r p y a
        = riskZ_odrsuw_Dec ownerInfo ag G ε τ r z.1 y a := riskZ_odrsuw_Dec_ownerInfo_congr ag G ε hp hzl τ r y a
      _ = riskZ_odrsuw ownerInfo ag G ε T τ r z.1 z.2 := (riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r z.1 z.2 hza).symm
      _ ≤ _ := le_pathSum_of_mem ag G _ (fun q s _ => riskZ_odrsuw_nonneg ownerInfo ag G ε τ r q s) o hz hgd
  · refine ⟨(S.act y).default, fun o _ _ => ?_⟩
    refine le_trans ?_ (Rb_odrsuw_nonneg ownerInfo ag G ε o)
    rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε p hp]
    refine lmax_le' _ le_rfl fun a _ => pmax_le fun τ => rmax_le fun r => ?_
    unfold riskZ_odrsuw_Dec
    refine lmax_le' _ le_rfl fun q _ => ?_
    have : (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) =
        pmin fun σ => likeAt ag G ε σ τ T r q :=
      pmin_congr fun σ => like_congr_mem ag G ε τ
        (fun z hz => Function.update_of_ne (by rintro rfl; exact hG hz) _ _) _ _
    rw [this, sub_self]

/-- the invariant: some action of the current node's label is such that every outcome whose
history takes it has orbit maximum at least `v` -/
def MBFInv (B : RF K) (v : K) (e : Config K) : Prop :=
  ∃ y : e.S.Y, e.p.subtree.label? = some y ∧ ∃ a : e.S.Act y, ∀ o : Path e.T,
    o.subtree.isOutcome = true → (⟨y, a⟩ : Σ z : e.S.Y, e.S.Act z) ∈ o.decHist →
      v ≤ orbitMaxOf B (Config.mk e.S e.ag e.T e.ε e.G o false)

theorem MBFInv.step {B : RF K} (hmax : HasMaxOf B) {v : K} {e' e : Config K} (hs : OrbitStep e' e)
    (hf : e'.fwd = true) (hw : e'.T.WF) (H : MBFInv B v e) : MBFInv B v e' := by
  cases hs with
  | eq h =>
    cases h with
    | own S ag ag' T ε G G' hm p b =>
      obtain ⟨y, hy, a, Ha⟩ := H
      exact ⟨y, hy, a, fun o ho hm' => (Ha o ho hm').trans (orbitMaxOf_le_of_deriv hmax
        (Deriv.single (OrbitStep.eq (EqStep.own S ag ag' T ε G G' hm o false))))⟩
    | igc S ag T hT ε G i i' hi hi' p b =>
      obtain ⟨y, hy, a, Ha⟩ := H
      exact ⟨y, hy, a, fun o ho hm' => (Ha o ho hm').trans (orbitMaxOf_le_of_deriv hmax
        (Deriv.single (OrbitStep.eq (EqStep.igc S ag T hT ε G i i' hi hi' o false))))⟩
    | ind => exact Bool.noConfusion hf
    | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
      obtain ⟨y, hy, a, Ha⟩ := H
      obtain ⟨z, hz⟩ := IND.label_some_of_not_local h hq hql
      obtain rfl : y = some z := Option.some.inj (hy.symm.trans hz)
      have hzb := Ctx.back_labelΦ IND.bk h (fun l _ q' z hz => IND.lab' l q' z hz) q z hz
      have hcz : T'.countLabel (some z) ≠ 0 := countLabel_ne_zero_of_label hz
      have hz1 : z ≠ none := by rintro rfl; exact hcz c4
      have hz2 : z ≠ some y' := by rintro rfl; exact hcz c5
      refine ⟨z, hzb, a, fun o ho hm => ?_⟩
      obtain ⟨o', rfl⟩ := Ctx.back_surj_outcome IND.bk (fun _ => True) h
        (fun l _ o ho _ => IND.surj_out l o ho) o ho (fun _ _ => trivial)
      have ho' : o'.subtree.isOutcome = true :=
        (Ctx.back_isOutcome' IND.bk h (fun l _ q' => IND.isOutcome_bk l q') o').symm.trans ho
      have hd := Ctx.decHist_back_flatMap IND.bk (IND.F y' ι) (fun _ _ => rfl) h
        (fun l _ q' => IND.decHist_bk l q') o'
      rw [hd, List.mem_flatMap] at hm
      obtain ⟨x', hx', hxF⟩ := hm
      have hx'e : x' = ⟨some z, a⟩ := by
        rcases x' with ⟨_ | w, b⟩
        · cases b with
          | inl c =>
            simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false] at hxF
            rcases hxF with ⟨rfl, -⟩ | ⟨rfl, -⟩
            · exact absurd rfl hz1
            · exact absurd rfl hz2
          | inr i =>
            simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false] at hxF
            obtain ⟨rfl, -⟩ := hxF
            exact absurd rfl hz1
        · simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false] at hxF
          obtain ⟨rfl, hab⟩ := hxF
          cases hab
          rfl
      rw [hx'e] at hx'
      exact (Ha o' ho' hx').trans (orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.eq
        (EqStep.ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 o' ho'))))
    | iat => exact Bool.noConfusion hf
    | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
      obtain ⟨y, hy, a, Ha⟩ := H
      have hyb := Ctx.back_label IATdec.bk h
        (fun l _ q' y hy => (IATdec.localSpecIM (K := K) ag G ε (fun _ => True)).lab l trivial q' y hy) q y hy
      refine ⟨y, hyb, a, fun o ho hm => ?_⟩
      obtain ⟨o', rfl⟩ := Ctx.back_surj_outcome IATdec.bk (fun _ => True) h
        (fun l _ o ho _ => IATdec.surj_out l o ho) o ho (fun _ _ => trivial)
      have ho' : o'.subtree.isOutcome = true :=
        (Ctx.back_isOutcome' IATdec.bk h (fun l _ q' => IATdec.isOutcome_bk l q') o').symm.trans ho
      have hd := Ctx.decHist_back_flatMap IATdec.bk (fun x => [x]) (fun _ _ => rfl) h
        (fun l _ q' => by rw [IATdec.decHist_bk, flatMap_singleton_eq]) o'
      rw [hd, flatMap_singleton_eq] at hm
      exact (Ha o' ho' hm).trans (orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.eq
        (EqStep.iat S ι κ ag T T' hT hT' h ε G c1 o' ho'))))
    | iatc => exact Bool.noConfusion hf
    | reidx => exact Bool.noConfusion hf
    | iatcf S ag T T' hT hT' h ε G q hq =>
      obtain ⟨y, hy, a, Ha⟩ := H
      have hyb := Ctx.back_label IATchn.bk h
        (fun l _ q' y hy => (IATchn.localSpec (K := K) ag G ε (fun _ => True)).lab l trivial q' y hy) q y hy
      refine ⟨y, hyb, a, fun o ho hm => ?_⟩
      obtain ⟨o', rfl⟩ := Ctx.back_surj_outcome IATchn.bk (fun _ => True) h
        (fun l _ o ho _ => IATchn.surj_out l o ho) o ho (fun _ _ => trivial)
      have ho' : o'.subtree.isOutcome = true :=
        (Ctx.back_isOutcome' IATchn.bk h (fun l _ q' => IATchn.isOutcome_bk l q') o').symm.trans ho
      have hd := Ctx.decHist_back_flatMap IATchn.bk (fun x => [x]) (fun _ _ => rfl) h
        (fun l _ q' => by rw [IATchn.decHist_bk, flatMap_singleton_eq]) o'
      rw [hd, flatMap_singleton_eq] at hm
      exact (Ha o' ho' hm).trans (orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.eq
        (EqStep.iatc S ag T T' hT hT' h ε G o' ho'))))
    | reidxf S ag T T' hT hT' h ε G q hq =>
      obtain ⟨y, hy, a, Ha⟩ := H
      have hyb := Ctx.back_label Reindex.bk h
        (fun l _ q' y hy => (Reindex.localSpec (K := K) ag G ε (fun _ => True)).lab l trivial q' y hy) q y hy
      refine ⟨y, hyb, a, fun o ho hm => ?_⟩
      obtain ⟨o', rfl⟩ := Ctx.back_surj_outcome Reindex.bk (fun _ => True) h
        (fun l _ o ho _ => Reindex.surj_out l o ho) o ho (fun _ _ => trivial)
      have ho' : o'.subtree.isOutcome = true :=
        (Ctx.back_isOutcome' Reindex.bk h (fun l _ q' => Reindex.isOutcome_bk l q') o').symm.trans ho
      have hd := Ctx.decHist_back_flatMap Reindex.bk (fun x => [x]) (fun _ _ => rfl) h
        (fun l _ q' => by rw [Reindex.decHist_bk, flatMap_singleton_eq]) o'
      rw [hd, flatMap_singleton_eq] at hm
      exact (Ha o' ho' hm).trans (orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.eq
        (EqStep.reidx S ag T T' hT hT' h ε G o' ho'))))
    | ist => exact Bool.noConfusion hf
    | istf S ag T T' hT hT' h hc ε G q hq =>
      obtain ⟨y, hy, a, Ha⟩ := H
      have hyb := Ctx.back_label IST.bk h
        (fun l hl q' y hy => (IST.localSpec (K := K) ag G ε (fun y => T'.countLabel y ≠ 0)).lab l
          (fun y hy hP => hP (hc _ hl y hy)) q' y hy) q y hy
      refine ⟨y, hyb, a, fun o ho hm => ?_⟩
      obtain ⟨o', rfl⟩ := Ctx.back_surj_outcome IST.bk (fun _ => True) h
        (fun l _ o ho _ => IST.surj_out l o ho) o ho (fun _ _ => trivial)
      have ho' : o'.subtree.isOutcome = true :=
        (Ctx.back_isOutcome' IST.bk h (fun l _ q' => IST.isOutcome_bk l q') o').symm.trans ho
      have hsub := Ctx.decHist_back_sub IST.bk (fun x => T'.countLabel x.1 = 0) h
        (fun l hl q' => ⟨fun x hx => ((IST.decHist_bk l q').1 x hx).imp id
          (fun ⟨y, hy, hxy⟩ => by rw [hxy]; exact hc _ hl y hy), (IST.decHist_bk l q').2⟩) o'
      have hm' : (⟨y, a⟩ : Σ z : S.Y, S.Act z) ∈ o'.decHist :=
        (hsub.1 _ hm).resolve_right (countLabel_ne_zero_of_label hy)
      exact (Ha o' ho' hm').trans (orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.eq
        (EqStep.ist S ag T T' hT hT' h hc ε G o' ho'))))
    | iso S S' φ hφ g ag ag' hag T T' h hT ε ε' hε G q b =>
      obtain ⟨y, hy, a, Ha⟩ := H
      obtain ⟨x, rfl, hx⟩ := h.back_label_of q hy
      refine ⟨x, hx, φ.actBack a, fun o ho hm => ?_⟩
      obtain ⟨o', rfl⟩ := h.back_surj o
      have ho' : o'.subtree.isOutcome = true := (h.atPos o').isOutcome_eq.trans ho
      have hm' : (⟨φ.f x, a⟩ : Σ z, S'.Act z) ∈ o'.decHist := by
        have := (h.mem_decHist_back hφ o' (a := φ.actBack a)).2 hm
        rwa [φ.act_actBack] at this
      exact (Ha o' ho' hm').trans (orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.eq
        (EqStep.iso S S' φ hφ g ag ag' hag T T' h hT ε ε' hε G o' false))))
  | eq' h =>
    cases h with
    | own S ag ag' T ε G G' hm p b =>
      obtain ⟨y, hy, a, Ha⟩ := H
      exact ⟨y, hy, a, fun o ho hm' => (Ha o ho hm').trans (orbitMaxOf_le_of_deriv hmax
        (Deriv.single (OrbitStep.eq' (EqStep.own S ag ag' T ε G G' hm o false))))⟩
    | igc S ag T hT ε G i i' hi hi' p b =>
      obtain ⟨y, hy, a, Ha⟩ := H
      exact ⟨y, hy, a, fun o ho hm' => (Ha o ho hm').trans (orbitMaxOf_le_of_deriv hmax
        (Deriv.single (OrbitStep.eq' (EqStep.igc S ag T hT ε G i i' hi hi' o false))))⟩
    | ind => exact Bool.noConfusion hf
    | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
      obtain ⟨y, hy, a, Ha⟩ := H
      obtain ⟨z, hz⟩ := IND.label_some_of_not_local h hq hql
      have hzb := Ctx.back_labelΦ IND.bk h (fun l _ q' z hz => IND.lab' l q' z hz) q z hz
      obtain rfl : y = z := Option.some.inj (hy.symm.trans hzb)
      refine ⟨some y, hz, a, fun o' ho' hm' => ?_⟩
      have hbo : (h.back IND.bk o').subtree.isOutcome = true :=
        (Ctx.back_isOutcome' IND.bk h (fun l _ q' => IND.isOutcome_bk l q') o').trans ho'
      have hd := Ctx.decHist_back_flatMap IND.bk (IND.F y' ι) (fun _ _ => rfl) h
        (fun l _ q' => IND.decHist_bk l q') o'
      have hmb : (⟨y, a⟩ : Σ z : (S.addLabel (.opt ι)).Y, (S.addLabel (.opt ι)).Act z) ∈
          (h.back IND.bk o').decHist := by
        rw [hd, List.mem_flatMap]
        exact ⟨_, hm', List.mem_singleton_self _⟩
      exact (Ha _ hbo hmb).trans (orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.eq'
        (EqStep.ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 o' ho'))))
    | iat => exact Bool.noConfusion hf
    | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
      obtain ⟨y, hy, a, Ha⟩ := H
      obtain ⟨z, hz⟩ := exists_label_of_isDecision hq
      have hzb := Ctx.back_label IATdec.bk h
        (fun l _ q' y hy => (IATdec.localSpecIM (K := K) ag G ε (fun _ => True)).lab l trivial q' y hy) q z hz
      obtain rfl : y = z := Option.some.inj (hy.symm.trans hzb)
      refine ⟨y, hz, a, fun o' ho' hm' => ?_⟩
      have hbo : (h.back IATdec.bk o').subtree.isOutcome = true :=
        (Ctx.back_isOutcome' IATdec.bk h (fun l _ q' => IATdec.isOutcome_bk l q') o').trans ho'
      have hmb : (⟨y, a⟩ : Σ z : (S.addLabel (.opt ι)).Y, (S.addLabel (.opt ι)).Act z) ∈
          (h.back IATdec.bk o').decHist := by
        rw [Ctx.decHist_back_flatMap IATdec.bk (fun x => [x]) (fun _ _ => rfl) h
          (fun l _ q' => by rw [IATdec.decHist_bk, flatMap_singleton_eq]) o', flatMap_singleton_eq]
        exact hm'
      exact (Ha _ hbo hmb).trans (orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.eq'
        (EqStep.iat S ι κ ag T T' hT hT' h ε G c1 o' ho'))))
    | iatc => exact Bool.noConfusion hf
    | reidx => exact Bool.noConfusion hf
    | iatcf S ag T T' hT hT' h ε G q hq =>
      obtain ⟨y, hy, a, Ha⟩ := H
      obtain ⟨z, hz⟩ := exists_label_of_isDecision hq
      have hzb := Ctx.back_label IATchn.bk h
        (fun l _ q' y hy => (IATchn.localSpec (K := K) ag G ε (fun _ => True)).lab l trivial q' y hy) q z hz
      obtain rfl : y = z := Option.some.inj (hy.symm.trans hzb)
      refine ⟨y, hz, a, fun o' ho' hm' => ?_⟩
      have hbo : (h.back IATchn.bk o').subtree.isOutcome = true :=
        (Ctx.back_isOutcome' IATchn.bk h (fun l _ q' => IATchn.isOutcome_bk l q') o').trans ho'
      have hmb : (⟨y, a⟩ : Σ z : S.Y, S.Act z) ∈ (h.back IATchn.bk o').decHist := by
        rw [Ctx.decHist_back_flatMap IATchn.bk (fun x => [x]) (fun _ _ => rfl) h
          (fun l _ q' => by rw [IATchn.decHist_bk, flatMap_singleton_eq]) o', flatMap_singleton_eq]
        exact hm'
      exact (Ha _ hbo hmb).trans (orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.eq'
        (EqStep.iatc S ag T T' hT hT' h ε G o' ho'))))
    | reidxf S ag T T' hT hT' h ε G q hq =>
      obtain ⟨y, hy, a, Ha⟩ := H
      obtain ⟨z, hz⟩ := exists_label_of_isDecision hq
      have hzb := Ctx.back_label Reindex.bk h
        (fun l _ q' y hy => (Reindex.localSpec (K := K) ag G ε (fun _ => True)).lab l trivial q' y hy) q z hz
      obtain rfl : y = z := Option.some.inj (hy.symm.trans hzb)
      refine ⟨y, hz, a, fun o' ho' hm' => ?_⟩
      have hbo : (h.back Reindex.bk o').subtree.isOutcome = true :=
        (Ctx.back_isOutcome' Reindex.bk h (fun l _ q' => Reindex.isOutcome_bk l q') o').trans ho'
      have hmb : (⟨y, a⟩ : Σ z : S.Y, S.Act z) ∈ (h.back Reindex.bk o').decHist := by
        rw [Ctx.decHist_back_flatMap Reindex.bk (fun x => [x]) (fun _ _ => rfl) h
          (fun l _ q' => by rw [Reindex.decHist_bk, flatMap_singleton_eq]) o', flatMap_singleton_eq]
        exact hm'
      exact (Ha _ hbo hmb).trans (orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.eq'
        (EqStep.reidx S ag T T' hT hT' h ε G o' ho'))))
    | ist => exact Bool.noConfusion hf
    | istf S ag T T' hT hT' h hc ε G q hq =>
      obtain ⟨y, hy, a, Ha⟩ := H
      obtain ⟨z, hz⟩ := exists_label_of_isDecision hq
      have hzb := Ctx.back_label IST.bk h
        (fun l hl q' y hy => (IST.localSpec (K := K) ag G ε (fun y => T'.countLabel y ≠ 0)).lab l
          (fun y hy hP => hP (hc _ hl y hy)) q' y hy) q z hz
      obtain rfl : y = z := Option.some.inj (hy.symm.trans hzb)
      refine ⟨y, hz, a, fun o' ho' hm' => ?_⟩
      have hbo : (h.back IST.bk o').subtree.isOutcome = true :=
        (Ctx.back_isOutcome' IST.bk h (fun l _ q' => IST.isOutcome_bk l q') o').trans ho'
      have hsub := Ctx.decHist_back_sub IST.bk (fun x => T'.countLabel x.1 = 0) h
        (fun l hl q' => ⟨fun x hx => ((IST.decHist_bk l q').1 x hx).imp id
          (fun ⟨y, hy, hxy⟩ => by rw [hxy]; exact hc _ hl y hy), (IST.decHist_bk l q').2⟩) o'
      exact (Ha _ hbo (hsub.2 _ hm')).trans (orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.eq'
        (EqStep.ist S ag T T' hT hT' h hc ε G o' ho'))))
    | iso S S' φ hφ g ag ag' hag T T' h hT ε ε' hε G q b =>
      obtain ⟨x, hx, a, Ha⟩ := H
      refine ⟨φ.f x, h.label_back q hx, φ.act a, fun o' ho' hm' => ?_⟩
      have hbo : (h.back o').subtree.isOutcome = true := (h.atPos o').isOutcome_eq.symm.trans ho'
      exact (Ha _ hbo ((h.mem_decHist_back hφ o').1 hm')).trans (orbitMaxOf_le_of_deriv hmax
        (Deriv.single (OrbitStep.eq' (EqStep.iso S S' φ hφ g ag ag' hag T T' h hT ε ε' hε G o'
          false))))
  | sub S ag T hT ε G H' hH p b =>
    obtain ⟨y, hy, a, Ha⟩ := H
    exact ⟨y, hy, a, fun o ho hm' => (Ha o ho hm').trans (orbitMaxOf_le_of_deriv hmax
      (Deriv.single (OrbitStep.sub S ag T hT ε G H' hH o false)))⟩
  | pam => exact Bool.noConfusion hf
  | cam S ι ag y₀ T T' hT hT' h ε G q hl hq hy c1 =>
    obtain ⟨y, hy', a', Ha⟩ := H
    obtain ⟨x₀, hx₀, hx₀y⟩ := List.map_eq_singleton_iff.1 hl
    obtain ⟨t, t', l, hlm, e1, e2⟩ := Ctx.exists_of_mem_localPositions CAM.bk
      (fun l => by cases l; rfl) h q (hq ▸ List.mem_singleton_self q)
    have hlx : (⟨t, t', l⟩ : Σ t t', CAM ι t t') = x₀ := by
      rw [hx₀] at hlm
      exact List.mem_singleton.1 hlm
    subst hlx
    cases l with
    | remove y₁ e child =>
      have hy₁ : y₁ = y₀ := hx₀y
      subst hy₁
      have hqlab : q.subtree.label? = some none := by rw [e1]; rfl
      obtain rfl : y = none := Option.some.inj (hy'.symm.trans hqlab)
      have hblab : (h.back CAM.bk q).subtree.label? = some y₁ := by rw [e2]; rfl
      have hloc1 : ∀ {t₁ t₁'} (l₁ : CAM ι t₁ t₁'), ⟨t₁, t₁', l₁⟩ ∈ h.locals →
          (⟨t₁, t₁', l₁⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y₁ e child⟩ := fun l₁ hl₁ => by
        rw [hx₀] at hl₁
        exact List.mem_singleton.1 hl₁
      refine ⟨y₁, hblab, e.symm (some a'), fun o ho hm => ?_⟩
      have hQ : ∀ x ∈ o.decHist, x ≠ ⟨y₁, e.symm none⟩ := by
        intro x hx hxe
        subst hxe
        have := decHist_unique hw o hm hx
        exact Option.some_ne_none _ (e.symm.injective this)
      obtain ⟨o', rfl⟩ := Ctx.back_surj_outcome CAM.bk (fun x => x ≠ ⟨y₁, e.symm none⟩) h
        (fun l₁ hl₁ o ho hQ => by
          have := hloc1 l₁ hl₁
          cases this
          exact CAM.surj_out' y₁ e child o ho hQ) o ho hQ
      have ho' : o'.subtree.isOutcome = true :=
        (Ctx.back_isOutcome' CAM.bk h (fun l₁ hl₁ q' => by
          have := hloc1 l₁ hl₁
          cases this
          exact CAM.isOutcome_bk' y₁ e child q') o').symm.trans ho
      have hd := Ctx.decHist_back_flatMap CAM.bk (CAM.F y₁ e) (fun _ _ => rfl) h
        (fun l₁ hl₁ q' => by
          have := hloc1 l₁ hl₁
          cases this
          exact CAM.decHist_bk' y₁ e child q') o'
      rw [hd, List.mem_flatMap] at hm
      obtain ⟨x', hx', hxF⟩ := hm
      have hx'e : x' = ⟨none, a'⟩ := by
        rcases x' with ⟨_ | w, b⟩
        · simp only [CAM.F, List.mem_singleton, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hxF
          have := Option.some.inj (e.symm.injective hxF)
          rw [this]
        · exfalso
          simp only [CAM.F, List.mem_singleton, Sigma.mk.inj_iff] at hxF
          obtain ⟨rfl, -⟩ := hxF
          obtain ⟨z, -, hza⟩ := Path.exists_prefix_of_mem_decHist o' hx'
          have hzl := Step.label_of_actAt z.2 hza
          have hback := Ctx.back_labelΦ CAM.bk h (fun l₁ hl₁ => by
            have := hloc1 l₁ hl₁
            cases this
            exact CAM.lab_bk e child) z.1 _ hzl
          have hpq : h.back CAM.bk z.1 = h.back CAM.bk q := path_eq_of_countLabel_one c1 hback hblab
          have := Ctx.eq_of_back_eq_local CAM.bk (fun l => by cases l; rfl) (fun l₁ => by
            cases l₁ with
            | remove _ e₁ child₁ => exact CAM.bk_here e₁ child₁) h q z.1
            (hq ▸ List.mem_singleton_self q) hpq
          rw [this, hqlab] at hzl
          cases hzl
      rw [hx'e] at hx'
      obtain ⟨⟨z1, z2⟩, hz, hza⟩ := Path.exists_prefix_of_mem_decHist o' hx'
      have hzl := Step.label_of_actAt z2 hza
      have hzq : z1 = q := by
        have := Ctx.mem_localPositions_of_label none (fun w => Option.some_ne_none w) h
          (fun l₁ hl₁ q₁ hq₁ => by
            have := hloc1 l₁ hl₁
            cases this
            exact CAM.loc e child q₁ hq₁) z1 hzl
        rw [hq, List.mem_singleton] at this
        exact this
      obtain ⟨r, hr⟩ := Path.eq_append_of_mem_prefixes o' hz
      subst hzq
      have hr' : r.subtree.isOutcome = true := by
        rw [hr, Path.subtree_append] at ho'
        exact ho'
      have step := OrbitStep.pam S ι ag y₁ T T' hT hT' h ε G z1 hl hq hy c1 r hr'
      rw [hr] at hx' ho' ⊢
      exact (Ha _ ho' hx').trans (orbitMaxOf_le_of_deriv hmax (Deriv.single step))

/-- forward moves keep the position at a decision node -/
theorem OrbitStep.isDecision_fwd {c c' : Config K} (hs : OrbitStep c c') (hf : c.fwd = true)
    (hd : c.p.subtree.isDecision = true) : c'.p.subtree.isDecision = true := by
  cases hs with
  | eq h =>
    cases h with
    | own => exact hd
    | igc => exact hd
    | ind => exact Bool.noConfusion hf
    | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql => exact hq
    | iat => exact Bool.noConfusion hf
    | iatf S ι κ ag T T' hT hT' h ε G c1 q hq => exact hq
    | iatc => exact Bool.noConfusion hf
    | reidx => exact Bool.noConfusion hf
    | iatcf S ag T T' hT hT' h ε G q hq => exact hq
    | reidxf S ag T T' hT hT' h ε G q hq => exact hq
    | ist => exact Bool.noConfusion hf
    | istf S ag T T' hT hT' h hc ε G q hq => exact hq
    | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
      exact (h.atPos q).isDecision_eq.trans hd
  | eq' h =>
    cases h with
    | own => exact hd
    | igc => exact hd
    | ind => exact Bool.noConfusion hf
    | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
      obtain ⟨z, hz⟩ := IND.label_some_of_not_local h hq hql
      exact GTree.isDecision_of_label
        (Ctx.back_labelΦ IND.bk h (fun l _ q' z hz => IND.lab' l q' z hz) q z hz)
    | iat => exact Bool.noConfusion hf
    | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
      obtain ⟨z, hz⟩ := exists_label_of_isDecision hq
      exact GTree.isDecision_of_label (Ctx.back_label IATdec.bk h
        (fun l _ q' y hy => (IATdec.localSpecIM (K := K) ag G ε (fun _ => True)).lab l trivial q' y hy) q z hz)
    | iatc => exact Bool.noConfusion hf
    | reidx => exact Bool.noConfusion hf
    | iatcf S ag T T' hT hT' h ε G q hq =>
      obtain ⟨z, hz⟩ := exists_label_of_isDecision hq
      exact GTree.isDecision_of_label (Ctx.back_label IATchn.bk h
        (fun l _ q' y hy => (IATchn.localSpec (K := K) ag G ε (fun _ => True)).lab l trivial q' y hy) q z hz)
    | reidxf S ag T T' hT hT' h ε G q hq =>
      obtain ⟨z, hz⟩ := exists_label_of_isDecision hq
      exact GTree.isDecision_of_label (Ctx.back_label Reindex.bk h
        (fun l _ q' y hy => (Reindex.localSpec (K := K) ag G ε (fun _ => True)).lab l trivial q' y hy) q z hz)
    | ist => exact Bool.noConfusion hf
    | istf S ag T T' hT hT' h hc ε G q hq =>
      obtain ⟨z, hz⟩ := exists_label_of_isDecision hq
      exact GTree.isDecision_of_label (Ctx.back_label IST.bk h
        (fun l hl q' y hy => (IST.localSpec (K := K) ag G ε (fun y => T'.countLabel y ≠ 0)).lab l
          (fun y hy hP => hP (hc _ hl y hy)) q' y hy) q z hz)
    | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
      exact (h.atPos q).isDecision_eq.symm.trans hd
  | sub => exact hd
  | pam => exact Bool.noConfusion hf
  | cam S ι ag y₀ T T' hT hT' h ε G q hl hq hy c1 =>
    obtain ⟨e, child, e1, -⟩ := CAM.setup h q hl hq
    show q.subtree.isDecision = true
    rw [e1]
    rfl

theorem Deriv.isDecision_fwd {c d : Config K} (hd : Deriv c d) (hf : c.fwd = true)
    (hp : c.p.subtree.isDecision = true) : d.p.subtree.isDecision = true := by
  induction hd with
  | refl => exact hp
  | tail hcd hs ih => exact hs.isDecision_fwd ((Deriv.fwd_eq hcd).trans hf) ih

namespace RF

variable {B : RF K}

/-- the orbit maximum of a base with the strong form of (MBF) has (MBF) -/
theorem subself_MBF (hmax : HasMaxOf B) (hB : B.MBFi) : B.subself.MBF := by
  intro I O _ S ag T hT ε _ G p hp
  have hpd : p.subtree.isDecision = true := by
    revert hp
    generalize p.subtree = t
    intro hp
    cases t <;> simp_all [GTree.isGdec, GTree.isDecision]
  obtain ⟨d, hd, hx⟩ := (orbitMaxOf_spec hmax (Config.mk S ag T ε G p true)).1
  have hdf : d.fwd = true := Deriv.fwd_eq hd
  have hdw : d.T.WF := hd.wf hT
  have hdd := hd.isDecision_fwd rfl hpd
  obtain ⟨y, hy⟩ := exists_label_of_isDecision hdd
  have Hd : MBFInv B (d.val B) d := by
    obtain ⟨a, ha⟩ := hB d.S d.ag d.T hdw d.ε d.G d.p y hy
    refine ⟨y, hy, a, fun o ho hm => ?_⟩
    have hv : d.val B = B.Rf d.S d.ag d.T d.ε d.G d.p := by
      rcases d with ⟨S, ag, T, ε, G, p, b⟩
      cases hdf
      rfl
    rw [hv]
    exact (ha o ho hm).trans (le_orbitMaxOf hmax (self_mem_orbitOf B _))
  have key : ∀ e, Deriv e d → e.fwd = true → e.T.WF → MBFInv B (d.val B) e := by
    intro e he
    induction he using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ _ => Hd
    | head hs _ ih =>
      exact fun hf hw => MBFInv.step hmax hs hf hw (ih ((OrbitStep.fwd_eq hs).trans hf) (hs.wf hw))
  obtain ⟨y', hy', a, Ha⟩ := key _ hd rfl hT
  obtain ⟨s, hs⟩ := exists_step_of_label_A2 hy' a
  refine ⟨s.profile S.defaultProfile, .cons s (Path.followTo (s.profile S.defaultProfile) s.target),
    Path.followTo_isOutcome _ _, Step.follows_cons_profile ag G s _, ?_⟩
  have hout : (p.append (.cons s (Path.followTo (s.profile S.defaultProfile) s.target))).subtree.isOutcome
      = true := by
    rw [Path.subtree_append]
    exact Path.followTo_isOutcome _ _
  have hm := Path.mem_decHist_of_prefix (p.append (.cons s (Path.followTo (s.profile S.defaultProfile) s.target)))
    (Path.mem_prefixes_append_cons p s _) hs
  show orbitMaxOf B (Config.mk S ag T ε G p true) ≤ orbitMaxOf B (Config.mk S ag T ε G _ false)
  rw [hx]
  exact Ha _ hout hm

end RF

theorem odrsuw_h_MBF : (odrsuw_h K).MBF := RF.subself_MBF hasMax odrsuw_MBFi

end Responsibility

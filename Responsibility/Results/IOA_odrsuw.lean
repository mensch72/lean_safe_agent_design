import Responsibility.Results.ReachSim
import Responsibility.Results.IOA_odqsuw

set_option linter.unusedSectionVars false

/-!
# Variant 6 satisfies (IOAci)

The argument of variant 5 (`Results/IOA_odqsuw.lean`), with the global scenario correspondences
carrying the reachability data of `ScenCorr`: a scenario `(τ', (i, r'))` of the new tree (the
former decision node of the non-member resolved to `i`) corresponds to the scenario
`(update τ' y i, r')` of the old tree, and conversely `(τ, r)` to `(τ, (τ y, r))`.  Profile
changes at the rewritten nodes of different branches are combined as in `Ctx.gdomM`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section reachcongr
variable (ag : OwnerMap S I) (G : Group I)

/-- reachability only depends on the others' profile at the labels occurring in the tree -/
theorem Path.reachable_congr_labels {τ τ' : Profile S} :
    ∀ {t : GTree S O K}, (∀ y, Occ y t → τ y = τ' y) → ∀ (r : Res t) (q : Path t),
      Path.reachable ag G τ r q = Path.reachable ag G τ' r q
  | _, _, _, .here => rfl
  | .decision y child, h, r, .cons (.dec a) q => by
      show ((decide (ag y ∈ G) || decide (τ y = a)) && Path.reachable ag G τ (r a) q) =
        ((decide (ag y ∈ G) || decide (τ' y = a)) && Path.reachable ag G τ' (r a) q)
      rw [h y Occ.decision_self]
      exact congrArg (fun b => (decide (ag y ∈ G) || decide (τ' y = a)) && b)
        (Path.reachable_congr_labels (t := child a) (fun z hz => h z (Occ.of_step (.dec a) hz)) (r a) q)
  | .ambiguity _ child, h, (i, r), .cons (.amb j) q => by
      show (decide (i = j) && Path.reachable ag G τ (r j) q) =
        (decide (i = j) && Path.reachable ag G τ' (r j) q)
      exact congrArg (fun b => decide (i = j) && b)
        (Path.reachable_congr_labels (t := child j) (fun z hz => h z (Occ.of_step (.amb j) hz)) (r j) q)
  | .chance _ p child, h, r, .cons (.chn j) q => by
      show (decide (0 < p j) && Path.reachable ag G τ (r j) q) =
        (decide (0 < p j) && Path.reachable ag G τ' (r j) q)
      exact congrArg (fun b => decide (0 < p j) && b)
        (Path.reachable_congr_labels (t := child j) (fun z hz => h z (Occ.of_step (.chn j) hz)) (r j) q)

end reachcongr

section global
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- every scenario of the new tree has a corresponding scenario of the old tree, with the
others' profile changed only at `M`-labels occurring in the old tree -/
def GCorrM (M P : S.Y → Prop) {T T' : GTree S O K} (f : Path T' → Path T) : Prop :=
  ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
    (∀ y, τ y ≠ τ' y → M y ∧ Occ y T) ∧ ScenCorr ag G ε f P τ r τ' r'

/-- the converse, with the same others' profile -/
def GCorr' (P : S.Y → Prop) {T T' : GTree S O K} (f : Path T' → Path T) : Prop :=
  ∀ (τ : Profile S) (r : Res T), ∃ r' : Res T', ScenCorr ag G ε f P τ r τ r'

variable {L : GTree S O K → GTree S O K → Type}
  (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)

theorem Ctx.gcorrM (hroot : ∀ {t t' : GTree S O K} (l : L t t'), bk l .here = .here)
    (M P : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        GCorrM ag G ε M P (bk l)) →
      T.WF → UniqM M T → GCorrM ag G ε M P (h.back bk)
  | _, _, .outcome o, _, _, _ => fun τ' r' =>
      ⟨τ', (), fun _ h => absurd rfl h,
        { pos := fun σ q' _ => by
            cases q' with
            | here => rfl
            | cons s _ => cases s
          reach := fun q' _ => by
            cases q' with
            | here => rfl
            | cons s _ => cases s
          surj := fun q y _ hy _ => by
            cases q with
            | here => simp [GTree.label?] at hy
            | cons s _ => cases s }⟩
  | _, _, .here l, hL, hwf, hU => hL l List.mem_cons_self hwf hU
  | _, _, .decision y hc, hL, hwf, hU => fun τ' r' => by
      choose τ r hτ hl using fun a => Ctx.gcorrM hroot M P (hc a)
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
      have hre : ∀ (a : S.Act y) (r : Res _) (q : Path _),
          Path.reachable ag G (τ a) r q = Path.reachable ag G τ₀ r q := fun a r q =>
        Path.reachable_congr_labels ag G (fun z hz => (h₂ a z hz).symm) r q
      refine ⟨τ₀, fun a => r a, fun y' hy' => ?_, ⟨⟨fun σ q' hq' => ?_, fun q' hq' => ?_⟩,
        fun q z hP hz hq => ?_⟩⟩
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
            · rw [hy]; exact h1
            · exact (hre b (r b) _).symm.trans ((hl b).reach q' hq')
      · cases q with
        | here => exact ⟨.here, rfl, hz, rfl⟩
        | cons s q₁ =>
          cases s with
          | dec b =>
            obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
            obtain ⟨q', hq'b, hq'y, hq'r⟩ := (hl b).surj q₁ z hP hz ((hre b (r b) q₁).trans hq)
            have h1' : (decide (ag y ∈ G) || decide (τ' y = b)) = true := by rw [← hy]; exact h1
            exact ⟨.cons (.dec b) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1', hq'r⟩⟩
  | _, _, .ambiguity κ hc, hL, hwf, hU => fun τ' r' => by
      obtain ⟨i, r'⟩ := r'
      choose τ r hτ hl using fun j => Ctx.gcorrM hroot M P (hc j)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.ambiguity j)
        (hU.step (.amb j)) τ' (r' j)
      obtain ⟨τ₀, h₁, h₂⟩ := exists_combine_profile _ M τ' τ hτ (fun i j y' hM hi hj => by
        obtain ⟨q, hq⟩ := hi
        obtain ⟨q', hq'⟩ := hj
        have := hU y' hM (.cons (.amb i) q) (.cons (.amb j) q') hq hq'
        exact Step.amb.inj (Path.cons.inj this).1)
      have hre : ∀ (j : κ.T) (r : Res _) (q : Path _),
          Path.reachable ag G (τ j) r q = Path.reachable ag G τ₀ r q := fun j r q =>
        Path.reachable_congr_labels ag G (fun z hz => (h₂ j z hz).symm) r q
      refine ⟨τ₀, (i, fun j => r j), fun y' hy' => ?_, ⟨⟨fun σ q' hq' => ?_, fun q' hq' => ?_⟩,
        fun q z hP hz hq => ?_⟩⟩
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
            exact (Bool.and_eq_true _ _).mpr ⟨h1, (hre j (r j) _).symm.trans ((hl j).reach q' hq')⟩
      · cases q with
        | here => simp [GTree.label?] at hz
        | cons s q₁ =>
          cases s with
          | amb j =>
            obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
            obtain ⟨q', hq'b, hq'y, hq'r⟩ := (hl j).surj q₁ z hP hz ((hre j (r j) q₁).trans hq)
            exact ⟨.cons (.amb j) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1, hq'r⟩⟩
  | _, _, .chance κ p hc, hL, hwf, hU => fun τ' r' => by
      choose τ r hτ hl using fun j => Ctx.gcorrM hroot M P (hc j)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.chance.2.2 j)
        (hU.step (.chn j)) τ' (r' j)
      obtain ⟨τ₀, h₁, h₂⟩ := exists_combine_profile _ M τ' τ hτ (fun i j y' hM hi hj => by
        obtain ⟨q, hq⟩ := hi
        obtain ⟨q', hq'⟩ := hj
        have := hU y' hM (.cons (.chn i) q) (.cons (.chn j) q') hq hq'
        exact Step.chn.inj (Path.cons.inj this).1)
      have hre : ∀ (j : κ.T) (r : Res _) (q : Path _),
          Path.reachable ag G (τ j) r q = Path.reachable ag G τ₀ r q := fun j r q =>
        Path.reachable_congr_labels ag G (fun z hz => (h₂ j z hz).symm) r q
      refine ⟨τ₀, fun j => r j, fun y' hy' => ?_, ⟨⟨fun σ q' hq' => ?_, fun q' hq' => ?_⟩,
        fun q z hP hz hq => ?_⟩⟩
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
            exact (Bool.and_eq_true _ _).mpr ⟨h1, (hre j (r j) _).symm.trans ((hl j).reach q' hq')⟩
      · cases q with
        | here => simp [GTree.label?] at hz
        | cons s q₁ =>
          cases s with
          | chn j =>
            obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
            obtain ⟨q', hq'b, hq'y, hq'r⟩ := (hl j).surj q₁ z hP hz ((hre j (r j) q₁).trans hq)
            exact ⟨.cons (.chn j) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1, hq'r⟩⟩

theorem Ctx.gcorr' (hroot : ∀ {t t' : GTree S O K} (l : L t t'), bk l .here = .here) (P : S.Y → Prop) :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → GCorr' ag G ε P (bk l)) →
      GCorr' ag G ε P (h.back bk)
  | _, _, .outcome o, _ => fun τ r =>
      ⟨(),
        { pos := fun σ q' _ => by
            cases q' with
            | here => rfl
            | cons s _ => cases s
          reach := fun q' _ => by
            cases q' with
            | here => rfl
            | cons s _ => cases s
          surj := fun q y _ hy _ => by
            cases q with
            | here => simp [GTree.label?] at hy
            | cons s _ => cases s }⟩
  | _, _, .here l, hL => hL l List.mem_cons_self
  | _, _, .decision y hc, hL => fun τ r => by
      choose r' hl using fun a => Ctx.gcorr' hroot P (hc a)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩)) τ (r a)
      refine ⟨fun a => r' a, ⟨⟨fun σ q' hq' => ?_, fun q' hq' => ?_⟩, fun q z hP hz hq => ?_⟩⟩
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
            exact (Bool.and_eq_true _ _).mpr ⟨h1, (hl b).reach q' hq'⟩
      · cases q with
        | here => exact ⟨.here, rfl, hz, rfl⟩
        | cons s q₁ =>
          cases s with
          | dec b =>
            obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
            obtain ⟨q', hq'b, hq'y, hq'r⟩ := (hl b).surj q₁ z hP hz hq
            exact ⟨.cons (.dec b) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1, hq'r⟩⟩
  | _, _, .ambiguity κ hc, hL => fun τ r => by
      obtain ⟨i, r⟩ := r
      choose r' hl using fun j => Ctx.gcorr' hroot P (hc j)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) τ (r j)
      refine ⟨(i, fun j => r' j), ⟨⟨fun σ q' hq' => ?_, fun q' hq' => ?_⟩, fun q z hP hz hq => ?_⟩⟩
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
            exact (Bool.and_eq_true _ _).mpr ⟨h1, (hl j).reach q' hq'⟩
      · cases q with
        | here => simp [GTree.label?] at hz
        | cons s q₁ =>
          cases s with
          | amb j =>
            obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
            obtain ⟨q', hq'b, hq'y, hq'r⟩ := (hl j).surj q₁ z hP hz hq
            exact ⟨.cons (.amb j) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1, hq'r⟩⟩
  | _, _, .chance κ p hc, hL => fun τ r => by
      choose r' hl using fun j => Ctx.gcorr' hroot P (hc j)
        (fun l hl => hL l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) τ (r j)
      refine ⟨fun j => r' j, ⟨⟨fun σ q' hq' => ?_, fun q' hq' => ?_⟩, fun q z hP hz hq => ?_⟩⟩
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
            exact (Bool.and_eq_true _ _).mpr ⟨h1, (hl j).reach q' hq'⟩
      · cases q with
        | here => simp [GTree.label?] at hz
        | cons s q₁ =>
          cases s with
          | chn j =>
            obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
            obtain ⟨q', hq'b, hq'y, hq'r⟩ := (hl j).surj q₁ z hP hz hq
            exact ⟨.cons (.chn j) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1, hq'r⟩⟩

end global

/-! ### The local correspondences of (IOAci) -/

section localIOA
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem IOA.gcorrM_local {t t' : GTree S O K} (l : IOA t t') (M P : S.Y → Prop) (hM : M l.label)
    (hP : ¬ P l.label) (hG : ag l.label ∉ G) (hwf : t.WF) : GCorrM ag G ε M P (IOA.bk l) := by
  cases l with
  | toAmb y child =>
    rintro τ' ⟨i, r'⟩
    have hG' : ag y ∉ G := hG
    have hP' : ¬ P y := hP
    have hfresh : ∀ a y', Occ y' (child a) → y' ≠ y := fun a y' hy' hne => by
      subst hne
      exact (occ_iff_countLabel_ne_zero y' (child a)).1 hy' (hwf.countLabel_child a)
    have hre : ∀ (a : S.Act y) (r : Res (child a)) (q : Path (child a)),
        Path.reachable ag G τ' r q = Path.reachable ag G (Function.update τ' y i) r q :=
      fun a r q => Path.reachable_congr_labels ag G
        (fun y' hy' => (Function.update_of_ne (hfresh a y' hy') i τ').symm) r q
    refine ⟨Function.update τ' y i, r', fun y' hy' => ?_, ⟨⟨fun σ q' _ => ?_, fun q' hq' => ?_⟩,
      fun q z hPz hz hq => ?_⟩⟩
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
          · simp [Function.update_self, hia]
          · exact (hre a (r' a) _).symm.trans hq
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
            rcases (Bool.or_eq_true _ _).mp h1 with h | h
            · exact absurd (of_decide_eq_true h) hG'
            · have := of_decide_eq_true h
              rwa [Function.update_self] at this
          exact ⟨.cons (.amb a) q₁, rfl, hz,
            (Bool.and_eq_true _ _).mpr ⟨by simp [hia], (hre a (r' a) q₁).trans hq⟩⟩

theorem IOA.gcorr'_local {t t' : GTree S O K} (l : IOA t t') (P : S.Y → Prop) (hP : ¬ P l.label)
    (hG : ag l.label ∉ G) : GCorr' ag G ε P (IOA.bk l) := by
  cases l with
  | toAmb y child =>
    intro τ r
    have hG' : ag y ∉ G := hG
    have hP' : ¬ P y := hP
    refine ⟨(τ y, r), ⟨⟨fun σ q' _ => ?_, fun q' hq' => ?_⟩, fun q z hPz hz hq => ?_⟩⟩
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
          exact (Bool.and_eq_true _ _).mpr ⟨by simp [hya], hq⟩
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
            rcases (Bool.or_eq_true _ _).mp h1 with h | h
            · exact absurd (of_decide_eq_true h) hG'
            · exact of_decide_eq_true h
          exact ⟨.cons (.amb a) q₁, rfl, hz, (Bool.and_eq_true _ _).mpr ⟨by simp [hya], hq⟩⟩

variable {T T' : GTree S O K}

theorem IOA.gcorrM (hT : T.WF) (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0) :
    GCorrM ag G ε (fun y => ∃ x ∈ h.locals, x.2.2.label = y) (Occ · T') (h.back IOA.bk) :=
  Ctx.gcorrM ag G ε IOA.bk IOA.bk_here _ _ h
    (fun l hl hwf _ => IOA.gcorrM_local ag G ε l _ _ ⟨_, hl, rfl⟩
      (fun hocc => (occ_iff_countLabel_ne_zero _ T').1 hocc (hcond _ hl).2.2) (hcond _ hl).1 hwf)
    hT (IOA.uniq h fun x hx => (hcond x hx).2.1)

theorem IOA.gcorr' (h : Ctx (SigHom.id S) IOA T T')
    (hcond : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0) :
    GCorr' ag G ε (Occ · T') (h.back IOA.bk) :=
  Ctx.gcorr' ag G ε IOA.bk IOA.bk_here _ h fun l hl => IOA.gcorr'_local ag G ε l _
    (fun hocc => (occ_iff_countLabel_ne_zero _ T').1 hocc (hcond _ hl).2.2) (hcond _ hl).1

end localIOA

/-- variant 6 satisfies (IOAci) -/
theorem odrsuw_IOAci : (odrsuw (ownerInfos K)).IOAci := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IOA.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  have H1 : ∀ (τ' : Profile S) (r' : Res T'), ∃ (τ : Profile S) (r : Res T),
      ScenCorr ag G ε (h.back IOA.bk) (Occ · T') τ r τ' r' := fun τ' r' =>
    let ⟨τ, r, _, hc⟩ := IOA.gcorrM ag G ε hT h hcond τ' r'
    ⟨τ, r, hc⟩
  exact ⟨fun _ => Rb_odrsuw_eq_of_corr hs (fun _ hy => hy) H1 (IOA.gcorr' ag G ε h hcond) q',
    fun hd => Rf_odrsuw_eq_of_corr hs (fun _ hy => hy) H1 (IOA.gcorr' ag G ε h hcond) q' hd⟩

end Responsibility

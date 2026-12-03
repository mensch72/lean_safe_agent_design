import Responsibility.Results.ReachSim
import Responsibility.Results.Prop2

set_option linter.unusedSectionVars false

/-!
# Variant 6 satisfies the uncertainty invariances

(IST), (IZP′), (ICPs), (INA) and (INP) for variant 6.  For each local rewrite a relation
between the resolutions of its two sides is given under which the likelihoods agree at the
root and at all reachable positions, reachable positions map to reachable positions, and
every reachable labelled position of the old tree is hit (`ReachSpec`); the derivation-level
invariance then follows as for (IAT) (`ReachSpec.Rb_odrsuw_eq`, `ReachSpec.Rf_odrsuw_eq`), with the
prefix correspondence already used for variants 2–4 (`Prop2.lean`).

Two of the rewrites need well-formedness of the old tree: the single branch of a sure-thing
chance node has probability one (IST), and probabilities are nonnegative, so that a branch of
the merged chance node is reachable iff both original branches are (INP).  The decision case
of (IST) needs the axiom's side condition: the eliminated label does not occur in the new
tree, so the eliminated root position need not be hit.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem Res.extendAmb_self {ι : Ix} {child : ι.T → GTree S O K} (i : ι.T) (r : Res (child i)) :
    (Res.extendAmb i r : Res (.ambiguity ι child)).2 i = r := by
  simp [Res.extendAmb]

section specs
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-! ### (IST) -/

/-- the scenario relation of (IST): the old node's only branch is resolved as the new tree -/
def IST.Rel : ∀ {t t' : GTree S O K}, IST t t' → Res t → Res t' → Prop
  | _, _, .amb _, r, r' => r.2 0 = r'
  | _, _, .chn _ _, r, r' => r 0 = r'
  | _, _, .dec y _ _, r, r' => r (S.act y).default = r'

theorem IST.reachSpec (P : S.Y → Prop) :
    ReachSpec (K := K) ag G ε IST.bk (fun l => ∀ y ∈ l.label?, ¬ P y) P IST.Rel where
  ex := by
    intro t t' l _ _ r'
    cases l with
    | amb u => exact ⟨(0, fun _ => r'), rfl⟩
    | chn p u => exact ⟨fun _ => r', rfl⟩
    | dec y hy child => exact ⟨Res.extendDec (S.act y).default r', Res.extendDec_self _ _⟩
  ex' := by
    intro t t' l _ _ r
    cases l with
    | amb u => exact ⟨r.2 0, rfl⟩
    | chn p u => exact ⟨r 0, rfl⟩
    | dec y hy child => exact ⟨r (S.act y).default, rfl⟩
  root := by
    intro t t' l hwf _ r r' hrel σ τ
    cases l with
    | amb u =>
      obtain ⟨i, r⟩ := r
      obtain rfl := Fin.one_eq_zero' i
      replace hrel : r 0 = r' := hrel
      show like ag G ε σ τ t' r' = like ag G ε σ τ t' (r 0)
      rw [hrel]
    | chn p u =>
      replace hrel : r 0 = r' := hrel
      show like ag G ε σ τ t' r' = like ag G ε σ τ (.chance (.fin 0) p fun _ => t') r
      simp [like, Ix.elems, List.finRange_succ, IST.prob_eq_one p hwf, hrel]
    | dec y hy child =>
      replace hrel : r (S.act y).default = r' := hrel
      show like ag G ε σ τ (child (S.act y).default) r' = like ag G ε σ τ (.decision y child) r
      simp only [like]
      rw [hy (if ag y ∈ G then σ y else τ y) (S.act y).default, hrel]
  pos := by
    intro t t' l _ _ r r' hrel σ τ q' _
    cases l with
    | amb u =>
      obtain ⟨i, r⟩ := r
      replace hrel : r 0 = r' := hrel
      show likeAt ag G ε σ τ t' r' q' = likeAt ag G ε σ τ t' (r 0) q'
      rw [hrel]
    | chn p u =>
      replace hrel : r 0 = r' := hrel
      show likeAt ag G ε σ τ t' r' q' = likeAt ag G ε σ τ t' (r 0) q'
      rw [hrel]
    | dec y hy child =>
      replace hrel : r (S.act y).default = r' := hrel
      show likeAt ag G ε σ τ _ r' q' = likeAt ag G ε σ τ _ (r (S.act y).default) q'
      rw [hrel]
  reach := by
    intro t t' l hwf _ r r' hrel τ q' hq'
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
        ⟨by simp [hy (τ y) (S.act y).default], by rw [hrel]; exact hq'⟩
  surj := by
    intro t t' l _ hg r r' hrel τ q y hP hy hq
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

/-! ### (IZP) -/

/-- the scenario relation of (IZP): the remaining branches are resolved alike -/
def IZP.Rel : ∀ {t t' : GTree S O K}, IZP t t' → Res t → Res t' → Prop
  | _, _, .zero _ _ _ _, r, r' => ∀ i, r (some i) = r' i

theorem IZP.like_rel {ι : Ix} (p : (Ix.opt ι).T → K) (child : (Ix.opt ι).T → GTree S O K)
    (h : p none = 0) (r : Res (.chance (.opt ι) p child))
    (r' : Res (.chance ι (fun i => p (some i)) fun i => child (some i)))
    (hrel : ∀ i, r (some i) = r' i) (σ τ : Profile S) :
    like ag G ε σ τ (.chance ι (fun i => p (some i)) fun i => child (some i)) r' =
      like ag G ε σ τ (.chance (.opt ι) p child) r := by
  simp only [like, Ix.elems, List.map_cons, List.sum_cons, List.map_map, h, zero_mul, zero_add,
    Function.comp_def, hrel]

theorem IZP.reachSpec : ReachSpec (K := K) ag G ε IZP.bk (fun _ => True) (fun _ => True) IZP.Rel where
  ex := by
    intro t t' l _ _ r'
    cases l with
    | zero ι p child h =>
      exact ⟨fun j => match j with | none => Res.default (child none) | some i => r' i,
        fun _ => rfl⟩
  ex' := by
    intro t t' l _ _ r
    cases l with
    | zero ι p child h => exact ⟨fun i => r (some i), fun _ => rfl⟩
  root := by
    intro t t' l _ _ r r' hrel σ τ
    cases l with
    | zero ι p child h => exact IZP.like_rel ag G ε p child h r r' hrel σ τ
  pos := by
    intro t t' l _ _ r r' hrel σ τ q' _
    cases l with
    | zero ι p child h =>
      replace hrel : ∀ i, r (some i) = r' i := hrel
      cases q' with
      | here => exact IZP.like_rel ag G ε p child h r r' hrel σ τ
      | cons s q =>
        cases s with
        | chn i =>
          show likeAt ag G ε σ τ (child (some i)) (r' i) q =
            likeAt ag G ε σ τ (child (some i)) (r (some i)) q
          rw [hrel i]
  reach := by
    intro t t' l _ _ r r' hrel τ q' hq'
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
  surj := by
    intro t t' l _ _ r r' hrel τ q y _ hy hq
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

/-! ### (ICPs) -/

/-- the scenario relation of (ICPs): the branch selected in the new tree is the one selected
in the old tree (the clone standing for its original), and it is resolved alike -/
def ICP.Rel : ∀ {t t' : GTree S O K}, ICP t t' → Res t → Res t' → Prop
  | _, _, .clone _ _ i, (k, f), (j', g) =>
      match j' with
      | none => k = i ∧ f i = g none
      | some k' => k = k' ∧ f k' = g (some k')

theorem ICP.like_rel {ι : Ix} (child : ι.T → GTree S O K) (i : ι.T) (r : Res (.ambiguity ι child))
    (r' : Res (.ambiguity (.opt ι) fun j => j.elim (child i) child))
    (hrel : ICP.Rel (.clone ι child i) r r') (σ τ : Profile S) :
    like ag G ε σ τ (.ambiguity (.opt ι) fun j => j.elim (child i) child) r' =
      like ag G ε σ τ (.ambiguity ι child) r := by
  obtain ⟨k, f⟩ := r
  obtain ⟨j', g⟩ := r'
  cases j' with
  | none =>
    obtain ⟨hk, h2⟩ := hrel
    subst k
    show like ag G ε σ τ (child i) (g none) = like ag G ε σ τ (child i) (f i)
    rw [h2]
  | some k' =>
    obtain ⟨hk, h2⟩ := hrel
    subst k
    show like ag G ε σ τ (child k') (g (some k')) = like ag G ε σ τ (child k') (f k')
    rw [h2]

theorem ICP.reachSpec : ReachSpec (K := K) ag G ε ICP.bk (fun _ => True) (fun _ => True) ICP.Rel where
  ex := by
    intro t t' l _ _ r'
    cases l with
    | clone ι child i =>
      obtain ⟨j', g⟩ := r'
      cases j' with
      | none => exact ⟨Res.extendAmb i (g none), rfl, Res.extendAmb_self i (g none)⟩
      | some k' =>
        exact ⟨Res.extendAmb k' (g (some k')), rfl, Res.extendAmb_self k' (g (some k'))⟩
  ex' := by
    intro t t' l _ _ r
    cases l with
    | clone ι child i =>
      obtain ⟨k, f⟩ := r
      exact ⟨(some k, fun j => match j with | none => Res.default (child i) | some j => f j),
        rfl, rfl⟩
  root := by
    intro t t' l _ _ r r' hrel σ τ
    cases l with
    | clone ι child i => exact ICP.like_rel ag G ε child i r r' hrel σ τ
  pos := by
    intro t t' l _ _ r r' hrel σ τ q' hq'
    cases l with
    | clone ι child i =>
      obtain ⟨k, f⟩ := r
      obtain ⟨j', g⟩ := r'
      cases q' with
      | here => exact ICP.like_rel ag G ε child i (k, f) (j', g) hrel σ τ
      | cons s q =>
        cases s with
        | amb j =>
          obtain ⟨hj, -⟩ := (Bool.and_eq_true _ _).mp hq'
          cases j' with
          | none =>
            obtain ⟨hk, h2⟩ := hrel
            subst k
            cases j with
            | none =>
              show likeAt ag G ε σ τ (child i) (g none) q = likeAt ag G ε σ τ (child i) (f i) q
              rw [h2]
            | some j => simp at hj
          | some k' =>
            obtain ⟨hk, h2⟩ := hrel
            subst k
            cases j with
            | none => simp at hj
            | some j =>
              have hj' : k' = j := Option.some.inj (of_decide_eq_true hj)
              subst j
              show likeAt ag G ε σ τ (child k') (g (some k')) q =
                likeAt ag G ε σ τ (child k') (f k') q
              rw [h2]
  reach := by
    intro t t' l _ _ r r' hrel τ q' hq'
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
  surj := by
    intro t t' l _ _ r r' hrel τ q y _ hy hq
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

/-! ### (INA) -/

/-- the scenario relation of (INA): the selected branch of the merged node corresponds to the
selected branches of the nested nodes, and it is resolved alike -/
def INA.Rel : ∀ {t t' : GTree S O K}, INA t t' → Res t → Res t' → Prop
  | _, _, .flat _ κ inner _, (j, g), (j', g') =>
      match j' with
      | .inl k => ∃ f : (k : κ.T) → Res (inner k), j = none ∧ g none = (k, f) ∧ f k = g' (.inl k)
      | .inr i => j = some i ∧ g (some i) = g' (.inr i)

theorem INA.like_rel {ι κ : Ix} (inner : κ.T → GTree S O K) (other : ι.T → GTree S O K)
    (r : Res (.ambiguity (.opt ι) fun j => j.elim (.ambiguity κ inner) other))
    (r' : Res (.ambiguity (.sum κ ι) fun j => j.elim inner other))
    (hrel : INA.Rel (.flat ι κ inner other) r r') (σ τ : Profile S) :
    like ag G ε σ τ (.ambiguity (.sum κ ι) fun j => j.elim inner other) r' =
      like ag G ε σ τ (.ambiguity (.opt ι) fun j => j.elim (.ambiguity κ inner) other) r := by
  obtain ⟨j, g⟩ := r
  obtain ⟨j', g'⟩ := r'
  cases j' with
  | inl k =>
    obtain ⟨f, rfl, h1, h2⟩ := hrel
    show like ag G ε σ τ (inner k) (g' (.inl k)) = like ag G ε σ τ (.ambiguity κ inner) (g none)
    rw [h1, ← h2]
    rfl
  | inr i =>
    obtain ⟨rfl, h2⟩ := hrel
    show like ag G ε σ τ (other i) (g' (.inr i)) = like ag G ε σ τ (other i) (g (some i))
    rw [h2]

theorem INA.reachSpec : ReachSpec (K := K) ag G ε INA.bk (fun _ => True) (fun _ => True) INA.Rel where
  ex := by
    intro t t' l _ _ r'
    cases l with
    | flat ι κ inner other =>
      obtain ⟨j', g'⟩ := r'
      cases j' with
      | inl k =>
        exact ⟨(none, fun j => match j with
          | none => (k, fun k => g' (.inl k))
          | some i => g' (.inr i)), fun k => g' (.inl k), rfl, rfl, rfl⟩
      | inr i =>
        exact ⟨(some i, fun j => match j with
          | none => (κ.default, fun k => g' (.inl k))
          | some i => g' (.inr i)), rfl, rfl⟩
  ex' := by
    intro t t' l _ _ r
    cases l with
    | flat ι κ inner other =>
      obtain ⟨j, g⟩ := r
      cases j with
      | none =>
        exact ⟨(.inl (g none).1, fun j => match j with
          | .inl k => (g none).2 k
          | .inr i => g (some i)), (g none).2, rfl, rfl, rfl⟩
      | some i =>
        exact ⟨(.inr i, fun j => match j with
          | .inl k => (g none).2 k
          | .inr i => g (some i)), rfl, rfl⟩
  root := by
    intro t t' l _ _ r r' hrel σ τ
    cases l with
    | flat ι κ inner other => exact INA.like_rel ag G ε inner other r r' hrel σ τ
  pos := by
    intro t t' l _ _ r r' hrel σ τ q' hq'
    cases l with
    | flat ι κ inner other =>
      obtain ⟨j, g⟩ := r
      obtain ⟨j', g'⟩ := r'
      cases q' with
      | here => exact INA.like_rel ag G ε inner other (j, g) (j', g') hrel σ τ
      | cons s q =>
        cases s with
        | amb j₁ =>
          obtain ⟨hj, -⟩ := (Bool.and_eq_true _ _).mp hq'
          cases j' with
          | inl k =>
            obtain ⟨f, rfl, h1, h2⟩ := hrel
            cases j₁ with
            | inl k₁ =>
              have hk : k = k₁ := Sum.inl.inj (of_decide_eq_true hj)
              subst k₁
              show likeAt ag G ε σ τ (inner k) (g' (.inl k)) q =
                likeAt ag G ε σ τ (.ambiguity κ inner) (g none) (.cons (.amb k) q)
              rw [h1, ← h2]
              rfl
            | inr i₁ => simp at hj
          | inr i =>
            obtain ⟨rfl, h2⟩ := hrel
            cases j₁ with
            | inl k₁ => simp at hj
            | inr i₁ =>
              have hi : i = i₁ := Sum.inr.inj (of_decide_eq_true hj)
              subst i₁
              show likeAt ag G ε σ τ (other i) (g' (.inr i)) q =
                likeAt ag G ε σ τ (other i) (g (some i)) q
              rw [h2]
  reach := by
    intro t t' l _ _ r r' hrel τ q' hq'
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
              show Path.reachable ag G τ (g none) (.cons (.amb k) q) = true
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
  surj := by
    intro t t' l _ _ r r' hrel τ q y _ hy hq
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

/-! ### (INP) -/

/-- the scenario relation of (INP): all branches are resolved alike -/
def INP.Rel : ∀ {t t' : GTree S O K}, INP t t' → Res t → Res t' → Prop
  | _, _, .flat _ _ _ _ _ _, r, r' =>
      (∀ k, r none k = r' (.inl k)) ∧ ∀ i, r (some i) = r' (.inr i)

/-- a product of two nonnegative numbers is positive iff both are -/
theorem INP.pos_mul_iff {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 < a * b ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne ha fun e => ?_, lt_of_le_of_ne hb fun e => ?_⟩
    · rw [← e, zero_mul] at h; exact lt_irrefl _ h
    · rw [← e, mul_zero] at h; exact lt_irrefl _ h
  · rintro ⟨h1, h2⟩
    exact mul_pos h1 h2

theorem INP.like_rel {ι κ : Ix} (p : (Ix.opt ι).T → K) (p' : κ.T → K) (inner : κ.T → GTree S O K)
    (other : ι.T → GTree S O K)
    (r : Res (.chance (.opt ι) p fun j => j.elim (.chance κ p' inner) other))
    (r' : Res (.chance (.sum κ ι) (fun j => j.elim (fun k => p none * p' k) fun i => p (some i))
      fun j => j.elim inner other))
    (hrel : INP.Rel (.flat ι κ p p' inner other) r r') (σ τ : Profile S) :
    like ag G ε σ τ (.chance (.sum κ ι) (fun j => j.elim (fun k => p none * p' k) fun i => p (some i))
      fun j => j.elim inner other) r' =
      like ag G ε σ τ (.chance (.opt ι) p fun j => j.elim (.chance κ p' inner) other) r := by
  obtain ⟨h1, h2⟩ := hrel
  exact (INP.like_eq ag G ε σ τ p p' inner other r r' (fun k => by rw [h1 k])
    (fun i => by rw [h2 i])).symm

theorem INP.reachSpec : ReachSpec (K := K) ag G ε INP.bk (fun _ => True) (fun _ => True) INP.Rel where
  ex := by
    intro t t' l _ _ r'
    cases l with
    | flat ι κ p p' inner other =>
      exact ⟨fun j => match j with
        | none => fun k => r' (.inl k)
        | some i => r' (.inr i), fun _ => rfl, fun _ => rfl⟩
  ex' := by
    intro t t' l _ _ r
    cases l with
    | flat ι κ p p' inner other =>
      exact ⟨fun j => match j with
        | .inl k => r none k
        | .inr i => r (some i), fun _ => rfl, fun _ => rfl⟩
  root := by
    intro t t' l _ _ r r' hrel σ τ
    cases l with
    | flat ι κ p p' inner other => exact INP.like_rel ag G ε p p' inner other r r' hrel σ τ
  pos := by
    intro t t' l _ _ r r' hrel σ τ q' _
    cases l with
    | flat ι κ p p' inner other =>
      obtain ⟨h1, h2⟩ := hrel
      cases q' with
      | here => exact INP.like_rel ag G ε p p' inner other r r' ⟨h1, h2⟩ σ τ
      | cons s q =>
        cases s with
        | chn j =>
          cases j with
          | inl k =>
            show likeAt ag G ε σ τ (inner k) (r' (.inl k)) q =
              likeAt ag G ε σ τ (inner k) (r none k) q
            rw [h1 k]
          | inr i =>
            show likeAt ag G ε σ τ (other i) (r' (.inr i)) q =
              likeAt ag G ε σ τ (other i) (r (some i)) q
            rw [h2 i]
  reach := by
    intro t t' l hwf _ r r' hrel τ q' hq'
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
  surj := by
    intro t t' l _ _ r r' hrel τ q y _ hy hq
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

end specs

/-! ### The derivation-level invariances -/

/-- variant 6 satisfies (IST) -/
theorem odrsuw_IST : (odrsuw (ownerInfos K)).IST := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IST.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  have hg : ∀ x ∈ h.locals, ∀ y ∈ x.2.2.label?, ¬ Occ y T' :=
    fun x hx y hy hocc => (occ_iff_countLabel_ne_zero y T').1 hocc (hcond x hx y hy)
  exact ⟨fun _ => (IST.reachSpec ag G ε (Occ · T')).Rb_odrsuw_eq h hT hg hs (fun _ h => h) q',
    fun hd => (IST.reachSpec ag G ε (Occ · T')).Rf_odrsuw_eq h hT hg hs (fun _ h => h) q' hd⟩

/-- variant 6 satisfies (IZP′) -/
theorem odrsuw_IZP' : (odrsuw (ownerInfos K)).IZP' := by
  intro I O _ S ag T T' hT _ h ε _ G hcond q'
  have hs := IZP'.simSpecIM (ag := ag) (G := G) (ε := ε) hT h hcond
  exact ⟨fun _ => (IZP.reachSpec ag G ε).Rb_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (IZP.reachSpec ag G ε).Rf_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- variant 6 satisfies (ICPs) -/
theorem odrsuw_ICPs : (odrsuw (ownerInfos K)).ICPs := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM ICP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (ICP.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (ICP.reachSpec ag G ε).Rb_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (ICP.reachSpec ag G ε).Rf_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- variant 6 satisfies (INA) -/
theorem odrsuw_INA : (odrsuw (ownerInfos K)).INA := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INA.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INA.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (INA.reachSpec ag G ε).Rb_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (INA.reachSpec ag G ε).Rf_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

/-- variant 6 satisfies (INP) -/
theorem odrsuw_INP : (odrsuw (ownerInfos K)).INP := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM INP.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (INP.localSpec ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (INP.reachSpec ag G ε).Rb_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q',
    fun hd => (INP.reachSpec ag G ε).Rf_odrsuw_eq h hT (fun _ _ => trivial) hs (fun _ _ => trivial) q' hd⟩

end Responsibility

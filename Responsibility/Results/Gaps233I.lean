import Responsibility.Results.Gaps233G
import Responsibility.Results.GapsBIZP1

/-!
# Round 4 (agent C): (INP), (INA), (IZP′), (IZP1′) for variant 5 and 5^c

Full local specifications (`FullSpec`, `Results/Gaps233G.lean`):

* (INP): all branches of the merged chance node resolved alike (`INP.Rel`).
* (INA): the merged ambiguity node selects the branch selected by the two nested ones, and every
  branch is resolved alike (`INA.FRel`; the relation of `Results/Prop2_odrsuw.lean` only fixes the
  selected branch, which suffices for variant 6 but not for variant 5's unreachable class
  members).
* (IZP′): the remaining branches resolved alike (`IZP.Rel`); the removed branch is resolved
  arbitrarily, and since its labels do not occur in the new tree, no class member of the new
  tree lies in it.

The labelled positions of the old tree whose label occurs in the new tree are all hit by the
back map (`Ctx.back_surj`).
-/

namespace Responsibility

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

section specs
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-! ### (INP) -/

theorem INP.fullSpec : FullSpec (K := ℚ) ag G ε INP.bk (fun _ => True) INP.Rel where
  ex := (INP.reachSpec (K := ℚ) ag G ε).ex
  ex' := (INP.reachSpec (K := ℚ) ag G ε).ex'
  root := (INP.reachSpec (K := ℚ) ag G ε).root
  pos := by
    intro t t' l _ _ r r' hrel σ τ q'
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

/-! ### (IZP′) -/

theorem IZP.fullSpec : FullSpec (K := ℚ) ag G ε IZP.bk (fun _ => True) IZP.Rel where
  ex := (IZP.reachSpec (K := ℚ) ag G ε).ex
  ex' := (IZP.reachSpec (K := ℚ) ag G ε).ex'
  root := (IZP.reachSpec (K := ℚ) ag G ε).root
  pos := by
    intro t t' l _ _ r r' hrel σ τ q'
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

/-! ### (INA) -/

/-- the full scenario relation of (INA) -/
def INA.FRel : ∀ {t t' : GTree S O ℚ}, INA t t' → Res t → Res t' → Prop
  | _, _, .flat _ _ _ _, (j, g), (j', g') =>
      (∀ k, (g none).2 k = g' (.inl k)) ∧ (∀ i, g (some i) = g' (.inr i)) ∧
        (match j with
          | none => j' = .inl (g none).1
          | some i => j' = .inr i)

theorem INA.flike {ι κ : Ix} (inner : κ.T → GTree S O ℚ) (other : ι.T → GTree S O ℚ)
    (r : Res (.ambiguity (.opt ι) fun j => j.elim (.ambiguity κ inner) other))
    (r' : Res (.ambiguity (.sum κ ι) fun j => j.elim inner other))
    (hrel : INA.FRel (.flat ι κ inner other) r r') (σ τ : Profile S) :
    like ag G ε σ τ (.ambiguity (.sum κ ι) fun j => j.elim inner other) r' =
      like ag G ε σ τ (.ambiguity (.opt ι) fun j => j.elim (.ambiguity κ inner) other) r := by
  obtain ⟨j, g⟩ := r
  obtain ⟨j', g'⟩ := r'
  obtain ⟨h1, h2, h3⟩ := hrel
  cases j with
  | none =>
    rcases hg : g none with ⟨k, f⟩
    simp only [hg] at h1 h3
    subst h3
    show like ag G ε σ τ (inner k) (g' (.inl k)) = like ag G ε σ τ (.ambiguity κ inner) (g none)
    rw [hg, ← h1 k]
    rfl
  | some i =>
    replace h3 : j' = .inr i := h3
    subst h3
    show like ag G ε σ τ (other i) (g' (.inr i)) = like ag G ε σ τ (other i) (g (some i))
    rw [h2 i]

theorem INA.fullSpec : FullSpec (K := ℚ) ag G ε INA.bk (fun _ => True) INA.FRel where
  ex := by
    intro t t' l _ _ r'
    cases l with
    | flat ι κ inner other =>
      obtain ⟨j', g'⟩ := r'
      cases j' with
      | inl k =>
        exact ⟨(none, fun j => match j with
          | none => (k, fun k => g' (.inl k))
          | some i => g' (.inr i)), fun _ => rfl, fun _ => rfl, rfl⟩
      | inr i =>
        exact ⟨(some i, fun j => match j with
          | none => (κ.default, fun k => g' (.inl k))
          | some i => g' (.inr i)), fun _ => rfl, fun _ => rfl, rfl⟩
  ex' := by
    intro t t' l _ _ r
    cases l with
    | flat ι κ inner other =>
      obtain ⟨j, g⟩ := r
      cases j with
      | none =>
        exact ⟨(.inl (g none).1, fun s => match s with
          | .inl k => (g none).2 k
          | .inr i => g (some i)), fun _ => rfl, fun _ => rfl, rfl⟩
      | some i =>
        exact ⟨(.inr i, fun s => match s with
          | .inl k => (g none).2 k
          | .inr i => g (some i)), fun _ => rfl, fun _ => rfl, rfl⟩
  root := by
    intro t t' l _ _ r r' hrel σ τ
    cases l with
    | flat ι κ inner other => exact INA.flike ag G ε inner other r r' hrel σ τ
  pos := by
    intro t t' l _ _ r r' hrel σ τ q'
    cases l with
    | flat ι κ inner other =>
      cases q' with
      | here => exact INA.flike ag G ε inner other r r' hrel σ τ
      | cons s q =>
        obtain ⟨j, g⟩ := r
        obtain ⟨j', g'⟩ := r'
        obtain ⟨h1, h2, -⟩ := hrel
        cases s with
        | amb j₁ =>
          cases j₁ with
          | inl k =>
            show likeAt ag G ε σ τ (inner k) (g' (.inl k)) q =
              likeAt ag G ε σ τ (inner k) ((g none).2 k) q
            rw [h1 k]
          | inr i =>
            show likeAt ag G ε σ τ (other i) (g' (.inr i)) q =
              likeAt ag G ε σ τ (other i) (g (some i)) q
            rw [h2 i]

end specs

/-! ### Labelled positions are hit -/

theorem INP.surj_local {t t' : GTree S O ℚ} (l : INP t t') (q : Path t) (y : S.Y)
    (hy : q.subtree.label? = some y) :
    ∃ q' : Path t', INP.bk l q' = q ∧ q'.subtree.label? = some y := by
  cases l with
  | flat ι κ p p' inner other =>
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q₀ =>
      cases s with
      | chn j =>
        cases j with
        | none =>
          cases q₀ with
          | here => simp [Path.subtree, Step.target, GTree.label?] at hy
          | cons s q₁ =>
            cases s with
            | chn k => exact ⟨.cons (.chn (.inl k)) q₁, rfl, hy⟩
        | some i => exact ⟨.cons (.chn (.inr i)) q₀, rfl, hy⟩

theorem INA.surj_local {t t' : GTree S O ℚ} (l : INA t t') (q : Path t) (y : S.Y)
    (hy : q.subtree.label? = some y) :
    ∃ q' : Path t', INA.bk l q' = q ∧ q'.subtree.label? = some y := by
  cases l with
  | flat ι κ inner other =>
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q₀ =>
      cases s with
      | amb j =>
        cases j with
        | none =>
          cases q₀ with
          | here => simp [Path.subtree, Step.target, GTree.label?] at hy
          | cons s q₁ =>
            cases s with
            | amb k => exact ⟨.cons (.amb (.inl k)) q₁, rfl, hy⟩
        | some i => exact ⟨.cons (.amb (.inr i)) q₀, rfl, hy⟩

theorem IZP.surj_local {T' t t' : GTree S O ℚ} (l : IZP t t')
    (hc : ∀ y, l.removed.countLabel y ≠ 0 → T'.countLabel y = 0) (q : Path t) (y : S.Y)
    (hocc : Occ y T') (hy : q.subtree.label? = some y) :
    ∃ q' : Path t', IZP.bk l q' = q ∧ q'.subtree.label? = some y := by
  cases l with
  | zero ι p child h =>
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q₀ =>
      cases s with
      | chn j =>
        cases j with
        | none =>
          exfalso
          have h1 : (child none).countLabel y ≠ 0 :=
            (occ_iff_countLabel_ne_zero y _).1 ⟨q₀, hy⟩
          exact (occ_iff_countLabel_ne_zero y T').1 hocc (hc y h1)
        | some i => exact ⟨.cons (.chn i) q₀, rfl, hy⟩

/-! ### The invariances -/

/-- **variant 5 satisfies (INP)** -/
theorem odqsuw_INP : (odqsuw (ownerInfos ℚ)).INP :=
  FullSpec.odqsuw_inv (bk := INP.bk) (cond := fun _ _ _ _ _ _ _ _ _ => True) (Good := fun _ => True)
    (Rel := INP.Rel) (fun ag G ε _ => INP.fullSpec ag G ε)
    (by intros; trivial)
    (by
      intro I O _ S ag G ε _ T T' h hT _
      exact ⟨_, _, Ctx.simSpecIM INP.bk h hT (UniqM.false T)
        (UniqM.false T') (fun _ _ => trivial) (fun _ h => h)
        (INP.localSpec (K := ℚ) ag G ε (Occ · T')).toLocalSpecIM⟩)
    (by
      intro I O _ S ag G T T' h _ _ q y _ hy
      exact Ctx.back_surj INP.bk (fun _ => True) h (fun l _ q y _ hy => INP.surj_local l q y hy) q y
        trivial hy)

/-- **variant 5 satisfies (INA)** -/
theorem odqsuw_INA : (odqsuw (ownerInfos ℚ)).INA :=
  FullSpec.odqsuw_inv (bk := INA.bk) (cond := fun _ _ _ _ _ _ _ _ _ => True) (Good := fun _ => True)
    (Rel := INA.FRel) (fun ag G ε _ => INA.fullSpec ag G ε)
    (by intros; trivial)
    (by
      intro I O _ S ag G ε _ T T' h hT _
      exact ⟨_, _, Ctx.simSpecIM INA.bk h hT (UniqM.false T)
        (UniqM.false T') (fun _ _ => trivial) (fun _ h => h)
        (INA.localSpec (K := ℚ) ag G ε (Occ · T')).toLocalSpecIM⟩)
    (by
      intro I O _ S ag G T T' h _ _ q y _ hy
      exact Ctx.back_surj INA.bk (fun _ => True) h (fun l _ q y _ hy => INA.surj_local l q y hy) q y
        trivial hy)

/-- **variant 5 satisfies (IZP′)** -/
theorem odqsuw_IZP' : (odqsuw (ownerInfos ℚ)).IZP' :=
  FullSpec.odqsuw_inv (bk := IZP.bk) (cond := fun _ _ _ _ _ _ _ T' h =>
      ∀ l ∈ h.locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 → T'.countLabel y = 0)
    (Good := fun _ => True) (Rel := IZP.Rel) (fun ag G ε _ => IZP.fullSpec ag G ε)
    (by intros; trivial)
    (by
      intro I O _ S ag G ε _ T T' h hT hc
      exact ⟨_, _, IZP'.simSpecIM hT h hc⟩)
    (by
      intro I O _ S ag G T T' h _ hc q y hocc hy
      exact Ctx.back_surj IZP.bk (Occ · T') h
        (fun l hl q y hP hy => IZP.surj_local l (hc _ hl) q y hP hy) q y hocc hy)

/-- **variant 5 satisfies (IZP1′)** -/
theorem odqsuw_IZP1' : (odqsuw (ownerInfos ℚ)).IZP1' := RF.IZP1'_of_IZP' _ odqsuw_IZP'

/-- **5^c satisfies (INP)** -/
theorem odqsuw_g_INP : (odqsuw (ownerInfos ℚ)).closure.INP := RF.closure_INP _ odqsuw_INP
/-- **5^c satisfies (INA)** -/
theorem odqsuw_g_INA : (odqsuw (ownerInfos ℚ)).closure.INA := RF.closure_INA _ odqsuw_INA
/-- **5^c satisfies (IZP′)** -/
theorem odqsuw_g_IZP' : (odqsuw (ownerInfos ℚ)).closure.IZP' := RF.closure_IZP' _ odqsuw_IZP'
/-- **5^c satisfies (IZP1′)** -/
theorem odqsuw_g_IZP1' : (odqsuw (ownerInfos ℚ)).closure.IZP1' := RF.IZP1'_of_IZP' _ odqsuw_g_IZP'

end Responsibility

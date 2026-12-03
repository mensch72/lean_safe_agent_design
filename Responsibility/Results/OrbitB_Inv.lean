import Responsibility.Results.OrbitB_Bound
import Responsibility.Results.Variant_odrspuw

/-!
# An orbit invariant and the block bound for variants 10 and 10h (agent B, round 4)

`OrbitB.Inv c n`: the tree is well formed, every ambiguity node has at most one successor, every
label of the group with at least two actions occurs at most once (`CIm`), and the group has at
most `n` blocks (`GTree.blk`).  Every orbit step keeps it (`OrbitB.Deriv.inv`): the equality
steps in both directions, the subgroup steps and the deletions.  On such configurations variant 6
is at most `n` backward (`Rb_odrsuw_le_blk`) and at most `1` forward (`Rf_odrsuw_le_one`), so variant 10 is
(`odrsuw_h_Rb_le_blk`, `odrsuw_h_Rf_le_one`), and so is variant 10h (`odrspuw_h_le_odrsuw_h`).

**The characterisation** (`OrbitB.orbit_le`): for a configuration `c` with `Inv c n`, every
configuration `c'` of the orbit of `c` satisfies `Inv c' n`, hence `odrsuw(c') ≤ n` (backward) and
`odrsuw(c') ≤ 1` (forward).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitB

/-! ### Blocks along deletions -/

section cam
variable {S : Sig} {O : Type} {I : Type} [DecidableEq I] {G : Group I}

theorem Ctx.blk_le_cam {ι : Ix} {ag : OwnerMap S I} {y : S.Y} :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
      (∀ l ∈ h.locals, CAM.label l.2.2 = y) → ∀ o : Bool,
        T'.blk (fun z : Option S.Y => z.elim (ag y) ag) G o ≤ T.blk ag G o
  | _, _, .outcome _, _, _ => le_rfl
  | _, _, .here l, hl, o => CAM.blk_le l (hl ⟨_, _, l⟩ (List.mem_singleton_self _)) o
  | _, _, @Ctx.decision _ _ _ _ _ _ y' child _ h, hl, o => by
      simp only [GTree.blk, gnode_relabel (ag' := fun z : Option S.Y => z.elim (ag y) ag)
        (S.addLabelHom ι) (fun _ => rfl) y']
      refine Nat.add_le_add_left ?_ _
      refine (natMax_mono fun b _ => Ctx.blk_le_cam (h b) (fun l hl' => hl l ?_) _).trans
        (le_of_eq ?_)
      · exact List.mem_flatMap.2 ⟨b, Ix.mem_elems _ _, hl'⟩
      · exact natMax_map_equiv ((S.addLabelHom ι).e y').symm
          (fun a => (child a).blk ag G (o || gnode ag G y'))
  | _, _, .ambiguity _ h, hl, o => by
      simp only [GTree.blk]
      exact natMax_mono fun i _ => Ctx.blk_le_cam (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ _, hl'⟩)) _
  | _, _, .chance _ _ h, hl, o => by
      simp only [GTree.blk]
      exact natMax_mono fun i _ => Ctx.blk_le_cam (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ _, hl'⟩)) _

end cam

/-! ### The invariant -/

/-- the invariant: well formed, ambiguity nodes with at most one successor, complete information
for the labels of the group with at least two actions, at most `n` blocks -/
structure Inv (c : Config K) (n : ℕ) : Prop where
  wf : c.T.WF
  amb : c.T.ambLe1 = true
  ci : CIm c.ag c.G c.T
  blk : c.T.blk c.ag c.G false ≤ n

theorem CIm.congr {S : Sig} {O I I' : Type} [DecidableEq I] [DecidableEq I'] {ag : OwnerMap S I}
    {ag' : OwnerMap S I'} {G : Group I} {G' : Group I'} {T : GTree S O K}
    (hm : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (h : CIm ag G T) : CIm ag' G' T :=
  fun y hy hl => h y ((hm y).2 hy) hl

theorem CIm.tiso_fwd {S S' : Sig} {O O' I : Type} [DecidableEq I] {φ : SigHom S S'} {g : O → O'}
    (hf : Function.Injective φ.f) {ag : OwnerMap S I} {ag' : OwnerMap S' I} (hag : ∀ y, ag' (φ.f y) = ag y)
    {G : Group I} {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T') (hc : CIm ag G T) :
    CIm ag' G T' := by
  intro z hz hl
  by_cases hex : ∃ y, φ.f y = z
  · obtain ⟨y, rfl⟩ := hex
    rw [h.countLabel_eq hf y]
    exact hc y (hag y ▸ hz) (Ix.length_elems_equiv (φ.e y).symm ▸ hl)
  · push_neg at hex
    rw [h.countLabel_out hex]; exact Nat.zero_le _

theorem CIm.tiso_bwd {S S' : Sig} {O O' I : Type} [DecidableEq I] {φ : SigHom S S'} {g : O → O'}
    (hf : Function.Injective φ.f) {ag : OwnerMap S I} {ag' : OwnerMap S' I} (hag : ∀ y, ag' (φ.f y) = ag y)
    {G : Group I} {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T') (hc : CIm ag' G T') :
    CIm ag G T := by
  intro y hy hl
  rw [← h.countLabel_eq hf y]
  exact hc (φ.f y) ((hag y).symm ▸ hy) ((Ix.length_elems_equiv (φ.e y).symm).symm ▸ hl)

theorem EqStep.inv_fwd {c c' : Config K} (h : EqStep c c') {n : ℕ} (hc : Inv c n) : Inv c' n := by
  cases h with
  | own S ag ag' T ε G G' hm p b =>
    exact ⟨hc.wf, hc.amb, CIm.congr hm hc.ci, (blk_congr hm T false).symm ▸ hc.blk⟩
  | igc S ag T hT ε G i i' hi hi' p b =>
    have hm : ∀ y, ag y ∈ G ↔ (fun y => if ag y = i' then i else ag y) y ∈ G := fun y => by
      by_cases h : ag y = i' <;> simp [h, hi, hi']
    exact ⟨hc.wf, hc.amb, CIm.congr hm hc.ci, (blk_congr hm T false).symm ▸ hc.blk⟩
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => (IND.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', ?_, ?_⟩
    · rintro (_ | x) hx hl
      · exact c3.le
      · exact (Ctx.count_le x (some x) (fun y h => Option.some.inj h)
          (fun l _ => IND.count_some_le l x) h hc.amb).trans (hc.ci x hx hl)
    · exact (Ctx.blk_le (fun _ => rfl) (fun l o _ => (IND.blk_eq l hag o).le) h false hc.amb).trans
        hc.blk
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => (IND.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', ?_, ?_⟩
    · rintro (_ | x) hx hl
      · exact c3.le
      · exact (Ctx.count_le x (some x) (fun y h => Option.some.inj h)
          (fun l _ => IND.count_some_le l x) h hc.amb).trans (hc.ci x hx hl)
    · exact (Ctx.blk_le (fun _ => rfl) (fun l o _ => (IND.blk_eq l hag o).le) h false hc.amb).trans
        hc.blk
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATdec.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l ht => (IATdec.count_eq l (Or.inl ht) z).le)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_le (fun _ => rfl) (fun l o ht => (IATdec.blk_eq l (Or.inl ht) o).le) h false
        hc.amb).trans hc.blk
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATdec.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l ht => (IATdec.count_eq l (Or.inl ht) z).le)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_le (fun _ => rfl) (fun l o ht => (IATdec.blk_eq l (Or.inl ht) o).le) h false
        hc.amb).trans hc.blk
  | iatc S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATchn.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l ht => (IATchn.count_eq l (Or.inl ht) z).le)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_le (fun _ => rfl) (fun l o ht => (IATchn.blk_eq l (Or.inl ht) o).le) h false
        hc.amb).trans hc.blk
  | reidx S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (Reindex.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l ht => (Reindex.count_eq l (Or.inl ht) z).le)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_le (fun _ => rfl) (fun l o ht => (Reindex.blk_eq l (Or.inl ht) o).le) h false
        hc.amb).trans hc.blk
  | iatcf S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATchn.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l ht => (IATchn.count_eq l (Or.inl ht) z).le)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_le (fun _ => rfl) (fun l o ht => (IATchn.blk_eq l (Or.inl ht) o).le) h false
        hc.amb).trans hc.blk
  | reidxf S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (Reindex.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l ht => (Reindex.count_eq l (Or.inl ht) z).le)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_le (fun _ => rfl) (fun l o ht => (Reindex.blk_eq l (Or.inl ht) o).le) h false
        hc.amb).trans hc.blk
  | ist S ag T T' hT hT' h hcl ε G q hq =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => IST.ambLe1_fwd l h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l _ => IST.count_le l z) h hc.amb).trans
        (hc.ci z hz hl)
    · exact (Ctx.blk_le (fun _ => rfl) (fun l o _ => (IST.blk_eq l o).le) h false hc.amb).trans
        hc.blk
  | istf S ag T T' hT hT' h hcl ε G q hq =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => IST.ambLe1_fwd l h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l _ => IST.count_le l z) h hc.amb).trans
        (hc.ci z hz hl)
    · exact (Ctx.blk_le (fun _ => rfl) (fun l o _ => (IST.blk_eq l o).le) h false hc.amb).trans
        hc.blk
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨h.wf_fwd hf hT, (TIso.ambLe1_eq h).trans hc.amb, CIm.tiso_fwd hf hag h hc.ci,
      (TIso.blk_eq hag h false).symm ▸ hc.blk⟩

theorem EqStep.inv_bwd {c c' : Config K} (h : EqStep c c') {n : ℕ} (hc : Inv c' n) : Inv c n := by
  cases h with
  | own S ag ag' T ε G G' hm p b =>
    have hm' : ∀ y, ag' y ∈ G' ↔ ag y ∈ G := fun y => (hm y).symm
    exact ⟨hc.wf, hc.amb, CIm.congr hm' hc.ci, (blk_congr hm' T false).symm ▸ hc.blk⟩
  | igc S ag T hT ε G i i' hi hi' p b =>
    have hm : ∀ y, (fun y => if ag y = i' then i else ag y) y ∈ G ↔ ag y ∈ G := fun y => by
      by_cases h : ag y = i' <;> simp [h, hi, hi']
    exact ⟨hc.wf, hc.amb, CIm.congr hm hc.ci, (blk_congr hm T false).symm ▸ hc.blk⟩
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IND.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun x hx hl => ?_, ?_⟩
    · by_cases h1 : x = none
      · subst h1; exact c1.le
      by_cases h2 : x = some y'
      · subst h2; exact c2.le
      exact (Ctx.count_ge x (some x) rfl (fun l _ => IND.count_some_ge l h1 h2) h hc.amb).trans
        (hc.ci (some x) hx hl)
    · exact (Ctx.blk_ge (fun _ => rfl) (fun l o _ => (IND.blk_eq l hag o).ge) h false hc.amb).trans
        hc.blk
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IND.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun x hx hl => ?_, ?_⟩
    · by_cases h1 : x = none
      · subst h1; exact c1.le
      by_cases h2 : x = some y'
      · subst h2; exact c2.le
      exact (Ctx.count_ge x (some x) rfl (fun l _ => IND.count_some_ge l h1 h2) h hc.amb).trans
        (hc.ci (some x) hx hl)
    · exact (Ctx.blk_ge (fun _ => rfl) (fun l o _ => (IND.blk_eq l hag o).ge) h false hc.amb).trans
        hc.blk
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATdec.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l ht => (IATdec.count_eq l (Or.inr ht) z).ge)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_ge (fun _ => rfl) (fun l o ht => (IATdec.blk_eq l (Or.inr ht) o).ge) h false
        hc.amb).trans hc.blk
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATdec.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l ht => (IATdec.count_eq l (Or.inr ht) z).ge)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_ge (fun _ => rfl) (fun l o ht => (IATdec.blk_eq l (Or.inr ht) o).ge) h false
        hc.amb).trans hc.blk
  | iatc S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATchn.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l ht => (IATchn.count_eq l (Or.inr ht) z).ge)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_ge (fun _ => rfl) (fun l o ht => (IATchn.blk_eq l (Or.inr ht) o).ge) h false
        hc.amb).trans hc.blk
  | reidx S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (Reindex.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l ht => (Reindex.count_eq l (Or.inr ht) z).ge)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_ge (fun _ => rfl) (fun l o ht => (Reindex.blk_eq l (Or.inr ht) o).ge) h false
        hc.amb).trans hc.blk
  | iatcf S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATchn.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l ht => (IATchn.count_eq l (Or.inr ht) z).ge)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_ge (fun _ => rfl) (fun l o ht => (IATchn.blk_eq l (Or.inr ht) o).ge) h false
        hc.amb).trans hc.blk
  | reidxf S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (Reindex.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l ht => (Reindex.count_eq l (Or.inr ht) z).ge)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_ge (fun _ => rfl) (fun l o ht => (Reindex.blk_eq l (Or.inr ht) o).ge) h false
        hc.amb).trans hc.blk
  | ist S ag T T' hT hT' h hcl ε G q hq =>
    have hamb : T.ambLe1 = true := Ctx.ambLe1_bwd (fun l h => IST.ambLe1_bwd l h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l _ => IST.count_ge l hl) h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_ge (fun _ => rfl) (fun l o _ => (IST.blk_eq l o).ge) h false hc.amb).trans
        hc.blk
  | istf S ag T T' hT hT' h hcl ε G q hq =>
    have hamb : T.ambLe1 = true := Ctx.ambLe1_bwd (fun l h => IST.ambLe1_bwd l h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l _ => IST.count_ge l hl) h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.blk_ge (fun _ => rfl) (fun l o _ => (IST.blk_eq l o).ge) h false hc.amb).trans
        hc.blk
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨hT, (TIso.ambLe1_eq h).symm.trans hc.amb, CIm.tiso_bwd hf hag h hc.ci,
      (TIso.blk_eq hag h false) ▸ hc.blk⟩

theorem OrbitStep.inv {c c' : Config K} (h : OrbitStep c c') {n : ℕ} (hc : Inv c n) : Inv c' n := by
  cases h with
  | eq h => exact EqStep.inv_fwd h hc
  | eq' h => exact EqStep.inv_bwd h hc
  | sub S ag T hT ε G H hH p b =>
    exact ⟨hc.wf, hc.amb, fun y hy hl => hc.ci y (hH hy) hl,
      (blk_mono hH T false).trans hc.blk⟩
  | pam S ι ag y T T' hT hT' h ε G q hl hq hy c1 r hr =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => CAM.ambLe1_fwd l h) h hc.amb
    have hloc : ∀ l ∈ h.locals, CAM.label l.2.2 = y := fun l hl' => by
      have := List.mem_map_of_mem (f := fun l => CAM.label l.2.2) hl'
      rw [hl, List.mem_singleton] at this; exact this
    have hlen : h.locals.length = 1 := by
      have := congrArg List.length hl; simpa using this
    refine ⟨hT', hamb', ?_, (Ctx.blk_le_cam h hloc false).trans hc.blk⟩
    rintro (_ | x) hx hl'
    · exact (Ctx.count_out_le none (fun y => by simp [Sig.addLabelHom])
        (fun l => CAM.count_none_le l) h).trans hlen.le
    · exact (Ctx.count_le x (some x) (fun y h => Option.some.inj h)
        (fun l _ => CAM.count_some_le l x) h hc.amb).trans (hc.ci x hx hl')
  | cam S ι ag y T T' hT hT' h ε G q hl hq hy c1 =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => CAM.ambLe1_fwd l h) h hc.amb
    have hloc : ∀ l ∈ h.locals, CAM.label l.2.2 = y := fun l hl' => by
      have := List.mem_map_of_mem (f := fun l => CAM.label l.2.2) hl'
      rw [hl, List.mem_singleton] at this; exact this
    have hlen : h.locals.length = 1 := by
      have := congrArg List.length hl; simpa using this
    refine ⟨hT', hamb', ?_, (Ctx.blk_le_cam h hloc false).trans hc.blk⟩
    rintro (_ | x) hx hl'
    · exact (Ctx.count_out_le none (fun y => by simp [Sig.addLabelHom])
        (fun l => CAM.count_none_le l) h).trans hlen.le
    · exact (Ctx.count_le x (some x) (fun y h => Option.some.inj h)
        (fun l _ => CAM.count_some_le l x) h hc.amb).trans (hc.ci x hx hl')

theorem Deriv.inv {c c' : Config K} (h : Deriv c c') {n : ℕ} (hc : Inv c n) : Inv c' n := by
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact OrbitStep.inv hs ih

/-! ### The characterisation of the orbit values, and the bounds -/

/-- **the orbit bound**: every configuration of the orbit of a backward configuration with the
invariant has variant-6 value at most `n` -/
theorem orbit_Rb_le {c c' : Config K} {n : ℕ} (hc : Inv c n) (hf : c.fwd = false)
    (hd : Deriv c c') : c'.val (odrsuw (ownerInfos K)) ≤ n := by
  have hi := Deriv.inv hd hc
  have hf' : c'.fwd = false := (Deriv.fwd_eq hd).trans hf
  rcases c' with ⟨S, ag, T, ε, G, p, b⟩
  subst hf'
  exact (Rb_odrsuw_le_blk ag G ε hi.wf hi.ci p).trans (by exact_mod_cast hi.blk)

/-- every configuration of the orbit of a forward configuration of a well-formed tree has
variant-6 value at most `1` -/
theorem orbit_Rf_le {c c' : Config K} (hc : c.T.WF) (hf : c.fwd = true) (hd : Deriv c c') :
    c'.val (odrsuw (ownerInfos K)) ≤ 1 := by
  have hw := hd.wf hc
  have hf' : c'.fwd = true := (Deriv.fwd_eq hd).trans hf
  rcases c' with ⟨S, ag, T, ε, G, p, b⟩
  subst hf'
  exact Rf_odrsuw_le_one ag G ε ownerInfo hw p

theorem odrsuw_h_val_Rb_le {c : Config K} {n : ℕ} (hc : Inv c n) (hf : c.fwd = false) :
    c.val (odrsuw_h K) ≤ n := by
  rw [odrsuw_h_val]
  obtain ⟨c', hd, hx⟩ := (orbitMax_spec hasMax c).1
  rw [hx]; exact orbit_Rb_le hc hf hd

theorem odrsuw_h_val_Rf_le {c : Config K} (hc : c.T.WF) (hf : c.fwd = true) : c.val (odrsuw_h K) ≤ 1 := by
  rw [odrsuw_h_val]
  obtain ⟨c', hd, hx⟩ := (orbitMax_spec hasMax c).1
  rw [hx]; exact orbit_Rf_le hc hf hd

section api
variable {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
  [DecidablePred ε] (G : Group I)

/-- **variant 10 is bounded by the number of blocks** of the group when ambiguity nodes have at
most one successor and the labels of the group with at least two actions occur at most once -/
theorem odrsuw_h_Rb_le_blk (hT : T.WF) (hamb : T.ambLe1 = true) (hci : CIm ag G T) (p : Path T) :
    (odrsuw_h K).Rb S ag T ε G p ≤ T.blk ag G false :=
  odrsuw_h_val_Rb_le (c := Config.mk S ag T ε G p false) ⟨hT, hamb, hci, le_rfl⟩ rfl

/-- **forward responsibility of variant 10 is at most `1`** -/
theorem odrsuw_h_Rf_le_one (hT : T.WF) (p : Path T) : (odrsuw_h K).Rf S ag T ε G p ≤ 1 :=
  odrsuw_h_val_Rf_le (c := Config.mk S ag T ε G p true) hT rfl

theorem odrspuw_h_Rb_le_blk (hT : T.WF) (hamb : T.ambLe1 = true) (hci : CIm ag G T) (p : Path T) :
    (odrspuw_h K).Rb S ag T ε G p ≤ T.blk ag G false :=
  (odrspuw_h_le_odrsuw_h (Config.mk S ag T ε G p false) hT).trans (odrsuw_h_Rb_le_blk S ag T ε G hT hamb hci p)

theorem odrspuw_h_Rf_le_one (hT : T.WF) (p : Path T) : (odrspuw_h K).Rf S ag T ε G p ≤ 1 :=
  (odrspuw_h_le_odrsuw_h (Config.mk S ag T ε G p true) hT).trans (odrsuw_h_Rf_le_one S ag T ε G hT p)

end api

end OrbitB

end Responsibility

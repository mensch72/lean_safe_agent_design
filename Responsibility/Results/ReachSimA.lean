import Responsibility.Results.ReachSim
import Responsibility.Results.IOA_odrsuw

set_option linter.unusedSectionVars false

/-!
# Reachability along derivations that add a label

The counterparts, for `Path.reachable`, of the likelihood transports of `GlobalSim.lean`:
reachability through a relabelled subtree, reachability transported back along a derivation
over `S.addLabelHom ι` (with the others' profile pulled back by `Φ`), and the injectivity of
the back map at local positions.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Ix}
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (ag' : (S.addLabel ι).Y → I) (G : Group I)

/-- the maximum over a list all of whose members are `q`, filtered by `p` -/
theorem lmax_filter_singleton {α : Type} (f : α → K) (p : α → Bool) {l : List α} {q : α}
    (hl : ∀ x ∈ l, x = q) (hq : q ∈ l) :
    lmax f (l.filter p) = if p q = true then f q else 0 := by
  split_ifs with hp
  · refine le_antisymm (lmax_le f (List.ne_nil_of_mem (List.mem_filter.2 ⟨hq, hp⟩)) fun x hx => ?_)
      (le_lmax f (List.mem_filter.2 ⟨hq, hp⟩))
    rw [hl x (List.mem_filter.1 hx).1]
  · have : l.filter p = [] := List.filter_eq_nil_iff.2 fun x hx => by rw [hl x hx]; exact hp
    rw [this]
    rfl

/-- reachability through a relabelled subtree -/
theorem Path.reachable_relabelBack (hag : ∀ y, ag' (some y) = ag y) (τ' : Profile (S.addLabel ι)) :
    ∀ {t : GTree S O K} (r' : Res (t.relabel (S.addLabelHom ι)))
      (q : Path (t.relabel (S.addLabelHom ι))),
      Path.reachable ag' G τ' r' q =
        Path.reachable ag G (Profile.pullA τ') r'.relabelBackA (q.relabelBack (S.addLabelHom ι))
  | .outcome _, _, .here => rfl
  | .decision _ _, _, .here => rfl
  | .ambiguity _ _, _, .here => rfl
  | .chance _ _ _, _, .here => rfl
  | .decision y child, r', .cons (.dec b) q => by
      have ih := Path.reachable_relabelBack hag τ' (r' b) q
      show (_ && Path.reachable ag' G τ' (r' b) q) =
        (_ && Path.reachable ag G (Profile.pullA τ') (r' b).relabelBackA
          (q.relabelBack (S.addLabelHom ι)))
      rw [ih]
      show ((decide (ag' (some y) ∈ G) || _) && _) = ((decide (ag y ∈ G) || _) && _)
      rw [hag y]
      rfl
  | .ambiguity _ child, (i, r'), .cons (.amb j) q =>
      congrArg (fun x => decide (i = j) && x) (Path.reachable_relabelBack hag τ' (r' j) q)
  | .chance _ p child, r', .cons (.chn j) q =>
      congrArg (fun x => decide (0 < p j) && x) (Path.reachable_relabelBack hag τ' (r' j) q)

section ctx
variable {L : GTree S O K → GTree (S.addLabel ι) O K → Type}
  {Φ : Profile (S.addLabel ι) → Profile S}
  (bk : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K}, L t t' → Path t' → Path t)
  (R : ResTrans L) (M : S.Y → Prop)

/-- reachability is transported back along a derivation, provided it is for the local
rewrites -/
theorem Ctx.reach_resBk (hag : ∀ y, ag' (some y) = ag y) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ τ' z, Occ (some z) T' → Φ τ' z = τ' (some z)) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        ∀ (r' : Res t') (τ' : Profile (S.addLabel ι)) (q' : Path t'),
          Path.reachable ag' G τ' r' q' = true →
          Path.reachable ag G (Φ τ') (R.bk l r') (bk l q') = true) →
      T.WF → UniqM M T → ∀ (r' : Res T') (τ' : Profile (S.addLabel ι)) (q' : Path T'),
        Path.reachable ag' G τ' r' q' = true →
        Path.reachable ag G (Φ τ') (h.resBk R r') (h.back bk q') = true
  | _, _, .outcome _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .here l, _, hloc, hwf, hU, r', τ', q', hq' =>
      hloc l List.mem_cons_self hwf hU r' τ' q' hq'
  | _, _, .decision _ _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .decision y hc, hΦ, hloc, hwf, hU, r', τ', .cons (.dec b) q', hq' => by
      obtain ⟨h1, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
      refine (Bool.and_eq_true _ _).mpr ⟨?_, Ctx.reach_resBk hag (hc b)
        (fun τ'' z hz => hΦ τ'' z (Occ.of_step (.dec b) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩)) (hwf.decision b)
        (hU.step (.dec b)) (r' b) τ' q' hq'⟩
      rw [hΦ τ' y ⟨.here, rfl⟩, ← hag y]
      exact h1
  | _, _, .ambiguity _ _, _, _, _, _, (_, _), _, .here, _ => rfl
  | _, _, .ambiguity κ hc, hΦ, hloc, hwf, hU, (i, r'), τ', .cons (.amb j) q', hq' => by
      obtain ⟨h1, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
      exact (Bool.and_eq_true _ _).mpr ⟨h1, Ctx.reach_resBk hag (hc j)
        (fun τ'' z hz => hΦ τ'' z (Occ.of_step (.amb j) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.ambiguity j)
        (hU.step (.amb j)) (r' j) τ' q' hq'⟩
  | _, _, .chance _ _ _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .chance κ p hc, hΦ, hloc, hwf, hU, r', τ', .cons (.chn j) q', hq' => by
      obtain ⟨h1, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
      exact (Bool.and_eq_true _ _).mpr ⟨h1, Ctx.reach_resBk hag (hc j)
        (fun τ'' z hz => hΦ τ'' z (Occ.of_step (.chn j) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.chance.2.2 j)
        (hU.step (.chn j)) (r' j) τ' q' hq'⟩

/-- the back map is injective at the local positions, if the local back maps only send the
root to the root -/
theorem Ctx.eq_of_back_eq_local (hroot : ∀ {t t'} (l : L t t'), bk l .here = .here)
    (hbk : ∀ {t t'} (l : L t t') (p : Path t'), bk l p = .here → p = .here) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T')
      (q p : Path T'), q ∈ h.localPositions → h.back bk p = h.back bk q → p = q
  | _, _, .outcome _, _, _, hq, _ => by simp [Ctx.localPositions] at hq
  | _, _, .here l, q, p, hq, hpq => by
      rw [Ctx.localPositions, List.mem_singleton] at hq
      subst hq
      exact hbk l p (hpq.trans (hroot l))
  | _, _, .decision y hc, q, p, hq, hpq => by
      obtain ⟨b, -, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      cases p with
      | here => exact absurd hpq (by simp [Ctx.back])
      | cons s p' =>
        cases s with
        | dec b' =>
          have h2 := Path.cons.inj hpq
          have hb : (S.addLabelHom ι).actBack b' = (S.addLabelHom ι).actBack b := Step.dec.inj h2.1
          have hb' : b' = b := hb
          subst hb'
          rw [Ctx.eq_of_back_eq_local hroot hbk (hc b') q' p' hq' (eq_of_heq h2.2)]
  | _, _, .ambiguity κ hc, q, p, hq, hpq => by
      obtain ⟨j, -, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      cases p with
      | here => exact absurd hpq (by simp [Ctx.back])
      | cons s p' =>
        cases s with
        | amb j' =>
          have h2 := Path.cons.inj hpq
          have hj : j' = j := Step.amb.inj h2.1
          subst hj
          rw [Ctx.eq_of_back_eq_local hroot hbk (hc j') q' p' hq' (eq_of_heq h2.2)]
  | _, _, .chance κ p₀ hc, q, p, hq, hpq => by
      obtain ⟨j, -, hq⟩ := List.mem_flatMap.1 hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      cases p with
      | here => exact absurd hpq (by simp [Ctx.back])
      | cons s p' =>
        cases s with
        | chn j' =>
          have h2 := Path.cons.inj hpq
          have hj : j' = j := Step.chn.inj h2.1
          subst hj
          rw [Ctx.eq_of_back_eq_local hroot hbk (hc j') q' p' hq' (eq_of_heq h2.2)]

/-! ### Relations between resolutions, lifted along a derivation that adds a label -/

/-- a relation between resolutions of the two sides of a local rewrite, lifted along a
derivation: the resolutions agree on the context and are related at the rewritten subtrees -/
def Ctx.RelResA (Rel : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K}, L t t' → Res t → Res t' → Prop) :
    {T : GTree S O K} → {T' : GTree (S.addLabel ι) O K} → Ctx (S.addLabelHom ι) L T T' →
      Res T → Res T' → Prop
  | _, _, .outcome _, _, _ => True
  | _, _, .here l, r, r' => Rel l r r'
  | _, _, .decision _ hc, r, r' => ∀ b, Ctx.RelResA Rel (hc b) (r ((S.addLabelHom ι).actBack b)) (r' b)
  | _, _, .ambiguity _ hc, (i, r), (i', r') => i = i' ∧ ∀ j, Ctx.RelResA Rel (hc j) (r j) (r' j)
  | _, _, .chance _ _ hc, r, r' => ∀ j, Ctx.RelResA Rel (hc j) (r j) (r' j)

variable {Rel : ∀ {t : GTree S O K} {t' : GTree (S.addLabel ι) O K}, L t t' → Res t → Res t' → Prop}

theorem Ctx.relResA_resBk (hR : ∀ {t t'} (l : L t t') (r' : Res t'), Rel l (R.bk l r') r') :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T')
      (r' : Res T'), Ctx.RelResA Rel h (h.resBk R r') r'
  | _, _, .outcome _, _ => trivial
  | _, _, .here l, r' => hR l r'
  | _, _, .decision _ hc, r' => fun b => Ctx.relResA_resBk hR (hc b) (r' b)
  | _, _, .ambiguity _ hc, (_, r') => ⟨rfl, fun j => Ctx.relResA_resBk hR (hc j) (r' j)⟩
  | _, _, .chance _ _ hc, r' => fun j => Ctx.relResA_resBk hR (hc j) (r' j)

theorem Ctx.relResA_resFwd (hR : ∀ {t t'} (l : L t t') (r : Res t), Rel l r (R.fwd l r)) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T')
      (r : Res T), Ctx.RelResA Rel h r (h.resFwd R r)
  | _, _, .outcome _, _ => trivial
  | _, _, .here l, r => hR l r
  | _, _, .decision _ hc, r => fun b => Ctx.relResA_resFwd hR (hc b) (r b)
  | _, _, .ambiguity _ hc, (_, r) => ⟨rfl, fun j => Ctx.relResA_resFwd hR (hc j) (r j)⟩
  | _, _, .chance _ _ hc, r => fun j => Ctx.relResA_resFwd hR (hc j) (r j)

/-- reachability is transported back along a derivation for related resolutions -/
theorem Ctx.reach_relA (hag : ∀ y, ag' (some y) = ag y) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ τ' z, Occ (some z) T' → Φ τ' z = τ' (some z)) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
        ∀ (τ' : Profile (S.addLabel ι)) (q' : Path t'), Path.reachable ag' G τ' r' q' = true →
          Path.reachable ag G (Φ τ') r (bk l q') = true) →
      T.WF → UniqM M T → ∀ (r : Res T) (r' : Res T'), Ctx.RelResA Rel h r r' →
        ∀ (τ' : Profile (S.addLabel ι)) (q' : Path T'), Path.reachable ag' G τ' r' q' = true →
          Path.reachable ag G (Φ τ') r (h.back bk q') = true
  | _, _, .outcome _, _, _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .here l, _, hloc, hwf, hU, r, r', hrel, τ', q', hq' =>
      hloc l List.mem_cons_self hwf hU hrel τ' q' hq'
  | _, _, .decision _ _, _, _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .decision y hc, hΦ, hloc, hwf, hU, r, r', hrel, τ', .cons (.dec b) q', hq' => by
      obtain ⟨h1, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
      refine (Bool.and_eq_true _ _).mpr ⟨?_, Ctx.reach_relA hag (hc b)
        (fun τ'' z hz => hΦ τ'' z (Occ.of_step (.dec b) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩)) (hwf.decision b)
        (hU.step (.dec b)) _ (r' b) (hrel b) τ' q' hq'⟩
      rw [hΦ τ' y ⟨.here, rfl⟩, ← hag y]
      exact h1
  | _, _, .ambiguity _ _, _, _, _, _, (_, _), (_, _), _, _, .here, _ => rfl
  | _, _, .ambiguity κ hc, hΦ, hloc, hwf, hU, (i, r), (i', r'), hrel, τ', .cons (.amb j) q', hq' => by
      obtain ⟨rfl, hrel⟩ := hrel
      obtain ⟨h1, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
      exact (Bool.and_eq_true _ _).mpr ⟨h1, Ctx.reach_relA hag (hc j)
        (fun τ'' z hz => hΦ τ'' z (Occ.of_step (.amb j) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.ambiguity j)
        (hU.step (.amb j)) (r j) (r' j) (hrel j) τ' q' hq'⟩
  | _, _, .chance _ _ _, _, _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .chance κ p hc, hΦ, hloc, hwf, hU, r, r', hrel, τ', .cons (.chn j) q', hq' => by
      obtain ⟨h1, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
      exact (Bool.and_eq_true _ _).mpr ⟨h1, Ctx.reach_relA hag (hc j)
        (fun τ'' z hz => hΦ τ'' z (Occ.of_step (.chn j) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.chance.2.2 j)
        (hU.step (.chn j)) (r j) (r' j) (hrel j) τ' q' hq'⟩

/-- every reachable position of the old tree with a label satisfying `P` is the image of a
reachable position of the new tree with the corresponding label, for related resolutions -/
theorem Ctx.surj_relA (hag : ∀ y, ag' (some y) = ag y) (P : S.Y → Prop) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ τ' z, Occ (some z) T' → Φ τ' z = τ' (some z)) →
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → UniqM M t →
        ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
        ∀ (τ' : Profile (S.addLabel ι)) (q : Path t) (z : S.Y), P z → q.subtree.label? = some z →
          Path.reachable ag G (Φ τ') r q = true →
          ∃ q' : Path t', bk l q' = q ∧ q'.subtree.label? = some (some z) ∧
            Path.reachable ag' G τ' r' q' = true) →
      T.WF → UniqM M T → ∀ (r : Res T) (r' : Res T'), Ctx.RelResA Rel h r r' →
        ∀ (τ' : Profile (S.addLabel ι)) (q : Path T) (z : S.Y), P z → q.subtree.label? = some z →
          Path.reachable ag G (Φ τ') r q = true →
          ∃ q' : Path T', h.back bk q' = q ∧ q'.subtree.label? = some (some z) ∧
            Path.reachable ag' G τ' r' q' = true
  | _, _, .outcome _, _, _, _, _, _, _, _, _, .here, _, _, hz, _ => by simp [GTree.label?] at hz
  | _, _, .here l, _, hloc, hwf, hU, r, r', hrel, τ', q, z, hP, hz, hq =>
      hloc l List.mem_cons_self hwf hU hrel τ' q z hP hz hq
  | _, _, .decision _ _, _, _, _, _, _, _, _, _, .here, _, _, hz, _ => ⟨.here, rfl, by
      simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at hz ⊢; rw [hz]; rfl, rfl⟩
  | _, _, .decision y hc, hΦ, hloc, hwf, hU, r, r', hrel, τ', .cons (.dec a) q, z, hP, hz, hq => by
      obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := Ctx.surj_relA hag P (hc a)
        (fun τ'' z hz => hΦ τ'' z (Occ.of_step (Step.dec (y := (S.addLabelHom ι).f y) a) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩)) (hwf.decision a)
        (hU.step (.dec a)) _ (r' a) (hrel a) τ' q z hP hz hq
      refine ⟨.cons (.dec a) q', congrArg (Path.cons (.dec a)) hq'b, hq'y,
        (Bool.and_eq_true _ _).mpr ⟨?_, hq'r⟩⟩
      rw [hΦ τ' y ⟨.here, rfl⟩, ← hag y] at h1
      exact h1
  | _, _, .ambiguity _ _, _, _, _, _, (_, _), (_, _), _, _, .here, _, _, hz, _ => by
      simp [GTree.label?] at hz
  | _, _, .ambiguity κ hc, hΦ, hloc, hwf, hU, (i, r), (i', r'), hrel, τ', .cons (.amb j) q, z, hP,
      hz, hq => by
      obtain ⟨rfl, hrel⟩ := hrel
      obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := Ctx.surj_relA hag P (hc j)
        (fun τ'' z hz => hΦ τ'' z (Occ.of_step (.amb j) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.ambiguity j)
        (hU.step (.amb j)) (r j) (r' j) (hrel j) τ' q z hP hz hq
      exact ⟨.cons (.amb j) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1, hq'r⟩⟩
  | _, _, .chance _ _ _, _, _, _, _, _, _, _, _, .here, _, _, hz, _ => by simp [GTree.label?] at hz
  | _, _, .chance κ p hc, hΦ, hloc, hwf, hU, r, r', hrel, τ', .cons (.chn j) q, z, hP, hz, hq => by
      obtain ⟨h1, hq⟩ := (Bool.and_eq_true _ _).mp hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := Ctx.surj_relA hag P (hc j)
        (fun τ'' z hz => hΦ τ'' z (Occ.of_step (.chn j) hz))
        (fun l hl => hloc l (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hl⟩)) (hwf.chance.2.2 j)
        (hU.step (.chn j)) (r j) (r' j) (hrel j) τ' q z hP hz hq
      exact ⟨.cons (.chn j) q', congrArg _ hq'b, hq'y, (Bool.and_eq_true _ _).mpr ⟨h1, hq'r⟩⟩

/-- at a local position, reachability in the new tree is equivalent to reachability of its
image, for resolutions agreeing on the context -/
theorem Ctx.reach_local_iff (hroot : ∀ {t t'} (l : L t t'), bk l .here = .here)
    (hag : ∀ y, ag' (some y) = ag y) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) L T T'),
      (∀ τ' z, Occ (some z) T' → Φ τ' z = τ' (some z)) →
      ∀ (r : Res T) (r' : Res T'), Ctx.RelResA Rel h r r' →
        ∀ (τ' : Profile (S.addLabel ι)) (q' : Path T'), q' ∈ h.localPositions →
          (Path.reachable ag' G τ' r' q' = true ↔ Path.reachable ag G (Φ τ') r (h.back bk q') = true)
  | _, _, .outcome _, _, _, _, _, _, q', hq' => by simp [Ctx.localPositions] at hq'
  | _, _, .here l, _, _, _, _, _, q', hq' => by
      rw [Ctx.localPositions, List.mem_singleton] at hq'
      subst hq'
      exact ⟨fun _ => by rw [Ctx.back, hroot l]; rfl, fun _ => rfl⟩
  | _, _, .decision y hc, hΦ, r, r', hrel, τ', q', hq' => by
      obtain ⟨b, -, hq'⟩ := List.mem_flatMap.1 hq'
      obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
      have ih := Ctx.reach_local_iff hroot hag (hc b)
        (fun τ'' z hz => hΦ τ'' z (Occ.of_step (.dec b) hz)) _ (r' b) (hrel b) τ' q'' hq''
      show (_ && _) = true ↔ (_ && _) = true
      rw [Bool.and_eq_true, Bool.and_eq_true, ih, hΦ τ' y ⟨.here, rfl⟩, ← hag y]
      exact Iff.rfl
  | _, _, .ambiguity κ hc, hΦ, (i, r), (i', r'), hrel, τ', q', hq' => by
      obtain ⟨rfl, hrel⟩ := hrel
      obtain ⟨j, -, hq'⟩ := List.mem_flatMap.1 hq'
      obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
      have ih := Ctx.reach_local_iff hroot hag (hc j)
        (fun τ'' z hz => hΦ τ'' z (Occ.of_step (.amb j) hz)) (r j) (r' j) (hrel j) τ' q'' hq''
      show (_ && _) = true ↔ (_ && _) = true
      rw [Bool.and_eq_true, Bool.and_eq_true, ih]
  | _, _, .chance κ p hc, hΦ, r, r', hrel, τ', q', hq' => by
      obtain ⟨j, -, hq'⟩ := List.mem_flatMap.1 hq'
      obtain ⟨q'', hq'', rfl⟩ := List.mem_map.1 hq'
      have ih := Ctx.reach_local_iff hroot hag (hc j)
        (fun τ'' z hz => hΦ τ'' z (Occ.of_step (.chn j) hz)) (r j) (r' j) (hrel j) τ' q'' hq''
      show (_ && _) = true ↔ (_ && _) = true
      rw [Bool.and_eq_true, Bool.and_eq_true, ih]

end ctx

end Responsibility

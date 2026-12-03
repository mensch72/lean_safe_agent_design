import Responsibility.Results.OrbitA7
import Responsibility.Results.OrbitB_K
import Responsibility.Results.CastExamples
import Responsibility.Results.CastWeighted

/-!
# Blocks counted with positive probabilities; (MAR) fails for variants 10 and 10h

Agent B's block bound (`Results/OrbitB_Bound.lean`) ends a block at every chance node with at
least two successors.  A chance node with only one successor of positive probability does not
end the group's influence in a scenario (the zero branches are unreachable), so a block may run
through it: `GTree.pblk` counts blocks with this finer rule, and variant 6 is bounded by it under
complete information for the group's labels with two actions (`Rb_odrsuw_le_pblk`).  On the class `InvP`
(ambiguity nodes with at most one successor and complete information, as in agent B's
`OrbitB.Inv`; all conditions semantic, so kept by renamings) every orbit move keeps or lowers
`pblk`: (IND), (IAT), (IST), renamings (`TIso.pblk_eq`), regroupings and deletions; so variant 10
is bounded by it (`odrsuw_h_Rb_le_pblk`).

Multiple aberrations (`Examples.Multiple.T 1`, the second chance taken for sure): the path to the
second omission has one block, so variants 10 and 10h are at most `1` there; at the first
omission the owner of the first node alone (reached by a renaming and a subgroup step) gets `1`
from variant 6.  So (MAR) fails at `p = 1`: `odrsuw_h_not_MAR`, `odrspuw_h_not_MAR`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitA

open OrbitB ForwardF

variable {S S' : Sig} {O : Type}

/-- the number of successors of positive probability -/
def posCount (ι : Ix) (p : ι.T → K) : ℕ := (ι.elems.filter fun i => decide (0 < p i)).length

theorem two_le_posCount {ι : Ix} {p : ι.T → K} {i j : ι.T} (hij : i ≠ j) (hi : 0 < p i)
    (hj : 0 < p j) : 2 ≤ posCount ι p := by
  classical
  unfold posCount
  have hnd := (Ix.elems_nodup ι).filter (fun i => decide (0 < p i))
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : ({i, j} : Finset ι.T) ⊆ (ι.elems.filter fun i => decide (0 < p i)).toFinset := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [List.mem_toFinset, List.mem_filter]
    rcases hx with rfl | rfl
    · exact ⟨Ix.mem_elems _ _, by simpa using hi⟩
    · exact ⟨Ix.mem_elems _ _, by simpa using hj⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hij] at this
  exact this

theorem sum_single {α : Type} {l : List α} (hnd : l.Nodup) {j : α} (hj : j ∈ l) {p : α → K}
    (hz : ∀ i, i ≠ j → p i = 0) (f : α → K) : (l.map fun i => p i * f i).sum = p j * f j := by
  induction l with
  | nil => simp at hj
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hj with rfl | hj'
    · have : (l.map fun i => p i * f i).sum = 0 := List.sum_eq_zero fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        have : i ≠ j := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hi)
        rw [hz i this, zero_mul]
      rw [this, add_zero]
    · have haj : a ≠ j := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hj')
      rw [hz a haj, zero_mul, zero_add, ih (List.nodup_cons.1 hnd).2 hj']

theorem posCount_le (ι : Ix) (p : ι.T → K) : posCount ι p ≤ ι.elems.length :=
  List.length_filter_le _ _

section blk
variable {I I' : Type} [DecidableEq I] [DecidableEq I']

/-- blocks of the group along the worst path, a block ending at chance nodes with at least two
successors of positive probability -/
def _root_.Responsibility.GTree.pblk (ag : OwnerMap S I) (G : Group I) : GTree S O K → Bool → ℕ
  | .outcome _, _ => 0
  | .decision y child, o =>
      (if gnode ag G y && !o then 1 else 0) +
        natMax ((S.act y).elems.map fun a => GTree.pblk ag G (child a) (o || gnode ag G y))
  | .ambiguity ι child, o => natMax (ι.elems.map fun i => GTree.pblk ag G (child i) o)
  | .chance ι p child, o =>
      natMax (ι.elems.map fun i => GTree.pblk ag G (child i) (if 2 ≤ posCount ι p then false else o))

variable (ag : OwnerMap S I) (G : Group I)

theorem pblk_le_flag : ∀ (t : GTree S O K),
    t.pblk ag G true ≤ t.pblk ag G false ∧ t.pblk ag G false ≤ t.pblk ag G true + 1
  | .outcome _ => ⟨le_rfl, Nat.le_succ _⟩
  | .decision y child => by
      simp only [GTree.pblk, Bool.not_true, Bool.and_false, Bool.true_or, Bool.not_false,
        Bool.and_true, Bool.false_or]
      cases hg : gnode ag G y
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ⟨natMax_mono fun a _ => (pblk_le_flag (child a)).1,
          natMax_map_le_add_one fun a _ => (pblk_le_flag (child a)).2⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        omega
  | .ambiguity ι child => by
      simp only [GTree.pblk]
      exact ⟨natMax_mono fun a _ => (pblk_le_flag (child a)).1,
        natMax_map_le_add_one fun a _ => (pblk_le_flag (child a)).2⟩
  | .chance ι p child => by
      simp only [GTree.pblk]
      split_ifs
      · exact ⟨le_rfl, Nat.le_succ _⟩
      · exact ⟨natMax_mono fun a _ => (pblk_le_flag (child a)).1,
          natMax_map_le_add_one fun a _ => (pblk_le_flag (child a)).2⟩

theorem pblk_true_le (t : GTree S O K) : t.pblk ag G true ≤ t.pblk ag G false := (pblk_le_flag ag G t).1
theorem pblk_false_le (t : GTree S O K) : t.pblk ag G false ≤ t.pblk ag G true + 1 :=
  (pblk_le_flag ag G t).2

theorem pblk_le_of_flag (t : GTree S O K) (o : Bool) :
    t.pblk ag G o ≤ (if !o then 1 else 0) + t.pblk ag G true := by
  cases o
  · simpa [Nat.add_comm] using pblk_false_le ag G t
  · simp

variable {ag G}

theorem pblk_congr {ag' : OwnerMap S I'} {G' : Group I'} (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') :
    ∀ (t : GTree S O K) (o : Bool), t.pblk ag G o = t.pblk ag' G' o
  | .outcome _, _ => rfl
  | .decision y child, o => by
      simp only [GTree.pblk, gnode_congr h y, pblk_congr h]
  | .ambiguity ι child, o => by simp only [GTree.pblk, pblk_congr h]
  | .chance ι p child, o => by simp only [GTree.pblk, pblk_congr h]

theorem pblk_mono {H : Group I} (hGH : G ⊆ H) :
    ∀ (t : GTree S O K) (o : Bool), t.pblk ag G o ≤ t.pblk ag H o
  | .outcome _, _ => le_rfl
  | .decision y child, o => by
      simp only [GTree.pblk]
      have hgh : gnode ag G y = true → gnode ag H y = true := by
        simp only [gnode, Bool.and_eq_true, decide_eq_true_eq]
        exact fun h => ⟨hGH h.1, h.2⟩
      cases hg : gnode ag G y <;> cases hh : gnode ag H y
      · simp only [Bool.false_and, Bool.or_false]
        exact Nat.add_le_add_left (natMax_mono fun a _ => pblk_mono hGH (child a) o) _
      · simp only [Bool.false_and, Bool.true_and, Bool.or_true, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        refine natMax_le fun x hx => ?_
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        refine (pblk_mono hGH (child a) o).trans ((pblk_le_of_flag ag H (child a) o).trans ?_)
        exact Nat.add_le_add_left
          (le_natMax (List.mem_map_of_mem (f := fun a => GTree.pblk ag H (child a) true) ha)) _
      · exact absurd (hgh hg) (by simp [hh])
      · simp only [Bool.true_and, Bool.or_true]
        exact Nat.add_le_add_left (natMax_mono fun a _ => pblk_mono hGH (child a) true) _
  | .ambiguity ι child, o => by
      simp only [GTree.pblk]
      exact natMax_mono fun a _ => pblk_mono hGH (child a) o
  | .chance ι p child, o => by
      simp only [GTree.pblk]
      exact natMax_mono fun a _ => pblk_mono hGH (child a) _

theorem pblk_relabel {ag' : OwnerMap S' I} (φ : SigHom S S') (hag : ∀ y, ag' (φ.f y) = ag y) :
    ∀ (t : GTree S O K) (o : Bool), (t.relabel φ).pblk ag' G o = t.pblk ag G o
  | .outcome _, _ => rfl
  | .decision y child, o => by
      simp only [GTree.relabel, GTree.pblk, gnode_relabel φ hag y, pblk_relabel φ hag]
      congr 1
      exact natMax_map_equiv (φ.e y).symm (fun a => (child a).pblk ag G (o || gnode ag G y))
  | .ambiguity ι child, o => by simp only [GTree.relabel, GTree.pblk, pblk_relabel φ hag]
  | .chance ι p child, o => by simp only [GTree.relabel, GTree.pblk, pblk_relabel φ hag]

theorem IST.pblk_eq {t t' : GTree S O K} (l : IST t t') {ag : OwnerMap S I} (o : Bool) :
    t'.pblk ag G o = t.pblk ag G o := by
  cases l with
  | amb t => simp [GTree.pblk, Ix.elems, natMax]
  | chn p t =>
    have h := posCount_le (Ix.fin 0) p
    have h' : ¬ 2 ≤ posCount (Ix.fin 0) p := by simp [Ix.elems] at h; omega
    simp [GTree.pblk, Ix.elems, natMax, h']
  | dec y hy child =>
    have hg : gnode ag G y = false := by
      have := Ix.length_le_one_of_subsingleton hy
      simp only [gnode, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      right; omega
    simp only [GTree.pblk, hg, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
      Bool.or_false]
    rw [Ix.elems_eq_of_subsingleton _ hy]
    simp [natMax]

theorem CAM.pblk_le {ι : Ix} {t t'} (l : CAM (S := S) (O := O) (K := K) ι t t') {ag : OwnerMap S I} {y : S.Y}
    (hy : CAM.label l = y) (o : Bool) :
    t'.pblk (fun z : Option S.Y => z.elim (ag y) ag) G o ≤ t.pblk ag G o := by
  cases l with
  | remove y₀ e child =>
    simp only [CAM.label] at hy
    subst hy
    have hr : ∀ (u : GTree S O K) (o' : Bool),
        (u.relabel (S.addLabelHom ι)).pblk (fun z : Option S.Y => z.elim (ag y₀) ag) G o' =
          u.pblk ag G o' :=
      fun u o' => pblk_relabel (ag' := fun z : Option S.Y => z.elim (ag y₀) ag)
        (S.addLabelHom ι) (fun _ => rfl) u o'
    simp only [GTree.pblk, hr]
    have hgg : gnode (S := S.addLabel ι) (fun z : Option S.Y => z.elim (ag y₀) ag) G none = true →
        gnode ag G y₀ = true := by
      intro h
      unfold gnode at h ⊢
      simp only [Option.elim_none, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      refine ⟨of_decide_eq_true h.1, ?_⟩
      rw [Ix.length_elems_equiv e]; exact Ix.two_le_opt_length ι
    have hsub : ∀ (f : S.Act y₀ → ℕ),
        natMax (ι.elems.map fun i => f (e.symm (some i))) ≤ natMax ((S.act y₀).elems.map f) :=
      fun f => natMax_le fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact le_natMax (List.mem_map_of_mem (Ix.mem_elems _ _))
    cases hg' : gnode (S := S.addLabel ι) (fun z : Option S.Y => z.elim (ag y₀) ag) G none
    · cases hg : gnode ag G y₀
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.or_false]
        exact hsub (fun a => GTree.pblk ag G (child a) o)
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.or_false,
          Bool.or_true]
        refine natMax_le fun x hx => ?_
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        refine (pblk_le_of_flag ag G _ o).trans (Nat.add_le_add_left ?_ _)
        exact le_natMax (List.mem_map_of_mem (f := fun a => GTree.pblk ag G (child a) true)
          (Ix.mem_elems _ _))
    · rw [hgg hg']
      simp only [Bool.or_true]
      exact Nat.add_le_add_left (hsub (fun a => GTree.pblk ag G (child a) true)) _

theorem Ctx.pblk_le_cam {ι : Ix} {ag : OwnerMap S I} {y : S.Y} :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
      (∀ l ∈ h.locals, CAM.label l.2.2 = y) → ∀ o : Bool,
        T'.pblk (fun z : Option S.Y => z.elim (ag y) ag) G o ≤ T.pblk ag G o
  | _, _, .outcome _, _, _ => le_rfl
  | _, _, .here l, hl, o => CAM.pblk_le l (hl ⟨_, _, l⟩ (List.mem_singleton_self _)) o
  | _, _, @Ctx.decision _ _ _ _ _ _ y' child _ h, hl, o => by
      simp only [GTree.pblk, gnode_relabel (ag' := fun z : Option S.Y => z.elim (ag y) ag)
        (S.addLabelHom ι) (fun _ => rfl) y']
      refine Nat.add_le_add_left ?_ _
      refine (natMax_mono fun b _ => Ctx.pblk_le_cam (h b) (fun l hl' => hl l ?_) _).trans
        (le_of_eq ?_)
      · exact List.mem_flatMap.2 ⟨b, Ix.mem_elems _ _, hl'⟩
      · exact natMax_map_equiv ((S.addLabelHom ι).e y').symm
          (fun a => (child a).pblk ag G (o || gnode ag G y'))
  | _, _, .ambiguity _ h, hl, o => by
      simp only [GTree.pblk]
      exact natMax_mono fun i _ => Ctx.pblk_le_cam (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ _, hl'⟩)) _
  | _, _, .chance _ _ h, hl, o => by
      simp only [GTree.pblk]
      exact natMax_mono fun i _ => Ctx.pblk_le_cam (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ _, hl'⟩)) _

end blk

section tel
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] (τ : Profile S)

theorem pblk_dec_ge {y : S.Y} {child : S.Act y → GTree S O K} (o : Bool) (a : S.Act y) :
    (if gnode ag G y && !o then 1 else 0) + (child a).pblk ag G (o || gnode ag G y) ≤
      (GTree.decision y child).pblk ag G o := by
  simp only [GTree.pblk]
  exact Nat.add_le_add_left (le_natMax (List.mem_map_of_mem
    (f := fun a => (child a).pblk ag G (o || gnode ag G y)) (Ix.mem_elems _ a))) _

theorem pblk_amb_ge {ι : Ix} {child : ι.T → GTree S O K} (o : Bool) (j : ι.T) :
    (child j).pblk ag G o ≤ (GTree.ambiguity ι child).pblk ag G o := by
  simp only [GTree.pblk]
  exact le_natMax (List.mem_map_of_mem (f := fun i => (child i).pblk ag G o) (Ix.mem_elems _ j))

theorem pblk_chn_ge {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K} (o : Bool) (j : ι.T) :
    (child j).pblk ag G (if 2 ≤ posCount ι p then false else o) ≤
      (GTree.chance ι p child).pblk ag G o := by
  simp only [GTree.pblk]
  exact le_natMax (List.mem_map_of_mem
    (f := fun i => (child i).pblk ag G (if 2 ≤ posCount ι p then false else o)) (Ix.mem_elems _ j))

theorem tel_rhs_nonneg {t : GTree S O K} (ht : t.WF) (r : Res t) (o : Bool) :
    0 ≤ ((t.pblk ag G o : ℕ) : K) + (if o then 1 - wAt ag G ε τ r .here else 0) := by
  have := wAt_le_one ag G ε τ ht r .here
  have h0 : (0 : K) ≤ ((t.pblk ag G o : ℕ) : K) := Nat.cast_nonneg _
  split_ifs <;> linarith

/-- **the block bound** in a scenario: the telescoping terms along a path add up to at most the
number of blocks below the root, plus `1 − w` if the current block has already been counted -/
theorem pblk_tel_le : ∀ {t : GTree S O K}, t.WF → ∀ (r : Res t) (z : Path t) (o : Bool),
    pathSum ag G t (tel ag G ε τ r) z ≤
      ((t.pblk ag G o : ℕ) : K) + (if o then 1 - wAt ag G ε τ r .here else 0)
  | t, ht, r, .here, o => by
      have h1 : pathSum ag G t (tel ag G ε τ r) .here = 0 := by simp [pathSum, Path.prefixes]
      rw [h1]
      exact tel_rhs_nonneg ag G ε τ ht r o
  | .decision y child, ht, r, .cons (.dec a) z, o => by
      rw [pathSum_tel_cons]
      have hca := ht.decision a
      have htel : tel ag G ε τ r .here (.dec a) = wAt ag G ε τ (r a) .here - wAt ag G ε τ r .here := by
        unfold tel; simp only [Path.reachable, ↓reduceIte]; rfl
      have hwc := wAt_le_one ag G ε τ hca (r a) .here
      have hwc0 := wAt_nonneg ag G ε τ hca (r a) .here
      have hwt := wAt_le_one ag G ε τ ht r .here
      have hwt0 := wAt_nonneg ag G ε τ ht r .here
      have hb := pblk_dec_ge ag G (child := child) o a
      have hbq : ((if gnode ag G y && !o then 1 else 0 : ℕ) : K) +
          (((child a).pblk ag G (o || gnode ag G y) : ℕ) : K) ≤
            (((GTree.decision y child).pblk ag G o : ℕ) : K) := by exact_mod_cast hb
      have ih := pblk_tel_le hca (r a) z (o || gnode ag G y)
      by_cases hyG : ag y ∈ G
      · have hgd : (GTree.decision y child).isGdec ag G = true := by simp [GTree.isGdec, hyG]
        have hre : Path.reachable ag G τ r (.cons (.dec a) .here) = true := by
          simp [Path.reachable, hyG]
        rw [if_pos hgd, htel, if_pos hre]
        change _ + pathSum ag G (child a) (tel ag G ε τ (r a)) z ≤ _
        cases hg : gnode ag G y
        · -- a single action: the step changes nothing
          have hlen : ¬ 2 ≤ (S.act y).elems.length := by
            simpa [gnode, hyG] using hg
          have hsub : ∀ b c : S.Act y, b = c := Ix.subsingleton_of_length_le_one (by omega)
          have hupd : ∀ σ : Profile S, Function.update σ y a = σ := fun σ =>
            Function.update_eq_self_iff.2 (hsub _ _)
          have heq := pmin_like_update_eq_step ag G ε τ ht r (.dec a) (y := y) (a := a) rfl hyG
          simp only [hupd] at heq
          have hw : wAt ag G ε τ (r a) .here = wAt ag G ε τ r .here := by
            rw [wAt_here, wAt_here]; exact heq.symm
          rw [hg] at ih hbq
          simp only [Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Nat.cast_zero, zero_add] at ih hbq
          rw [hw] at ih ⊢
          cases o <;> simp only [↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> linarith
        · rw [hg] at ih hbq
          cases o <;> simp only [Bool.or_true, Bool.true_or, Bool.false_or, Bool.or_false, Bool.or_self, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.and_self, ↓reduceIte, Bool.false_eq_true, Nat.cast_one, Nat.cast_zero, zero_add] at ih hbq ⊢ <;> linarith
      · have hgd : (GTree.decision y child).isGdec ag G = false := by simp [GTree.isGdec, hyG]
        have hg : gnode ag G y = false := by simp [gnode, hyG]
        rw [if_neg (by simp [hgd]), zero_add]
        rw [hg] at ih hbq
        simp only [Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Nat.cast_zero, zero_add] at ih hbq
        by_cases hre : Path.reachable ag G τ r (.cons (.dec a) .here) = true
        · rw [if_pos hre]
          change pathSum ag G (child a) (tel ag G ε τ (r a)) z ≤ _
          have hw : wAt ag G ε τ (r a) .here = wAt ag G ε τ r .here := by
            rw [wAt_here, wAt_here]
            exact pmin_congr fun σ =>
              (like_eq_step_of_reach ag G ε τ r (.dec a) hgd rfl hre σ).symm
          rw [hw] at ih
          cases o <;> simp only [↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> linarith
        · rw [if_neg hre]; exact tel_rhs_nonneg ag G ε τ ht r o
  | .ambiguity ι child, ht, r, .cons (.amb j) z, o => by
      rw [pathSum_tel_cons]
      obtain ⟨i, r⟩ := r
      have hgd : (GTree.ambiguity ι child).isGdec ag G = false := rfl
      rw [if_neg (by simp [hgd]), zero_add]
      by_cases hre : Path.reachable ag G τ (t := GTree.ambiguity ι child) (i, r)
          (.cons (.amb j) .here) = true
      · rw [if_pos hre]
        have hij : i = j := by simpa [Path.reachable] using hre
        subst hij
        have hca := ht.ambiguity i
        have ih := pblk_tel_le hca (r i) z o
        have hb : (((child i).pblk ag G o : ℕ) : K) ≤ (((GTree.ambiguity ι child).pblk ag G o : ℕ) : K) := by
          exact_mod_cast pblk_amb_ge ag G o i
        change pathSum ag G (child i) (tel ag G ε τ (r i)) z ≤ _
        have hw : wAt ag G ε τ (r i) .here =
            wAt ag G ε τ (t := GTree.ambiguity ι child) (i, r) .here := rfl
        rw [hw] at ih
        cases o <;> simp only [↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> linarith
      · rw [if_neg hre]; exact tel_rhs_nonneg ag G ε τ ht _ o
  | .chance ι p child, ht, r, .cons (.chn j) z, o => by
      rw [pathSum_tel_cons]
      have hgd : (GTree.chance ι p child).isGdec ag G = false := rfl
      rw [if_neg (by simp [hgd]), zero_add]
      by_cases hre : Path.reachable ag G τ r (.cons (.chn j) .here) = true
      · rw [if_pos hre]
        have hca := (GTree.WF.chance ht).2.2 j
        have hb := pblk_chn_ge ag G (p := p) (child := child) o j
        change pathSum ag G (child j) (tel ag G ε τ (r j)) z ≤ _
        by_cases hm : 2 ≤ posCount ι p
        · rw [if_pos hm] at hb
          have ih := pblk_tel_le hca (r j) z false
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at ih
          have hbq : (((child j).pblk ag G false : ℕ) : K) ≤
              (((GTree.chance ι p child).pblk ag G o : ℕ) : K) := by exact_mod_cast hb
          have := tel_rhs_nonneg ag G ε τ ht r o
          have h0 : (0 : K) ≤ (if o then 1 - wAt ag G ε τ r .here else 0) := by
            have := wAt_le_one ag G ε τ ht r .here
            split_ifs <;> linarith
          linarith
        · rw [if_neg hm] at hb
          have ih := pblk_tel_le hca (r j) z o
          have hbq : (((child j).pblk ag G o : ℕ) : K) ≤
              (((GTree.chance ι p child).pblk ag G o : ℕ) : K) := by exact_mod_cast hb
          have hpj : 0 < p j := by simpa [Path.reachable] using hre
          have hz : ∀ i, i ≠ j → p i = 0 := by
            intro i hij
            by_contra hne
            have hpos : 0 < p i := lt_of_le_of_ne ((GTree.WF.chance ht).1 i) (Ne.symm hne)
            exact hm (two_le_posCount hij hpos hpj)
          have hp1 : p j = 1 := by
            have h1 := (GTree.WF.chance ht).2.1
            have h2 := sum_single (Ix.elems_nodup ι) (Ix.mem_elems ι j) hz (fun _ => (1 : K))
            simp only [mul_one] at h2
            rw [← h2]; exact h1
          have hw : wAt ag G ε τ (r j) .here = wAt ag G ε τ r .here := by
            rw [wAt_here, wAt_here]
            refine pmin_congr fun σ => ?_
            show _ = (ι.elems.map fun i => p i * like ag G ε σ τ (child i) (r i)).sum
            rw [sum_single (Ix.elems_nodup ι) (Ix.mem_elems ι j) hz (fun i => like ag G ε σ τ (child i) (r i)), hp1, one_mul]
          rw [hw] at ih
          cases o <;> simp only [↓reduceIte, Bool.false_eq_true] at ih ⊢ <;> linarith
      · rw [if_neg hre]; exact tel_rhs_nonneg ag G ε τ ht r o

end tel

theorem Rb_odrsuw_le_pblk {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
    [DecidablePred ε] {T : GTree S O K} (hT : T.WF) (hci : CIm ag G T) (p : Path T) :
    Rb_odrsuw ownerInfo ag G ε T p ≤ T.pblk ag G false := by
  refine pmax_le fun τ => rmax_le fun r => ?_
  rw [pathSum_congr_prefixes ag G p (Δ' := tel ag G ε τ r) fun x _ hg =>
    riskZ_odrsuw_eq_tel ag G ε τ hT hci r x.1 x.2 hg]
  simpa using pblk_tel_le ag G ε τ hT r p false

section ctx
variable {I : Type} [DecidableEq I] {G : Group I} {ag : OwnerMap S I}
  {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type} {ag' : OwnerMap S' I}

theorem Ctx.pblk_le' (hag : ∀ y, ag' (φ.f y) = ag y) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → ∀ o, t'.pblk ag' G o ≤ t.pblk ag G o) →
      ∀ o, T'.pblk ag' G o ≤ T.pblk ag G o
  | _, _, .outcome _, _, _ => le_rfl
  | _, _, .here l, hl, o => hl l List.mem_cons_self o
  | _, _, @Ctx.decision _ _ _ _ _ _ y child _ h, hl, o => by
      simp only [GTree.pblk, gnode_relabel φ hag y]
      refine Nat.add_le_add_left ?_ _
      refine (natMax_mono fun b _ => Ctx.pblk_le' hag (h b)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)) _).trans (le_of_eq ?_)
      exact natMax_map_equiv (φ.e y).symm (fun a => (child a).pblk ag G (o || gnode ag G y))
  | _, _, .ambiguity _ h, hl, o => by
      simp only [GTree.pblk]
      exact natMax_mono fun i _ => Ctx.pblk_le' hag (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) _
  | _, _, .chance _ _ h, hl, o => by
      simp only [GTree.pblk]
      exact natMax_mono fun i _ => Ctx.pblk_le' hag (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) _

theorem Ctx.pblk_ge' (hag : ∀ y, ag' (φ.f y) = ag y) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'),
      (∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → ∀ o, t.pblk ag G o ≤ t'.pblk ag' G o) →
      ∀ o, T.pblk ag G o ≤ T'.pblk ag' G o
  | _, _, .outcome _, _, _ => le_rfl
  | _, _, .here l, hl, o => hl l List.mem_cons_self o
  | _, _, @Ctx.decision _ _ _ _ _ _ y child _ h, hl, o => by
      simp only [GTree.pblk, gnode_relabel φ hag y]
      refine Nat.add_le_add_left ?_ _
      refine (le_of_eq ?_).trans (natMax_mono fun b _ => Ctx.pblk_ge' hag (h b)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)) _)
      exact (natMax_map_equiv (φ.e y).symm (fun a => (child a).pblk ag G (o || gnode ag G y))).symm
  | _, _, .ambiguity _ h, hl, o => by
      simp only [GTree.pblk]
      exact natMax_mono fun i _ => Ctx.pblk_ge' hag (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) _
  | _, _, .chance _ _ h, hl, o => by
      simp only [GTree.pblk]
      exact natMax_mono fun i _ => Ctx.pblk_ge' hag (h i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) _

end ctx

/-! ### Positive blocks along (IND), (IAT) and renamings -/

section pblkMoves
variable {I : Type} [DecidableEq I] {G : Group I}

theorem IND.pblk_eq {y' : S.Y} {ι : Ix} {t t'} (l : IND (O := O) (K := K) y' ι t t')
    {ag : Option S.Y → I} (hag : ag none = ag (some y')) (o : Bool) :
    t'.pblk (fun z : Option (Option S.Y) => z.elim (ag none) ag) G o = t.pblk ag G o := by
  cases l with
  | merge child' other =>
    have hr : ∀ (u : GTree (S.addLabel (.opt ι)) O K) (o' : Bool),
        (u.relabel ((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι))).pblk
          (fun z : Option (Option S.Y) => z.elim (ag none) ag) G o' = u.pblk ag G o' :=
      fun u o' => pblk_relabel (ag' := fun z : Option (Option S.Y) => z.elim (ag none) ag)
        ((S.addLabel (.opt ι)).addLabelHom (.sum (S.act y') ι)) (fun _ => rfl) u o'
    have hg : gnode (S := (S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι))
        (fun z : Option (Option S.Y) => z.elim (ag none) ag) G none =
          gnode (S := S.addLabel (.opt ι)) ag G none := by
      show (decide (ag none ∈ G) && decide (2 ≤ (Ix.sum (S.act y') ι).elems.length)) =
        (decide (ag none ∈ G) && decide (2 ≤ (Ix.opt ι).elems.length))
      rw [decide_eq_true (Ix.two_le_sum_length _ _), decide_eq_true (Ix.two_le_opt_length _)]
    simp only [GTree.pblk]
    rw [hg, natMax_sum, natMax_opt]
    simp only [Sum.elim_inl, Sum.elim_inr, Option.elim_some, Option.elim_none, hr, GTree.pblk]
    congr 1
    cases hgn : gnode (S := S.addLabel (.opt ι)) ag G none
    · have hgi : gnode (S := S.addLabel (.opt ι)) ag G (some y') = false := by
        unfold gnode at hgn ⊢
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hgn ⊢
        rcases hgn with h | h
        · exact Or.inl (hag ▸ h)
        · exact absurd (Ix.two_le_opt_length ι) h
      simp only [Bool.or_false, hgi, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · simp only [Bool.or_true, Bool.true_or, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, Nat.zero_add]

theorem IATdec.pblk_eq {ι κ : Ix} {t t'} (l : IATdec (S := S) (O := O) (K := K) ι κ t t')
    (hκ : t.ambLe1 = true ∨ t'.ambLe1 = true) {ag : Option S.Y → I} (o : Bool) :
    t'.pblk ag G o = t.pblk ag G o := by
  cases l with
  | pull inner other =>
    have hk : κ.elems.length ≤ 1 := by
      rcases hκ with h | h
      · exact (ambLe1_ambiguity.1 (ambLe1_decision.1 h none)).1
      · exact (ambLe1_ambiguity.1 h).1
    simp only [GTree.pblk]
    rw [natMax_elems_singleton hk _ κ.default]
    congr 1
    refine natMax_map_congr fun a _ => ?_
    cases a with
    | none =>
      simp only [Option.elim, GTree.pblk]
      rw [natMax_elems_singleton hk _ κ.default]
    | some i => rfl

theorem IATchn.pblk_eq {t t'} (l : IATchn (S := S) (O := O) (K := K) t t')
    (hκ : t.ambLe1 = true ∨ t'.ambLe1 = true) {ag : OwnerMap S I} (o : Bool) :
    t'.pblk ag G o = t.pblk ag G o := by
  cases l with
  | pull ι κ p inner other =>
    have hk : κ.elems.length ≤ 1 := by
      rcases hκ with h | h
      · exact (ambLe1_ambiguity.1 (ambLe1_chance.1 h none)).1
      · exact (ambLe1_ambiguity.1 h).1
    simp only [GTree.pblk]
    rw [natMax_elems_singleton hk _ κ.default]
    refine natMax_map_congr fun a _ => ?_
    cases a with
    | none =>
      simp only [Option.elim, GTree.pblk]
      rw [natMax_elems_singleton hk _ κ.default]
    | some i => rfl


theorem posCount_equiv {ι ι' : Ix} (e : ι'.T ≃ ι.T) (p : ι.T → K) :
    posCount ι' (fun j => p (e j)) = posCount ι p := by
  unfold posCount
  have h := ((Ix.perm_map_equiv e).filter (fun i => decide (0 < p i))).length_eq
  rw [List.filter_map, List.length_map] at h
  exact h

theorem Reindex.pblk_eq {t t'} (l : Reindex (S := S) (K := K) (O := O) t t')
    (_ : t.ambLe1 = true ∨ t'.ambLe1 = true) {ag : OwnerMap S I} (o : Bool) :
    t'.pblk ag G o = t.pblk ag G o := by
  cases l with
  | amb ι ι' e child =>
    simp only [GTree.pblk]
    exact natMax_map_equiv e fun i => (child i).pblk ag G o
  | chn ι ι' e p child =>
    simp only [GTree.pblk]
    rw [posCount_equiv e p]
    exact natMax_map_equiv e fun i => (child i).pblk ag G (if 2 ≤ posCount ι p then false else o)


section ctxA
variable {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type} {ag : OwnerMap S I} {ag' : OwnerMap S' I}

theorem Ctx.pblkA_le (hag : ∀ y, ag' (φ.f y) = ag y)
    (hL : ∀ {t t'} (_ : L t t') (o : Bool), t.ambLe1 = true → t'.pblk ag' G o ≤ t.pblk ag G o) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T') (o : Bool), T.ambLe1 = true →
      T'.pblk ag' G o ≤ T.pblk ag G o
  | _, _, .outcome _, _, _ => le_rfl
  | _, _, .here l, o, h => hL l o h
  | _, _, @Ctx.decision _ _ _ _ _ _ y child _ h, o, hT => by
      simp only [GTree.pblk, gnode_relabel φ hag y]
      refine Nat.add_le_add_left ?_ _
      refine (natMax_mono fun b _ => Ctx.pblkA_le hag hL (h b) _ (ambLe1_decision.1 hT _)).trans
        (le_of_eq ?_)
      exact natMax_map_equiv (φ.e y).symm (fun a => (child a).pblk ag G (o || gnode ag G y))
  | _, _, .ambiguity _ h, o, hT => by
      simp only [GTree.pblk]
      exact natMax_mono fun i _ => Ctx.pblkA_le hag hL (h i) _ ((ambLe1_ambiguity.1 hT).2 i)
  | _, _, .chance _ _ h, o, hT => by
      simp only [GTree.pblk]
      exact natMax_mono fun i _ => Ctx.pblkA_le hag hL (h i) _ (ambLe1_chance.1 hT i)

theorem Ctx.pblkA_ge (hag : ∀ y, ag' (φ.f y) = ag y)
    (hL : ∀ {t t'} (_ : L t t') (o : Bool), t'.ambLe1 = true → t.pblk ag G o ≤ t'.pblk ag' G o) :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (_ : Ctx φ L T T') (o : Bool), T'.ambLe1 = true →
      T.pblk ag G o ≤ T'.pblk ag' G o
  | _, _, .outcome _, _, _ => le_rfl
  | _, _, .here l, o, h => hL l o h
  | _, _, @Ctx.decision _ _ _ _ _ _ y child _ h, o, hT => by
      simp only [GTree.pblk, gnode_relabel φ hag y]
      refine Nat.add_le_add_left ?_ _
      refine (le_of_eq ?_).trans
        (natMax_mono fun b _ => Ctx.pblkA_ge hag hL (h b) _ (ambLe1_decision.1 hT _))
      exact (natMax_map_equiv (φ.e y).symm (fun a => (child a).pblk ag G (o || gnode ag G y))).symm
  | _, _, .ambiguity _ h, o, hT => by
      simp only [GTree.pblk]
      exact natMax_mono fun i _ => Ctx.pblkA_ge hag hL (h i) _ ((ambLe1_ambiguity.1 hT).2 i)
  | _, _, .chance _ _ h, o, hT => by
      simp only [GTree.pblk]
      exact natMax_mono fun i _ => Ctx.pblkA_ge hag hL (h i) _ (ambLe1_chance.1 hT i)

end ctxA

section tisoP
variable {O' : Type} {φ : SigHom S S'} {g : O → O'}

theorem _root_.Responsibility.TIso.pblk_eq {I : Type} [DecidableEq I] {G : Group I} {ag : OwnerMap S I} {ag' : OwnerMap S' I}
    (hag : ∀ y, ag' (φ.f y) = ag y) :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t') (o : Bool),
      t'.pblk ag' G o = t.pblk ag G o
  | _, _, .outcome _, _ => rfl
  | _, _, @TIso.decision _ _ _ _ _ _ _ y child child' h, o => by
      simp only [GTree.pblk, gnode_relabel φ hag y]
      congr 1
      rw [natMax_map_congr fun b _ => TIso.pblk_eq hag (h b) _]
      exact natMax_map_equiv (φ.e y).symm (fun a => (child a).pblk ag G (o || gnode ag G y))
  | _, _, .ambiguity _ h, o => by
      simp only [GTree.pblk]
      exact natMax_map_congr fun i _ => TIso.pblk_eq hag (h i) _
  | _, _, .chance _ _ h, o => by
      simp only [GTree.pblk]
      exact natMax_map_congr fun i _ => TIso.pblk_eq hag (h i) _

end tisoP

end pblkMoves

/-! ### The class with complete information -/

section cls
variable {I : Type} [DecidableEq I]

/-- the class: well formed, ambiguity nodes with at most one successor, complete information for
the group's labels with two or more actions, at most `n` positive blocks (all semantic, so kept by
renamings) -/
structure InvP (c : Config K) (n : ℕ) : Prop where
  wf : c.T.WF
  amb : c.T.ambLe1 = true
  ci : CIm c.ag c.G c.T
  blk : c.T.pblk c.ag c.G false ≤ n

theorem EqStep.invP_fwd {c c' : Config K} (h : EqStep c c') {n : ℕ} (hc : InvP c n) : InvP c' n := by
  cases h with
  | own S ag ag' T ε G G' hm p b =>
    exact ⟨hc.wf, hc.amb, CIm.congr hm hc.ci, (pblk_congr hm T false).symm ▸ hc.blk⟩
  | igc S ag T hT ε G i i' hi hi' p b =>
    have hm : ∀ y, ag y ∈ G ↔ (fun y => if ag y = i' then i else ag y) y ∈ G := fun y => by
      by_cases h : ag y = i' <;> simp [h, hi, hi']
    exact ⟨hc.wf, hc.amb, CIm.congr hm hc.ci, (pblk_congr hm T false).symm ▸ hc.blk⟩
  | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => (IND.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', ?_, ?_⟩
    · rintro (_ | x) hx hl
      · exact c3.le
      · exact (Ctx.count_le x (some x) (fun y h => Option.some.inj h)
          (fun l _ => IND.count_some_le l x) h hc.amb).trans (hc.ci x hx hl)
    · exact (Ctx.pblkA_le (fun _ => rfl) (fun l o _ => (IND.pblk_eq l hag o).le) h false hc.amb).trans
        hc.blk
  | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => (IND.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', ?_, ?_⟩
    · rintro (_ | x) hx hl
      · exact c3.le
      · exact (Ctx.count_le x (some x) (fun y h => Option.some.inj h)
          (fun l _ => IND.count_some_le l x) h hc.amb).trans (hc.ci x hx hl)
    · exact (Ctx.pblkA_le (fun _ => rfl) (fun l o _ => (IND.pblk_eq l hag o).le) h false hc.amb).trans
        hc.blk
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATdec.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l ht => (IATdec.count_eq l (Or.inl ht) z).le)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_le (fun _ => rfl) (fun l o ht => (IATdec.pblk_eq l (Or.inl ht) o).le) h false
        hc.amb).trans hc.blk
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATdec.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l ht => (IATdec.count_eq l (Or.inl ht) z).le)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_le (fun _ => rfl) (fun l o ht => (IATdec.pblk_eq l (Or.inl ht) o).le) h false
        hc.amb).trans hc.blk
  | iatc S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATchn.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l ht => (IATchn.count_eq l (Or.inl ht) z).le)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_le (fun _ => rfl) (fun l o ht => (IATchn.pblk_eq l (Or.inl ht) o).le) h false
        hc.amb).trans hc.blk
  | reidx S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (Reindex.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l ht => (Reindex.count_eq l (Or.inl ht) z).le)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_le (fun _ => rfl) (fun l o ht => (Reindex.pblk_eq l (Or.inl ht) o).le) h false
        hc.amb).trans hc.blk
  | iatcf S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (IATchn.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l ht => (IATchn.count_eq l (Or.inl ht) z).le)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_le (fun _ => rfl) (fun l o ht => (IATchn.pblk_eq l (Or.inl ht) o).le) h false
        hc.amb).trans hc.blk
  | reidxf S ag T T' hT hT' h ε G q hq =>
    have hamb' : T'.ambLe1 = true :=
      Ctx.ambLe1_fwd (fun l h => (Reindex.ambLe1_iff l).trans h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l ht => (Reindex.count_eq l (Or.inl ht) z).le)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_le (fun _ => rfl) (fun l o ht => (Reindex.pblk_eq l (Or.inl ht) o).le) h false
        hc.amb).trans hc.blk
  | ist S ag T T' hT hT' h hcl ε G q hq =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => IST.ambLe1_fwd l h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l _ => IST.count_le l z) h hc.amb).trans
        (hc.ci z hz hl)
    · exact (Ctx.pblkA_le (fun _ => rfl) (fun l o _ => (IST.pblk_eq l o).le) h false hc.amb).trans
        hc.blk
  | istf S ag T T' hT hT' h hcl ε G q hq =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => IST.ambLe1_fwd l h) h hc.amb
    refine ⟨hT', hamb', fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_le z z (fun y h => h) (fun l _ => IST.count_le l z) h hc.amb).trans
        (hc.ci z hz hl)
    · exact (Ctx.pblkA_le (fun _ => rfl) (fun l o _ => (IST.pblk_eq l o).le) h false hc.amb).trans
        hc.blk
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨h.wf_fwd hf hT, (TIso.ambLe1_eq h).trans hc.amb, CIm.tiso_fwd hf hag h hc.ci,
      (TIso.pblk_eq hag h false).symm ▸ hc.blk⟩

theorem EqStep.invP_bwd {c c' : Config K} (h : EqStep c c') {n : ℕ} (hc : InvP c' n) : InvP c n := by
  cases h with
  | own S ag ag' T ε G G' hm p b =>
    have hm' : ∀ y, ag' y ∈ G' ↔ ag y ∈ G := fun y => (hm y).symm
    exact ⟨hc.wf, hc.amb, CIm.congr hm' hc.ci, (pblk_congr hm' T false).symm ▸ hc.blk⟩
  | igc S ag T hT ε G i i' hi hi' p b =>
    have hm : ∀ y, (fun y => if ag y = i' then i else ag y) y ∈ G ↔ ag y ∈ G := fun y => by
      by_cases h : ag y = i' <;> simp [h, hi, hi']
    exact ⟨hc.wf, hc.amb, CIm.congr hm hc.ci, (pblk_congr hm T false).symm ▸ hc.blk⟩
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
    · exact (Ctx.pblkA_ge (fun _ => rfl) (fun l o _ => (IND.pblk_eq l hag o).ge) h false hc.amb).trans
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
    · exact (Ctx.pblkA_ge (fun _ => rfl) (fun l o _ => (IND.pblk_eq l hag o).ge) h false hc.amb).trans
        hc.blk
  | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATdec.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l ht => (IATdec.count_eq l (Or.inr ht) z).ge)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_ge (fun _ => rfl) (fun l o ht => (IATdec.pblk_eq l (Or.inr ht) o).ge) h false
        hc.amb).trans hc.blk
  | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATdec.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l ht => (IATdec.count_eq l (Or.inr ht) z).ge)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_ge (fun _ => rfl) (fun l o ht => (IATdec.pblk_eq l (Or.inr ht) o).ge) h false
        hc.amb).trans hc.blk
  | iatc S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATchn.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l ht => (IATchn.count_eq l (Or.inr ht) z).ge)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_ge (fun _ => rfl) (fun l o ht => (IATchn.pblk_eq l (Or.inr ht) o).ge) h false
        hc.amb).trans hc.blk
  | reidx S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (Reindex.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l ht => (Reindex.count_eq l (Or.inr ht) z).ge)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_ge (fun _ => rfl) (fun l o ht => (Reindex.pblk_eq l (Or.inr ht) o).ge) h false
        hc.amb).trans hc.blk
  | iatcf S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (IATchn.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l ht => (IATchn.count_eq l (Or.inr ht) z).ge)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_ge (fun _ => rfl) (fun l o ht => (IATchn.pblk_eq l (Or.inr ht) o).ge) h false
        hc.amb).trans hc.blk
  | reidxf S ag T T' hT hT' h ε G q hq =>
    have hamb : T.ambLe1 = true :=
      Ctx.ambLe1_bwd (fun l h => (Reindex.ambLe1_iff l).symm.trans h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l ht => (Reindex.count_eq l (Or.inr ht) z).ge)
        h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_ge (fun _ => rfl) (fun l o ht => (Reindex.pblk_eq l (Or.inr ht) o).ge) h false
        hc.amb).trans hc.blk
  | ist S ag T T' hT hT' h hcl ε G q hq =>
    have hamb : T.ambLe1 = true := Ctx.ambLe1_bwd (fun l h => IST.ambLe1_bwd l h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l _ => IST.count_ge l hl) h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_ge (fun _ => rfl) (fun l o _ => (IST.pblk_eq l o).ge) h false hc.amb).trans
        hc.blk
  | istf S ag T T' hT hT' h hcl ε G q hq =>
    have hamb : T.ambLe1 = true := Ctx.ambLe1_bwd (fun l h => IST.ambLe1_bwd l h) h hc.amb
    refine ⟨hT, hamb, fun z hz hl => ?_, ?_⟩
    · exact (Ctx.count_ge z z rfl (fun l _ => IST.count_ge l hl) h hc.amb).trans (hc.ci z hz hl)
    · exact (Ctx.pblkA_ge (fun _ => rfl) (fun l o _ => (IST.pblk_eq l o).ge) h false hc.amb).trans
        hc.blk
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
    exact ⟨hT, (TIso.ambLe1_eq h).symm.trans hc.amb, CIm.tiso_bwd hf hag h hc.ci,
      (TIso.pblk_eq hag h false) ▸ hc.blk⟩

theorem OrbitStep.invP {c c' : Config K} (h : OrbitStep c c') {n : ℕ} (hc : InvP c n) : InvP c' n := by
  cases h with
  | eq h => exact EqStep.invP_fwd h hc
  | eq' h => exact EqStep.invP_bwd h hc
  | sub S ag T hT ε G H hH p b =>
    exact ⟨hc.wf, hc.amb, fun y hy hl => hc.ci y (hH hy) hl,
      (pblk_mono hH T false).trans hc.blk⟩
  | pam S ι ag y T T' hT hT' h ε G q hl hq hy c1 r hr =>
    have hamb' : T'.ambLe1 = true := Ctx.ambLe1_fwd (fun l h => CAM.ambLe1_fwd l h) h hc.amb
    have hloc : ∀ l ∈ h.locals, CAM.label l.2.2 = y := fun l hl' => by
      have := List.mem_map_of_mem (f := fun l => CAM.label l.2.2) hl'
      rw [hl, List.mem_singleton] at this; exact this
    have hlen : h.locals.length = 1 := by
      have := congrArg List.length hl; simpa using this
    refine ⟨hT', hamb', ?_, (Ctx.pblk_le_cam h hloc false).trans hc.blk⟩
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
    refine ⟨hT', hamb', ?_, (Ctx.pblk_le_cam h hloc false).trans hc.blk⟩
    rintro (_ | x) hx hl'
    · exact (Ctx.count_out_le none (fun y => by simp [Sig.addLabelHom])
        (fun l => CAM.count_none_le l) h).trans hlen.le
    · exact (Ctx.count_le x (some x) (fun y h => Option.some.inj h)
        (fun l _ => CAM.count_some_le l x) h hc.amb).trans (hc.ci x hx hl')

theorem Deriv.invP {c c' : Config K} (h : Deriv c c') {n : ℕ} (hc : InvP c n) : InvP c' n := by
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact OrbitStep.invP hs ih

end cls

/-- **the positive-block bound for variant 10** -/
theorem odrsuw_h_Rb_le_pblk {I : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (hT : T.WF) (hamb : T.ambLe1 = true)
    (hci : CIm ag G T) (p : Path T) :
    (odrsuw_h K).Rb S ag T ε G p ≤ T.pblk ag G false := by
  show (Config.mk S ag T ε G p false).val (odrsuw_h K) ≤ _
  rw [odrsuw_h_val]
  obtain ⟨c', hd, hx⟩ := (orbitMax_spec hasMax (Config.mk S ag T ε G p false)).1
  rw [hx]
  have hi := Deriv.invP hd (n := T.pblk ag G false) ⟨hT, hamb, hci, le_rfl⟩
  have hf' : c'.fwd = false := Deriv.fwd_eq hd
  rcases c' with ⟨S', ag', T', ε', G', p', b'⟩
  subst hf'
  exact (Rb_odrsuw_le_pblk ag' G' ε' hi.wf hi.ci p').trans (by exact_mod_cast hi.blk)

/-! ### Multiple aberrations at `p = 1` -/

namespace MultipleC
open Examples.Multiple

theorem wf1 : (T 1).WF := by decide +kernel
theorem amb : (T 1).ambLe1 = true := by decide +kernel
theorem ci : CIm ag G (T 1) := fun y _ _ => by fin_cases y <;> decide +kernel
theorem pblk1 : (T 1).pblk ag G false = 1 := by decide +kernel

/-- the owner of the first node alone, reached by a renaming and a subgroup step -/
def ag2 : Sg.Y → Fin 2 := id

theorem deriv1 : Deriv (Config.mk Sg ag (T 1) ε G (v6 1) false)
    (Config.mk Sg ag2 (T 1) ε {0} (v6 1) false) := by
  refine Relation.ReflTransGen.tail (Relation.ReflTransGen.single (OrbitStep.eq
    (EqStep.own Sg ag ag2 (T 1) ε G {0, 1} (fun y => by fin_cases y <;> decide) (v6 1) false))) ?_
  exact OrbitStep.sub Sg ag2 (T 1) wf1 ε {0, 1} {0} (by decide) (v6 1) false

theorem Rb_odrsuw_ag2 : Rb_odrsuw ownerInfo ag2 {0} ε (T 1) (v6 1) = 1 := by decide +kernel
theorem Rb_odrspuw_ag2 : Rb_odrspuw ownerInfo ag2 {0} ε (T 1) (v6 1) = 1 := by decide +kernel

theorem odrsuw_h_v5 : (odrsuw_h ℚ).Rb Sg ag (T 1) ε G (v5 1) ≤ 1 := by
  have := odrsuw_h_Rb_le_pblk Sg ag (T 1) ε G wf1 amb ci (v5 1)
  rw [pblk1] at this; exact_mod_cast this

theorem odrsuw_h_v6 : 1 ≤ (odrsuw_h ℚ).Rb Sg ag (T 1) ε G (v6 1) := by
  exact (le_of_eq Rb_odrsuw_ag2.symm).trans (le_odrsuw_h_of_deriv deriv1)

theorem odrspuw_h_v5 : (odrspuw_h ℚ).Rb Sg ag (T 1) ε G (v5 1) ≤ 1 :=
  (odrspuw_h_le_odrsuw_h (Config.mk Sg ag (T 1) ε G (v5 1) false) wf1).trans odrsuw_h_v5

theorem odrspuw_h_v6 : 1 ≤ (odrspuw_h ℚ).Rb Sg ag (T 1) ε G (v6 1) := by
  exact (le_of_eq Rb_odrspuw_ag2.symm).trans (le_odrspuw_h_of_deriv deriv1)

end MultipleC

/-! ### The example over every ordered field -/

section castP
variable {S : Sig} {O : Type} {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)

theorem posCount_isMap {ι : Ix} {p : ι.T → ℚ} {p' : ι.T → K} (hp : ∀ i, p' i = (p i : K)) :
    posCount ι p' = posCount ι p := by
  unfold posCount
  congr 1
  exact List.filter_congr fun i _ => by rw [hp i]; exact decide_eq_decide.2 Rat.cast_pos

/-- the positive blocks depend only on the shape and on which probabilities are positive -/
theorem pblk_isMap : ∀ {t : GTree S O ℚ} {t' : GTree S O K} (h : t.SameShape t'),
    h.IsMap (Rat.castHom K) → ∀ o, t'.pblk ag G o = t.pblk ag G o
  | _, _, .outcome _, _, _ => rfl
  | _, _, @GTree.SameShape.decision _ _ _ _ y _ _ h, hm, o => by
      show (if gnode ag G y && !o then 1 else 0) +
          natMax ((S.act y).elems.map fun a => GTree.pblk ag G _ (o || gnode ag G y)) =
        (if gnode ag G y && !o then 1 else 0) +
          natMax ((S.act y).elems.map fun a => GTree.pblk ag G _ (o || gnode ag G y))
      congr 2
      exact List.map_congr_left fun a _ => pblk_isMap (h a) (hm a) _
  | _, _, @GTree.SameShape.ambiguity _ _ _ _ ι _ _ h, hm, o => by
      show natMax (ι.elems.map fun i => GTree.pblk ag G _ o) =
        natMax (ι.elems.map fun i => GTree.pblk ag G _ o)
      congr 1
      exact List.map_congr_left fun i _ => pblk_isMap (h i) (hm i) _
  | _, _, @GTree.SameShape.chance _ _ _ _ ι p p' _ _ h, hm, o => by
      show natMax (ι.elems.map fun i => GTree.pblk ag G _ (if 2 ≤ posCount ι p' then false else o)) =
        natMax (ι.elems.map fun i => GTree.pblk ag G _ (if 2 ≤ posCount ι p then false else o))
      rw [posCount_isMap hm.1]
      congr 1
      exact List.map_congr_left fun i _ => pblk_isMap (h i) (hm.2 i) _

end castP

namespace MultipleC
open Examples.Multiple

theorem shape1_isMap : (Examples.Multiple.shape (1 : ℚ) (1 : K)).IsMap (Rat.castHom K) :=
  Examples.Multiple.shape_isMap _ (map_one _).symm

theorem wf1K : (TK (1 : K)).WF := shape1_isMap.wf _ castQ_strictMono wf1

theorem ambK : (TK (1 : K)).ambLe1 = true := rfl

theorem ciK : CIm ag G (TK (1 : K)) := fun y _ _ => by fin_cases y <;> rfl

theorem pblk1K : (TK (1 : K)).pblk ag G false = 1 :=
  (pblk_isMap ag G _ shape1_isMap false).trans pblk1

theorem deriv1K : Deriv (Config.mk Sg ag (TK (1 : K)) ε G (v6K 1) false)
    (Config.mk Sg ag2 (TK (1 : K)) ε {0} (v6K 1) false) := by
  refine Relation.ReflTransGen.tail (Relation.ReflTransGen.single (OrbitStep.eq
    (EqStep.own Sg ag ag2 (TK (1 : K)) ε G {0, 1} (fun y => by fin_cases y <;> decide) (v6K 1)
      false))) ?_
  exact OrbitStep.sub Sg ag2 (TK (1 : K)) wf1K ε {0, 1} {0} (by decide) (v6K 1) false

theorem Rb_odrsuw_ag2K : (odrsuw (ownerInfos K)).Rb Sg ag2 (TK (1 : K)) ε {0} (v6K 1) = 1 := by
  have e := (odrsuw_isCast (Rat.castHom K) castQ_strictMono Sg ag2 _ _ _ shape1_isMap ε {0} (v6 1)).1
  exact e.trans ((congrArg _ Rb_odrsuw_ag2).trans (map_one _))

theorem Rb_odrspuw_ag2K : (odrspuw (ownerInfos K)).Rb Sg ag2 (TK (1 : K)) ε {0} (v6K 1) = 1 := by
  have e := (odrspuw_isCast (Rat.castHom K) castQ_strictMono Sg ag2 _ _ _ shape1_isMap ε {0} (v6 1)).1
  exact e.trans ((congrArg _ Rb_odrspuw_ag2).trans (map_one _))

theorem odrsuw_h_v5K : (odrsuw_h K).Rb Sg ag (TK (1 : K)) ε G (v5K 1) ≤ 1 := by
  have := odrsuw_h_Rb_le_pblk Sg ag (TK (1 : K)) ε G wf1K ambK ciK (v5K 1)
  rw [pblk1K] at this; exact_mod_cast this

theorem odrsuw_h_v6K : 1 ≤ (odrsuw_h K).Rb Sg ag (TK (1 : K)) ε G (v6K 1) :=
  (le_of_eq Rb_odrsuw_ag2K.symm).trans (le_odrsuw_h_of_deriv deriv1K)

theorem odrspuw_h_v5K : (odrspuw_h K).Rb Sg ag (TK (1 : K)) ε G (v5K 1) ≤ 1 :=
  (odrspuw_h_le_odrsuw_h (Config.mk Sg ag (TK (1 : K)) ε G (v5K 1) false) wf1K).trans odrsuw_h_v5K

theorem odrspuw_h_v6K : 1 ≤ (odrspuw_h K).Rb Sg ag (TK (1 : K)) ε G (v6K 1) :=
  (le_of_eq Rb_odrspuw_ag2K.symm).trans (le_odrspuw_h_of_deriv deriv1K)

end MultipleC

/-- **variant 10 fails (MAR)**: at `p = 1` the second omission gets at most `1` (one block), the
first at least `1`; over every ordered field -/
theorem odrsuw_h_not_MAR : ¬ (odrsuw_h K).MAR := fun h =>
  absurd (h 1 one_pos le_rfl) (not_lt.2 (MultipleC.odrsuw_h_v5K.trans MultipleC.odrsuw_h_v6K))

theorem odrspuw_h_not_MAR : ¬ (odrspuw_h K).MAR := fun h =>
  absurd (h 1 one_pos le_rfl) (not_lt.2 (MultipleC.odrspuw_h_v5K.trans MultipleC.odrspuw_h_v6K))

end OrbitA

end Responsibility

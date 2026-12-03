import Responsibility.Results.Cap

/-!
# (IZP′) fails for PLW.t and for the three capped closures

The witness of `eodpsuw_t_not_IZP'` (`Results/WeightedInvIZP.lean`, namespace `Examples.IZPpair`):
two probability-`0` branches, each holding a node of the fresh label `3` of `i`, below the two
complete-information nodes `i0`, `i1` of `i` in different branches of a chance node, join the
atoms of `i0` and `i1`; removing both branches splits the atom, and the atom closure gains the
union `{j's label, i0}`.  Here `i0`'s bad action leads to a fair coin (bad or safe) instead of
a sure bad outcome, so that both values lie below `1` and the failure survives the cap:
at "`y`, `i0`: `y`, bad" the atom closure has at most `5/8` before the removal (the unions
`∅`, `{j}`, `{i0, i1, 3}`, `{j, i0, i1, 3}` get `0`, `5/8`, `1/2`, `1/2`) and at least `3/4`
after it (`{j, i0}`).

The nodes of label `3` lie behind a probability-`0` step, so no scenario reaches them and
their cells are empty; every other label occurs once.  So every cell has at most one member
and the memberships are crisp: eodpsuw = odrsuw (`eodpsuw_eq_odrsuw_of_noStraddle`) and PLW = eodpsuw
(`Rb_eodksuw_eq_of_crisp`) for every fictitious group, before and after the removal, and all values
are variant 6's (kernel computations, small).  Results: `eodksuw_t_not_IZP'` and so `eodksuw_t_not_IZP` (PLW.t; the
prototype's p✓ came from removing one branch at a time), `eodksuw_tv_not_IZP`, `odrsuw_tv_not_IZP'`,
`eodpsuw_tv_not_IZP'`, `eodksuw_tv_not_IZP'`, and again `odrsuw_t`, `eodpsuw_t` on this tree
(`odrsuw_t_not_IZP'_coin`, `eodpsuw_t_not_IZP'_coin`).
-/

namespace Responsibility

namespace Examples.IZPcoin

/-- labels: `0` of `j`, `1` (`i0`), `2` (`i1`), `3` (the fresh label) of `i`; two actions each -/
abbrev Sg : Sig := { Y := Fin 4, ys := [0, 1, 2, 3], mem_ys := by decide, act := fun _ => .fin 1 }

/-- agent `1` is `j`, agent `0` is `i` -/
def ag : Sg.Y → Fin 2 := ![1, 0, 0, 0]

def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- the sure-thing chance node with a probability-`0` branch (the fresh label `3`) -/
def pz : (Ix.opt (Ix.fin 0)).T → ℚ := fun j => j.elim 0 fun _ => 1
def cz (b : Bool) : (Ix.opt (Ix.fin 0)).T → GTree Sg Bool ℚ :=
  fun j => j.elim (.decision 3 ![.outcome true, .outcome true]) fun _ => .outcome b
def Z (b : Bool) : GTree Sg Bool ℚ := .chance (.opt (.fin 0)) pz (cz b)
def Z' (b : Bool) : GTree Sg Bool ℚ := .chance (.fin 0) (fun i => pz (some i)) (fun i => cz b (some i))

/-- the fair coin after `i0`'s bad action -/
def K : GTree Sg Bool ℚ := .chance (.fin 1) ![1 / 2, 1 / 2] ![.outcome true, .outcome false]

def T : GTree Sg Bool ℚ :=
  .decision 0 ![.outcome false, .chance (.fin 1) ![3 / 4, 1 / 4]
    ![.decision 1 ![Z false, K], .decision 2 ![.outcome false, Z true]]]

def T' : GTree Sg Bool ℚ :=
  .decision 0 ![.outcome false, .chance (.fin 1) ![3 / 4, 1 / 4]
    ![.decision 1 ![Z' false, K], .decision 2 ![.outcome false, Z' true]]]

/-- the two removals -/
def h : Ctx (SigHom.id Sg) Responsibility.IZP T T' :=
  Ctx.decision (S := Sg) (S' := Sg) (O := Bool) (φ := SigHom.id Sg) (L := Responsibility.IZP)
    (0 : Fin 4) fun a => match a with
    | 0 => Ctx.outcome false
    | 1 => Ctx.chance (.fin 1) ![3 / 4, 1 / 4] fun k => match k with
      | 0 => Ctx.decision (S := Sg) (S' := Sg) (O := Bool) (φ := SigHom.id Sg)
          (L := Responsibility.IZP) (1 : Fin 4) fun b => match b with
        | 0 => Ctx.here (IZP.zero (.fin 0) pz (cz false) rfl)
        | 1 => Ctx.refl Responsibility.IZP K
      | 1 => Ctx.decision (S := Sg) (S' := Sg) (O := Bool) (φ := SigHom.id Sg)
          (L := Responsibility.IZP) (2 : Fin 4) fun b => match b with
        | 0 => Ctx.outcome false
        | 1 => Ctx.here (IZP.zero (.fin 0) pz (cz true) rfl)

theorem wfT : T.WF := by decide +kernel
theorem wfT' : T'.WF := by decide +kernel

/-- "`y`, `i0`: `y`, bad" -/
def o : Path T' := .cons (.dec 1) (.cons (.chn 0) (.cons (.dec 1) (.cons (.chn 0) .here)))

/-- the same outcome in the old tree -/
def ob : Path T := .cons (.dec 1) (.cons (.chn 0) (.cons (.dec 1) (.cons (.chn 0) .here)))

theorem back_o : h.back IZP.bk o = ob := rfl

theorem locals_h : h.locals = [⟨_, _, IZP.zero (.fin 0) pz (cz false) rfl⟩,
    ⟨_, _, IZP.zero (.fin 0) pz (cz true) rfl⟩] := rfl

/-- the removed branches hold only the fresh label, which does not occur in the new tree -/
theorem cond : ∀ l ∈ h.locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 → T'.countLabel y = 0 := by
  intro l hl y hy
  rw [locals_h] at hl
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
  have hy3 : y = 3 := by
    rcases hl with rfl | rfl <;> (revert hy; fin_cases y <;> decide)
  subst hy3
  decide +kernel

/-! ### Every cell has at most one member -/

theorem count_T : ∀ y : Sg.Y, y ≠ 3 → T.countLabel y ≤ 1 := by decide
theorem count_T' : ∀ y : Sg.Y, T'.countLabel y ≤ 1 := by decide

/-- the nodes of the fresh label have probability `0` -/
theorem prob_3 : ∀ q ∈ positionsWithLabel (3 : Sg.Y) T, q.prob = 0 := by decide +kernel

/-- the cells of `T` contain at most the position itself -/
theorem cell_T {I : Type} [DecidableEq I] (ag' : Sg.Y → I) (G : Group I) (τ hh : Profile Sg)
    (r : Res T) (p : Path T) : ∀ q ∈ cellE ownerInfo ag' G T τ hh r p, q = p := by
  intro q hq
  obtain ⟨hc, hr⟩ := (mem_cellE ownerInfo ag' G).1 hq
  rcases hl : p.subtree.label? with _ | y
  · simpa [ownerInfo, hl] using hc
  · by_cases y3 : y = 3
    · subst y3
      have hq3 := (ownerInfo_mem_cls ag' G hl q).1 hc
      have h0 := prob_3 q ((mem_positionsWithLabel _ q).2 hq3)
      have := Path.prob_pos_of_reachP _ r q hr
      rw [h0] at this
      exact absurd this (lt_irrefl 0)
    · exact ownerInfo_cls_single ag' G hl (count_T y y3) q hc

theorem e_T (M : Finset Sg.Y) (p : Path T) :
    (eodpsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} p =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} p :=
  (eodpsuw_eq_odrsuw_of_noStraddle Sg (agFict ag M) T wfT ε {none} (fun τ hh r p q hq q' hq' =>
    (cell_T _ _ τ hh r p q hq).trans (cell_T _ _ τ hh r p q' hq').symm) p).1

theorem w_T (M : Finset Sg.Y) (p : Path T) :
    (eodksuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} p =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} p := by
  refine Eq.trans ?_ (e_T M p)
  exact Rb_eodksuw_eq_of_crisp ownerInfo (agFict ag M) {none} ε (fun q _ =>
    crispAt_of_single ownerInfo (agFict ag M) {none} q.prob
      (fun τ hh r x hx x' hx' => (cell_T _ _ τ hh r q x hx).trans (cell_T _ _ τ hh r q x' hx').symm)
      (fun τ hh r x hx => by rw [cell_T _ _ τ hh r q x hx])) p

theorem e_T' (M : Finset Sg.Y) (p : Path T') :
    (eodpsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T' ε {none} p =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T' ε {none} p :=
  (eodpsuw_eq_odrsuw_of_ci Sg (agFict ag M) T' wfT' ε {none} (fun y _ => count_T' y) p).1

theorem w_T' (M : Finset Sg.Y) (p : Path T') :
    (eodksuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T' ε {none} p =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T' ε {none} p :=
  (eodksuw_eq_eodpsuw_of_ci Sg (agFict ag M) T' ε {none} (fun y _ => count_T' y) p).trans (e_T' M p)

/-! ### The values (variant 6, one union of atoms at a time) -/

theorem atomSets_T : atomSets ag T Finset.univ = {∅, {0}, {1, 2, 3}, {0, 1, 2, 3}} := by
  decide +kernel

theorem mem_after : ({0, 1} : Finset Sg.Y) ∈ atomSets ag T' Finset.univ := by decide +kernel

theorem a_after : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1}) T' ε {none} o = 3 / 4 := by
  decide +kernel
theorem a_b0 : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag ∅) T ε {none} ob = 0 := by decide +kernel
theorem a_b1 : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0}) T ε {none} ob = 5 / 8 := by decide +kernel
theorem a_b2 : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {1, 2, 3}) T ε {none} ob = 1 / 2 := by
  decide +kernel
theorem a_b3 : (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1, 2, 3}) T ε {none} ob = 1 / 2 := by
  decide +kernel

theorem closure_before (R : RF ℚ)
    (hR : ∀ M : Finset Sg.Y, R.Rb Sg (agFict ag M) T ε {none} ob =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} ob) :
    R.atomClosure.Rb Sg ag T ε Finset.univ ob ≤ 5 / 8 := by
  refine R.atomClosure_Rb_le ag T ε fun M hM => ?_
  rw [atomSets_T] at hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rw [hR M]
  rcases hM with rfl | rfl | rfl | rfl
  · rw [a_b0]; norm_num
  · rw [a_b1]
  · rw [a_b2]; norm_num
  · rw [a_b3]; norm_num

theorem closure_after (R : RF ℚ)
    (hR : R.Rb Sg (agFict ag {0, 1}) T' ε {none} o =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1}) T' ε {none} o) :
    3 / 4 ≤ R.atomClosure.Rb Sg ag T' ε Finset.univ o := by
  rw [← a_after, ← hR]
  exact R.le_atomClosure_Rb ag T' ε mem_after o

/-- the cap of such an atom closure violates (IZP′) -/
theorem not_IZP'_cap (R : RF ℚ)
    (h1 : ∀ M : Finset Sg.Y, R.Rb Sg (agFict ag M) T ε {none} ob =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} ob)
    (h2 : R.Rb Sg (agFict ag {0, 1}) T' ε {none} o =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1}) T' ε {none} o) :
    ¬ R.atomClosure.cap.IZP' := by
  intro hR
  have e : min (R.atomClosure.Rb Sg ag T' ε Finset.univ o) 1 =
      min (R.atomClosure.Rb Sg ag T ε Finset.univ (h.back IZP.bk o)) 1 :=
    (hR Sg ag wfT wfT' h ε Finset.univ cond o).1 rfl
  rw [back_o] at e
  have h3 : (3 / 4 : ℚ) ≤ min (R.atomClosure.Rb Sg ag T' ε Finset.univ o) 1 :=
    le_min (closure_after R h2) (by norm_num)
  have h4 : min (R.atomClosure.Rb Sg ag T ε Finset.univ ob) 1 ≤ 5 / 8 :=
    (min_le_left _ _).trans (closure_before R h1)
  rw [e] at h3
  have := h3.trans h4
  norm_num at this

/-- and so does the atom closure itself -/
theorem not_IZP' (R : RF ℚ)
    (h1 : ∀ M : Finset Sg.Y, R.Rb Sg (agFict ag M) T ε {none} ob =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag M) T ε {none} ob)
    (h2 : R.Rb Sg (agFict ag {0, 1}) T' ε {none} o =
      (odrsuw (ownerInfos ℚ)).Rb Sg (agFict ag {0, 1}) T' ε {none} o) :
    ¬ R.atomClosure.IZP' := by
  intro hR
  have e := (hR Sg ag wfT wfT' h ε Finset.univ cond o).1 rfl
  rw [back_o] at e
  have := (closure_after R h2).trans (e.le.trans (closure_before R h1))
  norm_num at this

end Examples.IZPcoin

open Examples.IZPcoin in
/-- **PLW.t violates (IZP′)** (two probability-`0` branches removed at once) -/
theorem eodksuw_t_not_IZP' : ¬ (eodksuw_t ℚ).IZP' := not_IZP' _ (fun M => w_T M ob) (w_T' _ o)

open Examples.IZPcoin in
theorem odrsuw_t_not_IZP'_coin : ¬ (odrsuw_t ℚ).IZP' := not_IZP' _ (fun _ => rfl) rfl

open Examples.IZPcoin in
theorem eodpsuw_t_not_IZP'_coin : ¬ (eodpsuw_t ℚ).IZP' := not_IZP' _ (fun M => e_T M ob) (e_T' _ o)

open Examples.IZPcoin in
/-- **odrsuw.tv violates (IZP′)** -/
theorem odrsuw_tv_not_IZP' : ¬ (odrsuw_tv ℚ).IZP' := not_IZP'_cap _ (fun _ => rfl) rfl

open Examples.IZPcoin in
/-- **eodpsuw.tv violates (IZP′)** -/
theorem eodpsuw_tv_not_IZP' : ¬ (eodpsuw_tv ℚ).IZP' := not_IZP'_cap _ (fun M => e_T M ob) (e_T' _ o)

open Examples.IZPcoin in
/-- **PLW.tv violates (IZP′)** -/
theorem eodksuw_tv_not_IZP' : ¬ (eodksuw_tv ℚ).IZP' := not_IZP'_cap _ (fun M => w_T M ob) (w_T' _ o)

/-- **PLW.t violates (IZP)** -/
theorem eodksuw_t_not_IZP : ¬ (eodksuw_t ℚ).IZP := fun h => eodksuw_t_not_IZP' ((eodksuw_t ℚ).IZP'_of_IZP h)

/-- **PLW.tv violates (IZP)** -/
theorem eodksuw_tv_not_IZP : ¬ (eodksuw_tv ℚ).IZP := fun h => eodksuw_tv_not_IZP' ((eodksuw_tv ℚ).IZP'_of_IZP h)

end Responsibility

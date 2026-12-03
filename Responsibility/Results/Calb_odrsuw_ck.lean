import Responsibility.Results.Mar_odrsuw_ck

/-!
# (CALb⁰) for odrsuw.ck (7mn)

In the lottery tree of (CALb⁰) only the group's label `y` occurs.  Every fictitious group of
the atom maximum either owns `y` (and then has odrsuw.c's value for the group, `odrsuw_c_occOnly`)
or owns no occurring label (value `0`).  Choosing the least risky lottery gives every outcome
the value `0` (odrsuw's (CALb⁰)), so nothing is unavoidable and the correction removes nothing:
odrsuw.ck has odrsuw's (CALb⁰) values (`odrsuw_ck_CALb0`).
-/

namespace Responsibility

theorem odrsuw_ck_CALb0 : (odrsuw_ck (K := ℚ)).CALb0 := by
  intro I O _ S ag y child ε _ G hT hlot hy a q hq
  have h6 : (odrsuw (ownerInfos ℚ)).CALb0 := RF.CALb_CALb0 _ odrsuw_CALb
  -- odrsuw's unavoidable responsibility vanishes
  have hne : (S.act y).elems ≠ [] := List.ne_nil_of_mem (Ix.mem_elems _ (S.act y).default)
  obtain ⟨b, -, hb⟩ := exists_lmin_eq (fun b => lotP ε (child b)) hne
  have hu : (odrsuw (ownerInfos ℚ)).unavoidable ag (.decision y child) ε G = 0 := by
    refine ((odrsuw (ownerInfos ℚ)).unavoidable_eq_zero_iff _ _ _ _
      fun x => (odrsuw_tame _).Rb_nonneg _ _ _ _ _ x).2
        ⟨fun z => if h : z = y then h ▸ b else (S.act z).default, fun x hx hf => ?_⟩
    cases x with
    | here => simp [GTree.isOutcome] at hx
    | cons s x' =>
      cases s with
      | dec c =>
        have hf' : ((!decide (ag y ∈ G) || decide (c = (fun z => if h : z = y then h ▸ b
            else (S.act z).default : Profile S) y)) && x'.follows ag G _) = true := hf
        have hc : c = b := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
            decide_eq_true_eq, dif_pos] at hf'
          rcases hf'.1 with h | h
          · exact absurd hy h
          · exact h
        subst hc
        rw [h6 S ag y child ε G hT hlot hy c x' hx, hb, sub_self]
  -- the value of the correction for the group
  have hn : (odrsuw_c (K := ℚ)).Rb S ag (.decision y child) ε G (.cons (.dec a) q) =
      lotP ε (child a) - lmin (fun b => lotP ε (child b)) (S.act y).elems := by
    rw [RF.nurCorrect_Rb, hu, sub_zero, h6 S ag y child ε G hT hlot hy a q hq]
    exact max_eq_left (sub_nonneg.2 (lmin_le _ (Ix.mem_elems _ a)))
  -- the atom maximum: the fictitious groups owning `y` and those owning no occurring label
  have hocc : ∀ z ∈ (GTree.decision y child).decLabels, z = y := by
    intro z hz
    simp only [GTree.decLabels, List.mem_cons, List.mem_flatMap] at hz
    rcases hz with rfl | ⟨c, -, hc⟩
    · rfl
    · rw [GTree.decLabels_of_isLottery (hlot c)] at hc; simp at hc
  show (odrsuw_c (K := ℚ)).atomMax.Rb _ _ _ _ _ _ = _
  rw [← hn]
  have hyL : y ∈ labelsOf ag G := mem_labelsOf.2 hy
  refine le_antisymm (odrsuw_c.atomMax_Rb_le ag _ ε fun M _ => ?_) ?_
  · by_cases hyM : y ∈ M
    · rw [(odrsuw_c_occOnly S (agFict ag M) ag _ ε {none} G (fun z hz => by
        rw [hocc z hz, agFict_mem_iff]; exact ⟨fun _ => hy, fun _ => hyM⟩) _).1]
    · rw [(odrsuw_c_occOnly S (agFict ag M) ag _ ε {none} ∅ (fun z hz => by
        rw [hocc z hz, agFict_mem_iff]; simp [hyM]) _).1, odrsuw_c_tame.Rb_empty]
      exact odrsuw_c_tame.Rb_nonneg _ _ _ _ _ _
  · rw [← (odrsuw_c_occOnly S (agFict ag (atomOf ag (GTree.decision y child) G y)) ag _ ε {none} G
      (fun z hz => by
        rw [hocc z hz, agFict_mem_iff]; exact ⟨fun _ => hy, fun _ => self_mem_atomOf hyL⟩) _).1]
    exact (odrsuw_c (K := ℚ)).le_atomMax_Rb ag _ ε (mem_atomFam.2 (Or.inr ⟨y, hyL, rfl⟩)) _

end Responsibility

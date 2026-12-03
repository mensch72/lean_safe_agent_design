import Responsibility.Results.Sweep12Cl
import Responsibility.Results.ASM
import Responsibility.Results.JFR
import Responsibility.Results.RecallJFR

/-!
# Sweep, round 3: (ASM) for closures, (OwnOnly) for the label interior and the atom closure,
variants 10 and 10h

* (ASM) passes to the (GSM) closure of a function with (OwnOnly) (`RF.closure_ASM`): after the
  merge of `i'` into `i` the subgroups are those that contain both or neither, and each of their
  values is a value of a subgroup before the merge.  Instances: odrsuw.g, 2^c, 3^c, 4^c, 5^c.
* (OwnOnly) holds for 6^l (`odrsuw_l_OwnOnly`: its value reads only the group's labels) and fails
  for odrsuw.t (`odrsuw_t_not_OwnOnly`: merging the two members in the hand-over tree `GSMlimit.V`
  keeps every membership and lowers the value from `1` to `0`).
* Variant 10 and 10h: the eight orbit axioms of `odrsuw_h_axioms`, `odrspuw_h_axioms` under their
  table names; (JFR) fails for variant 10 (it lies above odrsuw, which has `2` in Rock throwing);
  (NSR) fails for 10h (it has (GSM) and lies above odrspuw, which has `1` for `{i}` in the (GSM)
  counterexample, where the pair has a safe plan).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace RF

theorem closure_ASM (R : RF K) (hO : R.OwnOnly) : R.closure.ASM := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  set agm : S.Y → I := fun y => if ag y = i' then i else ag y
  have key : ∀ H ⊆ G, ∃ H' ⊆ G, ∀ y, agm y ∈ H ↔ ag y ∈ H' := by
    intro H hH
    by_cases hiH : i ∈ H
    · refine ⟨insert i' H, Finset.insert_subset hi' hH, fun y => ?_⟩
      by_cases hy : ag y = i'
      · simp [agm, hy, hiH]
      · simp [agm, hy]
    · refine ⟨H.erase i', (Finset.erase_subset _ _).trans hH, fun y => ?_⟩
      by_cases hy : ag y = i'
      · simp [agm, hy, hiH]
      · simp [agm, hy]
  constructor
  · refine R.closure_Rb_le agm T ε fun H hH => ?_
    obtain ⟨H', hH', e⟩ := key H hH
    rw [(hO S agm ag T ε H H' e p).1]
    exact R.le_closure_Rb ag T ε hH' p
  · refine R.closure_Rf_le agm T ε fun H hH => ?_
    obtain ⟨H', hH', e⟩ := key H hH
    rw [(hO S agm ag T ε H H' e p).2]
    exact R.le_closure_Rf ag T ε hH' p

end RF

theorem odrsuw_g_ASM : (odrsuw_g (ownerInfos K)).ASM := RF.closure_ASM _ odrsuw_ownOnly
theorem quwods_g_ASM : (quwods (ownerInfos K)).closure.ASM := RF.closure_ASM _ quwods_OwnOnly
theorem odquws_g_ASM : (odquws (ownerInfos K)).closure.ASM := RF.closure_ASM _ odquws_OwnOnly
theorem odquwns_g_ASM : (odquwns (ownerInfos K)).closure.ASM := RF.closure_ASM _ odquwns_OwnOnly
theorem odqsuw_g_ASM : (odqsuw (ownerInfos K)).closure.ASM := RF.closure_ASM _ odqsuw_ownOnly

theorem odrsuw_l_OwnOnly : (odrsuw_l (K := K)).OwnOnly := fun S ag ag' T ε _ G G' h p =>
  RF.labelInterior_eq_of_labels _ odrsuw_ownOnly ag ag' T ε
    (Finset.ext fun y => by rw [mem_labelsOf, mem_labelsOf]; exact h y) p

open GSMlimit Examples RF.ShootIAT in
theorem odrsuw_t_not_OwnOnly : ¬ (odrsuw_t ℚ).OwnOnly := by
  intro h
  have e := (h S'' ag'' agM V ε' Finset.univ Finset.univ (fun _ => by simp) o1).1
  rw [odrsuw_t_V_before, odrsuw_t_V_after] at e
  norm_num at e

/-! ### The information-set closure: (JFRpgr), (JFRci), (OPR) -/

namespace RF

theorem labelClosure_JFRpgr (R : RF K) (h : R.JFRpgr) : R.labelClosure.JFRpgr := by
  intro I O _ S ag T hT ε _ G hpgr hc q hq
  refine R.labelClosure_Rb_le ag T ε fun M hM => ?_
  have hm : ∀ y, agFict ag M y ∈ ({none} : Finset (Option I)) → ag y ∈ G := fun y hy =>
    mem_labelsOf.1 (hM ((agFict_mem_iff ag M y).1 hy))
  exact h S (agFict ag M) T hT ε {none} (hpgr.mono hm) (GTree.chanceLate_mono hm hc) q hq

theorem labelClosure_JFRci (R : RF K) (h : R.JFRci) : R.labelClosure.JFRci := by
  intro I O _ S ag T hT ε _ G hci q hq h3
  refine R.labelClosure_Rb_le ag T ε fun M hM => ?_
  have hm : ∀ y, agFict ag M y ∈ ({none} : Finset (Option I)) → ag y ∈ G := fun y hy =>
    mem_labelsOf.1 (hM ((agFict_mem_iff ag M y).1 hy))
  exact h S (agFict ag M) T hT ε {none} (fun y hy => hci y (hm y hy)) q hq fun x hx hg =>
    Path.noChanceAfterG_mono hm x.1 (h3 x hx (GTree.isGdec_mono_mem hm hg))

end RF

theorem odrsuw_i_JFRpgr : (odrsuw_i K).JFRpgr := RF.labelClosure_JFRpgr _ odrsuw_JFRpgr
theorem odrsuw_i_JFRci : (odrsuw_i K).JFRci := RF.labelClosure_JFRci _ odrsuw_JFRci
theorem odrsuw_i_OPR : (odrsuw_i K).OPR := ((odrsuw (ownerInfos K)).labelClosure_OPR_iff odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_OPR

/-! ### Variants 10 and 10h -/

theorem odrspuw_h_OwnOnly : (odrspuw_h K).OwnOnly := odrspuw_h_axioms.1
theorem odrspuw_h_GSM : (odrspuw_h K).GSM := odrspuw_h_axioms.2.1
theorem odrspuw_h_IGC : (odrspuw_h K).IGC := odrspuw_h_axioms.2.2.1
theorem odrspuw_h_IND : (odrspuw_h K).IND := odrspuw_h_axioms.2.2.2.1
theorem odrspuw_h_IAT : (odrspuw_h K).IAT := odrspuw_h_axioms.2.2.2.2.1
theorem odrspuw_h_IST : (odrspuw_h K).IST := odrspuw_h_axioms.2.2.2.2.2.1
theorem odrspuw_h_PAM : (odrspuw_h K).PAM := odrspuw_h_axioms.2.2.2.2.2.2.1
theorem odrspuw_h_CAM : (odrspuw_h K).CAM := odrspuw_h_axioms.2.2.2.2.2.2.2

open Examples in
/-- variant 10 lies above odrsuw, which gives the pair `2` in Rock throwing -/
theorem odrsuw_h_not_JFR : ¬ (odrsuw_h ℚ).JFR := by
  unfold RF.JFR
  intro h
  have h6 : (odrsuw (ownerInfos ℚ)).Rb Throw.Sg Throw.ag Throw.T Throw.ε Throw.Gij Throw.v6 = 2 := by
    decide +kernel
  have := odrsuw_below_odrsuw_h (Config.mk Throw.Sg Throw.ag Throw.T Throw.ε Throw.Gij Throw.v6 false)
  change (odrsuw (ownerInfos ℚ)).Rb _ _ _ _ _ _ ≤ (odrsuw_h ℚ).Rb _ _ _ _ _ _ at this
  rw [h6, h] at this
  norm_num at this

open Examples.GSMfail in
/-- variant 10h has (GSM) and lies above odrspuw; in the (GSM) counterexample `{i}` has `1`
under odrspuw, so the pair has at least `1` at an outcome of its safe plan -/
theorem odrspuw_h_not_NSR : ¬ (odrspuw_h ℚ).NSR := by
  intro h
  have hz := h Sg ag T wf ε Gij complete σsafe σsafe_safe o1 rfl (by decide +kernel)
  have h6 : (odrspuw (ownerInfos ℚ)).Rb Sg ag T ε Gi o1 = 1 := by decide +kernel
  have h1 := odrspuw_below_odrspuw_h (K := ℚ) (Config.mk Sg ag T ε Gi o1 false)
  change (odrspuw (ownerInfos ℚ)).Rb _ _ _ _ _ _ ≤ (odrspuw_h ℚ).Rb _ _ _ _ _ _ at h1
  have h2 := (odrspuw_h_GSM Sg ag T wf ε Gi Gij Gi_subset o1).1
  rw [h6] at h1
  rw [hz] at h2
  linarith

end Responsibility

import Responsibility.PRIMA.ContribAxioms

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Counterexamples for the axioms on member contributions

The paper's coordination game (`PRIMAex.Coord`, its Fig. 2) refutes (KSym) for `r^like`, (AMC)
for `r^risk` and (FMC) for `r^negl`; `PRIMAex.KnownGamma` refutes (FMC) and (FMC^∼) for `r^like`
with the known guaranteed likelihood.  The trees have no chance nodes; all values are derived
symbolically over every ordered field `K` from the general lemmas of `PRIMA/ContribAxioms.lean`.
-/

namespace Responsibility

namespace PRIMA

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem Step.ne_of_actAt {S : Sig} {O : Type} {t : GTree S O K} {s s' : Step t}
    (h : s.actAt ≠ s'.actAt) : s ≠ s' := fun e => h (e ▸ rfl)

/-! ### The paper's coordination game -/

namespace PRIMAex.Coord

/-- label `0`: agent `i`'s root; label `1`: agent `j`'s information set `{v₂, v₃}`; actions
`0` = left, `1` = right -/
abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

/-- `i = 0`, `j = 1` -/
def ag : Sg.Y → Fin 2 := ![0, 1]

/-- the coordination game (the paper's Fig. 2): the crash (outcomes `2`, `3`) is avoided iff
both move to the same side -/
def T (K : Type) : GTree Sg (Fin 5) K :=
  .decision 0 ![.decision 1 ![.outcome 1, .outcome 2], .decision 1 ![.outcome 3, .outcome 4]]

/-- the crash -/
def ε (o : Fin 5) : Prop := o = 2 ∨ o = 3
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 2 ∨ o = 3))

/-- `j`'s node after `i` moved left -/
def v2 (K : Type) : Path (T K) := .cons (.dec 0) .here
/-- `j`'s node after `i` moved right -/
def v3 (K : Type) : Path (T K) := .cons (.dec 1) .here

def G : Finset (Fin 2) := {1}

variable (K)

theorem wf : (T K).WF := rfl

theorem lab2 : (v2 K).subtree.label? = some 1 := rfl
theorem lab3 : (v3 K).subtree.label? = some 1 := rfl

theorem hG : ag 1 ∈ G := by decide

/-- `j` moves left at `v₂` (harmless) -/
def l2 : Step (v2 K).subtree :=
  (Step.dec 0 : Step (GTree.decision (S := Sg) (O := Fin 5) (K := K) 1 ![.outcome 1, .outcome 2]))
/-- `j` moves right at `v₂` (crash) -/
def r2 : Step (v2 K).subtree :=
  (Step.dec 1 : Step (GTree.decision (S := Sg) (O := Fin 5) (K := K) 1 ![.outcome 1, .outcome 2]))
/-- `j` moves left at `v₃` (crash) -/
def l3 : Step (v3 K).subtree :=
  (Step.dec 0 : Step (GTree.decision (S := Sg) (O := Fin 5) (K := K) 1 ![.outcome 3, .outcome 4]))
/-- `j` moves right at `v₃` (harmless) -/
def r3 : Step (v3 K).subtree :=
  (Step.dec 1 : Step (GTree.decision (S := Sg) (O := Fin 5) (K := K) 1 ![.outcome 3, .outcome 4]))

theorem steps2 (s : Step (v2 K).subtree) : s = l2 K ∨ s = r2 K := by
  obtain ⟨b, hb⟩ := actAt_of_label (lab2 K) s
  fin_cases b
  · exact Or.inl (Step.eq_of_actAt hb rfl)
  · exact Or.inr (Step.eq_of_actAt hb rfl)

theorem steps3 (s : Step (v3 K).subtree) : s = l3 K ∨ s = r3 K := by
  obtain ⟨b, hb⟩ := actAt_of_label (lab3 K) s
  fin_cases b
  · exact Or.inl (Step.eq_of_actAt hb rfl)
  · exact Or.inr (Step.eq_of_actAt hb rfl)

theorem l2_ne_r2 : l2 K ≠ r2 K := Step.ne_of_actAt (by simp [l2, r2, Step.actAt])
theorem l3_ne_r3 : l3 K ≠ r3 K := Step.ne_of_actAt (by simp [l3, r3, Step.actAt])

/-- the risk of moving left at `v₂` is `1` (it dooms at `v₃`, where moving right is harmless) -/
theorem rho_l2 : rho ownerInfo ag G ε (T K) (v2 K) (l2 K) = 1 :=
  rho_eq_one_of ag G ε (wf K) (l2 K) rfl (hG) (lab3 K) 1
    (fun sa hsa => by rw [Step.eq_of_actAt hsa (show (l3 K).actAt = _ from rfl)]; rfl)
    (fun sb hsb => by rw [Step.eq_of_actAt hsb (show (r3 K).actAt = _ from rfl)]; rfl)

/-- the risk of moving right at `v₂` is `1` -/
theorem rho_r2 : rho ownerInfo ag G ε (T K) (v2 K) (r2 K) = 1 :=
  rho_eq_one_of ag G ε (wf K) (r2 K) rfl (hG) (lab2 K) 0
    (fun sa hsa => by rw [Step.eq_of_actAt hsa (show (r2 K).actAt = _ from rfl)]; rfl)
    (fun sb hsb => by rw [Step.eq_of_actAt hsb (show (l2 K).actAt = _ from rfl)]; rfl)

/-- the hypotheses of (AMC) for moving left at `v₂` -/
theorem amc_l2 (s' : Step (v2 K).subtree) (hne : s' ≠ l2 K) : s'.target.certain ε = true := by
  rcases steps2 K s' with rfl | rfl
  · exact absurd rfl hne
  · rfl

/-- the hypotheses of (FMC) for moving left at `v₃` -/
theorem fmc_l3 (s' : Step (v3 K).subtree) (hne : s' ≠ l3 K) :
    s'.target.certain (fun o => ¬ ε o) = true := by
  rcases steps3 K s' with rfl | rfl
  · exact absurd rfl hne
  · rfl

/-- the hypotheses of (FMC) for moving right at `v₂` -/
theorem fmc_r2 (s' : Step (v2 K).subtree) (hne : s' ≠ r2 K) :
    s'.target.certain (fun o => ¬ ε o) = true := by
  rcases steps2 K s' with rfl | rfl
  · rfl
  · exact absurd rfl hne

end PRIMAex.Coord

open PRIMAex.Coord in
/-- `r^like` fails (KSym): moving left gets `0` at `v₂` and `1` at `v₃` -/
theorem MClike_not_KSym : ¬ (MC.like K).KSym := by
  intro h
  have e := h Sg ag (T K) (wf K) ε G (v2 K) (v3 K) (l2 K) (l3 K) 1 0 rfl rfl (hG)
  have h1 : (MC.like K).r Sg ag (T K) ε G (v2 K) (l2 K) = 0 :=
    MClike_AMC Sg ag (T K) (wf K) ε G (v2 K) (l2 K) 1 0 rfl (hG) rfl (amc_l2 K)
  have h2 : (MC.like K).r Sg ag (T K) ε G (v3 K) (l3 K) = 1 :=
    MClike_FMC Sg ag (T K) (wf K) ε G (v3 K) (l3 K) 1 0 rfl (hG) rfl (fmc_l3 K)
      ⟨r3 K, (l3_ne_r3 K).symm⟩
  rw [e, h2] at h1
  exact one_ne_zero h1

open PRIMAex.Coord in
/-- `r^risk` (H&H's `ρ`) fails (AMC): moving left at `v₂` is harmless there but dooms at `v₃` -/
theorem MCrho_not_AMC : ¬ (MC.rho (ownerInfos K)).AMC := by
  intro h
  have h1 : (MC.rho (ownerInfos K)).r Sg ag (T K) ε G (v2 K) (l2 K) = 0 :=
    h Sg ag (T K) (wf K) ε G (v2 K) (l2 K) 1 0 rfl (hG) rfl (amc_l2 K)
  exact one_ne_zero ((rho_l2 K).symm.trans h1)

theorem MCrisk_not_AMC : ¬ (MC.risk (ownerInfos K)).AMC :=
  fun h => MCrho_not_AMC (MC.AMC_of_eqOn MCrisk_eqOn h)

open PRIMAex.Coord in
/-- `r^negl` (H&H's `Δρ`) fails (FMC): moving right at `v₂` dooms there, but moving left dooms
at `v₃`, so both actions have risk `1` and negligence `0` -/
theorem MCdrho_not_FMC : ¬ (MC.drho (ownerInfos K)).FMC := by
  intro h
  have h1 : (MC.drho (ownerInfos K)).r Sg ag (T K) ε G (v2 K) (r2 K) = 1 :=
    h Sg ag (T K) (wf K) ε G (v2 K) (r2 K) 1 1 rfl (hG) rfl (fmc_r2 K) ⟨l2 K, l2_ne_r2 K⟩
  have hmin : rhoMin ownerInfo ag G ε (T K) (v2 K) = 1 := by
    refine le_antisymm ((rhoMin_le ownerInfo ag G ε (v2 K) (l2 K)).trans (rho_l2 K).le) ?_
    refine le_lmin _ (List.ne_nil_of_mem (Step.mem_all (l2 K))) fun s _ => ?_
    rcases steps2 K s with rfl | rfl
    · exact (rho_l2 K).ge
    · exact (rho_r2 K).ge
  have h0 : drho ownerInfo ag G ε (T K) (v2 K) (r2 K) = 0 := by
    unfold drho; rw [rho_r2 K, hmin, sub_self]
  exact zero_ne_one (h0.symm.trans h1)

theorem MCnegl_not_FMC : ¬ (MC.negl (ownerInfos K)).FMC :=
  fun h => MCdrho_not_FMC (MC.FMC_of_eqOn MCnegl_eqOn h)

open PRIMAex.Coord in
/-- `r^like` with the known guaranteed likelihood fails (KSym) on the coordination game -/
theorem MClikeKn_not_KSym : ¬ (MC.likeKn (ownerInfos K)).KSym := by
  intro h
  have e := h Sg ag (T K) (wf K) ε G (v2 K) (v3 K) (l2 K) (l3 K) 1 0 rfl rfl (hG)
  have h1 : (MC.likeKn (ownerInfos K)).r Sg ag (T K) ε G (v2 K) (l2 K) = 0 :=
    MClikeKn_AMC Sg ag (T K) (wf K) ε G (v2 K) (l2 K) 1 0 rfl (hG) rfl (amc_l2 K)
  -- at `v₃`, moving left reaches the crash (an outcome, a singleton class), while the class
  -- of `v₃` has guaranteed likelihood `0`
  have hcls : (ownerInfo : InfoModel (Fin 2) Sg (Fin 5) K).cls (T K) ag G ((v3 K).snoc (l3 K)) =
      [(v3 K).snoc (l3 K)] := rfl
  have hw : gammaKn ownerInfo ag G ε (T K) ((v3 K).snoc (l3 K)) = 1 := by
    unfold gammaKn
    rw [hcls]
    exact gammaT_eq_one_of_certain ag G ε rfl rfl
  have hv : gammaKn ownerInfo ag G ε (T K) (v3 K) = 0 := by
    refine le_antisymm ((lmin_le _ (ownerInfo.self_mem _ ag G (v3 K))).trans ?_)
      (lmin_nonneg _ (InfoModel.cls_ne_nil _ _ _ _ _) fun q _ => gamma_nonneg ag G ε (wf K) q)
    exact (gammaT_le_target ag G ε ((wf K).subtree (v3 K)) (r3 K) rfl).trans
      (gammaT_eq_zero_of_certain_not ag G ε (Step.target_WF ((wf K).subtree (v3 K)) (r3 K)) rfl).le
  have h2 : (MC.likeKn (ownerInfos K)).r Sg ag (T K) ε G (v3 K) (l3 K) = 1 := by
    show likeKnP ownerInfo ag G ε (T K) (v3 K) (l3 K) = 1
    unfold likeKnP; rw [hw, hv, sub_zero]
  rw [e, h2] at h1
  exact one_ne_zero h1

/-! ### The known guaranteed likelihood fails (FMC) and (FMC^∼) -/

namespace PRIMAex.KnownGamma

/-- labels: `0` agent `i`'s root, `1` agent `i`'s node `v`, `2` agent `j`'s information set
`{u, u'}`; two actions each -/
abbrev Sg : Sig := { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 2 := ![0, 0, 1]

/-- at `v`, action `0` leads to `u` (both of whose actions crash), action `1` is harmless;
the root's action `1` leads to `u'` (both actions harmless), in `u`'s information set -/
def T (K : Type) : GTree Sg (Fin 6) K :=
  .decision 0 ![.decision 1 ![.decision 2 ![.outcome 1, .outcome 2], .outcome 3],
    .decision 2 ![.outcome 4, .outcome 5]]

/-- the crash -/
def ε (o : Fin 6) : Prop := o = 1 ∨ o = 2
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1 ∨ o = 2))

def v (K : Type) : Path (T K) := .cons (.dec 0) .here
def u' (K : Type) : Path (T K) := .cons (.dec 1) .here

def G : Finset (Fin 2) := {0}

variable (K)

theorem wf : (T K).WF := rfl

def a0 : Step (v K).subtree :=
  (Step.dec 0 : Step (GTree.decision (S := Sg) (O := Fin 6) (K := K) 1
    ![.decision 2 ![.outcome 1, .outcome 2], .outcome 3]))
def a1 : Step (v K).subtree :=
  (Step.dec 1 : Step (GTree.decision (S := Sg) (O := Fin 6) (K := K) 1
    ![.decision 2 ![.outcome 1, .outcome 2], .outcome 3]))

theorem lab : (v K).subtree.label? = some 1 := rfl

/-- `v` is the only node with label `1` -/
theorem only_v (q : Path (T K)) (hq : q.subtree.label? = some 1) : q = v K := by
  have h := (ownerInfo_mem_cls (I := Fin 2) ag G (lab K) q).2 hq
  have e : (ownerInfo : InfoModel (Fin 2) Sg (Fin 6) K).cls (T K) ag G (v K) = [v K, v K] := rfl
  rw [e] at h
  simpa using h

end PRIMAex.KnownGamma

open PRIMAex.KnownGamma in
/-- `r^like` with the known guaranteed likelihood fails (FMC^∼): the dooming action at `v`
leads to `u`, whose information set contains the harmless `u'`, so its known guaranteed
likelihood is `0` -/
theorem MClikeKn_not_FMCt : ¬ (MC.likeKn (ownerInfos K)).FMCt := by
  intro h
  have h1 : (MC.likeKn (ownerInfos K)).r Sg ag (T K) ε G (v K) (a0 K) = 1 := by
    refine h Sg ag (T K) (wf K) ε G (v K) (a0 K) 1 0 rfl (by decide) ?_ ⟨1, by decide⟩
    intro q sq b hsq
    obtain rfl := only_v K q (Step.label_of_actAt sq hsq)
    fin_cases b
    · rw [Step.eq_of_actAt hsq (show (a0 K).actAt = _ from rfl)]
      exact ⟨fun _ => rfl, fun h => absurd rfl h⟩
    · rw [Step.eq_of_actAt hsq (show (a1 K).actAt = _ from rfl)]
      exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
  have hu : gammaKn ownerInfo ag G ε (T K) ((v K).snoc (a0 K)) ≤ 0 := by
    unfold gammaKn
    refine (lmin_le _ (a := u' K) ((ownerInfo_mem_cls ag G (y := 2) rfl (u' K)).2 rfl)).trans ?_
    exact (gammaT_eq_zero_of_certain_not ag G ε ((wf K).subtree (u' K)) rfl).le
  have hv : 0 ≤ gammaKn ownerInfo ag G ε (T K) (v K) :=
    lmin_nonneg _ (InfoModel.cls_ne_nil _ _ _ _ _) fun q _ => gamma_nonneg ag G ε (wf K) q
  have h2 : (MC.likeKn (ownerInfos K)).r Sg ag (T K) ε G (v K) (a0 K) ≤ 0 := by
    show likeKnP ownerInfo ag G ε (T K) (v K) (a0 K) ≤ 0
    unfold likeKnP; linarith
  rw [h1] at h2
  exact absurd h2 (by norm_num)

theorem MClikeKn_not_FMC : ¬ (MC.likeKn (ownerInfos K)).FMC :=
  fun h => MClikeKn_not_FMCt (MC.FMCt_of_FMC _ h)

end PRIMA

end Responsibility

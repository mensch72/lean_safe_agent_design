import SafeAgents.Rules.HierDegree

/-!
# Ordering two contribution-to-harm readings by risk

The helped and negligence contributions are bounded above by the risk contribution.  For the
helped reading, the proof chooses one fixed way for the humans to answer for which the value with
known answers equals the cooperative value at every state.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax lmin_le le_lmin exists_lmin_eq lmin_nonneg
  Path OwnerMap InfoModel Rb_lbods Rb_odquws Rb_odquwns)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}

/-- There is one fixed way for the humans to answer for which the least harm with known answers
equals the least harm with their help, at every state. -/
theorem exists_answers_helped (hD : D.Ok) (hC : D.May could) :
    ∃ x : St → List Ah, x ∈ D.Answers could ∧
      ∀ s, D.worstHarm (fun s => [x s]) s = D.helpedHarm could s := by
  have h : ∀ s, ∃ as : List Ah, D.model.terminal s = false →
      ∃ a : Ar, a ∈ D.model.robotMenu s ∧ as ∈ could s ∧
        (D.model.trans s a as).expect (D.helpedHarm could) = D.helpedHarm could s := fun s => by
    cases hs : D.model.terminal s with
    | true => exact ⟨[], fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨a, ha, ea⟩ := exists_lmin_eq (D.afterHelp could (D.helpedHarm could) s)
        (hD.wf.form.robotMenu_ok s hs).1
      obtain ⟨as, has, ei⟩ := exists_lmin_eq
        (fun as => (D.model.trans s a as).expect (D.helpedHarm could)) (hC.ne_nil s hs)
      refine ⟨as, fun _ => ⟨a, ha, has, ?_⟩⟩
      calc
        (D.model.trans s a as).expect (D.helpedHarm could) =
            lmin (fun as => (D.model.trans s a as).expect (D.helpedHarm could)) (could s) := ei.symm
        _ = D.afterHelp could (D.helpedHarm could) s a := rfl
        _ = lmin (D.afterHelp could (D.helpedHarm could) s) (D.model.robotMenu s) := ea.symm
        _ = D.helpedHarm could s := (helpedHarm_step hD hC hs).symm
  choose x hx using h
  have hxmem : x ∈ D.Answers could := by
    intro s hs
    obtain ⟨a, ha, has, he⟩ := hx s hs
    exact has
  refine ⟨x, hxmem, fun s => ?_⟩
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [worstHarm_end _ hs, helpedHarm_end _ hs]
    | false =>
      obtain ⟨a, ha, has, he⟩ := hx s hs
      apply le_antisymm ?_ (known_between hD hC hxmem s).1
      calc
        D.worstHarm (fun s => [x s]) s =
            lmin (D.afterWorst (fun s => [x s]) (D.worstHarm fun s => [x s]) s)
              (D.model.robotMenu s) := worstHarm_step hD (hC.single hxmem) hs
        _ ≤ D.afterWorst (fun s => [x s]) (D.worstHarm fun s => [x s]) s a := lmin_le _ ha
        _ = (D.model.trans s a (x s)).expect (D.worstHarm fun s => [x s]) :=
          afterWorst_single _ _ _ _
        _ = (D.model.trans s a (x s)).expect (D.helpedHarm could) := by
          apply trans_reads hD hC hs ha has
          intro s' hs'
          exact ih _ hs' s' rfl
        _ = D.helpedHarm could s := he

/-- The contribution with help is at most the contribution by risk. -/
theorem harmHelped_le_harmRisk (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar)
    {s : St} (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    D.harmHelped could π s a ≤ D.harmRisk could π s a := by
  obtain ⟨x, hxmem, hx⟩ := exists_answers_helped hD hC
  have h : D.harmHelped could π s a ≤ D.harmWorst (fun s => [x s]) π s a := by
    rw [harmHelped, harmWorst, afterWorst_single, hx s]
    apply sub_le_sub_right
    calc
      D.afterHelp could (D.helpedHarm could) s a ≤
          (D.model.trans s a (x s)).expect (D.helpedHarm could) :=
        lmin_le (fun as => (D.model.trans s a as).expect (D.helpedHarm could)) (hxmem s hs)
      _ = (D.model.trans s a (x s)).expect (D.worstHarm fun s => [x s]) := by
        apply FinDist.expect_congr
        rintro ⟨s', w⟩ hs' h0
        exact (hx s').symm
  exact h.trans (le_harmRisk hD hC π hxmem hs ha)

/-- Negligence is the risk less a nonnegative least risk, so it is at most the risk. -/
theorem harmNegligence_le_harmRisk (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar)
    {s : St} (hs : D.model.terminal s = false) (a : Ar) :
    D.harmNegligence could π s a ≤ D.harmRisk could π s a := by
  rw [harmNegligence]
  apply sub_le_self
  apply lmin_nonneg _ (hD.wf.form.robotMenu_ok s hs).1
  intro b hb
  exact (harmRisk_nonneg hD hC π hs).1 b hb

/-! ### The same ordering for backward Responsibility degrees -/

section DegreeOrder

variable [DecidableEq St] [Fintype St]
variable {I : Type} [DecidableEq I] {ag : OwnerMap (D.peopleSig could) I}
  {G : Responsibility.Group I} {IM : InfoModel I (D.peopleSig could) St ℝ}

/-- **The helped backward degree is at most the risk backward degree.**  This is the
pointwise ordering above summed over the robot's choices in an arbitrary play, using the
library's identification of both sums with degrees for the specified harm `D.harmEvent`. -/
theorem helped_degree_le_risk_degree (hD : D.Ok) (hC : D.May could)
    (hG : ∀ s, ag (.inl s) ∈ G) (hP : ∀ s, ag (.inr s) ∉ G) (hIM : KeepsLabels IM)
    {N : ℕ} {s : St} (hN : D.model.rank s ≤ N) (π : St → FinDist ℝ Ar)
    (p : Path (D.peopleTree could N s)) :
    Rb_lbods ag G D.harmEvent (D.peopleTree could N s) p ≤
      Rb_odquws IM ag G D.harmEvent (D.peopleTree could N s) p := by
  have hT := ofPeople_tree (could := could) hD hN
  rw [helped_degree_eq_sum hD hC hG hP hN π p,
    risk_degree_eq_sum hD hC hG hP hIM hN π p]
  refine List.sum_le_sum fun c hc => ?_
  have h := moves_ok hD hC hT p hc
  exact harmHelped_le_harmRisk hD hC π h.1 h.2

/-- **The negligence backward degree is at most the risk backward degree.**  As above,
`negligence_degree_eq_sum` and `risk_degree_eq_sum` reduce the claim to the pointwise
ordering on every choice occurring in the path. -/
theorem negligence_degree_le_risk_degree (hD : D.Ok) (hC : D.May could)
    (hG : ∀ s, ag (.inl s) ∈ G) (hP : ∀ s, ag (.inr s) ∉ G) (hIM : KeepsLabels IM)
    {N : ℕ} {s : St} (hN : D.model.rank s ≤ N) (π : St → FinDist ℝ Ar)
    (p : Path (D.peopleTree could N s)) :
    Rb_odquwns IM ag G D.harmEvent (D.peopleTree could N s) p ≤
      Rb_odquws IM ag G D.harmEvent (D.peopleTree could N s) p := by
  have hT := ofPeople_tree (could := could) hD hN
  rw [negligence_degree_eq_sum hD hC hG hP hIM hN π p,
    risk_degree_eq_sum hD hC hG hP hIM hN π p]
  refine List.sum_le_sum fun c hc => ?_
  have h := moves_ok hD hC hT p hc
  exact harmNegligence_le_harmRisk hD hC π h.1 c.2

end DegreeOrder

end Proposal

end SafeAgents.Constrained

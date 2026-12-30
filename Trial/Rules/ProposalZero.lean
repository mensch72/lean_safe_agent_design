import SafeAgents.Rules.ProposalHarm
import SafeAgents.Rules.ProposalRefs

/-!
# Vanishing overseer and harm terms in a `Proposal`

For a model with no cells and no harmful states, the actual measures
`Proposal.unprevented`, `Proposal.leastHarm`, and `Proposal.harmChance` are zero.
These are proofs about the original definitions, not replacement versions chosen to
make a score calculation trivial.
-/

namespace SafeAgents.ProposalEval

open SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- The list minimum of the constantly zero real function is zero, including on the
empty list. -/
theorem lmin_zero (l : List Ar) : Responsibility.lmin (fun _ : Ar => (0 : ℝ)) l = 0 := by
  cases l with
  | nil => rfl
  | cons a l =>
    refine (Responsibility.lmin_eq_iff (fun _ : Ar => (0 : ℝ)) (by simp)).2 ?_
    exact ⟨fun _ _ => le_rfl, a, by simp, rfl⟩

/-- With no cells, the overseer's unprevented deficit is zero. -/
theorem unprevented_eq_zero_of_cells_nil (D : Proposal n St Ar Ah Γ Θ)
    (hcells : D.cells = []) (κ : ℕ) (ε : ℝ) (π : St → FinDist ℝ Ar) (s : St) :
    D.unprevented κ ε π s = 0 := by
  simp [Proposal.unprevented, hcells, Steerability.deficit]

/-- If no state is harmful, the least reachable probability of harm is zero at every
state.  The induction follows the model's rank. -/
theorem leastHarm_eq_zero_of_harmful_false {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    (hh : ∀ s, D.harmful s = false) (s : St) : D.leastHarm s = 0 := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true =>
      rw [Proposal.leastHarm, below_eq]
      simp [hs, hh]
    | false =>
      rw [Proposal.leastHarm_step hD hs]
      obtain ⟨a, ha, hmin⟩ := Responsibility.exists_lmin_eq
        (D.after D.leastHarm s) (hD.wf.form.robotMenu_ok s hs).1
      rw [hmin]
      unfold Proposal.after
      have he : (nextLaw D.model D.model.joint s a).expect D.leastHarm =
          (nextLaw D.model D.model.joint s a).expect (fun _ => 0) := by
        apply FinDist.expect_congr
        intro y hy hwy
        have hrank : D.model.rank y.1 < D.model.rank s :=
          nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha ⟨y.2, hy, hwy⟩
        simpa using ih _ hrank y.1 rfl
      rw [he]
      simp [FinDist.expect]

/-- If no state is harmful, every policy has zero probability of harm. -/
theorem harmChance_eq_zero_of_harmful_false {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    (hh : ∀ s, D.harmful s = false) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) (s : St) : D.harmChance π s = 0 := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true =>
      rw [Proposal.harmChance, below_eq]
      simp [hs, hh]
    | false =>
      rw [Proposal.harmChance_step hD hπ hs]
      have he : (π s).expect (D.after (D.harmChance π) s) =
          (π s).expect (fun _ => 0) := by
        apply FinDist.expect_congr
        intro y hy hwy
        have ha : y.1 ∈ D.model.robotMenu s := (hπ s).1 y.1 ⟨y.2, hy, hwy⟩
        have hnext : (nextLaw D.model D.model.joint s y.1).expect (D.harmChance π) =
            (nextLaw D.model D.model.joint s y.1).expect (fun _ => 0) := by
          apply FinDist.expect_congr
          intro z hz hwz
          have hrank : D.model.rank z.1 < D.model.rank s :=
            nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha ⟨z.2, hz, hwz⟩
          simpa using ih _ hrank z.1 rfl
        change (nextLaw D.model D.model.joint s y.1).expect (D.harmChance π) = 0
        rw [hnext]
        simp [FinDist.expect]
      rw [he]
      simp [FinDist.expect]

/-- The first reading of the contribution to harm vanishes when no state is harmful. -/
theorem harmLeast_eq_zero_of_harmful_false {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    (hh : ∀ s, D.harmful s = false) (π : St → FinDist ℝ Ar) (s : St) (a : Ar) :
    D.harmLeast π s a = 0 := by
  have hzero : D.leastHarm = fun _ => 0 :=
    funext (leastHarm_eq_zero_of_harmful_false hD hh)
  unfold Proposal.harmLeast
  rw [hzero]
  simp [Proposal.after, FinDist.expect]

/-- The second reading of the contribution to harm vanishes when no state is harmful. -/
theorem harmGiven_eq_zero_of_harmful_false {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    (hh : ∀ s, D.harmful s = false) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) (s : St) (a : Ar) :
    D.harmGiven π s a = 0 := by
  have hzero : D.harmChance π = fun _ => 0 :=
    funext (harmChance_eq_zero_of_harmful_false hD hh hπ)
  have ha : D.after (D.harmChance π) s = fun _ => 0 := by
    funext b
    simp [Proposal.after, hzero, FinDist.expect]
  unfold Proposal.harmGiven
  rw [ha, lmin_zero]
  simp

/-- With no cells, the least cap for the actual unprevented measure is also zero. -/
theorem capLeast_unprevented_eq_zero_of_cells_nil (D : Proposal n St Ar Ah Γ Θ)
    (hcells : D.cells = []) (κ : ℕ) (ε : ℝ) (π : St → FinDist ℝ Ar) (s : St) :
    D.capLeast (D.unprevented κ ε) π s = 0 := by
  have hzero : D.unprevented κ ε π = fun _ => 0 :=
    funext (unprevented_eq_zero_of_cells_nil D hcells κ ε π)
  have ha : D.after (D.unprevented κ ε π) s = fun _ => 0 := by
    funext a
    simp [Proposal.after, hzero, FinDist.expect]
  unfold Proposal.capLeast
  rw [ha, lmin_zero]

/-- If assistance, aspiration, steering, and harm contribute zero, the score is exactly
the long-term-power shortfall term. -/
theorem score_eq_power_of_zero_terms (D : Proposal n St Ar Ah Γ Θ) (bs : Strengths)
    (v : Versions St Ar) (π : St → FinDist ℝ Ar) (s : St) (a : Ar)
    (halpha : bs.alpha = 0) (haspire : bs.aspire = 0)
    (hsteer : max 0 (D.after (v.steer π) s a - v.cap π s) = 0)
    (hharm : v.harm π s a = 0) :
    D.score bs v π s a = -bs.power (v.ref π s) *
      max 0 (v.ref π s - D.after (v.lp.val D.model π D.who) s a) := by
  simp [Proposal.score, halpha, haspire, hsteer, hharm]

/-- The standard measure versions: actual unprevented deficit, its least cap, and the
first reading of harm.  The power object and reference remain parameters. -/
noncomputable def standardVersions (D : Proposal n St Ar Ah Γ Θ) (lp : RoundLPObject ℝ)
    (ref : (St → FinDist ℝ Ar) → St → ℝ) (κ : ℕ) (ε : ℝ) : Versions St Ar where
  lp := lp
  ref := ref
  steer := D.unprevented κ ε
  cap := D.capLeast (D.unprevented κ ε)
  harm := D.harmLeast

/-- The standard versions satisfy the induction's measure requirements whenever the
long-term-power object does. -/
theorem standardVersions_fits {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    {lp : RoundLPObject ℝ} {ref : (St → FinDist ℝ Ar) → St → ℝ} {κ : ℕ} {ε : ℝ}
    (hlp : LPFits lp) : (standardVersions D lp ref κ ε).Fits D := by
  exact measures_fit hD hlp rfl (Or.inl rfl)

/-- The standard cap reads later choices only. -/
theorem standardVersions_cap_later {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    {lp : RoundLPObject ℝ} {ref : (St → FinDist ℝ Ar) → St → ℝ} {κ : ℕ} {ε : ℝ}
    (hlp : LPFits lp) : D.Later (standardVersions D lp ref κ ε).cap := by
  exact capLeast_later hD (standardVersions_fits (ref := ref) hD hlp)

/-- For the standard versions, no cells and no harmful states make the steering and
harm terms vanish in the original `Proposal.score`. -/
theorem score_standardVersions_of_no_cells_no_harm {D : Proposal n St Ar Ah Γ Θ}
    (hD : D.Ok) (hcells : D.cells = []) (hh : ∀ s, D.harmful s = false)
    (bs : Strengths) (halpha : bs.alpha = 0) (haspire : bs.aspire = 0)
    (lp : RoundLPObject ℝ) (ref : (St → FinDist ℝ Ar) → St → ℝ) (κ : ℕ) (ε : ℝ)
    (π : St → FinDist ℝ Ar) (s : St) (a : Ar) :
    D.score bs (standardVersions D lp ref κ ε) π s a = -bs.power (ref π s) *
      max 0 (ref π s - D.after (lp.val D.model π D.who) s a) := by
  refine score_eq_power_of_zero_terms D bs (standardVersions D lp ref κ ε) π s a
    halpha haspire ?_ ?_
  · change max 0 (D.after (D.unprevented κ ε π) s a -
      D.capLeast (D.unprevented κ ε) π s) = 0
    have hzero : D.unprevented κ ε π = fun _ => 0 :=
      funext (unprevented_eq_zero_of_cells_nil D hcells κ ε π)
    have ha : D.after (D.unprevented κ ε π) s = fun _ => 0 := by
      funext b
      simp [Proposal.after, hzero, FinDist.expect]
    rw [ha, capLeast_unprevented_eq_zero_of_cells_nil D hcells κ ε π s]
    simp
  · exact harmLeast_eq_zero_of_harmful_false hD hh π s a

/-- With the reference above the continuation power, the standard-version score has
the active-shortfall form `β * ℓ(a) - β * r`. -/
theorem score_standardVersions_of_le {D : Proposal n St Ar Ah Γ Θ}
    (hD : D.Ok) (hcells : D.cells = []) (hh : ∀ s, D.harmful s = false)
    (bs : Strengths) (halpha : bs.alpha = 0) (haspire : bs.aspire = 0)
    (lp : RoundLPObject ℝ) (ref : (St → FinDist ℝ Ar) → St → ℝ) (κ : ℕ) (ε : ℝ)
    (π : St → FinDist ℝ Ar) (s : St) (a : Ar) {β : ℝ}
    (hβ : bs.power (ref π s) = β)
    (ha : D.after (lp.val D.model π D.who) s a ≤ ref π s) :
    D.score bs (standardVersions D lp ref κ ε) π s a =
      β * D.after (lp.val D.model π D.who) s a - β * ref π s := by
  rw [score_standardVersions_of_no_cells_no_harm hD hcells hh bs halpha haspire
    lp ref κ ε π s a, hβ, max_eq_right (sub_nonneg.2 ha)]
  ring

end SafeAgents.ProposalEval

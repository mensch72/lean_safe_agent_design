import SafeAgents.Power.Axioms.CountWeightedAx
import SafeAgents.Models.RoundImage
import Trial.Power.TrajCountPower

/-!
# Trial: the weighted trajectory count is the weighted count of the Round domain (task 3.2 (b))

The bridge between the count of the plan's Section 5.5 on a finite model with a record
(`HumanModel.trajCount`) and the counts of step (g) on the Round domain (`n2WeightCount`,
`n2Count`), whose axioms are examined there.

* **Definition, for review** (plan rule 37): `HumanModel.ReadsRound`: a record whose aims are the
  states of the image states the behaviour that the Round model states for its goals `{t}`.
* **The bridge** (`HumanModel.ReadsRound.trajCount_eq_n2WeightCount`): on the acyclic graphs of
  the Round domain with positive masses, for a real exponent `ζ > 0`, the trajectory count at the
  start of a round is `n2WeightCount`.  Both satisfy the same recursion over the successors, and it
  has one solution, because the rank falls.  With the masses `p₀` (volume 1) it is `n2Count`
  (`HumanModel.ReadsRound.trajCount_eq_n2Count`).
* `RoundModel.exists_readsRound`: every model with one goal `{t}` for each state has such a record,
  for any choice of its goal families.

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the definition is for review.
-/

namespace SafeAgents

variable {n : ℕ} {St Ar Ah Γ F : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The record `H` states, for the aims of the human `h`, the behaviour of the Round model `M`**:
the modeller's own mover is the robot, and while `h` aims at the state `round t`, the believed
players act as the model says for the goal `{t}` of `h`.  While `h` aims at a state inside a round
they act as for some listed goal of `h` (no trajectory goal of positive volume has such a state).

It is a relation between a record whose aims are states and a model whose goals have labels; the
record that the model gives directly (`RoundModel.toHumanModel`) has the labels as its aims.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans' actions
  and the goal labels of the Round model
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality (for the image)
* `F`: the goal families of the record
* `M`: the Round model
* `H`: the record on the image of the form of `M`, with the states of the image as aims
* `h`: the human

The result is a proposition. -/
def HumanModel.ReadsRound (M : RoundModel n St Ar Ah Γ ℝ)
    (H : HumanModel M.toRoundForm.sig F (RoundState St Ar Ah) (RoundState St Ar Ah) ℝ)
    (h : Fin n) : Prop :=
  (H.own = fun i => decide (i = RoundMover.robot)) ∧
    ∀ a, ∃ g ∈ M.goals h, H.cond (.human h) a = M.toRoundForm.toInfoPolicy (M.cond h g) ∧
      ∀ t, a = .round t → M.IsSingletonOf g t

/-- **Such a record exists**, with any goal families, for a model with exactly one goal `{t}` for
each state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `F`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `M`: the Round model
* `hS`: every human has exactly one listed goal for each state, and these are all the goals
* `goals`: the goal family of each mover

The result is a record `H` with these goal families that reads `M` for every human. -/
theorem RoundModel.exists_readsRound (M : RoundModel n St Ar Ah Γ ℝ) (hS : M.SingletonGoals)
    (goals : M.toRoundForm.sig.M → F) :
    ∃ H : HumanModel M.toRoundForm.sig F (RoundState St Ar Ah) (RoundState St Ar Ah) ℝ,
      H.goals = goals ∧ ∀ h, HumanModel.ReadsRound M H h := by
  refine ⟨{ own := fun i => decide (i = RoundMover.robot)
            relevant := fun _ => (List.finRange n).map RoundMover.human
            goals := goals
            cond := fun i a =>
              match i with
              | .human h => M.toRoundForm.toInfoPolicy (M.cond h ((hS h).2 a.base).choose)
              | _ => M.toRoundForm.toInfoPolicy M.joint
            joint := M.toRoundForm.toInfoPolicy M.joint
            weight := fun _ => 1 }, rfl, fun h => ⟨rfl, fun a => ?_⟩⟩
  refine ⟨((hS h).2 a.base).choose, ((hS h).2 a.base).choose_spec.1.1, rfl, fun t ht => ?_⟩
  have := ((hS h).2 a.base).choose_spec.1.2
  rw [ht] at this ⊢
  exact this

section Bridge

variable {M : RoundModel n St Ar Ah Γ ℝ}
  {H : HumanModel M.toRoundForm.sig F (RoundState St Ar Ah) (RoundState St Ar Ah) ℝ} {h : Fin n}
  {δ : WaitLaw ℝ → ℝ} {πr : St → FinDist ℝ Ar}

/-- every aimed policy of such a record charges menu actions only.

* `hr`: `IsPolicy M.robotMenu πr`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `F`, `M`, `H`, `h`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `hH`: the record reads `M` for `h`
* `πr`: the robot's policy (implicit), `hr`: it is a policy on the robot's menus
* `πh`: individual policies of the humans (not read for the believed players)
* `a`: the aim

The result is `OnMenu` of the closed policy in the image. -/
theorem HumanModel.ReadsRound.onMenu (hH : HumanModel.ReadsRound M H h)
    (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist ℝ Ah) (a : RoundState St Ar Ah) :
    (H.aimed M.toRoundForm.toGame (M.toRoundForm.toProfile πr πh) (.human h) a).OnMenu
      M.toRoundForm.toGame := by
  obtain ⟨g, -, hc, -⟩ := hH.2 a
  unfold HumanModel.aimed
  rw [hH.1, hc]
  exact M.toRoundForm.domQB_closeWith_onMenu (fun s b hb => (hr s).1 b hb) πh _

/-- the closed policies of the image are policies at the draws, for every state aimed at.

* `hr`, `hh`: `IsPolicy M.robotMenu πr`; `∀ (i : Fin n), IsPolicy (M.humanMenu i) (πh i)`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `F`, `M`, `H`, `h`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `hH`: the record reads `M` for `h`
* `hM`: the laws of `M`
* `πr`: the robot's policy (implicit), `hr`: it is a policy
* `πh`: the humans' policies (implicit), `hh`: they are policies
* `a`: the state of the image aimed at

The result is `IsPolicyAtDraws` for the model closed with the policy of `h` aiming at `a`. -/
theorem HumanModel.ReadsRound.isPolicyAtDraws (hH : HumanModel.ReadsRound M H h) (hM : M.WF)
    (hr : IsPolicy M.robotMenu πr) {πh : Fin n → St → FinDist ℝ Ah}
    (hh : ∀ i, IsPolicy (M.humanMenu i) (πh i)) (a : RoundState St Ar Ah) :
    (H.aimed M.toRoundForm.toGame (M.toRoundForm.toProfile πr πh) (.human h) a).IsPolicyAtDraws
      M.toRoundForm.toGame := by
  obtain ⟨g, hg, hc, -⟩ := hH.2 a
  have hwf : M.toHumanModel.WF M.toRoundForm.toGame GoalSet.toGoalFamily :=
    M.toHumanModel_wf (M.toRoundForm.probAtDraws_of_isJoint hM.form hM.joint_joint)
      fun h g hg => M.toRoundForm.probAtDraws_of_isJoint hM.form (hM.cond_joint h g hg)
  have := HumanModel.aimed_isPolicy (x := .round a.base) (h := .human h) (g := g) (a := g) hwf
    (M.toRoundForm.toProfile_isPolicy hr hh) (List.mem_map_of_mem (List.mem_finRange h)) hg
    (List.mem_singleton.2 rfl)
  unfold HumanModel.aimed at this ⊢
  rw [hH.1, hc]
  exact this

/-- **The step capability in the image**: from the start of a round in the state `s`, the weight of
the state `a` is the discount of one round times the probability of `a` under the law of the next
state of `M` for the goal that `a` stands for; it is 0 at a terminal state.

* `hδ`: `δ WaitLaw.none = 1`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `F`, `M`, `H`, `h`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `hH`: the record reads `M` for `h`
* `hM`: the laws of `M`
* `δ`: the discount of a waiting time (implicit), `hδ`: no waiting is not discounted
* `πr`, `hr`, `πh`: as in `HumanModel.ReadsRound.onMenu`
* `s`: the state at the start of the round
* `a`: the state of the image aimed at

The result is a listed goal `g` of `h`, which is `{t}` if `a = round t`, with that equation. -/
theorem HumanModel.ReadsRound.aimStep_eq (hH : HumanModel.ReadsRound M H h) (hM : M.WF)
    (hδ : δ WaitLaw.none = 1) (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist ℝ Ah)
    (s : St) (a : RoundState St Ar Ah) :
    ∃ g ∈ M.goals h, (∀ t, a = .round t → M.IsSingletonOf g t) ∧
      H.aimStep M.toRoundForm.toGame (M.toRoundForm.toGame.weight δ)
          (M.toRoundForm.toProfile πr πh) (.human h) (.round s) a
        = if M.terminal s then 0 else δ (WaitLaw.fixed 1) *
          (Meas.map RoundState.round (M.stepLaw πr (M.cond h g) s).toFinsupp) a := by
  obtain ⟨g, hg, hc, ht⟩ := hH.2 a
  refine ⟨g, hg, ht, ?_⟩
  unfold HumanModel.aimStep HumanModel.aimed
  rw [hH.1, hc, M.toRoundForm.toGame_nextWaypointAt hM.form δ hδ hr πh (hM.cond_joint h g hg) s]
  split_ifs
  · rfl
  · rw [FinDist.toFinsupp_map]
    rfl

/-- a step capability other than 0 goes to the start of a round in a successor.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `F`, `M`, `H`, `h`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `hH`, `hM`, `δ`, `hδ`, `πr`, `hr`, `πh`, `s`: as in `HumanModel.ReadsRound.aimStep_eq`
* `a`: the state of the image (implicit)
* `ha`: the step capability towards `a` is not 0

The result is a successor `c` of `s` with `a = round c`. -/
theorem HumanModel.ReadsRound.isChild_of_ne_zero (hH : HumanModel.ReadsRound M H h) (hM : M.WF)
    (hδ : δ WaitLaw.none = 1) (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist ℝ Ah)
    (s : St) {a : RoundState St Ar Ah}
    (ha : H.aimStep M.toRoundForm.toGame (M.toRoundForm.toGame.weight δ)
      (M.toRoundForm.toProfile πr πh) (.human h) (.round s) a ≠ 0) :
    ∃ c, a = .round c ∧ M.IsChild s c := by
  classical
  obtain ⟨g, hg, -, he⟩ := hH.aimStep_eq hM hδ hr πh s a
  rw [he] at ha
  split_ifs at ha with hs
  · exact absurd rfl ha
  have hm : a ∈ (Finsupp.mapDomain RoundState.round
      (M.stepLaw πr (M.cond h g) s).toFinsupp).support :=
    Finsupp.mem_support_iff.2 (right_ne_zero_of_mul ha)
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
  exact ⟨c, rfl, RoundModel.isChild_of_stepLaw hr (hM.cond_joint h g hg) (by simpa using hs)
    (FinDist.charges_of_mem_support hc)⟩

/-- **The step capability towards a successor** is the discount of one round times the aim
probability of the Round model.

* `hc`: `M.IsChild s c`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `F`, `M`, `H`, `h`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `hH`, `hM`, `δ`, `hδ`, `πr`, `hr`, `πh`: as in `HumanModel.ReadsRound.aimStep_eq`
* `hS`: one goal for each state
* `s`, `c`: the state and its successor (implicit), `hc`: `c` is a successor of `s`

The result is `q_h(round c | round s) = δ(fixed 1) · aimProb(s, c)`. -/
theorem HumanModel.ReadsRound.aimStep_child (hH : HumanModel.ReadsRound M H h) (hM : M.WF)
    (hS : M.SingletonGoals) (hδ : δ WaitLaw.none = 1) (hr : IsPolicy M.robotMenu πr)
    (πh : Fin n → St → FinDist ℝ Ah) {s c : St} (hc : M.IsChild s c) :
    H.aimStep M.toRoundForm.toGame (M.toRoundForm.toGame.weight δ)
        (M.toRoundForm.toProfile πr πh) (.human h) (.round s) (.round c)
      = δ (WaitLaw.fixed 1) * M.aimProb πr h s c := by
  obtain ⟨g, hg, ht, he⟩ := hH.aimStep_eq hM hδ hr πh s (.round c)
  rw [he, ite_eq_right (by simp [hc.1]), RoundModel.aimProb_eq hS hg (ht c rfl)]
  congr 1
  exact Finsupp.mapDomain_apply_of_injective (fun _ _ hab => RoundState.round.inj hab) _ c

/-- the importance of the start of a round is the mass of its state, and only these states have
importance other than 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `M`: the Round model
* `s`: the state

The result is `Ψ({round s}) = M.mass s`. -/
theorem RoundModel.toWorld_weight_round (M : RoundModel n St Ar Ah Γ ℝ) (s : St) :
    M.toWorld.importance.weight (.round s) = M.mass s := by
  rw [← FinDist.toFinsupp_apply]
  show (M.weight.map RoundState.round).toFinsupp (.round s) = M.weight.toFinsupp s
  rw [FinDist.toFinsupp_map]
  exact Finsupp.mapDomain_apply_of_injective (fun _ _ hab => RoundState.round.inj hab) _ s

/-- **The bridge**: in a model of the Round domain on an acyclic graph with one goal `{t}` for each
state and positive masses, the weighted trajectory count of the plan's Section 5.5 on the image,
under a record that reads the model, is at the start of every round the weighted count of step (g),
`V(s) = 1 + ∑_c (Ψ(c)/p₀)^(1−ζ) · (a · q_h(c | s))^ζ · V(c)`, with `a` the discount of one round.

* `πh`: an element of `Fin n → St → FinDist ℝ Ah`
* `hS`, `hΨ`, `hδ`, `hδ0`: `M.SingletonGoals`; `∀ (s : St), 0 < M.mass s`; `δ WaitLaw.none = 1`; `0
  ≤ δ (WaitLaw.fixed 1)`
* `hr`, `hp₀`, `hζ`: `IsPolicy M.robotMenu πr`; `0 < p₀`; `0 < ζ`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `F`, `M`, `H`, `h`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `hH`: the record reads `M` for `h`
* `hM`: the laws of `M`, `hS`: one goal for each state, `hΨ`: every mass is positive
* `δ`: the discount of a waiting time (implicit), `hδ`: no waiting is not discounted, `hδ0`: the
  discount of one round is not negative
* `πr`: the robot's policy (implicit), `hr`: it is a policy, `πh`: individual policies of the humans
  (not read)
* `p₀`, `ζ`: the reference mass and the exponent (implicit), `hp₀`: `0 < p₀`, `hζ`: `0 < ζ`
* `s`: the state

The result is the equality of the two counts. -/
theorem HumanModel.ReadsRound.trajCount_eq_n2WeightCount
    (hH : HumanModel.ReadsRound M H h) (hM : M.WF) (hS : M.SingletonGoals)
    (hΨ : ∀ s, 0 < M.mass s) (hδ : δ WaitLaw.none = 1) (hδ0 : 0 ≤ δ (WaitLaw.fixed 1))
    (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist ℝ Ah) {p₀ ζ : ℝ} (hp₀ : 0 < p₀)
    (hζ : 0 < ζ) (s : St) :
    H.trajCount M.toWorld (M.toRoundForm.toGame.weight δ) (M.toRoundForm.toProfile πr πh)
        (.human h) (goalContributionReal ζ) p₀ (.round s)
      = (n2WeightCount (δ (WaitLaw.fixed 1)) ζ p₀).val M πr h s := by
  obtain ⟨N, hN⟩ : ∃ N, M.rank s = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing s with
  | _ N ih =>
    have hG : M.toWorld.toEventGameForm.RankLaw := (M.toRoundForm.toGame_wf hM.form).rank_lt
    rw [H.trajCount_eq M.toWorld _ _ _ _ p₀ hG (hH.onMenu hr πh)
        (goalContributionReal_zero hζ.ne') (.round s),
      n2WeightCount_eq _ _ _ hM.form πr h s, ← List.sum_toFinset _ M.toWorld.posStates_nodup]
    congr 1
    have hsub : (M.children s).image RoundState.round ⊆ M.toWorld.posStates.toFinset := by
      intro a ha
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ha
      exact List.mem_toFinset.2 (M.toWorld.mem_posStates.2
        (by rw [M.toWorld_weight_round]; exact hΨ c))
    rw [← Finset.sum_subset hsub fun a _ ha => ?_,
      Finset.sum_image fun a _ b _ hab => RoundState.round.inj hab]
    · refine Finset.sum_congr rfl fun c hc => ?_
      have hch := RoundModel.mem_children.1 hc
      have hlt := RoundModel.rank_lt_of_isChild hM.form hch
      rw [ih (M.rank c) (by rw [← hN]; exact hlt) c rfl]
      show goalContributionReal ζ (M.toWorld.importance.weight (.round c) / p₀)
        (H.aimStep M.toRoundForm.toGame _ _ _ (.round s) (.round c)) * _ = _
      rw [M.toWorld_weight_round, hH.aimStep_child hM hS hδ hr πh hch,
        goalContributionReal_eq_rpow ζ (div_pos (hΨ c) hp₀)
          (mul_nonneg hδ0 (RoundModel.aimProb_nonneg hM hr hch))]
    · have h0 : H.aimStep M.toRoundForm.toGame (M.toRoundForm.toGame.weight δ)
          (M.toRoundForm.toProfile πr πh) (.human h) (.round s) a = 0 := by
        by_contra hne
        obtain ⟨c, rfl, hc⟩ := hH.isChild_of_ne_zero hM hδ hr πh s hne
        exact ha (Finset.mem_image_of_mem _ (RoundModel.mem_children.2 hc))
      show goalContributionReal ζ _ (H.aimStep M.toRoundForm.toGame _ _ _ (.round s) a) * _ = _
      rw [h0, goalContributionReal_zero hζ.ne', zero_mul]

/-- **The bridge with volume 1**: if every mass is the reference mass `p₀`, the trajectory count is
the unweighted count of step (g), `V(s) = 1 + ∑_c (a · q_h(c | s))^ζ · V(c)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `F`, `M`, `H`, `h`, `hH`, `hM`, `hS`, `δ`, `hδ`, `hδ0`, `πr`, `hr`,
  `πh`, `p₀`, `ζ`, `hp₀`, `hζ`, `s`: as in `HumanModel.ReadsRound.trajCount_eq_n2WeightCount`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `hΨ`: every mass is `p₀`

The result is the equality of the two counts. -/
theorem HumanModel.ReadsRound.trajCount_eq_n2Count
    (hH : HumanModel.ReadsRound M H h) (hM : M.WF) (hS : M.SingletonGoals) {p₀ ζ : ℝ}
    (hp₀ : 0 < p₀) (hζ : 0 < ζ) (hΨ : ∀ s, M.mass s = p₀) (hδ : δ WaitLaw.none = 1)
    (hδ0 : 0 ≤ δ (WaitLaw.fixed 1)) (hr : IsPolicy M.robotMenu πr)
    (πh : Fin n → St → FinDist ℝ Ah) (s : St) :
    H.trajCount M.toWorld (M.toRoundForm.toGame.weight δ) (M.toRoundForm.toProfile πr πh)
        (.human h) (goalContributionReal ζ) p₀ (.round s)
      = (n2Count (δ (WaitLaw.fixed 1)) ζ).val M πr h s := by
  rw [hH.trajCount_eq_n2WeightCount hM hS (fun t => by rw [hΨ t]; exact hp₀) hδ hδ0 hr πh hp₀ hζ]
  exact n2WeightCount_unit _ ζ hp₀.ne' hM.form hΨ πr h s

end Bridge

end SafeAgents

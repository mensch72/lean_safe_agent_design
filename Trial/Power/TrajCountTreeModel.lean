import SafeAgents.Power.Axioms.CountSMCherry
import SafeAgents.Power.Axioms.OnRound
import Trial.Power.TrajCountRound

/-!
# Trial: the hypotheses of the tree theorems hold on the trees of the Round domain (task 3.2 (b))

The tree theorems of `Trial/Power/TrajCountPower.lean` (`HumanModel.trajCount_tree_real` and its
companions) ask for several things at once: the laws of the form, weights that are not negative,
policies at the draws for every state aimed at, a tree of waypoints, one target at a time, equal
importance of the states reached, and the state goals as goal set.  Here they are shown to hold
together.

* `RoundModel.isNextWaypoint_base`, `RoundModel.waypointReach_round`: in the image of a Round model
  the next waypoints are the starts of rounds in the successors.
* `RoundModel.waypointTree_round`: unique predecessors in the Round model give a tree of waypoints.
* `HumanModel.ReadsRound.oneTargetAt`: Assumption T of the Round model gives `OneTargetAt`.
* `RoundModel.exists_treeHypotheses`: every model of the domain 𝒟₀ (`SingletonTree`) with equal
  masses meets all the hypotheses, and there the count is `n2Count`.
* `cherryHalf_treeHypotheses`: a concrete model, the tree `0 → 1, 2` with the aim probabilities ½.

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the definitions they use are for review.
-/

namespace SafeAgents

variable {n : ℕ} {St Ar Ah Γ F : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-! ## The graph of waypoints of the image -/

/-- **The next waypoints in the image** are the starts of rounds in the successors of the state of
the round.

* `h`: `M.toGame.IsNextWaypoint x a`
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `M`: the Round model
* `x`, `a`: two states of the image (implicit), `h`: `a` is a possible next waypoint of `x`

The result is a successor `c` of the state of `x` with `a = round c`. -/
theorem RoundModel.isNextWaypoint_base (M : RoundModel n St Ar Ah Γ ℝ)
    {x a : RoundState St Ar Ah} (h : M.toRoundForm.toGame.IsNextWaypoint x a) :
    ∃ c, a = .round c ∧ M.IsChild x.base c := by
  induction h with
  | land m hm hw =>
    rcases M.toRoundForm.domQB_isMove_cases hm with ⟨s, ar, rfl, -, -⟩ |
      ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, hv, hl, hc⟩
    · exact absurd hw (by simp [RoundForm.toGame])
    · exact absurd hw (by simp [RoundForm.toGame])
    · obtain ⟨ht, har, hok⟩ := (M.toRoundForm.domQB_validMid_iff s ar as).1 hv
      exact ⟨s', rfl, ht, ar, har, as, ⟨hl, hok⟩, hc⟩
  | pass m a hm hw h ih =>
    rcases M.toRoundForm.domQB_isMove_cases hm with ⟨s, ar, rfl, -, -⟩ |
      ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, -, -, -⟩
    · exact ih
    · exact ih
    · exact absurd hw (by simp [RoundForm.toGame])

/-- the waypoints reached from the start of a round are the starts of rounds in the states reached
in the Round model.

* `h`: `M.toGame.WaypointReach (RoundState.round s) x`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`: as in `RoundModel.isNextWaypoint_base`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `s`, `x`: the state at the start and a state of the image (implicit), `h`: `x` is reached

The result is a state `c` reached from `s` by successors, with `x = round c`. -/
theorem RoundModel.waypointReach_round (M : RoundModel n St Ar Ah Γ ℝ) {s : St}
    {x : RoundState St Ar Ah} (h : M.toRoundForm.toGame.WaypointReach (.round s) x) :
    ∃ c, x = .round c ∧ Relation.ReflTransGen M.IsChild s c := by
  induction h with
  | refl => exact ⟨s, rfl, .refl⟩
  | tail _ hbc ih =>
    obtain ⟨b, rfl, hb⟩ := ih
    obtain ⟨c, rfl, hc⟩ := M.isNextWaypoint_base hbc
    exact ⟨c, rfl, hb.tail hc⟩

/-- **Unique predecessors give a tree of waypoints** in the image.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`: as in `RoundModel.isNextWaypoint_base`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `hU`: no state of `M` is the successor of two states
* `s`: the state at the start

The result is `WaypointTree` at `round s`. -/
theorem RoundModel.waypointTree_round (M : RoundModel n St Ar Ah Γ ℝ) (hU : M.UniqueParent)
    (s : St) : M.toRoundForm.toGame.WaypointTree (.round s) := by
  intro x x' a hx hx' ha ha'
  obtain ⟨c, rfl, -⟩ := M.waypointReach_round hx
  obtain ⟨c', rfl, -⟩ := M.waypointReach_round hx'
  obtain ⟨b, rfl, hb⟩ := M.isNextWaypoint_base ha
  obtain ⟨b', hbb, hb'⟩ := M.isNextWaypoint_base ha'
  cases hbb
  exact congrArg RoundState.round (hU c c' b hb hb')

/-! ## One target at a time -/

/-- **Assumption T of the Round model gives one target at a time in the image**: while the human
aims at a later state, the step towards the next one has the weight of the step while the human aims
at this next state.

* `πh`: an element of `Fin n → St → FinDist ℝ Ah`
* `hδ`, `hr`: `δ WaitLaw.none = 1`; `IsPolicy M.robotMenu πr`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `F`, `M`, `H`, `h`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `hH`: the record reads `M` for `h`
* `hM`, `hS`: the laws of `M`, and one goal for each state
* `δ`: the discount of a waiting time (implicit), `hδ`: no waiting is not discounted
* `πr`: the robot's policy (implicit), `hr`: it is a policy, `πh`: the humans' policies
* `hT`: Assumption T for `πr` and `h`
* `s₀`: the state at the start

The result is `OneTargetAt` at `round s₀`. -/
theorem HumanModel.ReadsRound.oneTargetAt {M : RoundModel n St Ar Ah Γ ℝ}
    {H : HumanModel M.toRoundForm.sig F (RoundState St Ar Ah) (RoundState St Ar Ah) ℝ} {h : Fin n}
    (hH : HumanModel.ReadsRound M H h) (hM : M.WF) (hS : M.SingletonGoals) {δ : WaitLaw ℝ → ℝ}
    (hδ : δ WaitLaw.none = 1) {πr : St → FinDist ℝ Ar} (hr : IsPolicy M.robotMenu πr)
    (πh : Fin n → St → FinDist ℝ Ah) (hT : M.AssumptionT πr h) (s₀ : St) :
    H.OneTargetAt M.toRoundForm.toGame (M.toRoundForm.toGame.weight δ)
      (M.toRoundForm.toProfile πr πh) (.human h) (.round s₀) := by
  intro x a s hx ha has
  obtain ⟨c, rfl, -⟩ := M.waypointReach_round hx
  obtain ⟨b, rfl, hb⟩ := M.isNextWaypoint_base ha
  obtain ⟨t, rfl, ht⟩ := M.waypointReach_round has
  have hcb : M.IsChild c b := hb
  rw [hH.aimStep_child hM hS hδ hr πh hcb]
  obtain ⟨g, hg, hc, hgt⟩ := hH.2 (.round t)
  unfold HumanModel.aimed
  rw [hH.1, hc, M.toRoundForm.toGame_nextWaypointAt hM.form δ hδ hr πh (hM.cond_joint h g hg) c,
    ite_eq_right (by simp [hcb.1]), FinDist.toFinsupp_map, ← hT g hg t (hgt t rfl) c b hcb ht]
  show δ _ * _ = _
  congr 1
  exact Finsupp.mapDomain_apply_of_injective (fun _ _ hab => RoundState.round.inj hab) _ b

/-! ## All hypotheses together -/

/-- **The hypotheses of the tree theorems hold together** on every model of the domain 𝒟₀ (a tree
with one goal `{t}` for each state and Assumption T) whose states have the same mass `p₀`, and there
the weighted trajectory count is the count `n2Count` of step (g).

* `h`: an element of `Fin n`
* `hM`, `hp₀`, `hΨ`, `ha`: `M.SingletonTree`; `0 < p₀`; `∀ (s : St), M.mass s = p₀`; `0 ≤ a`
* `hr`, `hζ`: `IsPolicy M.robotMenu πr`; `0 < ζ`
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `M`: the model, `hM`: it is in 𝒟₀
* `p₀`: the common mass (implicit), `hp₀`: `0 < p₀`, `hΨ`: every state has the mass `p₀`
* `a`: the discount of one round (implicit), `ha`: `0 ≤ a`
* `πr`: the robot's policy (implicit), `hr`: it is a policy, `h`: the human
* `ζ`: the exponent (implicit), `hζ`: `0 < ζ`
* `s`: the state

The result is a world model, a record, weights and a policy with every hypothesis of
`HumanModel.trajCount_tree_real` at the start of a round in `s`, and the value of the count. -/
theorem RoundModel.exists_treeHypotheses (M : RoundModel n St Ar Ah Γ ℝ) (hM : M.SingletonTree)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hΨ : ∀ s, M.mass s = p₀) {a : ℝ} (ha : 0 ≤ a)
    {πr : St → FinDist ℝ Ar} (hr : IsPolicy M.robotMenu πr) (h : Fin n) {ζ : ℝ} (hζ : 0 < ζ)
    (s : St) :
    ∃ (S : GameSig) (W : WorldModel S (RoundState St Ar Ah) ℝ)
      (H : HumanModel S (GoalSet (RoundState St Ar Ah) (RoundState St Ar Ah)
        (RoundState St Ar Ah) ℝ) (RoundState St Ar Ah) (RoundState St Ar Ah) ℝ)
      (w : Move S (RoundState St Ar Ah) → ℝ) (π : Profile S ℝ) (i : S.M),
      W.toEventGameForm.WF ∧ (∀ m, W.toEventGameForm.IsMove m → 0 ≤ w m) ∧
      (∀ b, (H.aimed W.toEventGameForm π i b).IsPolicyAtDraws W.toEventGameForm) ∧
      W.toEventGameForm.WaypointTree (.round s) ∧
      H.OneTargetAt W.toEventGameForm w π i (.round s) ∧
      (∀ b, W.toEventGameForm.WaypointReach (.round s) b → W.importance.weight b = p₀) ∧
      H.goals i = GoalSet.statePoints W p₀ ∧
      H.trajCount W w π i (goalContributionReal ζ) p₀ (.round s) = (n2Count a ζ).val M πr h s := by
  classical
  obtain ⟨hW, hS, hU, hT⟩ := hM
  obtain ⟨H, hHg, hH⟩ := M.exists_readsRound hS fun _ => GoalSet.statePoints M.toWorld p₀
  have hH := hH h
  obtain ⟨δ, hδ, hδ1, hδ0⟩ : ∃ δ : WaitLaw ℝ → ℝ, δ WaitLaw.none = 1 ∧
      δ (WaitLaw.fixed 1) = a ∧ ∀ w, 0 ≤ δ w :=
    ⟨fun w => if w = WaitLaw.none then 1 else a, by simp,
      by simp [WaitLaw.none, WaitLaw.fixed, FinDist.pure], fun w => by
        dsimp only
        split_ifs
        exacts [zero_le_one, ha]⟩
  refine ⟨M.toRoundForm.sig, M.toWorld, H, M.toRoundForm.toGame.weight δ,
    M.toRoundForm.toProfile πr M.toRoundForm.firstHumanPolicy, .human h,
    M.toRoundForm.toGame_wf hW.form, fun m _ => hδ0 _,
    hH.isPolicyAtDraws hW hr M.toRoundForm.firstHumanPolicy_isPolicy, M.waypointTree_round hU s,
    hH.oneTargetAt hW hS hδ hr _ (hT πr hr h) s, fun b hb => ?_, congrFun hHg _, ?_⟩
  · obtain ⟨c, rfl, -⟩ := M.waypointReach_round hb
    rw [M.toWorld_weight_round, hΨ c]
  · rw [← hδ1, hH.trajCount_eq_n2Count hW hS hp₀ hζ hΨ hδ (by rw [hδ1]; exact ha) hr _ s]

/-- **A concrete model with all hypotheses of the tree theorems**: the tree `0 → 1, 2`, where the
human reaches the leaf aimed at with probability ½, with mass 1 for every state, no discount and
`ζ = 2`.  The count at the root is `1 + 1/4 + 1/4 = 3/2`.

It has no parameters; the result is a world model, a record, weights, a policy and a state with
every hypothesis of `HumanModel.trajCount_tree_real`, and the value `3/2` of the count. -/
theorem cherryHalf_treeHypotheses :
    ∃ (S : GameSig) (X : Type) (_ : DecidableEq X) (W : WorldModel S X ℝ)
      (H : HumanModel S (GoalSet X X X ℝ) X X ℝ) (w : Move S X → ℝ) (π : Profile S ℝ) (i : S.M)
      (x₀ : X),
      W.toEventGameForm.WF ∧ (∀ m, W.toEventGameForm.IsMove m → 0 ≤ w m) ∧
      (∀ b, (H.aimed W.toEventGameForm π i b).IsPolicyAtDraws W.toEventGameForm) ∧
      W.toEventGameForm.WaypointTree x₀ ∧ H.OneTargetAt W.toEventGameForm w π i x₀ ∧
      (∀ b, W.toEventGameForm.WaypointReach x₀ b → W.importance.weight b = 1) ∧
      H.goals i = GoalSet.statePoints W 1 ∧
      H.trajCount W w π i (goalContributionReal 2) 1 x₀ = 3 / 2 := by
  have hM : cherryHalf.SingletonTree :=
    FinTree.treeModel_singletonTree fun _ => ⟨by norm_num, by norm_num⟩
  have hΨ : ∀ s, cherryHalf.mass s = 1 :=
    FinTree.weightedModel_mass cherryTree (fun _ => 1 / 2) fun _ => 1
  obtain ⟨S, W, H, w, π, i, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    cherryHalf.exists_treeHypotheses hM one_pos hΨ zero_le_one cherryHalf_policy 0 two_pos 0
  refine ⟨S, _, inferInstance, W, H, w, π, i, _, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  rw [h8, cherryHalf_n2_root, one_mul, Real.rpow_two]
  norm_num

end SafeAgents

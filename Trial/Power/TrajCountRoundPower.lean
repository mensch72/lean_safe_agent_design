import SafeAgents.Power.Axioms.OnRound
import Trial.Power.TrajCountAxioms
import Trial.Power.TrajCountRound

/-!
# Trial: the count of the Round domain realises the weighted trajectory count (task 3.2 (b))

The bridge of `Trial/Power/TrajCountRound.lean`, in the form that the axioms of the EMPO paper read:
the power of the count together with the capabilities of the trajectory goals.

* `RoundModel.roundStep`: the step capability between states of the image, written with the aim
  probabilities of the Round model.
* `RoundModel.exists_trajModel`, `RoundModel.trajPowerAt`: for a model of the Round domain on an
  acyclic graph with one goal `{t}` for each state and positive masses, `lam · ld (n2WeightCount)`
  is the power of the weighted trajectory count (`TrajPowerAt`), with the products of the step
  capabilities as capabilities; one model of the count serves for all states.
* `RoundModel.trajectory_carrier_iff`: the trajectory goals of the image are the lists of starts of
  rounds.
* `HumanModel.ReadsRound.trajCount_split`: the count stays the same if a state is split into two
  with the same future, with the importance and the aim probability shared in proportion; this is
  the axiom of step (g) in place of (I7) (`AxiomG2Split`).

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the definitions are for review.
-/

namespace SafeAgents

variable {n : ℕ} {St Ar Ah Γ : Type}

/-! ## The count of the Round domain as a realised power -/

open Classical in
/-- the step capability on the Round domain, between states of the image: `a` times the aim
probability from the start of a round to the start of a round in a successor, and 0 otherwise (a
device).

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `HumanModel.ReadsRound` (implicit)
* `M`, `πr`, `h`: the Round model, the robot's policy and the human
* `a`: the discount of one round
* the two states of the image

The result is a real number. -/
noncomputable def RoundModel.roundStep (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (a : ℝ) : RoundState St Ar Ah → RoundState St Ar Ah → ℝ
  | .round s, .round c => if M.IsChild s c then a * M.aimProb πr h s c else 0
  | _, _ => 0

/-- **One model of the count for all states**: for a model of the Round domain with one goal `{t}`
for each state and positive masses, one record on the image has the laws, the trajectory goal set,
the capabilities given by the products of the step capabilities, and the count `n2WeightCount`, at
the start of a round in every state.

* `h`: an element of `Fin n`
* `hM`, `hS`, `hΨ`, `ha`: `M.WF`; `M.SingletonGoals`; `∀ (s : St), 0 < M.mass s`; `0 ≤ a`
* `hr`, `hp₀`, `hζ`: `IsPolicy M.robotMenu πr`; `0 < p₀`; `0 < ζ`
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `M`: the model, `hM`: its laws, `hS`: one goal for each state, `hΨ`: every mass is positive
* `a`: the discount of one round (implicit), `ha`: `0 ≤ a`
* `πr`: the robot's policy (implicit), `hr`: it is a policy, `h`: the human
* `p₀`, `ζ`: the reference mass and the exponent (implicit), `hp₀`: `0 < p₀`, `hζ`: `0 < ζ`

The result is a world model, a record, weights, a policy and a human with these properties. -/
theorem RoundModel.exists_trajModel [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
    (M : RoundModel n St Ar Ah Γ ℝ) (hM : M.WF) (hS : M.SingletonGoals) (hΨ : ∀ s, 0 < M.mass s)
    {a : ℝ} (ha : 0 ≤ a) {πr : St → FinDist ℝ Ar} (hr : IsPolicy M.robotMenu πr) (h : Fin n)
    {p₀ ζ : ℝ} (hp₀ : 0 < p₀) (hζ : 0 < ζ) :
    ∃ (S : GameSig) (W : WorldModel S (RoundState St Ar Ah) ℝ)
      (H : HumanModel S (GoalSet (List (RoundState St Ar Ah)) (RoundState St Ar Ah)
        (RoundState St Ar Ah) ℝ) (RoundState St Ar Ah) (RoundState St Ar Ah) ℝ)
      (w : Move S (RoundState St Ar Ah) → ℝ) (π : Profile S ℝ) (i : S.M),
      W.toEventGameForm.WF ∧ (∀ m, W.toEventGameForm.IsMove m → 0 ≤ w m) ∧
      (∀ b, (H.aimed W.toEventGameForm π i b).IsPolicyAtDraws W.toEventGameForm) ∧
      GoalSet.trajectory M.toWorld (fun s y => decide (y = s)) p₀ =
        GoalSet.trajectory W (fun s y => decide (y = s)) p₀ ∧
      H.goals i = GoalSet.trajectory W (fun s y => decide (y = s)) p₀ ∧
      ∀ s, (∀ l, (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).carrier l →
          pathWeight (M.roundStep πr h a) (.round s) l =
            H.cap W.toEventGameForm w π i (fun _ _ => 0) l (.round s)) ∧
        H.trajCount W w π i (goalContributionReal ζ) p₀ (.round s) =
          (n2WeightCount a ζ p₀).val M πr h s := by
  classical
  obtain ⟨H, hHg, hH⟩ := M.exists_readsRound hS
    fun _ => GoalSet.trajectory M.toWorld (fun s y => decide (y = s)) p₀
  have hH := hH h
  obtain ⟨δ, hδ, hδ1, hδ0⟩ : ∃ δ : WaitLaw ℝ → ℝ, δ WaitLaw.none = 1 ∧
      δ (WaitLaw.fixed 1) = a ∧ ∀ w, 0 ≤ δ w :=
    ⟨fun w => if w = WaitLaw.none then 1 else a, by simp,
      by simp [WaitLaw.none, WaitLaw.fixed, FinDist.pure], fun w => by
        dsimp only
        split_ifs
        exacts [zero_le_one, ha]⟩
  have hG := M.toRoundForm.toGame_wf hM.form
  have hσ := hH.isPolicyAtDraws hM hr M.toRoundForm.firstHumanPolicy_isPolicy
  refine ⟨M.toRoundForm.sig, M.toWorld, H, M.toRoundForm.toGame.weight δ,
    M.toRoundForm.toProfile πr M.toRoundForm.firstHumanPolicy, .human h, hG,
    fun m _ => hδ0 _, hσ, rfl, congrFun hHg _, fun s => ⟨fun l hl => ?_, ?_⟩⟩
  · rw [H.cap_eq_pathWeight M.toWorld _ _ _ p₀ hG.rank_lt (fun b => (hσ b).onMenu)
      (congrFun hHg _) hl]
    clear hl
    induction l generalizing s with
    | nil => rfl
    | cons y l ih =>
      show _ * _ = _ * _
      by_cases hy : ∃ c, y = .round c ∧ M.IsChild s c
      · obtain ⟨c, rfl, hc⟩ := hy
        have h1 := hH.aimStep_child hM hS hδ hr M.toRoundForm.firstHumanPolicy hc
        rw [ih c]
        congr 1
        exact (ite_eq_left hc).trans (by rw [← hδ1]; exact h1.symm)
      · have h0 : H.aimStep M.toWorld.toEventGameForm (M.toRoundForm.toGame.weight δ)
            (M.toRoundForm.toProfile πr M.toRoundForm.firstHumanPolicy) (.human h) (.round s) y
              = 0 := by
          by_contra hne
          exact hy (hH.isChild_of_ne_zero hM hδ hr _ s hne)
        have h0' : M.roundStep πr h a (.round s) y = 0 := by
          cases y with
          | round c => exact ite_eq_right fun hc => hy ⟨c, rfl, hc⟩
          | mid _ _ _ => rfl
        rw [h0, h0', zero_mul, zero_mul]
  · rw [← hδ1, hH.trajCount_eq_n2WeightCount hM hS hΨ hδ (by rw [hδ1]; exact ha) hr _ hp₀ hζ s]

/-- **The count of the Round domain is realised**: for a model of the Round domain with one goal
`{t}` for each state and positive masses, the trajectory goals of the image have the capabilities
given by the products of the step capabilities, and the power is the scaled logarithm of
`n2WeightCount`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `M`,
  `hM`, `hS`, `hΨ`, `a`, `ha`, `πr`, `hr`, `h`, `p₀`, `ζ`, `hp₀`, `hζ`: as in
  `RoundModel.exists_trajModel`
* `lam`: the scale factor
* `s`: the state

The result is `TrajPowerAt` for the trajectory goal set of the image. -/
theorem RoundModel.trajPowerAt [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
    (M : RoundModel n St Ar Ah Γ ℝ) (hM : M.WF) (hS : M.SingletonGoals) (hΨ : ∀ s, 0 < M.mass s)
    {a : ℝ} (ha : 0 ≤ a) {πr : St → FinDist ℝ Ar} (hr : IsPolicy M.robotMenu πr) (h : Fin n)
    {p₀ ζ : ℝ} (hp₀ : 0 < p₀) (hζ : 0 < ζ) (lam : ℝ) (s : St) :
    TrajPowerAt (GoalSet.trajectory M.toWorld (fun s y => decide (y = s)) p₀) lam ζ
      (pathWeight (M.roundStep πr h a) (.round s))
      (lam * Real.logb 2 ((n2WeightCount a ζ p₀).val M πr h s)) := by
  obtain ⟨S, W, H, w, π, i, h1, h2, h3, h4, h5, h6⟩ :=
    M.exists_trajModel hM hS hΨ ha hr h hp₀ hζ
  exact ⟨S, W, H, w, π, i, p₀, .round s, hp₀, h1, h2, h3, h4, h5.trans h4.symm,
    fun l hl => (h6 s).1 l (h4 ▸ hl), by rw [(h6 s).2]⟩

/-- the trajectory goal set reads the importance of the world only.

* `h`: `W.importance (WaitLaw ℝ) = W'.importance (WaitLaw ℝ)`
* `S`, `S'`, `X`: the signatures and the states
* `W`, `W'`: two world models on the same states, `h`: they have the same importance
* `cell`, `p₀`: the cells and the reference mass

The result is the equality of the two trajectory goal sets. -/
theorem GoalSet.trajectory_eq_of_importance {S S' : GameSig} {X : Type} {W : WorldModel S X ℝ}
    {W' : WorldModel S' X ℝ} (h : W.importance = W'.importance) (cell : X → X → Bool) (p₀ : ℝ) :
    GoalSet.trajectory W cell p₀ = GoalSet.trajectory W' cell p₀ := by
  unfold GoalSet.trajectory
  rw [h]

/-- the trajectory goals at the finest resolution are the lists of states of positive importance.

* `[DecidableEq X]`: equality in `X` can be decided
* `S`, `X`: the signature and the states, `[DecidableEq X]`: their equality is decidable
* `W`, `p₀`: the world model and the reference mass
* `l`: a list of states

The result is that equivalence. -/
theorem GoalSet.trajectory_carrier_iff {S : GameSig} {X : Type} [DecidableEq X]
    (W : WorldModel S X ℝ) (p₀ : ℝ) (l : List X) :
    (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).carrier l ↔
      ∀ a ∈ l, 0 < W.importance.weight a := Iff.rfl

/-- the states of positive importance of the image are the starts of rounds, if every mass is
positive.

* `hΨ`: `∀ (s : St), 0 < M.mass s`
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `M`: the model, `hΨ`: every mass is positive
* `x`: a state of the image

The result is `0 < Ψ({x}) ↔ ∃ s, x = round s`. -/
theorem RoundModel.toWorld_weight_pos_iff [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
    (M : RoundModel n St Ar Ah Γ ℝ) (hΨ : ∀ s, 0 < M.mass s) (x : RoundState St Ar Ah) :
    0 < M.toWorld.importance.weight x ↔ ∃ s, x = .round s := by
  constructor
  · intro hx
    rw [← FinDist.toFinsupp_apply] at hx
    have hm : x ∈ (Finsupp.mapDomain RoundState.round M.weight.toFinsupp).support := by
      refine Finsupp.mem_support_iff.2 ?_
      have h1 : (M.weight.map RoundState.round).toFinsupp x ≠ 0 := hx.ne'
      rwa [FinDist.toFinsupp_map] at h1
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
    exact ⟨s, hs.symm⟩
  · rintro ⟨s, rfl⟩
    rw [M.toWorld_weight_round]
    exact hΨ s

/-- the trajectory goals of the image are the lists of starts of rounds, if every mass is positive.

* `hΨ`: `∀ (s : St), 0 < M.mass s`
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `HumanModel.ReadsRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `M`: the model, `hΨ`: every mass is positive
* `p₀`, `l`: the reference mass and a list of states of the image

The result is that equivalence. -/
theorem RoundModel.trajectory_carrier_iff [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
    (M : RoundModel n St Ar Ah Γ ℝ) (hΨ : ∀ s, 0 < M.mass s) (p₀ : ℝ)
    (l : List (RoundState St Ar Ah)) :
    (GoalSet.trajectory M.toWorld (fun s y => decide (y = s)) p₀).carrier l ↔
      ∀ a ∈ l, ∃ s, a = .round s := by
  rw [GoalSet.trajectory_carrier_iff]
  exact forall_congr' fun a => forall_congr' fun _ => M.toWorld_weight_pos_iff hΨ a

/-! ## The splitting of a state -/

/-- **The splitting of a state**, for the weighted trajectory count: let a successor have the
importance `p₁ + p₂`, the aim probability `q` and the count `x`.  If it is replaced by two
successors of importance `p₁` and `p₂` with the same count `x`, and the aim probability is shared in
proportion to the importance, the count stays the same.  It is the axiom `AxiomG2Split` of step (g),
read for the weighted trajectory count of the image.

* `hA`, `hA'`, `hδ`, `hδ0`: `Adm weightedDagDomain M πr`; `Adm weightedDagDomain M' πr'`; `δ
  WaitLaw.none = 1`; `0 ≤ δ (WaitLaw.fixed 1)`
* `hp₀`, `hζ`, `h₁`, `h₂`: `0 < p₀`; `0 < ζ`; `0 < p₁`; `0 < p₂`
* `hp`, `hq`, `hq1`: `p₁ + p₂ ≤ 1`; `0 < q`; `q ≤ 1`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `F`, `M`, `H`, `h`: the first model with its record and human
  (implicit), as in `HumanModel.ReadsRound`
* `n'`, `St'`, `Ar'`, `Ah'`, `Γ'`, `F'`, `M'`, `H'`, `h'`: the same for the second model (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[DecidableEq St']`,
  `[DecidableEq Ar']`, `[DecidableEq Ah']`: decidable equality
* `hH`, `hH'`: the records read the models
* `πr`, `πr'`: the robot's policies (implicit), `hA`, `hA'`: the models are in the domain 𝒟₂
  (acyclic, one goal for each state, masses in `(0, 1]`) and the policies are policies
* `δ`: the discount of a waiting time (implicit), `hδ`: no waiting is not discounted, `hδ0`: the
  discount of one round is not negative
* `πh`, `πh'`: the humans' policies, which do not matter
* `p₀`, `ζ`: the reference mass and the exponent (implicit), `hp₀`: `0 < p₀`, `hζ`: `0 < ζ`
* `s`, `s'`: the two states (implicit)
* `m`: the other successors with importance, aim probability and count (implicit)
* `p₁`, `p₂`, `q`, `x`: as above (implicit), with their bounds `h₁`, `h₂`, `hp`, `hq`, `hq1`
* `hm`, `hm'`: the successors of `s` and of `s'`

The result is the equality of the two counts. -/
theorem HumanModel.ReadsRound.trajCount_split {n n' : ℕ} {St Ar Ah Γ F St' Ar' Ah' Γ' F' : Type}
    [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] [DecidableEq St'] [DecidableEq Ar']
    [DecidableEq Ah'] {M : RoundModel n St Ar Ah Γ ℝ} {M' : RoundModel n' St' Ar' Ah' Γ' ℝ}
    {H : HumanModel M.toRoundForm.sig F (RoundState St Ar Ah) (RoundState St Ar Ah) ℝ}
    {H' : HumanModel M'.toRoundForm.sig F' (RoundState St' Ar' Ah') (RoundState St' Ar' Ah') ℝ}
    {h : Fin n} {h' : Fin n'} (hH : HumanModel.ReadsRound M H h)
    (hH' : HumanModel.ReadsRound M' H' h') {πr : St → FinDist ℝ Ar} {πr' : St' → FinDist ℝ Ar'}
    (hA : Adm weightedDagDomain M πr) (hA' : Adm weightedDagDomain M' πr') {δ : WaitLaw ℝ → ℝ}
    (hδ : δ WaitLaw.none = 1) (hδ0 : 0 ≤ δ (WaitLaw.fixed 1)) (πh : Fin n → St → FinDist ℝ Ah)
    (πh' : Fin n' → St' → FinDist ℝ Ah') {p₀ ζ : ℝ} (hp₀ : 0 < p₀) (hζ : 0 < ζ) {s : St} {s' : St'}
    {m : Multiset (ℝ × ℝ × ℝ)} {p₁ p₂ q x : ℝ} (h₁ : 0 < p₁) (h₂ : 0 < p₂) (hp : p₁ + p₂ ≤ 1)
    (hq : 0 < q) (hq1 : q ≤ 1)
    (hm : childTriples (n2WeightCount (δ (WaitLaw.fixed 1)) ζ p₀) M πr h s = (p₁ + p₂, q, x) ::ₘ m)
    (hm' : childTriples (n2WeightCount (δ (WaitLaw.fixed 1)) ζ p₀) M' πr' h' s' =
      (p₁, q * p₁ / (p₁ + p₂), x) ::ₘ (p₂, q * p₂ / (p₁ + p₂), x) ::ₘ m) :
    H.trajCount M.toWorld (M.toRoundForm.toGame.weight δ) (M.toRoundForm.toProfile πr πh)
        (.human h) (goalContributionReal ζ) p₀ (.round s)
      = H'.trajCount M'.toWorld (M'.toRoundForm.toGame.weight δ)
        (M'.toRoundForm.toProfile πr' πh') (.human h') (goalContributionReal ζ) p₀ (.round s') := by
  rw [hH.trajCount_eq_n2WeightCount hA.1.1.1 hA.1.1.2.1 (fun t => (hA.1.2 t).1) hδ hδ0 hA.2 πh hp₀
      hζ, hH'.trajCount_eq_n2WeightCount hA'.1.1.1 hA'.1.1.2.1 (fun t => (hA'.1.2 t).1) hδ hδ0 hA'.2
      πh' hp₀ hζ]
  exact n2WeightCount_split hδ0 hp₀ m p₁ p₂ q x _ _ h₁ h₂ hp hq hq1
    ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hA, hm, rfl⟩
    ⟨n', St', Ar', Ah', Γ', M', πr', h', s', hA', hm', rfl⟩

end SafeAgents

import Trial.Power.TrajCountGoalAxioms

/-!
# Trial: the axioms of the EMPO paper for the weighted trajectory count (task 3.2 (b))

By the agreement theorem the scaled logarithm of the weighted trajectory count is the EMPO paper's
individual power of the trajectory goal set, whose goals have volumes.  `TrajPowerAt` is the
relation "this power is realised with these capabilities".  The verdicts, axiom by axiom:

* **(I1)** fails as printed (`not_TrajPowerNeutral`); in its place `TrajPowerAt.eq_of_volume`: a
  one-to-one renaming of the goals that keeps volume and capability does not change the power, nor
  do further goals of capability 0.
* **(I2)** holds: `TrajPowerAt.lt_of_le` (strictly increasing), `TrajPowerAt.continuous_entry`.
* **(I3)** holds: `TrajPowerAt.lt_iff_of_eq`.
* **(I4)** holds: the hypothesis `h0` of `TrajPowerAt.eq_of_volume`.
* **(I5)** fails as printed (`not_TrajPowerTransfer`); in its place `TrajPowerAt.lt_of_transfer`: a
  transfer to a goal with at least the same density of capability `C(g)/μ(g)` raises power.
* **(I6)**: that every capability is scaled has no instance (`TrajPowerAt.factor_eq_one`), since the
  empty trajectory is always attained.  The reading (I6n), which scales the capabilities below 1,
  fails (`not_TrajPowerScale`), as for the paper's own formula; in its place
  `TrajPowerAt.lt_of_scale`, where the same goals are left out of the scaling in both profiles.
* **(I7)** fails (`not_TrajPowerProduct`).

The refutations are in `Trial/Power/TrajCountAxiomsNot.lean`.

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the definition `TrajPowerAt` is for review.
-/

namespace SafeAgents

variable {X X' : Type}

/-! ## The capabilities of the trajectory goals -/

/-- **The capability of a trajectory goal is the product of the step capabilities**: for a goal
`l = [x₁, …, xₙ]` of states of positive importance, `C(l)(x) = q_h(x₁ | x) ⋯ q_h(xₙ | xₙ₋₁)`, with
the boundary values 0.

* `hl`: `∀ a ∈ l, 0 < (W.importance (WaitLaw K)).weight a`
* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X]`: the scalars with an order, and decidable
  equality of states
* `H`, `W`, `w`, `π`, `h`, `p₀`: as in `HumanModel.trajCount`
* `hG`, `hσ`: the rank law, and aimed policies on the menus
* `hH`: the goal set of `h` is the trajectory goal set at the finest resolution
* `l`: the goal (implicit), `hl`: its states have positive importance
* `x`: the start

The result is that equation (`pathWeight`). -/
theorem HumanModel.cap_eq_pathWeight {S : GameSig} {K : Type} [Field K] [LinearOrder K]
    [DecidableEq X] (H : HumanModel S (GoalSet (List X) X X K) X X K) (W : WorldModel S X K)
    (w : Move S X → K) (π : Profile S K) (h : S.M) (p₀ : K) (hG : W.toEventGameForm.RankLaw)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm)
    (hH : H.goals h = GoalSet.trajectory W (fun s y => decide (y = s)) p₀) {l : List X}
    (hl : ∀ a ∈ l, 0 < W.importance.weight a) (x : X) :
    H.cap W.toEventGameForm w π h (fun _ _ => 0) l x
      = pathWeight (H.aimStep W.toEventGameForm w π h) x l := by
  rw [H.cap_trajectory W w π h p₀ hH]
  exact (H.trajContribution_eq_pathWeight W w π h (fun _ c => c) p₀ hG hσ (P := fun _ => True)
    (Q := fun _ => True) trivial (fun _ _ _ _ => trivial) (fun _ _ => trivial) trivial
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) rfl (fun _ _ _ _ _ _ _ _ => rfl) l hl x).2.2

/-- a path of nonzero weight visits every state once, for a kernel that lowers the rank.

* `[Semiring K]`: `K` is a semiring
* `hk`: `∀ (x a : α), k x a ≠ 0 → rank a < rank x`
* `α`, `K`: the states and the scalars, `[Semiring K]`: the scalars form a semiring
* `rank`, `k`: the rank and the weights of the steps (implicit), `hk`: a step of nonzero weight
  lowers the rank
* `l`, `x`: the path and its start
* `h`: the weight of the path is not 0

The result is that `l` has no repetition and that its states have a lower rank than `x`. -/
theorem nodup_of_pathWeight_ne_zero {α K : Type} [Semiring K] {rank : α → ℕ} {k : α → α → K}
    (hk : ∀ x a, k x a ≠ 0 → rank a < rank x) :
    ∀ (l : List α) (x : α), pathWeight k x l ≠ 0 → l.Nodup ∧ ∀ a ∈ l, rank a < rank x
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | a :: l, x, h => by
    have h1 := hk x a (left_ne_zero_of_mul h)
    obtain ⟨hn, hr⟩ := nodup_of_pathWeight_ne_zero hk l a (right_ne_zero_of_mul h)
    refine ⟨List.nodup_cons.2 ⟨fun ha => (hr a ha).false, hn⟩, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · exact (hr b hb).trans h1

/-! ## The axioms for the weighted trajectory count -/

/-- **The power `I_h = lam · ld V_h` of the weighted trajectory count, as far as models realise
it**: in some lawful model, for some record, policy, human and state, the trajectory goal set at the
finest resolution is `𝒢`, its goals have the capabilities `C`, and `i` is the scaled logarithm of
the weighted trajectory count.  It is the relation `IPAt` of the Round domain, read for the goal set
of the count: the capabilities are given goal by goal, since the goals have volumes.

* `[DecidableEq X]`: equality in `X` can be decided
* `X`: the states, `[DecidableEq X]`: their equality is decidable
* `𝒢`: the goal set (the lists of states of positive importance, with their volumes)
* `lam`, `ζ`: the scale factor and the exponent
* `C`: the capability of each goal
* `i`: the value of power

The result is a proposition. -/
def TrajPowerAt [DecidableEq X] (𝒢 : GoalSet (List X) X X ℝ) (lam ζ : ℝ) (C : List X → ℝ)
    (i : ℝ) : Prop :=
  ∃ (S : GameSig) (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet (List X) X X ℝ) X X ℝ)
    (w : Move S X → ℝ) (π : Profile S ℝ) (h : S.M) (p₀ : ℝ) (x : X),
    0 < p₀ ∧ W.toEventGameForm.WF ∧ (∀ m, W.toEventGameForm.IsMove m → 0 ≤ w m) ∧
    (∀ a, (H.aimed W.toEventGameForm π h a).IsPolicyAtDraws W.toEventGameForm) ∧
    𝒢 = GoalSet.trajectory W (fun s y => decide (y = s)) p₀ ∧ H.goals h = 𝒢 ∧
    (∀ l, 𝒢.carrier l → C l = H.cap W.toEventGameForm w π h (fun _ _ => 0) l x) ∧
    i = lam * Real.logb 2 (H.trajCount W w π h (goalContributionReal ζ) p₀ x)

section Count

variable [DecidableEq X] [DecidableEq X'] {𝒢 : GoalSet (List X) X X ℝ} {lam ζ : ℝ}

/-- **The agreement theorem, for the realised power**: it is the EMPO paper's individual power of
the goal set with its volumes; the volumes are positive, the capabilities are not negative, and a
goal of capability other than 0 has no repeated state.

* `h`: `TrajPowerAt 𝒢 lam ζ C i`
* `X`, `[DecidableEq X]`, `𝒢`, `lam`, `ζ`: as in `TrajPowerAt` (implicit)
* `hζ`: `0 < ζ`
* `C`, `i`: the capabilities and the value of power (implicit), `h`: they are realised

The result is the conjunction of these statements. -/
theorem TrajPowerAt.facts (hζ : 0 < ζ) {C : List X → ℝ} {i : ℝ} (h : TrajPowerAt 𝒢 lam ζ C i) :
    𝒢.IsIndividualPowerReal lam ζ C i ∧ (∀ l, 𝒢.carrier l → 0 < 𝒢.volume l) ∧
      (∀ l, 𝒢.carrier l → 0 ≤ C l) ∧ ∀ l, 𝒢.carrier l → C l ≠ 0 → l.Nodup := by
  obtain ⟨S, W, H, w, π, h, p₀, x, hp₀, hW, hw, hσ, h𝒢, hH, hC, rfl⟩ := h
  subst h𝒢
  have hcap := fun l (hl : ∀ a ∈ l, 0 < W.importance.weight a) =>
    H.cap_eq_pathWeight W w π h p₀ hW.rank_lt (fun a => (hσ a).onMenu) hH hl x
  refine ⟨⟨_, GoalFamily.HasIntegral.congr (H.trajCount_isPowerCountReal W w π h hp₀ hζ hW hw hσ hH
      x) fun l hl => by rw [hC l hl], one_pos.trans_le (H.one_le_trajCount_real W w π h hp₀ hζ hW hw
      hσ x), rfl⟩, (GoalSet.trajectory_wf W _ hp₀).volume_pos, fun l hl => ?_, fun l hl hne => ?_⟩
  · rw [hC l hl, H.cap_trajectory W w π h p₀ hH]
    exact (H.trajContribution_eq_pathWeight W w π h (fun _ c => c) p₀ hW.rank_lt
      (fun a => (hσ a).onMenu) (P := fun _ => True) (Q := fun c => 0 ≤ c) trivial
      (fun _ _ _ _ => trivial) (fun _ _ => trivial) zero_le_one (fun _ _ => mul_nonneg)
      (fun x a => H.aimStep_nonneg hW hw π h x a (hσ a)) rfl
      (fun _ _ _ _ _ _ _ _ => rfl) l hl x).2.1
  · rw [hC l hl, hcap l hl] at hne
    exact (nodup_of_pathWeight_ne_zero (rank := W.rank) (fun y a hy =>
      W.toEventGameForm.nextWaypointAt_rank_lt hW.rank_lt w _ (hσ a).onMenu y a hy) l x hne).1

/-- **In place of (I1), and (I4)**, for the weighted trajectory count: a one-to-one renaming of the
trajectory goals that keeps volume and capability does not change the power, nor do further goals of
capability 0 in the second situation.  Every goal of the first situation needs a partner in the
second, also a goal of capability 0.  Axiom (I1) as
printed reads the capabilities alone, and fails (`not_TrajPowerNeutral`).

* `hζ`, `h`, `h'`: `0 < ζ`; `TrajPowerAt 𝒢 lam ζ C i`; `TrajPowerAt 𝒢' lam ζ C' i'`
* `X`, `X'`, `[DecidableEq X]`, `[DecidableEq X']`: the states of the two situations (implicit),
  whose equality is decidable
* `𝒢`, `𝒢'`, `lam`, `ζ`: the two goal sets, the scale factor and the exponent (implicit), `hζ`:
  `0 < ζ`
* `C`, `C'`, `i`, `i'`: the capabilities and the powers (implicit), `h`, `h'`: they are realised
* `f`, `hf`, `hinj`, `h0`: a correspondence of the goals that keeps volume and capability, takes
  different goals to different goals, and misses only goals of capability 0

The result is `i = i'`. -/
theorem TrajPowerAt.eq_of_volume {𝒢' : GoalSet (List X') X' X' ℝ} (hζ : 0 < ζ)
    {C : List X → ℝ} {C' : List X' → ℝ} {i i' : ℝ} (h : TrajPowerAt 𝒢 lam ζ C i)
    (h' : TrajPowerAt 𝒢' lam ζ C' i') (f : List X → List X')
    (hf : ∀ g, 𝒢.carrier g → 𝒢'.carrier (f g) ∧ 𝒢'.volume (f g) = 𝒢.volume g ∧ C' (f g) = C g)
    (hinj : ∀ g₁ g₂, 𝒢.carrier g₁ → 𝒢.carrier g₂ → f g₁ = f g₂ → g₁ = g₂)
    (h0 : ∀ g', 𝒢'.carrier g' → (∀ g, 𝒢.carrier g → f g ≠ g') → C' g' = 0) : i = i' :=
  (h.facts hζ).1.eq_of_volume hζ (h'.facts hζ).1 f hf hinj h0

/-- **(I2), monotonicity**, for the weighted trajectory count: if the capability of no trajectory
goal falls and that of one rises, power rises.

* `h`, `h'`: `TrajPowerAt 𝒢 lam ζ C i`; `TrajPowerAt 𝒢 lam ζ C' i'`
* `X`, `[DecidableEq X]`, `𝒢`, `lam`, `ζ`: as in `TrajPowerAt` (implicit)
* `hlam`, `hζ`: `0 < lam`, `0 < ζ`
* `C`, `C'`, `i`, `i'`: the capabilities and the powers (implicit), `h`, `h'`: they are realised
* `hle`, `hlt`: no goal has less capability in `C'`, and some goal has more

The result is `i < i'`. -/
theorem TrajPowerAt.lt_of_le (hlam : 0 < lam) (hζ : 0 < ζ) {C C' : List X → ℝ} {i i' : ℝ}
    (h : TrajPowerAt 𝒢 lam ζ C i) (h' : TrajPowerAt 𝒢 lam ζ C' i')
    (hle : ∀ g, 𝒢.carrier g → C g ≤ C' g) (hlt : ∃ g, 𝒢.carrier g ∧ C g < C' g) : i < i' :=
  (h.facts hζ).1.lt_of_le hlam hζ (h.facts hζ).2.1 (h'.facts hζ).1 (h.facts hζ).2.2.1 hle hlt

/-- **(I2), continuity**, for the weighted trajectory count: power is continuous in the capability
of one trajectory goal while the others stay.

* `hζ`, `h`, `hg`, `hε`: `0 < ζ`; `TrajPowerAt 𝒢 lam ζ C i`; `𝒢.carrier g₀`; `0 < ε`
* `X`, `[DecidableEq X]`, `𝒢`, `lam`, `ζ`: as in `TrajPowerAt` (implicit), `hζ`: `0 < ζ`
* `C`, `i`: the capabilities and the power (implicit), `h`: they are realised
* `g₀`: the goal (implicit), `hg`: it is a trajectory goal
* `ε`: the tolerance (implicit), `hε`: `0 < ε`

The result is a `δ > 0` such that, in every realised situation in which only the capability of `g₀`
differs, and by less than `δ`, power differs by less than `ε`. -/
theorem TrajPowerAt.continuous_entry (hζ : 0 < ζ) {C : List X → ℝ} {i : ℝ}
    (h : TrajPowerAt 𝒢 lam ζ C i) {g₀ : List X} (hg : 𝒢.carrier g₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (C' : List X → ℝ) (i' : ℝ), TrajPowerAt 𝒢 lam ζ C' i' →
      (∀ g, 𝒢.carrier g → g ≠ g₀ → C' g = C g) → |C' g₀ - C g₀| < δ → |i' - i| < ε := by
  obtain ⟨δ, hδ, hd⟩ := (h.facts hζ).1.continuous_entry hζ hg hε
  exact ⟨δ, hδ, fun C' i' h' => hd C' i' (h'.facts hζ).1⟩

/-- **(I3)** for the weighted trajectory count: a goal on which two profiles agree does not matter
for their order.

* `h₁`, `h₂`, `k₁`, `k₂`: `TrajPowerAt 𝒢 lam ζ C₁ i₁`; `TrajPowerAt 𝒢 lam ζ C₂ i₂`; `TrajPowerAt 𝒢
  lam ζ D₁ j₁`; `TrajPowerAt 𝒢 lam ζ D₂ j₂`
* `hC`, `hD`: `C₁ g₀ = C₂ g₀`; `D₁ g₀ = D₂ g₀`
* `X`, `[DecidableEq X]`, `𝒢`, `lam`, `ζ`, `hlam`, `hζ`: as in `TrajPowerAt.lt_of_le`
* `C₁`, `C₂`, `D₁`, `D₂`, `i₁`, `i₂`, `j₁`, `j₂`: four profiles and their powers (implicit), `h₁`,
  `h₂`, `k₁`, `k₂`: they are realised
* `g₀`: the goal, `hC`, `hD`: `C₁` agrees there with `C₂`, and `D₁` with `D₂`
* `ho`: at every other goal `D₁` is `C₁` and `D₂` is `C₂`

The result is `i₁ < i₂ ↔ j₁ < j₂`. -/
theorem TrajPowerAt.lt_iff_of_eq (hlam : 0 < lam) (hζ : 0 < ζ) {C₁ C₂ D₁ D₂ : List X → ℝ}
    {i₁ i₂ j₁ j₂ : ℝ} (h₁ : TrajPowerAt 𝒢 lam ζ C₁ i₁) (h₂ : TrajPowerAt 𝒢 lam ζ C₂ i₂)
    (k₁ : TrajPowerAt 𝒢 lam ζ D₁ j₁) (k₂ : TrajPowerAt 𝒢 lam ζ D₂ j₂) (g₀ : List X)
    (hC : C₁ g₀ = C₂ g₀) (hD : D₁ g₀ = D₂ g₀)
    (ho : ∀ g, 𝒢.carrier g → g ≠ g₀ → D₁ g = C₁ g ∧ D₂ g = C₂ g) : i₁ < i₂ ↔ j₁ < j₂ :=
  GoalSet.IsIndividualPowerReal.lt_iff_of_terms hlam (h₁.facts hζ).1 (h₂.facts hζ).1
    (k₁.facts hζ).1 (k₂.facts hζ).1 one_pos fun g hg => by
      by_cases hg₀ : g = g₀
      · rw [hg₀, hC, hD, sub_self, sub_self, mul_zero]
      · rw [(ho g hg hg₀).1, (ho g hg hg₀).2, one_mul]

/-- **In place of (I5)**, for the weighted trajectory count: a transfer of capability from a goal to
one with at least the same density of capability `C(g)/μ(g)` raises power, for `ζ > 1`.  For goals
of equal volume this is (I5) as printed.

* `hζ`, `h`, `h'`, `hg`: `1 < ζ`; `TrajPowerAt 𝒢 lam ζ C i`; `TrajPowerAt 𝒢 lam ζ C' i'`; `𝒢.carrier
  g`
* `hg'`, `hne`, `hδ`: `𝒢.carrier g'`; `g ≠ g'`; `0 < δ`
* `X`, `[DecidableEq X]`, `𝒢`, `lam`, `ζ`: as in `TrajPowerAt` (implicit)
* `hlam`: `0 < lam`, `hζ`: `1 < ζ`
* `C`, `C'`, `i`, `i'`: the capabilities and the powers (implicit), `h`, `h'`: they are realised
* `g`, `g'`: the goal that gives and the goal that receives (implicit), `hg`, `hg'`: they are
  trajectory goals, `hne`: they differ
* `δ`: the transfer (implicit), `hδ`: `0 < δ`
* `hd`: the density at `g` is at most the density at `g'`
* `he`, `he'`, `ho`: the capabilities after the transfer

The result is `i < i'`. -/
theorem TrajPowerAt.lt_of_transfer (hlam : 0 < lam) (hζ : 1 < ζ) {C C' : List X → ℝ} {i i' : ℝ}
    (h : TrajPowerAt 𝒢 lam ζ C i) (h' : TrajPowerAt 𝒢 lam ζ C' i') {g g' : List X}
    (hg : 𝒢.carrier g) (hg' : 𝒢.carrier g') (hne : g ≠ g') {δ : ℝ} (hδ : 0 < δ)
    (hd : C g / 𝒢.volume g ≤ C g' / 𝒢.volume g') (he : C' g = C g - δ) (he' : C' g' = C g' + δ)
    (ho : ∀ l, 𝒢.carrier l → l ≠ g → l ≠ g' → C' l = C l) : i < i' :=
  have hζ0 := one_pos.trans hζ
  (h.facts hζ0).1.lt_of_transfer hlam (h.facts hζ0).2.1 hζ (h'.facts hζ0).1 (h.facts hζ0).2.2.1
    (h'.facts hζ0).2.2.1 hg hg' hne hδ hd he he' ho

/-- the empty trajectory is a goal, and it is always attained.

* `h`: `TrajPowerAt 𝒢 lam ζ C i`
* `X`, `[DecidableEq X]`, `𝒢`, `lam`, `ζ`: as in `TrajPowerAt` (implicit)
* `C`, `i`: the capabilities and the power (implicit), `h`: they are realised

The result is that `[]` is a goal of capability 1. -/
theorem TrajPowerAt.capability_nil {C : List X → ℝ} {i : ℝ} (h : TrajPowerAt 𝒢 lam ζ C i) :
    𝒢.carrier [] ∧ C [] = 1 := by
  obtain ⟨S, W, H, w, π, h, p₀, x, hp₀, hW, hw, hσ, h𝒢, hH, hC, rfl⟩ := h
  subst h𝒢
  have h0 : ∀ a ∈ ([] : List X), 0 < W.importance.weight a := fun a ha => by simp at ha
  exact ⟨h0, (hC [] h0).trans
    (H.cap_eq_pathWeight W w π h p₀ hW.rank_lt (fun a => (hσ a).onMenu) hH h0 x)⟩

/-- **(I6), with every capability scaled, has no instance** for the weighted trajectory count: the
empty trajectory has the capability 1 in every situation.

* `h`, `k`, `hs`: `TrajPowerAt 𝒢 lam ζ C i`; `TrajPowerAt 𝒢 lam ζ D j`; `∀ (l : List X), 𝒢.carrier l
  → D l = γ * C l`
* `X`, `[DecidableEq X]`, `𝒢`, `lam`, `ζ`: as in `TrajPowerAt` (implicit)
* `C`, `D`, `i`, `j`: two profiles and their powers (implicit), `h`, `k`: they are realised
* `γ`: the factor (implicit), `hs`: every capability of `D` is `γ` times that of `C`

The result is `γ = 1`. -/
theorem TrajPowerAt.factor_eq_one {C D : List X → ℝ} {i j γ : ℝ} (h : TrajPowerAt 𝒢 lam ζ C i)
    (k : TrajPowerAt 𝒢 lam ζ D j) (hs : ∀ l, 𝒢.carrier l → D l = γ * C l) : γ = 1 := by
  have h1 := hs [] h.capability_nil.1
  rw [h.capability_nil.2, k.capability_nil.2, mul_one] at h1
  exact h1.symm

/-- **In place of (I6)**, for the weighted trajectory count: if the same goals, attained in both
profiles, are left out, a common factor on all other capabilities keeps the order of the two
profiles.  This covers the case that all trajectory goals but the empty one are scaled, the empty
one being the goal that is attained already.

* `hγ`, `h₁`, `h₂`, `k₁`: `0 < γ`; `TrajPowerAt 𝒢 lam ζ C₁ i₁`; `TrajPowerAt 𝒢 lam ζ C₂ i₂`;
  `TrajPowerAt 𝒢 lam ζ D₁ j₁`
* `k₂`: `TrajPowerAt 𝒢 lam ζ D₂ j₂`
* `X`, `[DecidableEq X]`, `𝒢`, `lam`, `ζ`, `hlam`, `hζ`: as in `TrajPowerAt.lt_of_le`
* `γ`: the factor (implicit), `hγ`: `0 < γ`
* `C₁`, `C₂`, `D₁`, `D₂`, `i₁`, `i₂`, `j₁`, `j₂`: the profiles before and after the scaling and
  their powers (implicit), `h₁`, `h₂`, `k₁`, `k₂`: they are realised
* `hs`: every goal is attained in all four profiles, or `D₁`, `D₂` are `γ` times `C₁`, `C₂` there

The result is `i₁ < i₂ ↔ j₁ < j₂`. -/
theorem TrajPowerAt.lt_of_scale (hlam : 0 < lam) (hζ : 0 < ζ) {γ : ℝ} (hγ : 0 < γ)
    {C₁ C₂ D₁ D₂ : List X → ℝ} {i₁ i₂ j₁ j₂ : ℝ} (h₁ : TrajPowerAt 𝒢 lam ζ C₁ i₁)
    (h₂ : TrajPowerAt 𝒢 lam ζ C₂ i₂) (k₁ : TrajPowerAt 𝒢 lam ζ D₁ j₁)
    (k₂ : TrajPowerAt 𝒢 lam ζ D₂ j₂)
    (hs : ∀ g, 𝒢.carrier g → (C₁ g = 1 ∧ C₂ g = 1 ∧ D₁ g = 1 ∧ D₂ g = 1) ∨
      (D₁ g = γ * C₁ g ∧ D₂ g = γ * C₂ g)) : i₁ < i₂ ↔ j₁ < j₂ :=
  GoalSet.IsIndividualPowerReal.lt_iff_of_terms hlam (h₁.facts hζ).1 (h₂.facts hζ).1
    (k₁.facts hζ).1 (k₂.facts hζ).1 (Real.rpow_pos_of_pos hγ ζ) fun g hg => by
      rcases hs g hg with ⟨e₁, e₂, e₃, e₄⟩ | ⟨e₁, e₂⟩
      · rw [e₁, e₂, e₃, e₄, sub_self, mul_zero]
      · rw [e₁, e₂, goalContributionReal_scale ((h₁.facts hζ).2.1 g hg) hγ.le
          ((h₁.facts hζ).2.2.1 g hg), goalContributionReal_scale ((h₁.facts hζ).2.1 g hg) hγ.le
          ((h₂.facts hζ).2.2.1 g hg)]
        ring

end Count

end SafeAgents

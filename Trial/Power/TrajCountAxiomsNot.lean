import SafeAgents.Power.Axioms.CountTreeExamples
import Trial.Power.TrajCountSmallTrees

/-!
# Trial: axioms of the EMPO paper that the weighted trajectory count does not satisfy (task 3.2 (b))

The claims are false as stated and kept as propositions, each with its refutation on a small model.

* **(I1)** (`TrajPowerNeutral`, `not_TrajPowerNeutral`): that the power depends only on the
  distribution of the capabilities.  It fails within one model, for one policy: of two sure steps
  side by side, the one with the smaller volume of its end has more power.  In its place:
  `TrajPowerAt.eq_of_volume`.
* **(I5) as printed** (`TrajPowerTransfer`, `not_TrajPowerTransfer`): that power rises if capability
  moves from a goal to one with more capability.  It falls if the first goal has a smaller volume.
  In its place: `TrajPowerAt.lt_of_transfer`.
* **(I6), reading (I6n)** (`TrajPowerScale`, `not_TrajPowerScale`): that a common factor on the
  capabilities below 1 keeps the order of two profiles.  It fails with volume 1, as for the paper's
  own formula (`PaperIFailsI6n`).  In its place: `TrajPowerAt.lt_of_scale`.
* **(I7)** (`TrajPowerProduct`, `not_TrajPowerProduct`): that the power of an independent product is
  the sum of the powers.  It fails with volume 1 on trees, already with one step left (I7o): a
  trajectory of the synchronous product is not a pair of trajectories.

The models are models of the Round domain; `RoundModel.trajPowerAt` reads them.

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the claims are for review.
-/

namespace SafeAgents

/-! ## (I1) -/

/-- **Axiom (I1) for the weighted trajectory count, in its weakest reading**: in one model, for one
human and one policy, two states have the same power if the capabilities of the trajectory goals
have the same distribution, that is, if some one-to-one correspondence of the goals keeps them.
Each of the readings (I1a), (I1b) and (I1c) would give it.  **False** (`not_TrajPowerNeutral`): the
volumes of the goals matter.

It has no parameters; the result is the proposition. -/
def TrajPowerNeutral : Prop :=
  ∀ lam ζ p₀ : ℝ, 0 < lam → 1 < ζ → 0 < p₀ → ∀ (S : GameSig) (X : Type) [DecidableEq X]
    (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet (List X) X X ℝ) X X ℝ) (w : Move S X → ℝ)
    (π : Profile S ℝ) (h : S.M) (x x' : X) (e : List X ≃ List X),
    W.toEventGameForm.WF → (∀ m, W.toEventGameForm.IsMove m → 0 ≤ w m) →
    (∀ a, (H.aimed W.toEventGameForm π h a).IsPolicyAtDraws W.toEventGameForm) →
    H.goals h = GoalSet.trajectory W (fun s y => decide (y = s)) p₀ →
    (∀ l, (H.goals h).carrier l ↔ (H.goals h).carrier (e l)) →
    (∀ l, (H.goals h).carrier l → H.cap W.toEventGameForm w π h (fun _ _ => 0) (e l) x' =
      H.cap W.toEventGameForm w π h (fun _ _ => 0) l x) →
    lam * Real.logb 2 (H.trajCount W w π h (goalContributionReal ζ) p₀ x) =
      lam * Real.logb 2 (H.trajCount W w π h (goalContributionReal ζ) p₀ x')

/-- `TrajPowerNeutral` is false: in the model of two sure steps `0 → 1` and `2 → 3` with the volumes
`1` and `1/2` of the goals `[1]` and `[3]`, the two roots have the same distribution of the
capabilities (two goals of capability 1, all others 0) and the counts `2` and `3`, for `ζ = 2`.

The result is `¬ TrajPowerNeutral`. -/
theorem not_TrajPowerNeutral : ¬ TrajPowerNeutral := by
  intro hI
  have hΨ : ∀ s : Fin 4, (0 : ℝ) < (![1, 1, 1, 1 / 2] : Fin 4 → ℝ) s := fun s => by
    fin_cases s <;> norm_num
  have hD := FinTree.weightedModel_singletonDag (T := twinTree) ![1, 1, 1, 1 / 2]
    (q := fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩
  have hr : IsPolicy (twinTree.weightedModel (fun _ => (1 : ℝ)) ![1, 1, 1, 1 / 2]).robotMenu
      (unitPolicy (K := ℝ)) := unitPolicy_isPolicy _ fun _ => rfl
  have hm := twinTree.weightedModel_mass_pos (fun _ => 1) hΨ
  obtain ⟨S, W, H, w, π, i, h1, h2, h3, h4, h5, h6⟩ := RoundModel.exists_trajModel _ hD.1 hD.2.1 hm
    zero_le_one hr 0 (p₀ := 1) (ζ := 2) one_pos two_pos
  have hcar : ∀ l, (H.goals i).carrier l ↔ ∀ a ∈ l, ∃ s, a = .round s := fun l => by
    rw [h5, ← h4]
    exact RoundModel.trajectory_carrier_iff _ hm 1 l
  have hcap : ∀ s l, (H.goals i).carrier l → H.cap W.toEventGameForm w π i (fun _ _ => 0) l
      (.round s) = pathWeight ((twinTree.treeModel fun _ => 1).roundStep unitPolicy 0 1)
        (.round s) l := fun s l hl => ((h6 s).1 l (h5 ▸ hl)).symm
  have hc1 : ∀ c : Fin 4, (H.goals i).carrier [.round c] := fun c =>
    (hcar _).2 fun a ha => ⟨c, List.mem_singleton.1 ha⟩
  have hiff : ∀ l, (H.goals i).carrier l ↔
      (H.goals i).carrier (Equiv.swap [.round 1] [.round 3] l) := fun l => by
    by_cases e1 : l = [.round 1]
    · rw [e1, Equiv.swap_apply_left]
      exact iff_of_true (hc1 1) (hc1 3)
    by_cases e3 : l = [.round 3]
    · rw [e3, Equiv.swap_apply_right]
      exact iff_of_true (hc1 3) (hc1 1)
    rw [Equiv.swap_apply_of_ne_of_ne e1 e3]
  have h := hI 1 2 1 one_pos one_lt_two one_pos S _ W H w π i (.round 0) (.round 2)
    (Equiv.swap [.round 1] [.round 3]) h1 h2 h3 h5 hiff fun l hl => by
      rw [hcap 2 _ ((hiff l).1 hl), hcap 0 l hl, twinTree_capability.1, twinTree_capability.2]
      by_cases e1 : l = [.round 1]
      · rw [e1, Equiv.swap_apply_left]
        simp
      by_cases e3 : l = [.round 3]
      · rw [e3, Equiv.swap_apply_right]
        simp
      rw [Equiv.swap_apply_of_ne_of_ne e1 e3]
      simp [e1, e3]
  rw [(h6 0).2, (h6 2).2, (twinTree_count hD.1).1, (twinTree_count hD.1).2, one_mul, one_mul] at h
  have := Real.logb_injOn_pos (b := 2) one_lt_two (Set.mem_Ioi.2 (by norm_num))
    (Set.mem_Ioi.2 (by norm_num)) h
  norm_num at this

/-! ## (I5) as printed -/

/-- **Axiom (I5) as printed, for the weighted trajectory count**: if some capability `δ > 0` moves
from a goal to one with more capability, power rises.  It is the reading (I5a): the two situations
have the same goal set, and they may lie in two models.  **False** (`not_TrajPowerTransfer`): if the
first goal has the smaller volume, its contribution `μ^(1−ζ) · C^ζ` can fall by more than the other
one rises.

It has no parameters; the result is the proposition. -/
def TrajPowerTransfer : Prop :=
  ∀ lam ζ : ℝ, 0 < lam → 1 < ζ → ∀ (X : Type) [DecidableEq X] (𝒢 : GoalSet (List X) X X ℝ)
    (C C' : List X → ℝ) (i i' δ : ℝ) (g g' : List X), 𝒢.carrier g → 𝒢.carrier g' →
    C g < C g' → 0 < δ → C' g = C g - δ → C' g' = C g' + δ →
    (∀ l, 𝒢.carrier l → l ≠ g → l ≠ g' → C' l = C l) →
    TrajPowerAt 𝒢 lam ζ C i → TrajPowerAt 𝒢 lam ζ C' i' → i < i'

/-- `TrajPowerTransfer` is false: in the tree `0 → 1, 2` with the volumes `1/4` and `1` of the goals
`[1]` and `[2]`, the capabilities `1/4, 1/2` give the count `3/2`, and after the transfer of `1/8`
the capabilities `1/8, 5/8` give `93/64`, for `ζ = 2`.

The result is `¬ TrajPowerTransfer`. -/
theorem not_TrajPowerTransfer : ¬ TrajPowerTransfer := by
  intro hI
  have hΨ : ∀ s : Fin 3, (0 : ℝ) < (![1, 1 / 4, 1] : Fin 3 → ℝ) s := fun s => by
    fin_cases s <;> norm_num
  have k1 := cherryTree_trajPowerAt hΨ (q := ![1, 1 / 4, 1 / 2]) fun v => by
    fin_cases v <;> norm_num
  have k2 := cherryTree_trajPowerAt hΨ (q := ![1, 1 / 8, 5 / 8]) fun v => by
    fin_cases v <;> norm_num
  obtain ⟨a1, a2, a3⟩ := cherryTree_capability ![1, 1 / 4, 1 / 2]
  obtain ⟨b1, b2, b3⟩ := cherryTree_capability ![1, 1 / 8, 5 / 8]
  have hcar := cherryTree_carrier hΨ
  have h := hI 1 2 one_pos one_lt_two _ _ _ _ _ _ (1 / 8) [.round 1] [.round 2] (hcar 1) (hcar 2)
    (by rw [a1, a2]; norm_num) (by norm_num) (by rw [a1, b1]; norm_num) (by rw [a2, b2]; norm_num)
    (fun l _ h1 h2 => by rw [a3 l h1 h2, b3 l h1 h2]) k1 k2
  rw [one_mul, one_mul, Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num)] at h
  norm_num at h

/-! ## (I6) in the reading (I6n) -/

/-- **Axiom (I6), reading (I6n), for the weighted trajectory count**: a common factor `γ < 1` on the
capabilities below 1, while the goals of capability 1 keep theirs, keeps the order of two profiles.
**False** (`not_TrajPowerScale`), as for the paper's own formula (`PaperIFailsI6n`).

It has no parameters; the result is the proposition. -/
def TrajPowerScale : Prop :=
  ∀ lam ζ γ : ℝ, 0 < lam → 1 < ζ → 0 < γ → γ < 1 → ∀ (X : Type) [DecidableEq X]
    (𝒢 : GoalSet (List X) X X ℝ) (C₁ C₂ D₁ D₂ : List X → ℝ) (i₁ i₂ j₁ j₂ : ℝ),
    (∀ l, 𝒢.carrier l → (C₁ l = 1 → D₁ l = 1) ∧ (C₁ l ≠ 1 → D₁ l = γ * C₁ l)) →
    (∀ l, 𝒢.carrier l → (C₂ l = 1 → D₂ l = 1) ∧ (C₂ l ≠ 1 → D₂ l = γ * C₂ l)) →
    TrajPowerAt 𝒢 lam ζ C₁ i₁ → TrajPowerAt 𝒢 lam ζ C₂ i₂ → TrajPowerAt 𝒢 lam ζ D₁ j₁ →
    TrajPowerAt 𝒢 lam ζ D₂ j₂ → i₁ < i₂ → j₁ < j₂

/-- `TrajPowerScale` is false: in the tree `0 → 1, 2` with volume 1, the capabilities `1, 0` of
`[1]` and `[2]` give the count `2`, which stays under the factor `1/2`, and `9/10, 9/10` give
`2.62`, which falls to `1.405`, for `ζ = 2`.

The result is `¬ TrajPowerScale`. -/
theorem not_TrajPowerScale : ¬ TrajPowerScale := by
  intro hI
  have hΨ : ∀ s : Fin 3, (0 : ℝ) < (![1, 1, 1] : Fin 3 → ℝ) s := fun s => by
    fin_cases s <;> norm_num
  have k1 := cherryTree_trajPowerAt hΨ (q := ![1, 1, 0]) fun v => by fin_cases v <;> norm_num
  have k2 := cherryTree_trajPowerAt hΨ (q := ![1, 9 / 10, 9 / 10]) fun v => by
    fin_cases v <;> norm_num
  have k3 := cherryTree_trajPowerAt hΨ (q := ![1, 9 / 20, 9 / 20]) fun v => by
    fin_cases v <;> norm_num
  obtain ⟨a1, a2, a3⟩ := cherryTree_capability ![1, 1, 0]
  obtain ⟨b1, b2, b3⟩ := cherryTree_capability ![1, 9 / 10, 9 / 10]
  obtain ⟨c1, c2, c3⟩ := cherryTree_capability ![1, 9 / 20, 9 / 20]
  have h := hI 1 2 (1 / 2) one_pos one_lt_two one_half_pos one_half_lt_one _ _ _ _ _ _ _ _ _ _
    (fun l _ => ?_) (fun l _ => ?_) k1 k2 k1 k3 ?_
  · rw [one_mul, one_mul, Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num)] at h
    norm_num at h
  · by_cases h1 : l = [.round 1]
    · subst h1
      rw [a1]; norm_num
    by_cases h2 : l = [.round 2]
    · subst h2
      rw [a2]; norm_num
    rw [a3 l h1 h2]
    split_ifs <;> norm_num
  · by_cases h1 : l = [.round 1]
    · subst h1
      rw [b1, c1]; norm_num
    by_cases h2 : l = [.round 2]
    · subst h2
      rw [b2, c2]; norm_num
    rw [b3 l h1 h2, c3 l h1 h2]
    split_ifs <;> norm_num
  · rw [one_mul, one_mul, Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num)]
    norm_num

/-! ## (I7) -/

/-- **Individual power from a count**, on the Round domain: `I_h = lam · ld V_h`.

* `V`: the object of the count
* `lam`: the scale factor

The result is the object of individual power. -/
noncomputable def RoundCountObject.toIP (V : RoundCountObject ℝ) (lam : ℝ) : RoundIPObject ℝ where
  val M πr h s := lam * Real.logb 2 (V.val M πr h s)

/-- **Axiom (I7) for the trajectory count with volume 1 on trees, in its weakest reading (I7o)**:
the power of an independent product of two games with one step left is the sum of the powers
(`AxiomI7o`, on the trees of the Round domain with one goal `{t}` for each state).  (I7) implies it.
**False** (`not_TrajPowerProduct`).  There the count `n2Count` is the weighted trajectory count of
the image (`HumanModel.ReadsRound.trajCount_eq_n2Count`).

It has no parameters; the result is the proposition. -/
def TrajPowerProduct : Prop :=
  ∀ lam a ζ : ℝ, 0 < lam → 0 < a → a ≤ 1 → 1 < ζ →
    AxiomI7o ((n2Count a ζ).toIP lam) singletonTreeDomain

/-- `TrajPowerProduct` is false: two sure steps `0 → 1` have the count `1 + a^ζ` each, and their
synchronous product, which is one sure step, has the same count and not its square
(`countProdShort`).

The result is `¬ TrajPowerProduct`. -/
theorem not_TrajPowerProduct : ¬ TrajPowerProduct := by
  intro hI
  obtain ⟨hT, hp, h1⟩ := countProdShort 1 2 one_pos two_pos
  have hA : Adm singletonTreeDomain (stepTree.treeModel fun _ => (1 : ℝ)) unitPolicy :=
    ⟨FinTree.treeModel_singletonTree fun _ => ⟨zero_le_one, le_rfl⟩,
      unitPolicy_isPolicy _ fun _ => rfl⟩
  have hT1 : (stepTree.treeModel fun _ => (1 : ℝ)).HasHorizon
      (fun s : Fin 2 => if s = 0 then 1 else 0) := by
    refine ⟨fun s => ?_, fun s hs ar har as has s' hs' => ?_⟩
    · revert s
      decide
    · obtain ⟨rfl, rfl⟩ := (stepTree_isChild (fun _ => 1) s s').1 ⟨hs, ar, har, as, has, hs'⟩
      rfl
  have h := hI 1 1 2 one_pos one_pos le_rfl one_lt_two _ _ _ _ 0 0 0 hA hA hT ⟨_, hT1, rfl⟩
    ⟨_, hT1, rfl⟩
  simp only [RoundCountObject.toIP, one_mul] at h
  rw [hp, h1, Real.one_rpow, show (1 + 1 : ℝ) = 2 by norm_num,
    Real.logb_self_eq_one one_lt_two] at h
  norm_num at h

end SafeAgents

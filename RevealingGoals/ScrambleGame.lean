import RevealingGoals.Corollaries

/-!
# Proposition 3 inside the interaction model; a one-step window is Markov

`Scramble.lean` and `Corollaries.lean` prove Proposition 3 for families of goal-conditioned
trajectory laws. Its final claim is an existence claim about the interaction model:
"configurations exist with identical revelation and capability profiles `(c, …, c)` versus
`(0, …, 0)`". This file exhibits such configurations as Markov games (`Game`), with the
capability of Equation capability-def (certificate times and discount included), for any
finite goal set, and gives Table 2 as the instance with two goals.

The construction. The horizon is one step. States are `Option 𝒢`: `none` is the start state,
and also where a failed step leaves the human; `some g` is the outcome that realises goal `g`.
The human has one button per goal, and pursues goal `g` by pressing button `g`. Goal `g` is the
first-outcome goal of the target `{some g}`. Under the aligned interface, button `a` produces
`some a` with probability `c`. Under the `σ`-scrambled interface it produces `some (σ a)` with
probability `c`: the human pursues `g` through the same policy, and the interface delivers
what pursuing `σ g` would have delivered.

The last theorem is the closing remark of the counterexample in Appendix A: with a single
step, `G → A_h → ξ` is a Markov chain in every game.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

namespace ScrGame

variable (𝒢 : Type*) [Fintype 𝒢]

/-- The interface as an induced channel. Whatever the current state, button `a` leads to the
outcome `some (σ a)` with probability `c` and to `none` otherwise. `σ = 1` is the aligned
interface. -/
def κ (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (σ : Equiv.Perm 𝒢) :
    Option 𝒢 → 𝒢 → FinProb (Option 𝒢) :=
  fun _ a => alignedFam 𝒢 c h0 h1 (σ a)

/-- The target set of goal `g`: the single outcome state `some g`. -/
def target (g : 𝒢) : Finset (Option 𝒢) := {some g}

/-- Goal `g` as a first-outcome goal (Equation first-outcome-atom) over a window of one step,
with no terminal set. -/
def sat (g : 𝒢) : Finset (Fin (1 + 1) → Option 𝒢) := firstOutcomeSat (target 𝒢) ∅ g

/-- The configuration: the interface `κ … σ` from the start state `none`, the uniform prior,
and the human who pursues goal `g` by pressing button `g`. -/
def game [Nonempty 𝒢] (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (σ : Equiv.Perm 𝒢) :
    Game (Option 𝒢) 𝒢 𝒢 1 where
  κ := κ 𝒢 c h0 h1 σ
  s₀ := none
  prior := uniform 𝒢
  πh := fun g _ _ _ => pointMass g

variable {𝒢} [Nonempty 𝒢]

/-! ### Helpers: the rollout of the game in closed form, and the satisfaction sets -/

/-- Summing over a tuple of length one is summing over its entry. -/
theorem sum_fin_one {β : Type*} [Fintype β] (F : (Fin 1 → β) → ℝ) :
    ∑ x, F x = ∑ b, F (fun _ => b) :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) β) _ _ fun x =>
    congrArg F (funext fun i => by rw [Subsingleton.elim i default]; rfl)

/-- The rollout weight of the game: the human presses the button of the goal, and the
interface delivers the outcome of `σ` of the button. -/
theorem rollW_game (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (σ : Equiv.Perm 𝒢) (g : 𝒢)
    (ax : (Fin 1 → 𝒢) × (Fin 1 → Option 𝒢)) :
    rollW (game 𝒢 c h0 h1 σ).κ (game 𝒢 c h0 h1 σ).s₀ ((game 𝒢 c h0 h1 σ).πh g) ax =
      (if ax.1 0 = g then 1 else 0) * (alignedFam 𝒢 c h0 h1 (σ (ax.1 0))).p (ax.2 0) := by
  show ∏ t : Fin 1, (pointMass g).p (ax.1 t) * (alignedFam 𝒢 c h0 h1 (σ (ax.1 t))).p (ax.2 t) = _
  rw [Fin.prod_univ_one]
  rfl

/-- Marginalising the action: the outcome law under pursuit of `g` is `alignedFam (σ g)`. -/
theorem sum_acts (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (σ : Equiv.Perm 𝒢) (g : 𝒢)
    (x : Fin 1 → Option 𝒢) :
    ∑ a : Fin 1 → 𝒢, rollW (game 𝒢 c h0 h1 σ).κ (game 𝒢 c h0 h1 σ).s₀
        ((game 𝒢 c h0 h1 σ).πh g) (a, x) = (alignedFam 𝒢 c h0 h1 (σ g)).p (x 0) := by
  simp only [rollW_game]
  rw [sum_fin_one]
  simp

/-- The law of a function of the state sequence, under pursuit of `g`. -/
theorem law_sts (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (σ : Equiv.Perm 𝒢) (g : 𝒢)
    {β : Type*} [Fintype β] (F : (Fin 1 → Option 𝒢) → β) (y : β) :
    (roll (game 𝒢 c h0 h1 σ).κ (game 𝒢 c h0 h1 σ).s₀ ((game 𝒢 c h0 h1 σ).πh g)).law
        (fun ax => F ax.2) y =
      ∑ x, if F x = y then (alignedFam 𝒢 c h0 h1 (σ g)).p (x 0) else 0 := by
  unfold FinProb.law
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : F x = y
  · simp only [hx, ite_true]
    exact sum_acts c h0 h1 σ g x
  · simp [hx]

/-- The trajectory law of the game under pursuit of `g`, as a sum over the state sequence. -/
theorem trajLaw_p (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (σ : Equiv.Perm 𝒢) (g : 𝒢)
    (ξ : Fin (1 + 1) → Option 𝒢) :
    ((game 𝒢 c h0 h1 σ).trajLaw g).p ξ =
      ∑ x, if Game.trajOf none x = ξ then (alignedFam 𝒢 c h0 h1 (σ g)).p (x 0) else 0 := by
  convert law_sts c h0 h1 σ g (Game.trajOf none) ξ
  rfl

/-- A trajectory that never visits `some g` does not satisfy `g`. -/
theorem not_mem_sat (g : 𝒢) (ξ : Fin (1 + 1) → Option 𝒢) (h : ∀ t, ξ t ≠ some g) :
    ξ ∉ sat 𝒢 g := by
  simp only [sat, firstOutcomeSat, target, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, not_exists, not_and]
  intro t ht
  exact absurd ht (h t)

/-- The trajectory `(none, o)` visits `some g` only if `o = some g`. -/
theorem traj_ne (g : 𝒢) (o : Option 𝒢) (ho : o ≠ some g) (t : Fin (1 + 1)) :
    Game.trajOf (none : Option 𝒢) (fun _ : Fin 1 => o) t ≠ some g := by
  refine Fin.cases ?_ (fun i => ?_) t
  · simp [Game.trajOf]
  · simpa [Game.trajOf] using ho

/-- The trajectory `(none, some g)` satisfies `g`. -/
theorem mem_sat_self (g : 𝒢) :
    Game.trajOf (none : Option 𝒢) (fun _ : Fin 1 => some g) ∈ sat 𝒢 g := by
  simp only [sat, firstOutcomeSat, target, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  refine ⟨Fin.succ 0, rfl, fun t' ht' => ⟨Finset.notMem_empty _, fun g' _ => ?_⟩⟩
  have h1 : t'.val < 1 := ht'
  have h2 : t' = 0 := Fin.ext (by simp; omega)
  rw [h2]
  show (none : Option 𝒢) ≠ some g'
  simp

/-- The discounted certificate of `(none, some h)` for goal `g`: certified at time one if
`h = g`, never otherwise. -/
theorem discCert_some (γ : ℝ) (g h : 𝒢) :
    discCert γ (sat 𝒢 g) (Game.trajOf (none : Option 𝒢) (fun _ : Fin 1 => some h)) =
      if h = g then γ else 0 := by
  split_ifs with hh
  · subst hh
    have hl : IsLeast {t : ℕ | ∃ hlt : t < 1 + 1,
        Game.trajOf (none : Option 𝒢) (fun _ : Fin 1 => some h) ⟨t, hlt⟩ ∈ target 𝒢 h} 1 := by
      refine ⟨⟨by norm_num, ?_⟩, fun n hn => ?_⟩
      · simp only [target, Finset.mem_singleton]
        rfl
      · obtain ⟨hn, hmem⟩ := hn
        by_contra hlt
        have hn0 : n = 0 := by omega
        subst hn0
        simp only [target, Finset.mem_singleton] at hmem
        exact absurd hmem (by show (none : Option 𝒢) ≠ some h; simp)
    rw [sat, discCert_firstOutcomeSat (target 𝒢) ∅ h γ (mem_sat_self h) hl, pow_one]
  · exact Extras.discCert_eq_zero_of_not_mem
      (not_mem_sat g _ (traj_ne g _ (fun e => hh (Option.some_injective _ e))))

/-- Revelation is invariant under an injective relabelling of the trajectories. -/
theorem Rev_map_injective {Ξ Ξ' : Type*} [Fintype Ξ] [Fintype Ξ'] (prior : FinProb 𝒢)
    (P : 𝒢 → FinProb Ξ) (f : Ξ → Ξ') (hf : Function.Injective f) :
    Rev prior (fun g => (P g).map f) = Rev prior P := by
  let W : 𝒢 × Ξ → 𝒢 × Ξ' := fun ω => (ω.1, f ω.2)
  have hν : (joint prior (fun g => (P g).map f)).p = (joint prior P).law W := by
    funext ⟨g, η⟩
    show prior.p g * (P g).law f η = _
    unfold FinProb.law
    rw [Fintype.sum_prod_type, Finset.sum_eq_single g]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      by_cases hξ : f ξ = η
      · simp [W, hξ, joint]
      · simp [W, hξ]
    · intro g' _ hg'
      refine Finset.sum_eq_zero fun ξ _ => ?_
      simp [W, hg']
    · simp
  unfold Rev FinProb.MI
  rw [MasseyAux.H_map_comp (joint prior P) W _ hν Prod.fst,
    MasseyAux.H_map_comp (joint prior P) W _ hν Prod.snd,
    MasseyAux.H_map_comp (joint prior P) W _ hν (pair Prod.fst Prod.snd),
    MasseyAux.H_eq_of_iff (joint prior P) (Prod.snd ∘ W) Prod.snd
      (fun ω ω' => by simp only [Function.comp, W]; exact hf.eq_iff),
    MasseyAux.H_eq_of_iff (joint prior P) (pair Prod.fst Prod.snd ∘ W) (pair Prod.fst Prod.snd)
      (fun ω ω' => by simp [W, pair, hf.eq_iff, Prod.ext_iff])]
  rfl

/-- The goal family satisfies Assumption 2: the satisfaction sets are pairwise disjoint. -/
theorem sat_disjoint : ∀ g g' : 𝒢, g ≠ g' → Disjoint (sat 𝒢 g) (sat 𝒢 g') := by
  exact firstOutcomeSat_disjoint (target 𝒢) ∅ (fun g g' h => by simp [target, h])

/-- The goal family satisfies Assumption 2: no goal is certified at time zero from the start
state. -/
theorem not_certified_zero (g : 𝒢) (ξ : Fin (1 + 1) → Option 𝒢) (hξ : ξ 0 = none) :
    ¬ certified (sat 𝒢 g) ξ 0 := by
  intro hc
  have hmem := hc (fun _ => none) (fun i hi => by
    have hi0 : i = 0 := Fin.ext (Nat.le_zero.mp hi)
    rw [hi0, hξ])
  exact not_mem_sat g _ (fun _ => by simp) hmem

/-- The game with interface `σ` is the `σ`-scrambled configuration of Proposition 3: its law
given goal `g` is the aligned game's law given goal `σ g`. -/
theorem trajLaw_scramble (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (σ : Equiv.Perm 𝒢) (g : 𝒢) :
    (game 𝒢 c h0 h1 σ).trajLaw g = (game 𝒢 c h0 h1 1).trajLaw (σ g) := by
  apply Capability.finProb_ext
  funext ξ
  rw [trajLaw_p, trajLaw_p, Equiv.Perm.one_apply]

/-- **Proposition 3 (1) in the game:** revelation is the same under every relabelling. -/
theorem rev_scramble (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (σ : Equiv.Perm 𝒢) :
    (game 𝒢 c h0 h1 σ).rev = (game 𝒢 c h0 h1 1).rev := by
  have h : (game 𝒢 c h0 h1 σ).trajLaw = fun g => (game 𝒢 c h0 h1 1).trajLaw (σ g) :=
    funext (trajLaw_scramble c h0 h1 σ)
  show Rev (uniform 𝒢) (game 𝒢 c h0 h1 σ).trajLaw = Rev (uniform 𝒢) (game 𝒢 c h0 h1 1).trajLaw
  rw [h]
  exact Rev_scramble _ σ

/-- The aligned game's revelation is that of the family of laws `alignedFam` used in
`no_converse_general`: the trajectory is the start state followed by the outcome. -/
theorem rev_eq (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (game 𝒢 c h0 h1 1).rev = Rev (uniform 𝒢) (alignedFam 𝒢 c h0 h1) := by
  have he : Function.Injective
      (fun o : Option 𝒢 => Game.trajOf (none : Option 𝒢) (fun _ : Fin 1 => o)) := by
    intro o o' h
    have h' := congrFun h (Fin.succ 0)
    simpa [Game.trajOf] using h'
  have hP : (game 𝒢 c h0 h1 1).trajLaw = fun g => (alignedFam 𝒢 c h0 h1 g).map
      (fun o : Option 𝒢 => Game.trajOf (none : Option 𝒢) (fun _ : Fin 1 => o)) := by
    funext g
    apply Capability.finProb_ext
    funext ξ
    rw [trajLaw_p, sum_fin_one, Equiv.Perm.one_apply]
    show _ = ∑ o, _
    exact Finset.sum_congr rfl fun o _ => by
      by_cases h : Game.trajOf (none : Option 𝒢) (fun _ : Fin 1 => o) = ξ <;> simp [h]
  show Rev (uniform 𝒢) (game 𝒢 c h0 h1 1).trajLaw = _
  rw [hP]
  exact Rev_map_injective _ _ _ he

/-- **Proposition 3 (2) in the game:** the capability of Equation capability-def, with
discount `γ`, is `γ c` for a goal that `σ` fixes (the outcome is certified at time one) and `0`
for a goal that `σ` moves. -/
theorem capability_eq (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (σ : Equiv.Perm 𝒢) (γ : ℝ) (g : 𝒢) :
    (game 𝒢 c h0 h1 σ).capability (sat 𝒢) γ g = if σ g = g then γ * c else 0 := by
  rw [Game.capability_eq_sum_discCert]
  simp only [trajLaw_p, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sum_fin_one, Fintype.sum_option,
    Extras.discCert_eq_zero_of_not_mem (not_mem_sat g _ (traj_ne g none (by simp))), mul_zero,
    zero_add]
  simp only [discCert_some]
  rw [Finset.sum_eq_single (σ g)]
  · simp only [alignedFam, ite_true]
    split_ifs <;> ring
  · intro b _ hb
    have hb' : (some b : Option 𝒢) ≠ some (σ g) := fun e => hb (Option.some_injective _ e)
    simp [alignedFam, hb']
  · simp

/-- **Proposition 3, final claim, in the interaction model.** For any finite goal set, any
`c ∈ [0, 1]` and any relabelling `σ` without fixed points, the aligned game and the
`σ`-scrambled game have the same revelation, while at `γ = 1` their capability profiles are
`(c, …, c)` and `(0, …, 0)`, and the floor of the scrambled game is zero. -/
theorem no_converse_game (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (σ : Equiv.Perm 𝒢)
    (hσ : ∀ g, σ g ≠ g) {ζ : ℝ} (hζ : 1 ≤ ζ) :
    (game 𝒢 c h0 h1 σ).rev = (game 𝒢 c h0 h1 1).rev ∧
      (∀ g, (game 𝒢 c h0 h1 1).capability (sat 𝒢) 1 g = c) ∧
      (∀ g, (game 𝒢 c h0 h1 σ).capability (sat 𝒢) 1 g = 0) ∧
      floorB ζ ((game 𝒢 c h0 h1 σ).capability (sat 𝒢) 1) = 0 := by
  have hz : (game 𝒢 c h0 h1 σ).capability (sat 𝒢) 1 = fun _ => 0 := funext fun g => by
    rw [capability_eq, ite_eq_right (hσ g)]
  refine ⟨rev_scramble c h0 h1 σ, fun g => ?_, fun g => congrFun hz g, ?_⟩
  · rw [capability_eq, ite_eq_left (Equiv.Perm.one_apply g), one_mul]
  · rw [hz]
    exact floorB_zero ζ hζ

/-- **Table 2 in the interaction model:** two goals, `c = 0.9`, `γ = 1`, `ζ = 1`, and `σ`
the swap. Both games have revelation `0.9` bits. The aligned game has capability profile
`(0.9, 0.9)` and floor `≈ 0.531` bits; the swapped game has profile `(0, 0)` and floor `0`. -/
theorem table2_game (h0 : (0 : ℝ) ≤ 0.9) (h1 : (0.9 : ℝ) ≤ 1) :
    (game Bool 0.9 h0 h1 1).rev = 0.9 ∧
      (game Bool 0.9 h0 h1 Equiv.boolNot).rev = 0.9 ∧
      (∀ g, (game Bool 0.9 h0 h1 1).capability (sat Bool) 1 g = 0.9) ∧
      (∀ g, (game Bool 0.9 h0 h1 Equiv.boolNot).capability (sat Bool) 1 g = 0) ∧
      |floorB 1 ((game Bool 0.9 h0 h1 1).capability (sat Bool) 1) - 0.531| < 0.0005 ∧
      floorB 1 ((game Bool 0.9 h0 h1 Equiv.boolNot).capability (sat Bool) 1) = 0 := by
  have hA : alignedFam Bool 0.9 h0 h1 = alignedP 0.9 h0 h1 :=
    funext fun g => Capability.finProb_ext (funext fun ξ => by
      simp only [alignedFam, alignedP]
      split_ifs <;> rfl)
  have hrev : (game Bool 0.9 h0 h1 1).rev = 0.9 := by
    rw [rev_eq, hA, Rev_alignedP]
  have hcap1 : (game Bool 0.9 h0 h1 1).capability (sat Bool) 1 = fun _ => 0.9 :=
    funext fun g => by rw [capability_eq, ite_eq_left (Equiv.Perm.one_apply g), one_mul]
  have hcap2 : (game Bool 0.9 h0 h1 Equiv.boolNot).capability (sat Bool) 1 = fun _ => 0 :=
    funext fun g => by
      rw [capability_eq, ite_eq_right (by cases g <;> simp)]
  refine ⟨hrev, by rw [rev_scramble, hrev], fun g => congrFun hcap1 g, fun g => congrFun hcap2 g,
    ?_, ?_⟩
  · rw [hcap1]
    exact floorB_alignedP.2
  · rw [hcap2]
    exact floorB_alignedP_swap

end ScrGame

/-- **Appendix A, closing remark of the counterexample.** With a single step,
`G → A_h → ξ` is a Markov chain in every game: `I(G; ξ | A_h) = 0`. The only action precedes
every realised state. (`counterexampleGame_not_markov` shows that two steps are enough for
the chain to fail.) -/
theorem Game.one_step_markov {S Ah 𝒢 : Type*} [Fintype S] [Fintype Ah] [Fintype 𝒢]
    (G : Game S Ah 𝒢 1) :
    G.μ.condMI Game.goalRV Game.stsRV Game.actsRV = 0 := by
  have hX : ∀ ω ω' : 𝒢 × ((Fin 1 → Ah) × (Fin 1 → S)),
      Game.stsRV ω = Game.stsRV ω' ↔ Game.stsRV ω 0 = Game.stsRV ω' 0 := by
    intro ω ω'
    constructor
    · intro h
      rw [h]
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      exact h
  have hZ : ∀ ω ω' : 𝒢 × ((Fin 1 → Ah) × (Fin 1 → S)),
      Game.actsRV ω = Game.actsRV ω' ↔
        (fun ω => (mask 1 (Game.actsRV ω), mask 0 (Game.stsRV ω))) ω =
          (fun ω => (mask 1 (Game.actsRV ω), mask 0 (Game.stsRV ω))) ω' := by
    intro ω ω'
    simp only [Prod.mk.injEq, mask_eq_mask_iff_of_le (le_refl 1)]
    exact ⟨fun h => ⟨h, mask_zero _ _⟩, fun h => h.1⟩
  have hk : G.μ.condMI Game.goalRV (fun ω => Game.stsRV ω 0)
      (fun ω => (mask 1 (Game.actsRV ω), mask 0 (Game.stsRV ω))) = 0 := G.kernel_indep 0
  calc G.μ.condMI Game.goalRV Game.stsRV Game.actsRV
      = G.μ.condMI Game.stsRV Game.goalRV Game.actsRV := Extras.condMI_symm _ _ _ _
    _ = G.μ.condMI (fun ω => Game.stsRV ω 0) Game.goalRV
          (fun ω => (mask 1 (Game.actsRV ω), mask 0 (Game.stsRV ω))) :=
        MasseyAux.condMI_congr _ _ _ _ _ _ hX hZ
    _ = G.μ.condMI Game.goalRV (fun ω => Game.stsRV ω 0)
          (fun ω => (mask 1 (Game.actsRV ω), mask 0 (Game.stsRV ω))) :=
        Extras.condMI_symm _ _ _ _
    _ = 0 := hk

end RevealingGoals

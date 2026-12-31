import Trial.Power.TrajCountRound
import SafeAgents.Power.Axioms.CountSMCherry
import RevealingGoals.Extras

/-! Comparison on the one-round stochastic cherry `0 → 1, 2`, with probabilities `1/2`. -/

open Finset
open scoped Classical

noncomputable section

namespace SafeAgents
namespace GoalFree

open SafeAgents RevealingGoals

/-- The two constructors of `TreeAct` give an equivalence with two copies of the state type. -/
def treeActEquiv (St : Type) : TreeAct St ≃ St ⊕ St where
  toFun
    | .aim v => .inl v
    | .visit v => .inr v
  invFun
    | .inl v => .aim v
    | .inr v => .visit v
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

variable {St : Type}

/-- Finite state types give finite tree-action types. -/
instance [Fintype St] : Fintype (TreeAct St) :=
  Fintype.ofEquiv (St ⊕ St) (treeActEquiv St).symm

/-- A finite probability distribution denotes a `RevealingGoals.FinProb` on a finite type. -/
def distToFinProb {α : Type} [Fintype α] [DecidableEq α]
    (d : FinDist ℝ α) (hd : d.IsProb) : RevealingGoals.FinProb α where
  p a := d.toFinsupp a
  nonneg a := hd.toFinsupp.1 a
  sum_one := by
    have h := hd.toFinsupp.2
    rw [Meas.mass, Finsupp.sum_fintype d.toFinsupp (fun _ w => w) (fun _ => rfl)] at h
    exact h

/-- Every singleton action of the cherry gives a probability transition, including off-menu actions. -/
theorem cherryTransition_isProb (x : Fin 3) (a : TreeAct (Fin 3)) :
    (cherryHalf.trans x () [a]).IsProb := by
  cases a with
  | aim v =>
      simpa [cherryHalf, FinTree.treeModel] using
        (FinDist.isProb_pair v (cherryTree.spill x v) (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  | visit v =>
      simpa [cherryHalf, FinTree.treeModel] using (FinDist.isProb_pure (K := ℝ) v)

/-- The cherry transition read as a RevealingGoals channel. -/
def cherryκ (x : Fin 3) (a : TreeAct (Fin 3)) : RevealingGoals.FinProb (Fin 3) :=
  distToFinProb _ (cherryTransition_isProb x a)

/-- The goal-conditioned Markov policy of the cherry. -/
def cherryπ (g x : Fin 3) : RevealingGoals.FinProb (TreeAct (Fin 3)) :=
  pointMass (cherryTree.treeAct g x)

/-- The one-round RevealingGoals game on the stochastic cherry. -/
def cherryGame : RevealingGoals.Game (Fin 3) (TreeAct (Fin 3)) (Fin 3) 1 where
  κ := cherryκ
  s₀ := 0
  prior := uniform (Fin 3)
  πh := fun g => markovPolicy 0 (cherryπ g)

/-- The goal `g` is the set of courses that visit state `g`. -/
def cherrySat (g : Fin 3) : Finset (Fin (1 + 1) → Fin 3) := reachSat (T := 1) {g} ∅

/-- The point masses of an aiming action. -/
theorem cherryκ_aim_apply (x v y : Fin 3) :
    (cherryκ x (.aim v)).p y =
      (if v = y then (1 / 2 : ℝ) else 0) +
        (if cherryTree.spill x v = y then (1 / 2 : ℝ) else 0) := by
  simp [cherryκ, distToFinProb, cherryHalf, FinTree.treeModel,
    FinDist.toFinsupp_pair, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The point mass of a visiting action. -/
theorem cherryκ_visit_apply (x v y : Fin 3) :
    (cherryκ x (.visit v)).p y = if y = v then (1 : ℝ) else 0 := by
  simp [cherryκ, distToFinProb, cherryHalf, FinTree.treeModel,
    FinDist.toFinsupp_pure, Meas.pure, Finsupp.single_apply, eq_comm]

/-- At the root, pursuing leaf `1` aims at `1`. -/
theorem cherryTree_treeAct_zero_one : cherryTree.treeAct 1 0 = .aim 1 := by
  unfold FinTree.treeAct
  rw [FinTree.toward_eq (T := cherryTree) (x := 0) (c := 1) (w := 1)
    (by decide) Relation.ReflTransGen.refl]

/-- At the root, pursuing leaf `2` aims at `2`. -/
theorem cherryTree_treeAct_zero_two : cherryTree.treeAct 2 0 = .aim 2 := by
  unfold FinTree.treeAct
  rw [FinTree.toward_eq (T := cherryTree) (x := 0) (c := 2) (w := 2)
    (by decide) Relation.ReflTransGen.refl]

/-- The spill from root `0` when aiming at `1` is `2`. -/
theorem cherryTree_spill_zero_one : cherryTree.spill 0 1 = 2 := by decide

/-- The spill from root `0` when aiming at `2` is `1`. -/
theorem cherryTree_spill_zero_two : cherryTree.spill 0 2 = 1 := by decide

/-- The capability of the root goal is one. -/
theorem cherryGame_capability_zero (γ : ℝ) :
    cherryGame.capability cherrySat γ 0 = 1 := by
  rw [Game.capability_eq_sum_discCert]
  change (∑ ξ, ((roll cherryκ 0 (markovPolicy 0 (cherryπ 0))).map
    (fun ax => Game.trajOf 0 ax.2)).p ξ *
      discCert γ (reachSat (T := 1) {0} ∅) ξ) = 1
  rw [capability_eq_capRec cherryκ 0 (cherryπ 0) {0} ∅ γ]
  norm_num [capRec]

/-- The capability of the first leaf goal is `γ / 2`. -/
theorem cherryGame_capability_one (γ : ℝ) :
    cherryGame.capability cherrySat γ 1 = γ / 2 := by
  rw [Game.capability_eq_sum_discCert]
  change (∑ ξ, ((roll cherryκ 0 (markovPolicy 0 (cherryπ 1))).map
    (fun ax => Game.trajOf 0 ax.2)).p ξ *
      discCert γ (reachSat (T := 1) {1} ∅) ξ) = γ / 2
  rw [capability_eq_capRec cherryκ 0 (cherryπ 1) {1} ∅ γ]
  norm_num [capRec, cherryπ, pointMass, cherryTree_treeAct_zero_one,
    cherryκ_aim_apply, cherryTree_spill_zero_one, Fin.sum_univ_three]
  ring

/-- The capability of the second leaf goal is `γ / 2`. -/
theorem cherryGame_capability_two (γ : ℝ) :
    cherryGame.capability cherrySat γ 2 = γ / 2 := by
  rw [Game.capability_eq_sum_discCert]
  change (∑ ξ, ((roll cherryκ 0 (markovPolicy 0 (cherryπ 2))).map
    (fun ax => Game.trajOf 0 ax.2)).p ξ *
      discCert γ (reachSat (T := 1) {2} ∅) ξ) = γ / 2
  rw [capability_eq_capRec cherryκ 0 (cherryπ 2) {2} ∅ γ]
  norm_num [capRec, cherryπ, pointMass, cherryTree_treeAct_zero_two,
    cherryκ_aim_apply, cherryTree_spill_zero_two, Fin.sum_univ_three]
  ring

/-- All three capabilities of the stochastic cherry. -/
theorem cherryGame_capability (γ : ℝ) (g : Fin 3) :
    cherryGame.capability cherrySat γ g = if g = 0 then 1 else γ / 2 := by
  fin_cases g
  · simp [cherryGame_capability_zero]
  · simp [cherryGame_capability_one]
  · simp [cherryGame_capability_two]

/-- On the one-round stochastic cherry, the path count is exactly the sum of the
`ζ`-th powers of the RevealingGoals capabilities. -/
theorem cherry_n2Count_eq_capabilitySum (γ ζ : ℝ) :
    (n2Count γ ζ).val cherryHalf unitPolicy 0 0 =
      ∑ g : Fin 3, (cherryGame.capability cherrySat γ g) ^ ζ := by
  rw [cherryHalf_n2_root, Fin.sum_univ_three, cherryGame_capability_zero,
    cherryGame_capability_one, cherryGame_capability_two]
  norm_num [div_eq_mul_inv]
  ring

/-- The RevealingGoals individual power is the logarithm of the path count on the
one-round stochastic cherry. -/
theorem cherry_indPower_eq_logb_n2Count (γ ζ : ℝ) :
    RevealingGoals.indPower ζ (cherryGame.capability cherrySat γ) =
      Real.logb 2 ((n2Count γ ζ).val cherryHalf unitPolicy 0 0) := by
  unfold RevealingGoals.indPower
  rw [← cherry_n2Count_eq_capabilitySum]

end GoalFree
end SafeAgents

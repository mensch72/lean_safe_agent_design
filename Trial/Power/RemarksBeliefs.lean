import Trial.AxiomPool.OthersBelief
import Trial.Power.UncertainClash
import Trial.Power.UncertainModels

/-!
# Small facts about beliefs: which model holds, and what others do

* **With `ζ = 1` the averaged chances of the goals do not fix the number in which persons come
  last** (`Uncertain.personsLast_not_onlyChances`), whatever the exponent `λ > 0` of this version
  and whatever the volumes. For `ζ ≠ 1` this follows from `eachPerson_onlyChances_iff`.
* **The belief after a waypoint does not depend on who acts how**, if only nature's part of the laws
  is uncertain (`Uncertain.belief_whoever`): a waypoint contains the actions of all, so their
  probabilities are the same factor in every model.
* **A new option of the others can raise and lower what a person reaches under a belief about
  them**, whatever the belief is (`new_option_moves`).
-/

namespace SafeAgents

open Finset WholeLow WholeAgg

namespace Uncertain

variable {H G : Type} [Fintype H] [Fintype G]

/-- **If the persons come last, the averaged chances of the goals do not suffice**, for `ζ = 1`. Two
models are equally likely. In the first comparison every goal of everybody can surely be reached in
one model and not at all in the other one; in the second one the chance is 1/2 in both.

* `H`, `G`: the persons, the goals (implicit)
* `[Fintype H]`, `[Fintype G]`, `[Nonempty H]`, `[Nonempty G]`: finitely many of both, at least one
* `lam`, `hlam`: the exponent of the mean over the models, positive (`lam` implicit)
* `ξ`, `hξ`: the exponent of the aggregate over the persons, positive (`ξ` implicit)
* `w`, `hw`: the numbers of humans, positive (`w` implicit)
* `v`: the volumes

The result: the version does not have `AxiomOnlyChances`. -/
theorem personsLast_not_onlyChances [Nonempty H] [Nonempty G] {lam ξ : ℝ} (hlam : 0 < lam)
    (hξ : 0 < ξ) {w : H → ℝ} (hw : ∀ h, 0 < w h) (v : H → G → ℝ) :
    ¬ AxiomOnlyChances (fun M _ p c =>
      personsLast lam ξ w M p fun m h => levelI 1 (chanceCount 1 (v h) (c m h)) :
        ChanceUnderBelief H G) := by
  intro h
  have hp : IsLaw (fun _ : Bool => (1 / 2 : ℝ)) := ⟨fun _ => by norm_num, by norm_num⟩
  have e := h Bool Bool (fun _ => 1 / 2) (fun _ => 1 / 2) hp hp
    (fun m _ _ => if m then 1 else 0) (fun _ _ _ => 1 / 2)
    (fun m _ _ => by cases m <;> simp) (fun _ _ _ => by norm_num) (by
      funext h g
      simp [meanChance])
  -- the counts are `1 + k`, 1 and `1 + k / 2`, with `k` the number of goals
  have hk : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have c1 : ∀ h (x : ℝ), chanceCount 1 (v h) (fun _ => x) = 1 + Fintype.card G * x := fun h x => by
    rw [chanceCount_one, sum_const, card_univ, nsmul_eq_mul]
  have w0 : 0 < ∑ h, w h := sum_pos (fun h _ => hw h) univ_nonempty
  have low : ∀ V : ℝ, 0 < V → lowOf lam (levelI 1 V) = V ^ (-lam) := fun V hV => by
    rw [lowOf, levelI, div_one, one_mul, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hV,
      Real.logb]
    congr 1
    field_simp
  have key : ∀ x y : ℝ, levelP ξ w (fun _ => x) = levelP ξ w (fun _ => y) → x = y := fun x y e => by
    rw [levelP_alike hξ.ne' w0, levelP_alike hξ.ne' w0] at e
    linarith
  simp only [personsLast, c1] at e
  have e1 := key _ _ e
  rw [levelP_eq, levelP_eq] at e1
  have pos : ∀ x : Bool → ℝ, 0 < ∑ m, 1 / 2 * lowOf lam (x m) := fun x =>
    sum_pos (fun m _ => mul_pos (by norm_num) (lowOf_pos _ _)) univ_nonempty
  have e2 := congrArg (lowOf lam) e1
  rw [lowOf_levelL hlam.ne' (pos _), lowOf_levelL hlam.ne' (pos _), Fintype.sum_bool,
    Fintype.sum_bool] at e2
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_one, mul_zero, add_zero] at e2
  rw [low _ (by linarith), low _ one_pos, low _ (by linarith), Real.one_rpow] at e2
  have h3 := half_step hlam hk
  rw [show (Fintype.card G : ℝ) * (1 / 2) = Fintype.card G / 2 by ring] at e2
  linarith

/-- **The belief after a waypoint is the same whoever acts how**, if only nature's part of the laws
is uncertain. A waypoint names what the robot did, what the humans did, and the next state.

* `M`, `[Fintype M]`: the models, finitely many (`M` implicit)
* `Ar`, `Ah`, `St`: the robot's actions, the joint actions of the humans, the states (implicit)
* `p`: the belief before
* `T`: nature's part: for each model and all actions the chance of the next state
* `π`, `σ`, `π'`, `σ'`: two ways to act, as probabilities of the actions of the robot and of the
  humans
* `a`, `b`, `s`: a waypoint (implicit)
* `h`, `h'`: both ways to act do these actions with a positive probability
* `m`: a model

The result: Bayes' rule gives the model the same probability for both ways to act. -/
theorem belief_whoever {M Ar Ah St : Type} [Fintype M] (p : M → ℝ) (T : M → Ar → Ah → St → ℝ)
    (π π' : Ar → ℝ) (σ σ' : Ah → ℝ) {a : Ar} {b : Ah} {s : St} (h : π a * σ b ≠ 0)
    (h' : π' a * σ' b ≠ 0) (m : M) :
    p m * (π a * σ b * T m a b s) / ∑ k, p k * (π a * σ b * T k a b s) =
      p m * (π' a * σ' b * T m a b s) / ∑ k, p k * (π' a * σ' b * T k a b s) := by
  have e : ∀ {c : ℝ}, c ≠ 0 → p m * (c * T m a b s) / ∑ k, p k * (c * T k a b s) =
      p m * T m a b s / ∑ k, p k * T k a b s := fun {c} hc => by
    simp only [mul_left_comm _ c, ← mul_sum]
    exact mul_div_mul_left _ _ hc
  rw [e h, e h']

end Uncertain

namespace Others

/-- **A new option of the others raises what a person reaches in some cases and lowers it in other
ones**, whatever the belief about the others is. The person has one option, the others have one, and
then a second one.

* `β`, `hβ`: a belief for each list of options of the others, each of them a law (`β` implicit)

The result: one of the two options, `b`, such that the person is worse off if `b` is added and only
the other option leads to the goal, and better off if `b` is added and only `b` leads there. -/
theorem new_option_moves {β : Belief} (hβ : β.Ok) : ∃ b : Bool,
    believed β Unit Bool (fun _ c => if c = b then 0 else 1) < believed β Unit Unit (fun _ _ => 1) ∧
      believed β Unit Unit (fun _ _ => 0) <
        believed β Unit Bool (fun _ c => if c = b then 1 else 0) := by
  have one : ∀ (B : Type) [Fintype B] [Nonempty B] (g : B → ℝ),
      believed β Unit B (fun _ => g) = ∑ b, β B b * g b := fun B _ _ g => by
    simp [believed, bestMean, otherMix]
  have h1 := hβ Unit
  have h2 := hβ Bool
  have s1 : β Unit () = 1 := by simpa using h1.2
  have s2 : β Bool true + β Bool false = 1 := by simpa using h2.2
  -- one of the two options has a positive belief
  obtain ⟨b, hb⟩ : ∃ b, 0 < β Bool b := by
    by_contra h
    push Not at h
    linarith [h true, h false]
  refine ⟨b, ?_, ?_⟩
  · rw [one, one, Fintype.sum_bool, Fintype.sum_unique]
    show _ < β Unit () * 1
    rw [s1]
    cases b <;> simp <;> linarith
  · rw [one, one, Fintype.sum_bool, Fintype.sum_unique]
    cases b <;> simp [hb]

end Others

end SafeAgents

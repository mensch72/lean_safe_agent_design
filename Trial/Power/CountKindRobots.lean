import SafeAgents.Power.Axioms.CountGraph

/-!
# Trial: events of different kinds, 5: several robots that act at once (wave 12)

Question B4 for events of different kinds within one model (step (g) of
`notes/phase-a-g-semimarkov.md`, Section 5): a round in which `m` robots act at once. The robots
choose independently, each from its own menu; the action type of the model is the list of their
actions, as for the humans, so no new kind of model is needed.

* **The joint menu** (`robotsMenu`) and the product of the robots' policies (`prodJoint`, which the
  library has for the humans): it is a policy on the joint menu (`isPolicy_robots`).
* **The count** (`robotsCount_eq_n2`): a count that meets (CN0) to (CN6) on 𝒟₁ is N2 on every model
  with several robots, with one `a` and one `ζ` for all numbers of robots; the aim probability is
  that under the product of the robots' policies (`robots_stepLaw`). So robots that act at once are
  one robot with joint actions, and one event. Robots that act one after the other are two
  sub-rounds (`Trial/Power/CountKindSplit.lean`).

**Status**: every claim is proved in Lean, with the standard axioms only; the definition is for
review.
-/

namespace SafeAgents

variable {m n : ℕ} {St B Ah Γ : Type}

/-- **The joint menu of `m` robots that act at once**: the lists of one action of each robot, from
its own menu, in the order of the robots.

* `m`, `St`, `B`: the number of robots, the states and the robots' actions (implicit)
* `menu`: the menu of each robot
* `s`: the state

The result is a list of lists of actions. -/
def robotsMenu (menu : Fin m → St → List B) (s : St) : List (List B) :=
  ((List.finRange m).map fun i => menu i s).sections

/-- **The product of the robots' policies is a policy on the joint menu.** (Where a robot has no
action the joint menu is empty and nothing is asked.)

* `m`, `St`, `B`: the number of robots, the states and the robots' actions (implicit)
* `menu`: the menu of each robot (implicit)
* `π`: the policy of each robot (implicit)
* `hπ`: each is a policy on the menu of its robot

The result is `IsPolicy (robotsMenu menu) (prodJoint π)`. -/
theorem isPolicy_robots {menu : Fin m → St → List B} {π : Fin m → St → FinDist ℝ B}
    (hπ : ∀ i, IsPolicy (menu i) (π i)) : IsPolicy (robotsMenu menu) (prodJoint π) := by
  intro s
  refine ⟨fun b hb => ?_, fun hne => FinDist.sequence_isProb _ fun d hd => ?_⟩
  · obtain ⟨hl, hc⟩ := FinDist.sequence_charges _ b hb
    have hl' : b.length = m := by simpa using hl
    rw [robotsMenu, List.mem_sections, List.forall₂_iff_get]
    refine ⟨by simp [hl'], fun i h₁ h₂ => ?_⟩
    have hi : i < m := hl' ▸ h₁
    have hcharge := hc i (π ⟨i, hi⟩ s) b[i] (by simp [hi]) (List.getElem?_eq_getElem h₁)
    simpa using (hπ ⟨i, hi⟩ s).1 _ hcharge
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
    rw [robotsMenu, List.mem_sections, List.forall₂_iff_get] at hb
    have hi := hb.2 i.1 (by simp [hb.1]) (by simp)
    exact (hπ i s).2 (List.ne_nil_of_mem (by simpa using hi))

/-- **The law of the next state with several robots**: the robots draw their actions independently,
then the round goes as with one robot whose action is the list. The aim probabilities are read off
this law (`RoundModel.aimProb`).

* `m`, `n`, `St`, `B`, `Ah`, `Γ`: the numbers of robots and humans, the states, the robots' and the
  humans' actions and the goal labels (implicit)
* `M`: a model whose robot's action is the list of the actions of `m` robots
* `π`: the policy of each robot
* `ν`: the joint law of the humans
* `s`: the state

The result is the step law under the product policy, written out. -/
theorem robots_stepLaw (M : RoundModel n St (List B) Ah Γ ℝ) (π : Fin m → St → FinDist ℝ B)
    (ν : St → FinDist ℝ (List Ah)) (s : St) :
    M.stepLaw (prodJoint π) ν s =
      (FinDist.sequence ((List.finRange m).map fun i => π i s)).bind fun b =>
        (ν s).bind fun as => M.trans s b as := rfl

/-- **Robots that act at once are one robot with joint actions**: a count that meets (CN0) to (CN6)
on 𝒟₁ is N2, with one `a` and one `ζ`, on every model of 𝒟₁ whose robot's menu is the joint menu of
`m` robots, for every `m` and under every product of policies of the robots.

* `h0`, `h1`, `h2`, `h3`: `AxiomCN0 V singletonDagDomain`; `AxiomCN1 V singletonDagDomain`;
  `AxiomCN2 V singletonDagDomain`; `AxiomCN3 V singletonDagDomain`
* `h4`, `h5`, `h6`: `AxiomCN4 V singletonDagDomain`; `AxiomCN5 V singletonDagDomain`; `AxiomCN6 V
  singletonDagDomain`
* `V`: the count (implicit)
* `h0` to `h6`: (CN0) to (CN6) on 𝒟₁

The result is that there are such `a, ζ > 0`. -/
theorem robotsCount_eq_n2 {V : RoundCountObject ℝ} (h0 : AxiomCN0 V singletonDagDomain)
    (h1 : AxiomCN1 V singletonDagDomain) (h2 : AxiomCN2 V singletonDagDomain)
    (h3 : AxiomCN3 V singletonDagDomain) (h4 : AxiomCN4 V singletonDagDomain)
    (h5 : AxiomCN5 V singletonDagDomain) (h6 : AxiomCN6 V singletonDagDomain) :
    ∃ a ζ : ℝ, 0 < a ∧ 0 < ζ ∧ ∀ {m n : ℕ} {St B Ah Γ : Type}
      (M : RoundModel n St (List B) Ah Γ ℝ) (menu : Fin m → St → List B)
      (π : Fin m → St → FinDist ℝ B) (h : Fin n) (s : St), singletonDagDomain M →
      (∀ s, M.robotMenu s = robotsMenu menu s) → (∀ i, IsPolicy (menu i) (π i)) →
      V.val M (prodJoint π) h s = (n2Count a ζ).val M (prodJoint π) h s := by
  obtain ⟨a, ζ, ha, hζ, hV⟩ := firstTheoremCountGraphN2 V h0 h1 h2 h3 h4 h5 h6
  refine ⟨a, ζ, ha, hζ, fun M menu π h s hM hmenu hπ => hV M _ h s ⟨hM, ?_⟩⟩
  have hfun : M.robotMenu = robotsMenu menu := funext hmenu
  rw [hfun]
  exact isPolicy_robots hπ

end SafeAgents

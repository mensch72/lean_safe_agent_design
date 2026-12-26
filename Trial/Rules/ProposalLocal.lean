import Trial.Rules.Proposal
import Trial.Rules.ReferenceWholeLP

/-!
# What the quantities of the proposed rule read (trial)

The score of `Trial/Rules/Proposal.lean` contains quantities that are computed backwards from the
end. This file gives their equations and says which choices of the robot each of them reads.

* **Later choices only**: `Q(s,a)` (`assist_reads`), `G(s,a)` (`reach_reads`), `E[L(s')|s,a]` and
  `E[M(s')|s,a]` (`after_reads`), both readings of the contribution to harm (`harmGiven_reads`).
* **The present choice and later ones**: `M(s)` itself, just as `L(s)` itself. Both are values of
  the state under the whole policy, and the transition of the present step depends on the present
  choice. So a rule with the reference `r(s) = L(s)` or with the level `m(s) = M(s)` is an equation
  for the present choice; the other versions are not.

`Versions.Fits` collects what the measures may read, `Versions.Later` says that both references
read later choices only. `score_reads` is the result: under both, the score of an action does not
read the present choice.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax lmin_congr lmax_congr)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-! ### Backward induction -/

/-- **The equation of backward induction.**

* `St`: the states
* `rank`: the rank of each state
* `F`: the step
* `s`: the state

The result: the value at `s` is the step at `s`, applied to the values at lower rank. -/
theorem below_eq (rank : St → ℕ) (F : St → (St → ℝ) → ℝ) (s : St) :
    below rank F s = F s fun s' => if rank s' < rank s then below rank F s' else 0 := by
  refine rankFix_eq (F := fun s f => F s fun s' => if rank s' < rank s then f s' else 0) ?_ _ s
  intro x v v' h
  show F x _ = F x _
  refine congrArg (F x) (funext fun y => ?_)
  by_cases hy : rank y < rank x
  · simp only [hy, ite_true]
    exact h y hy
  · simp only [hy, ite_false]

/-- **Backward induction reads the step only at the state and at states of lower rank.**

* `St`: the states
* `rank`: the rank of each state
* `F`, `F'`: two steps
* `s`: the state; the hypothesis says that the steps agree there and at every state of lower rank

The result is that both values at `s` agree. -/
theorem below_congr {rank : St → ℕ} {F F' : St → (St → ℝ) → ℝ} (s : St) :
    (∀ s', rank s' < rank s ∨ s' = s → ∀ f, F s' f = F' s' f) →
      below rank F s = below rank F' s := by
  induction hr : rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    intro h
    rw [below_eq, below_eq, h s (Or.inr rfl)]
    refine congrArg (F' s) (funext fun y => ?_)
    by_cases hy : rank y < rank s
    · simp only [hy, ite_true]
      exact ih _ hy y rfl fun s' hs' =>
        h s' (Or.inl (hs'.elim (fun h' => h'.trans hy) fun h' => h' ▸ hy))
    · simp only [hy, ite_false]

/-! ### The next state has lower rank -/

/-- Every state that can come next has lower rank, if the humans play a joint action.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel`
* `M`, `hM`: a well-formed model
* `ν`: the law of the humans at each state
* `s`, `hs`: a state that is not terminal
* `hν`: at `s` only joint actions of the humans are charged
* `a`, `ha`: an action of the robot's menu
* `s'`, `h`: a state that can come next

The result is the inequality of the ranks. -/
theorem nextLaw_lt {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {ν : St → FinDist ℝ (List Ah)}
    {s : St} (hs : M.terminal s = false)
    (hν : ∀ as, (ν s).Charges as → M.toRoundForm.JointAction s as) {a : Ar}
    (ha : a ∈ M.robotMenu s) {s' : St} (h : (nextLaw M ν s a).Charges s') :
    M.rank s' < M.rank s := by
  obtain ⟨as, has, h'⟩ := FinDist.Charges.of_bind h
  exact hM.form.rank_lt s hs a ha as (hν as has) s' h'

/-- The expected value at the next state reads the function only at states of lower rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's actions, the humans'
  actions, the goals of the humans (implicit)
* `M`, `hM`, `ν`, `s`, `hs`, `hν`, `a`, `ha`: as in `nextLaw_lt`
* `f`, `g`, `h`: two functions that agree at every state of lower rank

The result is that both expected values agree. -/
theorem nextLaw_congr {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {ν : St → FinDist ℝ (List Ah)}
    {s : St} (hs : M.terminal s = false)
    (hν : ∀ as, (ν s).Charges as → M.toRoundForm.JointAction s as) {a : Ar}
    (ha : a ∈ M.robotMenu s) {f g : St → ℝ} (h : ∀ s', M.rank s' < M.rank s → f s' = g s') :
    (nextLaw M ν s a).expect f = (nextLaw M ν s a).expect g :=
  FinDist.expect_congr _ _ _ fun y hy h0 => h _ (nextLaw_lt hM hs hν ha ⟨y.2, hy, h0⟩)

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ}

/-- The joint law in which the overseer plays an action of their menu charges joint actions only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `as`: a joint action of the humans: an action for each of them
* `D`, `hD`: the data and their laws
* `s`, `hs`: a state that is not terminal
* `x`, `hx`: an action of the overseer's menu

The result is that every charged list is a joint action. -/
theorem overruled_joint (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {x : Ah}
    (hx : x ∈ D.model.humanMenu D.overseer s) :
    ∀ as, (D.overruled x s).Charges as → D.model.toRoundForm.JointAction s as := by
  intro as h
  obtain ⟨bs, hbs, h'⟩ := FinDist.Charges.of_bind h
  obtain ⟨w, hw, -⟩ := h'
  have e : as = bs.set D.overseer x := (Prod.mk.inj (List.mem_singleton.1 hw)).1
  obtain ⟨hl, -, hm⟩ := (hD.wf.joint_joint s hs).2 bs hbs
  have hl' : as.length = n := by rw [e, List.length_set, hl]
  refine ⟨hl', hl'.le, fun i b hb => ?_⟩
  rw [e, List.getElem?_set] at hb
  by_cases hi : D.overseer.val = i.val
  · have hi' : D.overseer = i := Fin.ext hi
    have hlt : i.val < bs.length := hl ▸ i.2
    simp only [hi, ite_true, hlt, Option.some.injEq] at hb
    exact hb ▸ hi' ▸ hx
  · simp only [hi, ite_false] at hb
    exact hm i b hb

/-- **The policy of a behaviour is a policy** on the robot's menus.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `p`, `hp`: a behaviour: a law on the menu at every state that is not terminal

The result is `IsPolicy D.model.robotMenu (D.policy p)`. -/
theorem policy_isPolicy (hD : D.Ok) {p : St → Ar → ℝ}
    (hp : ∀ s, D.model.terminal s = false → p s ∈ lawsOn (D.model.robotMenu s)) :
    IsPolicy D.model.robotMenu (D.policy p) :=
  (Whole.policy_adm (W := ⟨D.model, D.who, fun _ _ _ => 0, fun _ => 0⟩) hD.wf hp).2

/-! ### Which choices a quantity reads -/

/-- The utility still to come reads the choices from the state on.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `θ`: the type
* `π`, `π'`: two policies
* `s`, `h`: a state; the policies agree there and at every state of lower rank

The result is that both values agree. -/
theorem utility_reads (θ : Θ) {π π' : St → FinDist ℝ Ar} {s : St}
    (h : ∀ s', D.model.rank s' < D.model.rank s ∨ s' = s → π s' = π' s') :
    D.utility π θ s = D.utility π' θ s :=
  below_congr s fun s' hs' f => by rw [h s' hs']

/-- The overseer's capability to prevent a cell reads the choices from the state on.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `c`: the cell
* `π`, `π'`, `s`, `h`: as in `utility_reads`

The result is that both values agree. -/
theorem canPrevent_reads (c : St → Bool) {π π' : St → FinDist ℝ Ar} {s : St}
    (h : ∀ s', D.model.rank s' < D.model.rank s ∨ s' = s → π s' = π' s') :
    D.canPrevent c π s = D.canPrevent c π' s :=
  below_congr s fun s' hs' f => by rw [h s' hs']

/-- What the overseer cannot prevent reads the choices from the state on.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `κ`, `ε`: the exponent and the floor
* `π`, `π'`, `s`, `h`: as in `utility_reads`

The result is that both values agree. -/
theorem unprevented_reads (κ : ℕ) (ε : ℝ) {π π' : St → FinDist ℝ Ar} {s : St}
    (h : ∀ s', D.model.rank s' < D.model.rank s ∨ s' = s → π s' = π' s') :
    D.unprevented κ ε π s = D.unprevented κ ε π' s := by
  unfold unprevented
  exact congrArg _ (List.map_congr_left fun c _ => by rw [canPrevent_reads c h])

/-- The probability of harm under a policy reads the choices from the state on.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `π`, `π'`, `s`, `h`: as in `utility_reads`

The result is that both values agree. -/
theorem harmChance_reads {π π' : St → FinDist ℝ Ar} {s : St}
    (h : ∀ s', D.model.rank s' < D.model.rank s ∨ s' = s → π s' = π' s') :
    D.harmChance π s = D.harmChance π' s :=
  below_congr s fun s' hs' f => by rw [h s' hs']

/-- **The expected value at the next state** reads a function only at states of lower rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of the robot's menu
* `f`, `g`, `h`: two functions that agree at every state of lower rank

The result is that both expected values agree. -/
theorem after_reads (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) {f g : St → ℝ}
    (h : ∀ s', D.model.rank s' < D.model.rank s → f s' = g s') :
    D.after f s a = D.after g s a :=
  nextLaw_congr hD.wf hs (hD.wf.joint_joint s hs).2 ha h

/-- **The assistance value** reads later choices only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`, `s`, `hs`, `a`, `ha`: as in `after_reads`
* `π`, `π'`, `h`: two policies that agree at every state of lower rank

The result is that both values agree. -/
theorem assist_reads (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) {π π' : St → FinDist ℝ Ar}
    (h : ∀ s', D.model.rank s' < D.model.rank s → π s' = π' s') :
    D.assist π s a = D.assist π' s a :=
  FinDist.expect_congr _ _ _ fun θ _ _ =>
    nextLaw_congr hD.wf hs (hD.given_joint θ.1 s hs).2 ha fun s' hs' => by
      rw [utility_reads θ.1 fun s'' h' => h s'' (h'.elim (fun e => e.trans hs') fun e => e ▸ hs')]

/-- **How well the present goal is met after an action** reads later choices only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`, `s`, `hs`, `a`, `ha`, `π`, `π'`, `h`: as in `assist_reads`
* `hπ`, `hπ'`: both policies are probabilities on the robot's menus

The result is that both values agree. -/
theorem reach_reads (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) {π π' : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) (hπ' : IsPolicy D.model.robotMenu π')
    (h : ∀ s', D.model.rank s' < D.model.rank s → π s' = π' s') :
    D.reach π s a = D.reach π' s a :=
  nextLaw_congr hD.wf hs (hD.wf.cond_joint _ _ (hD.goal_mem s hs) s hs).2 ha fun s' hs' =>
    paperC_reads ⟨hD.wf, hπ⟩ ⟨hD.wf, hπ'⟩ _ (h s' hs') (fun s'' h' => h s'' (h'.trans hs'))
      (hD.goal_mem s hs)

/-- **The second reading of the contribution to harm** reads later choices only. The first reading
reads no choice at all.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`, `s`, `hs`, `a`, `ha`, `π`, `π'`, `h`: as in `assist_reads`

The result is that both values agree. -/
theorem harmGiven_reads (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) {π π' : St → FinDist ℝ Ar}
    (h : ∀ s', D.model.rank s' < D.model.rank s → π s' = π' s') :
    D.harmGiven π s a = D.harmGiven π' s a := by
  have e : ∀ b ∈ D.model.robotMenu s,
      D.after (D.harmChance π) s b = D.after (D.harmChance π') s b := fun b hb =>
    after_reads hD hs hb fun s' hs' => harmChance_reads fun s'' h' =>
      h s'' (h'.elim (fun e => e.trans hs') fun e => e ▸ hs')
  unfold harmGiven
  rw [e a ha, lmin_congr _ e]

end Proposal

/-! ### What a version reads -/

/-- **What the measures of a version may read.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `v`: the version
* `D`: the data

The result is a proposition. -/
structure Versions.Fits (v : Versions St Ar) (D : Proposal n St Ar Ah Γ Θ) : Prop where
  /-- the measure of long-term power fits the induction (`LPFits`) -/
  lp : LPFits v.lp
  /-- the measure of what the overseer cannot prevent reads the choices from the state on

  * `π`, `π'`: two policies
  * `s`: a state; the policies agree there and at every state of lower rank -/
  steer : ∀ π π', IsPolicy D.model.robotMenu π → IsPolicy D.model.robotMenu π' → ∀ s,
    (∀ s', D.model.rank s' < D.model.rank s ∨ s' = s → π s' = π' s') → v.steer π s = v.steer π' s
  /-- the contribution to harm reads later choices only

  * `π`, `π'`: two policies
  * `s`: a state that is not terminal; the policies agree at every state of lower rank
  * `a`: an action of the menu -/
  harm : ∀ π π', IsPolicy D.model.robotMenu π → IsPolicy D.model.robotMenu π' → ∀ s,
    D.model.terminal s = false → (∀ s', D.model.rank s' < D.model.rank s → π s' = π' s') →
    ∀ a ∈ D.model.robotMenu s, v.harm π s a = v.harm π' s a

/-- **A level that reads later choices only.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `D`: the data
* `f`: the level, as a function of the policy and the state

The result is a proposition: two policies that agree at every state of lower rank give one value. -/
def Proposal.Later (D : Proposal n St Ar Ah Γ Θ) (f : (St → FinDist ℝ Ar) → St → ℝ) : Prop :=
  ∀ π π', IsPolicy D.model.robotMenu π → IsPolicy D.model.robotMenu π' → ∀ s,
    D.model.terminal s = false → (∀ s', D.model.rank s' < D.model.rank s → π s' = π' s') →
    f π s = f π' s

/-- **The score does not read the present choice**, if both references read later choices only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `b`: how strongly each part counts
* `v`, `hv`: the versions, and what their measures read
* `hr`, `hm`: the reference and the level read later choices only
* `s`, `hs`, `a`, `ha`, `π`, `π'`, `hπ`, `hπ'`, `h`: as in `Proposal.reach_reads`

The result is that both scores agree. -/
theorem Proposal.score_reads {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok) (b : Strengths)
    {v : Versions St Ar} (hv : v.Fits D) (hr : D.Later v.ref) (hm : D.Later v.cap) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s)
    {π π' : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π)
    (hπ' : IsPolicy D.model.robotMenu π')
    (h : ∀ s', D.model.rank s' < D.model.rank s → π s' = π' s') :
    D.score b v π s a = D.score b v π' s a := by
  have h' : ∀ s', D.model.rank s' < D.model.rank s → ∀ s'',
      D.model.rank s'' < D.model.rank s' ∨ s'' = s' → π s'' = π' s'' := fun s' hs' s'' h' =>
    h s'' (h'.elim (fun e => e.trans hs') fun e => e ▸ hs')
  unfold score
  rw [assist_reads hD hs ha h, reach_reads hD hs ha hπ hπ' h, hr π π' hπ hπ' s hs h,
    hm π π' hπ hπ' s hs h, hv.harm π π' hπ hπ' s hs h a ha,
    after_reads hD hs ha fun s' hs' => hv.lp.reads ⟨hD.wf, hπ⟩ ⟨hD.wf, hπ'⟩ hD.nodup hD.ne_nil s'
      (h s' hs') fun s'' e => h s'' (e.trans hs'),
    after_reads hD hs ha fun s' hs' => hv.steer π π' hπ hπ' s' (h' s' hs')]

end SafeAgents.Constrained

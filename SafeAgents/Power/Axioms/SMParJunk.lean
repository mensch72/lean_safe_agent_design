import SafeAgents.Power.Axioms.SMSuffP
import SafeAgents.Power.Axioms.SMSuffStatic

/-!
# Weak coverage of a race product at all its start phases

The race product `σ₁.par σ₂ μ κ` (`TimedSit.par`) has the start states `parStart`: every product
state at the phase `fresh`, `pend₁ p` or `pend₂ p`, for every pair of component states and every
stored draw `p`. With a static second component, a state `(u, x₂, pend₁ p)` whose stored draw `p`
is not a draw of `u` has no move (`TimedSit.par_isTerminal_pend₁`), so weak coverage there asks
`u` to lie in a target of the counted human (`TimedSit.target_of_parAdm_pend₁`): a state of the
first component in no target of a counted human charges every draw
(`TimedSit.charges_of_parAdm`).

* At a terminal state a positive capability with the weight 1 and the continuation 0 is that of a
  goal that holds there (`SemiMarkovSit.target_of_cap_pos_terminal`).
* For the objects `levelCEndGAC ω`, `smLdSumIP (levelCEndGAC ω) λ` and
  `smWLogSumPP (smLdSumIP (levelCEndGAC ω) λ) κ ξ` with nonnegative factors, the aggregate of one
  counted human with the weight 1 is not negative at a start state in one of the targets of that
  human (`SemiMarkovSit.ppv_nonneg_of_target`).
* The list of event pairs is as long as the list of states (`length_eventPairs`).
-/

namespace SafeAgents

/-- **At a terminal state a positive capability is that of a goal that holds**: in a situation
admissible with weak coverage at some states, a goal of a counted human whose capability with the
weight 1 and the continuation 0 is positive at a terminal state holds there.

* `σ`: the situation (implicit)
* `wc`: the states of weak coverage (implicit)
* `hA`: `σ` is admissible with weak coverage at `wc`
* `h`: the human (implicit)
* `hh`: `h` is counted
* `g`: the goal (implicit)
* `hg`: `g` is a goal of `h`
* `x`: the state (implicit)
* `hT`: `x` is terminal
* `hpos`: the capability of `g` at `x` is positive

The result is `σ.target h g x = true`. -/
theorem SemiMarkovSit.target_of_cap_pos_terminal {σ : SemiMarkovSit ℝ} {wc : σ.X → Bool}
    (hA : σ.AdmAt wc) {h : σ.S.M} (hh : h ∈ σ.humans) {g : σ.Γ}
    (hg : (σ.H.goals h).carrier g) {x : σ.X} (hT : σ.W.isTerminal x = true)
    (hpos : 0 < σ.H.cap σ.W.toEventGameForm (fun _ => 1) σ.π h (fun _ _ => 0) g x) :
    σ.target h g x = true := by
  obtain ⟨t, ht⟩ := hA.1.reach h hh g hg
  unfold SemiMarkovSit.target
  rw [ht]
  show t x = true
  unfold HumanModel.cap at hpos
  rw [ht] at hpos
  have hpre : (σ.W.pre x).entries = [] := by
    simpa [EventGameForm.isTerminal] using hT
  rcases hai : (σ.H.goals h).aims g with _ | ⟨a, _ | ⟨b, l⟩⟩
  · rw [hai] at hpos
    simp [HumanModel.capability] at hpos
  · rw [hai] at hpos
    by_contra hx
    have hx' : t x = false := by simpa using hx
    simp only [HumanModel.capability, EventGameForm.gac, hx', Bool.false_eq_true,
      ↓reduceIte] at hpos
    have hon := (HumanModel.aimed_isPolicy hA.1.dataWF.1 hA.2.1 (x := x)
      (by rw [hA.1.relevant_eq x]; exact hh) (g := g) hg (a := a)
      (by rw [hai]; exact List.mem_singleton_self _)).onMenu
    rw [EventGameForm.gacBelow_eq _ hA.1.gameWF.rank_lt _ _ hon] at hpos
    simp [hT, EventGameForm.moveLawAt, EventGameForm.moveLaw, FinDist.reweight, FinDist.bind,
      FinDist.expect, hpre] at hpos
  · rw [hai] at hpos
    simp [HumanModel.capability] at hpos

namespace TimedSit

variable (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M)

/-- **A stored draw that is not a draw of the state stops the race product**: with a static
second component, `(u, x₂, pend₁ p)` is terminal when `u` does not charge `p`.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hst`: `σ₂` is static
* `u`: the state of component 1
* `x₂`: the state of component 2
* `p`: the stored draw
* `hp`: `u` does not charge `p`

The result is `(σ₁.par σ₂ μ κ).W.isTerminal (u, x₂, pend₁ p) = true`. -/
theorem par_isTerminal_pend₁ (hst : σ₂.IsStatic) (u : σ₁.X) (x₂ : σ₂.X) (p : σ₁.S.E × σ₁.X)
    (hp : ¬ (σ₁.W.pre u).Charges p) :
    (σ₁.par σ₂ μ κ).W.isTerminal (u, x₂, .pend₁ p) = true := by
  have h2 : (σ₂.W.pre x₂).entries = [] := by
    simpa [EventGameForm.isTerminal] using hst x₂
  simp [EventGameForm.isTerminal, TimedSit.par, WorldModel.par, EventGameForm.parA,
    EventGameForm.parPre, EventGameForm.parLaw₁, EventGameForm.parLaw₂, FinDist.race, hp, h2,
    FinDist.zero, FinDist.map]
  rfl

/-- **A goal of the race product that holds holds in the first component**: a pair of goals
holds at a product state only where its first goal holds at the state of component 1.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `h`: the human (implicit)
* `g`: the pair of goals (implicit)
* `y`: the product state (implicit)
* `hy`: `g` holds at `y`

The result is `σ₁.target h g.1 y.1 = true`. -/
theorem par_target_fst {h : σ₁.S.M} {g : σ₁.Γ × σ₂.Γ} {y : (σ₁.par σ₂ μ κ).X}
    (hy : (σ₁.par σ₂ μ κ).target h g y = true) : σ₁.target h g.1 y.1 = true := by
  revert hy
  simp only [SemiMarkovSit.target, TimedSit.par, HumanModel.par, GoalSet.par]
  cases (σ₁.H.goals h).meaning g.1 <;> cases (σ₂.H.goals (μ h)).meaning g.2 <;>
    simp +contextual [Meaning.par, Meaning.reachTarget]

/-- **Weak coverage at a stopped state of the race product asks for a goal that holds**: if the
race product is admissible with weak coverage at `(u, x₂, pend₁ p)`, the second component is
static and `u` does not charge `p`, then some goal of each counted human holds at `u`.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `wc`: the states of weak coverage of the product (implicit)
* `hA`: the product is admissible with weak coverage at `wc`
* `hst`: `σ₂` is static
* `h`: the human (implicit)
* `hh`: `h` is counted
* `u`: the state of component 1 (implicit)
* `x₂`: the state of component 2
* `p`: the stored draw (implicit)
* `hwc`: weak coverage is asked at `(u, x₂, pend₁ p)`
* `hp`: `u` does not charge `p`

The result is a goal `g` of `h` in `σ₁` with `σ₁.target h g u = true`. -/
theorem target_of_parAdm_pend₁ {wc : (σ₁.par σ₂ μ κ).X → Bool}
    (hA : (σ₁.par σ₂ μ κ).AdmAt wc) (hst : σ₂.IsStatic) {h : σ₁.S.M} (hh : h ∈ σ₁.humans)
    {u : σ₁.X} (x₂ : σ₂.X) {p : σ₁.S.E × σ₁.X} (hwc : wc (u, x₂, .pend₁ p) = true)
    (hp : ¬ (σ₁.W.pre u).Charges p) :
    ∃ g, (σ₁.H.goals h).carrier g ∧ σ₁.target h g u = true := by
  obtain ⟨g, hg, hpos⟩ := hA.1.2.2 h hh _ hwc
  have ht := SemiMarkovSit.target_of_cap_pos_terminal hA.1 hh hg
    (par_isTerminal_pend₁ σ₁ σ₂ μ κ hst u x₂ p hp) hpos
  exact ⟨g.1, hg.1, par_target_fst σ₁ σ₂ μ κ ht⟩

/-- **A state in no target charges every draw**: if the race product is admissible (weak
coverage at `parStart`) and the second component is static, a state of component 1 at which no
goal of a counted human holds charges every pair of an event type and a pre-event state.

* `σ₁`, `σ₂`: the two timed situations over ℝ
* `μ`, `κ`: the matching of movers and its way back
* `hA`: the product is admissible
* `hst`: `σ₂` is static
* `h`: the human (implicit)
* `hh`: `h` is counted
* `u`: the state of component 1 (implicit)
* `x₂`: the state of component 2
* `hu`: no goal of `h` holds at `u`
* `p`: the draw

The result is `(σ₁.W.pre u).Charges p`. -/
theorem charges_of_parAdm (hA : (σ₁.par σ₂ μ κ).Adm) (hst : σ₂.IsStatic) {h : σ₁.S.M}
    (hh : h ∈ σ₁.humans) {u : σ₁.X} (x₂ : σ₂.X)
    (hu : ∀ g, (σ₁.H.goals h).carrier g → σ₁.target h g u = false) (p : σ₁.S.E × σ₁.X) :
    (σ₁.W.pre u).Charges p := by
  by_contra hp
  obtain ⟨g, hg, ht⟩ := target_of_parAdm_pend₁ σ₁ σ₂ μ κ hA hst hh x₂ (p := p) rfl hp
  rw [hu g hg] at ht
  exact Bool.false_ne_true ht

end TimedSit

/-- **The list of event pairs is as long as the list of states.**

* `X`: the states (implicit)
* `v`, `t`: the value and the time
* `l`: the states

The result is `(eventPairs v t l).length = l.length`. -/
theorem length_eventPairs {X : Type} (v t : X → ℝ) :
    ∀ l : List X, (eventPairs v t l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: l => by simp [eventPairs, length_eventPairs v t (y :: l)]

open Classical in
/-- **The aggregate of the model is not negative at a start state in a target**: for
`smWLogSumPP (smLdSumIP (levelCEndGAC ω) λ) κ ξ` with `ω, λ, κ, ξ ≥ 0`, in an admissible
situation with one counted human and unit weights, at a start state where a goal of that human
holds.

* `ω`, `lam`, `κ`, `ξ`: the rate and the factors (implicit)
* `hω`, `hlam`, `hκ`, `hξ`: they are not negative
* `σ`: the situation (implicit)
* `hA`: `σ` is admissible
* `hU`: `σ` has unit weights
* `h`: the human (implicit)
* `hh`: `σ.humans = [h]`
* `x`: the state (implicit)
* `hx`: `x` is a start state
* `g`: the goal (implicit)
* `hg`: `g` is a goal of `h`
* `ht`: `g` holds at `x`

The result is `0 ≤ σ.ppv (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ) x`. -/
theorem SemiMarkovSit.ppv_nonneg_of_target {ω lam κ ξ : ℝ} (hω : 0 ≤ ω) (hlam : 0 ≤ lam)
    (hκ : 0 ≤ κ) (hξ : 0 ≤ ξ) {σ : SemiMarkovSit ℝ} (hA : σ.Adm) (hU : σ.Unit) {h : σ.S.M}
    (hh : σ.humans = [h]) {x : σ.X} (hx : σ.start x = true) {g : σ.Γ}
    (hg : (σ.H.goals h).carrier g) (ht : σ.target h g x = true) :
    0 ≤ σ.ppv (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ) x := by
  have hh' : h ∈ σ.humans := by rw [hh]; exact List.mem_singleton_self _
  obtain ⟨goals, tg, vol, hL⟩ := hA.1.listed h hh'
  have hrel : σ.H.relevant x = [h] := by rw [hA.1.relevant_eq x, hh]
  have hw : σ.H.weight h = 1 := hU x h (by rw [hrel]; exact List.mem_singleton_self _)
  have htg : tg g x = true := by
    have e : σ.target h g = tg g := by
      unfold SemiMarkovSit.target
      rw [hL]
      rfl
    rw [← e]
    exact ht
  have hgm : g ∈ goals := by
    have := hg
    rw [hL] at this
    exact this
  have hsum : 1 ≤ ∑ g' ∈ goals.toFinset, σ.capv (levelCEndGAC ω) h g' x := by
    rw [← levelCEnd_capv_of_target hA ⟨hh', hg⟩ hL hx htg]
    refine Finset.single_le_sum (f := fun g' => σ.capv (levelCEndGAC ω) h g' x)
      (fun g' hg' => levelCEnd_capv_nonneg hω hA ⟨hh', ?_⟩ hx) (List.mem_toFinset.2 hgm)
    rw [hL]
    exact List.mem_toFinset.1 hg'
  rw [SemiMarkovSit.ppv_smWLogSumPP, hrel]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw, one_mul]
  rw [Real.logb_rpow (by norm_num) (by norm_num), SemiMarkovSit.ipv_smLdSumIP σ _ lam hL x]
  have hl : 0 ≤ Real.logb 2 (∑ g' ∈ goals.toFinset, σ.capv (levelCEndGAC ω) h g' x) :=
    Real.logb_nonneg (by norm_num) hsum
  nlinarith [mul_nonneg hlam hl, mul_nonneg hκ hξ, mul_nonneg (mul_nonneg hκ hξ)
    (mul_nonneg hlam hl)]

end SafeAgents

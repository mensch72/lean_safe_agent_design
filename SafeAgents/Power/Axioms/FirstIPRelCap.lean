import SafeAgents.Power.Axioms.FirstIPRelPar
import SafeAgents.Power.Axioms.PaperGAC
import SafeAgents.Power.Axioms.ParClockGac
import SafeAgents.Power.Axioms.ParPairComp
import SafeAgents.Power.Axioms.ParDecidedCap
import SafeAgents.Power.Axioms.ParStaticCap

/-!
# The paper's capability on the general layer: bounds and the product at a pair

For the capability `paperGAC` of the paper's family of rules with one rate `ω` of the humans, on
members of `coverageDomain` whose record satisfies its laws (`HumanModel.WF`):

* `paperGAC_mem_Icc`: the capability of a goal of a relevant human lies in `[0, 1]`;
* `one_le_sum_paperGAC`: at a state where a human is relevant, the sum of `C^ζ` over its goals is
  at least 1, since a goal that contains the state has the capability 1;
* `paperGAC_par_static`, `paperGAC_par_decided`: at a pair of states in the parallel evolution with
  a static component, or with a component decided at once, the capability of a pair of goals is the
  product of the capabilities, for own movers matched with own movers and components without waits
  inside events (and, for a component decided at once, a waypoint move at the end of its plays).
-/

namespace SafeAgents

section Bounds

variable {S : GameSig} {Γ X : Type}

/-- **The paper's capability of a reach goal with itself as its aim is the goal-attainment
capability** under the aimed policy, with the weight of the humans' rate.

* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `dr`, `dh`: the discounts of the robot and of the humans
* `W`: the world model
* `H`: the record
* `π`: the own policy
* `h`: the human
* `g`: the goal
* `tg`: the target states of `g`
* `hm`: `g` means reaching `tg`
* `ha`: the one aim of `g` is `g`

The result is the equality of the capability with `gac`, as functions of the state. -/
theorem paperGAC_eq_gac (dr dh : Discount ℝ) (W : WorldModel S X ℝ)
    (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ)
    {tg : X → Bool} (hm : (H.goals h).meaning g = Meaning.reach tg)
    (ha : (H.goals h).aims g = [g]) :
    (paperGAC (RuleFamily.paper dr dh)).val W H π h g
      = W.toEventGameForm.gac (W.toEventGameForm.weight dh.weight)
          (H.aimed W.toEventGameForm π h g) tg fun _ => 0 := by
  have hw := (DiscountRule.paper_weight dr dh W.toEventGameForm h).1
  simp only [paperGAC, RuleFamily.paper, hw, HumanModel.cap, hm, ha, HumanModel.capability]

/-- **The paper's capability of a goal of a relevant human lies in `[0, 1]`** on the members of
`coverageDomain` whose record satisfies its laws.

* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `dr`: the discount of the robot
* `ω`: the rate of the humans (implicit)
* `W`, `H`, `π`: the triple (implicit)
* `hw`: the weights of the moves at the rate `ω` lie in `[0, 1]`
* `hD`: it is a member of `coverageDomain`
* `hH`: the laws of the record
* `h`: the human (implicit)
* `x`: a state where `h` is relevant (implicit)
* `hh`: `h ∈ H.relevant x`
* `g`: the goal (implicit)
* `hg`: `g` is a goal of `h`
* `y`: the state at which the capability is read

The result is `C_h^g(y) ∈ [0, 1]`. -/
theorem paperGAC_mem_Icc (dr : Discount ℝ) {ω : ℝ} {W : WorldModel S X ℝ}
    {H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ} {π : Profile S ℝ}
    (hw : W.toEventGameForm.UnitWeight (W.toEventGameForm.weight (Discount.ofRate ω).weight))
    (hD : coverageDomain W H π)
    (hH : H.WF W.toEventGameForm GoalSet.toGoalFamily) {h : S.M} {x : X} (hh : h ∈ H.relevant x)
    {g : Γ} (hg : (H.goals h).carrier g) (y : X) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g y ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨⟨tg, hm⟩, ha⟩ := hD.2.2.2.1 h g hg
  rw [paperGAC_eq_gac dr _ W H π h g hm ha]
  exact parSG_gac_mem _ hD.1.form (HumanModel.aimed_isPolicy hH hD.2.1 hh (g := g) hg
    (by rw [ha]; exact List.mem_singleton.2 rfl)) hw y

/-- **At a state where a human is relevant the sum of `C^ζ` over its goals is at least 1**, on the
members of `coverageDomain` whose record satisfies its laws: a goal that contains the state has
the capability 1.

* `S`, `Γ`, `X`: the signature, the goal labels and the states (implicit)
* `dr`: the discount of the robot
* `ω`: the rate of the humans (implicit)
* `W`, `H`, `π`: the triple (implicit)
* `hw`: the weights of the moves at the rate `ω` lie in `[0, 1]`
* `hD`: it is a member of `coverageDomain`
* `hH`: the laws of the record
* `h`: the human (implicit)
* `x`: the state (implicit)
* `hh`: `h ∈ H.relevant x`
* `gl`: the list of the goals of `h` (implicit)
* `hgl`: it lists the goals of `h`
* `ζ`: the exponent

The result is `1 ≤ ∑_g C_h^g(x)^ζ`. -/
theorem one_le_sum_paperGAC (dr : Discount ℝ) {ω : ℝ} {W : WorldModel S X ℝ}
    {H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ} {π : Profile S ℝ}
    (hw : W.toEventGameForm.UnitWeight (W.toEventGameForm.weight (Discount.ofRate ω).weight))
    (hD : coverageDomain W H π)
    (hH : H.WF W.toEventGameForm GoalSet.toGoalFamily) {h : S.M} {x : X} (hh : h ∈ H.relevant x)
    {gl : List Γ} (hgl : ∀ g, (H.goals h).carrier g ↔ g ∈ gl) (ζ : ℝ) :
    1 ≤ (gl.map fun g =>
      (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x ^ ζ).sum := by
  obtain ⟨g, tg, hg, hm, hx⟩ := hD.2.2.2.2 x h hh
  have h1 : (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x = 1 := by
    rw [paperGAC_eq_gac dr _ W H π h g hm (hD.2.2.2.1 h g hg).2]
    simp [EventGameForm.gac, hx]
  have hle := List.single_le_sum (l := gl.map fun g =>
      (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x ^ ζ)
    (fun y hy => by
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hy
      exact Real.rpow_nonneg (paperGAC_mem_Icc dr hw hD hH hh ((hgl g').2 hg') x).1 ζ)
    _ (List.mem_map_of_mem ((hgl g).1 hg))
  simpa [h1] using hle

end Bounds

section Product

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ ℝ} {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ ℝ) Γ₁ X₁ ℝ}
  {π₁ : Profile S₁ ℝ} {W₂ : WorldModel S₂ X₂ ℝ}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ ℝ) Γ₂ X₂ ℝ} {π₂ : Profile S₂ ℝ} {μ : S₁.M → S₂.M}
  {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ}

/-- **At a pair with a component decided at once the paper's capability of a pair of goals is the
product of the capabilities.**

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`: the signatures, the goal labels and the states (implicit)
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared
* `W₁`, `H₁`, `π₁`, `W₂`, `H₂`, `π₂`: the two triples (implicit)
* `μ`, `κ`: the matching (implicit)
* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the two components (implicit)
* `dr`, `ω`: the discount of the robot and the rate of the humans
* `hμ`, `hm`: `μ` and `κ` are a matching, and every owner of a draw of `W₂` is matched back
* `ho`: a mover is own in `H₁` exactly if its match is own in `H₂`
* `hs₁`: a move of `W₁` inside an event has no wait
* `he₂`: every play of `W₂` ends with a waypoint move
* `ht₁`, `ht₂`, `hτ₁`, `hτ₂`: the times are in the states, and the event times
* `h₁`, `hH₁`, `h₂`, `hH₂`: both triples lie in `coverageDomain`, with the laws of the record
* `h`, `x₁`, `r`: the human, and the states of the two components (implicit)
* `hr`: component 2 is decided at once at `r` for the goals of `μ h`
* `hx`: the two states have the same time
* `hx₁`: every draw pending at `x₁` has an event time after `t₁ x₁`
* `hh₁`, `hh₂`: `h` is relevant at `x₁` and `μ h` at `r`
* `g₁`, `g₂`: the goals of `h` and of `μ h` (implicit)
* `hg₁`, `hg₂`: they are goals of the two records

The result is `C_h^(g₁, g₂)(x₁, r, fresh) = C_h^g₁(x₁) · C_{μ h}^g₂(r)`. -/
theorem paperGAC_par_decided (dr : Discount ℝ) (ω : ℝ) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (ho : ∀ i, H₂.own (μ i) = H₁.own i)
    (hs₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.wp m.e m.y = false →
      W₁.hold m = NoWait.noWait)
    (he₂ : W₂.toEventGameForm.WaypointBeforeEnd)
    (ht₁ : W₁.toEventGameForm.TimeInState WaitLaw.fixed t₁)
    (ht₂ : W₂.toEventGameForm.TimeInState WaitLaw.fixed t₂)
    (hτ₁ : W₁.toEventGameForm.EventTimes t₁ τ₁) (hτ₂ : W₂.toEventGameForm.EventTimes t₂ τ₂)
    (h₁ : coverageDomain W₁ H₁ π₁) (hH₁ : H₁.WF W₁.toEventGameForm GoalSet.toGoalFamily)
    (h₂ : coverageDomain W₂ H₂ π₂) (hH₂ : H₂.WF W₂.toEventGameForm GoalSet.toGoalFamily)
    {h : S₁.M} {x₁ : X₁} {r : X₂} (hr : DecidedAtOnceFor W₂ H₂ (μ h) t₂ τ₂ r)
    (hx : t₁ x₁ = t₂ r) (hx₁ : ∀ p, (W₁.pre x₁).Charges p → t₁ x₁ < τ₁ p.2)
    (hh₁ : h ∈ H₁.relevant x₁) (hh₂ : μ h ∈ H₂.relevant r) {g₁ : Γ₁} {g₂ : Γ₂}
    (hg₁ : (H₁.goals h).carrier g₁) (hg₂ : (H₂.goals (μ h)).carrier g₂) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂)
        (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂) (x₁, r, .fresh)
      = (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W₁ H₁ π₁ h g₁ x₁ *
        (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W₂ H₂ π₂ (μ h) g₂ r := by
  obtain ⟨⟨u₁, e₁⟩, a₁⟩ := h₁.2.2.2.1 h g₁ hg₁
  obtain ⟨u₂, e₂, hdec⟩ := hr.goals g₂ hg₂
  have a₂ := (h₂.2.2.2.1 (μ h) g₂ hg₂).2
  have hδ : (Discount.ofRate ω).weight (WaitLaw.fixed 0) = 1 := by
    show (WaitLaw.fixed 0 : WaitLaw ℝ).discount ω (expFactor ω) = 1
    rw [WaitLaw.discount_fixed, expFactor_zero]
  have e : ((HumanModel.par μ κ H₁ H₂).goals h).meaning (g₁, g₂)
      = Meaning.reach fun x => u₁ x.1 && u₂ x.2.1 := by
    show (Meaning.par ((H₁.goals h).meaning g₁) ((H₂.goals (μ h)).meaning g₂)) = _
    rw [e₁, e₂]
    rfl
  have a : ((HumanModel.par μ κ H₁ H₂).goals h).aims (g₁, g₂) = [(g₁, g₂)] := by
    show ((H₁.goals h).aims g₁).zip ((H₂.goals (μ h)).aims g₂) = _
    rw [a₁, a₂]
    rfl
  refine (congrFun (paperGAC_eq_gac dr _ (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂)
    (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂) e a) (x₁, r, .fresh)).trans ?_
  rw [paperGAC_eq_gac dr _ W₁ H₁ π₁ h g₁ e₁ a₁, paperGAC_eq_gac dr _ W₂ H₂ π₂ (μ h) g₂ e₂ a₂]
  exact parSG_gac_decided_closeWith W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed t₁ τ₁
    t₂ τ₂ hμ hm h₁.1.form h₂.1.form ht₁ ht₂ hτ₁ hτ₂ he₂ hs₁ (Discount.ofRate ω).weight hδ H₁.own
    H₂.own (fun i => by rw [ho i, Bool.and_self])
    (fun j hj => by rw [← ho (κ j), hμ.to_back j (hH₂.own_player j hj), hj]) π₁ π₂ (H₁.cond h g₁)
    (H₂.cond (μ h) g₂)
    (HumanModel.aimed_isPolicy hH₁ h₁.2.1 hh₁ (g := g₁) hg₁
      (by rw [a₁]; exact List.mem_singleton.2 rfl)).onMenu
    (HumanModel.aimed_isPolicy hH₂ h₂.2.1 hh₂ (g := g₂) hg₂
      (by rw [a₂]; exact List.mem_singleton.2 rfl)) u₁ u₂ _ r hdec hr.instant x₁ hx hx₁

/-- **At a pair with a static component the paper's capability of a pair of goals is the product of
the capabilities.**

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`: the signatures, the goal labels and the states (implicit)
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared
* `W₁`, `H₁`, `π₁`, `W₂`, `H₂`, `π₂`: the two triples (implicit)
* `μ`, `κ`: the matching (implicit)
* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the two components (implicit)
* `dr`, `ω`: the discount of the robot and the rate of the humans
* `ho`: a mover is own in `H₁` exactly if its match is own in `H₂`
* `hs₁`: a move of `W₁` inside an event has no wait
* `ht₁`, `hτ₁`: the time is in the states of `W₁`, and its event times
* `h₁`, `hH₁`, `h₂`, `hH₂`: both triples lie in `coverageDomain`, with the laws of the record
* `h`, `x₁`, `x₂`: the human, and the states of the two components (implicit)
* `hst`: `x₂` is terminal
* `hx`: the two states have the same time
* `hh₁`, `hh₂`: `h` is relevant at `x₁` and `μ h` at `x₂`
* `g₁`, `g₂`: the goals of `h` and of `μ h` (implicit)
* `hg₁`, `hg₂`: they are goals of the two records

The result is `C_h^(g₁, g₂)(x₁, x₂, fresh) = C_h^g₁(x₁) · C_{μ h}^g₂(x₂)`. -/
theorem paperGAC_par_static (dr : Discount ℝ) (ω : ℝ) (ho : ∀ i, H₂.own (μ i) = H₁.own i)
    (hs₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.wp m.e m.y = false →
      W₁.hold m = NoWait.noWait)
    (ht₁ : W₁.toEventGameForm.TimeInState WaitLaw.fixed t₁)
    (hτ₁ : W₁.toEventGameForm.EventTimes t₁ τ₁)
    (h₁ : coverageDomain W₁ H₁ π₁) (hH₁ : H₁.WF W₁.toEventGameForm GoalSet.toGoalFamily)
    (h₂ : coverageDomain W₂ H₂ π₂) (hH₂ : H₂.WF W₂.toEventGameForm GoalSet.toGoalFamily)
    {h : S₁.M} {x₁ : X₁} {x₂ : X₂} (hst : W₂.toEventGameForm.isTerminal x₂ = true)
    (hx : t₁ x₁ = t₂ x₂) (hh₁ : h ∈ H₁.relevant x₁) (hh₂ : μ h ∈ H₂.relevant x₂) {g₁ : Γ₁}
    {g₂ : Γ₂} (hg₁ : (H₁.goals h).carrier g₁) (hg₂ : (H₂.goals (μ h)).carrier g₂) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂)
        (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂) (x₁, x₂, .fresh)
      = (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W₁ H₁ π₁ h g₁ x₁ *
        (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W₂ H₂ π₂ (μ h) g₂ x₂ := by
  obtain ⟨⟨u₁, e₁⟩, a₁⟩ := h₁.2.2.2.1 h g₁ hg₁
  obtain ⟨⟨u₂, e₂⟩, a₂⟩ := h₂.2.2.2.1 (μ h) g₂ hg₂
  have e : ((HumanModel.par μ κ H₁ H₂).goals h).meaning (g₁, g₂)
      = Meaning.reach fun x => u₁ x.1 && u₂ x.2.1 := by
    show (Meaning.par ((H₁.goals h).meaning g₁) ((H₂.goals (μ h)).meaning g₂)) = _
    rw [e₁, e₂]
    rfl
  have a : ((HumanModel.par μ κ H₁ H₂).goals h).aims (g₁, g₂) = [(g₁, g₂)] := by
    show ((H₁.goals h).aims g₁).zip ((H₂.goals (μ h)).aims g₂) = _
    rw [a₁, a₂]
    rfl
  have hσ : (H₁.aimed W₁.toEventGameForm π₁ h g₁).OnMenu W₁.toEventGameForm :=
    (HumanModel.aimed_isPolicy hH₁ h₁.2.1 hh₁ (g := g₁) hg₁
      (by rw [a₁]; exact List.mem_singleton.2 rfl)).onMenu
  have hR₁ := h₁.1.form.rank_lt
  have hC₂ : W₂.toEventGameForm.gac (W₂.toEventGameForm.weight (Discount.ofRate ω).weight)
      (H₂.aimed W₂.toEventGameForm π₂ (μ h) g₂) u₂ (fun _ => 0) x₂ = if u₂ x₂ then 1 else 0 := by
    unfold EventGameForm.gac
    rw [parSG_gacBelow_terminal _ h₂.1.form.rank_lt _ _
      (HumanModel.aimed_isPolicy hH₂ h₂.2.1 hh₂ (g := g₂) hg₂
        (by rw [a₂]; exact List.mem_singleton.2 rfl)).onMenu _ _ hst]
  have hB : ∀ gg : X₁ → Bool, (∀ v, (u₁ v && u₂ x₂) = gg v) →
      (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).gacBelow
        ((W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).weight (Discount.ofRate ω).weight)
        ((HumanModel.par μ κ H₁ H₂).aimed (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm
          (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂))
        (fun x => u₁ x.1 && u₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh)
      = W₁.gacBelow (W₁.weight (Discount.ofRate ω).weight) (H₁.aimed W₁.toEventGameForm π₁ h g₁)
          gg (fun _ => 0) x₁ :=
    fun gg hgg => parA_gacBelow_static W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
      t₁ τ₁ t₂ τ₂ hR₁ ht₁ hτ₁ hs₁ _ _ _ hσ hst
      (fun e y => parSG_closeWith_inl W₁.toEventGameForm W₂.toEventGameForm μ κ WaitLaw.fixed
        t₁ τ₁ t₂ τ₂ H₁.own H₂.own (fun i => by rw [ho i, Bool.and_self]) π₁ π₂ (H₁.cond h g₁)
        (H₂.cond (μ h) g₂) e (y, x₂, .in₁ none)) _ gg (fun v _ => hgg v) _ (fun _ => 0)
      (fun _ _ => rfl) x₁ hx.ge
  refine (congrFun (paperGAC_eq_gac dr _ (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂)
    (Profile.par S₁ S₂ κ π₁ π₂) h (g₁, g₂) e a) (x₁, x₂, .fresh)).trans ?_
  rw [paperGAC_eq_gac dr _ W₁ H₁ π₁ h g₁ e₁ a₁, paperGAC_eq_gac dr _ W₂ H₂ π₂ (μ h) g₂ e₂ a₂, hC₂]
  unfold EventGameForm.gac
  by_cases htx : u₂ x₂ = true
  · rw [hB u₁ fun v => by simp [htx]]
    simp [htx]
  · rw [hB (fun _ => false) fun v => by simp [htx], parSG_gacBelow_false _ hR₁ _ _ hσ x₁]
    simp [htx]

end Product

end SafeAgents

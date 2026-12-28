import SafeAgents.Power.DecisionVerdicts
import SafeAgents.Power.CompoundLevels

/-!
# A soft choice when most of the cost lies ahead in any case

The soft rule of the published note is `π(a) ∝ (E_a V_L)^(−β/η)`, a power law on costs. If an action
matters only for today, its cost is `c a + W`, where `W` is the lack of power that lies ahead in any
case. The rule reads ratios of costs, so the larger `W`, the less the actions differ for it.

* **`powerLaw_near`**, `softRule_near`: if all costs lie between `W` and `W + s`, every probability
  is within a factor `exp (± β s/W)` of `1/n`, with `n` the number of actions.
* **`powerLaw_ahead`**: for `W → ∞` all actions are equally likely. `ahead_odds`: how the ratio of
  two probabilities falls.
* No rule on costs alone is better in this respect, unless it depends on the unit of the costs:
  `uniformForm_iff` in `SafeAgents/Power/DecisionFormsCost.lean`.
* `presentRule`: **costs in units of the present lack** `u`, that is `π(a) ∝ exp (−β c(a)/u)`. It
  reads one more number. A common later cost changes nothing (`presentRule_ahead`), and neither does
  another unit (`presentRule_unit`). **`presentForm_iff`**: it is the only form with these two
  properties and the axioms (D2), (D3), (D4) and (D6).

An example is in `Trial/Power/RampAhead.lean`. No form is chosen here (ruling 46).
-/

namespace SafeAgents

open Finset Filter Topology

variable {A : Type}

/-! ### The power law when most of the cost lies ahead in any case -/

/-- **How much a common later cost weakens a choice**, in plain numbers: the ratio of the
probabilities of a better and a worse action is at least 1, at most what it is without the common
cost, and at most `exp (β (y − x)/(x + W))`.

* `β`, `hβ`: how strongly the rule prefers lower costs, not negative where this is needed
* `x`, `y`, `hx`, `h`: the costs of the better and of the worse action, positive
* `W`, `hW`: the common later cost, not negative

The result has three parts, inequalities. -/
theorem ahead_odds {β x y W : ℝ} (hβ : 0 ≤ β) (hx : 0 < x) (h : x ≤ y) (hW : 0 ≤ W) :
    1 ≤ ((y + W) / (x + W)) ^ β ∧ ((y + W) / (x + W)) ^ β ≤ (y / x) ^ β ∧
      ((y + W) / (x + W)) ^ β ≤ Real.exp (β * ((y - x) / (x + W))) := by
  have hy : 0 < y := hx.trans_le h
  have hxW : 0 < x + W := by linarith
  have e : (y + W) / (x + W) = (y - x) / (x + W) + 1 := by
    rw [div_add_one hxW.ne']
    congr 1
    ring
  have h1 : 1 ≤ (y + W) / (x + W) := (one_le_div hxW).2 (by linarith)
  refine ⟨Real.one_le_rpow h1 hβ, Real.rpow_le_rpow (zero_le_one.trans h1) ?_ hβ, ?_⟩
  · rw [div_le_div_iff₀ hxW hx]
    nlinarith
  · rw [mul_comm β, Real.exp_mul]
    refine Real.rpow_le_rpow (zero_le_one.trans h1) ?_ hβ
    rw [e]
    exact Real.add_one_le_exp _

/-- The ratio of two probabilities under the power law is a power of the inverse ratio of the costs.

* `A`: the actions (implicit)
* `β`: how strongly the rule prefers lower costs, not negative where this is needed
* `l`, `c`, `hm`: the menu: the available actions and their costs, positive
* `a`, `b`, `ha`, `hb`: two available actions

The result is an equation. -/
theorem powerLaw_odds (β : ℝ) {l : List A} {c : A → ℝ} (hm : IsMenu costs l c) {a b : A}
    (ha : a ∈ l) (hb : b ∈ l) :
    actProb (powerLaw β) l c a = (c b / c a) ^ β * actProb (powerLaw β) l c b := by
  have h1 : 0 < c a := hm.mem a ha
  have h2 : 0 < c b := hm.mem b hb
  rw [actProb_powerLaw β hm ha, actProb_powerLaw β hm hb, Real.div_rpow h2.le h1.le,
    Real.rpow_neg h1.le, Real.rpow_neg h2.le]
  have h3 := (Real.rpow_pos_of_pos h2 β).ne'
  have h4 := (Real.rpow_pos_of_pos h1 β).ne'
  field_simp

/-- **If all costs lie between `W` and `W + s`, all actions are nearly equally likely**: every
probability is within a factor `exp (± β s/W)` of one over the number of actions.

* `A`: the actions (implicit)
* `β`, `hβ`: how strongly the rule prefers lower costs, not negative where this is needed
* `l`, `c`, `hm`: the menu: the available actions and their costs, positive
* `W`, `s`, `hW`, `h`: all costs lie between `W` and `W + s`; `W` is positive
* `a`, `ha`: an available action

The result has two parts, a lower and an upper bound. -/
theorem powerLaw_near {β : ℝ} (hβ : 0 ≤ β) {l : List A} {c : A → ℝ} (hm : IsMenu costs l c)
    {W s : ℝ} (hW : 0 < W) (h : ∀ a ∈ l, W ≤ c a ∧ c a ≤ W + s) {a : A} (ha : a ∈ l) :
    Real.exp (-(β * (s / W))) / l.length ≤ actProb (powerLaw β) l c a ∧
      actProb (powerLaw β) l c a ≤ Real.exp (β * (s / W)) / l.length := by
  have hn : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_iff.2 hm.ne_nil
  have hs0 : 0 ≤ s := by linarith [(h a ha).1, (h a ha).2]
  have hR := (powerLaw_isRule (A := A) β).isRuleOn costs
  have hp : ∀ b ∈ l, 0 ≤ actProb (powerLaw β) l c b := fun b hb => by
    rw [actProb_powerLaw β hm hb]
    exact div_nonneg (Real.rpow_nonneg (hm.mem b hb).le _) (List.sum_nonneg fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact Real.rpow_nonneg (hm.mem z hz).le _)
  have key : ∀ a ∈ l, ∀ b ∈ l, actProb (powerLaw β) l c a ≤
      Real.exp (β * (s / W)) * actProb (powerLaw β) l c b := fun a ha b hb => by
    rw [powerLaw_odds β hm ha hb]
    refine mul_le_mul_of_nonneg_right ?_ (hp b hb)
    have h1 : 0 < c a := hm.mem a ha
    have h2 : 0 < c b := hm.mem b hb
    rw [mul_comm β, Real.exp_mul]
    refine Real.rpow_le_rpow (div_nonneg h2.le h1.le) ?_ hβ
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [div_le_iff₀ h1]
    have h3 : s ≤ s / W * c a := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hW]
      exact mul_le_mul_of_nonneg_left (h a ha).1 hs0
    nlinarith [(h a ha).1, (h b hb).2]
  have hsum := hR.sum_actProb hm
  have hE := Real.exp_pos (β * (s / W))
  constructor
  · rw [div_le_iff₀ hn, Real.exp_neg, inv_le_iff_one_le_mul₀ hE]
    have h1 : (l.map (actProb (powerLaw β) l c)).sum ≤
        (l.map fun _ => Real.exp (β * (s / W)) * actProb (powerLaw β) l c a).sum :=
      List.sum_le_sum fun b hb => key b hb a ha
    rw [hsum, List.map_const', List.sum_replicate, nsmul_eq_mul] at h1
    linarith
  · rw [le_div_iff₀ hn]
    have h1 : (l.map fun _ => actProb (powerLaw β) l c a).sum ≤
        (l.map fun b => Real.exp (β * (s / W)) * actProb (powerLaw β) l c b).sum :=
      List.sum_le_sum fun b hb => key a ha b hb
    rw [List.sum_map_mul_left, hsum, List.map_const', List.sum_replicate, nsmul_eq_mul] at h1
    linarith

/-- **The more lies ahead in any case, the more random is the choice**: if a common cost `W` is
added to all costs, every probability tends to one over the number of actions for `W → ∞`.

* `A`: the actions (implicit)
* `β`, `hβ`: how strongly the rule prefers lower costs, not negative where this is needed
* `l`, `c`, `hm`: the menu: the available actions and their costs, positive
* `a`, `ha`: an available action

The result is a limit. -/
theorem powerLaw_ahead {β : ℝ} (hβ : 0 ≤ β) {l : List A} {c : A → ℝ} (hm : IsMenu costs l c)
    {a : A} (ha : a ∈ l) :
    Tendsto (fun W => actProb (powerLaw β) l (fun x => c x + W) a) atTop
      (𝓝 (1 / l.length)) := by
  obtain ⟨s, hs⟩ : ∃ s, ∀ a ∈ l, c a ≤ s :=
    ⟨(l.map c).sum, fun a ha => List.single_le_sum (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact (hm.mem z hz).le) _ (List.mem_map_of_mem ha)⟩
  have h0 : Tendsto (fun W : ℝ => β * (s / W)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := s)).div_atTop (tendsto_id (α := ℝ) (x := atTop))
    simpa using h.const_mul β
  have h1 : Tendsto (fun W : ℝ => Real.exp (-(β * (s / W))) / l.length) atTop
      (𝓝 (1 / l.length)) := by
    have h := ((Real.continuous_exp.tendsto _).comp h0.neg).div_const (l.length : ℝ)
    simpa using h
  have h2 : Tendsto (fun W : ℝ => Real.exp (β * (s / W)) / l.length) atTop
      (𝓝 (1 / l.length)) := by
    have h := ((Real.continuous_exp.tendsto _).comp h0).div_const (l.length : ℝ)
    simpa using h
  have h3 : ∀ W : ℝ, 0 < W → _ := fun W hW =>
    powerLaw_near hβ (c := fun x => c x + W)
      ⟨hm.ne_nil, hm.nodup, fun x hx => Set.mem_Ioi.2 (add_pos (hm.mem x hx) hW)⟩ hW
      (s := s) (fun b hb => ⟨by linarith [Set.mem_Ioi.1 (hm.mem b hb)], by linarith [hs b hb]⟩) ha
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
    ((eventually_gt_atTop 0).mono fun W hW => (h3 W hW).1)
    ((eventually_gt_atTop 0).mono fun W hW => (h3 W hW).2)

/-- The same for the soft rule of the published note, with the numbers `V_L` as costs: if they all
lie between `W` and `W + s`, every probability is within a factor `exp (± (β/η) s/W)` of one over
the number of actions.

* `A`: the actions (implicit)
* `t`, `a`, `ha`: the available actions, and one of them
* `β`, `hβ`: how strongly the rule prefers lower costs, not negative where this is needed
* `η`, `hη`: the exponent of the level L, positive
* `V`: the number `V_L` after each action (implicit)
* `W`, `s`, `hW`, `h`: all costs lie between `W` and `W + s`; `W` is positive

The result has two parts, a lower and an upper bound. -/
theorem softRule_near {t : Finset A} {β η : ℝ} (hβ : 0 ≤ β) (hη : 0 < η) {V : A → ℝ} {W s : ℝ}
    (hW : 0 < W) (h : ∀ a ∈ t, W ≤ V a ∧ V a ≤ W + s) {a : A} (ha : a ∈ t) :
    Real.exp (-(β / η * (s / W))) / t.card ≤ softRule t β (fun a => levelL η (V a)) a ∧
      softRule t β (fun a => levelL η (V a)) a ≤ Real.exp (β / η * (s / W)) / t.card := by
  have hm : IsMenu costs t.toList V := ⟨Finset.Nonempty.toList_ne_nil ⟨a, ha⟩, t.nodup_toList,
    fun b hb => Set.mem_Ioi.2 (hW.trans_le (h b (Finset.mem_toList.1 hb)).1)⟩
  have e : softRule t β (fun a => levelL η (V a)) a = actProb (powerLaw (β / η)) t.toList V a := by
    rw [softRule_levelL β η (fun b hb => hW.trans_le (h b hb).1) ha,
      actProb_powerLaw _ hm (Finset.mem_toList.2 ha), Finset.sum_map_toList]
  have h1 := powerLaw_near (div_nonneg hβ hη.le) hm hW
    (fun b hb => h b (Finset.mem_toList.1 hb)) (Finset.mem_toList.2 ha)
  rwa [Finset.length_toList, ← e] at h1

/-! ### Costs in units of the present lack -/

/-- **The rule in units of the present lack**: `π(a) ∝ exp (−β c(a)/u)`, where `u` is a cost that
stands for the present, for example the lack of power right before the choice if it went on.

* `A`: the actions (implicit)
* `β`: how strongly the rule prefers lower costs, not negative where this is needed
* `u`: the present lack

The result is the rule on costs. -/
noncomputable def presentRule (β u : ℝ) : DecisionRule ℝ A := expRule (β / u)

/-- **Another unit changes nothing**, for a rule that also reads the present lack `u`: a common
factor of all costs and of `u` leaves the probabilities as they are.

* `A`: the actions (implicit)
* `r`: the rule for each present lack

The result is that proposition. -/
def AxiomD5Present (r : ℝ → DecisionRule ℝ A) : Prop :=
  ∀ k u : ℝ, 0 < k → 0 < u → ∀ l c, IsMenu costs l c →
    ∀ a ∈ l, actProb (r (k * u)) l (fun b => k * c b) a = actProb (r u) l c a

/-- The ratio of two probabilities depends only on the difference of the costs, in units of the
present lack.

* `A`: the actions (implicit)
* `β`: how strongly the rule prefers lower costs, not negative where this is needed
* `u`: the present lack
* `l`, `c`: the menu: the available actions and their costs, positive
* `hl`: no action is listed twice
* `a`, `b`, `ha`, `hb`: two available actions

The result is an equation. -/
theorem presentRule_odds (β u : ℝ) {l : List A} (c : A → ℝ) (hl : l.Nodup) {a b : A} (ha : a ∈ l)
    (hb : b ∈ l) : actProb (presentRule β u) l c a =
      Real.exp (β * ((c b - c a) / u)) * actProb (presentRule β u) l c b := by
  rw [presentRule, expRule, actProb_luceRule _ hl c ha, actProb_luceRule _ hl c hb, ← mul_div_assoc,
    ← Real.exp_add]
  congr 2
  ring

/-- **What lies ahead in any case has no influence** on the rule in units of the present lack.

* `A`, `β`, `l`, `c`, `hm`, `W`, `a`, `ha`: as in `powerLaw_near`
* `u`: the present lack
* `hW`: the common later cost, not negative

The result is an equation. -/
theorem presentRule_ahead (β u : ℝ) {l : List A} {c : A → ℝ} (hm : IsMenu costs l c) {W : ℝ}
    (hW : 0 ≤ W) {a : A} (ha : a ∈ l) :
    actProb (presentRule β u) l (fun x => c x + W) a = actProb (presentRule β u) l c a :=
  expRule_axiomD5Shift (β / u) W l c hm
    ⟨hm.ne_nil, hm.nodup, fun x hx =>
        Set.mem_Ioi.2 (add_pos_of_pos_of_nonneg (hm.mem x hx) hW)⟩ a ha

/-- The rule in units of the present lack does not depend on the unit.

* `A`: the actions (implicit)
* `β`: how strongly the rule prefers lower costs, not negative where this is needed

The result is that the axiom holds. -/
theorem presentRule_unit (β : ℝ) : AxiomD5Present fun u => (presentRule β u : DecisionRule ℝ A) :=
  fun k u hk hu l c hm a ha => by
    simp only [presentRule, expRule]
    rw [actProb_luceRule _ hm.nodup _ ha, actProb_luceRule _ hm.nodup _ ha]
    have e : ∀ x : ℝ, β / (k * u) * (k * x) = β / u * x := fun x => by
      field_simp
    simp only [e]

/-- **The rule in units of the present lack is the only one**: for at least three actions, a family
of rules, one for each `u`, has the axioms (D2), (D3), (D4), (D5′) and (D6) and does not depend on
the unit exactly if it is `presentRule β` with some `β ≥ 0`.

* `A`: the actions (implicit)
* `hA`: there are three different actions
* `r`, `hr`: the rule for each present lack; it obeys the laws of a decision rule

The result is the equivalence. -/
theorem presentForm_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : ℝ → DecisionRule ℝ A}
    (hr : ∀ u, (r u).IsRule) :
    ((∀ u, 0 < u → AxiomD2 costs (r u) ∧ AxiomD3 costs (r u) ∧ AxiomD4 costs (r u) ∧
        AxiomD5Shift (r u) ∧ AxiomD6 costs id (r u)) ∧ AxiomD5Present r) ↔
      ∃ β : ℝ, 0 ≤ β ∧ ∀ u, 0 < u → SameOn costs (r u) (presentRule β u) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨β, hβ, h3⟩ := (expForm_iff hA (hr 1)).1 (h1 1 one_pos)
    refine ⟨β, hβ, fun u hu l c hm a ha => ?_⟩
    have hm' : IsMenu costs l (fun b => c b / u) :=
      ⟨hm.ne_nil, hm.nodup, fun b hb => Set.mem_Ioi.2 (div_pos (hm.mem b hb) hu)⟩
    have e : (fun b => u * (c b / u)) = c := funext fun b => mul_div_cancel₀ _ hu.ne'
    have h4 := h2 u 1 hu one_pos l _ hm' a ha
    have h5 := presentRule_unit (A := A) β u 1 hu one_pos l _ hm' a ha
    simp only [mul_one, e] at h4 h5
    rw [h4, h5, h3 l _ hm' a ha, presentRule, div_one]
  · rintro ⟨β, hβ, h⟩
    refine ⟨fun u hu => (expForm_iff hA (hr u)).2 ⟨β / u, div_nonneg hβ hu.le, h u hu⟩,
      fun k u hk hu l c hm a ha => ?_⟩
    have hm' : IsMenu costs l (fun b => k * c b) :=
      ⟨hm.ne_nil, hm.nodup, fun b hb => Set.mem_Ioi.2 (mul_pos hk (hm.mem b hb))⟩
    rw [h _ (mul_pos hk hu) l _ hm' a ha, h u hu l c hm a ha]
    exact presentRule_unit β k u hk hu l c hm a ha

end SafeAgents

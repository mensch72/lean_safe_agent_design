import SafeAgents.Power.Axioms.DecisionRuleChain
import SafeAgents.Power.DecisionNames
import Trial.Rules.RefAxiomsMap

/-!
# The present level under a choice for long-term power alone, characterised as a reference

The version `powerOnly` takes the long-term power that people would have at `s` if the robot chose
there softly for long-term power alone, `r = Λ(π)` with `π(a) ∝ e^(β ℓ a)`. Here it is
characterised through the choice that it imagines, a rule `K` that reads the levels after the
available actions and nothing else ((R20), `RefImagined`), with the axioms on such rules of
`SafeAgents/Power/DecisionAxioms.lean`.

* **`powerAt_iff`**: for a type with three different actions, a reference is the present level under
  an imagined choice that meets (D3), no available action is excluded, (D4), Luce's axiom, and
  (D6), a higher level never has the lower probability, and it meets (R3), a common shift, if and
  only if it is this reference for a number `β ≥ 0`; and there is only one such number. For `β = 0`
  the robot is imagined to choose blindly.
* **`powerOnly_iff`**: with the strict (D6), a higher level has the higher probability: if and only
  if it is this reference with a number `β > 0`, the version `powerOnly` with `β_P = β`.

That the names of the actions do not matter (D2) follows from the other axioms, `names_of_order` and
`names_of_strict` in `SafeAgents/Power/DecisionNames.lean`. (R3) is asked of the reference alone.
That it gives the exponential form of the choice is read off from choice points whose `Λ` is the
probability of one action (`RefImagined.shift`).

Quoted: `luceForm_iff` and `shiftRatio_exp`, theorems of the repository on decision rules.

Definition: `powerAt`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-- **The reference of a robot that is imagined to choose softly for long-term power alone**, with
the sharpness `β`: `r = Λ(π)` with `π(a) ∝ e^(β ℓ a)`. For `β = β_P` it is the version `powerOnly`
(`powerAt_eq`).

* `A`: the actions
* `β`: the sharpness

The result is the reference. -/
def powerAt (β : ℝ) : Ref A := fun c r =>
  r = c.present (boltz c.menu fun b => β * c.after b).toFinsupp

/-- `powerAt` with the sharpness `β_P` is the version `powerOnly`.

* `A`: the actions
* `P`: the numbers of the rule

The result is the equality of the two references. -/
theorem powerAt_eq (P : Par) : powerAt (A := A) P.betaP = powerOnly P := rfl

/-- The rule that `powerAt β` imagines.

* `A`: the actions
* `β`: the sharpness

The result is (R20) for `powerAt β` and the Luce rule with the weight `e^(β x)` of a level `x`. -/
theorem powerAt_imagined (β : ℝ) :
    RefImagined (luceRule fun x => Real.exp (β * x)) (powerAt (A := A) β) :=
  ⟨luceRule_isRuleOn fun _ _ => Real.exp_pos _, fun _ _ _ => Iff.rfl⟩

/-- `powerAt β` meets (R3).

* `A`: the actions
* `β`: the sharpness

The result is `RefShift`. -/
theorem powerAt_shift (β : ℝ) : RefShift (powerAt (A := A) β) := by
  intro c _ δ r hr
  have h : r = c.present (boltz c.menu fun b => β * c.after b).toFinsupp := hr
  show r + δ = c.present (boltz c.menu fun b => β * (c.after b + δ)).toFinsupp + δ
  rw [h, boltz_shift (β * δ) fun a _ => mul_add β (c.after a) δ]

/-- **What the common shift says of the imagined choice**: it does not change the probability of an
available action.

* `A`: the actions
* `K`, `R`: the rule and the reference (implicit)
* `h`: `R` is the present level under the choice by `K`
* `h3`: (R3)
* `l`: the menu (implicit)
* `hl`, `hn`: it is not empty, and no action is listed twice
* `ℓ`: the levels
* `t`: the shift
* `a`: the action

The result is the equality of the two probabilities. -/
theorem RefImagined.shift {K : DataRule ℝ A} {R : Ref A} (h : RefImagined K R) (h3 : RefShift R)
    {l : List A} (hl : l ≠ []) (hn : l.Nodup) (ℓ : A → ℝ) (t : ℝ) (a : A) :
    actProb K l (fun b => ℓ b + t) a = actProb K l ℓ a := by
  have hc : (⟨l, ℓ, fun _ => 0, fun p => p a, 0⟩ : ChoicePoint A).Ok :=
    ⟨hl, hn, (continuous_apply a).continuousOn⟩
  have e : actProb K l ℓ a + t = actProb K l (fun b => ℓ b + t) a + t :=
    (h.2 _ (hc.shift t) _).1 (h3 _ hc t _ ((h.2 _ hc _).2 rfl))
  exact (add_right_cancel e).symm

/-- An imagined choice gives an action that is not available the probability 0.

* `A`: the actions
* `K`: the rule (implicit)
* `hK`: it obeys the laws of a rule
* `l`: the menu (implicit)
* `hl`, `hn`: it is not empty, and no action is listed twice
* `ℓ`: the levels
* `a`: the action (implicit)
* `ha`: it is not available

The result is the probability 0. -/
theorem actProb_out {K : DataRule ℝ A} (hK : K.IsRuleOn Set.univ) {l : List A} (hl : l ≠ [])
    (hn : l.Nodup) (ℓ : A → ℝ) {a : A} (ha : a ∉ l) : actProb K l ℓ a = 0 := by
  classical
  rw [actProb, FinDist.toFinsupp_apply]
  exact FinDist.weight_eq_zero_of_not_charges _ a fun h =>
    ha (hK.onList l ℓ a ⟨hl, hn, fun _ _ => trivial⟩ h)

/-- **The weight function of the imagined choice is an exponential function.**

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ
* `K`, `R`: the rule and the reference (implicit)
* `h`: `R` is the present level under the choice by `K`
* `h3`: (R3)
* `v`: the weight function (implicit)
* `hv`: it is positive
* `hs`: `K` is the Luce rule with the weights `v`
* `hm`: a higher level has no lower weight

The result: `R` is `powerAt β` for a number `β ≥ 0`. -/
theorem RefImagined.exists_powerAt {a b : A} (hab : a ≠ b) {K : DataRule ℝ A} {R : Ref A}
    (h : RefImagined K R) (h3 : RefShift R) {v : ℝ → ℝ} (hv : ∀ x, 0 < v x)
    (hs : SameOn Set.univ K (luceRule v)) (hm : Monotone v) :
    ∃ β : ℝ, 0 ≤ β ∧ SameRef R (powerAt β) := by
  classical
  have hn : [a, b].Nodup := by simp [hab]
  have hmenu : ∀ ℓ : A → ℝ, IsMenu Set.univ [a, b] ℓ := fun ℓ =>
    isMenu_pair hab trivial trivial
  have hr : ∀ x y t, v (x + t) * v y = v (y + t) * v x := fun x y t => by
    obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = x ∧ ℓ b = y :=
      ⟨fun u => if u = a then x else y, ite_eq_left rfl, ite_eq_right hab.symm⟩
    have e := h.shift h3 (List.cons_ne_nil a [b]) hn ℓ t a
    rw [hs _ _ (hmenu _) a (by simp), hs _ _ (hmenu _) a (by simp),
      actProb_luceRule v hn _ (by simp), actProb_luceRule v hn _ (by simp)] at e
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ha, hb] at e
    rw [div_eq_div_iff (add_pos (hv _) (hv _)).ne' (add_pos (hv _) (hv _)).ne'] at e
    linarith
  obtain ⟨β, k, hβ, hk, hvk⟩ := shiftRatio_exp (D := Set.univ) (v := fun x => v (-x))
    (fun _ _ _ _ => trivial) (fun x _ => hv _)
    (fun x _ y _ hxy => hm (neg_le_neg hxy))
    (fun x _ y _ t _ => by
      have e := hr (-x) (-y) (-t)
      simp only [neg_add] at e ⊢
      exact e) (Set.mem_univ (0 : ℝ))
  have hvx : ∀ x, v x = k * Real.exp (β * x) := fun x => by
    have e := hvk (-x) trivial
    rw [neg_neg] at e
    rw [e, mul_neg, neg_neg]
  refine ⟨β, hβ, fun c hc r => ?_⟩
  have e : actProb K c.menu c.after = (boltz c.menu fun b => β * c.after b).toFinsupp := by
    funext x
    by_cases hx : x ∈ c.menu
    · rw [hs _ _ ⟨hc.ne_nil, hc.nodup, fun _ _ => trivial⟩ x hx, actProb_luceRule v hc.nodup _ hx,
        boltz_apply hc.nodup _ hx, hvx]
      have e1 : (c.menu.map fun y => v (c.after y)) =
          c.menu.map fun y => k * Real.exp (β * c.after y) :=
        List.map_congr_left fun y _ => hvx _
      rw [e1, List.sum_map_mul_left, mul_div_mul_left _ _ hk.ne']
    · rw [actProb_out h.1 hc.ne_nil hc.nodup _ hx, boltz_apply_out _ hx]
  rw [h.2 c hc r, e]
  exact Iff.rfl

/-- Two such references that are the same have the same sharpness.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ
* `β`, `β'`: the two numbers (implicit)
* `h`: the references are the same

The result is `β = β'`. -/
theorem powerAt_inj {a b : A} (hab : a ≠ b) {β β' : ℝ}
    (h : SameRef (powerAt (A := A) β) (powerAt β')) : β = β' := by
  classical
  obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 1 ∧ ℓ b = 0 :=
    ⟨fun u => if u = a then 1 else 0, ite_eq_left rfl, ite_eq_right hab.symm⟩
  have hn : [a, b].Nodup := by simp [hab]
  have hc : (⟨[a, b], ℓ, fun _ => 0, fun p => p a, 0⟩ : ChoicePoint A).Ok :=
    ⟨List.cons_ne_nil _ _, hn, (continuous_apply a).continuousOn⟩
  have e : (boltz [a, b] fun u => β * ℓ u).toFinsupp a =
      (boltz [a, b] fun u => β' * ℓ u).toFinsupp a := (h _ hc _).1 rfl
  rw [boltz_apply hn _ (by simp), boltz_apply hn _ (by simp)] at e
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ha, hb, mul_one,
    mul_zero, Real.exp_zero] at e
  rw [div_eq_div_iff (by positivity) (by positivity)] at e
  exact Real.exp_injective (by linarith)

/-! ### The characterisations -/

/-- **The level under an imagined choice, characterised**: at least three actions. A reference is
the present level under a choice that meets (D3), (D4) and (D6), and it meets (R3), if and only if
it is `powerAt β` for a number `β ≥ 0`; and there is only one such number.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the reference

The result is the equivalence. -/
theorem powerAt_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (R : Ref A) :
    ((∃ K : DataRule ℝ A, RefImagined K R ∧ AxiomD3 Set.univ K ∧ AxiomD4 Set.univ K ∧
      AxiomD6 Set.univ (fun x => -x) K) ∧ RefShift R) ↔
      ∃! β : ℝ, 0 ≤ β ∧ SameRef R (powerAt β) := by
  classical
  have hA' := hA
  obtain ⟨a, b, -, hab, -, -⟩ := hA'
  constructor
  · rintro ⟨⟨K, hK, h3, h4, h6⟩, hR⟩
    obtain ⟨v, hv, hs⟩ := (luceForm_iff hA hK.1).1 ⟨names_of_order hA hK.1 h4 h6, h3, h4⟩
    have hv' : ∀ x, 0 < v x := fun x => hv x trivial
    have hm : Monotone v := fun x y hxy => by
      obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = y ∧ ℓ b = x :=
        ⟨fun u => if u = a then y else x, ite_eq_left rfl, ite_eq_right hab.symm⟩
      have hn : [a, b].Nodup := by simp [hab]
      have hmenu : IsMenu Set.univ [a, b] ℓ := isMenu_pair hab trivial trivial
      have e := h6 _ _ hmenu a (by simp) b (by simp) (by
        show -(ℓ a) ≤ -(ℓ b)
        rw [ha, hb]
        exact neg_le_neg hxy)
      rw [hs _ _ hmenu a (by simp), hs _ _ hmenu b (by simp), actProb_luceRule v hn _ (by simp),
        actProb_luceRule v hn _ (by simp), ha, hb] at e
      refine (div_le_div_iff_of_pos_right ?_).1 e
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact add_pos (hv' _) (hv' _)
    obtain ⟨β, hβ, h⟩ := hK.exists_powerAt hab hR hv' hs hm
    exact ⟨β, ⟨hβ, h⟩, fun β' h' =>
      powerAt_inj hab fun c hc r => (h'.2 c hc r).symm.trans (h c hc r)⟩
  · rintro ⟨β, ⟨hβ, h⟩, -⟩
    refine ⟨⟨luceRule fun x => Real.exp (β * x), ⟨(powerAt_imagined β).1, h⟩,
      luceRule_axiomD3 fun _ _ => Real.exp_pos _, luceRule_axiomD4 _ _,
      fun l x hm a ha b hb hab => ?_⟩, h.symm.refShift (powerAt_shift β)⟩
    rw [actProb_luceRule _ hm.nodup _ ha, actProb_luceRule _ hm.nodup _ hb]
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_)
      (sum_exp_pos hm.ne_nil fun b => β * x b).le
    exact mul_le_mul_of_nonneg_left (neg_le_neg_iff.1 hab) hβ

/-- **The power only version, characterised**: at least three actions. A reference is the present
level under a choice that meets (D3), (D4) and the strict (D6), and it meets (R3), if and only if it
is `powerAt β` for a number `β > 0`, that is, `powerOnly` with `β_P = β`; and there is only
one such number.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the reference

The result is the equivalence. -/
theorem powerOnly_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (R : Ref A) :
    ((∃ K : DataRule ℝ A, RefImagined K R ∧ AxiomD3 Set.univ K ∧ AxiomD4 Set.univ K ∧
      AxiomD6Strict Set.univ (fun x => -x) K) ∧ RefShift R) ↔
      ∃! β : ℝ, 0 < β ∧ SameRef R (powerAt β) := by
  classical
  have hA' := hA
  obtain ⟨a, b, -, hab, -, -⟩ := hA'
  constructor
  · rintro ⟨⟨K, hK, h3, h4, h6⟩, hR⟩
    have h2 : AxiomD2 Set.univ K := names_of_strict hA hK.1 h3 h4 h6
      ⟨0, trivial, -1, trivial, by norm_num⟩ (fun t _ u _ h => ⟨(t + u) / 2, trivial, by
        constructor <;> linarith⟩) fun a b hab t _ u _ => by
      have e := hK.shift hR (List.cons_ne_nil a [b]) (by simp [hab]) (fun _ => t) (u - t) a
      rw [← e, add_sub_cancel]
    obtain ⟨v, hv, hs⟩ := (luceForm_iff hA hK.1).1 ⟨h2, h3, h4⟩
    have hv' : ∀ x, 0 < v x := fun x => hv x trivial
    have hn : [a, b].Nodup := by simp [hab]
    have hlt : ∀ x y, x < y → v x < v y := fun x y hxy => by
      obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = y ∧ ℓ b = x :=
        ⟨fun u => if u = a then y else x, ite_eq_left rfl, ite_eq_right hab.symm⟩
      have hmenu : IsMenu Set.univ [a, b] ℓ := isMenu_pair hab trivial trivial
      have e := h6 _ _ hmenu a (by simp) b (by simp) (by
        show -(ℓ a) < -(ℓ b)
        rw [ha, hb]
        exact neg_lt_neg hxy)
      rw [hs _ _ hmenu a (by simp), hs _ _ hmenu b (by simp), actProb_luceRule v hn _ (by simp),
        actProb_luceRule v hn _ (by simp), ha, hb] at e
      refine (div_lt_div_iff_of_pos_right ?_).1 e
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact add_pos (hv' _) (hv' _)
    obtain ⟨β, hβ, h⟩ := hK.exists_powerAt hab hR hv' hs (fun x y hxy => by
      rcases hxy.eq_or_lt with e | e
      · rw [e]
      · exact (hlt x y e).le)
    have hβ' : β ≠ 0 := fun h0 => by
      -- with the sharpness 0 the levels would not matter
      obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 1 ∧ ℓ b = 0 :=
        ⟨fun u => if u = a then 1 else 0, ite_eq_left rfl, ite_eq_right hab.symm⟩
      have hmenu : IsMenu Set.univ [a, b] ℓ := isMenu_pair hab trivial trivial
      have hc : ∀ x, (⟨[a, b], ℓ, fun _ => 0, fun p => p x, 0⟩ : ChoicePoint A).Ok := fun x =>
        ⟨List.cons_ne_nil _ _, hn, (continuous_apply x).continuousOn⟩
      have e : ∀ x ∈ [a, b], actProb K [a, b] ℓ x = 1 / (1 + 1) := fun x hx => by
        have e1 : actProb K [a, b] ℓ x = (boltz [a, b] fun u => β * ℓ u).toFinsupp x :=
          (h _ (hc x) _).1 ((hK.2 _ (hc x) _).2 rfl)
        rw [e1, boltz_apply hn _ hx, h0]
        simp
      have e2 := h6 _ _ hmenu a (by simp) b (by simp) (by
        show -(ℓ a) < -(ℓ b)
        rw [ha, hb]
        norm_num)
      rw [e a (by simp), e b (by simp)] at e2
      exact lt_irrefl _ e2
    exact ⟨β, ⟨lt_of_le_of_ne hβ hβ'.symm, h⟩, fun β' h' =>
      powerAt_inj hab fun c hc r => (h'.2 c hc r).symm.trans (h c hc r)⟩
  · rintro ⟨β, ⟨hβ, h⟩, -⟩
    refine ⟨⟨luceRule fun x => Real.exp (β * x), ⟨(powerAt_imagined β).1, h⟩,
      luceRule_axiomD3 fun _ _ => Real.exp_pos _, luceRule_axiomD4 _ _,
      fun l x hm a ha b hb hab => ?_⟩, h.symm.refShift (powerAt_shift β)⟩
    rw [actProb_luceRule _ hm.nodup _ ha, actProb_luceRule _ hm.nodup _ hb]
    refine div_lt_div_of_pos_right (Real.exp_lt_exp.2 ?_) (sum_exp_pos hm.ne_nil fun b => β * x b)
    exact mul_lt_mul_of_pos_left (neg_lt_neg_iff.1 hab) hβ

end SafeAgents.Constrained

import Trial.Power.DecisionFormsCost
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The characterisations fail for two actions (trial; plan task 3.2, question B2)

Luce's axiom (D4) compares menus that share two actions. If only two actions exist, there is one
such menu, and (D4) says nothing. So the claims (T1) to (T4) without a condition on the number of
actions are false; they are kept here as closed claims with their disproofs (ruling 108), and
`Trial/Power/DecisionForms.lean` and `Trial/Power/DecisionFormsCost.lean` prove them for at least
three actions. In a model a robot with two actions at every state is an example; the condition is
on the type of the actions over which the rule is defined, not on the single menu.

* `pairRule h`: a rule for two actions whose log-odds are any antisymmetric function `h` of the
  two costs. It meets (D2), (D3), (D4), and (D5), (D5′), (D6) where `h` has the matching property
  (`pairRule_axioms`, `pairRule_invariantUnder`); it is a Luce rule only if
  `h x z = h x y + h y z` (`pairRule_additive_of_luce`).
* `LuceFormAnyActions`, `PowerFormAnyActions`, `ExpFormAnyActions`, `UniformFormAnyActions`: the
  four claims, each with its `not_…`. The witnesses are the cubes of `log y − log x` and of
  `y − x`, and the sign of `y − x`.

**Status**: every theorem is proved in Lean, with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

/-! ### The claims -/

/-- **(T1) without a condition on the number of actions** (false, `not_LuceFormAnyActions`):
every rule on costs with (D2), (D3) and (D4) is a Luce rule with positive weights. -/
def LuceFormAnyActions : Prop :=
  ∀ (A : Type) (r : DecisionRule ℝ A), r.IsRule → AxiomD2 costs r → AxiomD3 costs r →
    AxiomD4 costs r → ∃ v : ℝ → ℝ, (∀ c ∈ costs, 0 < v c) ∧ SameOn costs r (luceRule v)

/-- **(T2) without a condition on the number of actions** (false, `not_PowerFormAnyActions`):
every rule on costs with (D2) to (D5) and both forms of (D6) is a power law. -/
def PowerFormAnyActions : Prop :=
  ∀ (A : Type) (r : DecisionRule ℝ A), r.IsRule → AxiomD2 costs r → AxiomD3 costs r →
    AxiomD4 costs r → AxiomD5 r → AxiomD6 costs id r → AxiomD6Strict costs id r →
      ∃ β : ℝ, SameOn costs r (powerLaw β)

/-- **(T3) without a condition on the number of actions** (false, `not_ExpFormAnyActions`):
every rule on costs with (D2) to (D4), (D5′) and both forms of (D6) is an exponential rule. -/
def ExpFormAnyActions : Prop :=
  ∀ (A : Type) (r : DecisionRule ℝ A), r.IsRule → AxiomD2 costs r → AxiomD3 costs r →
    AxiomD4 costs r → AxiomD5Shift r → AxiomD6 costs id r → AxiomD6Strict costs id r →
      ∃ β : ℝ, SameOn costs r (expRule β)

/-- **(T4) without a condition on the number of actions** (false, `not_UniformFormAnyActions`):
every rule on costs with (D2) to (D4), (D5), (D5′) and (D6) is the uniform rule. -/
def UniformFormAnyActions : Prop :=
  ∀ (A : Type) (r : DecisionRule ℝ A), r.IsRule → AxiomD2 costs r → AxiomD3 costs r →
    AxiomD4 costs r → AxiomD5 r → AxiomD5Shift r → AxiomD6 costs id r →
      SameOn costs r uniformRule

/-! ### The rule for two actions -/

/-- A **rule for two actions** with the log-odds `h`: if both actions are available, the action
`a` with the cost `x` gets the probability `1/(1 + e^(−h x y))`, where `y` is the cost of the
other; otherwise the available action gets everything. A device for the counterexamples.

* `h`: the log-odds, a function of the two costs; antisymmetric in the uses below

The result is a rule on costs for the actions `true` and `false`. -/
noncomputable def pairRule (h : ℝ → ℝ → ℝ) : DecisionRule ℝ Bool := fun l c =>
  if true ∈ l ∧ false ∈ l then
    ⟨[(true, Real.sigmoid (h (c true) (c false))), (false, Real.sigmoid (h (c false) (c true)))]⟩
  else uniformTie l

/-- The rule for two actions obeys the laws of a decision rule.

* `h`: the log-odds
* `hh`: `h` is antisymmetric

The result is `(pairRule h).IsRule`. -/
theorem pairRule_isRule {h : ℝ → ℝ → ℝ} (hh : ∀ x y, h y x = -h x y) :
    DecisionRule.IsRule (pairRule h) where
  onList l c a ha := by
    by_cases hl : true ∈ l ∧ false ∈ l
    · cases a
      · exact hl.2
      · exact hl.1
    · simp only [pairRule, ite_eq_right hl] at ha
      exact uniformTie_isTie.onList l a ha
  reads l c c' hc := by
    by_cases hl : true ∈ l ∧ false ∈ l
    · simp only [pairRule, hc _ hl.1, hc _ hl.2]
    · simp only [pairRule, ite_eq_right hl]
  prob l c hl0 := by
    by_cases hl : true ∈ l ∧ false ∈ l
    · simp only [pairRule, ite_eq_left hl]
      refine ⟨fun p hp => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> exact Real.sigmoid_nonneg _
      · show Real.sigmoid (h (c true) (c false)) +
          (Real.sigmoid (h (c false) (c true)) + 0) = 1
        rw [hh (c true) (c false), Real.sigmoid_neg]
        ring
    · simp only [pairRule, ite_eq_right hl]
      exact uniformTie_isTie.prob l hl0

/-- The probabilities where both actions are available.

* `h`: the log-odds
* `l`: the available actions
* `hl`: both actions are in `l`
* `c`: the costs
* `a`: an action

The result is `σ(h (c a) (c !a))`, with the logistic function `σ`. -/
theorem actProb_pairRule (h : ℝ → ℝ → ℝ) {l : List Bool} (hl : true ∈ l ∧ false ∈ l)
    (c : Bool → ℝ) (a : Bool) : actProb (pairRule h) l c a = Real.sigmoid (h (c a) (c !a)) := by
  rw [actProb, pairRule, ite_eq_left hl, FinDist.toFinsupp_apply]
  cases a <;> simp [FinDist.weight]

/-- The probabilities where one action is available.

* `h`: the log-odds
* `l`: the available actions
* `hl`: not both actions are in `l`
* `hn`: `l` lists no action twice
* `c`: the costs
* `a`: an action
* `ha`: `a` is available

The result is `1 / l.length`. -/
theorem actProb_pairRule_single (h : ℝ → ℝ → ℝ) {l : List Bool} (hl : ¬ (true ∈ l ∧ false ∈ l))
    (hn : l.Nodup) (c : Bool → ℝ) {a : Bool} (ha : a ∈ l) :
    actProb (pairRule h) l c a = 1 / (l.length : ℝ) := by
  rw [actProb, pairRule, ite_eq_right hl]
  exact FinDist.toFinsupp_ofFn hn (fun _ => 1 / (l.length : ℝ)) ha

/-- Two different actions of a list are both of the two.

* `l`: a list of actions
* `a`, `b`: two of its actions
* `ha`, `hb`: they are in `l`
* `hab`: they differ

The result: both `true` and `false` are in `l`, and `b` is the other action. -/
theorem both_mem_of_ne {l : List Bool} {a b : Bool} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    (true ∈ l ∧ false ∈ l) ∧ b = !a := by
  cases a <;> cases b <;> simp_all

/-- The rule for two actions meets (D2), (D3) and (D4), and (D6) in both forms if the log-odds
favour the lower cost.

* `h`: the log-odds
* `hh`: `h` is antisymmetric
* `h0`: `h x y > 0` for `0 < x < y`

The result is the conjunction. -/
theorem pairRule_axioms {h : ℝ → ℝ → ℝ} (hh : ∀ x y, h y x = -h x y)
    (h0 : ∀ x y, 0 < x → x < y → 0 < h x y) :
    AxiomD2 costs (pairRule h) ∧ AxiomD3 costs (pairRule h) ∧ AxiomD4 costs (pairRule h) ∧
      AxiomD6 costs id (pairRule h) ∧ AxiomD6Strict costs id (pairRule h) := by
  have hstrict : AxiomD6Strict costs id (pairRule h) := by
    intro l c hm a ha b hb hab
    have hne : a ≠ b := fun e => (ne_of_lt hab) (by rw [e])
    obtain ⟨hl, rfl⟩ := both_mem_of_ne ha hb hne
    rw [actProb_pairRule h hl c a, actProb_pairRule h hl c (!a), Bool.not_not]
    have hp := h0 (c a) (c !a) (hm.mem a ha) hab
    exact Real.sigmoid_lt (by rw [hh (c a) (c !a)]; linarith)
  refine ⟨?_, ?_, ?_, ?_, hstrict⟩
  · intro σ l l' c c' hm hm' hp hc a ha
    have hinj := List.inj_on_of_nodup_map (hp.nodup_iff.1 hm'.nodup)
    have hσ : ∀ b ∈ l, σ b ∈ l' := fun b hb => hp.mem_iff.2 (List.mem_map_of_mem hb)
    by_cases hl : true ∈ l ∧ false ∈ l
    · have hna : (!a) ∈ l := by
        cases a
        · exact hl.1
        · exact hl.2
      have hne : σ a ≠ σ (!a) := fun e => by
        have := hinj ha hna e
        cases a <;> simp at this
      obtain ⟨hl', e⟩ := both_mem_of_ne (hσ a ha) (hσ _ hna) hne
      rw [actProb_pairRule h hl', actProb_pairRule h hl, ← e, hc a ha, hc _ hna]
    · have hl' : ¬ (true ∈ l' ∧ false ∈ l') := fun ⟨ht, hf⟩ => hl (by
        obtain ⟨b₁, hb₁, e₁⟩ := List.mem_map.1 (hp.mem_iff.1 ht)
        obtain ⟨b₂, hb₂, e₂⟩ := List.mem_map.1 (hp.mem_iff.1 hf)
        exact (both_mem_of_ne hb₁ hb₂ fun e => by rw [e, e₂] at e₁; simp at e₁).1)
      rw [actProb_pairRule_single h hl' hm'.nodup c' (hσ a ha),
        actProb_pairRule_single h hl hm.nodup c ha, hp.length_eq, List.length_map]
  · intro l c hm a ha
    by_cases hl : true ∈ l ∧ false ∈ l
    · rw [actProb_pairRule h hl]
      exact Real.sigmoid_pos _
    · rw [actProb_pairRule_single h hl hm.nodup c ha]
      exact one_div_pos.2 (Nat.cast_pos.2 (List.length_pos_of_mem ha))
  · intro l l' c hm hm' a b ha hb ha' hb'
    by_cases hab : a = b
    · rw [hab]
    · rw [actProb_pairRule h (both_mem_of_ne ha hb hab).1,
        actProb_pairRule h (both_mem_of_ne ha hb hab).1,
        actProb_pairRule h (both_mem_of_ne ha' hb' hab).1,
        actProb_pairRule h (both_mem_of_ne ha' hb' hab).1]
      ring
  · intro l c hm a ha b hb hab
    rcases eq_or_lt_of_le hab with e | hlt
    · by_cases hne : a = b
      · rw [hne]
      · obtain ⟨hl, rfl⟩ := both_mem_of_ne ha hb hne
        have e' : c a = c !a := e
        rw [actProb_pairRule h hl c a, actProb_pairRule h hl c (!a), Bool.not_not, ← e']
    · exact (hstrict l c hm a ha b hb hlt).le

/-- The rule for two actions is invariant under a transformation of the costs that leaves the
log-odds as they are.

* `h`: the log-odds
* `T`: the transformation
* `hT`: `h (T x) (T y) = h x y` for positive `x`, `y`

The result is `InvariantUnder costs T (pairRule h)`. -/
theorem pairRule_invariantUnder {h : ℝ → ℝ → ℝ} {T : ℝ → ℝ}
    (hT : ∀ x y, 0 < x → 0 < y → h (T x) (T y) = h x y) :
    InvariantUnder costs T (pairRule h) := by
  intro l c hm hm' a ha
  by_cases hl : true ∈ l ∧ false ∈ l
  · have hna : (!a) ∈ l := by
      cases a
      · exact hl.1
      · exact hl.2
    rw [actProb_pairRule h hl, actProb_pairRule h hl, hT _ _ (hm.mem a ha) (hm.mem _ hna)]
  · rw [actProb_pairRule_single h hl hm.nodup _ ha, actProb_pairRule_single h hl hm.nodup c ha]

/-- **The rule for two actions is a Luce rule only for additive log-odds**.

* `h`: the log-odds
* `v`: a weight function
* `hv`: `v` is positive on the costs
* `hs`: the rule for two actions is the Luce rule of `v`
* `x`, `y`, `z`: three costs
* `hx`, `hy`, `hz`: they are positive

The result is `h x z = h x y + h y z`. -/
theorem pairRule_additive_of_luce {h : ℝ → ℝ → ℝ} {v : ℝ → ℝ} (hv : ∀ c ∈ costs, 0 < v c)
    (hs : SameOn costs (pairRule h) (luceRule v)) {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) : h x z = h x y + h y z := by
  have key : ∀ s t : ℝ, 0 < s → 0 < t → v t = v s * Real.exp (-h s t) := by
    intro s t hs0 ht0
    obtain ⟨c, ct, cf⟩ := exists_pair_data (show (true : Bool) ≠ false by decide) s t
    have e := hs [true, false] c (isMenu_pair (by decide) (by rw [ct]; exact hs0)
      (by rw [cf]; exact ht0)) true (by simp)
    rw [actProb_pairRule h (by simp), (actProb_luceRule_pair v (by decide) c).1, Bool.not_true, ct,
      cf, Real.sigmoid_def, ← one_div, div_eq_div_iff
        (add_pos one_pos (Real.exp_pos _)).ne' (add_pos (hv s hs0) (hv t ht0)).ne'] at e
    linarith
  have e1 := key x z hx hz
  rw [key y z hy hz, key x y hx hy, mul_assoc, ← Real.exp_add] at e1
  have e2 := Real.exp_injective (mul_left_cancel₀ (hv x hx).ne' e1)
  linarith

/-! ### The disproofs -/

/-- The cube of the difference of the logarithms: log-odds that a common factor does not change.

* `x`, `y`: the two costs

The result is `(log y − log x)³`. -/
noncomputable def cubeLogOdds (x y : ℝ) : ℝ := (Real.log y - Real.log x) ^ 3

/-- The rule for two actions with the log-odds `cubeLogOdds` meets (D2) to (D5) and both forms of
(D6), and it is no Luce rule. The result is the conjunction. -/
theorem pairRule_cubeLogOdds : (AxiomD2 costs (pairRule cubeLogOdds) ∧
    AxiomD3 costs (pairRule cubeLogOdds) ∧ AxiomD4 costs (pairRule cubeLogOdds) ∧
      AxiomD6 costs id (pairRule cubeLogOdds) ∧ AxiomD6Strict costs id (pairRule cubeLogOdds)) ∧
    AxiomD5 (pairRule cubeLogOdds) ∧ ∀ v : ℝ → ℝ, (∀ c ∈ costs, 0 < v c) →
      ¬ SameOn costs (pairRule cubeLogOdds) (luceRule v) := by
  refine ⟨pairRule_axioms (fun x y => by unfold cubeLogOdds; ring) fun x y hx hxy =>
    pow_pos (sub_pos.2 (Real.log_lt_log hx hxy)) 3, fun k hk => pairRule_invariantUnder
      fun x y hx hy => ?_, fun v hv hs => ?_⟩
  · unfold cubeLogOdds
    rw [Real.log_mul hk.ne' hy.ne', Real.log_mul hk.ne' hx.ne']
    ring
  · have h := pairRule_additive_of_luce hv hs one_pos (Real.exp_pos 1) (Real.exp_pos 2)
    simp only [cubeLogOdds, Real.log_exp, Real.log_one] at h
    norm_num at h

/-- **(T1) fails for two actions**. The result is `¬ LuceFormAnyActions`. -/
theorem not_LuceFormAnyActions : ¬ LuceFormAnyActions := by
  intro h
  obtain ⟨⟨h2, h3, h4, -, -⟩, -, hv⟩ := pairRule_cubeLogOdds
  obtain ⟨v, hpos, hs⟩ := h Bool (pairRule cubeLogOdds)
    (pairRule_isRule fun x y => by unfold cubeLogOdds; ring) h2 h3 h4
  exact hv v hpos hs

/-- **(T2) fails for two actions**. The result is `¬ PowerFormAnyActions`. -/
theorem not_PowerFormAnyActions : ¬ PowerFormAnyActions := by
  intro h
  obtain ⟨⟨h2, h3, h4, h6, h6s⟩, h5, hv⟩ := pairRule_cubeLogOdds
  obtain ⟨β, hs⟩ := h Bool (pairRule cubeLogOdds)
    (pairRule_isRule fun x y => by unfold cubeLogOdds; ring) h2 h3 h4 h5 h6 h6s
  exact hv (powerWeight β) (fun c _ => powerWeight_pos β c) hs

/-- **(T3) fails for two actions**: the log-odds are the cube of the difference of the costs. The
result is `¬ ExpFormAnyActions`. -/
theorem not_ExpFormAnyActions : ¬ ExpFormAnyActions := by
  intro h
  have hh : ∀ x y : ℝ, (fun x y : ℝ => (y - x) ^ 3) y x = -(fun x y : ℝ => (y - x) ^ 3) x y :=
    fun x y => by ring
  obtain ⟨h2, h3, h4, h6, h6s⟩ := pairRule_axioms hh fun x y _ hxy => pow_pos (sub_pos.2 hxy) 3
  obtain ⟨β, hs⟩ := h Bool _ (pairRule_isRule hh) h2 h3 h4
    (fun t => pairRule_invariantUnder fun x y _ _ => by ring) h6 h6s
  have e := pairRule_additive_of_luce (v := fun c => Real.exp (-(β * c)))
    (fun _ _ => Real.exp_pos _) hs one_pos two_pos three_pos
  norm_num at e

/-- **(T4) fails for two actions**: the log-odds are 1 for the lower cost, whatever the costs. The
result is `¬ UniformFormAnyActions`. -/
theorem not_UniformFormAnyActions : ¬ UniformFormAnyActions := by
  intro h
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ → ℝ, ∀ x y,
      s x y = if x < y then 1 else if y < x then -1 else 0 := ⟨_, fun _ _ => rfl⟩
  have hh : ∀ x y, s y x = -s x y := fun x y => by
    rw [hs, hs]
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · simp [hxy, hxy.not_gt]
    · simp [hxy]
    · simp [hxy, hxy.not_gt]
  obtain ⟨h2, h3, h4, h6, -⟩ := pairRule_axioms hh fun x y _ hxy => by
    rw [hs, ite_eq_left hxy]
    exact one_pos
  have hu := h Bool _ (pairRule_isRule hh) h2 h3 h4
    (fun k hk => pairRule_invariantUnder fun x y _ _ => by
      simp only [hs, mul_lt_mul_iff_right₀ hk])
    (fun t => pairRule_invariantUnder fun x y _ _ => by simp only [hs, add_lt_add_iff_right]) h6
  have e := pairRule_additive_of_luce (v := fun _ => 1) (fun _ _ => one_pos)
    (hu.trans luceRule_one_sameOn_uniformRule.symm) one_pos two_pos three_pos
  simp only [hs] at e
  norm_num at e

end SafeAgents

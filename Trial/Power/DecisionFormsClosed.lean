import Trial.Power.DecisionVerdicts
import Trial.Power.PolicyModelVolume

/-!
# Decision rules that may give an action the probability 0 (trial; plan task 3.2, question B2)

The axiom (D3) asks a positive probability for every available action. Without it exactly one
rule is added to each family of `Trial/Power/DecisionFormsCost.lean`: the least cost with uniform
ties, the case `β_r = ∞` of the paper. For at least three actions:

* `powerForm_closed_iff`: (D2), (D4), (D5) and (D6) hold exactly for the power laws with `β ≥ 0`
  and for the least cost with uniform ties;
* `expForm_closed_iff`: the same for (D5′) and the exponential rules;
* `uniformForm_closed_iff`: with both (D5) and (D5′) two rules are left, the uniform rule and the
  least cost with uniform ties;
* `tendsto_powerLaw_leastRule`: the least cost with uniform ties is the limit of the power laws
  for `β → ∞`, at every menu.

**The idea.** Let `PairZero r x y` say that an action of cost `y` gets the probability 0 against
one of cost `x`. By (D4) and (D6) a zero stays when `y` grows (`PairZero.mono`), and a zero between
`x` and `y` splits at every cost `w`: there is one between `x` and `w` or between `w` and `y`
(`PairZero.split`). With an invariance it can be halved again and again, so that one zero gives
zeros at all costs `x < y` (`PairZero.all_of_scale`, `PairZero.all_of_shift`).

**Status**: every theorem is proved in Lean, with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open Filter Topology

variable {A : Type}

/-! ### Zeros between two costs -/

/-- **A zero between two costs**: at every menu of two actions with the costs `x` and `y`, the
action of cost `y` has the probability 0. A device for the proofs.

* `A`: the actions
* `r`: the rule on costs
* `x`, `y`: the two costs

The result is that proposition. -/
def PairZero (r : DecisionRule ℝ A) (x y : ℝ) : Prop :=
  ∀ a b : A, a ≠ b → ∀ c : A → ℝ, c a = x → c b = y → actProb r [a, b] c b = 0

/-- With (D4) a zero between two costs is a zero at every menu with both.

* `hr`, `h4`, `hm`, `ha`: `r.IsRule`; `AxiomD4 costs r`; `IsMenu costs l c`; `a ∈ l`
* `hb`, `hab`: `b ∈ l`; `a ≠ b`
* `A`: the actions
* `r`: the rule, with the laws of a rule (`hr`) and (D4) (`h4`)
* `l`, `c`: a menu (`hm`)
* `a`, `b`: two different actions of the menu (`ha`, `hb`, `hab`)
* `h`: there is a zero between their costs

The result: `b` has the probability 0 at the menu. -/
theorem PairZero.actProb_eq_zero {r : DecisionRule ℝ A} (hr : r.IsRule) (h4 : AxiomD4 costs r)
    {l : List A} {c : A → ℝ} (hm : IsMenu costs l c) {a b : A} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) (h : PairZero r (c a) (c b)) : actProb r l c b = 0 := by
  have hm' : IsMenu costs [a, b] c := isMenu_pair hab (hm.mem a ha) (hm.mem b hb)
  have h0 := h a b hab c rfl rfl
  have hsum := (hr.isRuleOn costs).sum_actProb hm'
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h0] at hsum
  have e := h4 l [a, b] c hm hm' a b ha hb (by simp) (by simp)
  rw [h0, mul_zero, hsum, mul_one] at e
  exact e.symm

/-- With (D2) and (D4) a zero at a menu, next to an action that is not a zero, is a zero between
the two costs.

* `h2`, `h4`, `hm`, `ha`: `AxiomD2 costs r`; `AxiomD4 costs r`; `IsMenu costs l c`; `a ∈ l`
* `hb`, `hab`: `b ∈ l`; `a ≠ b`
* `A`: the actions
* `r`: the rule, with the laws of a rule (`hr`), (D2) (`h2`) and (D4) (`h4`)
* `l`, `c`: a menu (`hm`)
* `a`, `b`: two different actions of the menu (`ha`, `hb`, `hab`)
* `hpos`: the probability of `a` is not 0
* `h`: that of `b` is 0

The result is `PairZero r (c a) (c b)`. -/
theorem pairZero_of_actProb {r : DecisionRule ℝ A} (h2 : AxiomD2 costs r) (h4 : AxiomD4 costs r)
    {l : List A} {c : A → ℝ} (hm : IsMenu costs l c) {a b : A} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) (hpos : actProb r l c a ≠ 0) (h : actProb r l c b = 0) :
    PairZero r (c a) (c b) := by
  intro a' b' hab' c' ha' hb'
  have hm' : IsMenu costs [a, b] c := isMenu_pair hab (hm.mem a ha) (hm.mem b hb)
  have e := h4 l [a, b] c hm hm' a b ha hb (by simp) (by simp)
  rw [h, zero_mul] at e
  rw [(h2.pair hab hab' (hm.mem a ha) (hm.mem b hb) ha' hb').2]
  exact (mul_eq_zero.1 e).resolve_left hpos

/-- Three different actions with three given costs form a menu, whose probabilities add up to 1.

* `hr`, `hx`, `hw`, `hy`: `r.IsRule`; `0 < x`; `0 < w`; `0 < y`
* `A`: the actions
* `hA`: there are three different actions
* `r`: the rule, with the laws of a rule (`hr`)
* `x`, `w`, `y`: three costs, positive (`hx`, `hw`, `hy`)

The result: actions `a`, `b`, `z` and costs `c` with these values, with the sum. -/
theorem exists_triple (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) {x w y : ℝ} (hx : 0 < x) (hw : 0 < w) (hy : 0 < y) :
    ∃ (a b z : A) (c : A → ℝ), a ≠ b ∧ a ≠ z ∧ b ≠ z ∧ c a = x ∧ c b = w ∧ c z = y ∧
      IsMenu costs [a, b, z] c ∧
        actProb r [a, b, z] c a + actProb r [a, b, z] c b + actProb r [a, b, z] c z = 1 := by
  classical
  obtain ⟨a, b, z, hab, haz, hbz⟩ := hA
  obtain ⟨c, hc⟩ : ∃ c : A → ℝ, c = fun e => if e = a then x else if e = b then w else y :=
    ⟨_, rfl⟩
  have ca : c a = x := by rw [hc]; simp
  have cb : c b = w := by rw [hc]; simp [hab.symm]
  have cz : c z = y := by rw [hc]; simp [haz.symm, hbz.symm]
  have hm : IsMenu costs [a, b, z] c := by
    refine ⟨List.cons_ne_nil _ _, by simp [hab, haz, hbz], fun e he => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [ca]; exact hx
    · rw [cb]; exact hw
    · rw [cz]; exact hy
  have hsum := (hr.isRuleOn costs).sum_actProb hm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← add_assoc]
    at hsum
  exact ⟨a, b, z, c, hab, haz, hbz, ca, cb, cz, hm, hsum⟩

/-- **A zero stays when the higher cost grows**, with at least three actions.

* `hr`, `h2`, `h4`, `h6`: `r.IsRule`; `AxiomD2 costs r`; `AxiomD4 costs r`; `AxiomD6 costs id r`
* `hx`, `hy`, `hyy`: `0 < x`; `0 < y`; `y ≤ y'`
* `A`: the actions
* `hA`: there are three different actions
* `r`: the rule, with the laws of a rule (`hr`), (D2), (D4) and (D6) (`h2`, `h4`, `h6`)
* `x`, `y`, `y'`: costs with `x`, `y` positive and `y ≤ y'` (`hx`, `hy`, `hyy`)
* `h`: there is a zero between `x` and `y`

The result is `PairZero r x y'`. -/
theorem PairZero.mono (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) (h2 : AxiomD2 costs r) (h4 : AxiomD4 costs r) (h6 : AxiomD6 costs id r)
    {x y y' : ℝ} (hx : 0 < x) (hy : 0 < y) (hyy : y ≤ y') (h : PairZero r x y) :
    PairZero r x y' := by
  obtain ⟨a, b, z, c, hab, haz, -, rfl, rfl, rfl, hm, hsum⟩ :=
    exists_triple hA hr hx hy (lt_of_lt_of_le hy hyy)
  have hb0 := h.actProb_eq_zero hr h4 hm (a := a) (b := b) (by simp) (by simp) hab
  have hz0 : actProb r [a, b, z] c z = 0 := le_antisymm
    (hb0 ▸ h6 [a, b, z] c hm b (by simp) z (by simp) hyy) ((hr.isRuleOn costs).actProb_nonneg hm z)
  rw [hb0, hz0, add_zero, add_zero] at hsum
  exact pairZero_of_actProb h2 h4 hm (by simp) (by simp) haz (by rw [hsum]; exact one_ne_zero) hz0

/-- **A zero splits at every cost**, with at least three actions.

* `hr`, `h2`, `h4`, `hx`: `r.IsRule`; `AxiomD2 costs r`; `AxiomD4 costs r`; `0 < x`
* `hw`, `hy`: `0 < w`; `0 < y`
* `A`: the actions
* `hA`: there are three different actions
* `r`: the rule, with the laws of a rule (`hr`), (D2) and (D4) (`h2`, `h4`)
* `x`, `w`, `y`: three positive costs (`hx`, `hw`, `hy`)
* `h`: there is a zero between `x` and `y`

The result: there is one between `x` and `w` or between `w` and `y`. -/
theorem PairZero.split (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) (h2 : AxiomD2 costs r) (h4 : AxiomD4 costs r) {x w y : ℝ} (hx : 0 < x)
    (hw : 0 < w) (hy : 0 < y) (h : PairZero r x y) : PairZero r x w ∨ PairZero r w y := by
  obtain ⟨a, b, z, c, hab, haz, hbz, rfl, rfl, rfl, hm, hsum⟩ := exists_triple hA hr hx hw hy
  have hz0 := h.actProb_eq_zero hr h4 hm (a := a) (b := z) (by simp) (by simp) haz
  by_cases hb0 : actProb r [a, b, z] c b = 0
  · rw [hb0, hz0, add_zero, add_zero] at hsum
    exact Or.inl (pairZero_of_actProb h2 h4 hm (by simp) (by simp) hab
      (by rw [hsum]; exact one_ne_zero) hb0)
  · exact Or.inr (pairZero_of_actProb h2 h4 hm (by simp) (by simp) hbz hb0 hz0)

/-- A rule without (D3) has a zero between two costs.

* `hr`, `h2`, `h4`, `h6`: `r.IsRule`; `AxiomD2 costs r`; `AxiomD4 costs r`; `AxiomD6 costs id r`
* `A`: the actions
* `r`: the rule, with the laws of a rule (`hr`), (D2), (D4) and (D6) (`h2`, `h4`, `h6`)
* `h3`: (D3) fails

The result: costs `0 < x < y` with `PairZero r x y`. -/
theorem exists_pairZero {r : DecisionRule ℝ A} (hr : r.IsRule) (h2 : AxiomD2 costs r)
    (h4 : AxiomD4 costs r) (h6 : AxiomD6 costs id r) (h3 : ¬ AxiomD3 costs r) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ PairZero r x y := by
  unfold AxiomD3 at h3
  push Not at h3
  obtain ⟨l, c, hm, a, ha, hle⟩ := h3
  have hR := hr.isRuleOn costs
  have h0 : actProb r l c a = 0 := le_antisymm hle (hR.actProb_nonneg hm a)
  obtain ⟨b, hb, hb0⟩ : ∃ b ∈ l, actProb r l c b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsum := hR.sum_actProb hm
    rw [List.sum_eq_zero fun p hp => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
      exact hcon b hb] at hsum
    exact zero_ne_one hsum
  have hba : b ≠ a := fun e => hb0 (e ▸ h0)
  refine ⟨c b, c a, hm.mem b hb, ?_, pairZero_of_actProb h2 h4 hm hb ha hba hb0 h0⟩
  by_contra hcon
  exact hb0 (le_antisymm (h0 ▸ h6 l c hm a ha b hb (not_lt.1 hcon)) (hR.actProb_nonneg hm b))

/-! ### One zero gives zeros everywhere, under an invariance -/

/-- A property of positive numbers that passes to larger ones and to halves, and holds once, holds
always.

* `d`: a number
* `h0`, `h`: `0 < d₀`; `N d₀`
* `N`: the property
* `hup`: it passes to larger numbers
* `hhalf`: it passes from `d + d` to `d`
* `d₀`: a positive number (`h0`) with the property (`h`)

The result: every positive number has the property. -/
theorem all_of_halves {N : ℝ → Prop} (hup : ∀ d d' : ℝ, 0 < d → d ≤ d' → N d → N d')
    (hhalf : ∀ d : ℝ, 0 < d → N (d + d) → N d) {d₀ : ℝ} (h0 : 0 < d₀) (h : N d₀) :
    ∀ d : ℝ, 0 < d → N d := by
  have hpow : ∀ (n : ℕ) (d : ℝ), 0 < d → N (2 ^ n * d) → N d := by
    intro n
    induction n with
    | zero => exact fun d _ hN => by simpa using hN
    | succ n ih =>
      intro d hd hN
      refine hhalf d hd (ih (d + d) (add_pos hd hd) ?_)
      rwa [show (2 : ℝ) ^ n * (d + d) = 2 ^ (n + 1) * d by ring]
  intro d hd
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (d₀ / d) (one_lt_two (α := ℝ))
  exact hpow n d hd (hup d₀ _ h0 ((div_lt_iff₀ hd).1 hn).le h)

/-- With (D5) a zero between two costs is one between the costs times a common factor.

* `h5`, `hx`, `hy`, `hk`: `AxiomD5 r`; `0 < x`; `0 < y`; `0 < k`
* `A`: the actions
* `r`: the rule, with (D5) (`h5`)
* `x`, `y`: two positive costs (`hx`, `hy`)
* `k`: a positive factor (`hk`)
* `h`: there is a zero between `x` and `y`

The result is `PairZero r (k * x) (k * y)`. -/
theorem PairZero.scale {r : DecisionRule ℝ A} (h5 : AxiomD5 r) {x y k : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hk : 0 < k) (h : PairZero r x y) : PairZero r (k * x) (k * y) := by
  intro a b hab c ha hb
  obtain ⟨e, ea, eb⟩ : ∃ e : A → ℝ, e = (fun z => c z / k) ∧ (fun z => k * e z) = c :=
    ⟨_, rfl, funext fun z => mul_div_cancel₀ (c z) hk.ne'⟩
  have hea : e a = x := by rw [ea]; simp only [ha, mul_div_cancel_left₀ x hk.ne']
  have heb : e b = y := by rw [ea]; simp only [hb, mul_div_cancel_left₀ y hk.ne']
  have hm : IsMenu costs [a, b] e := isMenu_pair hab (by rw [hea]; exact hx) (by rw [heb]; exact hy)
  have hm' : IsMenu costs [a, b] fun z => k * e z := isMenu_pair hab
    (by simp only [hea]; exact mul_pos hk hx) (by simp only [heb]; exact mul_pos hk hy)
  have e1 := h5 k hk [a, b] e hm hm' b (by simp)
  rw [eb] at e1
  rw [e1]
  exact h a b hab e hea heb

/-- With (D5′) a zero between two costs is one between the costs plus a common summand.

* `h5`, `hx`, `hy`, `hxt`: `AxiomD5Shift r`; `0 < x`; `0 < y`; `0 < x + t`
* `hyt`: `0 < y + t`
* `A`: the actions
* `r`: the rule, with (D5′) (`h5`)
* `x`, `y`: two positive costs (`hx`, `hy`)
* `t`: the summand, such that the sums are positive (`hxt`, `hyt`)
* `h`: there is a zero between `x` and `y`

The result is `PairZero r (x + t) (y + t)`. -/
theorem PairZero.shift {r : DecisionRule ℝ A} (h5 : AxiomD5Shift r) {x y t : ℝ} (hx : 0 < x)
    (hy : 0 < y) (hxt : 0 < x + t) (hyt : 0 < y + t) (h : PairZero r x y) :
    PairZero r (x + t) (y + t) := by
  intro a b hab c ha hb
  obtain ⟨e, ea, eb⟩ : ∃ e : A → ℝ, e = (fun z => c z - t) ∧ (fun z => e z + t) = c :=
    ⟨_, rfl, funext fun z => sub_add_cancel (c z) t⟩
  have hea : e a = x := by rw [ea]; simp only [ha, add_sub_cancel_right]
  have heb : e b = y := by rw [ea]; simp only [hb, add_sub_cancel_right]
  have hm : IsMenu costs [a, b] e := isMenu_pair hab (by rw [hea]; exact hx) (by rw [heb]; exact hy)
  have hm' : IsMenu costs [a, b] fun z => e z + t := isMenu_pair hab
    (by simp only [hea]; exact hxt) (by simp only [heb]; exact hyt)
  have e1 := h5 t [a, b] e hm hm' b (by simp)
  rw [eb] at e1
  rw [e1]
  exact h a b hab e hea heb

/-- **With (D5) one zero gives zeros between any two costs.**

* `x`, `y`: a number
* `hr`, `h2`, `h4`, `h5`: `r.IsRule`; `AxiomD2 costs r`; `AxiomD4 costs r`; `AxiomD5 r`
* `h6`, `hx₀`, `hy₀`, `h`: `AxiomD6 costs id r`; `0 < x₀`; `x₀ < y₀`; `PairZero r x₀ y₀`
* `A`: the actions
* `hA`: there are three different actions
* `r`: the rule, with the laws of a rule (`hr`), (D2), (D4), (D5), (D6) (`h2`, `h4`, `h5`, `h6`)
* `x₀`, `y₀`: two costs, `0 < x₀ < y₀` (`hx₀`, `hy₀`), with a zero (`h`)

The result is `PairZero r x y` for all `0 < x < y`. -/
theorem PairZero.all_of_scale (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) (h2 : AxiomD2 costs r) (h4 : AxiomD4 costs r) (h5 : AxiomD5 r)
    (h6 : AxiomD6 costs id r) {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : x₀ < y₀) (h : PairZero r x₀ y₀) :
    ∀ x y : ℝ, 0 < x → x < y → PairZero r x y := by
  have hexp : ∀ x y : ℝ, 0 < x → x < y →
      0 < Real.log (y / x) ∧ x * Real.exp (Real.log (y / x)) = y := fun x y hx hxy =>
    ⟨Real.log_pos ((one_lt_div hx).2 hxy), by
      rw [Real.exp_log (div_pos (hx.trans hxy) hx), mul_div_cancel₀ y hx.ne']⟩
  have hN := all_of_halves (N := fun d => ∀ x : ℝ, 0 < x → PairZero r x (x * Real.exp d))
    (fun d d' _ hd h x hx => (h x hx).mono hA hr h2 h4 h6 hx (mul_pos hx (Real.exp_pos d))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hd) hx.le))
    (fun d _ h x hx => by
      have hxd := mul_pos hx (Real.exp_pos d)
      rcases (h x hx).split hA hr h2 h4 hx hxd (mul_pos hx (Real.exp_pos _)) with h' | h'
      · exact h'
      · have h1 := h'.scale h5 hxd (mul_pos hx (Real.exp_pos _)) (Real.exp_pos (-d))
        have e1 : Real.exp (-d) * (x * Real.exp d) = x := by
          rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        have e2 : Real.exp (-d) * (x * Real.exp (d + d)) = x * Real.exp d := by
          rw [mul_left_comm, ← Real.exp_add, neg_add_cancel_left]
        rwa [e1, e2] at h1)
    (hexp x₀ y₀ hx₀ hy₀).1 (fun x hx => by
      have h1 := h.scale h5 hx₀ (hx₀.trans hy₀) (div_pos hx hx₀)
      rwa [div_mul_cancel₀ x hx₀.ne', show x / x₀ * y₀ = x * Real.exp (Real.log (y₀ / x₀)) by
        rw [Real.exp_log (div_pos (hx₀.trans hy₀) hx₀)]; ring] at h1)
  intro x y hx hxy
  have h1 := hN _ (hexp x y hx hxy).1 x hx
  rwa [(hexp x y hx hxy).2] at h1

/-- **With (D5′) one zero gives zeros between any two costs.**

* `x`, `y`: a number
* `hr`, `h2`, `h4`, `h5`: `r.IsRule`; `AxiomD2 costs r`; `AxiomD4 costs r`; `AxiomD5Shift r`
* `h6`, `hx₀`, `hy₀`, `h`: `AxiomD6 costs id r`; `0 < x₀`; `x₀ < y₀`; `PairZero r x₀ y₀`
* `A`: the actions
* `hA`: there are three different actions
* `r`: the rule, with the laws of a rule (`hr`), (D2), (D4), (D5′), (D6) (`h2`, `h4`, `h5`, `h6`)
* `x₀`, `y₀`: two costs, `0 < x₀ < y₀` (`hx₀`, `hy₀`), with a zero (`h`)

The result is `PairZero r x y` for all `0 < x < y`. -/
theorem PairZero.all_of_shift (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) (h2 : AxiomD2 costs r) (h4 : AxiomD4 costs r) (h5 : AxiomD5Shift r)
    (h6 : AxiomD6 costs id r) {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : x₀ < y₀) (h : PairZero r x₀ y₀) :
    ∀ x y : ℝ, 0 < x → x < y → PairZero r x y := by
  have hN := all_of_halves (N := fun d => ∀ x : ℝ, 0 < x → PairZero r x (x + d))
    (fun d d' hd0 hd h x hx => (h x hx).mono hA hr h2 h4 h6 hx (by linarith) (by linarith))
    (fun d hd h x hx => by
      rcases (h x hx).split hA hr h2 h4 (w := x + d) hx (by linarith) (by linarith) with h' | h'
      · exact h'
      · have h1 := h'.shift h5 (t := -d) (by linarith) (by linarith) (by linarith) (by linarith)
        rwa [add_neg_cancel_right, show x + (d + d) + -d = x + d by ring] at h1)
    (sub_pos.2 hy₀) (fun x hx => by
      have h1 := h.shift h5 (t := x - x₀) hx₀ (hx₀.trans hy₀) (by linarith) (by linarith)
      rwa [add_sub_cancel, show y₀ + (x - x₀) = x + (y₀ - x₀) by ring] at h1)
  intro x y hx hxy
  have h1 := hN _ (sub_pos.2 hxy) x hx
  rwa [add_sub_cancel] at h1

/-- **Zeros between any two costs leave the least cost with uniform ties.**

* `hr`, `h4`, `h6`: `r.IsRule`; `AxiomD4 costs r`; `AxiomD6 costs id r`
* `A`: the actions
* `r`: the rule, with the laws of a rule (`hr`), (D4) and (D6) (`h4`, `h6`)
* `h`: there is a zero between any two costs

The result: `r` has the probabilities of `leastRule uniformTie`. -/
theorem sameOn_leastRule_of_pairZero {r : DecisionRule ℝ A} (hr : r.IsRule)
    (h4 : AxiomD4 costs r) (h6 : AxiomD6 costs id r)
    (h : ∀ x y : ℝ, 0 < x → x < y → PairZero r x y) :
    SameOn costs r (leastRule uniformTie) := by
  intro l c hm a ha
  have hout : ∀ b ∈ l, b ∉ leastActions l c → actProb r l c b = 0 := by
    intro b hb hnot
    rw [mem_leastActions] at hnot
    push Not at hnot
    obtain ⟨b', hb', hlt⟩ := hnot hb
    exact (h _ _ (hm.mem b' hb') hlt).actProb_eq_zero hr h4 hm hb' hb fun e => by
      rw [e] at hlt
      exact lt_irrefl _ hlt
  by_cases hmem : a ∈ leastActions l c
  · rw [actProb_leastRule_of_mem hm.nodup hmem]
    have hsum := (hr.isRuleOn costs).sum_actProb hm
    have e : l.map (actProb r l c) = l.map fun b =>
        if (l.all fun b' => decide (c b ≤ c b')) then (fun _ => actProb r l c a) b else 0 := by
      refine List.map_congr_left fun b hb => ?_
      by_cases hb' : b ∈ leastActions l c
      · have hP : (l.all fun b' => decide (c b ≤ c b')) = true := (List.mem_filter.1 hb').2
        rw [ite_eq_left hP]
        have h1 := (mem_leastActions.1 hmem).2 b hb
        have h2 := (mem_leastActions.1 hb').2 a ha
        exact le_antisymm (h6 l c hm a ha b hb h1) (h6 l c hm b hb a ha h2)
      · have hP : ¬ (l.all fun b' => decide (c b ≤ c b')) = true := fun hP =>
          hb' (List.mem_filter.2 ⟨hb, hP⟩)
        rw [ite_eq_right hP]
        exact hout b hb hb'
    rw [e, volumeTie_sum_filter] at hsum
    change ((leastActions l c).map fun _ => actProb r l c a).sum = 1 at hsum
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul] at hsum
    exact eq_one_div_of_mul_eq_one_right hsum
  · rw [hout a ha hmem, actProb_leastRule_of_not_mem hmem]

/-! ### The families closed by the least cost -/

/-- **Without (D3), under (D5)**: with at least three actions, the rules on costs that meet (D2),
(D4), (D5) and (D6) are exactly the power laws `c^(−β)` with `β ≥ 0` and the least cost with
uniform ties, the case `β = ∞`.

* `A`: the actions
* `hA`: there are three different actions
* `r`: the rule on costs
* `hr`: `r` obeys the laws of a decision rule

The result is the equivalence. -/
theorem powerForm_closed_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) :
    (AxiomD2 costs r ∧ AxiomD4 costs r ∧ AxiomD5 r ∧ AxiomD6 costs id r) ↔
      (∃ β : ℝ, 0 ≤ β ∧ SameOn costs r (powerLaw β)) ∨
        SameOn costs r (leastRule uniformTie) := by
  constructor
  · rintro ⟨h2, h4, h5, h6⟩
    by_cases h3 : AxiomD3 costs r
    · exact Or.inl (powerForm_of_axioms hA hr h2 h3 h4 h5 h6)
    · obtain ⟨x, y, hx, hxy, h⟩ := exists_pairZero hr h2 h4 h6 h3
      exact Or.inr (sameOn_leastRule_of_pairZero hr h4 h6
        (h.all_of_scale hA hr h2 h4 h5 h6 hx hxy))
  · rintro (h | h)
    · obtain ⟨h2, -, h4, h5, h6⟩ := (powerForm_iff hA hr).2 h
      exact ⟨h2, h4, h5, h6⟩
    · exact ⟨h.symm.axiomD2 leastRule_axiomD2, h.symm.axiomD4 leastRule_axiomD4,
        fun k hk => h.symm.invariantUnder (leastRule_axiomD57.1 k hk),
        h.symm.axiomD6 leastRule_axiomD6⟩

/-- **Without (D3), under (D5′)**: with at least three actions, the rules on costs that meet (D2),
(D4), (D5′) and (D6) are exactly the exponential rules `e^(−βc)` with `β ≥ 0` and the least cost
with uniform ties.

* `A`: the actions
* `hA`: there are three different actions
* `r`: the rule on costs
* `hr`: `r` obeys the laws of a decision rule

The result is the equivalence. -/
theorem expForm_closed_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {r : DecisionRule ℝ A}
    (hr : r.IsRule) :
    (AxiomD2 costs r ∧ AxiomD4 costs r ∧ AxiomD5Shift r ∧ AxiomD6 costs id r) ↔
      (∃ β : ℝ, 0 ≤ β ∧ SameOn costs r (expRule β)) ∨
        SameOn costs r (leastRule uniformTie) := by
  constructor
  · rintro ⟨h2, h4, h5, h6⟩
    by_cases h3 : AxiomD3 costs r
    · exact Or.inl (expForm_of_axioms hA hr h2 h3 h4 h5 h6)
    · obtain ⟨x, y, hx, hxy, h⟩ := exists_pairZero hr h2 h4 h6 h3
      exact Or.inr (sameOn_leastRule_of_pairZero hr h4 h6
        (h.all_of_shift hA hr h2 h4 h5 h6 hx hxy))
  · rintro (h | h)
    · obtain ⟨h2, -, h4, h5, h6⟩ := (expForm_iff hA hr).2 h
      exact ⟨h2, h4, h5, h6⟩
    · exact ⟨h.symm.axiomD2 leastRule_axiomD2, h.symm.axiomD4 leastRule_axiomD4,
        fun t => h.symm.invariantUnder (leastRule_axiomD57.2.1 t),
        h.symm.axiomD6 leastRule_axiomD6⟩

/-- **Without (D3), under both (D5) and (D5′)**: with at least three actions two rules are left,
the uniform rule and the least cost with uniform ties.

* `A`: the actions
* `hA`: there are three different actions
* `r`: the rule on costs
* `hr`: `r` obeys the laws of a decision rule

The result is the equivalence. -/
theorem uniformForm_closed_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    {r : DecisionRule ℝ A} (hr : r.IsRule) :
    (AxiomD2 costs r ∧ AxiomD4 costs r ∧ AxiomD5 r ∧ AxiomD5Shift r ∧ AxiomD6 costs id r) ↔
      SameOn costs r uniformRule ∨ SameOn costs r (leastRule uniformTie) := by
  constructor
  · rintro ⟨h2, h4, h5, h5', h6⟩
    by_cases h3 : AxiomD3 costs r
    · exact Or.inl ((uniformForm_iff hA hr).1 ⟨h2, h3, h4, h5, h5'⟩)
    · rcases (powerForm_closed_iff hA hr).1 ⟨h2, h4, h5, h6⟩ with ⟨β, -, h⟩ | h
      · exact absurd (h.symm.axiomD3 (luceRule_axiomD3 fun c _ => powerWeight_pos β c)) h3
      · exact Or.inr h
  · rintro (h | h)
    · obtain ⟨h2, -, h4, h5, h5'⟩ := (uniformForm_iff hA hr).2 h
      exact ⟨h2, h4, h5, h5', h.symm.axiomD6 uniformRule_axiomD567.2.2.1⟩
    · exact ⟨h.symm.axiomD2 leastRule_axiomD2, h.symm.axiomD4 leastRule_axiomD4,
        fun k hk => h.symm.invariantUnder (leastRule_axiomD57.1 k hk),
        fun t => h.symm.invariantUnder (leastRule_axiomD57.2.1 t),
        h.symm.axiomD6 leastRule_axiomD6⟩

/-- **The least cost with uniform ties is the limit of the power laws** for `β → ∞`, at every menu
of positive costs.

* `hm`, `ha`: `IsMenu costs l c`; `a ∈ l`
* `A`: the actions
* `l`, `c`: a menu (`hm`)
* `a`: an available action (`ha`)

The result: the probability of `a` under `powerLaw β` tends to that under
`leastRule uniformTie`. -/
theorem tendsto_powerLaw_leastRule {l : List A} {c : A → ℝ} (hm : IsMenu costs l c) {a : A}
    (ha : a ∈ l) :
    Tendsto (fun β : ℝ => actProb (powerLaw β) l c a) atTop
      (𝓝 (actProb (leastRule uniformTie) l c a)) := by
  classical
  have h := tendsto_softWeight (vol := fun _ => 1) (fun b hb => hm.mem b hb)
    (fun _ _ => one_pos) ha
  have e : actProb (leastRule uniformTie) l c a =
      if a ∈ leastActions l c then 1 / ((leastActions l c).map fun _ => (1 : ℝ)).sum else 0 := by
    by_cases hmem : a ∈ leastActions l c
    · rw [ite_eq_left hmem, actProb_leastRule_of_mem hm.nodup hmem, List.map_const',
        List.sum_replicate, nsmul_eq_mul, mul_one]
    · rw [ite_eq_right hmem, actProb_leastRule_of_not_mem hmem]
  rw [e]
  refine h.congr fun β => ?_
  rw [actProb_powerLaw β hm ha]
  simp only [one_mul]

end SafeAgents

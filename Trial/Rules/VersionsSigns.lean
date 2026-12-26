import SafeAgents.Rules.SeveralFormIff
import Trial.Rules.SeveralPriority
import Trial.Rules.VersionsCopies

/-!
# Continuity in the place of ‘better in everything is at least as probable’

The proposed rule with several limits is the only one that meets a list of axioms
(`severalForm_iff_unique` in `SafeAgents/Rules/SeveralFormIff.lean`). One of them, `pareto`, says
that an action that is at least as good in everything is at least as probable. This file puts
another axiom in its place: the probabilities depend continuously on the data (`ContMany`).

* **`signForm_iff_unique`**: with at least three actions and finitely many limits, the axioms hold
  if and only if the rule has the form

  `π(a) ∝ exp(α q(a) + ∑_i (c_i max(0, x_i(a) − t_i) − b_i max(0, t_i − x_i(a))))`

  where `α` and all `b_i` and `c_i` may be **any real numbers**, positive, zero or negative; and
  then for exactly one choice of them. So continuity gives the form, and `pareto` the signs
  (`pareto_iff_signs` in `Trial/Rules/VersionsSignsStrict.lean`).
* `pareto` has carried a second thing along: actions with the same data are equally probable
  (`EqualAlike`). It stands on the list by itself here. Without it each action can have a factor of
  its own (`names_needed` in `Trial/Rules/VersionsSignsNames.lean`).

The proof rests on `linear_of_add`: a continuous function that is additive on the numbers from 0 on
is linear there.
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-! ### One coordinate -/

/-- **A continuous function that is additive from 0 on is linear there.**

* `f`, `hf`: a continuous function (the first implicit)
* `h`: the value of a sum of two numbers that are not negative is the sum of the values
* `x`, `hx`: a number that is not negative (the first implicit)

The result is an equation: `f x = f 1 · x`. -/
theorem linear_of_add {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y) {x : ℝ} (hx : 0 ≤ x) : f x = f 1 * x := by
  have p : ∀ u : ℝ, 0 ≤ u + |u| := fun u => by linarith [neg_abs_le u]
  -- the function is continued to all numbers so that it is additive there
  let F : ℝ →+ ℝ := AddMonoidHom.mk' (fun x => f (x + |x|) - f |x|) fun x y => by
    have e : f (x + y + |x + y|) + (f |x| + f |y|) =
        f |x + y| + (f (x + |x|) + f (y + |y|)) := by
      rw [← h _ _ (abs_nonneg x) (abs_nonneg y), ← h _ _ (p x) (p y),
        ← h _ _ (p (x + y)) (add_nonneg (abs_nonneg x) (abs_nonneg y)),
        ← h _ _ (abs_nonneg _) (add_nonneg (p x) (p y))]
      congr 1
      ring
    linarith
  have hF : Continuous F := by
    show Continuous fun x => f (x + |x|) - f |x|
    fun_prop
  have key : ∀ u, 0 ≤ u → F u = f u := fun u hu => by
    show f (u + |u|) - f |u| = f u
    rw [abs_of_nonneg hu, h u u hu hu]
    ring
  have h1 := map_real_smul F hF x 1
  rw [smul_eq_mul, smul_eq_mul, mul_one, key x hx, key 1 zero_le_one] at h1
  rw [h1, mul_comm]

/-- **A positive continuous function that turns sums into products is exponential**, from 0 on.

* `g`, `hg`, `hc`: a function that is positive and continuous (the first implicit)
* `h`: for two numbers that are not negative, `g (x + y) · g 0 = g x · g y`

The result is a factor `r`, of any sign, with `g x = g 0 · exp(r x)` for all `x ≥ 0`. -/
theorem exp_of_ray {g : ℝ → ℝ} (hg : ∀ u, 0 < g u) (hc : Continuous g)
    (h : ∀ x y, 0 ≤ x → 0 ≤ y → g (x + y) * g 0 = g x * g y) :
    ∃ r : ℝ, ∀ x, 0 ≤ x → g x = g 0 * Real.exp (r * x) := by
  have hf : Continuous fun x => Real.log (g x) - Real.log (g 0) :=
    (hc.log fun x => (hg x).ne').sub continuous_const
  refine ⟨Real.log (g 1) - Real.log (g 0), fun x hx => ?_⟩
  have e := linear_of_add hf (fun x y hx hy => by
    have h0 := congrArg Real.log (h x y hx hy)
    rw [Real.log_mul (hg _).ne' (hg _).ne', Real.log_mul (hg _).ne' (hg _).ne'] at h0
    linarith) hx
  rw [← e, Real.exp_sub, Real.exp_log (hg _), Real.exp_log (hg _), mul_div_cancel₀ _ (hg 0).ne']

/-- **A positive continuous function whose quotients do not change under shifts on either side of
`t`** is an exponential function on either side. This is `kink_of_shift` with ‘continuous’ in the
place of ‘monotone’; the two factors may then have any sign.

* `g`, `hg`, `hc`: a function that is positive and continuous (the first implicit)
* `t`: the target (implicit)
* `h1`: below `t` the quotients of values do not change under a common shift that stays below `t`
* `h2`: the same above `t`

The result is a pair of real numbers `b`, `c` with
`g(u) = g(t) exp(c max(0, u − t) − b max(0, t − u))`. -/
theorem kink_of_continuous {g : ℝ → ℝ} (hg : ∀ u, 0 < g u) (hc : Continuous g) {t : ℝ}
    (h1 : ∀ u w k, u ≤ t → w ≤ t → u + k ≤ t → w + k ≤ t → g (u + k) * g w = g (w + k) * g u)
    (h2 : ∀ u w k, t ≤ u → t ≤ w → t ≤ u + k → t ≤ w + k → g (u + k) * g w = g (w + k) * g u) :
    ∃ b c : ℝ, ∀ u, g u = g t * Real.exp (c * max 0 (u - t) - b * max 0 (t - u)) := by
  obtain ⟨c, hc'⟩ := exp_of_ray (g := fun x => g (t + x)) (fun _ => hg _) (by fun_prop)
    fun x y hx hy => by
      have h := h2 (t + x) t y (by linarith) le_rfl (by linarith) (by linarith)
      simp only [add_zero, ← add_assoc]
      rw [h, mul_comm]
  obtain ⟨b, hb'⟩ := exp_of_ray (g := fun x => g (t - x)) (fun _ => hg _) (by fun_prop)
    fun x y hx hy => by
      have h := h1 (t - x) t (-y) (by linarith) le_rfl (by linarith) (by linarith)
      simp only [sub_zero, ← sub_sub]
      rw [show t - x - y = t - x + -y by ring, h, mul_comm, show t + -y = t - y by ring]
  refine ⟨-b, c, fun u => ?_⟩
  rcases le_total u t with h | h
  · have e := hb' (t - u) (by linarith)
    simp only [sub_sub_cancel, sub_zero] at e
    rw [max_eq_left (sub_nonpos.2 h), max_eq_right (sub_nonneg.2 h), e]
    congr 2
    ring
  · have e := hc' (u - t) (by linarith)
    simp only [add_sub_cancel, add_zero] at e
    rw [max_eq_right (sub_nonneg.2 h), max_eq_left (sub_nonpos.2 h), e]
    congr 2
    ring

/-! ### All coordinates -/

/-- A function of several levels that does not change if one of them is put to its target is
constant.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `t`: the targets
* `f`, `hf`: the function; putting one level to its target does not change its value
* `y`: some levels

The result is that the value at `y` is the value at the targets. -/
theorem const_of_targets [Fintype I] [DecidableEq I] (t : I → ℝ) {f : (I → ℝ) → ℝ}
    (hf : ∀ y i, f (Function.update y i (t i)) = f y) (y : I → ℝ) : f y = f t := by
  have h : ∀ S : Finset I, f (S.piecewise t y) = f y := fun S => by
    induction S using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert i S _ ih => rw [Finset.piecewise_insert, hf, ih]
  rw [← h Finset.univ, Finset.piecewise_univ]

/-- **A positive continuous weight for which only differences count has the form.**

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `t`: the targets (implicit)
* `v`, `hv`, `hc`: a weight of the data, positive and continuous (the first implicit)
* `hq`: a common summand of the assistance values does not change the quotients of the weights
* `hs`: neither does a common shift of one level, as long as it stays on one side of the target

The result is a choice of real numbers `α`, `b_i`, `c_i` for which the weight is a multiple of
`severalWeight`. -/
theorem weight_of_shifts [Fintype I] [DecidableEq I] {t : I → ℝ} {v : ManyData I → ℝ}
    (hv : ∀ y, 0 < v y) (hc : Continuous v)
    (hq : ∀ (k : ℝ) (y z : ManyData I), v (y.1, y.2 + k) * v z = v (z.1, z.2 + k) * v y)
    (hs : ∀ (i : I) (k : ℝ) (y z : ManyData I),
      (y.1 i ≤ t i ∧ z.1 i ≤ t i ∧ y.1 i + k ≤ t i ∧ z.1 i + k ≤ t i) ∨
        (t i ≤ y.1 i ∧ t i ≤ z.1 i ∧ t i ≤ y.1 i + k ∧ t i ≤ z.1 i + k) →
      v (shiftAt i k y) * v z = v (shiftAt i k z) * v y) :
    ∃ (α : ℝ) (b c : I → ℝ), ∀ y, v y = v (t, 0) * severalWeight t α b c y := by
  -- assistance
  have hqe : ∀ x y, v (t, x + y) * v (t, 0) = v (t, x) * v (t, y) := fun x y => by
    have h := hq y (t, x) (t, 0)
    simp only [zero_add] at h
    rw [h, mul_comm]
  obtain ⟨α, hα⟩ := exp_of_ray (g := fun q => v (t, q)) (fun _ => hv _) (by fun_prop)
    fun x y _ _ => hqe x y
  have hα' : ∀ q, v (t, q) = v (t, 0) * Real.exp (α * q) := fun q => by
    rcases le_total 0 q with h | h
    · exact hα q h
    · have e1 := hqe q (-q)
      have e2 : v (t, -q) = v (t, 0) * Real.exp (α * -q) := hα (-q) (by linarith)
      rw [add_neg_cancel, e2] at e1
      have e3 : Real.exp (α * -q) * Real.exp (α * q) = 1 := by
        rw [← Real.exp_add, show α * -q + α * q = 0 by ring, Real.exp_zero]
      refine mul_left_cancel₀ (hv (t, 0)).ne' ?_
      linear_combination (-(v (t, 0) * v (t, q)) * e3) - Real.exp (α * q) * e1
  -- one constraint
  have hup : ∀ (i : I) (w : I → ℝ) (u k q : ℝ),
      shiftAt i k (Function.update w i u, q) = (Function.update w i (u + k), q) := by
    intro i w u k q
    simp [shiftAt]
  have hone : ∀ i, ∃ b c : ℝ, ∀ u, v (Function.update t i u, 0) =
      v (Function.update t i (t i), 0) *
        Real.exp (c * max 0 (u - t i) - b * max 0 (t i - u)) := by
    intro i
    refine kink_of_continuous (g := fun u => v (Function.update t i u, 0)) (fun _ => hv _) ?_ ?_ ?_
    · exact hc.comp (.prodMk (continuous_const.update i continuous_id) continuous_const)
    · intro u w k g1 g2 g3 g4
      have h := hs i k (Function.update t i u, 0) (Function.update t i w, 0)
        (Or.inl (by simpa using ⟨g1, g2, g3, g4⟩))
      rwa [hup, hup] at h
    · intro u w k g1 g2 g3 g4
      have h := hs i k (Function.update t i u, 0) (Function.update t i w, 0)
        (Or.inr (by simpa using ⟨g1, g2, g3, g4⟩))
      rwa [hup, hup] at h
  choose b c hbc using hone
  simp only [Function.update_eq_self] at hbc
  refine ⟨α, b, c, fun y => ?_⟩
  -- the quotient of the two weights does not change if one level is put to its target
  have hW := severalWeight_pos t α b c
  have key := const_of_targets t (f := fun x => v (x, y.2) / severalWeight t α b c (x, y.2))
    (fun x i => by
      have h4 := hs i (t i - x i) (x, y.2) (Function.update t i (x i), 0) (by
        rcases le_total (x i) (t i) with g | g
        · exact Or.inl (by simpa using g)
        · exact Or.inr (by simpa using g))
      rw [hup, add_sub_cancel, Function.update_eq_self, hbc i (x i)] at h4
      have h5 : shiftAt i (t i - x i) (x, y.2) = (Function.update x i (t i), y.2) := by
        simp [shiftAt]
      have h6 := severalWeight_change t α b c (x, y.2) i (t i)
      simp only [sub_self, max_self, mul_zero, zero_sub] at h6
      rw [h5] at h4
      -- the change of the weight `v` at this step
      have h7 : v (Function.update x i (t i), y.2) *
          Real.exp (c i * max 0 (x i - t i) - b i * max 0 (t i - x i)) = v (x, y.2) :=
        mul_left_cancel₀ (hv (t, 0)).ne' (by linear_combination h4)
      rw [div_eq_div_iff (hW _).ne' (hW _).ne', h6, Real.exp_neg, ← h7]
      have h8 := (Real.exp_pos (c i * max 0 (x i - t i) - b i * max 0 (t i - x i))).ne'
      field_simp) y.1
  have h9 : severalWeight t α b c (t, y.2) = Real.exp (α * y.2) := by simp [severalWeight]
  simp only [h9, hα' y.2] at key
  rw [mul_div_assoc, div_self (Real.exp_pos _).ne', mul_one,
    div_eq_iff (hW _).ne'] at key
  exact key

/-! ### The theorem -/

/-- **Equal data, equal probability**: two available actions with the same levels and the same
assistance value are equally probable.

* `I`, `A`: the constraints and the actions (implicit)
* `R`: the rule

The result is a proposition. -/
def EqualAlike (R : DataRule (ManyData I) A) : Prop :=
  ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, x a = x b → actProb R l x a = actProb R l x b

/-- **The weight of a continuous Luce rule is continuous**, if there are two actions.

* `I`, `A`: the constraints and the actions (implicit)
* `hA`: there are two different actions
* `v`, `hv`: the weight, positive (the first implicit)
* `h`: the rule is continuous in the data

The result is that `v` is continuous. -/
theorem weight_continuous (hA : ∃ a b : A, a ≠ b) {v : ManyData I → ℝ} (hv : ∀ y, 0 < v y)
    (h : ContMany (luceRule v : DataRule (ManyData I) A)) : Continuous v := by
  classical
  obtain ⟨a, b, hab⟩ := hA
  have h1 : Continuous fun y => actProb (luceRule v) [a, b]
      (Function.update (fun _ => ((0, 0) : ManyData I)) a y) a :=
    (h [a, b] (List.cons_ne_nil _ _) (by simp [hab]) a List.mem_cons_self).comp
      (continuous_const.update a continuous_id)
  have e : ∀ y, actProb (luceRule v) [a, b]
      (Function.update (fun _ => ((0, 0) : ManyData I)) a y) a = v y / (v y + v (0, 0)) :=
    fun y => by
      rw [(actProb_luceRule_pair v hab _).1, Function.update_self, Function.update_of_ne hab.symm]
  simp only [e] at h1
  have h0 := hv (0, 0)
  have h2 : ∀ y, 1 - v y / (v y + v (0, 0)) = v (0, 0) / (v y + v (0, 0)) := fun y => by
    have h3 := hv y
    field_simp
    ring
  have h4 : v = fun y =>
      v (0, 0) * (v y / (v y + v (0, 0)) / (1 - v y / (v y + v (0, 0)))) := funext fun y => by
    have h3 := hv y
    rw [h2]
    field_simp
  rw [h4]
  refine continuous_const.mul (h1.div (continuous_const.sub h1) fun y => ?_)
  show 1 - v y / (v y + v (0, 0)) ≠ 0
  rw [h2]
  exact (div_pos h0 (add_pos (hv y) h0)).ne'

/-- **The rule with several limits is continuous**, whatever its numbers are.

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`: `I` is finite
* `t`, `α`, `b`, `c`: the targets and the numbers, of any sign

The result is `ContMany`. -/
theorem severalRule_contMany [Fintype I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ) :
    ContMany (severalRule t α b c : DataRule (ManyData I) A) := fun l h0 hl a ha => by
  have hcont : Continuous (severalWeight t α b c) := by
    unfold severalWeight
    fun_prop
  have h := luceRule_contData (A := A) (D := Set.univ)
    (fun y _ => severalWeight_pos t α b c y) hcont.continuousOn l h0 hl a ha
  rwa [show {x : A → ManyData I | ∀ b ∈ l, x b ∈ Set.univ} = Set.univ from
    Set.eq_univ_of_forall fun _ _ _ => Set.mem_univ _, continuousOn_univ] at h

/-- **With continuity in the place of ‘better in everything is at least as probable’ all real
numbers remain**, for at least three actions and finitely many constraints.

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`: there are three different actions
* `t`: the targets
* `R`, `hR`: the rule, which obeys the laws of a rule on all data (the first implicit)

The result is an equivalence. On the left: actions with equal data are equally probable, the rule
is continuous, and it meets every axiom of the list apart from `pareto`. On the right: for exactly
one choice of real numbers `(α, b, c)`, of any sign, it is the rule `severalRule t α b c`. -/
theorem signForm_iff_unique [Fintype I] [DecidableEq I] (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    (t : I → ℝ) {R : DataRule (ManyData I) A} (hR : R.IsRuleOn Set.univ) :
    (EqualAlike R ∧ ContMany R ∧ ∀ X : SeveralAxiom I, X ≠ .pareto → X.Holds t R) ↔
      ∃! p : ℝ × (I → ℝ) × (I → ℝ), SameOn Set.univ R (severalRule t p.1 p.2.1 p.2.2) := by
  constructor
  · rintro ⟨he, hc, h⟩
    have h3 : AxiomD3 Set.univ R := h .positive (by simp)
    have h4 : AxiomD4 Set.univ R := h .luce (by simp)
    obtain ⟨v, hv, hs⟩ := luceForm_of_axioms hA hR (names_of_same hA hR h3 h4 he) h3 h4
    obtain ⟨a₀, b₀, -, hab, -, -⟩ := hA
    have hA2 : ∃ a b : A, a ≠ b := ⟨a₀, b₀, hab⟩
    have hv' : ∀ y, 0 < v y := fun y => hv y (Set.mem_univ y)
    have hcv : Continuous v := weight_continuous hA2 hv' fun l h0 hl a ha =>
      (hc l h0 hl a ha).congr fun x => hs l x ⟨h0, hl, fun _ _ => Set.mem_univ _⟩ a ha
    obtain ⟨α, b, c, hw⟩ := weight_of_shifts (t := t) hv' hcv
      (fun k y z => luceRule_ratio_of_invariant hA2 hv
        (hs.invariantUnder (h .assistance (by simp) k)) (Set.mem_univ y) (Set.mem_univ z)
        (Set.mem_univ _) (Set.mem_univ _))
      (fun i k y z hyz => by
        have e : ∀ w : ManyData I, (shiftAt i k w).1 i = w.1 i + k := fun w =>
          Function.update_self ..
        rcases hyz with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
        · exact luceRule_ratio_of_invariant hA2 (D := {y : ManyData I | y.1 i ≤ t i})
            (fun z _ => hv' z) ((sameOn_mono (Set.subset_univ _) hs).invariantUnder
              (h (.below i) (by simp) k)) g1 g2
            (show (shiftAt i k y).1 i ≤ t i by rw [e]; exact g3)
            (show (shiftAt i k z).1 i ≤ t i by rw [e]; exact g4)
        · exact luceRule_ratio_of_invariant hA2 (D := {y : ManyData I | t i ≤ y.1 i})
            (fun z _ => hv' z) ((sameOn_mono (Set.subset_univ _) hs).invariantUnder
              (h (.above i) (by simp) k)) g1 g2
            (show t i ≤ (shiftAt i k y).1 i by rw [e]; exact g3)
            (show t i ≤ (shiftAt i k z).1 i by rw [e]; exact g4))
    have hf : SameOn Set.univ R (severalRule t α b c) :=
      hs.trans (luceRule_sameOn_of_mul (hv' (t, 0)).ne' fun y _ => hw y)
    refine ⟨(α, b, c), hf, fun p hp => ?_⟩
    obtain ⟨e1, e2, e3⟩ := severalRule_unique hA2 (hp.symm.trans hf)
    exact Prod.ext e1 (Prod.ext e2 e3)
  · rintro ⟨⟨α, b, c⟩, hs, -⟩
    refine ⟨fun l x hm a ha b' hb e => ?_, fun l h0 hl a ha => ?_, fun X hX =>
      holds_of_same hs (severalRule_holds_any t α b c X hX)⟩
    · exact (equal_of_copy (hs.symm.axiomD2 (luceRule_axiomD2 _ _)) hm ha hb e).symm
    · exact (severalRule_contMany t α b c l h0 hl a ha).congr fun x =>
        (hs l x ⟨h0, hl, fun _ _ => Set.mem_univ _⟩ a ha).symm

end SafeAgents.Constrained

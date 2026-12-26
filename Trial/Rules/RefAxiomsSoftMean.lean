import Trial.Rules.RefAxiomsForm
import Trial.Rules.RefAxiomsMap

/-!
# The soft mean and the plain mean as references (trial)

First part of the characterisation of the soft mean as a reference
(`Trial/Rules/RefAxiomsGroups.lean`), with the axioms of `Trial/Rules/RefAxioms.lean`.

* `expMean β`: the soft mean `(1/β) log ((Σ_a e^(β ℓ a))/n)` with the sharpness `β`, and the plain
  mean `(Σ_a ℓ a)/n` for `β = 0`; for `β < 0` it lies below the plain mean. `expMean_iff` gives one
  equation for all three cases.
* `expMeanAt_axioms`: as a reference it meets (R1) to (R4), (R5′) and (R7): one number, names, a
  common shift, levels only, strictly monotone, a group counts as many times as it has actions.
* `mean_lt_expMean`: where two levels differ, it lies above the plain mean for `β > 0` and below it
  for `β < 0`.

**Status**: proved with the standard axioms only; no `sorry`. New definitions, for review:
`expMean`, `expMeanAt`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### One formula for the soft mean and the plain mean -/

/-- **The soft mean with the sharpness `β`**, `(1/β) log ((Σ_a e^(β ℓ a))/n)` over the `n` actions
of the menu, and the plain mean `(Σ_a ℓ a)/n`, its limit, for `β = 0`.

* `A`: the actions
* `β`: the sharpness, any real number
* `l`: the menu
* `ℓ`: the levels

The result is a real number. -/
noncomputable def expMean (β : ℝ) (l : List A) (ℓ : A → ℝ) : ℝ :=
  if β = 0 then (l.map ℓ).sum / l.length else softMean β l ℓ

/-- **The soft mean with the sharpness `β`** as a reference; the plain mean for `β = 0`. For `β > 0`
it is the version `softMeanRef` at this sharpness (`expMeanAt_eq`).

* `A`: the actions
* `β`: the sharpness, any real number

The result is the reference. -/
def expMeanAt (β : ℝ) : Ref A := fun c r => r = expMean β c.menu c.after

/-- For a sharpness that is not 0, `expMeanAt` is the version `softMeanRef`.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: its sharpness is not 0

The result is the equality of the two references. -/
theorem expMeanAt_eq {P : Par} (hP : P.beta ≠ 0) :
    expMeanAt (A := A) P.beta = softMeanRef P := by
  funext c r
  exact congrArg (r = ·) (ite_eq_right hP)

/-- A list that is not empty has a positive length, as a real number.

* `A`: the actions
* `l`: the list (implicit)
* `hl`: it is not empty

The result is `0 < l.length`. -/
theorem length_pos_real {l : List A} (hl : l ≠ []) : (0 : ℝ) < l.length :=
  Nat.cast_pos.2 (List.length_pos_iff.2 hl)

/-- The sum of `expGen β` over a list, for `β ≠ 0`.

* `A`: the actions
* `β`: the sharpness (implicit)
* `hβ`: it is not 0
* `l`: the list
* `ℓ`: the levels

The result is `Σ expGen β (ℓ a) = (Σ e^(β ℓ a) − n)/β`. -/
theorem sum_expGen {β : ℝ} (hβ : β ≠ 0) (l : List A) (ℓ : A → ℝ) :
    (l.map fun a => expGen β (ℓ a)).sum =
      ((l.map fun a => Real.exp (β * ℓ a)).sum - l.length) / β := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, expGen_of_ne hβ,
      List.length_cons]
    push_cast
    ring

/-- **The equation of the soft mean**, in one form for all `β`: `r` is the soft mean if and only if
`Σ_a g (ℓ a) = n g r` with `g = expGen β`.

* `A`: the actions
* `β`: the sharpness
* `l`: the menu (implicit)
* `hl`: it is not empty
* `ℓ`: the levels
* `r`: the number

The result is the equivalence. -/
theorem expMean_iff (β : ℝ) {l : List A} (hl : l ≠ []) (ℓ : A → ℝ) (r : ℝ) :
    r = expMean β l ℓ ↔ (l.map fun a => expGen β (ℓ a)).sum = l.length * expGen β r := by
  have hn := length_pos_real hl
  have key : (l.map fun a => expGen β (ℓ a)).sum = l.length * expGen β (expMean β l ℓ) := by
    by_cases hβ : β = 0
    · subst hβ
      have e : (l.map fun a => expGen 0 (ℓ a)) = l.map ℓ :=
        List.map_congr_left fun a _ => expGen_zero _
      rw [e, expGen_zero, expMean, ite_eq_left rfl, mul_div_cancel₀ _ hn.ne']
    · have e : Real.exp (β * expMean β l ℓ) =
          (l.map fun a => Real.exp (β * ℓ a)).sum / l.length := by
        rw [expMean, ite_eq_right hβ, softMean, ← mul_assoc, mul_one_div_cancel hβ, one_mul,
          Real.exp_log (div_pos (sum_exp_pos hl _) hn)]
      rw [sum_expGen hβ, expGen_of_ne hβ, e]
      field_simp
  constructor
  · rintro rfl
    exact key
  · intro h
    exact (expGen_strictMono β).injective (mul_left_cancel₀ hn.ne' (h.symm.trans key))

/-! ### It meets the axioms -/

/-- **The soft mean meets the axioms (R1), (R4), (R2), (R3), (R5′) and (R7)**, for every `β`, the
plain mean (`β = 0`) among them.

* `A`: the actions
* `β`: the sharpness

The result is the conjunction. -/
theorem expMeanAt_axioms (β : ℝ) :
    RefOne (expMeanAt (A := A) β) ∧ RefLevels (expMeanAt (A := A) β) ∧
      RefNames (expMeanAt (A := A) β) ∧ RefShift (expMeanAt (A := A) β) ∧
      RefStrict (expMeanAt (A := A) β) ∧ RefGroups (expMeanAt (A := A) β) := by
  refine ⟨fun c _ => ⟨_, rfl, fun _ h => h⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro c c' hc hc' hm ha r hr
    refine (expMean_iff β hc'.ne_nil _ _).2 ?_
    rw [hm, List.map_congr_left fun a h => by rw [ha a h]]
    exact (expMean_iff β hc.ne_nil _ _).1 hr
  · intro c hc σ l hl r hr
    refine (expMean_iff β (hc.rename σ hl).ne_nil _ _).2 ?_
    show (l.map fun a => expGen β (c.after (σ.symm a))).sum = l.length * expGen β r
    rw [(hl.map _).sum_eq, List.map_map, hl.length_eq, List.length_map,
      ← (expMean_iff β hc.ne_nil _ _).1 hr]
    exact congrArg List.sum (List.map_congr_left fun a _ => by simp)
  · intro c hc δ r hr
    refine (expMean_iff β hc.ne_nil _ _).2 ?_
    have e := (expMean_iff β hc.ne_nil _ _).1 hr
    have e1 : ∀ l : List A, (l.map fun a => expGen β (c.after a + δ)).sum =
        Real.exp (β * δ) * (l.map fun a => expGen β (c.after a)).sum + l.length * expGen β δ := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, expGen_add,
          List.length_cons]
        push_cast
        ring
    show (c.menu.map fun a => expGen β (c.after a + δ)).sum = c.menu.length * expGen β (r + δ)
    rw [e1, e, expGen_add]
    ring
  · intro c hc ℓ hle ⟨a, ha, hlt⟩ r r' hr hr'
    have e := (expMean_iff β hc.ne_nil _ _).1 hr
    have e' : (c.menu.map fun a => expGen β (ℓ a)).sum = c.menu.length * expGen β r' :=
      (expMean_iff β hc.ne_nil _ _).1 hr'
    have h : (c.menu.map fun a => expGen β (c.after a)).sum <
        (c.menu.map fun a => expGen β (ℓ a)).sum :=
      List.sum_lt_sum _ _ (fun b hb => (expGen_strictMono β).monotone (hle b hb))
        ⟨a, ha, expGen_strictMono β hlt⟩
    rw [e, e'] at h
    exact (expGen_strictMono β).lt_iff_lt.1
      (lt_of_mul_lt_mul_left h (length_pos_real hc.ne_nil).le)
  · intro c l m ℓ hl hlm h0 hm r r' hr hr'
    have hne : l ++ m ≠ [] := hlm.ne_nil
    have e : ((l ++ m).map fun a => expGen β (c.after a)).sum = (l ++ m).length * expGen β r :=
      (expMean_iff β hne _ _).1 hr
    have e0 : (l.map fun a => expGen β (ℓ a)).sum = (l.map fun a => expGen β (c.after a)).sum := by
      rw [(expMean_iff β hl.ne_nil c.after _).1 rfl]
      have h1 : (l.map fun a => expGen β (ℓ a)) =
          l.map fun _ => expGen β (expMean β l c.after) :=
        List.map_congr_left fun a ha => congrArg (expGen β) (h0 a ha)
      rw [h1, List.map_const', List.sum_replicate, nsmul_eq_mul]
    have e1 : (m.map fun a => expGen β (ℓ a)).sum = (m.map fun a => expGen β (c.after a)).sum :=
      congrArg List.sum (List.map_congr_left fun b hb => by rw [hm b hb])
    have e2 : r = expMean β (l ++ m) ℓ := (expMean_iff β hne _ _).2 (by
      rw [← e, List.map_append, List.sum_append, e0, e1, List.map_append, List.sum_append])
    exact Eq.trans hr' e2.symm

/-! ### Above or below the plain mean -/

/-- **Where two levels differ, the soft mean lies above the plain mean for `β > 0` and below it for
`β < 0`.**

* `A`: the actions
* `β`: the sharpness (implicit)
* `hβ`: it is not 0
* `l`: the menu (implicit)
* `ℓ`: the levels (implicit)
* `a`, `b`: two actions of the menu (implicit)
* `ha`, `hb`: they are on it
* `hab`: their levels differ

The result is `β · (plain mean) < β · expMean β l ℓ`. -/
theorem mean_lt_expMean {β : ℝ} (hβ : β ≠ 0) {l : List A} {ℓ : A → ℝ} {a b : A} (ha : a ∈ l)
    (hb : b ∈ l) (hab : ℓ a ≠ ℓ b) : β * ((l.map ℓ).sum / l.length) < β * expMean β l ℓ := by
  have hl : l ≠ [] := List.ne_nil_of_mem ha
  have hn := length_pos_real hl
  obtain ⟨m, hm⟩ : ∃ m, m = (l.map ℓ).sum / l.length := ⟨_, rfl⟩
  have hm' : (l.map ℓ).sum = l.length * m := by rw [hm, mul_div_cancel₀ _ hn.ne']
  rw [← hm]
  -- the tangent of the exponential function at the plain mean
  have h1 : ∀ x, Real.exp (β * m) * (1 + β * (x - m)) ≤ Real.exp (β * x) := fun x => by
    have e := Real.add_one_le_exp (β * (x - m))
    have e1 : Real.exp (β * x) = Real.exp (β * m) * Real.exp (β * (x - m)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e1]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have h2 : ∀ x, x ≠ m → Real.exp (β * m) * (1 + β * (x - m)) < Real.exp (β * x) := fun x hx => by
    have e := Real.add_one_lt_exp (mul_ne_zero hβ (sub_ne_zero.2 hx))
    have e1 : Real.exp (β * x) = Real.exp (β * m) * Real.exp (β * (x - m)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [e1]
    exact mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos _)
  have h3 : ∃ x ∈ l, ℓ x ≠ m := by
    by_contra h
    push Not at h
    exact hab ((h a ha).trans (h b hb).symm)
  obtain ⟨x, hx, hxm⟩ := h3
  have h4 : (l.map fun a => Real.exp (β * m) * (1 + β * (ℓ a - m))).sum <
      (l.map fun a => Real.exp (β * ℓ a)).sum :=
    List.sum_lt_sum _ _ (fun a _ => h1 _) ⟨x, hx, h2 _ hxm⟩
  have h5 : ∀ k : List A, (k.map fun a => Real.exp (β * m) * (1 + β * (ℓ a - m))).sum =
      Real.exp (β * m) * (k.length + β * ((k.map ℓ).sum - k.length * m)) := by
    intro k
    induction k with
    | nil => simp
    | cons a k ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      ring
  rw [h5, hm', sub_self, mul_zero, add_zero] at h4
  have h6 := (expMean_iff β hl ℓ _).1 rfl
  rw [sum_expGen hβ, expGen_of_ne hβ, ← mul_div_assoc, div_left_inj₀ hβ] at h6
  refine Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left ?_ hn.le)
  linarith

end SafeAgents.Constrained

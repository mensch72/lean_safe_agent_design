import SafeAgents.Power.Axioms.DecisionRuleChain
import Trial.Steer.StrategicWeightSize

/-!
# Means of several levels that shift with them: the form (trial)

Tools for the characterisation of the soft mean as a reference
(`Trial/Rules/RefAxiomsSoftMean.lean`). They speak of real numbers only.

* `expGen β`: the function `x ↦ (e^(β x) − 1)/β`, and `x ↦ x` for `β = 0`; one formula for the
  growing, the levelling off and the straight case (`expGen_add`, `expGen_strictMono`).
* `exists_expGen`: strictly increasing functions that a shift changes by one common factor and a
  summand are multiples of `expGen β`, for one number `β`.
* **`exists_mean_form`**: a function `M` of `n ≥ 3` numbers that is continuous and strictly
  increasing, compares two points with a common entry in the same way whatever this entry is, rises
  by `d` if all entries rise by `d`, is 0 at 0 and treats the entries alike has the form
  `Σ_i g (x_i) = n g (M x)` with `g = expGen β`.

Quoted: `quasiArithRepSeq_holds`, the classical theorem on sums of functions (proved in the
repository), and `exists_shift_factor` of `Trial/Steer/StrategicWeightSize.lean`.

**Status**: proved with the standard axioms only; no `sorry`. New definition: `expGen`.
-/

namespace SafeAgents.Constrained

/-- **The function `(e^(β x) − 1)/β`**, and `x` for `β = 0`, its limit.

* `β`: the sharpness, any real number
* `x`: the number at which the function is read

The result is a real number. -/
noncomputable def expGen (β x : ℝ) : ℝ := if β = 0 then x else (Real.exp (β * x) - 1) / β

/-- `expGen 0` is the identity.

* `x`: the number

The result is `expGen 0 x = x`. -/
theorem expGen_zero (x : ℝ) : expGen 0 x = x := ite_eq_left rfl

/-- `expGen β` for `β ≠ 0`.

* `β`: the sharpness (implicit)
* `hβ`: it is not 0
* `x`: the number

The result is the formula. -/
theorem expGen_of_ne {β : ℝ} (hβ : β ≠ 0) (x : ℝ) : expGen β x = (Real.exp (β * x) - 1) / β :=
  ite_eq_right hβ

/-- `expGen β` is 0 at 0.

* `β`: the sharpness

The result is `expGen β 0 = 0`. -/
theorem expGen_at_zero (β : ℝ) : expGen β 0 = 0 := by
  by_cases hβ : β = 0
  · rw [hβ, expGen_zero]
  · rw [expGen_of_ne hβ, mul_zero, Real.exp_zero, sub_self, zero_div]

/-- **A shift** changes `expGen β` by a factor and a summand.

* `β`: the sharpness
* `x`: the number
* `d`: the shift

The result is `expGen β (x + d) = e^(β d) · expGen β x + expGen β d`. -/
theorem expGen_add (β x d : ℝ) :
    expGen β (x + d) = Real.exp (β * d) * expGen β x + expGen β d := by
  by_cases hβ : β = 0
  · rw [hβ, expGen_zero, expGen_zero, expGen_zero, zero_mul, Real.exp_zero, one_mul]
  · rw [expGen_of_ne hβ, expGen_of_ne hβ, expGen_of_ne hβ, mul_add, Real.exp_add]
    field_simp
    ring

/-- `expGen β` is strictly increasing, for every `β`.

* `β`: the sharpness

The result is that proposition. -/
theorem expGen_strictMono (β : ℝ) : StrictMono (expGen β) := by
  intro x y hxy
  rcases lt_trichotomy β 0 with hβ | hβ | hβ
  · rw [expGen_of_ne hβ.ne, expGen_of_ne hβ.ne]
    refine div_lt_div_of_neg_of_lt hβ (sub_lt_sub_right (Real.exp_lt_exp.2 ?_) 1)
    exact mul_lt_mul_of_neg_left hxy hβ
  · rwa [hβ, expGen_zero, expGen_zero]
  · rw [expGen_of_ne hβ.ne', expGen_of_ne hβ.ne']
    refine div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.2 ?_) 1) hβ
    exact mul_lt_mul_of_pos_left hxy hβ

/-- **Functions that a shift changes by one common factor and a summand**: strictly increasing
functions `h_i` with `h_i 0 = 0` and `h_i (x + d) = A(d) h_i x + h_i d` are positive multiples of
`expGen β`, for one number `β`.

* `ι`: the index set of the functions (implicit)
* `i₀`: an index
* `h`: the functions (implicit)
* `F`: the common factor `A(d)` of the shift by `d` (implicit)
* `hm`: the functions are strictly increasing
* `h0`: they are 0 at 0
* `htr`: the equation of the shift

The result is the number `β` and a factor for each function. -/
theorem exists_expGen {ι : Type*} (i₀ : ι) {h : ι → ℝ → ℝ} {F : ℝ → ℝ}
    (hm : ∀ i, StrictMono (h i)) (h0 : ∀ i, h i 0 = 0)
    (htr : ∀ d i x, h i (x + d) = F d * h i x + h i d) :
    ∃ β : ℝ, ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ x, h i x = C * expGen β x := by
  have h1 : ∀ i, 0 < h i 1 := fun i => by
    have := hm i one_pos
    rwa [h0] at this
  have hκ : ∀ i x, (F x - 1) * h i 1 = (F 1 - 1) * h i x := fun i x => by
    have e1 := htr 1 i x
    have e2 := htr x i 1
    rw [add_comm 1 x] at e2
    linarith
  by_cases hF : F 1 = 1
  · -- the factor is 1: the functions are additive
    have hF' : ∀ x, F x = 1 := fun x => by
      have e := hκ i₀ x
      rw [hF, sub_self, zero_mul] at e
      linarith [(mul_eq_zero.1 e).resolve_right (h1 i₀).ne']
    refine ⟨0, fun i => ⟨h i 1, h1 i, fun x => ?_⟩⟩
    rw [expGen_zero]
    exact (additive_strictMono_linear (h i) (hm i) fun s t => by
      rw [htr, hF', one_mul]).2 x
  · -- the factor is an exponential function
    have hmul : ∀ x y, F (x + y) = F x * F y := fun x y => by
      refine mul_right_cancel₀ (h1 i₀).ne' ?_
      have e := hκ i₀ (x + y)
      rw [htr] at e
      linear_combination e - F y * hκ i₀ x - hκ i₀ y
    have hF0 : F 0 = 1 := by
      have e := hκ i₀ 0
      rw [h0, mul_zero] at e
      linarith [(mul_eq_zero.1 e).resolve_right (h1 i₀).ne']
    have hne : ∀ x, F x ≠ 0 := fun x hx => by
      have e := hmul x (-x)
      rw [add_neg_cancel, hF0, hx, zero_mul] at e
      exact one_ne_zero e
    have hpos : ∀ x, 0 < F x := fun x => by
      have e := hmul (x / 2) (x / 2)
      rw [add_halves] at e
      rw [e]
      exact mul_self_pos.2 (hne _)
    have hlog : ∀ x y, Real.log (F (x + y)) = Real.log (F x) + Real.log (F y) := fun x y => by
      rw [hmul, Real.log_mul (hne _) (hne _)]
    have hlt : ∀ x y, x < y → 0 < (F 1 - 1) * (F y - F x) := fun x y hxy => by
      have e : (F 1 - 1) * (F y - F x) * h i₀ 1 = (F 1 - 1) ^ 2 * (h i₀ y - h i₀ x) := by
        linear_combination (F 1 - 1) * hκ i₀ y - (F 1 - 1) * hκ i₀ x
      refine (mul_pos_iff_of_pos_right (h1 i₀)).1 ?_
      have h2 : F 1 - 1 ≠ 0 := sub_ne_zero.2 hF
      rw [e]
      exact mul_pos (by positivity) (sub_pos.2 (hm i₀ hxy))
    have hexp : ∀ x, F x = Real.exp (Real.log (F 1) * x) := fun x => by
      have hl : Real.log (F x) = Real.log (F 1) * x := by
        rcases lt_or_gt_of_ne hF with hF1 | hF1
        · have hs : StrictMono fun x => -Real.log (F x) := fun x y hxy =>
            neg_lt_neg (Real.log_lt_log (hpos y) (by nlinarith [hlt x y hxy]))
          have e := (additive_strictMono_linear _ hs fun s t => by rw [hlog]; ring).2 x
          linarith
        · have hs : StrictMono fun x => Real.log (F x) := fun x y hxy =>
            Real.log_lt_log (hpos x) (by nlinarith [hlt x y hxy])
          exact (additive_strictMono_linear _ hs hlog).2 x
      rw [← hl, Real.exp_log (hpos x)]
    have hβ : Real.log (F 1) ≠ 0 := fun h => hF (by
      rw [hexp 1, h, zero_mul, Real.exp_zero])
    have hg : 0 < expGen (Real.log (F 1)) 1 := by
      have := expGen_strictMono (Real.log (F 1)) one_pos
      rwa [expGen_at_zero] at this
    refine ⟨Real.log (F 1), fun i => ⟨h i 1 / expGen (Real.log (F 1)) 1, div_pos (h1 i) hg,
      fun x => ?_⟩⟩
    have e : ∀ y, expGen (Real.log (F 1)) y = (F y - 1) / Real.log (F 1) := fun y => by
      rw [expGen_of_ne hβ, ← hexp]
    rw [div_mul_eq_mul_div, eq_div_iff hg.ne', e, e]
    rw [mul_div_assoc', mul_div_assoc']
    refine congrArg (· / Real.log (F 1)) ?_
    linear_combination -(hκ i x)

/-- **The form of a mean that shifts with its entries.**

* `n`, `hn`: the number of entries, at least 3 (`n` implicit)
* `M`: the function (implicit)
* `hc`: it is continuous
* `hm`: it is strictly increasing in each entry
* `hi`: how it compares two points with a common entry does not depend on this entry
* `hs`: if all entries rise by `d`, so does `M`
* `h0`: it is 0 at 0
* `hp`: raising one entry from 0 to 1 has the same effect whichever entry it is

The result is a number `β` with `Σ_i g (x_i) = n g (M x)` for `g = expGen β`. -/
theorem exists_mean_form {n : ℕ} (hn : 3 ≤ n) {M : (Fin n → ℝ) → ℝ} (hc : Continuous M)
    (hm : ∀ (i : Fin n) (x : Fin n → ℝ) (a b : ℝ), a < b →
      M (Function.update x i a) < M (Function.update x i b))
    (hi : ∀ (i : Fin n) (x y : Fin n → ℝ) (a b : ℝ),
      (M (Function.update x i a) < M (Function.update y i a) ↔
        M (Function.update x i b) < M (Function.update y i b)))
    (hs : ∀ (x : Fin n → ℝ) (d : ℝ), M (fun i => x i + d) = M x + d)
    (h0 : M (fun _ => 0) = 0)
    (hp : ∀ i j : Fin n, M (Function.update (fun _ => 0) i 1) =
      M (Function.update (fun _ => 0) j 1)) :
    ∃ β : ℝ, ∀ x : Fin n → ℝ,
      (Finset.univ.sum fun i => expGen β (x i)) = n * expGen β (M x) := by
  obtain ⟨f, G, hf, -, hG, hM⟩ := quasiArithRepSeq_holds n hn Set.univ Set.ordConnected_univ M
    hc.continuousOn (fun i x a b _ _ _ hab => hm i x a b hab) fun i x y a b _ _ _ _ => hi i x y a b
  have hM' : ∀ x, M x = G (Finset.univ.sum fun i => f i (x i)) := fun x => hM x fun _ => trivial
  have key : ∀ x y, M x = M y ↔ (Finset.univ.sum fun i => f i (x i)) =
      Finset.univ.sum fun i => f i (y i) := fun x y => by
    rw [hM', hM']
    exact ⟨fun h => hG.injOn ⟨x, fun _ => trivial, rfl⟩ ⟨y, fun _ => trivial, rfl⟩ h,
      fun h => by rw [h]⟩
  have hf' : ∀ i, Continuous (f i) ∧ StrictMono (f i) := fun i =>
    ⟨continuousOn_univ.1 (hf i).1, strictMonoOn_univ.1 (hf i).2⟩
  have hF : ∀ d : ℝ, ∃ F : ℝ, ∀ i x, f i (x + d) = F * (f i x - f i 0) + f i d := fun d =>
    SafeAgents.Steerability.exists_shift_factor (by omega) hf' fun x y hxy => by
      rw [← key, hs, hs, (key x y).2 hxy]
  choose F hF using hF
  have i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨β, hβ⟩ := exists_expGen i₀ (h := fun i x => f i x - f i 0) (F := F)
    (fun i x y hxy => sub_lt_sub_right ((hf' i).2 hxy) _) (fun i => sub_self _)
    (fun d i x => by
      show f i (x + d) - f i 0 = F d * (f i x - f i 0) + (f i d - f i 0)
      rw [hF]
      ring)
  choose C hC hC' using hβ
  have hg : 0 < expGen β 1 := by
    have := expGen_strictMono β one_pos
    rwa [expGen_at_zero] at this
  have hCC : ∀ i, C i = C i₀ := fun i => by
    have e := (key _ _).1 (hp i i₀)
    rw [SepData.sum_upd, SepData.sum_upd] at e
    have e1 : f i 1 - f i 0 = f i₀ 1 - f i₀ 0 := by linarith
    have e2 : f i 1 - f i 0 = C i * expGen β 1 := hC' i 1
    have e3 : f i₀ 1 - f i₀ 0 = C i₀ * expGen β 1 := hC' i₀ 1
    rw [e2, e3] at e1
    exact mul_right_cancel₀ hg.ne' e1
  refine ⟨β, fun x => ?_⟩
  have e0 : M (fun _ => M x) = M x := by
    have e := hs (fun _ => 0) (M x)
    simp only [zero_add, h0] at e
    exact e
  have e1 := (key _ _).1 e0.symm
  have e2 : ∀ y : Fin n → ℝ, (Finset.univ.sum fun i => f i (y i)) =
      C i₀ * (Finset.univ.sum fun i => expGen β (y i)) + Finset.univ.sum fun i => f i 0 :=
      fun y => by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : f i (y i) - f i 0 = C i * expGen β (y i) := hC' i (y i)
    rw [← hCC i]
    linarith
  rw [e2 x, e2 fun _ => M x] at e1
  have e3 := mul_left_cancel₀ (hC i₀).ne' (add_right_cancel e1)
  rw [e3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end SafeAgents.Constrained

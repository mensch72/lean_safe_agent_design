import SafeAgents.Power.Axioms.FirstT

/-!
# Limit statements of the levels P, T and L on sequences (plan task 3.11, parts (d) and (e))

The parts of plan task 3.11 (d) and (e) that name no formula of the EMPO paper: statements on the
sequences of values of present aggregate power along two plays of one length, and on the
profiles of individual powers of several humans. `Trial/Power/LimitPTL.lean` applies them to the
paper's `P`, `T` and `L`.

A pair of plays of one length gives a list `ps` of pairs of values of `P`, one pair per step;
where `P` adds exactly at every pair of states of the product (task 3.11 (a) at `γ_h = 1`, or
(b) after its correction, carried over to `P` by (d)), the sequence of the product is
`ps.map (x.1 + x.2)`. The defect of the third form of equation (4) with `λ = 1`,
`T(xs) = −ld ∑_u γ_r^u 2^(−η x_u)` (`−ld firstTW`), is then `limitPTLDefect γ_r η ps`.

* **The length term and the covariance term** (`limitPTL_defect_cov`): `Δ − ld ∑_u γ_r^u` is
  `−ld (E[ab] / (E[a] E[b]))`, with `a = 2^(−η p_u)`, `b = 2^(−η q_u)` and `E` the mean with the
  weights `γ_r^u` (`limitPTLMean`); `ld ∑_u γ_r^u` (`limitPTLLen`) depends on the length only.
* **`O(η²)` as `η → 0`** (`limitPTL_defect_sq`, `limitPTL_defect_isBigO_eta`): for values of `P`
  in `[0, M]`, `|Δ − ld ∑_u γ_r^u| ≤ 2 M² ln 2 · (2^M)⁴ · η²` for `|η| ≤ 1`, uniformly in
  `γ_r ≥ 0` and in the plays.
* **`O(γ_r)` as `γ_r → 0`** (`limitPTL_defect_gamma`, `limitPTL_defect_isBigO_gamma`): the
  uncorrected defect `Δ` is at most `K γ_r` for `γ_r ∈ [0, 1]`.
* **The limit to the normalised first form** (`limitPTL_tendsto_mean`): as `η → 0`,
  `(T(xs) + ld ∑_u γ_r^u) / η` tends to `∑_u γ_r^u x_u / ∑_u γ_r^u`.
* **The level L** (`limitPTL_L_inherits`): under independent composition of the laws of the
  trajectories, `L = −ld E 2^(−ρ T)` adds where `T` adds and inherits the defect `c` of `T` as
  `ρ c`, which rescaled by `1/ρ` stays `c` as `ρ → 0`.
* **Several humans** (`limitPTL_logSum_superadd`): `−ld ∑_h 2^(−ξ(x_h + y_h))` exceeds
  `−ld ∑_h 2^(−ξ x_h) − ld ∑_h 2^(−ξ y_h)` strictly when two or more humans are counted.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set Filter Topology Asymptotics

/-! ### Weighted sums over a list -/

section Sums

variable {α : Type}

/-- the discounted sum is additive in the function summed.

* `α`: the type of the entries (implicit)
* `γ`: the discount factor
* `ps`: the list
* `f`, `g`: the two functions

The result is `∑_u γ^u (f + g)(p_u) = ∑_u γ^u f(p_u) + ∑_u γ^u g(p_u)`. -/
theorem limitPTL_discSum_add (γ : ℝ) (ps : List α) (f g : α → ℝ) :
    discSum γ (ps.map fun x => f x + g x) = discSum γ (ps.map f) + discSum γ (ps.map g) := by
  induction ps with
  | nil => simp [discSum_nil]
  | cons x xs ih => simp only [List.map_cons, discSum_cons, ih]; ring

/-- the discounted sum of a difference is the difference of the sums.

* `α`: the type of the entries (implicit)
* `γ`: the discount factor
* `ps`: the list
* `f`, `g`: the two functions

The result is `∑_u γ^u (f − g)(p_u) = ∑_u γ^u f(p_u) − ∑_u γ^u g(p_u)`. -/
theorem limitPTL_discSum_sub (γ : ℝ) (ps : List α) (f g : α → ℝ) :
    discSum γ (ps.map fun x => f x - g x) = discSum γ (ps.map f) - discSum γ (ps.map g) := by
  induction ps with
  | nil => simp [discSum_nil]
  | cons x xs ih => simp only [List.map_cons, discSum_cons, ih]; ring

/-- the discounted sum of a constant multiple.

* `α`: the type of the entries (implicit)
* `γ`: the discount factor
* `ps`: the list
* `c`: the constant
* `f`: the function

The result is `∑_u γ^u c f(p_u) = c ∑_u γ^u f(p_u)`. -/
theorem limitPTL_discSum_mul (γ : ℝ) (ps : List α) (c : ℝ) (f : α → ℝ) :
    discSum γ (ps.map fun x => c * f x) = c * discSum γ (ps.map f) := by
  induction ps with
  | nil => simp [discSum_nil]
  | cons x xs ih => simp only [List.map_cons, discSum_cons, ih]; ring

/-- with `γ ≥ 0`, the discounted sum is monotone in the function summed.

* `α`: the type of the entries (implicit)
* `γ`: the discount factor (implicit)
* `hγ`: `0 ≤ γ`
* `ps`: the list (implicit)
* `f`, `g`: the two functions (implicit)
* `h`: `f ≤ g` on the entries of `ps`

The result is `∑_u γ^u f(p_u) ≤ ∑_u γ^u g(p_u)`. -/
theorem limitPTL_discSum_mono {γ : ℝ} (hγ : 0 ≤ γ) {ps : List α} {f g : α → ℝ}
    (h : ∀ x ∈ ps, f x ≤ g x) : discSum γ (ps.map f) ≤ discSum γ (ps.map g) := by
  induction ps with
  | nil => simp [discSum_nil]
  | cons x xs ih =>
    simp only [List.map_cons, discSum_cons]
    have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h2 := h x (List.mem_cons_self ..)
    nlinarith

/-- **the weights of a nonempty list sum to a positive number**: `∑_u γ^u > 0` for `γ ≥ 0`.

* `α`: the type of the entries (implicit)
* `γ`: the discount factor (implicit)
* `hγ`: `0 ≤ γ`
* `ps`: the list (implicit)
* `hne`: `ps` is not empty

The result is `0 < ∑_u γ^u · 1` over the entries of `ps`. -/
theorem limitPTL_weight_pos {γ : ℝ} (hγ : 0 ≤ γ) {ps : List α} (hne : ps ≠ []) :
    0 < discSum γ (ps.map fun _ => (1 : ℝ)) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.map_cons, discSum_cons]
  have := discSum_nonneg hγ (xs := xs.map fun _ => (1 : ℝ)) (by simp)
  nlinarith

/-- **bounds of the function bound the discounted sum**: with `γ ≥ 0`, if `l ≤ f ≤ r` on the
entries, the sum lies between `l` and `r` times the sum of the weights.

* `α`: the type of the entries (implicit)
* `γ`: the discount factor (implicit)
* `hγ`: `0 ≤ γ`
* `ps`: the list (implicit)
* `f`: the function (implicit)
* `l`, `r`: the bounds (implicit)
* `h`: `l ≤ f ≤ r` on the entries of `ps`

The result is `l W ≤ ∑_u γ^u f(p_u) ≤ r W`, `W = ∑_u γ^u` over the entries of `ps`. -/
theorem limitPTL_discSum_bounds {γ : ℝ} (hγ : 0 ≤ γ) {ps : List α} {f : α → ℝ} {l r : ℝ}
    (h : ∀ x ∈ ps, l ≤ f x ∧ f x ≤ r) :
    l * discSum γ (ps.map fun _ => (1 : ℝ)) ≤ discSum γ (ps.map f) ∧
      discSum γ (ps.map f) ≤ r * discSum γ (ps.map fun _ => (1 : ℝ)) := by
  have e : ∀ c : ℝ, discSum γ (ps.map fun _ => c) = c * discSum γ (ps.map fun _ => (1 : ℝ)) :=
    fun c => by rw [← limitPTL_discSum_mul, mul_one]
  rw [← e, ← e]
  exact ⟨limitPTL_discSum_mono hγ fun x hx => (h x hx).1,
    limitPTL_discSum_mono hγ fun x hx => (h x hx).2⟩

/-- with `γ ∈ [0, 1]` and entries `≥ 0`, the discounted sum is at most the plain sum.

* `γ`: the discount factor (implicit)
* `hγ0`, `hγ1`: `0 ≤ γ ≤ 1`
* `xs`: the list (implicit)
* `hxs`: its entries are `≥ 0`

The result is `∑_u γ^u x_u ≤ ∑_u x_u`. -/
theorem limitPTL_discSum_le_sum {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {xs : List ℝ}
    (hxs : ∀ x ∈ xs, 0 ≤ x) : discSum γ xs ≤ xs.sum := by
  induction xs with
  | nil => simp [discSum_nil]
  | cons x xs ih =>
    rw [discSum_cons, List.sum_cons]
    have h1 := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    have h2 := discSum_nonneg hγ0 fun y hy => hxs y (List.mem_cons_of_mem _ hy)
    nlinarith

end Sums

/-! ### The defect of the third form under exact addition of `P` -/

/-- **the defect of the third form of equation (4) under exact addition of `P`** (plan task 3.11
(e)): for the pairs `ps` of values of `P` along two plays of one length, the product's sequence
being the sums, `Δ = T(p + q) − T(p) − T(q)` with the third form `T(xs) = −ld W(xs)`,
`W(xs) = ∑_u γ^u 2^(−η x_u)` (`firstTW`, `λ = 1`).

* `γ`: the discount factor `γ_r`
* `η`: the weight `η` of `P` in the exponent
* `ps`: the pairs `(p_u, q_u)` of values of `P` at the step `u` of the two plays

The result is the real number `Δ`. -/
noncomputable def limitPTLDefect (γ η : ℝ) (ps : List (ℝ × ℝ)) : ℝ :=
  -Real.logb 2 (firstTW γ η (ps.map fun x => x.1 + x.2)) +
    Real.logb 2 (firstTW γ η (ps.map Prod.fst)) + Real.logb 2 (firstTW γ η (ps.map Prod.snd))

/-- **the length term** `ld ∑_{u < n} γ^u`: the defect of the third form at sequences of `n`
zeros, which depends on the length only.

* `γ`: the discount factor `γ_r`
* `n`: the length of the plays (the number of states)

The result is `ld ∑_{u < n} γ^u`. -/
noncomputable def limitPTLLen (γ : ℝ) (n : ℕ) : ℝ :=
  Real.logb 2 (discSum γ (List.replicate n 1))

/-- **the mean with the weights `γ^u`**: `E[f] = ∑_u γ^u f(p_u) / ∑_u γ^u`.

* `γ`: the discount factor
* `ps`: the pairs of values
* `f`: the function of a pair

The result is that weighted mean. -/
noncomputable def limitPTLMean (γ : ℝ) (ps : List (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ :=
  discSum γ (ps.map f) / discSum γ (ps.map fun _ => (1 : ℝ))

section Defect

variable {γ η : ℝ} {ps : List (ℝ × ℝ)}

/-- `W` of a mapped list, as a discounted sum of the composite.

* `γ`, `η`: the parameters
* `ps`: the pairs
* `g`: the function that gives the values

The result is `W(ps.map g) = ∑_u γ^u 2^(−η g(p_u))`. -/
theorem limitPTL_firstTW_map (γ η : ℝ) (ps : List (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) :
    firstTW γ η (ps.map g) = discSum γ (ps.map fun x => (2 : ℝ) ^ (-(η * g x))) := by
  rw [firstTW, List.map_map]
  rfl

/-- `W` of the sums is the discounted sum of the products `a b`, `a = 2^(−η p)`, `b = 2^(−η q)`.

* `γ`, `η`: the parameters
* `ps`: the pairs

The result is `W(ps.map (x.1 + x.2)) = ∑_u γ^u 2^(−η p_u) 2^(−η q_u)`. -/
theorem limitPTL_firstTW_sum (γ η : ℝ) (ps : List (ℝ × ℝ)) :
    firstTW γ η (ps.map fun x => x.1 + x.2) =
      discSum γ (ps.map fun x => (2 : ℝ) ^ (-(η * x.1)) * (2 : ℝ) ^ (-(η * x.2))) := by
  rw [limitPTL_firstTW_map]
  congr 2
  funext x
  rw [← Real.rpow_add two_pos]
  ring_nf

/-- the length term is `ld` of the sum of the weights over the pairs.

* `γ`: the discount factor
* `ps`: the pairs

The result is `limitPTLLen γ ps.length = ld ∑_u γ^u` over the entries of `ps`. -/
theorem limitPTL_len_eq (γ : ℝ) (ps : List (ℝ × ℝ)) :
    limitPTLLen γ ps.length = Real.logb 2 (discSum γ (ps.map fun _ => (1 : ℝ))) := by
  rw [limitPTLLen, List.map_const']

/-- the discounted sum of positive values over a nonempty list is positive (`γ ≥ 0`).

* `γ`: the discount factor (implicit)
* `ps`: the pairs (implicit)
* `hγ`: `0 ≤ γ`
* `hne`: `ps` is not empty
* `f`: the function (implicit)
* `hf`: `f > 0` everywhere

The result is `0 < ∑_u γ^u f(p_u)`. -/
theorem limitPTL_discSum_pos (hγ : 0 ≤ γ) (hne : ps ≠ []) {f : ℝ × ℝ → ℝ}
    (hf : ∀ x, 0 < f x) : 0 < discSum γ (ps.map f) := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [List.map_cons, discSum_cons]
  have h1 : 0 ≤ discSum γ (xs.map f) := discSum_nonneg hγ fun w hw => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hw
    exact (hf y).le
  have h2 := hf x
  nlinarith

/-- **the defect is the length term plus the covariance term** (plan task 3.11 (e)): for
`γ ≥ 0` and a nonempty list of pairs, `Δ − ld ∑_u γ^u = −ld (E[ab] / (E[a] E[b]))`, with
`a = 2^(−η p_u)`, `b = 2^(−η q_u)` and `E` the mean with the weights `γ^u` (`limitPTLMean`). The
ratio is `1 + Cov(a, b) / (E[a] E[b])`, so the term vanishes where `a` or `b` is constant along
the plays.

* `γ`: the discount factor (implicit)
* `η`: the weight of `P` (implicit)
* `ps`: the pairs of values of `P` (implicit)
* `hγ`: `0 ≤ γ`
* `hne`: `ps` is not empty

The result is that equation. -/
theorem limitPTL_defect_cov (hγ : 0 ≤ γ) (hne : ps ≠ []) :
    limitPTLDefect γ η ps - limitPTLLen γ ps.length =
      -Real.logb 2 (limitPTLMean γ ps (fun x => (2 : ℝ) ^ (-(η * x.1)) * (2 : ℝ) ^ (-(η * x.2)))
        / (limitPTLMean γ ps (fun x => (2 : ℝ) ^ (-(η * x.1))) *
          limitPTLMean γ ps (fun x => (2 : ℝ) ^ (-(η * x.2))))) := by
  have hp : ∀ y : ℝ, 0 < (2 : ℝ) ^ y := fun y => Real.rpow_pos_of_pos two_pos y
  have hW := limitPTL_weight_pos hγ hne
  have hA := limitPTL_discSum_pos hγ hne (f := fun x => (2 : ℝ) ^ (-(η * x.1))) fun _ => hp _
  have hB := limitPTL_discSum_pos hγ hne (f := fun x => (2 : ℝ) ^ (-(η * x.2))) fun _ => hp _
  have hZ := limitPTL_discSum_pos hγ hne
    (f := fun x => (2 : ℝ) ^ (-(η * x.1)) * (2 : ℝ) ^ (-(η * x.2))) fun _ => mul_pos (hp _) (hp _)
  rw [limitPTLDefect, limitPTL_len_eq, limitPTL_firstTW_sum, limitPTL_firstTW_map,
    limitPTL_firstTW_map]
  simp only [limitPTLMean]
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_div hZ.ne' hW.ne', Real.logb_div hA.ne' hW.ne', Real.logb_div hB.ne' hW.ne']
  ring

/-- `|log x − log y| ≤ |x − y| / L` for `x, y ≥ L > 0`.

* `x`, `y`, `L`: the reals (implicit)
* `hL`: `0 < L`
* `hx`, `hy`: `L ≤ x`, `L ≤ y`

The result is that bound. -/
private theorem limitPTL_abs_log_sub_le {x y L : ℝ} (hL : 0 < L) (hx : L ≤ x) (hy : L ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / L := by
  have hx0 : 0 < x := hL.trans_le hx
  have hy0 : 0 < y := hL.trans_le hy
  have h1 : Real.log x - Real.log y ≤ (x - y) / y := by
    rw [← Real.log_div hx0.ne' hy0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rwa [div_sub_one hy0.ne'] at this
  have h2 : Real.log y - Real.log x ≤ (y - x) / x := by
    rw [← Real.log_div hy0.ne' hx0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rwa [div_sub_one hx0.ne'] at this
  have h3 : (x - y) / y ≤ |x - y| / L := by
    rcases le_or_gt 0 (x - y) with h | h
    · rw [abs_of_nonneg h]
      exact div_le_div_of_nonneg_left h hL hy
    · exact (div_neg_of_neg_of_pos h hy0).le.trans (div_nonneg (abs_nonneg _) hL.le)
  have h4 : (y - x) / x ≤ |x - y| / L := by
    rcases le_or_gt 0 (y - x) with h | h
    · rw [abs_sub_comm, abs_of_nonneg h]
      exact div_le_div_of_nonneg_left h hL hx
    · exact (div_neg_of_neg_of_pos h hx0).le.trans (div_nonneg (abs_nonneg _) hL.le)
  rw [abs_le]
  constructor <;> linarith

/-- `2^t − 1 ≤ t ln 2 · 2^t` (from `e^(−u) ≥ 1 − u`).

* `t`: the exponent

The result is that bound. -/
private theorem limitPTL_two_rpow_sub_one (t : ℝ) :
    (2 : ℝ) ^ t - 1 ≤ t * Real.log 2 * (2 : ℝ) ^ t := by
  rw [Real.rpow_def_of_pos two_pos]
  have h := Real.add_one_le_exp (-(Real.log 2 * t))
  have he : Real.exp (Real.log 2 * t) * Real.exp (-(Real.log 2 * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpos := Real.exp_pos (Real.log 2 * t)
  nlinarith

/-- with `γ ≥ 0`, a lower bound of the function bounds the discounted sum from below.

* `α`: the type of the entries (implicit)
* `γ`: the discount factor (implicit)
* `hγ`: `0 ≤ γ`
* `ps`: the list (implicit)
* `f`: the function (implicit)
* `l`: the bound (implicit)
* `h`: `l ≤ f` on the entries of `ps`

The result is `l W ≤ ∑_u γ^u f(p_u)`, `W = ∑_u γ^u` over the entries of `ps`. -/
private theorem limitPTL_discSum_ge {α : Type} {γ : ℝ} (hγ : 0 ≤ γ) {ps : List α}
    {f : α → ℝ} {l : ℝ} (h : ∀ x ∈ ps, l ≤ f x) :
    l * discSum γ (ps.map fun _ => (1 : ℝ)) ≤ discSum γ (ps.map f) := by
  rw [← limitPTL_discSum_mul, mul_one]
  exact limitPTL_discSum_mono hγ h

/-- the estimate of the corrected defect from the sums: with `X = A − W`, `Y = B − W`,
`V = Z − A − B + W` of sizes at most `δ W`, `δ W`, `δ² W`, and `A, B ≥ m W`, `Z ≥ m² W`,
`|log(A B) − log(W Z)| ≤ 2 δ² / m²`, since `A B − W Z = X Y − W V`.

* `W`, `A`, `B`, `Z`, `δ`, `m`: the reals (implicit)
* `hW`: `0 < W`
* `hm`: `0 < m`
* `hδ`: `0 ≤ δ`
* `bα`, `bβ`, `bαβ`: the bounds of `X`, `Y`, `V`
* `lA`, `lB`, `lZ`: the lower bounds of `A`, `B`, `Z`

The result is that estimate. -/
private theorem limitPTL_core {W A B Z δ m : ℝ} (hW : 0 < W) (hm : 0 < m) (hδ : 0 ≤ δ)
    (bα : |A - W| ≤ δ * W) (bβ : |B - W| ≤ δ * W) (bαβ : |Z - A - B + W| ≤ δ ^ 2 * W)
    (lA : m * W ≤ A) (lB : m * W ≤ B) (lZ : m ^ 2 * W ≤ Z) :
    |Real.log (A * B) - Real.log (W * Z)| ≤ 2 * δ ^ 2 / m ^ 2 := by
  have hL : 0 < m ^ 2 * W ^ 2 := by positivity
  have h1 : 0 ≤ m * W := by positivity
  have hAB : m ^ 2 * W ^ 2 ≤ A * B := by
    calc m ^ 2 * W ^ 2 = (m * W) * (m * W) := by ring
      _ ≤ A * B := mul_le_mul lA lB h1 (h1.trans lA)
  have hWZ : m ^ 2 * W ^ 2 ≤ W * Z := by
    calc m ^ 2 * W ^ 2 = W * (m ^ 2 * W) := by ring
      _ ≤ W * Z := mul_le_mul_of_nonneg_left lZ hW.le
  have hXY : |(A - W) * (B - W)| ≤ δ ^ 2 * W ^ 2 := by
    rw [abs_mul]
    calc |A - W| * |B - W| ≤ (δ * W) * (δ * W) :=
          mul_le_mul bα bβ (abs_nonneg _) (by positivity)
      _ = δ ^ 2 * W ^ 2 := by ring
  have hWV : |W * (Z - A - B + W)| ≤ δ ^ 2 * W ^ 2 := by
    rw [abs_mul, abs_of_pos hW]
    calc W * |Z - A - B + W| ≤ W * (δ ^ 2 * W) := mul_le_mul_of_nonneg_left bαβ hW.le
      _ = δ ^ 2 * W ^ 2 := by ring
  have hcov : |A * B - W * Z| ≤ 2 * δ ^ 2 * W ^ 2 := by
    have e : A * B - W * Z = (A - W) * (B - W) - W * (Z - A - B + W) := by ring
    rw [e, abs_le]
    obtain ⟨p1, p2⟩ := abs_le.1 hXY
    obtain ⟨q1, q2⟩ := abs_le.1 hWV
    constructor <;> linarith
  calc |Real.log (A * B) - Real.log (W * Z)|
      ≤ |A * B - W * Z| / (m ^ 2 * W ^ 2) := limitPTL_abs_log_sub_le hL hAB hWZ
    _ ≤ 2 * δ ^ 2 * W ^ 2 / (m ^ 2 * W ^ 2) := div_le_div_of_nonneg_right hcov hL.le
    _ = 2 * δ ^ 2 / m ^ 2 := by field_simp

/-- the estimate of the corrected defect from bounds of the function `a` on the entries: if
`a ≥ m > 0` and `|a − 1| ≤ δ` at the values of both plays, the discounted sums
`A = ∑ γ^u a(p_u)`, `B = ∑ γ^u a(q_u)`, `Z = ∑ γ^u a(p_u) a(q_u)`, `W = ∑ γ^u` satisfy
`|log(A B) − log(W Z)| ≤ 2 δ² / m²` (`limitPTL_core`).

* `γ`: the discount factor (implicit)
* `hγ`: `0 ≤ γ`
* `ps`: the pairs (implicit)
* `hne`: `ps` is not empty
* `a`: the function (implicit)
* `m`, `δ`: the bounds (implicit)
* `hm`: `0 < m`
* `hδ`: `0 ≤ δ`
* `hb`: the bounds at the entries

The result is that estimate. -/
private theorem limitPTL_sq_sums {γ : ℝ} (hγ : 0 ≤ γ) {ps : List (ℝ × ℝ)} (hne : ps ≠ [])
    {a : ℝ → ℝ} {m δ : ℝ} (hm : 0 < m) (hδ : 0 ≤ δ)
    (hb : ∀ x ∈ ps, m ≤ a x.1 ∧ m ≤ a x.2 ∧ |a x.1 - 1| ≤ δ ∧ |a x.2 - 1| ≤ δ) :
    |Real.log (discSum γ (ps.map fun x => a x.1) * discSum γ (ps.map fun x => a x.2)) -
      Real.log (discSum γ (ps.map fun _ => (1 : ℝ)) *
        discSum γ (ps.map fun x => a x.1 * a x.2))| ≤ 2 * δ ^ 2 / m ^ 2 := by
  have hW := limitPTL_weight_pos hγ hne
  have eα : discSum γ (ps.map fun x => a x.1 - 1) =
      discSum γ (ps.map fun x => a x.1) - discSum γ (ps.map fun _ => (1 : ℝ)) :=
    limitPTL_discSum_sub γ ps _ _
  have eβ : discSum γ (ps.map fun x => a x.2 - 1) =
      discSum γ (ps.map fun x => a x.2) - discSum γ (ps.map fun _ => (1 : ℝ)) :=
    limitPTL_discSum_sub γ ps _ _
  have eαβ : discSum γ (ps.map fun x => (a x.1 - 1) * (a x.2 - 1)) =
      discSum γ (ps.map fun x => a x.1 * a x.2) - discSum γ (ps.map fun x => a x.1) -
        discSum γ (ps.map fun x => a x.2) + discSum γ (ps.map fun _ => (1 : ℝ)) := by
    have e : (fun x : ℝ × ℝ => (a x.1 - 1) * (a x.2 - 1)) =
        fun x => (a x.1 * a x.2 + 1) - (a x.1 + a x.2) := by
      funext x; ring
    rw [e, limitPTL_discSum_sub, limitPTL_discSum_add, limitPTL_discSum_add]
    ring
  have bα := limitPTL_discSum_bounds hγ (ps := ps) (f := fun x => a x.1 - 1) (l := -δ) (r := δ)
    fun x hx => abs_le.1 (hb x hx).2.2.1
  have bβ := limitPTL_discSum_bounds hγ (ps := ps) (f := fun x => a x.2 - 1) (l := -δ) (r := δ)
    fun x hx => abs_le.1 (hb x hx).2.2.2
  have bαβ := limitPTL_discSum_bounds hγ (ps := ps) (f := fun x => (a x.1 - 1) * (a x.2 - 1))
    (l := -δ ^ 2) (r := δ ^ 2) fun x hx => abs_le.1 (by
      rw [abs_mul, sq]
      exact mul_le_mul (hb x hx).2.2.1 (hb x hx).2.2.2 (abs_nonneg _) hδ)
  rw [eα] at bα
  rw [eβ] at bβ
  rw [eαβ] at bαβ
  refine limitPTL_core hW hm hδ (abs_le.2 ⟨by linarith [bα.1], bα.2⟩)
    (abs_le.2 ⟨by linarith [bβ.1], bβ.2⟩) (abs_le.2 ⟨by linarith [bαβ.1], bαβ.2⟩)
    (limitPTL_discSum_ge hγ fun x hx => (hb x hx).1)
    (limitPTL_discSum_ge hγ fun x hx => (hb x hx).2.1)
    (limitPTL_discSum_ge hγ fun x hx => ?_)
  rw [sq]
  exact mul_le_mul (hb x hx).1 (hb x hx).2.1 hm.le (hm.le.trans (hb x hx).1)

/-- the bounds of `2^(−η y)` for `y ∈ [0, M]`: it lies in `[2^(−t), 2^t]`, `t = |η| M`, and
within `2^t − 1` of 1.

* `η`, `M`, `y`: the reals (implicit)
* `hy`: `y ∈ [0, M]`

The result is the three bounds. -/
private theorem limitPTL_rpow_bounds {η M y : ℝ} (hy : y ∈ Icc (0 : ℝ) M) :
    (2 : ℝ) ^ (-(|η| * M)) ≤ (2 : ℝ) ^ (-(η * y)) ∧
      (2 : ℝ) ^ (-(η * y)) ≤ (2 : ℝ) ^ (|η| * M) ∧
      |(2 : ℝ) ^ (-(η * y)) - 1| ≤ (2 : ℝ) ^ (|η| * M) - 1 := by
  have hyt : |η * y| ≤ |η| * M := by
    rw [abs_mul, abs_of_nonneg hy.1]
    exact mul_le_mul_of_nonneg_left hy.2 (abs_nonneg _)
  obtain ⟨h1, h2⟩ := abs_le.1 hyt
  have l1 : (2 : ℝ) ^ (-(|η| * M)) ≤ (2 : ℝ) ^ (-(η * y)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have l2 : (2 : ℝ) ^ (-(η * y)) ≤ (2 : ℝ) ^ (|η| * M) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have hinv : (2 : ℝ) ^ (-(|η| * M)) * (2 : ℝ) ^ (|η| * M) = 1 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  have hu0 : 0 < (2 : ℝ) ^ (|η| * M) := Real.rpow_pos_of_pos two_pos _
  refine ⟨l1, l2, abs_le.2 ⟨?_, by linarith⟩⟩
  nlinarith [sq_nonneg ((2 : ℝ) ^ (|η| * M) - 1)]

/-- **the corrected defect is `O(η²)`, uniformly** (plan task 3.11 (e)): for values of `P` in
`[0, M]` along two plays of one length, `γ ≥ 0` and `|η| ≤ 1`,
`|Δ − ld ∑_u γ^u| ≤ 2 M² ln 2 · (2^M)⁴ · η²`. With `a = 2^(−η p)`, `b = 2^(−η q)`, the
deviations `a − 1`, `b − 1` lie within `δ = 2^(|η| M) − 1 ≤ |η| M ln 2 · 2^M`, the covariance
`W ∑ γ^u ab − ∑ γ^u a ∑ γ^u b` is at most `2 δ² W²` in size, and the sums are at least
`2^(−2|η| M) W²`.

* `γ`: the discount factor (implicit)
* `η`: the weight of `P` (implicit)
* `ps`: the pairs of values of `P` (implicit)
* `M`: the bound of the values (implicit)
* `hM`: `0 ≤ M`
* `hγ`: `0 ≤ γ`
* `hne`: `ps` is not empty
* `hps`: every value lies in `[0, M]`
* `hη`: `|η| ≤ 1`

The result is that bound. -/
theorem limitPTL_defect_sq {M : ℝ} (hM : 0 ≤ M) (hγ : 0 ≤ γ) (hne : ps ≠ [])
    (hps : ∀ x ∈ ps, x.1 ∈ Icc 0 M ∧ x.2 ∈ Icc 0 M) (hη : |η| ≤ 1) :
    |limitPTLDefect γ η ps - limitPTLLen γ ps.length| ≤
      2 * M ^ 2 * Real.log 2 * ((2 : ℝ) ^ M) ^ 4 * η ^ 2 := by
  have ht0 : 0 ≤ |η| * M := mul_nonneg (abs_nonneg _) hM
  have htM : |η| * M ≤ M := by nlinarith [abs_nonneg η]
  have hu1 : 1 ≤ (2 : ℝ) ^ (|η| * M) := Real.one_le_rpow one_le_two ht0
  have huM : (2 : ℝ) ^ (|η| * M) ≤ (2 : ℝ) ^ M :=
    Real.rpow_le_rpow_of_exponent_le one_le_two htM
  have hinv : (2 : ℝ) ^ (-(|η| * M)) * (2 : ℝ) ^ (|η| * M) = 1 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  have hm0 : 0 < (2 : ℝ) ^ (-(|η| * M)) := Real.rpow_pos_of_pos two_pos _
  have hcore := limitPTL_sq_sums hγ hne (a := fun y => (2 : ℝ) ^ (-(η * y))) hm0
    (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ (|η| * M) - 1) fun x hx =>
      ⟨(limitPTL_rpow_bounds (hps x hx).1).1, (limitPTL_rpow_bounds (hps x hx).2).1,
        (limitPTL_rpow_bounds (hps x hx).1).2.2, (limitPTL_rpow_bounds (hps x hx).2).2.2⟩
  have hW := limitPTL_weight_pos hγ hne
  have hp : ∀ y : ℝ, 0 < (2 : ℝ) ^ y := fun y => Real.rpow_pos_of_pos two_pos y
  have hA := limitPTL_discSum_pos hγ hne (f := fun x => (2 : ℝ) ^ (-(η * x.1))) fun _ => hp _
  have hB := limitPTL_discSum_pos hγ hne (f := fun x => (2 : ℝ) ^ (-(η * x.2))) fun _ => hp _
  have hZ := limitPTL_discSum_pos hγ hne
    (f := fun x => (2 : ℝ) ^ (-(η * x.1)) * (2 : ℝ) ^ (-(η * x.2))) fun _ => mul_pos (hp _) (hp _)
  have hD : limitPTLDefect γ η ps - limitPTLLen γ ps.length =
      (Real.log (discSum γ (ps.map fun x => (2 : ℝ) ^ (-(η * x.1))) *
          discSum γ (ps.map fun x => (2 : ℝ) ^ (-(η * x.2)))) -
        Real.log (discSum γ (ps.map fun _ => (1 : ℝ)) *
          discSum γ (ps.map fun x => (2 : ℝ) ^ (-(η * x.1)) * (2 : ℝ) ^ (-(η * x.2))))) /
        Real.log 2 := by
    rw [limitPTLDefect, limitPTL_len_eq, limitPTL_firstTW_sum, limitPTL_firstTW_map,
      limitPTL_firstTW_map, Real.log_mul hA.ne' hB.ne', Real.log_mul hW.ne' hZ.ne']
    simp only [Real.logb]
    ring
  have hl2 := Real.log_pos one_lt_two
  rw [hD, abs_div, abs_of_pos hl2, div_le_iff₀ hl2]
  refine hcore.trans ?_
  -- the final estimate
  have hδt := limitPTL_two_rpow_sub_one (|η| * M)
  have h2M : 0 ≤ (2 : ℝ) ^ M := (hp M).le
  have hδ' : (2 : ℝ) ^ (|η| * M) - 1 ≤ |η| * M * Real.log 2 * (2 : ℝ) ^ M :=
    hδt.trans (mul_le_mul_of_nonneg_left huM (mul_nonneg ht0 hl2.le))
  have hδsq : ((2 : ℝ) ^ (|η| * M) - 1) ^ 2 ≤
      η ^ 2 * M ^ 2 * Real.log 2 ^ 2 * ((2 : ℝ) ^ M) ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) hδ' 2
    rw [← sq_abs η]
    calc ((2 : ℝ) ^ (|η| * M) - 1) ^ 2 ≤ (|η| * M * Real.log 2 * (2 : ℝ) ^ M) ^ 2 := this
      _ = |η| ^ 2 * M ^ 2 * Real.log 2 ^ 2 * ((2 : ℝ) ^ M) ^ 2 := by ring
  have hm2 : 1 / ((2 : ℝ) ^ (-(|η| * M))) ^ 2 = ((2 : ℝ) ^ (|η| * M)) ^ 2 := by
    rw [div_eq_iff (by positivity), ← mul_pow, mul_comm, hinv, one_pow]
  have hu2 : ((2 : ℝ) ^ (|η| * M)) ^ 2 ≤ ((2 : ℝ) ^ M) ^ 2 := pow_le_pow_left₀ (by linarith) huM 2
  calc 2 * ((2 : ℝ) ^ (|η| * M) - 1) ^ 2 / ((2 : ℝ) ^ (-(|η| * M))) ^ 2
      = 2 * ((2 : ℝ) ^ (|η| * M) - 1) ^ 2 * (1 / ((2 : ℝ) ^ (-(|η| * M))) ^ 2) := by ring
    _ = 2 * ((2 : ℝ) ^ (|η| * M) - 1) ^ 2 * ((2 : ℝ) ^ (|η| * M)) ^ 2 := by rw [hm2]
    _ ≤ 2 * (η ^ 2 * M ^ 2 * Real.log 2 ^ 2 * ((2 : ℝ) ^ M) ^ 2) * ((2 : ℝ) ^ M) ^ 2 := by
        gcongr
    _ = 2 * M ^ 2 * Real.log 2 * ((2 : ℝ) ^ M) ^ 4 * η ^ 2 * Real.log 2 := by ring

/-- **the corrected defect is `O(η²)` as `η → 0`** (plan task 3.11 (e)), for values of `P` in
`[0, M]` (`limitPTL_defect_sq`).

* `γ`: the discount factor (implicit)
* `ps`: the pairs of values of `P` (implicit)
* `M`: the bound of the values (implicit)
* `hM`: `0 ≤ M`
* `hγ`: `0 ≤ γ`
* `hne`: `ps` is not empty
* `hps`: every value lies in `[0, M]`

The result is `(η ↦ Δ − ld ∑_u γ^u) =O[𝓝 0] (η ↦ η²)`. -/
theorem limitPTL_defect_isBigO_eta {M : ℝ} (hM : 0 ≤ M) (hγ : 0 ≤ γ) (hne : ps ≠ [])
    (hps : ∀ x ∈ ps, x.1 ∈ Icc 0 M ∧ x.2 ∈ Icc 0 M) :
    (fun η => limitPTLDefect γ η ps - limitPTLLen γ ps.length) =O[𝓝 0] fun η => η ^ 2 := by
  refine IsBigO.of_bound (2 * M ^ 2 * Real.log 2 * ((2 : ℝ) ^ M) ^ 4) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with η hη
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hη
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg η)]
  exact limitPTL_defect_sq hM hγ hne hps hη.le

/-- `0 ≤ log(∑_u γ^u y_u) − log y₀ ≤ γ ∑_{u ≥ 1} y_u / y₀` for `γ ∈ [0, 1]`, `y₀ > 0` and the
later entries `≥ 0`.

* `γ`: the discount factor (implicit)
* `hγ0`, `hγ1`: `0 ≤ γ ≤ 1`
* `y`: the first entry (implicit)
* `hy`: `0 < y`
* `ys`: the later entries (implicit)
* `hys`: they are `≥ 0`

The result is that pair of bounds. -/
private theorem limitPTL_log_cons (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {y : ℝ} (hy : 0 < y)
    {ys : List ℝ} (hys : ∀ z ∈ ys, 0 ≤ z) :
    0 ≤ Real.log (discSum γ (y :: ys)) - Real.log y ∧
      Real.log (discSum γ (y :: ys)) - Real.log y ≤ γ * (ys.sum / y) := by
  have hD0 := discSum_nonneg hγ0 hys
  have hD1 := limitPTL_discSum_le_sum hγ0 hγ1 hys
  rw [discSum_cons]
  have hpos : 0 < y + γ * discSum γ ys := by nlinarith
  rw [← Real.log_div hpos.ne' hy.ne']
  have hq : (y + γ * discSum γ ys) / y = 1 + γ * discSum γ ys / y := by
    field_simp
  constructor
  · exact Real.log_nonneg (by rw [hq]; have := div_nonneg (mul_nonneg hγ0 hD0) hy.le; linarith)
  · refine (Real.log_le_sub_one_of_pos (div_pos hpos hy)).trans ?_
    rw [hq, add_sub_cancel_left, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hD1 hy.le) hγ0

/-- **the uncorrected defect is `O(γ_r)`** (plan task 3.11 (e)): for a nonempty list of pairs
and every `η`, there is `K` with `|Δ| ≤ K γ` for `γ ∈ [0, 1]`. At `γ = 0` only the first step
counts, where `2^(−η(p₀ + q₀)) = 2^(−η p₀) 2^(−η q₀)`. The discount factor `γ` is bound in the
result.

* `ps`: the pairs of values of `P` (implicit)
* `η`: the weight of `P`
* `hne`: `ps` is not empty

The result is `∃ K, ∀ γ ∈ [0, 1], |Δ(γ)| ≤ K γ`. -/
theorem limitPTL_defect_gamma (η : ℝ) (hne : ps ≠ []) :
    ∃ K : ℝ, ∀ γ ∈ Icc (0 : ℝ) 1, |limitPTLDefect γ η ps| ≤ K * γ := by
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil hne
  set a : ℝ → ℝ := fun y => (2 : ℝ) ^ (-(η * y)) with ha_def
  have hp : ∀ y, 0 < a y := fun y => Real.rpow_pos_of_pos two_pos _
  set KA := (xs.map fun z => a z.1).sum / a x.1
  set KB := (xs.map fun z => a z.2).sum / a x.2
  set KZ := (xs.map fun z => a z.1 * a z.2).sum / (a x.1 * a x.2)
  have hl2 := Real.log_pos one_lt_two
  refine ⟨(KA + KB + KZ) / Real.log 2, fun γ hγ => ?_⟩
  have hnn : ∀ (f : ℝ × ℝ → ℝ), (∀ z, 0 < f z) → ∀ w ∈ xs.map f, 0 ≤ w := by
    intro f hf w hw
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hw
    exact (hf z).le
  obtain ⟨a1, a2⟩ := limitPTL_log_cons hγ.1 hγ.2 (hp x.1) (hnn (fun z => a z.1) fun z => hp _)
  obtain ⟨b1, b2⟩ := limitPTL_log_cons hγ.1 hγ.2 (hp x.2) (hnn (fun z => a z.2) fun z => hp _)
  obtain ⟨z1, z2⟩ := limitPTL_log_cons hγ.1 hγ.2 (mul_pos (hp x.1) (hp x.2))
    (hnn (fun z => a z.1 * a z.2) fun z => mul_pos (hp _) (hp _))
  have hD : limitPTLDefect γ η (x :: xs) =
      (-(Real.log (discSum γ (a x.1 * a x.2 :: xs.map fun z => a z.1 * a z.2)) -
        Real.log (a x.1 * a x.2)) +
        (Real.log (discSum γ (a x.1 :: xs.map fun z => a z.1)) - Real.log (a x.1)) +
        (Real.log (discSum γ (a x.2 :: xs.map fun z => a z.2)) - Real.log (a x.2))) /
        Real.log 2 := by
    rw [limitPTLDefect, limitPTL_firstTW_sum, limitPTL_firstTW_map, limitPTL_firstTW_map,
      Real.log_mul (hp _).ne' (hp _).ne']
    simp only [List.map_cons, Real.logb]
    ring
  rw [hD, abs_div, abs_of_pos hl2, div_le_iff₀ hl2, abs_le]
  have hK : (KA + KB + KZ) / Real.log 2 * γ * Real.log 2 = γ * KA + γ * KB + γ * KZ := by
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hl2.ne']
    ring
  rw [hK]
  have hKA : 0 ≤ γ * KA := le_trans a1 a2
  have hKB : 0 ≤ γ * KB := le_trans b1 b2
  have hKZ : 0 ≤ γ * KZ := le_trans z1 z2
  constructor <;> linarith

/-- **the uncorrected defect is `O(γ_r)` as `γ_r → 0` from above** (`limitPTL_defect_gamma`).

* `ps`: the pairs of values of `P` (implicit)
* `η`: the weight of `P`
* `hne`: `ps` is not empty

The result is `(γ ↦ Δ(γ)) =O[𝓝[≥] 0] id`. -/
theorem limitPTL_defect_isBigO_gamma (η : ℝ) (hne : ps ≠ []) :
    (fun γ => limitPTLDefect γ η ps) =O[𝓝[≥] 0] fun γ => γ := by
  obtain ⟨K, hK⟩ := limitPTL_defect_gamma η hne
  refine IsBigO.of_bound K ?_
  filter_upwards [Icc_mem_nhdsGE (zero_lt_one' ℝ)] with γ hγ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hγ.1]
  exact hK γ hγ

end Defect

/-! ### The limit `η → 0`: the normalised first form -/

section Limit

/-- **the derivative of `W` in `η`**: `η ↦ ∑_u γ^u 2^(−η x_u)` has at `η` the derivative
`−ln 2 · ∑_u γ^u x_u 2^(−η x_u)`.

* `γ`: the discount factor
* `xs`: the sequence
* `η`: the point

The result is that `HasDerivAt` statement. -/
theorem limitPTL_hasDerivAt_firstTW (γ : ℝ) (xs : List ℝ) (η : ℝ) :
    HasDerivAt (fun e => firstTW γ e xs)
      (-(Real.log 2 * discSum γ (xs.map fun x => x * (2 : ℝ) ^ (-(η * x))))) η := by
  induction xs with
  | nil => simp only [firstTW, List.map_nil, discSum_nil, mul_zero, neg_zero];
           exact hasDerivAt_const _ _
  | cons x xs ih =>
    simp only [firstTW_cons, List.map_cons, discSum_cons]
    have h1 : HasDerivAt (fun e : ℝ => -(e * x)) (-(1 * x)) η :=
      ((hasDerivAt_id η).mul_const x).neg
    have h2 := h1.const_rpow (a := 2) two_pos
    have h3 := h2.add (ih.const_mul γ)
    convert h3 using 1
    ring

/-- **the rescaled third form tends to the normalised first form** (plan task 3.11 (e)): for
`γ ≥ 0` and a nonempty sequence `xs` of values of `P`, as `η → 0` (`η ≠ 0`),
`(−ld W(xs) + ld ∑_u γ^u) / η → ∑_u γ^u x_u / ∑_u γ^u`, with `W(xs) = ∑_u γ^u 2^(−η x_u)`.

* `γ`: the discount factor (implicit)
* `hγ`: `0 ≤ γ`
* `xs`: the sequence (implicit)
* `hne`: `xs` is not empty

The result is that limit. -/
theorem limitPTL_tendsto_mean {γ : ℝ} (hγ : 0 ≤ γ) {xs : List ℝ} (hne : xs ≠ []) :
    Tendsto (fun η => (-Real.logb 2 (firstTW γ η xs) + limitPTLLen γ xs.length) / η)
      (𝓝[≠] 0) (𝓝 (discSum γ xs / discSum γ (List.replicate xs.length 1))) := by
  have hW0 : firstTW γ 0 xs = discSum γ (List.replicate xs.length 1) := by
    rw [firstTW, ← List.map_const']
    congr 2
    funext x
    simp
  have hWpos : 0 < firstTW γ 0 xs := by
    rw [hW0, ← List.map_const']
    exact limitPTL_weight_pos hγ hne
  have hd := limitPTL_hasDerivAt_firstTW γ xs 0
  have hg := ((hd.log hWpos.ne').div_const (Real.log 2)).neg
  have hs := hg.tendsto_slope_zero
  have hl2 := (Real.log_pos one_lt_two).ne'
  have e0 : (xs.map fun x => x * (2 : ℝ) ^ (-((0 : ℝ) * x))) = xs := by
    conv_rhs => rw [← List.map_id xs]
    congr 1
    funext x
    simp
  rw [e0, hW0] at hs
  convert hs using 1
  · funext η
    simp only [Pi.neg_apply, zero_add, smul_eq_mul, limitPTLLen, Real.logb, ← hW0]
    ring
  · congr 1
    field_simp

end Limit

/-! ### The level L under independent composition -/

/-- **the paper's form of long-term power adds no defect of its own, and inherits that of `T`**
(plan task 3.11 (e)): for two laws `d`, `e` of trajectories drawn independently
(`FinDist.prod`) and the value `f(r₁) + g(r₂) + c` of `T` on the pair (its defect `c`
constant), the third form of Proposition 6 with `λ = 1`, `L = −ld E 2^(−ρ T)`, has the defect
`ρ c`: 0 where `T` adds, `ρ c` inherited from `T` otherwise. Rescaled by `1/ρ` it is `c` for
every `ρ ≠ 0`, so the limit `ρ → 0` does not remove it.

* `α`, `β`: the trajectories of the two components (implicit)
* `d`, `e`: their laws
* `f`, `g`: the values of `T` of the two components
* `c`: the defect of `T`
* `ρ`: the weight of `T` in the exponent
* `hd`, `he`: the two expectations `E 2^(−ρ T)` are positive

The result is `L(d ⊗ e) = ρ c + L(d) + L(e)`. -/
theorem limitPTL_L_inherits {α β : Type} (d : FinDist ℝ α) (e : FinDist ℝ β) (f : α → ℝ)
    (g : β → ℝ) (c ρ : ℝ) (hd : 0 < d.expect fun a => (2 : ℝ) ^ (-(ρ * f a)))
    (he : 0 < e.expect fun b => (2 : ℝ) ^ (-(ρ * g b))) :
    -Real.logb 2 ((d.prod e).expect fun p => (2 : ℝ) ^ (-(ρ * (f p.1 + g p.2 + c)))) =
      ρ * c + -Real.logb 2 (d.expect fun a => (2 : ℝ) ^ (-(ρ * f a))) +
        -Real.logb 2 (e.expect fun b => (2 : ℝ) ^ (-(ρ * g b))) := by
  have hsplit : ∀ p : α × β, (2 : ℝ) ^ (-(ρ * (f p.1 + g p.2 + c))) =
      (2 : ℝ) ^ (-(ρ * c)) * ((2 : ℝ) ^ (-(ρ * f p.1)) * (2 : ℝ) ^ (-(ρ * g p.2))) :=
    fun p => by
      rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      ring_nf
  have hE : ((d.prod e).expect fun p => (2 : ℝ) ^ (-(ρ * (f p.1 + g p.2 + c)))) =
      (2 : ℝ) ^ (-(ρ * c)) * ((d.expect fun a => (2 : ℝ) ^ (-(ρ * f a))) *
        e.expect fun b => (2 : ℝ) ^ (-(ρ * g b))) := by
    simp only [hsplit]
    rw [FinDist.expect_const_mul, FinDist.prod, FinDist.expect_bind]
    congr 1
    simp only [FinDist.expect_map, FinDist.expect_const_mul]
    rw [FinDist.expect_mul_const]
  rw [hE, Real.logb_mul (by positivity) (mul_pos hd he).ne', Real.logb_mul hd.ne' he.ne',
    Real.logb_rpow two_pos (by norm_num)]
  ring

/-! ### Several humans: the log-sum aggregate is not additive -/

section Several

/-- `∑_h a_h b_h ≤ (∑_h a_h)(∑_h b_h)` for entries `≥ 0`.

* `ab`: the list of pairs `(a_h, b_h)`
* `h`: the entries are `≥ 0`

The result is that inequality. -/
private theorem limitPTL_sum_mul_le (ab : List (ℝ × ℝ)) (h : ∀ x ∈ ab, 0 ≤ x.1 ∧ 0 ≤ x.2) :
    (ab.map fun x => x.1 * x.2).sum ≤ (ab.map Prod.fst).sum * (ab.map Prod.snd).sum := by
  induction ab with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h2 := h x (List.mem_cons_self ..)
    have h3 : 0 ≤ (xs.map Prod.fst).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact (h z (List.mem_cons_of_mem _ hz)).1
    have h4 : 0 ≤ (xs.map Prod.snd).sum :=
      List.sum_nonneg fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact (h z (List.mem_cons_of_mem _ hz)).2
    nlinarith [mul_nonneg h2.1 h4, mul_nonneg h3 h2.2]

/-- **with two or more humans counted, the log-sum aggregate is strictly superadditive under
exact addition of individual power** (plan task 3.11 (d)): for a list of pairs `(x_h, y_h)` of
length at least 2 and every `ξ`, `−ld ∑_h 2^(−ξ(x_h + y_h))` exceeds
`−ld ∑_h 2^(−ξ x_h) − ld ∑_h 2^(−ξ y_h)`: the product of the two sums has the cross terms
`2^(−ξ x_h) 2^(−ξ y_k)`, `h ≠ k`, beside the sum of the diagonal terms.

* `ξ`: the weight of individual power
* `xy`: the pairs of individual powers of the counted humans in the two components
* `h2`: at least two humans are counted

The result is that strict inequality. -/
theorem limitPTL_logSum_superadd (ξ : ℝ) (xy : List (ℝ × ℝ)) (h2 : 2 ≤ xy.length) :
    -Real.logb 2 ((xy.map fun x => (2 : ℝ) ^ (-(ξ * x.1))).sum) +
        -Real.logb 2 ((xy.map fun x => (2 : ℝ) ^ (-(ξ * x.2))).sum) <
      -Real.logb 2 ((xy.map fun x => (2 : ℝ) ^ (-(ξ * (x.1 + x.2)))).sum) := by
  have hp : ∀ y : ℝ, 0 < (2 : ℝ) ^ y := fun y => Real.rpow_pos_of_pos two_pos y
  set ab : List (ℝ × ℝ) := xy.map fun x => ((2 : ℝ) ^ (-(ξ * x.1)), (2 : ℝ) ^ (-(ξ * x.2)))
  have eA : (xy.map fun x => (2 : ℝ) ^ (-(ξ * x.1))) = ab.map Prod.fst := by
    simp [ab, List.map_map, Function.comp_def]
  have eB : (xy.map fun x => (2 : ℝ) ^ (-(ξ * x.2))) = ab.map Prod.snd := by
    simp [ab, List.map_map, Function.comp_def]
  have eZ : (xy.map fun x => (2 : ℝ) ^ (-(ξ * (x.1 + x.2)))) = ab.map fun x => x.1 * x.2 := by
    simp only [ab, List.map_map, Function.comp_def]
    congr 1
    funext x
    rw [← Real.rpow_add two_pos]
    ring_nf
  have hab : ∀ x ∈ ab, 0 < x.1 ∧ 0 < x.2 := by
    intro x hx
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨hp _, hp _⟩
  rw [eA, eB, eZ]
  obtain ⟨p, q, rest, hpq⟩ : ∃ p q rest, ab = p :: q :: rest := by
    obtain ⟨x1, x2, xrest, rfl⟩ : ∃ x1 x2 xrest, xy = x1 :: x2 :: xrest := by
      match xy, h2 with
      | [], h => simp at h
      | [_], h => simp at h
      | x1 :: x2 :: xrest, _ => exact ⟨x1, x2, xrest, rfl⟩
    exact ⟨_, _, _, rfl⟩
  have hpos : ∀ x ∈ ab, 0 ≤ x.1 ∧ 0 ≤ x.2 := fun x hx => ⟨(hab x hx).1.le, (hab x hx).2.le⟩
  rw [hpq] at hab hpos ⊢
  have hp' := hab p (List.mem_cons_self ..)
  have hrest := limitPTL_sum_mul_le (q :: rest) fun y hy => hpos y (List.mem_cons_of_mem _ hy)
  have hq := hab q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hS1 : 0 < ((q :: rest).map Prod.fst).sum := by
    simp only [List.map_cons, List.sum_cons]
    have : 0 ≤ (rest.map Prod.fst).sum := List.sum_nonneg fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact (hpos z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).1
    linarith [hq.1]
  have hS2 : 0 < ((q :: rest).map Prod.snd).sum := by
    simp only [List.map_cons, List.sum_cons]
    have : 0 ≤ (rest.map Prod.snd).sum := List.sum_nonneg fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact (hpos z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))).2
    linarith [hq.2]
  have hZ0 : 0 < ((q :: rest).map fun x => x.1 * x.2).sum := by
    simp only [List.map_cons, List.sum_cons]
    have : 0 ≤ (rest.map fun x => x.1 * x.2).sum := List.sum_nonneg fun y hy => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have := hpos z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
      exact mul_nonneg this.1 this.2
    nlinarith [hq.1, hq.2]
  simp only [List.map_cons, List.sum_cons] at hrest hS1 hS2 hZ0 ⊢
  set A := q.1 + (rest.map Prod.fst).sum
  set B := q.2 + (rest.map Prod.snd).sum
  set Z := q.1 * q.2 + (rest.map fun x => x.1 * x.2).sum
  have hlt : p.1 * p.2 + Z < (p.1 + A) * (p.2 + B) := by nlinarith [mul_pos hp'.1 hS2]
  have h0 : 0 < p.1 * p.2 + Z := by nlinarith [mul_pos hp'.1 hp'.2]
  rw [← neg_add, neg_lt_neg_iff, ← Real.logb_mul (by linarith) (by linarith)]
  exact Real.logb_lt_logb one_lt_two h0 hlt

end Several

end SafeAgents

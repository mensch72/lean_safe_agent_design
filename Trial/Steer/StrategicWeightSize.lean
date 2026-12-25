import SafeAgents.Power.Axioms.FirstTSCCore
import Trial.Steer.StrategicWeight

/-!
# Trial: the weighted aggregate for fleets of one size (plan task 4.5, part (A))

The main step for Proposition 14 of the steerability note, for functionals on lists of reals in
which the robot is the place in the list: `weight_of_size` gives, for each size `N ≥ 3`, a rate and
weights such that the functional is `κ · fleetW ξ w` on the lists of length `N`.  The hypotheses are
monotonicity, (sP3a), (sP4b) and the shift law, which `StrategicWeightNec.lean` derives from the
axioms.  The steps are those of the note:

* `exists_sizeRep`: the additive representation (`quasiArithRepSeq_holds`), with one continuous
  strictly increasing function for each robot;
* `exists_shift_factor`: a shift of all values by `d` multiplies the increments of these functions
  by a common factor, by the uniqueness of additive representations (`tsc_unique_real`);
* `exp_of_shift_factor`: if the factor of the shift by 1 is less than 1, the functions are
  exponentials with a common rate;
* (sP4b) excludes the factors `≥ 1`, for which the functions are not bounded above.  The note uses
  (sP7) for this step; (sP4b) suffices.

Status [proved in Lean, standard axioms only].
-/

namespace SafeAgents

namespace Steerability

open Set

variable {Φ : List ℝ → ℝ}

/-! ### Lists given by their entries -/

/-- a list given by its entries, with one entry replaced, in the form in which the axioms name it.

* `N`: the length (implicit)
* `x`: the entries
* `i`: the place
* `a`: the new entry

The result is: the list of the entries of `x` with `a` at the place `i` is the part before `i`,
`a`, and the part after `i`. -/
theorem ofFn_update_eq {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (a : ℝ) :
    List.ofFn (Function.update x i a)
      = (List.ofFn x).take i ++ a :: (List.ofFn x).drop (i + 1) := by
  have h : List.ofFn (Function.update x i a) = (List.ofFn x).set i a := by
    refine List.ext_getElem (by simp) fun k h₁ h₂ => ?_
    rw [List.getElem_ofFn, List.getElem_set, List.getElem_ofFn, Function.update_apply]
    by_cases h : (i : ℕ) = k
    · rw [ite_eq_left h, ite_eq_left (Fin.ext h.symm)]
    · rw [ite_eq_right h, ite_eq_right fun e => h (congrArg Fin.val e).symm]
  rw [h, List.set_eq_take_append_cons_drop, ite_eq_left (by simp)]

/-- the sum over the places, for a list given by its entries.

* `N`: the length (implicit)
* `g`: a function for each place
* `x`: the entries

The result is `∑ g i (x i)` over the places, in both ways of writing it. -/
theorem sum_mapIdx_ofFn {N : ℕ} (g : ℕ → ℝ → ℝ) (x : Fin N → ℝ) :
    ((List.ofFn x).mapIdx g).sum = Finset.univ.sum fun i : Fin N => g i (x i) := by
  have h : (List.ofFn x).mapIdx g = List.ofFn fun i : Fin N => g i (x i) :=
    List.ext_getElem (by simp) fun k h₁ h₂ => by simp
  rw [h, List.sum_ofFn]

/-- two functions that order the points in the same way identify the same points.

* `α`: the type of the points (implicit)
* `p`, `q`: the two functions (implicit)
* `H`: `p x < p y` iff `q x < q y`
* `x`, `y`: two points

The result is `p x = p y ↔ q x = q y`. -/
theorem eq_iff_of_lt_iff_lt {α : Type*} {p q : α → ℝ} (H : ∀ x y, p x < p y ↔ q x < q y)
    (x y : α) : p x = p y ↔ q x = q y := by
  simp only [le_antisymm_iff, ← not_lt, H]

/-! ### The additive representation for one size -/

/-- **The additive representation for fleets of one size `N ≥ 3`**: monotonicity, (sP3a) and the
shift law give continuous strictly increasing functions `f_i`, one for each robot, whose sum orders
the fleets.

* `Φ`: the fleet functional (implicit)
* `h2`: monotonicity
* `h3`: (sP3a)
* `κ`, `hκ`: the factor of the shift law, `0 < κ` (`κ` implicit)
* `hsh`: the shift law `Φ (l + d) = Φ l + κ d` for non-empty lists
* `N`, `hN`: the size, `3 ≤ N` (`N` implicit)

The result is the existence of such functions. -/
theorem exists_sizeRep (h2 : SPIncreasing univ Φ) (h3 : AxiomSP3a univ Φ) {κ : ℝ} (hκ : 0 < κ)
    (hsh : ∀ l : List ℝ, l ≠ [] → ∀ d : ℝ, Φ (l.map (· + d)) = Φ l + κ * d) {N : ℕ}
    (hN : 3 ≤ N) :
    ∃ f : Fin N → ℝ → ℝ, (∀ i, Continuous (f i) ∧ StrictMono (f i)) ∧ ∀ x y : Fin N → ℝ,
      Φ (List.ofFn x) < Φ (List.ofFn y) ↔
        (Finset.univ.sum fun i => f i (x i)) < Finset.univ.sum fun i => f i (y i) := by
  have hne : ∀ x : Fin N → ℝ, List.ofFn x ≠ [] := fun x e => by
    have := congrArg List.length e
    simp at this
    omega
  have hc : Continuous fun x : Fin N → ℝ => Φ (List.ofFn x) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (2 * κ), by positivity, fun y hy => ?_⟩
    have hn : NearList (ε / (2 * κ)) (List.ofFn x) (List.ofFn y) := by
      unfold NearList
      refine List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      have := (dist_pi_lt_iff (by positivity)).1 hy ⟨i, by simpa using h₁⟩
      rwa [Real.dist_eq, abs_sub_comm] at this
    rw [Real.dist_eq]
    refine (abs_sub_le_of_nearList h2 hsh (hne x) hn).trans_lt ?_
    rw [show κ * (ε / (2 * κ)) = ε / 2 by field_simp]
    exact half_lt_self hε
  obtain ⟨f, F, hf, -, hF, h⟩ := quasiArithRepSeq_holds N hN univ ordConnected_univ
    (fun x => Φ (List.ofFn x)) hc.continuousOn (fun i x a b _ _ _ hab => by
      rw [ofFn_update_eq, ofFn_update_eq]
      exact h2 _ _ a b (valuesIn_univ _) (valuesIn_univ _) (mem_univ _) (mem_univ _) hab)
    (fun i x y a b _ _ _ _ => by
      simp only [ofFn_update_eq]
      exact h3 _ _ _ _ a b (by simp) (by simp) (valuesIn_univ _) (valuesIn_univ _)
        (valuesIn_univ _) (valuesIn_univ _) (mem_univ _) (mem_univ _))
  refine ⟨f, fun i => ⟨continuousOn_univ.1 (hf i).1, strictMonoOn_univ.1 (hf i).2⟩,
    fun x y => ?_⟩
  rw [h x fun _ => mem_univ _, h y fun _ => mem_univ _]
  exact hF.lt_iff_lt ⟨x, fun _ => mem_univ _, rfl⟩ ⟨y, fun _ => mem_univ _, rfl⟩

/-! ### The common factor of a shift -/

/-- **Additive representations are unique up to a factor and a constant**, on all reals
(`firstTSC_unique` has the half line): if equal sums `f₁ + f₂` have equal sums `g₁ + g₂`, then
`g₁` is an affine function of `f₁`.

* `f₁`, `f₂`, `g₁`, `g₂`: the four functions (implicit)
* `hf₁`, `hf₁m`, `hf₂`, `hf₂m`: `f₁` and `f₂` are continuous and strictly increasing
* `hg₁`: `g₁` is continuous
* `hrel`: the equations of `f₁, f₂` give those of `g₁, g₂`

The result is the existence of `A` and `B` with `g₁ x = A f₁ x + B` for every `x`. -/
theorem tsc_unique_real {f₁ f₂ g₁ g₂ : ℝ → ℝ} (hf₁ : Continuous f₁) (hf₁m : StrictMono f₁)
    (hf₂ : Continuous f₂) (hf₂m : StrictMono f₂) (hg₁ : Continuous g₁)
    (hrel : ∀ x₁ x₂ y₁ y₂ : ℝ, f₁ x₁ + f₂ x₂ = f₁ y₁ + f₂ y₂ →
      g₁ x₁ + g₂ x₂ = g₁ y₁ + g₂ y₂) :
    ∃ A B : ℝ, ∀ x, g₁ x = A * f₁ x + B := by
  have H : ∀ M : ℝ, ∃ A B : ℝ, ∀ x, -M ≤ x → g₁ x = A * f₁ x + B := by
    intro M
    obtain ⟨A, B, h⟩ := firstTSC_unique (f₁ := fun x => f₁ (x - M)) (f₂ := f₂)
      (g₁ := fun x => g₁ (x - M)) (g₂ := g₂) (hf₁.comp (continuous_id.sub continuous_const))
      (fun x y hxy => hf₁m (sub_lt_sub_right hxy M)) hf₂ hf₂m
      (hg₁.comp (continuous_id.sub continuous_const)) fun x₁ x₂ y₁ y₂ h => hrel _ _ _ _ h
    exact ⟨A, B, fun x hx => by simpa using h (x + M) (by linarith)⟩
  obtain ⟨A, B, h⟩ := H 0
  refine ⟨A, B, fun x => ?_⟩
  obtain ⟨A', B', h'⟩ := H |x|
  have e₀ := h 0 (by norm_num)
  have e₁ := h 1 (by norm_num)
  have e₀' := h' 0 (by linarith [abs_nonneg x])
  have e₁' := h' 1 (by linarith [abs_nonneg x])
  have hA : A' = A := mul_right_cancel₀ (sub_pos.2 (hf₁m one_pos)).ne' (by linarith)
  rw [h' x (neg_abs_le x), hA]
  rw [hA] at e₀'
  linarith

/-- **The common factor of a shift** (the note's `f_r(x + δ) = a(δ) f_r(x) + b_r(δ)`): if equal sums
stay equal after the shift of all entries by `d`, then the shift multiplies the increments of all
the functions by one factor.

* `N`, `hN`: the number of robots, at least 2 (`N` implicit)
* `f`: the functions, one for each robot (implicit)
* `hf`: they are continuous and strictly increasing
* `d`: the shift (implicit)
* `hd`: points with equal sums have equal sums after the shift

The result is the existence of `A` with `f_i (x + d) = A (f_i x − f_i 0) + f_i d` for every robot
`i` and every `x`. -/
theorem exists_shift_factor {N : ℕ} (hN : 2 ≤ N) {f : Fin N → ℝ → ℝ}
    (hf : ∀ i, Continuous (f i) ∧ StrictMono (f i)) {d : ℝ}
    (hd : ∀ x y : Fin N → ℝ,
      (Finset.univ.sum fun i => f i (x i)) = (Finset.univ.sum fun i => f i (y i)) →
      (Finset.univ.sum fun i => f i (x i + d)) = Finset.univ.sum fun i => f i (y i + d)) :
    ∃ A : ℝ, ∀ i x, f i (x + d) = A * (f i x - f i 0) + f i d := by
  have s : ∀ (g : Fin N → ℝ → ℝ) (i j : Fin N), i ≠ j → ∀ a b : ℝ,
      (Finset.univ.sum fun k =>
        g k (Function.update (Function.update (fun _ => (0 : ℝ)) i a) j b k))
        = (Finset.univ.sum fun k => g k 0) + (g i a - g i 0) + (g j b - g j 0) := by
    intro g i j hij a b
    rw [SepData.sum_upd, SepData.sum_upd, Function.update_of_ne hij.symm]
  have hp : ∀ i j : Fin N, i ≠ j → ∀ x₁ x₂ y₁ y₂ : ℝ, f i x₁ + f j x₂ = f i y₁ + f j y₂ →
      f i (x₁ + d) + f j (x₂ + d) = f i (y₁ + d) + f j (y₂ + d) := by
    intro i j hij x₁ x₂ y₁ y₂ h
    have e := hd (Function.update (Function.update (fun _ => (0 : ℝ)) i x₁) j x₂)
      (Function.update (Function.update (fun _ => (0 : ℝ)) i y₁) j y₂)
      (by rw [s f i j hij, s f i j hij]; linarith)
    have e₁ := s (fun k x => f k (x + d)) i j hij x₁ x₂
    have e₂ := s (fun k x => f k (x + d)) i j hij y₁ y₂
    rw [e₁, e₂] at e
    linarith
  have haff : ∀ i j : Fin N, i ≠ j →
      ∃ A : ℝ, ∀ x, f i (x + d) = A * (f i x - f i 0) + f i d := by
    intro i j hij
    obtain ⟨A, B, h⟩ := tsc_unique_real (hf i).1 (hf i).2 (hf j).1 (hf j).2
      (g₁ := fun x => f i (x + d)) (g₂ := fun x => f j (x + d))
      ((hf i).1.comp (continuous_id.add continuous_const)) (hp i j hij)
    refine ⟨A, fun x => ?_⟩
    have h₀ := h 0
    have hx := h x
    simp only [zero_add] at h₀ hx
    rw [hx, h₀]
    ring
  -- one small trade between two robots shows that their factors agree
  have trade : ∀ i j : Fin N, i ≠ j → ∀ A A' : ℝ,
      (∀ x, f i (x + d) = A * (f i x - f i 0) + f i d) →
      (∀ x, f j (x + d) = A' * (f j x - f j 0) + f j d) → A = A' := by
    intro i j hij A A' h h'
    set s := min (f i 1 - f i 0) (f j 1 - f j 0) with hs
    have hs₀ : 0 < s := lt_min (sub_pos.2 ((hf i).2 one_pos)) (sub_pos.2 ((hf j).2 one_pos))
    have hs₁ : s ≤ f i 1 - f i 0 := min_le_left _ _
    have hs₂ : s ≤ f j 1 - f j 0 := min_le_right _ _
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc zero_le_one (hf i).1.continuousOn
      (show f i 0 + s ∈ Icc (f i 0) (f i 1) from ⟨by linarith, by linarith⟩)
    obtain ⟨y, -, hy⟩ := intermediate_value_Icc zero_le_one (hf j).1.continuousOn
      (show f j 0 + s ∈ Icc (f j 0) (f j 1) from ⟨by linarith, by linarith⟩)
    have e := hp i j hij x 0 0 y (by rw [hx, hy]; ring)
    rw [zero_add, h x, h' y, hx, hy, add_sub_cancel_left, add_sub_cancel_left] at e
    exact mul_right_cancel₀ hs₀.ne' (by linarith)
  have h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  obtain ⟨A, hA⟩ := haff _ _ h01
  refine ⟨A, fun i => ?_⟩
  by_cases hi : i = ⟨0, by omega⟩
  · rw [hi]; exact hA
  · obtain ⟨A', hA'⟩ := haff i _ hi
    rw [← trade i _ hi A' A hA' hA]
    exact hA'

/-- **The exponential solutions**: functions `h_i` with `h_i 0 = 0`, strictly increasing, whose
increments a shift by `d` multiplies by a common factor `A d`, are `C_i (1 − 2^(−ξ x))` with
`ξ, C_i > 0` if `A 1 < 1`.

* `N`: the number of robots (implicit)
* `i₀`: a robot
* `h`: the functions (implicit)
* `A`: the factors (implicit)
* `hm`: the functions are strictly increasing
* `h0`: they vanish at 0
* `htr`: `h_i (x + d) = A d · h_i x + h_i d`
* `hA`: `A 1 < 1`

The result is the existence of the rate `ξ` and the constants `C_i`. -/
theorem exp_of_shift_factor {N : ℕ} (i₀ : Fin N) {h : Fin N → ℝ → ℝ} {A : ℝ → ℝ}
    (hm : ∀ i, StrictMono (h i)) (h0 : ∀ i, h i 0 = 0)
    (htr : ∀ d i x, h i (x + d) = A d * h i x + h i d) (hA : A 1 < 1) :
    ∃ (ξ : ℝ) (C : Fin N → ℝ), 0 < ξ ∧ (∀ i, 0 < C i) ∧
      ∀ i x, h i x = C i * (1 - (2 : ℝ) ^ (-ξ * x)) := by
  have h1 : ∀ i, 0 < h i 1 := fun i => by
    have := hm i one_pos
    rwa [h0 i] at this
  have hsym : ∀ i x, h i x * (1 - A 1) = h i 1 * (1 - A x) := by
    intro i x
    have e₁ := htr 1 i x
    have e₂ := htr x i 1
    rw [add_comm] at e₂
    linarith
  have hpos : ∀ d, 0 < A d := by
    intro d
    have e := htr d i₀ 1
    have := hm i₀ (show d < 1 + d by linarith)
    exact (mul_pos_iff_of_pos_right (h1 i₀)).1 (by linarith)
  have hmul : ∀ x y, A (x + y) = A x * A y := by
    intro x y
    have e₁ := htr y i₀ (1 + x)
    have e₃ := htr (x + y) i₀ 1
    rw [htr x i₀ 1] at e₁
    rw [← add_assoc, htr y i₀ x] at e₃
    exact mul_right_cancel₀ (h1 i₀).ne' (by linarith)
  have hanti : StrictAnti A := by
    intro x y hxy
    have e₁ := hsym i₀ x
    have e₂ := hsym i₀ y
    have := mul_lt_mul_of_pos_right (hm i₀ hxy) (sub_pos.2 hA)
    rw [e₁, e₂] at this
    linarith [lt_of_mul_lt_mul_left this (h1 i₀).le]
  obtain ⟨hξ, hlin⟩ := additive_strictMono_linear (fun x => -Real.logb 2 (A x))
    (fun x y hxy => neg_lt_neg (Real.logb_lt_logb one_lt_two (hpos y) (hanti hxy)))
    (fun x y => by
      rw [hmul, Real.logb_mul (hpos x).ne' (hpos y).ne']
      ring)
  refine ⟨-Real.logb 2 (A 1), fun i => h i 1 / (1 - A 1), hξ,
    fun i => div_pos (h1 i) (sub_pos.2 hA), fun i x => ?_⟩
  have e : (2 : ℝ) ^ (-(-Real.logb 2 (A 1)) * x) = A x := by
    rw [show -(-Real.logb 2 (A 1)) * x = Real.logb 2 (A x) by linarith [hlin x],
      Real.rpow_logb two_pos (by norm_num) (hpos x)]
  rw [e, div_mul_eq_mul_div, eq_div_iff (sub_pos.2 hA).ne']
  exact hsym i x

/-! ### The form for one size -/

/-- **The weighted form for fleets of one size `N ≥ 3`**.

* `Φ`: the fleet functional (implicit)
* `h2`: monotonicity
* `h3`: (sP3a)
* `h4`: (sP4b); it excludes the functions `f_i` that are not bounded above
* `κ`, `hκ`: the factor of the shift law, `0 < κ` (`κ` implicit)
* `hsh`: the shift law `Φ (l + d) = Φ l + κ d` for non-empty lists
* `N`, `hN`: the size, `3 ≤ N` (`N` implicit)

The result is the existence of a rate and of weights such that `Φ l = κ · fleetW ξ w l` for the
lists of length `N`. -/
theorem weight_of_size (h2 : SPIncreasing univ Φ) (h3 : AxiomSP3a univ Φ)
    (h4 : AxiomSP4b univ Φ) {κ : ℝ} (hκ : 0 < κ)
    (hsh : ∀ l : List ℝ, l ≠ [] → ∀ d : ℝ, Φ (l.map (· + d)) = Φ l + κ * d) {N : ℕ}
    (hN : 3 ≤ N) :
    ∃ (ξ : ℝ) (w : ℕ → ℝ), 0 < ξ ∧ (∀ i, 0 < w i) ∧
      ∀ l : List ℝ, l.length = N → Φ l = κ * fleetW ξ w l := by
  obtain ⟨f, hf, hrep⟩ := exists_sizeRep h2 h3 hκ hsh hN
  have hne : ∀ x : Fin N → ℝ, List.ofFn x ≠ [] := fun x e => by
    have := congrArg List.length e
    simp at this
    omega
  have hmap : ∀ (x : Fin N → ℝ) (d : ℝ),
      (List.ofFn x).map (· + d) = List.ofFn fun i => x i + d := fun x d => by
    rw [List.map_ofFn]; rfl
  have hA : ∀ d : ℝ, ∃ A : ℝ, ∀ i x, f i (x + d) = A * (f i x - f i 0) + f i d := by
    intro d
    refine exists_shift_factor (by omega) hf fun x y h => ?_
    refine (eq_iff_of_lt_iff_lt hrep (fun i => x i + d) fun i => y i + d).1 ?_
    rw [← hmap, ← hmap, hsh _ (hne x), hsh _ (hne y), (eq_iff_of_lt_iff_lt hrep x y).2 h]
  choose A hA using hA
  set h : Fin N → ℝ → ℝ := fun i x => f i x - f i 0 with hh
  have hm : ∀ i, StrictMono (h i) := fun i x y hxy => sub_lt_sub_right ((hf i).2 hxy) _
  have h0 : ∀ i, h i 0 = 0 := fun i => sub_self _
  have htr : ∀ d i x, h i (x + d) = A d * h i x + h i d := by
    intro d i x
    simp only [hh]
    rw [hA d i x]
    ring
  have hrep' : ∀ x y : Fin N → ℝ, Φ (List.ofFn x) < Φ (List.ofFn y) ↔
      (Finset.univ.sum fun i => h i (x i)) < Finset.univ.sum fun i => h i (y i) := by
    intro x y
    rw [hrep]
    simp only [hh, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  set Φ₀ := Φ (List.ofFn fun _ : Fin N => (0 : ℝ)) with hΦ₀
  have hconst : ∀ t : ℝ, Φ (List.ofFn fun _ : Fin N => t) = Φ₀ + κ * t := by
    intro t
    rw [hΦ₀, ← hsh _ (hne _), hmap]
    simp only [zero_add]
  -- (sP4b) excludes the factors `≥ 1`
  have hA1 : A 1 < 1 := by
    by_contra hcon
    rw [not_lt] at hcon
    set i : Fin N := ⟨N - 1, by omega⟩ with hi
    have h1 : 0 < h i 1 := by
      have := hm i one_pos
      rwa [h0 i] at this
    have hgrow : ∀ n : ℕ, (n : ℝ) * h i 1 ≤ h i n := by
      intro n
      induction n with
      | zero => simp [h0]
      | succ n ih =>
        push_cast
        rw [htr 1 i n]
        have : 0 ≤ h i n := le_trans (by positivity) ih
        nlinarith
    set l₀ := (List.ofFn fun _ : Fin N => (0 : ℝ)).take (N - 1) with hl₀
    have hl₀ne : l₀ ≠ [] := fun e => by
      have := congrArg List.length e
      rw [hl₀, List.length_take, List.length_ofFn, List.length_nil] at this
      omega
    obtain ⟨B, hB⟩ := h4 l₀ hl₀ne (valuesIn_univ _) 1 one_pos
    set t := (Φ l₀ + 1 - Φ₀) / κ with ht
    obtain ⟨n, hn⟩ := exists_nat_gt (max B ((Finset.univ.sum fun k => h k t) / h i 1))
    have hnh : (Finset.univ.sum fun k => h k t) < h i n := by
      have := lt_of_le_of_lt (le_max_right B _) hn
      rw [div_lt_iff₀ h1] at this
      exact this.trans_le (hgrow n)
    have e₁ : List.ofFn (Function.update (fun _ : Fin N => (0 : ℝ)) i (n : ℝ))
        = l₀ ++ [(n : ℝ)] := by
      rw [ofFn_update_eq, List.drop_eq_nil_of_le (by simp [hi]; omega)]
    have e₂ : (Finset.univ.sum fun k =>
        h k (Function.update (fun _ : Fin N => (0 : ℝ)) i (n : ℝ) k)) = h i n := by
      rw [SepData.sum_upd]
      simp [h0]
    have h' := (hrep' (fun _ => t) (Function.update (fun _ => 0) i (n : ℝ))).2
      (by rw [e₂]; exact hnh)
    rw [e₁, hconst, ht, mul_div_cancel₀ _ hκ.ne'] at h'
    have := (abs_lt.1 (hB n (mem_univ _) (lt_of_le_of_lt (le_max_left _ _) hn))).2
    linarith
  obtain ⟨ξ, C, hξ, hC, hform⟩ := exp_of_shift_factor (⟨0, by omega⟩ : Fin N) hm h0 htr hA1
  have hmem : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set Cs := Finset.univ.sum fun i => C i with hCs
  have hCs0 : 0 < Cs := Finset.sum_pos (fun i _ => hC i) hmem
  set q := (2 : ℝ) ^ (-ξ * (Φ₀ / κ)) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  refine ⟨ξ, fun i => if hi : i < N then C ⟨i, hi⟩ / Cs * q else 1, hξ, fun i => ?_,
    fun l hl => ?_⟩
  · dsimp only
    split_ifs with hi
    · exact mul_pos (div_pos (hC _) hCs0) hq0
    · exact one_pos
  obtain ⟨x, rfl⟩ : ∃ x : Fin N → ℝ, l = List.ofFn x :=
    ⟨fun i => l[(i : ℕ)]'(by omega), List.ext_getElem (by simp [hl]) fun k h₁ h₂ => by simp⟩
  set σ := Finset.univ.sum fun i => C i * (2 : ℝ) ^ (-ξ * x i) with hσ
  have hσ0 : 0 < σ :=
    Finset.sum_pos (fun i _ => mul_pos (hC i) (Real.rpow_pos_of_pos two_pos _)) hmem
  -- the fleet is worth `N` equal robots of value `u`
  set u := -(1 / ξ) * Real.logb 2 (σ / Cs) with hu
  have hsum : ∀ y : Fin N → ℝ, (Finset.univ.sum fun i => h i (y i))
      = Cs - Finset.univ.sum fun i => C i * (2 : ℝ) ^ (-ξ * y i) := by
    intro y
    rw [hCs, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hform]; ring
  have hxu : Φ (List.ofFn x) = Φ (List.ofFn fun _ : Fin N => u) := by
    refine (eq_iff_of_lt_iff_lt hrep' x fun _ => u).2 ?_
    have : (2 : ℝ) ^ (-ξ * u) = σ / Cs := by
      rw [hu, show -ξ * (-(1 / ξ) * Real.logb 2 (σ / Cs)) = Real.logb 2 (σ / Cs) by field_simp]
      exact Real.rpow_logb two_pos (by norm_num) (div_pos hσ0 hCs0)
    rw [hsum x, hsum fun _ => u, ← hσ, ← Finset.sum_mul, ← hCs, this,
      mul_div_cancel₀ _ hCs0.ne']
  have e : (Finset.univ.sum fun i : Fin N =>
      (if hi : (i : ℕ) < N then C ⟨i, hi⟩ / Cs * q else 1) * (2 : ℝ) ^ (-ξ * x i))
        = σ / Cs * q := by
    rw [hσ, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dite_eq_left i.2]
    ring
  rw [hxu, hconst, fleetW, sum_mapIdx_ofFn, e, Real.logb_mul (div_pos hσ0 hCs0).ne' hq0.ne', hq,
    Real.logb_rpow two_pos (by norm_num), hu]
  field_simp
  ring

end Steerability

end SafeAgents

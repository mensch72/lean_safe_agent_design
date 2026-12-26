import Trial.Steer.StrategicFleetAxioms

/-!
# Trial: fleet functionals of separable form and the fleet axioms (plan task 4.5, part (A))

A device for checking the axioms of `StrategicFleetAxioms.lean`.  `SepForm D Φ G φ` says that
`Φ l = G_n(∑_i φ_i(v_i))` for the `n` values `v_i` of `l`, with a function `φ_i` for each robot
(the form in the proof of Proposition 14 of the note).  The aggregates F, F⁰ and `fleetMean` have
this form, and so have most of the models that show that the axioms are independent.

* **Sums over the robots**: `mapIdx_const`, `sum_mapIdx_append_cons` (one robot singled out),
  `sum_mapIdx_set` (one value changed), `sum_mapIdx_near` (continuity).
* **The axioms**, from properties of `G` and `φ`: `SepForm.sP1a`, `SepForm.increasing`,
  `SepForm.continuous`, `SepForm.sP3a`, `SepForm.sP4b` with `lim_of_tendsto`, `SepForm.sP6a`,
  `SepForm.sP7a`, `SepForm.sP8`; and `sP5e_of_shift`: the shift law gives (sP5e).

In all of them the functions `φ_i` are decreasing, as `2^(−ξ v)` is, and so are the `G_n`.
-/

namespace SafeAgents

namespace Steerability

open Set

variable {D S : Set ℝ} {Φ : List ℝ → ℝ} {G : ℕ → ℝ → ℝ} {φ : ℕ → ℝ → ℝ}

/-- **The separable form** with a function for each robot: `Φ l = G_n(∑_i φ_i(v_i))` for every
non-empty list `l` of `n` values `v_i` in `D`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional
* `G`: the outer function for each number of robots
* `φ`: the inner function of each robot

The result is that proposition. -/
def SepForm (D : Set ℝ) (Φ : List ℝ → ℝ) (G : ℕ → ℝ → ℝ) (φ : ℕ → ℝ → ℝ) : Prop :=
  ∀ l : List ℝ, l ≠ [] → ValuesIn D l → Φ l = G l.length (l.mapIdx φ).sum

/-! ### Sums over the robots -/

/-- a map that does not read the index.

* `f`: the function
* `l`: the list

The result is `l.mapIdx (fun _ => f) = l.map f`. -/
theorem mapIdx_const (f : ℝ → ℝ) (l : List ℝ) : l.mapIdx (fun _ => f) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.mapIdx_cons, List.map_cons, ih]

/-- the sum with one robot singled out.

* `φ`: the inner functions
* `l₁`, `l₂`: the values before and after the robot
* `x`: its value

The result is that the sum over `l₁ ++ x :: l₂` is `φ_i(x)`, for the place `i = |l₁|`, plus a number
that does not depend on `x`. -/
theorem sum_mapIdx_append_cons (φ : ℕ → ℝ → ℝ) (l₁ l₂ : List ℝ) (x : ℝ) :
    ((l₁ ++ x :: l₂).mapIdx φ).sum = φ l₁.length x
      + ((l₁.mapIdx φ).sum + (l₂.mapIdx fun i => φ (i + 1 + l₁.length)).sum) := by
  rw [List.mapIdx_append, List.mapIdx_cons, List.sum_append, List.sum_cons, Nat.zero_add]
  ring

/-- the sum with one value changed.

* `a`: the new value
* `l`: the list
* `φ`: the inner functions
* `i`: the robot
* `hi`: `i` is below the length

The result is that the sum over `l.set i a` is that over `l`, less `φ_i` of the old value, plus
`φ_i(a)`. -/
theorem sum_mapIdx_set (a : ℝ) (l : List ℝ) : ∀ (φ : ℕ → ℝ → ℝ) (i : ℕ), i < l.length →
    ((l.set i a).mapIdx φ).sum = (l.mapIdx φ).sum - φ i (l.getD i 0) + φ i a := by
  induction l with
  | nil => exact fun _ i hi => absurd hi (Nat.not_lt_zero i)
  | cons x l ih =>
    intro φ i hi
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mapIdx_cons, List.sum_cons, List.getD_cons_zero]
      ring
    | succ i =>
      have h := ih (fun i => φ (i + 1)) i (by simpa using hi)
      simp only [List.set_cons_succ, List.mapIdx_cons, List.sum_cons, List.getD_cons_succ, h]
      ring

/-- the sum with two values changed.

* `φ`: the inner functions
* `a`, `b`: the new values
* `l`: the list
* `i`, `j`: the two robots
* `hi`, `hj`: the indices are below the length
* `hij`: `i ≠ j`

The result is that the sum over `(l.set i a).set j b` is that over `l`, less `φ_i` and `φ_j` of the
old values, plus `φ_i(a) + φ_j(b)`. -/
theorem sum_mapIdx_set_set (φ : ℕ → ℝ → ℝ) (a b : ℝ) (l : List ℝ) (i j : ℕ) (hi : i < l.length)
    (hj : j < l.length) (hij : i ≠ j) :
    (((l.set i a).set j b).mapIdx φ).sum
      = (l.mapIdx φ).sum - (φ i (l.getD i 0) + φ j (l.getD j 0)) + (φ i a + φ j b) := by
  have hget : (l.set i a).getD j 0 = l.getD j 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne hij]
  rw [sum_mapIdx_set b _ φ j (by simpa using hj), hget, sum_mapIdx_set a l φ i hi]
  ring

/-- **the sum is continuous in all values together**.

* `D`: the set of values (implicit)
* `l`: the list
* `φ`: the inner functions
* `hφ`: every `φ_i` is continuous on `D`
* `hl`: the values of `l` lie in `D`

The result is: for every `η > 0` there is `δ > 0` such that the sums over `l` and over any `l'` with
values in `D` that differ from those of `l` by less than `δ` (`NearList`) differ by less than
`η`. -/
theorem sum_mapIdx_near (l : List ℝ) : ∀ φ : ℕ → ℝ → ℝ, (∀ i, ContinuousOn (φ i) D) →
    ValuesIn D l → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ l' : List ℝ, ValuesIn D l' →
      NearList δ l l' → |(l'.mapIdx φ).sum - (l.mapIdx φ).sum| < η := by
  induction l with
  | nil =>
    refine fun φ _ _ η hη => ⟨1, one_pos, fun l' _ hn => ?_⟩
    cases hn
    simpa using hη
  | cons x l ih =>
    intro φ hφ hl η hη
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih (fun i => φ (i + 1)) (fun i => hφ (i + 1))
      (fun z hz => hl z (List.mem_cons_of_mem _ hz)) (η / 2) (half_pos hη)
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousOn_iff.1 (hφ 0) x (hl x List.mem_cons_self) (η / 2)
      (half_pos hη)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun l' hl' hn => ?_⟩
    cases hn with
    | @cons _ y _ l' hxy hrest =>
      have e₁ := h₁ l' (fun z hz => hl' z (List.mem_cons_of_mem _ hz))
        (List.Forall₂.imp (fun _ _ h => h.trans_le (min_le_left _ _)) hrest)
      have e₂ := h₂ y (hl' y List.mem_cons_self) (by
        rw [Real.dist_eq, abs_sub_comm]
        exact hxy.trans_le (min_le_right _ _))
      rw [Real.dist_eq] at e₂
      rw [List.mapIdx_cons, List.mapIdx_cons, List.sum_cons, List.sum_cons, add_sub_add_comm]
      exact (abs_add_le _ _).trans_lt (by linarith)

/-! ### The axioms for a separable functional -/

/-- **(sP1a) for a separable functional** with the same function for every robot.

* `D`, `Φ`, `G`: as in `SepForm` (implicit)
* `f`: the common inner function (implicit)
* `h`: `Φ` is separable with `φ_i = f` for every `i`

The result is `AxiomSP1a D Φ`. -/
theorem SepForm.sP1a {f : ℝ → ℝ} (h : SepForm D Φ G fun _ => f) : AxiomSP1a D Φ := by
  intro l l' hl hp
  rcases eq_or_ne l [] with rfl | hne
  · rw [List.nil_perm.1 hp]
  · rw [h l hne hl, h l' (fun e => hne (List.perm_nil.1 (e ▸ hp)))
      (fun x hx => hl x (hp.mem_iff.2 hx)), mapIdx_const, mapIdx_const, hp.length_eq,
      (hp.map f).sum_eq]

/-- **The monotonicity part of (sP2) for a separable functional**.

* `D`, `S`: the set of values, and a set that contains the sums (implicit)
* `Φ`, `G`, `φ`: as in `SepForm` (implicit)
* `h`: `Φ` is separable
* `hS`: the sums lie in `S`
* `hφ`: every `φ_i` is strictly decreasing on `D`
* `hG`: every `G_n`, `n > 0`, is strictly decreasing on `S`

The result is `SPIncreasing D Φ`. -/
theorem SepForm.increasing (h : SepForm D Φ G φ)
    (hS : ∀ l : List ℝ, l ≠ [] → ValuesIn D l → (l.mapIdx φ).sum ∈ S)
    (hφ : ∀ i, StrictAntiOn (φ i) D) (hG : ∀ n, 0 < n → StrictAntiOn (G n) S) :
    SPIncreasing D Φ := by
  intro l₁ l₂ x y h₁ h₂ hx hy hxy
  have hvx := valuesIn_append_cons.2 ⟨hx, h₁, h₂⟩
  have hvy := valuesIn_append_cons.2 ⟨hy, h₁, h₂⟩
  rw [h _ (by simp) hvx, h _ (by simp) hvy,
    show (l₁ ++ x :: l₂).length = (l₁ ++ y :: l₂).length by simp]
  refine hG _ (by simp) (hS _ (by simp) hvy) (hS _ (by simp) hvx) ?_
  rw [sum_mapIdx_append_cons, sum_mapIdx_append_cons]
  exact add_lt_add_left (hφ _ hx hy hxy) _

/-- **The continuity part of (sP2) for a separable functional**.

* `D`, `S`: the set of values, and a set that contains the sums (implicit)
* `Φ`, `G`, `φ`: as in `SepForm` (implicit)
* `h`: `Φ` is separable
* `hS`: the sums lie in `S`
* `hφ`: every `φ_i` is continuous on `D`
* `hG`: every `G_n`, `n > 0`, is continuous on `S`

The result is `SPContinuous D Φ`. -/
theorem SepForm.continuous (h : SepForm D Φ G φ)
    (hS : ∀ l : List ℝ, l ≠ [] → ValuesIn D l → (l.mapIdx φ).sum ∈ S)
    (hφ : ∀ i, ContinuousOn (φ i) D) (hG : ∀ n, 0 < n → ContinuousOn (G n) S) :
    SPContinuous D Φ := by
  intro l hl ε hε
  rcases eq_or_ne l [] with rfl | hne
  · refine ⟨1, one_pos, fun l' _ hn => ?_⟩
    cases hn
    simpa using hε
  · obtain ⟨η, hη, H⟩ := Metric.continuousOn_iff.1 (hG l.length (List.length_pos_iff.2 hne)) _
      (hS l hne hl) ε hε
    obtain ⟨δ, hδ, K⟩ := sum_mapIdx_near l φ hφ hl η hη
    refine ⟨δ, hδ, fun l' hl' hn => ?_⟩
    have hlen : l.length = l'.length := List.Forall₂.length_eq hn
    have hne' : l' ≠ [] := fun e => hne (List.length_eq_zero_iff.1 (by rw [hlen, e]; rfl))
    rw [h l hne hl, h l' hne' hl', ← hlen]
    have := H _ (hS l' hne' hl') (by rw [Real.dist_eq]; exact K l' hl' hn)
    rwa [Real.dist_eq] at this

/-- **(sP3a) for a separable functional**.

* `D`, `S`: the set of values, and a set that contains the sums (implicit)
* `Φ`, `G`, `φ`: as in `SepForm` (implicit)
* `h`: `Φ` is separable
* `hS`: the sums lie in `S`
* `hG`: every `G_n`, `n > 0`, is strictly decreasing on `S`

The result is `AxiomSP3a D Φ`. -/
theorem SepForm.sP3a (h : SepForm D Φ G φ)
    (hS : ∀ l : List ℝ, l ≠ [] → ValuesIn D l → (l.mapIdx φ).sum ∈ S)
    (hG : ∀ n, 0 < n → StrictAntiOn (G n) S) : AxiomSP3a D Φ := by
  intro l₁ l₂ m₁ m₂ z z' e₁ e₂ hl₁ hl₂ hm₁ hm₂ hz hz'
  have key : ∀ w ∈ D, (Φ (l₁ ++ w :: l₂) < Φ (m₁ ++ w :: m₂)
      ↔ (m₁.mapIdx φ).sum + (m₂.mapIdx fun i => φ (i + 1 + m₁.length)).sum
        < (l₁.mapIdx φ).sum + (l₂.mapIdx fun i => φ (i + 1 + l₁.length)).sum) := by
    intro w hw
    have hvl := valuesIn_append_cons.2 ⟨hw, hl₁, hl₂⟩
    have hvm := valuesIn_append_cons.2 ⟨hw, hm₁, hm₂⟩
    rw [h _ (by simp) hvl, h _ (by simp) hvm,
      show (l₁ ++ w :: l₂).length = (m₁ ++ w :: m₂).length by simp [e₁, e₂],
      (hG _ (by simp)).lt_iff_gt (hS _ (by simp) hvl) (hS _ (by simp) hvm),
      sum_mapIdx_append_cons, sum_mapIdx_append_cons, e₁, add_lt_add_iff_left]
  rw [key z hz, key z' hz']

/-- **(sP4b) for a separable functional**.

* `D`, `S`: the set of values, and a set that contains the sums (implicit)
* `Φ`, `G`, `φ`: as in `SepForm` (implicit)
* `h`: `Φ` is separable
* `hS`: the sums lie in `S`
* `hlim`: `G_{n+1}(t + φ_n(x))` tends to `G_n(t)` as `x → ∞` in `D`, for `n > 0` and `t ∈ S`

The result is `AxiomSP4b D Φ`. -/
theorem SepForm.sP4b (h : SepForm D Φ G φ)
    (hS : ∀ l : List ℝ, l ≠ [] → ValuesIn D l → (l.mapIdx φ).sum ∈ S)
    (hlim : ∀ n, 0 < n → ∀ t ∈ S, ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ x ∈ D, B < x →
      |G (n + 1) (t + φ n x) - G n t| < ε) : AxiomSP4b D Φ := by
  intro l hne hl ε hε
  obtain ⟨B, hB⟩ := hlim l.length (List.length_pos_iff.2 hne) _ (hS l hne hl) ε hε
  refine ⟨B, fun x hx hBx => ?_⟩
  have e := hB x hx hBx
  rw [h l hne hl, h (l ++ [x]) (by simp)
    (valuesIn_append_cons.2 ⟨hx, hl, fun _ hz => absurd hz List.not_mem_nil⟩),
    sum_mapIdx_append_cons, List.length_append, List.length_singleton]
  simpa [add_comm] using e

/-- the hypothesis `hlim` of `SepForm.sP4b` for one outer function `g` for all sizes, sums in
`(0, ∞)` and inner functions that tend to 0.

* `n`: the number of AI players
* `D`: the set of values (implicit)
* `φ`: the inner functions (implicit)
* `g`: the outer function (implicit)
* `hg`: `g` is continuous on `(0, ∞)`
* `hφ0`: every `φ_i` is at least 0 on `D`
* `hφ`: every `φ_i` tends to 0 at `∞`

The result is that hypothesis, with `S = (0, ∞)` and `G_n = g`. -/
theorem lim_of_tendsto {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) (hφ0 : ∀ i, ∀ x ∈ D, 0 ≤ φ i x)
    (hφ : ∀ i, Filter.Tendsto (φ i) Filter.atTop (nhds 0)) :
    ∀ n, 0 < n → ∀ t ∈ Ioi (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ x ∈ D, B < x →
      |g (t + φ n x) - g t| < ε := by
  intro n _ t ht ε hε
  obtain ⟨η, hη, H⟩ := Metric.continuousOn_iff.1 hg t ht ε hε
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.1 (hφ n) η hη)
  refine ⟨B, fun x hx hBx => ?_⟩
  have e := hB x hBx.le
  rw [Real.dist_eq, sub_zero] at e
  have := H (t + φ n x) (mem_Ioi.2 (add_pos_of_pos_of_nonneg ht (hφ0 n x hx)))
    (by rw [Real.dist_eq, add_sub_cancel_left]; exact e)
  rwa [Real.dist_eq] at this

/-- **(sP5e) from the shift law**: if adding `d` to every value adds `κ d` to the aggregate, a
common discount factor keeps the order of any two aggregates.

* `D`: the set of values (implicit)
* `Φ`: the fleet functional (implicit)
* `κ`: the factor (implicit)
* `hsh`: `Φ (l + d) = Φ l + κ d` for every non-empty `l`, if `l` and `l + d` have their values in
  `D`

The result is `AxiomSP5e D Φ`. -/
theorem sP5e_of_shift {κ : ℝ}
    (hsh : ∀ l : List ℝ, l ≠ [] → ValuesIn D l → ∀ d : ℝ, ValuesIn D (l.map (· + d)) →
      Φ (l.map (· + d)) = Φ l + κ * d) : AxiomSP5e D Φ := by
  intro l l' d _ hne hne' hl hl' hld hld' hlt
  rw [hsh l hne hl d hld, hsh l' hne' hl' d hld']
  exact add_lt_add_left hlt _

/-- **(sP6a) for a separable functional**.

* `D`, `S`: the set of values, and a set that contains the sums (implicit)
* `Φ`, `G`, `φ`: as in `SepForm` (implicit)
* `h`: `Φ` is separable
* `hS`: the sums lie in `S`
* `hG`: every `G_n`, `n > 0`, is strictly decreasing on `S`
* `hφ`: a transfer of `δ > 0` from the value `v` of robot `j` to the value `u` of robot `i`, with
  `u + δ ≤ v − δ`, lowers the sum of the two terms

The result is `AxiomSP6a D Φ`. -/
theorem SepForm.sP6a (h : SepForm D Φ G φ)
    (hS : ∀ l : List ℝ, l ≠ [] → ValuesIn D l → (l.mapIdx φ).sum ∈ S)
    (hG : ∀ n, 0 < n → StrictAntiOn (G n) S)
    (hφ : ∀ i j : ℕ, i ≠ j → ∀ u ∈ D, ∀ v ∈ D, ∀ δ : ℝ, 0 < δ → u + δ ≤ v - δ →
      φ i (u + δ) + φ j (v - δ) < φ i u + φ j v) : AxiomSP6a D Φ := by
  rintro l l' hl hl' ⟨i, j, δ, hi, hj, hδ, hle, rfl⟩
  have hij : i ≠ j := by
    rintro rfl
    linarith
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne' : (l.set i (l.getD i 0 + δ)).set j (l.getD j 0 - δ) ≠ [] :=
    List.ne_nil_of_length_pos (by simpa using Nat.zero_lt_of_lt hi)
  rw [h l hne hl, h _ hne' hl', List.length_set, List.length_set]
  refine hG _ (by omega) (hS _ hne' hl') (hS l hne hl) ?_
  rw [sum_mapIdx_set_set φ _ _ l i j hi hj hij]
  have := hφ i j hij _ (hl _ (getD_mem_of_lt 0 l i hi)) _ (hl _ (getD_mem_of_lt 0 l j hj)) δ hδ hle
  linarith

/-- **(sP7a) for a separable functional**.

* `D`, `S`: the set of values, and a set that contains the sums (implicit)
* `Φ`, `G`, `φ`: as in `SepForm` (implicit)
* `x₁`, `x₂`: the two values (implicit)
* `h`: `Φ` is separable
* `hS`: the sums lie in `S`
* `hG`: every `G_n`, `n > 0`, is strictly decreasing on `S`
* `h₁`, `h₂`: `x₁` and `x₂` lie in `D`
* `h12`: `x₁ < x₂`
* `hφ`: the term of a robot at `x₁` is at least the sum of the terms of two robots at `x₂`
* `hφ0`: every `φ_i` is at least 0 on `D`

The result is `AxiomSP7a D Φ`, with the two values `x₁` and `x₂`. -/
theorem SepForm.sP7a {x₁ x₂ : ℝ} (h : SepForm D Φ G φ)
    (hS : ∀ l : List ℝ, l ≠ [] → ValuesIn D l → (l.mapIdx φ).sum ∈ S)
    (hG : ∀ n, 0 < n → StrictAntiOn (G n) S) (h₁ : x₁ ∈ D) (h₂ : x₂ ∈ D) (h12 : x₁ < x₂)
    (hφ : ∀ i j : ℕ, φ i x₂ + φ j x₂ ≤ φ i x₁) (hφ0 : ∀ i, ∀ x ∈ D, 0 ≤ φ i x) :
    AxiomSP7a D Φ := by
  refine ⟨x₁, h₁, x₂, h₂, h12, fun x₃ h₃ _ l i j hl hi hj hij ei ej => ?_⟩
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne' : (l.set i x₁).set j x₃ ≠ [] :=
    List.ne_nil_of_length_pos (by simpa using Nat.zero_lt_of_lt hi)
  have hl' : ValuesIn D ((l.set i x₁).set j x₃) := by
    intro x hx
    rcases List.mem_or_eq_of_mem_set hx with hx | rfl
    · rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      · exact hl x hx
      · exact h₁
    · exact h₃
  rw [h l hne hl, h _ hne' hl', List.length_set, List.length_set, not_lt]
  refine (hG _ (by omega)).antitoneOn (hS l hne hl) (hS _ hne' hl') ?_
  rw [sum_mapIdx_set_set φ _ _ l i j hi hj hij, ei, ej]
  linarith [hφ i j, hφ0 j x₃ h₃]

/-- **(sP8) for a separable functional**.

* `D`, `Φ`, `G`, `φ`: as in `SepForm` (implicit)
* `h`: `Φ` is separable
* `hG`: `x ↦ G_1(φ_0(x))` is additive on `D`

The result is `AxiomSP8 D Φ`. -/
theorem SepForm.sP8 (h : SepForm D Φ G φ)
    (hG : ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D → G 1 (φ 0 (x + y)) = G 1 (φ 0 x) + G 1 (φ 0 y)) :
    AxiomSP8 D Φ := by
  have one : ∀ x ∈ D, Φ [x] = G 1 (φ 0 x) := fun x hx => by
    rw [h [x] (List.cons_ne_nil _ _) fun z hz => by rw [List.mem_singleton.1 hz]; exact hx]
    simp
  intro x hx y hy hxy
  rw [one _ hxy, one x hx, one y hy, hG x hx y hy hxy]

end Steerability

end SafeAgents

import SafeAgents.Axiomatics.ClassicalProofs
import Trial.Steer.StrategicFleetAxioms

/-!
# Trial: the shift law of a fleet functional (plan task 4.5, part (A))

The steps with which `StrategicFleetNec.lean` derives the form of the fleet aggregate from the
axioms of `StrategicFleetAxioms.lean`; the functionals live on lists of arbitrary reals.

1. **One robot** (`sP8_linear`): (sP8) and monotonicity give `Φ [x] = κ x` with `κ > 0`.
2. **The shift law** `Φ (l + d) = Φ l + κ d` (`shift_of_compare`): the ordinal axiom (sP5n)
   gives this cardinal law once every size has fleets whose aggregate and whose shifted
   aggregate are known up to `ε`.  For the sum form these are one robot with further robots of
   very large steerability (`sP4b_exists_tail`).
3. **Continuity** (`abs_sub_le_of_nearList`): with monotonicity (`SPIncreasing.le_of_forall₂`)
   the shift law makes `Φ` continuous, so the continuity part of (sP2a) follows from the other
   axioms.
4. **From `[0, ∞)` to all reals** (`form_of_nonneg`): the shift law carries a form with
   exponentials from the lists with values at least 0 to all lists.

On the Round domain the individual powers lie in `[0, ∞)`, and there the ordinal axiom does not
give the cardinal one (`firstPRoundSum_indep_kink`); for values that range over all reals it does.
-/

namespace SafeAgents

namespace Steerability

open Set

variable {Φ : List ℝ → ℝ}

/-! ### One robot -/

/-- **One robot**: with (sP8) and monotonicity, `Φ [x] = κ x` with `κ > 0`.

* `Φ`: the fleet functional (implicit)
* `h2`: the monotonicity part of (sP2a) on all reals
* `h8`: (sP8) on all reals

The result is the existence of `κ > 0` with `Φ [x] = κ x` for every `x`. -/
theorem sP8_linear (h2 : SPIncreasing univ Φ) (h8 : AxiomSP8 univ Φ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x : ℝ, Φ [x] = κ * x := by
  obtain ⟨hκ, hlin⟩ := additive_strictMono_linear (fun x => Φ [x])
    (fun x y hxy => h2 [] [] x y (valuesIn_univ _) (valuesIn_univ _) (mem_univ _) (mem_univ _) hxy)
    (fun x y => h8 x (mem_univ _) y (mem_univ _) (mem_univ _))
  exact ⟨_, hκ, hlin⟩

/-! ### The shift law -/

/-- **Many robots of very large steerability** ((sP4b) used `n` times): behind the fleet `l₀` one
can put `n` robots such that the aggregate, and that of the fleets with `d` added to every value,
change by less than `ε`.

* `ε`: a number
* `Φ`: the fleet functional (implicit)
* `h4`: (sP4b) on all reals
* `l₀`: the first fleet (implicit)
* `h₀`: `l₀ ≠ []`
* `d`: the number added to every value
* `n`: the number of further robots

The result is, for every `ε > 0`, the existence of a list `Z` of length `n` with
`|Φ (l₀ ++ Z) − Φ l₀| < ε` and `|Φ ((l₀ ++ Z) + d) − Φ (l₀ + d)| < ε`. -/
theorem sP4b_exists_tail (h4 : AxiomSP4b univ Φ) {l₀ : List ℝ} (h₀ : l₀ ≠ []) (d : ℝ) (n : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ Z : List ℝ, Z.length = n ∧ |Φ (l₀ ++ Z) - Φ l₀| < ε ∧
      |Φ ((l₀ ++ Z).map (· + d)) - Φ (l₀.map (· + d))| < ε := by
  induction n with
  | zero => exact fun ε hε => ⟨[], rfl, by simpa using hε, by simpa using hε⟩
  | succ n ih =>
    intro ε hε
    obtain ⟨Z, hZ, h₁, h₂⟩ := ih (ε / 2) (half_pos hε)
    obtain ⟨B, hB⟩ := h4 (l₀ ++ Z) (by simp [h₀]) (valuesIn_univ _) (ε / 2) (half_pos hε)
    obtain ⟨B', hB'⟩ := h4 ((l₀ ++ Z).map (· + d)) (by simp [h₀]) (valuesIn_univ _) (ε / 2)
      (half_pos hε)
    obtain ⟨x, hx⟩ := exists_gt (max B (B' - d))
    have hxB : B < x := (le_max_left _ _).trans_lt hx
    have hxB' : B' < x + d := by
      have := (le_max_right B (B' - d)).trans_lt hx
      linarith
    have e₁ := hB x (mem_univ _) hxB
    have e₂ := hB' (x + d) (mem_univ _) hxB'
    refine ⟨Z ++ [x], by simp [hZ], ?_, ?_⟩
    · rw [← List.append_assoc]
      have := abs_sub_le (Φ (l₀ ++ Z ++ [x])) (Φ (l₀ ++ Z)) (Φ l₀)
      linarith
    · rw [← List.append_assoc, List.map_append (l₁ := l₀ ++ Z), List.map_singleton]
      have := abs_sub_le (Φ ((l₀ ++ Z).map (· + d) ++ [x + d])) (Φ ((l₀ ++ Z).map (· + d)))
        (Φ (l₀.map (· + d)))
      linarith

/-- **The shift law from the ordinal axiom (sP5n)**: if for every size `n`, every value `v`, every
`d` and every `ε > 0` some fleet `w` of size `n` has an aggregate within `ε` of `v` and, with `d`
added to every value, an aggregate within `ε` of `v + κ d`, then `Φ (l + d) = Φ l + κ d` for every
fleet `l`.  For `d < 0`, the fleets `w` for `v = Φ l ± 2ε` have aggregates above and below `Φ l`,
and (sP5n) keeps these two inequalities; for `d > 0` one shifts back.

* `Φ`: the fleet functional (implicit)
* `h5`: (sP5n) on all reals
* `κ`: the factor (implicit)
* `H`: the hypothesis on the fleets `w`
* `l`: the fleet
* `hl`: `l ≠ []`
* `d`: the number added to every value

The result is `Φ (l.map (· + d)) = Φ l + κ d`. -/
theorem shift_of_compare (h5 : AxiomSP5n univ Φ) {κ : ℝ}
    (H : ∀ n : ℕ, 0 < n → ∀ v d ε : ℝ, 0 < ε → ∃ w : List ℝ, w.length = n ∧ |Φ w - v| < ε ∧
      |Φ (w.map (· + d)) - (v + κ * d)| < ε)
    (l : List ℝ) (hl : l ≠ []) (d : ℝ) : Φ (l.map (· + d)) = Φ l + κ * d := by
  have neg : ∀ l : List ℝ, l ≠ [] → ∀ d : ℝ, d < 0 → Φ (l.map (· + d)) = Φ l + κ * d := by
    intro l hl d hd
    have hn : 0 < l.length := List.length_pos_iff.2 hl
    have up : ∀ ε : ℝ, 0 < ε → Φ (l.map (· + d)) < Φ l + κ * d + 3 * ε := by
      intro ε hε
      obtain ⟨w, hw, h₁, h₂⟩ := H l.length hn (Φ l + 2 * ε) d ε hε
      have hlt : Φ l < Φ w := by linarith [(abs_lt.1 h₁).1]
      have := h5 l w d hd hw.symm (valuesIn_univ _) (valuesIn_univ _) (valuesIn_univ _)
        (valuesIn_univ _) hlt
      linarith [(abs_lt.1 h₂).2]
    have down : ∀ ε : ℝ, 0 < ε → Φ l + κ * d - 3 * ε < Φ (l.map (· + d)) := by
      intro ε hε
      obtain ⟨w, hw, h₁, h₂⟩ := H l.length hn (Φ l - 2 * ε) d ε hε
      have hlt : Φ w < Φ l := by linarith [(abs_lt.1 h₁).2]
      have := h5 w l d hd hw (valuesIn_univ _) (valuesIn_univ _) (valuesIn_univ _)
        (valuesIn_univ _) hlt
      linarith [(abs_lt.1 h₂).1]
    refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
    · have := up ((Φ (l.map (· + d)) - (Φ l + κ * d)) / 3) (by linarith)
      linarith
    · have := down ((Φ l + κ * d - Φ (l.map (· + d))) / 3) (by linarith)
      linarith
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · exact neg l hl d hd
  · simp
  · have e := neg (l.map (· + d)) (by simpa using hl) (-d) (neg_neg_of_pos hd)
    rw [List.map_map, show ((· + -d) ∘ (· + d) : ℝ → ℝ) = id from
      funext fun x => add_neg_cancel_right x d, List.map_id] at e
    linarith

/-! ### Monotonicity and the shift law give continuity -/

/-- **Monotone in all values together**: if every value of `l'` is at least that of `l`, then
`Φ l ≤ Φ l'`.

* `D`: the set of values (implicit)
* `Φ`: the fleet functional (implicit)
* `h2`: the monotonicity part of (sP2a) on `D`
* `l`, `l'`: the two lists (implicit)
* `hl`: the values of `l` lie in `D`
* `hl'`: the values of `l'` lie in `D`
* `hle`: `l ≤ l'` entry by entry

The result is `Φ l ≤ Φ l'`. -/
theorem SPIncreasing.le_of_forall₂ {D : Set ℝ} (h2 : SPIncreasing D Φ) {l l' : List ℝ}
    (hl : ValuesIn D l) (hl' : ValuesIn D l') (hle : List.Forall₂ (· ≤ ·) l l') : Φ l ≤ Φ l' := by
  have key : ∀ p : List ℝ, ValuesIn D p → Φ (p ++ l) ≤ Φ (p ++ l') := by
    induction hle with
    | nil => exact fun p _ => le_rfl
    | @cons a b l l' hab _ ih =>
      intro p hp
      have ha : a ∈ D := hl a List.mem_cons_self
      have hb : b ∈ D := hl' b List.mem_cons_self
      have ht : ValuesIn D l := fun x hx => hl x (List.mem_cons_of_mem _ hx)
      have ht' : ValuesIn D l' := fun x hx => hl' x (List.mem_cons_of_mem _ hx)
      have h₁ : Φ (p ++ a :: l) ≤ Φ (p ++ b :: l) := by
        rcases hab.eq_or_lt with rfl | hab
        · exact le_rfl
        · exact (h2 p l a b hp ht ha hb hab).le
      have h₂ := ih ht ht' (p ++ [b]) fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact hp x hx
        · rw [List.mem_singleton.1 hx]; exact hb
      rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at h₂
      exact h₁.trans h₂
  exact key [] fun x hx => absurd hx List.not_mem_nil

/-- **Continuity from the shift law**: two fleets whose values differ by less than `δ` have
aggregates that differ by at most `κ δ`.

* `Φ`: the fleet functional (implicit)
* `h2`: the monotonicity part of (sP2a) on all reals
* `κ`: the factor (implicit)
* `hsh`: the shift law `Φ (l + d) = Φ l + κ d`
* `δ`: the tolerance (implicit)
* `l`, `l'`: the two lists (implicit)
* `hl`: `l ≠ []`
* `hn`: the values differ by less than `δ` (`NearList`)

The result is `|Φ l' − Φ l| ≤ κ δ`. -/
theorem abs_sub_le_of_nearList (h2 : SPIncreasing univ Φ) {κ : ℝ}
    (hsh : ∀ l : List ℝ, l ≠ [] → ∀ d : ℝ, Φ (l.map (· + d)) = Φ l + κ * d) {δ : ℝ}
    {l l' : List ℝ} (hl : l ≠ []) (hn : NearList δ l l') : |Φ l' - Φ l| ≤ κ * δ := by
  have up : List.Forall₂ (· ≤ ·) l' (l.map (· + δ)) := by
    clear hl
    induction hn with
    | nil => exact .nil
    | cons h _ ih => exact .cons (by linarith [(abs_lt.1 h).1]) ih
  have down : List.Forall₂ (· ≤ ·) (l.map (· + -δ)) l' := by
    clear hl up
    induction hn with
    | nil => exact .nil
    | cons h _ ih => exact .cons (by linarith [(abs_lt.1 h).2]) ih
  have h₁ := h2.le_of_forall₂ (valuesIn_univ _) (valuesIn_univ _) up
  have h₂ := h2.le_of_forall₂ (valuesIn_univ _) (valuesIn_univ _) down
  rw [hsh l hl] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

/-! ### From the values at least 0 to all values -/

/-- the sum of the exponentials with `c` added to every value.

* `ξ`: the rate
* `c`: the number added
* `l`: the list

The result is `∑ 2^(−ξ (x + c)) = 2^(−ξ c) ∑ 2^(−ξ x)`. -/
theorem sum_exp_shift (ξ c : ℝ) (l : List ℝ) :
    ((l.map (· + c)).map fun x => (2 : ℝ) ^ (-(ξ * x))).sum
      = (2 : ℝ) ^ (-(ξ * c)) * (l.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  rw [List.map_map, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  rw [Function.comp_apply, ← Real.rpow_add two_pos]
  congr 1
  ring

/-- the sum of the exponentials of a non-empty list is positive.

* `ξ`: the rate
* `l`: the list (implicit)
* `hl`: `l ≠ []`

The result is `0 < ∑ 2^(−ξ x)`. -/
theorem sum_exp_pos (ξ : ℝ) {l : List ℝ} (hl : l ≠ []) :
    0 < (l.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum :=
  List.sum_pos _ (fun y hy => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact Real.rpow_pos_of_pos two_pos _) (by simpa using hl)

/-- **From lists in `[0, ∞)` to all lists**: with the shift law, a form
`−κ' log₂(∑ 2^(−ξ x) / N)`, where `N` depends only on the size, holds for all lists once it holds
for the lists with values at least 0.

* `Φ`: the fleet functional (implicit)
* `κ`, `κ'`, `ξ`: the constants (implicit)
* `hsh`: the shift law `Φ (l + d) = Φ l + κ d`
* `N`: the divisor as a function of the size
* `hN`: `0 < N n` for `n > 0`
* `hκ`: `κ' ξ = κ`
* `h`: the form for the lists with values at least 0
* `l`: the list
* `hl`: `l ≠ []`

The result is `Φ l = −κ' log₂(∑ 2^(−ξ x) / N)`. -/
theorem form_of_nonneg {κ κ' ξ : ℝ}
    (hsh : ∀ l : List ℝ, l ≠ [] → ∀ d : ℝ, Φ (l.map (· + d)) = Φ l + κ * d) (N : ℕ → ℝ)
    (hN : ∀ n, 0 < n → 0 < N n) (hκ : κ' * ξ = κ)
    (h : ∀ l : List ℝ, l ≠ [] → (∀ x ∈ l, 0 ≤ x) →
      Φ l = -κ' * Real.logb 2 ((l.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / N l.length))
    (l : List ℝ) (hl : l ≠ []) :
    Φ l = -κ' * Real.logb 2 ((l.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / N l.length) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x ∈ l, 0 ≤ x + c := by
    refine ⟨(l.map abs).sum, fun x hx => ?_⟩
    have := List.single_le_sum (l := l.map abs)
      (fun y hy => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg z) |x|
      (List.mem_map.2 ⟨x, hx, rfl⟩)
    linarith [neg_abs_le x]
  have e := h (l.map (· + c)) (by simpa using hl) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hc x hx
  have hS := div_pos (sum_exp_pos ξ hl) (hN _ (List.length_pos_iff.2 hl))
  rw [hsh l hl, sum_exp_shift, List.length_map, mul_div_assoc,
    Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hS.ne',
    Real.logb_rpow two_pos (by norm_num), ← hκ] at e
  linarith

end Steerability

end SafeAgents

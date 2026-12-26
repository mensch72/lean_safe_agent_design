import SafeAgents.Core.Dist.FinDist
import SafeAgents.Axiomatics.ClassicalProofs

/-!
# Steps for the axioms on decision rules (plan task 3.2, ruling 71, question B2)

Lemmas behind the characterisations of the robot's decision rule from axioms. They speak of
finite weighted lists, of finite lists of numbers and of functions of one real variable only; the
axioms and the theorems on rules are in `SafeAgents/Power/DecisionAxioms.lean` and
`SafeAgents/Power/DecisionForms.lean`.

* **Finite lists**: the weights that a finite weighted list gives to the points of a list without
  repetitions add up to its mass (`FinDist.sum_map_toFinsupp`); the denotation of the list of a
  weight function (`FinDist.toFinsupp_ofFn`); a sum of positive weights is positive
  (`sum_map_pos_of_pos`); numbers with sum 1 whose ratios are those of given positive weights are
  the weights divided by their sum (`eq_div_sum_of_ratio`, the algebra of Luce's theorem).
* **Functional equations without continuity**: a monotone additive function on the line is linear
  (`additive_monotone_linear`); a positive antitone function whose ratios do not change under a
  common shift is a multiple of an exponential (`shiftRatio_exp`, on any set closed under adding
  numbers `t ≥ 0`); one whose ratios do not change under a common factor is a multiple of a power
  (`scaleRatio_rpow`, on the positive reals); one whose ratios change under neither is constant,
  without monotonicity (`scaleShift_const`).

**Status**: every result is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-! ### Finite lists -/

/-- The weights that a finite weighted list gives to the points of a list without repetitions
add up to its mass, if every charged point is in that list.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`: weights are added
* `d`: the weighted list
* `l`: a list of points
* `hl`: `l` lists no point twice
* `h`: every point that `d` charges is in `l`

The result is `∑_{a ∈ l} d.toFinsupp a = d.mass`, the sum over the list `l`. -/
theorem FinDist.sum_map_toFinsupp {K α : Type} [Semiring K] (d : FinDist K α) {l : List α}
    (hl : l.Nodup) (h : ∀ a, d.Charges a → a ∈ l) :
    (l.map fun a => d.toFinsupp a).sum = d.mass := by
  classical
  rw [← List.sum_toFinset _ hl, ← FinDist.mass_toFinsupp, Meas.mass, Finsupp.sum]
  exact (Finset.sum_subset
    (fun a ha => List.mem_toFinset.2 (h a (FinDist.charges_of_mem_support ha)))
    (fun a _ ha => Finsupp.notMem_support_iff.1 ha)).symm

/-- The denotation of the list of a weight function on a list without repetitions.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`: weights are added
* `l`: the listed points
* `hl`: `l` lists no point twice
* `f`: the weight function
* `a`: a listed point
* `ha`: `a` is in `l`

The result is `(ofFn l f).toFinsupp a = f a`. -/
theorem FinDist.toFinsupp_ofFn {K α : Type} [Semiring K] {l : List α} (hl : l.Nodup)
    (f : α → K) {a : α} (ha : a ∈ l) : (FinDist.ofFn l f).toFinsupp a = f a := by
  classical
  rw [FinDist.toFinsupp_apply, FinDist.weight_ofFn_nodup l hl, ite_eq_left ha]

/-- The sum of positive weights over a list that is not empty is positive.

* `A`: the points
* `l`: the list of points
* `hl`: `l` is not empty
* `w`: the weights
* `hw`: the weights are positive on `l`

The result is `0 < ∑_{a ∈ l} w a`. -/
theorem sum_map_pos_of_pos {A : Type} {l : List A} (hl : l ≠ []) {w : A → ℝ}
    (hw : ∀ a ∈ l, 0 < w a) : 0 < (l.map w).sum := by
  refine List.sum_pos _ (fun x hx => ?_) (fun h => hl (List.map_eq_nil_iff.1 h))
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  exact hw b hb

/-- **The algebra of Luce's theorem**: numbers `p a` on a list with sum 1, whose ratios are those
of positive weights `w a`, are the weights divided by their sum.

* `A`: the points
* `l`: the list of points
* `p`: the numbers
* `w`: the weights
* `hw`: the weights are positive on `l`
* `hsum`: the numbers add up to 1 over `l`
* `hr`: `p a / p b = w a / w b` for all `a`, `b` in `l`, multiplied out
* `a`: a point
* `ha`: `a` is in `l`

The result is `p a = w a / ∑_{b ∈ l} w b`. -/
theorem eq_div_sum_of_ratio {A : Type} {l : List A} {p w : A → ℝ} (hw : ∀ a ∈ l, 0 < w a)
    (hsum : (l.map p).sum = 1) (hr : ∀ a ∈ l, ∀ b ∈ l, p a * w b = p b * w a) {a : A}
    (ha : a ∈ l) : p a = w a / (l.map w).sum := by
  have hpos : 0 < (l.map w).sum := sum_map_pos_of_pos (List.ne_nil_of_mem ha) hw
  rw [eq_div_iff hpos.ne', ← List.sum_map_mul_left,
    List.map_congr_left (fun b hb => hr a ha b hb), List.sum_map_mul_right, hsum, one_mul]

/-! ### Functional equations -/

/-- A monotone additive function on the real line is linear with a slope that is not negative
(the weak form of `additive_strictMono_linear`).

* `g`: the function
* `hmono`: `g` is monotone
* `hadd`: `g (s + t) = g s + g t` for all real `s`, `t`

The result: `0 ≤ g 1`, and `g t = g 1 * t` for every real `t`. -/
theorem additive_monotone_linear (g : ℝ → ℝ) (hmono : Monotone g)
    (hadd : ∀ s t : ℝ, g (s + t) = g s + g t) : 0 ≤ g 1 ∧ ∀ t : ℝ, g t = g 1 * t := by
  have h := additive_strictMono_linear (fun t => g t + t) (hmono.add_strictMono strictMono_id)
    (fun s t => by rw [hadd]; ring)
  have h0 : g 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    linarith
  refine ⟨h0 ▸ hmono zero_le_one, fun t => ?_⟩
  have ht : g t + t = (g 1 + 1) * t := h.2 t
  linarith

/-- **Ratios that do not change under a common shift**: a positive antitone function on a set `D`
of reals that is closed under adding numbers `t ≥ 0` is a multiple of an exponential there, if
the ratio of two of its values does not change when the same `t` is added to both arguments. No
continuity is asked. The case `D = ℝ` serves the power law (through logarithms), the case
`D = (0, ∞)` the exponential rule.

* `D`: the set
* `hD`: `x + t ∈ D` for `x ∈ D` and `t ≥ 0`
* `v`: the function
* `hv`: `v` is positive on `D`
* `hanti`: `v` is antitone on `D`
* `hshift`: `v (x + t) / v (y + t) = v x / v y` for `x`, `y` in `D` and `t ≥ 0`, multiplied out
* `x₀`: a point
* `hx₀`: `x₀` is in `D`

The result: some `β ≥ 0` and `k > 0` with `v x = k e^(−β x)` for all `x` in `D`. -/
theorem shiftRatio_exp {D : Set ℝ} (hD : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → x + t ∈ D) {v : ℝ → ℝ}
    (hv : ∀ x ∈ D, 0 < v x) (hanti : AntitoneOn v D)
    (hshift : ∀ x ∈ D, ∀ y ∈ D, ∀ t : ℝ, 0 ≤ t → v (x + t) * v y = v (y + t) * v x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ D) :
    ∃ β k : ℝ, 0 ≤ β ∧ 0 < k ∧ ∀ x ∈ D, v x = k * Real.exp (-(β * x)) := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, ∀ x, u x = Real.log (v x) := ⟨_, fun _ => rfl⟩
  have hlog : ∀ x ∈ D, ∀ y ∈ D, ∀ t : ℝ, 0 ≤ t → u (x + t) + u y = u (y + t) + u x := by
    intro x hx y hy t ht
    have h := congrArg Real.log (hshift x hx y hy t ht)
    rwa [Real.log_mul (hv _ (hD x hx t ht)).ne' (hv y hy).ne',
      Real.log_mul (hv _ (hD y hy t ht)).ne' (hv x hx).ne', ← hu, ← hu, ← hu, ← hu] at h
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ t, g t = u (x₀ + |t| + t) - u (x₀ + |t|) :=
    ⟨_, fun _ => rfl⟩
  have hbase : ∀ t : ℝ, x₀ + |t| ∈ D := fun t => hD x₀ hx₀ _ (abs_nonneg t)
  have hstep : ∀ x ∈ D, ∀ t : ℝ, x + t ∈ D → u (x + t) - u x = g t := by
    intro x hx t hxt
    have hbt : x₀ + |t| + t ∈ D := by
      rw [add_assoc]
      exact hD x₀ hx₀ _ (by linarith [neg_abs_le t])
    rw [hg]
    rcases le_total 0 t with ht | ht
    · have := hlog x hx _ (hbase t) t ht
      linarith
    · have := hlog (x + t) hxt _ hbt (-t) (by linarith)
      rw [add_neg_cancel_right, add_neg_cancel_right] at this
      linarith
  have hadd : ∀ s t, g (s + t) = g s + g t := by
    intro s t
    have hx : x₀ + |t| + |s| ∈ D := hD _ (hbase t) _ (abs_nonneg s)
    have hxs : x₀ + |t| + |s| + s ∈ D := by
      rw [add_assoc]
      exact hD _ (hbase t) _ (by linarith [neg_abs_le s])
    have hxst : x₀ + |t| + |s| + s + t ∈ D := by
      have e : x₀ + |t| + |s| + s + t = x₀ + (|t| + t + (|s| + s)) := by ring
      rw [e]
      exact hD x₀ hx₀ _ (by linarith [neg_abs_le s, neg_abs_le t])
    have h1 := hstep _ hx s hxs
    have h2 := hstep _ hxs t hxst
    have h3 := hstep _ hx (s + t) (by rw [← add_assoc]; exact hxst)
    rw [← add_assoc] at h3
    linarith
  have hneg : ∀ r, 0 ≤ r → g r ≤ 0 := by
    intro r hr
    have hr' := hD x₀ hx₀ r hr
    have h := hstep x₀ hx₀ r hr'
    have h' := Real.log_le_log (hv _ hr') (hanti hx₀ hr' (by linarith))
    rw [← hu, ← hu] at h'
    linarith
  obtain ⟨hβ, hlin⟩ := additive_monotone_linear (fun t => -g t)
    (fun s t hst => by
      have h := hadd s (t - s)
      have h' := hneg (t - s) (by linarith)
      rw [add_sub_cancel] at h
      show -g s ≤ -g t
      linarith)
    (fun s t => by
      show -g (s + t) = -g s + -g t
      rw [hadd]
      ring)
  refine ⟨-g 1, Real.exp (u x₀ + -g 1 * x₀), hβ, Real.exp_pos _, fun x hx => ?_⟩
  have h := hstep x₀ hx₀ (x - x₀) (by rw [add_sub_cancel]; exact hx)
  rw [add_sub_cancel] at h
  have h2 : -g (x - x₀) = -g 1 * (x - x₀) := hlin (x - x₀)
  rw [← Real.exp_add, ← Real.exp_log (hv x hx), ← hu]
  congr 1
  linarith

/-- **Ratios that do not change under a common factor**: a positive antitone function on the
positive reals is a multiple of a power, if the ratio of two of its values does not change when
both arguments are multiplied by the same positive number. No continuity is asked.

* `v`: the function
* `hv`: `v` is positive on the positive reals
* `hanti`: `v` is antitone there
* `hscale`: `v (s x) / v (s y) = v x / v y` for positive `x`, `y`, `s`, multiplied out

The result: some `β ≥ 0` and `k > 0` with `v x = k x^(−β)` for all `x > 0`. -/
theorem scaleRatio_rpow {v : ℝ → ℝ} (hv : ∀ x, 0 < x → 0 < v x)
    (hanti : ∀ x y, 0 < x → x ≤ y → v y ≤ v x)
    (hscale : ∀ x y s : ℝ, 0 < x → 0 < y → 0 < s → v (s * x) * v y = v (s * y) * v x) :
    ∃ β k : ℝ, 0 ≤ β ∧ 0 < k ∧ ∀ x, 0 < x → v x = k * x ^ (-β) := by
  obtain ⟨β, k, hβ, hk, h⟩ := shiftRatio_exp (D := Set.univ) (fun _ _ _ _ => trivial)
    (v := fun t => v (Real.exp t)) (fun x _ => hv _ (Real.exp_pos x))
    (fun x _ y _ hxy => hanti _ _ (Real.exp_pos x) (Real.exp_le_exp.2 hxy))
    (fun x _ y _ t _ => by
      have h := hscale _ _ _ (Real.exp_pos x) (Real.exp_pos y) (Real.exp_pos t)
      rwa [← Real.exp_add, ← Real.exp_add, add_comm t x, add_comm t y] at h)
    (x₀ := 0) trivial
  refine ⟨β, k, hβ, hk, fun x hx => ?_⟩
  have h' : v (Real.exp (Real.log x)) = k * Real.exp (-(β * Real.log x)) := h (Real.log x) trivial
  rw [Real.exp_log hx] at h'
  rw [h', Real.rpow_def_of_pos hx]
  congr 2
  ring

/-- **Ratios that change neither under a common factor nor under a common summand**: a positive
function on the positive reals with both properties is constant. Neither monotonicity nor
continuity is asked.

* `x`: a number
* `v`: the function
* `hv`: `v` is positive on the positive reals
* `hscale`: `v (s x) / v (s y) = v x / v y` for positive `x`, `y`, `s`, multiplied out
* `hshift`: `v (x + t) / v (y + t) = v x / v y` for positive `x`, `y`, `t`, multiplied out

The result: `v x = v 1` for all `x > 0`. -/
theorem scaleShift_const {v : ℝ → ℝ} (hv : ∀ x, 0 < x → 0 < v x)
    (hscale : ∀ x y s : ℝ, 0 < x → 0 < y → 0 < s → v (s * x) * v y = v (s * y) * v x)
    (hshift : ∀ x y t : ℝ, 0 < x → 0 < y → 0 < t → v (x + t) * v y = v (y + t) * v x) :
    ∀ x, 0 < x → v x = v 1 := by
  -- above 1 the function is constant
  have hbig : ∀ c t : ℝ, 0 < c → 0 < t → v (1 + t / c) = v (1 + t) := by
    intro c t hc ht
    have h1 := hshift c 1 t hc one_pos ht
    have h2 := hscale (1 + t / c) 1 c (by positivity) one_pos hc
    have e : c * (1 + t / c) = c + t := by field_simp
    rw [e, mul_one, h1] at h2
    exact mul_right_cancel₀ (hv c hc).ne' (by rw [h2]; ring)
  have habove : ∀ x, 1 < x → v x = v 2 := by
    intro x hx
    have h := hbig (1 / (x - 1)) 1 (by have := sub_pos.2 hx; positivity) one_pos
    have e : 1 + 1 / (1 / (x - 1)) = x := by rw [one_div_one_div]; ring
    rw [e] at h
    rw [h]
    norm_num
  have h2 : v 2 = v 1 := by
    have h := hscale 2 1 2 two_pos one_pos two_pos
    rw [habove (2 * 2) (by norm_num), mul_one] at h
    exact (mul_left_cancel₀ (hv 2 two_pos).ne' h).symm
  intro x hx
  rcases lt_trichotomy x 1 with h | h | h
  · have h' := hscale x 1 (1 / x) hx one_pos (by positivity)
    rw [one_div_mul_cancel hx.ne', mul_one, habove (1 / x) (one_lt_one_div hx h), h2] at h'
    exact (mul_left_cancel₀ (hv 1 one_pos).ne' h').symm
  · rw [h]
  · rw [habove x h, h2]

end SafeAgents

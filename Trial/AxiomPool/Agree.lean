import Trial.AxiomPool.Compare
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# When the three orders agree, and two inequalities (trial, for review)

* `Same L L'`: two metrics give the same number for every probability law on courses and every
  population with somebody in it.
* **`thc_same_htc`**: for `ξ = η` it makes no difference whether one adds up first over the humans
  or first over time. **`thc_same_tch`**: for `ξ = θ` it makes no difference whether one adds up
  first over the humans or first over chance. So for `ξ = η = θ` the three orders are one metric
  (`tch_same_htc`); for the metric of the published note, where `θ = η`, this is the case `ξ = η`.
* `LivesSure p L`: without chance `L` goes through the lives, `−(1/ξ) log₂ ∑ ω 2^(−ξ L_x)` with the
  long-term power `L_x` of each life. The two orders that begin with time are so for all numbers,
  and `humansTimeChance` is so for `ξ = η`.
* `transfer_lt`: moving power from humans with more to humans with less, so that the total stays,
  lowers `∑ ω 2^(−ξ x)`. `spread_lt`: of two pairs with the same sum the one further apart has the
  larger sum of a strictly convex function.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Same`, `LivesSure`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type}

/-! ### Two metrics that agree -/

/-- **Two metrics agree** on every probability law on courses without negative times and every
population with somebody in it.

* `L`, `L'`: the metrics

The result is a proposition. -/
def Same (L L' : LongMetric) : Prop := ∀ (S : Type) (μ : Prospect S) (m : Population (S → ℝ)),
  μ.Ok → Peopled m → L S μ m = L' S μ m

/-- agreement can be read in both directions.

* `L`, `L'`: the metrics (implicit)
* `h`: they agree

The result is `Same L' L`. -/
theorem Same.symm {L L' : LongMetric} (h : Same L L') : Same L' L :=
  fun S μ m hμ hm => (h S μ m hμ hm).symm

/-- agreement with one metric.

* `L`, `L'`, `L''`: the metrics (implicit)
* `h`, `h'`: the first agrees with the second, the second with the third

The result is `Same L L''`. -/
theorem Same.trans {L L' L'' : LongMetric} (h : Same L L') (h' : Same L' L'') : Same L L'' :=
  fun S μ m hμ hm => (h S μ m hμ hm).trans (h' S μ m hμ hm)

/-- the total of the powerlessness of all situations is the powerlessness of the summed-up lives.

* `S`: the situations (implicit)
* `hc`: `c.Ok`
* `p`: the numbers
* `c`: the course (implicit), `hc`: no time is negative
* `m`: the population of lives

The result is the equality, with the exponent `η` for both steps. -/
theorem total_aggLow (p : Exps) {c : Course S} (hc : c.Ok) (m : Population (S → ℝ)) :
    (c.total p.r p.κ fun s => aggLow p.η (profile m s)) =
      aggLow p.η (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c)) := by
  induction m using Multiset.induction_on with
  | empty => exact (total_const 0 c).trans (mul_zero _)
  | cons q m ih =>
    have e : ∀ s, aggLow p.η (profile (q ::ₘ m) s) =
        q.1 * lowOf p.η (q.2 s) + aggLow p.η (profile m s) := fun s => by
      rw [profile, Multiset.map_cons, aggLow_cons]
      rfl
    rw [funext e, total_add, total_mul, ih, Multiset.map_cons, aggLow_cons,
      lowOf_overTime p q.2 hc]

/-- the expected powerlessness is the powerlessness of the summed-up prospects.

* `hξ`, `hμ`: `ξ ≠ 0`; `μ.IsProb`
* `Ω`, `X`: the outcomes, and what a human can have (implicit)
* `ξ`: the exponent (implicit), `hξ`: not 0
* `μ`: the law (implicit), `hμ`: a probability law
* `f`: a power for each `X` and each outcome
* `n`: the population

The result is the equality, with the exponent `ξ` for both steps. -/
theorem expect_aggLow {Ω X : Type} {ξ : ℝ} (hξ : ξ ≠ 0) {μ : Meas ℝ Ω} (hμ : μ.IsProb)
    (f : X → Ω → ℝ) (n : Population X) :
    (Meas.expect μ fun c => aggLow ξ (n.map fun q => (q.1, f q.2 c))) =
      aggLow ξ (n.map fun q => (q.1, overChance ξ μ (f q.2))) := by
  induction n using Multiset.induction_on with
  | empty => exact (expect_const μ (0 : ℝ)).trans (mul_zero _)
  | cons q n ih =>
    have e : ∀ c, aggLow ξ ((q ::ₘ n).map fun q => (q.1, f q.2 c)) =
        q.1 • lowOf ξ (f q.2 c) + aggLow ξ (n.map fun q => (q.1, f q.2 c)) := fun c => by
      rw [Multiset.map_cons, aggLow_cons]
      rfl
    rw [funext e, Meas.expect_add_fun, Meas.expect_smul_fun, ih, Multiset.map_cons, aggLow_cons,
      lowOf_overChance hξ hμ, smul_eq_mul]

/-- **For `ξ = η` the order of humans and time does not matter.**

* `p`: the numbers (implicit)
* `h`: the exponents over humans and over time agree

The result: `timeHumansChance` and `humansTimeChance` agree. -/
theorem thc_same_htc {p : Exps} (h : p.ξ = p.η) : Same (timeHumansChance p) (humansTimeChance p) :=
  fun S μ m hμ hm => overChance_congr fun c hc => by
    have hc := hμ.timed c hc
    refine lowOf_inj p.η_pos.ne' ?_
    rw [h, lowOf_overHumans p.η_pos.ne' (hm.map fun x : S → ℝ => overTime p.η p.r p.κ x c),
      lowOf_overTime p _ hc, ← total_aggLow p hc]
    exact congrArg (fun y => Course.total p.r p.κ y c)
      (funext fun s => (lowOf_overHumans p.η_pos.ne' (hm.at s)).symm)

/-- **For `ξ = θ` the order of humans and chance does not matter.**

* `p`: the numbers (implicit)
* `h`: the exponents over humans and over chance agree

The result: `timeHumansChance` and `timeChanceHumans` agree. -/
theorem thc_same_tch {p : Exps} (h : p.ξ = p.θ) : Same (timeHumansChance p) (timeChanceHumans p) :=
  fun S μ m hμ hm => by
    refine lowOf_inj p.θ_pos.ne' ?_
    rw [timeHumansChance, timeChanceHumans, h, lowOf_overHumans p.θ_pos.ne'
      (hm.map fun x : S → ℝ => overChance p.θ μ (overTime p.η p.r p.κ x)),
      lowOf_overChance p.θ_pos.ne' hμ.prob,
      ← expect_aggLow p.θ_pos.ne' hμ.prob fun x : S → ℝ => overTime p.η p.r p.κ x]
    exact Meas.expect_congr fun c _ => lowOf_overHumans p.θ_pos.ne'
      (hm.map fun x : S → ℝ => overTime p.η p.r p.κ x c)

/-- **For `ξ = η = θ` the three orders are one metric.**

* `p`: the numbers (implicit)
* `h`, `h'`: the exponent over the humans is that over time, and that over chance

The result: `timeChanceHumans` and `humansTimeChance` agree. -/
theorem tch_same_htc {p : Exps} (h : p.ξ = p.η) (h' : p.ξ = p.θ) :
    Same (timeChanceHumans p) (humansTimeChance p) := (thc_same_tch h').symm.trans (thc_same_htc h)

/-! ### Without chance through the lives -/

/-- **Without chance the metric goes through the lives**: first the long-term power of each life,
then the step over the humans.

* `p`: the numbers
* `L`: the metric

The result is a proposition. -/
def LivesSure (p : Exps) (L : LongMetric) : Prop :=
  ∀ (S : Type) (c : Course S) (m : Population (S → ℝ)), c.Ok → Peopled m →
    L S (Meas.pure c) m = overHumans p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c))

/-- first over time, then over the humans: through the lives.

* `p`: the numbers

The result is `LivesSure`. -/
theorem thc_livesSure (p : Exps) : LivesSure p (timeHumansChance p) :=
  fun _ _ _ _ _ => overChance_pure p.θ_pos.ne' _ _

/-- first over time, then over chance: without chance through the lives.

* `p`: the numbers

The result is `LivesSure`. -/
theorem tch_livesSure (p : Exps) : LivesSure p (timeChanceHumans p) := fun _ _ _ _ _ => by
  simp only [timeChanceHumans, overChance_pure p.θ_pos.ne']

/-- first over the humans, for `ξ = η`: without chance through the lives.

* `p`: the numbers (implicit)
* `h`: the exponents over humans and over time agree

The result is `LivesSure`. -/
theorem htc_livesSure {p : Exps} (h : p.ξ = p.η) : LivesSure p (humansTimeChance p) :=
  fun S c m hc hm => (thc_same_htc h S _ m (pure_ok hc) hm).symm.trans (thc_livesSure p S c m hc hm)

/-- a human's own long-term power, for a metric that goes through the lives.

* `S`: the situations (implicit)
* `hc`: `c.Ok`
* `p`, `L`: the numbers and the metric (implicit)
* `h`: without chance it goes through the lives
* `c`: the course (implicit), `hc`: no time is negative
* `x`: the life

The result is the step over time. -/
theorem LivesSure.alone {p : Exps} {L : LongMetric} (h : LivesSure p L) {c : Course S} (hc : c.Ok)
    (x : S → ℝ) : alone L (Meas.pure c) x = overTime p.η p.r p.κ x c :=
  (h S c _ hc (peopled_cons one_pos x posNumbers_zero)).trans (aggOf_one p.ξ_pos.ne' _)

/-- a human's own long-term power without chance, for first over the humans.

* `S`: the situations (implicit)
* `p`: the numbers
* `c`, `x`: the course and the life

The result is the step over time, whatever the exponents are. -/
theorem alone_htc_sure (p : Exps) (c : Course S) (x : S → ℝ) :
    alone (humansTimeChance p) (Meas.pure c) x = overTime p.η p.r p.κ x c :=
  (single_htc p _ x).trans (overChance_pure p.θ_pos.ne' _ _)

/-- without chance the value of a metric that goes through the lives, compared for two populations.

* `S`: the situations (implicit)
* `hc`, `hm`, `hm'`: `c.Ok`; `Pool.Peopled m`; `Pool.Peopled m'`
* `p`, `L`: the numbers and the metric (implicit)
* `h`: without chance it goes through the lives
* `c`: the course (implicit), `hc`: no time is negative
* `m`, `m'`: two populations of lives (implicit), `hm`, `hm'`: somebody is in each

The result: the first has less power exactly if its lives have more powerlessness. -/
theorem LivesSure.lt {p : Exps} {L : LongMetric} (h : LivesSure p L) {c : Course S} (hc : c.Ok)
    {m m' : Population (S → ℝ)} (hm : Peopled m) (hm' : Peopled m') :
    L S (Meas.pure c) m < L S (Meas.pure c) m' ↔
      aggLow p.ξ (m'.map fun q => (q.1, overTime p.η p.r p.κ q.2 c)) <
        aggLow p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 c)) := by
  rw [h S c m hc hm, h S c m' hc hm']
  exact overHumans_lt p.ξ_pos (hm.map fun x : S → ℝ => overTime p.η p.r p.κ x c)
    (hm'.map fun x : S → ℝ => overTime p.η p.r p.κ x c)

/-! ### Two inequalities -/

/-- the powerlessness of a power, compared with its tangent at 0.

* `ξ`, `t`: the exponent and the power (`t` implicit)
* `h`: neither is 0

The result is `1 − ξ t ln 2 < 2^(−ξ t)`. -/
theorem one_sub_lt_lowOf (ξ : ℝ) {t : ℝ} (h : ξ * t ≠ 0) :
    1 - Real.log 2 * (ξ * t) < lowOf ξ t := by
  have h1 := Real.add_one_lt_exp (x := Real.log 2 * -(ξ * t))
    (mul_ne_zero (Real.log_pos one_lt_two).ne' (neg_ne_zero.2 h))
  rw [lowOf, Real.rpow_def_of_pos two_pos]
  linarith

/-- **A transfer from more to less power lowers powerlessness.** From each of `a` humans with the
power `x` the amount `δa` is taken, and each of `b` humans with the power `y` gets `δb`.

* `hξ`, `ha`, `hb`, `hδa`: `0 < ξ`; `0 < a`; `0 < b`; `0 < δa`
* `hδb`: `0 < δb`
* `ξ`: the exponent (implicit), `hξ`: positive
* `a`, `b`: the numbers of humans (implicit), `ha`, `hb`: positive
* `δa`, `δb`: the amounts (implicit), `hδa`, `hδb`: positive
* `x`, `y`: the powers before (implicit)
* `h`: as much is taken as is given
* `hxy`: those who give do not end below those who get

The result: `∑ ω 2^(−ξ x)` is smaller afterwards. -/
theorem transfer_lt {ξ a b δa δb x y : ℝ} (hξ : 0 < ξ) (ha : 0 < a) (hb : 0 < b) (hδa : 0 < δa)
    (hδb : 0 < δb) (h : a * δa = b * δb) (hxy : y + δb ≤ x - δa) :
    a * lowOf ξ (x - δa) + b * lowOf ξ (y + δb) < a * lowOf ξ x + b * lowOf ξ y := by
  have hA := lowOf_pos ξ (x - δa)
  have hB := lowOf_pos ξ (y + δb)
  have hAB := (lowOf_le hξ).2 hxy
  have ex : lowOf ξ x = lowOf ξ (x - δa) * lowOf ξ δa := by rw [← lowOf_add, sub_add_cancel]
  have ey : lowOf ξ y = lowOf ξ (y + δb) * lowOf ξ (-δb) := by
    rw [← lowOf_add, add_neg_cancel_right]
  have h1 := mul_lt_mul_of_pos_left (one_sub_lt_lowOf ξ (mul_pos hξ hδa).ne') (mul_pos ha hA)
  have h2 := mul_lt_mul_of_pos_left
    (one_sub_lt_lowOf ξ (mul_ne_zero hξ.ne' (neg_ne_zero.2 hδb.ne'))) (mul_pos hb hB)
  have h3 : 0 ≤ Real.log 2 * ξ * (a * δa) * (lowOf ξ (y + δb) - lowOf ξ (x - δa)) :=
    mul_nonneg (mul_pos (mul_pos (Real.log_pos one_lt_two) hξ) (mul_pos ha hδa)).le
      (sub_nonneg.2 hAB)
  have h4 : Real.log 2 * ξ * (a * δa) * lowOf ξ (y + δb) =
      Real.log 2 * ξ * (b * δb) * lowOf ξ (y + δb) := by rw [h]
  rw [ex, ey]
  linarith

/-- **Further apart is more, for a strictly convex function.**

* `b`, `c`: a number (implicit)
* `hφ`: `StrictConvexOn ℝ (Set.Ici 0) φ`
* `φ`: the function (implicit), `hφ`: strictly convex on the numbers that are not negative
* `a`, `d`: the outer pair, `b`, `c`: the inner pair (implicit)
* `ha`: `a` is not negative
* `hb`, `hc`: `b` and `c` are above `a`
* `h`: both pairs have the same sum

The result is `φ b + φ c < φ a + φ d`. -/
theorem spread_lt {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ (Set.Ici 0) φ) {a b c d : ℝ} (ha : 0 ≤ a)
    (hb : a < b) (hc : a < c) (h : a + d = b + c) : φ b + φ c < φ a + φ d := by
  have h0 : 0 < d - a := by linarith
  have hd : d ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by linarith)
  have hs : (c - a) / (d - a) + (b - a) / (d - a) = 1 := by
    rw [← add_div]; exact (div_eq_one_iff_eq h0.ne').2 (by linarith)
  have hs' : (b - a) / (d - a) + (c - a) / (d - a) = 1 := by rw [add_comm]; exact hs
  have key : ∀ u v : ℝ, a + d = u + v → ((v - a) / (d - a)) • a + ((u - a) / (d - a)) • d = u :=
    fun u v h => by
      obtain rfl : v = a + d - u := by linarith
      simp only [smul_eq_mul]
      field_simp
      ring
  have h1 := hφ.2 (Set.mem_Ici.2 ha) hd (by linarith : a < d).ne (div_pos (sub_pos.2 hc) h0)
    (div_pos (sub_pos.2 hb) h0) hs
  have h2 := hφ.2 (Set.mem_Ici.2 ha) hd (by linarith : a < d).ne (div_pos (sub_pos.2 hb) h0)
    (div_pos (sub_pos.2 hc) h0) hs'
  rw [key b c h] at h1
  rw [key c b (h.trans (add_comm b c))] at h2
  simp only [smul_eq_mul] at h1 h2
  have h3 : ((c - a) / (d - a) + (b - a) / (d - a)) * (φ a + φ d) = φ a + φ d := by
    rw [hs, one_mul]
  linarith

end Pool

end SafeAgents

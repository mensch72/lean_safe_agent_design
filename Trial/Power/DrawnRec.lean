import SafeAgents.Core.Linear
import Mathlib.Probability.Independence.Integration

/-!
# Linear recursions with randomly drawn coefficients

Tool for `Trial/Power/RefineRandom.lean` and `Trial/Power/RefineRandomMean.lean`: a count on an
acyclic model whose terms are drawn at random.

* `DrawnRec`: at a state `x` the value is `const x`, plus a mean of later values under a fixed law,
  plus a sum over finitely many moves of a coefficient, which may be drawn, times the value at the
  landing of the move. `value_eq` is this equation.
* **Limits** (`tendsto_value`): if every coefficient converges for almost every draw, so does the
  value, to the value with the limits as coefficients. No independence is needed.
* **Means** (`integral_value`): if the draws at different states are independent, the mean of the
  value is the value with the mean coefficients. The coefficients at one state may depend on each
  other. Without independence between states this is false (`shared_draw`).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SafeAgents

/-! ### Recursions with drawn coefficients -/

/-- **A linear recursion in which some coefficients are drawn at random.** At `x` the value is
`const x`, plus the mean of the later values under the fixed law `base x`, plus the sum over the
moves `j ∈ moves x` of a coefficient `t j`, which may be drawn, times the value at `dst j`.

* `X`: the states
* `J`: the moves

The result is the type of such recursions; the coefficients are given separately. -/
structure DrawnRec (X J : Type) where
  /-- a rank that every step lowers -/
  rank : X → ℕ
  /-- the constant at each state -/
  const : X → ℝ
  /-- the fixed part of the row of each state -/
  base : X → Meas ℝ X
  /-- the moves with drawn coefficients -/
  moves : X → Finset J
  /-- the state to which a move leads -/
  dst : J → X

namespace DrawnRec

variable {X J : Type}

/-- Every step lowers the rank.

* `X`, `J`: the states and the moves (implicit)
* `R`: the recursion

The result is a proposition with two parts. -/
structure Ok (R : DrawnRec X J) : Prop where
  /-- under the fixed part -/
  base_lt : ∀ x, ∀ y ∈ (R.base x).support, R.rank y < R.rank x
  /-- by a move -/
  dst_lt : ∀ x, ∀ j ∈ R.moves x, R.rank (R.dst j) < R.rank x

/-- The rows of the recursion for given coefficients.

* `X`, `J`: the states and the moves (implicit)
* `R`: the recursion
* `t`: the coefficients

The result is a kernel. -/
noncomputable def kern (R : DrawnRec X J) (t : J → ℝ) : Kern ℝ X X := fun x =>
  R.base x + ∑ j ∈ R.moves x, t j • Meas.pure (R.dst j)

/-- The values for given coefficients.

* `X`, `J`: the states and the moves (implicit)
* `R`: the recursion
* `t`: the coefficients

The result is the solution of the recursion. -/
noncomputable def value (R : DrawnRec X J) (t : J → ℝ) : X → ℝ :=
  linSolve R.rank R.const (R.kern t)

variable {R : DrawnRec X J}

/-- Every row leads to states of lower rank.

* `X`, `J`, `R`: the recursion (implicit)
* `hR`: every step lowers the rank
* `t`: the coefficients

The result is `RankDecreasing R.rank (R.kern t)`. -/
theorem rankDecreasing (hR : R.Ok) (t : J → ℝ) : RankDecreasing R.rank (R.kern t) := by
  classical
  intro x y hy
  rcases Finset.mem_union.1 (Finsupp.support_add hy) with h | h
  · exact hR.base_lt x y h
  · obtain ⟨j, hj, hy'⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
    have h1 := Finsupp.support_single_subset (Finsupp.support_smul hy')
    rw [Finset.mem_singleton.1 h1]
    exact hR.dst_lt x j hj

/-- The equation of the values.

* `X`, `J`, `R`: the recursion (implicit)
* `hR`: every step lowers the rank
* `t`: the coefficients
* `x`: a state

The result is an equality. -/
theorem value_eq (hR : R.Ok) (t : J → ℝ) (x : X) :
    R.value t x = R.const x + (R.base x).expect (R.value t) +
      ∑ j ∈ R.moves x, t j * R.value t (R.dst j) := by
  classical
  rw [value, linSolve_eq (rankDecreasing hR t), ← value, kern, Meas.expect_add, add_assoc]
  congr 2
  have hsum : ∀ s : Finset J,
      (∑ j ∈ s, t j • Meas.pure (R.dst j) : Meas ℝ X).expect (R.value t) =
        ∑ j ∈ s, t j * R.value t (R.dst j) := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, Meas.expect_zero]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Meas.expect_add, ih, Meas.expect_smul,
        Meas.expect_pure, smul_eq_mul]
  exact hsum _

/-- **If each coefficient tends to a number almost surely, so does each value.** The coefficients
of different moves may depend on each other in any way.

* `X`, `J`, `R`: the recursion (implicit)
* `hR`: every step lowers the rank
* `Ω`, `[MeasurableSpace Ω]`, `μ`: the chances (implicit)
* `I`, `l`: an index and the way in which it moves on (implicit)
* `t`, `t'`: the drawn coefficients and their limits (implicit)
* `ht`: the convergence of each coefficient
* `x`: a state

The result is the convergence of the value at `x`, almost surely. -/
theorem tendsto_value (hR : R.Ok) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {I : Type*}
    {l : Filter I} {t : I → J → Ω → ℝ} {t' : J → ℝ}
    (ht : ∀ j, ∀ᵐ ω ∂μ, Tendsto (fun n => t n j ω) l (𝓝 (t' j))) (x : X) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => R.value (fun j => t n j ω) x) l (𝓝 (R.value t' x)) := by
  induction hn : R.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    have h1 : ∀ᵐ ω ∂μ, ∀ y ∈ (R.base x).support,
        Tendsto (fun n => R.value (fun j => t n j ω) y) l (𝓝 (R.value t' y)) :=
      (eventually_all_finset _).2 fun y hy => ih _ (hR.base_lt x y hy) y rfl
    have h2 : ∀ᵐ ω ∂μ, ∀ j ∈ R.moves x,
        Tendsto (fun n => R.value (fun j => t n j ω) (R.dst j)) l (𝓝 (R.value t' (R.dst j))) :=
      (eventually_all_finset _).2 fun j hj => ih _ (hR.dst_lt x j hj) _ rfl
    have h3 : ∀ᵐ ω ∂μ, ∀ j ∈ R.moves x, Tendsto (fun n => t n j ω) l (𝓝 (t' j)) :=
      (eventually_all_finset _).2 fun j _ => ht j
    filter_upwards [h1, h2, h3] with ω k1 k2 k3
    refine Tendsto.congr (fun n => (value_eq hR _ x).symm) ?_
    rw [value_eq hR]
    refine (tendsto_const_nhds.add ?_).add ?_
    · exact tendsto_finsetSum _ fun y hy => (k1 y hy).const_smul _
    · exact tendsto_finsetSum _ fun j hj => (k3 j hj).mul (k2 j hj)

/-- **The mean of the values has the mean coefficients**, if the draws at different states are
independent. The draws at one state may depend on each other in any way.

* `X`, `J`, `R`: the recursion (implicit)
* `hR`: every step lowers the rank
* `Ω`, `mΩ`, `μ`, `[IsProbabilityMeasure μ]`: the chances (the first three implicit)
* `m`, `hm`, `hind`: what is drawn at each state, independent between states (`m` implicit)
* `t`, `ht`, `hint`: the coefficients; those at `x` are drawn at `x` and have a mean (`t` implicit)
* `x`: a state

The result has three parts: the value at `x` reads only what is drawn at states whose rank is not
higher; it has a mean; and this is the value for the mean coefficients. -/
theorem integral_value (hR : R.Ok) {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : X → MeasurableSpace Ω} (hm : ∀ x, m x ≤ mΩ) (hind : iIndep m μ)
    {t : J → Ω → ℝ} (ht : ∀ x, ∀ j ∈ R.moves x, Measurable[m x] (t j))
    (hint : ∀ x, ∀ j ∈ R.moves x, Integrable (t j) μ) (x : X) :
    Measurable[⨆ y ∈ {y | R.rank y ≤ R.rank x}, m y] (fun ω => R.value (fun j => t j ω) x) ∧
      Integrable (fun ω => R.value (fun j => t j ω) x) μ ∧
      ∫ ω, R.value (fun j => t j ω) x ∂μ = R.value (fun j => ∫ ω, t j ω ∂μ) x := by
  induction hn : R.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    have ih' := fun y (hy : R.rank y < R.rank x) => ih _ hy y rfl
    have hle : ∀ y, R.rank y < R.rank x → (⨆ z ∈ {z | R.rank z ≤ R.rank y}, m z) ≤
        ⨆ z ∈ {z | R.rank z ≤ R.rank x}, m z := fun y hy =>
      biSup_mono fun z hz => le_trans hz hy.le
    have hx : m x ≤ ⨆ z ∈ {z | R.rank z ≤ R.rank x}, m z :=
      le_biSup (f := fun z => m z) (show x ∈ {z | R.rank z ≤ R.rank x} by simp)
    have hind' : ∀ j ∈ R.moves x,
        IndepFun (t j) (fun ω => R.value (fun j => t j ω) (R.dst j)) μ := fun j hj => by
      have hlt := hR.dst_lt x j hj
      have h1 := indep_iSup_of_disjoint hm hind (S := {x}) (T := {z | R.rank z ≤ R.rank (R.dst j)})
        (Set.disjoint_singleton_left.2 fun h => absurd h (not_le.2 hlt))
      rw [IndepFun_iff_Indep]
      refine indep_of_indep_of_le_left
        (indep_of_indep_of_le_right h1 (ih' _ hlt).1.comap_le) ?_
      rw [iSup_singleton]
      exact (ht x j hj).comap_le
    have e : (fun ω => R.value (fun j => t j ω) x) = fun ω => R.const x +
        ∑ y ∈ (R.base x).support, R.base x y * R.value (fun j => t j ω) y +
          ∑ j ∈ R.moves x, t j ω * R.value (fun j => t j ω) (R.dst j) :=
      funext fun ω => value_eq hR _ x
    have hI1 : ∀ y ∈ (R.base x).support,
        Integrable (fun ω => R.base x y * R.value (fun j => t j ω) y) μ := fun y hy =>
      (ih' y (hR.base_lt x y hy)).2.1.const_mul _
    have hI2 : ∀ j ∈ R.moves x,
        Integrable (fun ω => t j ω * R.value (fun j => t j ω) (R.dst j)) μ := fun j hj =>
      (hind' j hj).integrable_mul (hint x j hj) (ih' _ (hR.dst_lt x j hj)).2.1
    have hc : Integrable (fun _ : Ω => R.const x) μ := integrable_const _
    refine ⟨?_, ?_, ?_⟩
    · rw [e]
      refine (measurable_const.add (Finset.measurable_sum _ fun y hy => ?_)).add
        (Finset.measurable_sum _ fun j hj => ?_)
      · exact (((ih' y (hR.base_lt x y hy)).1.mono (hle y (hR.base_lt x y hy)) le_rfl)).const_mul _
      · exact ((ht x j hj).mono hx le_rfl).mul
          ((ih' _ (hR.dst_lt x j hj)).1.mono (hle _ (hR.dst_lt x j hj)) le_rfl)
    · rw [e]
      exact (hc.add (integrable_finsetSum _ hI1)).add (integrable_finsetSum _ hI2)
    · have k : ∀ A B : Ω → ℝ, Integrable A μ → Integrable B μ →
          ∫ ω, R.const x + A ω + B ω ∂μ = R.const x + ∫ ω, A ω ∂μ + ∫ ω, B ω ∂μ :=
        fun A B hA hB => by
          rw [integral_add (f := fun ω => R.const x + A ω) (hc.add hA) hB, integral_add hc hA]
          simp
      rw [e, value_eq hR, k _ _ (integrable_finsetSum _ hI1) (integrable_finsetSum _ hI2),
        integral_finsetSum _ hI1, integral_finsetSum _ hI2]
      congr 1
      · refine congrArg (R.const x + ·) (Finset.sum_congr rfl fun y hy => ?_)
        rw [integral_const_mul, (ih' y (hR.base_lt x y hy)).2.2]
        rfl
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [(hind' j hj).integral_fun_mul_eq_mul_integral (hint x j hj).1
          (ih' _ (hR.dst_lt x j hj)).2.1.1, (ih' _ (hR.dst_lt x j hj)).2.2]

end DrawnRec

end SafeAgents

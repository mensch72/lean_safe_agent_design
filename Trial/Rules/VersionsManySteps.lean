import Trial.Rules.VersionsManyCuts

/-!
# Steps that shrink what comes after them

A play may go on for ever, and infinitely many situations may be possible. The numbers of the metric
are then computed by applying the note's recursions `n` times (`Trial/Rules/VersionsManyCuts.lean`).

* **`TimeShrinks`**: the mean discount of each move is at most `q < 1`. So each move shrinks what
  comes after it in `V_L`.
* **`ShrinksBy`**: moreover, each move shrinks what comes after it in the numbers of goals by the
  factor `q`: the weights of the goals that a human can have for the next step add up to at most
  `q`, whatever the robot does.
* **`uniform_of_shrinks`**: repeated steps converge uniformly, if each step reads finitely many
  situations and shrinks distances, or else reads situations of lower rank only. The second case is
  that of a hand-over; since hand-overs lower the rank, there are finitely many of them in a row.
* `ShrinksBy.countPart_le`, `TimeShrinks.lowPart_le`: the steps of the note's recursions are of this
  kind.

`Trial/Rules/VersionsManyRecurShrink.lean` concludes that the cuts converge.

Definitions: `OpenHier.TimeShrinks`, `OpenHier.ShrinksBy`.
-/

namespace SafeAgents

open Hierarchy Constrained Filter Topology

namespace OpenHier

/-! ### Repeated steps that shrink -/

/-- **Repeated steps converge uniformly**, if each step reads finitely many situations, and shrinks
distances by a factor `q < 1`, or else reads situations of lower rank only.

* `S`, `X`: the situations and the parameters (implicit)
* `P`: the parameters that count (implicit)
* `rank`: the rank of each situation (implicit)
* `c`: the numbers after `n` steps, for each parameter (implicit)
* `C`, `q`: a bound of the numbers, and the factor (implicit)
* `hq`, `hq1`, `hC0`, `hC`: the factor is from `[0, 1)`, and the bound holds
* `h`: what a step reads, and how the distance of two numbers of steps goes on
* `s`: the situation

The result is that the numbers in `s` are a Cauchy sequence, uniformly in the parameter. -/
theorem uniform_of_shrinks {S X : Type} {P : Set X} {rank : S → ℕ} {c : ℕ → X → S → ℝ} {C q : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hC0 : 0 ≤ C) (hC : ∀ n, ∀ x ∈ P, ∀ s, |c n x s| ≤ C)
    (h : ∀ s, ∃ (D : Finset S) (r : ℝ), (r = q ∨ r = 1 ∧ ∀ s' ∈ D, rank s' < rank s) ∧
      ∀ x ∈ P, ∀ m n e, 0 ≤ e → (∀ s' ∈ D, |c m x s' - c n x s'| ≤ e) →
        |c (m + 1) x s - c (n + 1) x s| ≤ r * e) (s : S) :
    UniformCauchySeqOn (fun n x => c n x s) atTop P := by
  have key : ∀ (k : ℕ) (s : S), ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, ∀ x ∈ P,
      |c m x s - c n x s| ≤ 2 * C * q ^ k := by
    -- one step, from given bounds at the situations that it reads
    have step : ∀ (D : Finset S) (e : ℝ), (∀ s' ∈ D, ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, ∀ x ∈ P,
        |c m x s' - c n x s'| ≤ e) → ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, ∀ x ∈ P, ∀ s' ∈ D,
          |c m x s' - c n x s'| ≤ e := by
      intro D e hD
      choose! n₀ hn₀ using hD
      exact ⟨D.sup n₀, fun m hm n hn x hx s' hs' => hn₀ s' hs' m ((Finset.le_sup hs').trans hm) n
        ((Finset.le_sup hs').trans hn) x hx⟩
    intro k
    induction k with
    | zero =>
      refine fun s => ⟨0, fun m _ n _ x hx => ?_⟩
      have h1 := abs_sub (c m x s) (c n x s)
      linarith [hC m x hx s, hC n x hx s]
    | succ k ih =>
      have inner : ∀ (j : ℕ) (s : S), rank s = j → ∃ n₀, ∀ m ≥ n₀, ∀ n ≥ n₀, ∀ x ∈ P,
          |c m x s - c n x s| ≤ 2 * C * q ^ (k + 1) := by
        intro j
        induction j using Nat.strong_induction_on with
        | _ j ihj =>
          intro s hj
          obtain ⟨D, r, hr, hD⟩ := h s
          rcases hr with rfl | ⟨rfl, hlow⟩
          · obtain ⟨n₀, hn₀⟩ := step D _ fun s' _ => ih s'
            refine ⟨n₀ + 1, fun m hm n hn x hx => ?_⟩
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hm)
            obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hn)
            refine (hD x hx m n _ (by positivity) (hn₀ m (Nat.le_of_succ_le_succ hm) n
              (Nat.le_of_succ_le_succ hn) x hx)).trans (le_of_eq (by ring))
          · obtain ⟨n₀, hn₀⟩ := step D _ fun s' hs' => ihj _ (hj ▸ hlow s' hs') s' rfl
            refine ⟨n₀ + 1, fun m hm n hn x hx => ?_⟩
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hm)
            obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le hn)
            refine (hD x hx m n _ (by positivity) (hn₀ m (Nat.le_of_succ_le_succ hm) n
              (Nat.le_of_succ_le_succ hn) x hx)).trans (le_of_eq (one_mul _))
      exact fun s => inner _ s rfl
  refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * C * q ^ k < ε := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (2 * C + 1) by positivity) hq1
    refine ⟨k, ?_⟩
    have h1 : 2 * C * q ^ k ≤ (2 * C + 1) * q ^ k := by nlinarith [pow_nonneg hq k]
    have h2 := (lt_div_iff₀' (show 0 < 2 * C + 1 by positivity)).1 hk
    linarith
  obtain ⟨n₀, hn₀⟩ := key k s
  exact ⟨n₀, fun m hm n hn x hx => (hn₀ m hm n hn x hx).trans_lt hk⟩

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-! ### Steps that shrink -/

/-- **Time goes on in each move**: its mean discount factor is at most `q < 1`. The values of `V_L`
at the edge are bounded.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `q`, `B`: the factor and the bound

The result is a proposition. -/
structure TimeShrinks (N : OpenHier H A Ar ι St) (q B : ℝ) : Prop where
  /-- the factor is not negative -/
  nonneg : 0 ≤ q
  /-- the factor is less than 1 -/
  lt_one : q < 1
  /-- the mean discount factor of each move is at most `q` -/
  time : ∀ (ix : Σ i, St i) (up : Sit ι St), N.Moves (ix :: up) → ∀ a ∈ N.base.menuAt (ix :: up),
    Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) (fun m => expFactor N.par.ωr m.1) ≤ q
  /-- the values of `V_L` at the edge are at most `B` -/
  edgeL : ∀ s, N.edgeVL s ≤ B

/-- **Each move shrinks what comes after it by a factor `q < 1`**, in `V_L` and in the numbers of
goals; and the numbers at the edge are bounded.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `q`, `B`: the factor and the bound

The result is a proposition. -/
structure ShrinksBy (N : OpenHier H A Ar ι St) (q B : ℝ) : Prop extends N.TimeShrinks q B where
  /-- the weights of the goals that a human can have for the next step add up to at most `q` -/
  goals : ∀ p, N.Laws p → ∀ h (ix : Σ i, St i) (up : Sit ι St), N.Moves (ix :: up) →
    ∑ y ∈ (N.base.model ix.1).ways h ix.2, N.wayTerm p h ix up y ≤ q
  /-- the numbers of goals at the edge are at most `B` -/
  edge : ∀ h s, N.edgeV h s ≤ B

/-- The size of a mean is at most the mean of the sizes.

* `X`, `μ`, `hμ`: the outcomes, and weights that are not negative (the first two implicit)
* `f`, `g`, `h`: numbers, and bounds of their sizes (the first two implicit)

The result is an inequality. -/
theorem expect_abs_le {X : Type} {μ : Meas ℝ X} (hμ : Meas.NonNeg μ) {f g : X → ℝ}
    (h : ∀ x ∈ μ.support, |f x| ≤ g x) : |Meas.expect μ f| ≤ Meas.expect μ g := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  show |μ x * f x| ≤ μ x * g x
  rw [abs_mul, abs_of_nonneg (hμ x)]
  exact mul_le_mul_of_nonneg_left (h x hx) (hμ x)

/-- One step of the recursion for the numbers of goals of one human reads finitely many situations;
it shrinks by the factor `q`, or else reads situations of lower rank only.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `q`, `B`, `h`: the data, whose moves shrink what comes after them (the first three implicit)
* `hH`, `hS`: hand-overs lower the rank, and the data are sound
* `k`: the human
* `s`: the situation

The result: a finite set of situations and a factor, the same for all policies. -/
theorem ShrinksBy.countPart_le {q B : ℝ} (h : N.ShrinksBy q B) (hH : N.base.HandLaw)
    (hS : N.Sound) (k : H) (s : Sit ι St) : ∃ (D : Finset (Sit ι St)) (r : ℝ),
      (r = q ∨ r = 1 ∧ ∀ s' ∈ D, N.base.rank s' < N.base.rank s) ∧ ∀ p, N.Laws p → ∀ g e, 0 ≤ e →
        (∀ s' ∈ D, |g s'| ≤ e) → |N.countPart p k g s| ≤ r * e := by
  classical
  cases hμ : N.base.hand s with
  | some μ =>
    refine ⟨μ.support, 1, Or.inr ⟨rfl, hH s μ hμ⟩, fun p _ g e _ hg => ?_⟩
    unfold countPart
    rw [hμ, one_mul]
    refine (expect_abs_le (hS.handed s μ hμ).1 hg).trans (le_of_eq ?_)
    rw [SafeAgents.expect_const, (hS.handed s μ hμ).2, one_mul]
  | none =>
    cases he : N.base.atEdge s with
    | true =>
      refine ⟨∅, q, Or.inl rfl, fun p _ g e h0 _ => ?_⟩
      unfold countPart
      rw [hμ]
      simpa [he] using mul_nonneg h.nonneg h0
    | false =>
      match s, hμ, he with
      | [], _, he => exact absurd he (by simp [atEdge])
      | ix :: up, hμ, he =>
        refine ⟨((N.base.model ix.1).ways k ix.2).image fun y => (⟨ix.1, y.2⟩ : Σ i, St i) :: up, q,
          Or.inl rfl, fun p hp g e h0 hg => ?_⟩
        have hm : N.Moves (ix :: up) := ⟨hμ, he⟩
        unfold countPart
        rw [hμ]
        simp only [he, Bool.false_eq_true, ite_false]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun y =>
          N.wayTerm p k ix up y * e) fun y hy => ?_).trans ?_)
        · have h1 := wayTerm_nonneg hS (p := p) (up := up) k y fun a _ => (hp _ hm).1 a
          rw [abs_mul, abs_of_nonneg h1]
          exact mul_le_mul_of_nonneg_left (hg _ (Finset.mem_image_of_mem _ hy)) h1
        · rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (h.goals p hp k ix up hm) h0

/-- One step of the recursion for `V_L` reads finitely many situations; it shrinks by the factor
`q`, or else reads situations of lower rank only.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `q`, `B`, `h`: the data, whose moves take time (the first three implicit)
* `hH`, `hS`: hand-overs lower the rank, and the data are sound
* `s`: the situation

The result: a finite set of situations and a factor, the same for all policies. -/
theorem TimeShrinks.lowPart_le {q B : ℝ} (h : N.TimeShrinks q B) (hH : N.base.HandLaw)
    (hS : N.Sound) (s : Sit ι St) : ∃ (D : Finset (Sit ι St)) (r : ℝ),
      (r = q ∨ r = 1 ∧ ∀ s' ∈ D, N.base.rank s' < N.base.rank s) ∧ ∀ p, N.Laws p → ∀ g e, 0 ≤ e →
        (∀ s' ∈ D, |g s'| ≤ e) → |N.lowPart p g s| ≤ r * e := by
  classical
  cases hμ : N.base.hand s with
  | some μ =>
    refine ⟨μ.support, 1, Or.inr ⟨rfl, hH s μ hμ⟩, fun p _ g e _ hg => ?_⟩
    unfold lowPart
    rw [hμ, one_mul]
    refine (expect_abs_le (hS.handed s μ hμ).1 hg).trans (le_of_eq ?_)
    rw [SafeAgents.expect_const, (hS.handed s μ hμ).2, one_mul]
  | none =>
    cases he : N.base.atEdge s with
    | true =>
      refine ⟨∅, q, Or.inl rfl, fun p _ g e h0 _ => ?_⟩
      unfold lowPart
      rw [hμ]
      simpa [he] using mul_nonneg h.nonneg h0
    | false =>
      match s, hμ, he with
      | [], _, he => exact absurd he (by simp [atEdge])
      | ix :: up, hμ, he =>
        refine ⟨(N.base.menuAt (ix :: up)).biUnion fun a =>
          ((N.base.model ix.1).moveLawOf ix.2 a).support.image fun m =>
            (⟨ix.1, m.2⟩ : Σ i, St i) :: up, q, Or.inl rfl, fun p hp g e h0 hg => ?_⟩
        have hm : N.Moves (ix :: up) := ⟨hμ, he⟩
        have hl := hp _ hm
        unfold lowPart
        rw [hμ]
        simp only [he, Bool.false_eq_true, ite_false]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun a =>
          p (ix :: up) a * (q * e)) fun a ha => ?_).trans ?_)
        · rw [abs_mul, abs_of_nonneg (hl.1 a)]
          refine mul_le_mul_of_nonneg_left ?_ (hl.1 a)
          refine (expect_abs_le (g := fun m => e * expFactor N.par.ωr m.1)
            (hS.move _ _ hm.2 a ha).1 fun m hm' => ?_).trans ?_
          · rw [abs_mul, abs_of_pos (show 0 < expFactor N.par.ωr m.1 from Real.exp_pos _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hg _ (Finset.mem_biUnion.2 ⟨a, ha,
              Finset.mem_image_of_mem _ hm'⟩)) (Real.exp_pos _).le
          · rw [expect_mul', mul_comm]
            exact mul_le_mul_of_nonneg_right (h.time ix up hm a ha) h0
        · rw [← Finset.sum_mul, sum_laws hl, one_mul]

end OpenHier

end SafeAgents

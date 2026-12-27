import SafeAgents.Rules.EndlessRule
import SafeAgents.Rules.HierPlay
import Trial.Rules.HierExample

/-!
# Two remarks on the rules on a hierarchy of models

**What the overseer cannot prevent can rise at a hand-over** (`HierProposal.unprevented_hand_le`,
`.unprevented_hand_lt`, `HierExample.coin_hand`). The number `M(s)` is a sum of `q^(−κ) − 1` over
the sets of ends that the overseer may want to prevent, where `q` is the chance to prevent the set.
At a hand-over with a random result `q` is the mean of the later chances, and `q^(−κ)` is convex. So
the mean of `M` afterwards is at least `M` before, and it is greater as soon as one of the chances
depends on the result. This holds if no chance is below the floor `ε`. The robot has no part in
this: it makes no choice at a hand-over. In the example a fair coin decides at which of two ends
the finer model starts, and `M` goes from 1 to 3/2 on average.

**Any weight of the present in long-term power** (`OpenHier.weighRule_picked`). In the definition
of `V_L` the present lack of power has the weight `κ (1 − e^(−ω_r D))` for a move that lasts `D`.
The theorems on hierarchies take `κ = 1/ω_r`. For any other `κ > 0` the number `V_L` is `κ ω_r`
times the one for `1/ω_r` with other values at the edge (`isVL_iff`), so the values of all actions
change by the same number, and the same policies fit.
-/

namespace SafeAgents

open Hierarchy Constrained
open OpenHier (support_nonempty expect_add' expect_mul')

/-! ### The mean of an inverse power -/

/-- **An inverse power lies above its tangent.**

* `x`, `m`, `hx`, `hm`: two positive numbers
* `κ`: the exponent

The result is `m^(−κ) (1 + κ) − κ m^(−κ) (x/m) ≤ x^(−κ)`. -/
theorem inv_pow_tangent {x m : ℝ} (hx : 0 < x) (hm : 0 < m) (κ : ℕ) :
    m⁻¹ ^ κ * (1 + κ) + -(m⁻¹ ^ κ * κ / m) * x ≤ x⁻¹ ^ κ := by
  have h1 := one_add_mul_sub_le_pow (a := m / x) (by have := div_pos hm hx; linarith) κ
  have h2 : 1 - x / m ≤ m / x - 1 := by
    have : m / x - 1 - (1 - x / m) = (x - m) ^ 2 / (x * m) := by
      field_simp
      ring
    have h3 : 0 ≤ (x - m) ^ 2 / (x * m) := by positivity
    linarith
  have h4 : (1 : ℝ) + κ * (1 - x / m) ≤ (m / x) ^ κ :=
    le_trans (by have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) κ); linarith) h1
  have h5 := mul_le_mul_of_nonneg_left h4 (pow_nonneg (inv_nonneg.2 hm.le) κ)
  have h6 : m⁻¹ ^ κ * (m / x) ^ κ = x⁻¹ ^ κ := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [h6] at h5
  refine le_trans (le_of_eq ?_) h5
  ring

/-- **An inverse power lies strictly above its tangent**, except where they touch.

* `x`, `m`, `hx`, `hm`: two positive numbers
* `h`: they differ
* `κ`, `hκ`: the exponent, not 0

The result is `m^(−κ) (1 + κ) − κ m^(−κ) (x/m) < x^(−κ)`. -/
theorem inv_pow_tangent_lt {x m : ℝ} (hx : 0 < x) (hm : 0 < m) (h : x ≠ m) {κ : ℕ} (hκ : κ ≠ 0) :
    m⁻¹ ^ κ * (1 + κ) + -(m⁻¹ ^ κ * κ / m) * x < x⁻¹ ^ κ := by
  have h1 := one_add_mul_sub_le_pow (a := m / x) (by have := div_pos hm hx; linarith) κ
  have h2 : 1 - x / m < m / x - 1 := by
    have : m / x - 1 - (1 - x / m) = (x - m) ^ 2 / (x * m) := by
      field_simp
      ring
    have h3 : 0 < (x - m) ^ 2 / (x * m) :=
      div_pos (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 (sub_ne_zero.2 h)).symm)
        (mul_pos hx hm)
    linarith
  have hk : (0 : ℝ) < κ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hκ)
  have h4 : (1 : ℝ) + κ * (1 - x / m) < (m / x) ^ κ :=
    lt_of_lt_of_le (by have := mul_lt_mul_of_pos_left h2 hk; linarith) h1
  have h5 := mul_lt_mul_of_pos_left h4 (pow_pos (inv_pos.2 hm) κ)
  have h6 : m⁻¹ ^ κ * (m / x) ^ κ = x⁻¹ ^ κ := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [h6] at h5
  refine lt_of_eq_of_lt ?_ h5
  ring

variable {α : Type}

/-- **The mean of positive numbers is positive.**

* `α`: the outcomes (implicit)
* `μ`, `hμ`: a probability
* `X`, `hX`: a number for each outcome, positive where the outcome can occur

The result is an inequality. -/
theorem expect_pos_of {μ : Meas ℝ α} (hμ : Meas.IsProb μ) {X : α → ℝ}
    (hX : ∀ a ∈ μ.support, 0 < X a) : 0 < Meas.expect μ X :=
  Finset.sum_pos (fun b hb => mul_pos (lt_of_le_of_ne ((Meas.nonNeg_iff μ).1 hμ.1 b)
    (Finsupp.mem_support_iff.1 hb).symm) (hX b hb)) (support_nonempty hμ)

/-- The mean of the tangent is the inverse power of the mean.

* `α`: the outcomes (implicit)
* `μ`, `hμ`: a probability
* `X`: a number for each outcome
* `h`: its mean is positive
* `κ`: the exponent

The result is an equation. -/
theorem expect_tangent {μ : Meas ℝ α} (hμ : Meas.IsProb μ) {X : α → ℝ}
    (h : 0 < Meas.expect μ X) (κ : ℕ) :
    Meas.expect μ (fun a => (Meas.expect μ X)⁻¹ ^ κ * (1 + κ) +
      -((Meas.expect μ X)⁻¹ ^ κ * κ / Meas.expect μ X) * X a) = (Meas.expect μ X)⁻¹ ^ κ := by
  rw [expect_add', expect_const, expect_mul', hμ.2]
  field_simp
  ring

/-- **The inverse power of a mean is at most the mean of the inverse powers.**

* `α`: the outcomes (implicit)
* `μ`, `hμ`: a probability
* `X`, `hX`: a number for each outcome, positive where the outcome can occur
* `κ`: the exponent

The result is `(E X)^(−κ) ≤ E X^(−κ)`. -/
theorem inv_pow_expect_le {μ : Meas ℝ α} (hμ : Meas.IsProb μ) {X : α → ℝ}
    (hX : ∀ a ∈ μ.support, 0 < X a) (κ : ℕ) :
    (Meas.expect μ X)⁻¹ ^ κ ≤ Meas.expect μ fun a => (X a)⁻¹ ^ κ := by
  have hm := expect_pos_of hμ hX
  rw [← expect_tangent hμ hm κ]
  exact Meas.expect_mono hμ.1 fun a ha => inv_pow_tangent (hX a ha) hm κ

/-- **It is less, if the number depends on the outcome.**

* `α`: the outcomes (implicit)
* `μ`, `hμ`: a probability
* `X`, `hX`: a number for each outcome, positive where the outcome can occur
* `κ`, `hκ`: the exponent, not 0
* `b`, `hb`, `h`: an outcome that can occur and whose number is not the mean

The result is `(E X)^(−κ) < E X^(−κ)`. -/
theorem inv_pow_expect_lt {μ : Meas ℝ α} (hμ : Meas.IsProb μ) {X : α → ℝ}
    (hX : ∀ a ∈ μ.support, 0 < X a) {κ : ℕ} (hκ : κ ≠ 0) {b : α} (hb : b ∈ μ.support)
    (h : X b ≠ Meas.expect μ X) :
    (Meas.expect μ X)⁻¹ ^ κ < Meas.expect μ fun a => (X a)⁻¹ ^ κ := by
  have hm := expect_pos_of hμ hX
  have hw : ∀ a ∈ μ.support, 0 < μ a := fun a ha =>
    lt_of_le_of_ne ((Meas.nonNeg_iff μ).1 hμ.1 a) (Finsupp.mem_support_iff.1 ha).symm
  refine lt_of_eq_of_lt (expect_tangent hμ hm κ).symm ?_
  exact Finset.sum_lt_sum
    (fun a ha => mul_le_mul_of_nonneg_left (inv_pow_tangent (hX a ha) hm κ) (hw a ha).le)
    ⟨b, hb, mul_lt_mul_of_pos_left (inv_pow_tangent_lt (hX b hb) hm h hκ) (hw b hb)⟩

/-- **The mean of a sum of deficits.**

* `α`: the outcomes (implicit)
* `C`: the sets that may be prevented (implicit)
* `μ`, `hμ`: a probability
* `κ`: the exponent
* `q`: the capability for each set and outcome
* `l`: a list of sets

The result is an equation: the mean can be taken term by term. -/
theorem expect_deficit {C : Type} {μ : Meas ℝ α} (hμ : Meas.IsProb μ) (κ : ℕ) (q : C → α → ℝ)
    (l : List C) : Meas.expect μ (fun a => Steerability.deficit κ (l.map fun c => q c a)) =
      (l.map fun c => Meas.expect μ (fun a => (q c a)⁻¹ ^ κ) - 1).sum := by
  induction l with
  | nil =>
    show Meas.expect μ (fun _ => (0 : ℝ)) = 0
    rw [expect_const, mul_zero]
  | cons c l ih =>
    have e : (fun a => Steerability.deficit κ ((c :: l).map fun c => q c a)) = fun a =>
        ((q c a)⁻¹ ^ κ + (-1 : ℝ)) + Steerability.deficit κ (l.map fun c => q c a) := by
      funext a
      simp only [Steerability.deficit, List.map_cons, List.sum_cons]
      ring
    rw [e, expect_add', expect_add', ih, expect_const, hμ.2, List.map_cons, List.sum_cons]
    ring

/-! ### What the overseer cannot prevent, at a hand-over -/

namespace HierProposal

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type} {D : HierProposal H A Ar B Γ Θ ι St}

/-- **At a hand-over the capability to prevent a set of ends is the mean of the later ones.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `c`: the set of ends
* `p`: the policy
* `s`, `μ`, `hμ`: a situation where a hand-over is due, and the law of its result

The result is an equation. -/
theorem canPrevent_hand (hD : D.Ok) (c : Sit ι St → Bool) (p : Sit ι St → Ar → ℝ) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : D.hier.base.hand s = some μ) :
    D.canPrevent c p s = Meas.expect μ (D.canPrevent c p) :=
  OpenHier.back_hand hD.hier _ _ p hμ

/-- **What the overseer cannot prevent does not fall on average at a hand-over.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `κ`: the exponent
* `ε`, `hε`: the floor, positive
* `p`: the policy
* `s`, `μ`, `hμ`, `hP`: a situation where a hand-over is due, and the law of its result, a
  probability
* `hf`: after the hand-over no capability is below the floor

The result is `M(s) ≤ E M(s')`. -/
theorem unprevented_hand_le (hD : D.Ok) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (p : Sit ι St → Ar → ℝ)
    {s : Sit ι St} {μ : Meas ℝ (Sit ι St)} (hμ : D.hier.base.hand s = some μ)
    (hP : Meas.IsProb μ) (hf : ∀ c ∈ D.cells, ∀ s' ∈ μ.support, ε ≤ D.canPrevent c p s') :
    D.unprevented κ ε p s ≤ Meas.expect μ (D.unprevented κ ε p) := by
  have e : Meas.expect μ (D.unprevented κ ε p) =
      (D.cells.map fun c => Meas.expect μ (fun a => (max ε (D.canPrevent c p a))⁻¹ ^ κ) - 1).sum :=
    expect_deficit hP κ (fun c a => max ε (D.canPrevent c p a)) D.cells
  rw [e]
  unfold unprevented Steerability.deficit
  rw [List.map_map]
  refine List.sum_le_sum fun c hc => sub_le_sub_right ?_ 1
  have h1 : Meas.expect μ (fun a => max ε (D.canPrevent c p a)) = D.canPrevent c p s :=
    (Meas.expect_congr fun a ha => max_eq_right (hf c hc a ha)).trans
      (canPrevent_hand hD c p hμ).symm
  have h2 : ε ≤ D.canPrevent c p s := by
    rw [← h1]
    have := Meas.expect_mono hP.1 (f := fun _ => ε) (g := fun a => max ε (D.canPrevent c p a))
      fun a _ => le_max_left _ _
    rwa [expect_const, hP.2, one_mul] at this
  show (max ε (D.canPrevent c p s))⁻¹ ^ κ ≤ _
  rw [max_eq_right h2, ← h1]
  exact inv_pow_expect_le hP (fun a _ => lt_of_lt_of_le hε (le_max_left _ _)) κ

/-- **It rises on average, if some capability depends on the result of the hand-over.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `κ`, `hκ`: the exponent, not 0
* `ε`, `hε`: the floor, positive
* `p`: the policy
* `s`, `μ`, `hμ`, `hP`: a situation where a hand-over is due, and the law of its result, a
  probability
* `hf`: after the hand-over no capability is below the floor
* `c`, `hc`: a set of ends that the overseer may want to prevent
* `b`, `hb`, `h`: a possible result where the capability to prevent it is not the one before

The result is `M(s) < E M(s')`. -/
theorem unprevented_hand_lt (hD : D.Ok) {κ : ℕ} (hκ : κ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (p : Sit ι St → Ar → ℝ) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : D.hier.base.hand s = some μ) (hP : Meas.IsProb μ)
    (hf : ∀ c ∈ D.cells, ∀ s' ∈ μ.support, ε ≤ D.canPrevent c p s') {c : Sit ι St → Bool}
    (hc : c ∈ D.cells) {b : Sit ι St} (hb : b ∈ μ.support)
    (h : D.canPrevent c p b ≠ D.canPrevent c p s) :
    D.unprevented κ ε p s < Meas.expect μ (D.unprevented κ ε p) := by
  have e : Meas.expect μ (D.unprevented κ ε p) =
      (D.cells.map fun c => Meas.expect μ (fun a => (max ε (D.canPrevent c p a))⁻¹ ^ κ) - 1).sum :=
    expect_deficit hP κ (fun c a => max ε (D.canPrevent c p a)) D.cells
  have h1 : ∀ c ∈ D.cells, Meas.expect μ (fun a => max ε (D.canPrevent c p a)) =
      D.canPrevent c p s := fun c hc =>
    (Meas.expect_congr fun a ha => max_eq_right (hf c hc a ha)).trans
      (canPrevent_hand hD c p hμ).symm
  have h2 : ∀ c ∈ D.cells, max ε (D.canPrevent c p s) =
      Meas.expect μ (fun a => max ε (D.canPrevent c p a)) := fun c hc => by
    rw [h1 c hc]
    refine max_eq_right ?_
    rw [← h1 c hc]
    have := Meas.expect_mono hP.1 (f := fun _ => ε) (g := fun a => max ε (D.canPrevent c p a))
      fun a _ => le_max_left _ _
    rwa [expect_const, hP.2, one_mul] at this
  have hpos : ∀ c, ∀ a ∈ μ.support, 0 < max ε (D.canPrevent c p a) :=
    fun c a _ => lt_of_lt_of_le hε (le_max_left _ _)
  rw [e]
  unfold unprevented Steerability.deficit
  rw [List.map_map]
  refine List.sum_lt_sum _ _ (fun c hc => sub_le_sub_right ?_ 1) ⟨c, hc, sub_lt_sub_right ?_ 1⟩
  · show (max ε (D.canPrevent c p s))⁻¹ ^ κ ≤ _
    rw [h2 c hc]
    exact inv_pow_expect_le hP (hpos c) κ
  · show (max ε (D.canPrevent c p s))⁻¹ ^ κ < _
    rw [h2 c hc]
    refine inv_pow_expect_lt hP (hpos c) hκ hb ?_
    rw [h1 c hc, max_eq_right (hf c hc b hb)]
    exact h

end HierProposal

/-! ### Any weight of the present in long-term power -/

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- **The data with other values of `V_L` at the edge**: the given ones divided by a number.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `c`: the number

The result is data of the same kind. -/
noncomputable def divEdge (N : OpenHier H A Ar ι St) (c : ℝ) : OpenHier H A Ar ι St :=
  { N with edgeVL := fun s => N.edgeVL s / c }

/-- **The value of a move for long-term power, with the weight `κ` of the present**:
`E[κ (1 − e^(−ω_r D)) 2^(−η P(s)) + e^(−ω_r D) W(s')]`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `κ`: the weight
* `p`: the policy
* `W`: the later values of `V_L`, for each situation
* the last two arguments: the situation (the empty chain gives 0) and the robot's action

The result is a number. -/
noncomputable def weighMove [Fintype H] (N : OpenHier H A Ar ι St) (κ : ℝ) (p : Sit ι St → Ar → ℝ)
    (W : Sit ι St → ℝ) : Sit ι St → Ar → ℝ
  | [], _ => 0
  | ix :: up, a => Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
      κ * (1 - expFactor N.par.ωr m.1) * (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) +
        expFactor N.par.ωr m.1 * W ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)

/-- **The equations of `V_L` with the weight `κ` of the present.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `κ`: the weight
* `p`: the policy
* `W`: a number for each situation

The result is a proposition: `W` is the given value at the edge, the mean at a hand-over, and the
mean of the value of the move over the robot's action where the robot chooses. -/
structure IsVL [Fintype H] (N : OpenHier H A Ar ι St) (κ : ℝ) (p : Sit ι St → Ar → ℝ)
    (W : Sit ι St → ℝ) : Prop where
  /-- at the edge

  * `s`: a situation at the edge where no hand-over is due -/
  edge : ∀ s, N.base.hand s = none → N.base.atEdge s = true → W s = N.edgeVL s
  /-- at a hand-over

  * `s`, `μ`: a situation where a hand-over is due, and the law of its result -/
  hand : ∀ s μ, N.base.hand s = some μ → W s = Meas.expect μ W
  /-- where the robot chooses

  * `s`: the situation -/
  move : ∀ s, N.Moves s → W s = ∑ a ∈ N.base.menuAt s, p s a * N.weighMove κ p W s a

/-- The laws of the data do not read the values at the edge.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: its laws
* `c`: the number by which the values are divided

The result is that the new data obey the laws. -/
theorem Ok.divEdge (hN : N.Ok) (c : ℝ) : (N.divEdge c).Ok := ⟨hN.hand, hN.way, hN.act, hN.menu⟩

/-- Nor do the signs, if the number is positive.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hS`: its signs
* `c`, `hc`: the number by which the values are divided, positive

The result is that the new data have the right signs. -/
theorem Sound.divEdge (hS : N.Sound) {c : ℝ} (hc : 0 < c) : (N.divEdge c).Sound :=
  ⟨hS.stateW, hS.actW, hS.unit, hS.zeta, hS.humans, hS.aim, hS.move, hS.dur, hS.handed, hS.rate,
    hS.one_le_edge, fun s => div_pos (hS.edge_pos s) hc⟩

/-- **The value of a move with the weight `κ`** is `κ ω_r` times the mean that the metric takes, for
the data whose values at the edge are divided by `κ ω_r`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data (implicit)
* `hN`: the laws of the data
* `κ`: the weight (implicit)
* `hω`: the robot's discount rate is not 0
* `p`: the policy
* `U`: the later values
* `ix`, `up`, `hs`: a situation where the robot chooses
* `hU`: at later situations `U` is `κ ω_r` times the `V_L` for the new data
* `a`, `ha`: an action of the menu

The result is an equation. -/
theorem weighMove_eq [Fintype H] (hN : N.Ok) {κ : ℝ} (hω : N.par.ωr ≠ 0)
    (p : Sit ι St → Ar → ℝ) (U : Sit ι St → ℝ) {ix : Σ i, St i} {up : Sit ι St}
    (hs : N.Moves (ix :: up)) (hU : ∀ s', N.base.rank s' < N.base.rank (ix :: up) →
      U s' = κ * N.par.ωr * (N.divEdge (κ * N.par.ωr)).VL p s') {a : Ar}
    (ha : a ∈ N.base.menuAt (ix :: up)) : N.weighMove κ p U (ix :: up) a = κ * N.par.ωr *
      Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr m.1 +
          expFactor N.par.ωr m.1 *
            (N.divEdge (κ * N.par.ωr)).VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by
  rw [← expect_mul']
  refine Meas.expect_congr fun m hm => ?_
  show κ * (1 - expFactor N.par.ωr m.1) * (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) +
    expFactor N.par.ωr m.1 * U ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) = _
  rw [hU _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm), stayExp]
  field_simp

/-- **The equations have one solution**: `κ ω_r` times the `V_L` of the metric for the data whose
values at the edge are divided by `κ ω_r`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data (implicit)
* `hN`: the laws of the data
* `κ`, `hκ`: the weight, not 0
* `hω`: the robot's discount rate is not 0
* `p`: the policy
* `W`: a number for each situation

The result is an equivalence. -/
theorem isVL_iff [Fintype H] (hN : N.Ok) {κ : ℝ} (hκ : κ ≠ 0) (hω : N.par.ωr ≠ 0)
    (p : Sit ι St → Ar → ℝ) (W : Sit ι St → ℝ) :
    N.IsVL κ p W ↔ ∀ s, W s = κ * N.par.ωr * (N.divEdge (κ * N.par.ωr)).VL p s := by
  have hc : κ * N.par.ωr ≠ 0 := mul_ne_zero hκ hω
  have hN' := hN.divEdge (κ * N.par.ωr)
  have key : ∀ (U : Sit ι St → ℝ) (s : Sit ι St), N.Moves s →
      (∀ s', N.base.rank s' < N.base.rank s →
        U s' = κ * N.par.ωr * (N.divEdge (κ * N.par.ωr)).VL p s') →
      ∑ a ∈ N.base.menuAt s, p s a * N.weighMove κ p U s a =
        κ * N.par.ωr * (N.divEdge (κ * N.par.ωr)).VL p s := by
    intro U s hs hU
    match s, hs, hU with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: up, hs, hU =>
      rw [VL_move hN' p (ix := ix) (up := up) hs.1 hs.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [mul_left_comm, weighMove_eq hN hω p U hs hU ha]
      rfl
  constructor
  · intro h s
    induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
    | _ k ih =>
      cases hμ : N.base.hand s with
      | some μ =>
        rw [h.hand s μ hμ, VL_hand hN' p (μ := μ) hμ, ← expect_mul']
        exact Meas.expect_congr fun s' hs' => ih _ (hk ▸ hN.hand s μ hμ s' hs') s' rfl
      | none =>
        cases he : N.base.atEdge s with
        | true =>
          rw [h.edge s hμ he, VL_edge p (N := N.divEdge (κ * N.par.ωr)) hμ he]
          exact (mul_div_cancel₀ _ hc).symm
        | false =>
          rw [h.move s ⟨hμ, he⟩]
          exact key W s ⟨hμ, he⟩ fun s' hs' => ih _ (hk ▸ hs') s' rfl
  · intro h
    refine ⟨fun s hμ he => ?_, fun s μ hμ => ?_, fun s hs => ?_⟩
    · rw [h s, VL_edge p (N := N.divEdge (κ * N.par.ωr)) hμ he]
      exact mul_div_cancel₀ _ hc
    · rw [h s, VL_hand hN' p (μ := μ) hμ, ← expect_mul']
      exact Meas.expect_congr fun s' _ => (h s').symm
    · rw [h s]
      exact (key W s hs fun s' _ => h s').symm

/-- **The rule of the note with the weight `κ` of the present**, where an action is also charged
with the lack of power while it lasts: the probability of an action is proportional to `2^(β Q)`,
with `Q = −(1/η) log₂` of the value of its move. The later values of `V_L` are the solution of the
equations `IsVL`, by `isVL_iff`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `κ`: the weight

The result is a rule on the situations of the hierarchy. -/
noncomputable def weighRule [Fintype H] (N : OpenHier H A Ar ι St) (κ : ℝ) :
    StepRule (Sit ι St) Ar :=
  N.rule fun p s a => Real.log 2 * (N.par.β * levelL N.par.η (N.weighMove κ p
    (fun s' => κ * N.par.ωr * (N.divEdge (κ * N.par.ωr)).VL p s') s a))

/-- **The number that is added to the scores.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many humans, at least one
* `N`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `κ`, `hκ`: the weight, positive
* `p`, `hp`: a policy that gives laws on the menus
* `s`, `hs`: a situation where the robot chooses
* `a`, `ha`: an action of the menu

The result is an equation: the scores with the weight `κ` are those of the metric for the data with
other values at the edge, plus a number that does not depend on the action. -/
theorem weighRule_score [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) {κ : ℝ} (hκ : 0 < κ)
    {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) : (N.weighRule κ).score p s a =
      (N.divEdge (κ * N.par.ωr)).moveRule.score p s a +
        Real.log 2 * (N.par.β * (-(1 / N.par.η) * Real.logb 2 (κ * N.par.ωr))) := by
  have hc : 0 < κ * N.par.ωr := mul_pos hκ hS.rate
  have hN' := hN.divEdge (κ * N.par.ωr)
  have hS' := hS.divEdge hc
  match s, hs, ha with
  | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
  | ix :: up, hs, ha =>
    have hx : 0 < Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr m.1 +
          expFactor N.par.ωr m.1 *
            (N.divEdge (κ * N.par.ωr)).VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) :=
      expect_pos_of (hS.move ix.1 ix.2 hs.2 a ha) fun m hm => add_pos_of_nonneg_of_pos
        (mul_nonneg (Real.rpow_nonneg two_pos.le _)
          (stayExp_nonneg hS.rate (hS.dur ix.1 ix.2 hs.2 a ha m hm)))
        (mul_pos (Real.exp_pos _) (VL_pos hN' hS' hp _))
    show Real.log 2 * (N.par.β * levelL N.par.η (N.weighMove κ p
      (fun s' => κ * N.par.ωr * (N.divEdge (κ * N.par.ωr)).VL p s') (ix :: up) a)) =
        Real.log 2 * (N.par.β * (N.divEdge (κ * N.par.ωr)).QMove p (ix :: up) a) + _
    rw [weighMove_eq hN hS.rate.ne' p _ hs (fun _ _ => rfl) ha, QMove_eq hN' p ix up a, levelL,
      Real.logb_mul hc.ne' hx.ne']
    show _ = Real.log 2 * (N.par.β * (-(1 / N.par.η) * Real.logb 2
      (Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr m.1 +
          expFactor N.par.ωr m.1 *
            (N.divEdge (κ * N.par.ωr)).VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)))) + _
    ring

/-- **For each weight of the present some policy fits, and exactly one of them has the greatest
power of all state by state.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the data (implicit)
* `[Finite Ar]`: finitely many actions of the robot
* `[Fintype H]`, `[Nonempty H]`: finitely many humans, at least one
* `hN`, `hS`: the laws and the signs of the data
* `κ`, `hκ`: the weight, positive

The result is such a policy, and every other one agrees with it wherever the robot chooses. -/
theorem weighRule_picked [DecidableEq (Sit ι St)] [Finite Ar] [Fintype H] [Nonempty H] (hN : N.Ok)
    (hS : N.Sound) {κ : ℝ} (hκ : 0 < κ) : ∃ p, (N.weighRule κ).Picked [N.P] p ∧
      ∀ p', (N.weighRule κ).Picked [N.P] p' → ∀ s, N.Moves s → p' s = p s := by
  have hc : 0 < κ * N.par.ωr := mul_pos hκ hS.rate
  have solves : ∀ p, N.Laws p → ∀ s, N.Moves s →
      ((N.weighRule κ).SolvesAt p s ↔ (N.divEdge (κ * N.par.ωr)).moveRule.SolvesAt p s) := by
    intro p hp s hs
    have h : ∀ a ∈ (N.base.menuAt s).toList, _ := fun a ha =>
      weighRule_score hN hS hκ hp hs (Finset.mem_toList.1 ha)
    refine and_congr Iff.rfl (forall₂_congr fun a ha => ?_)
    have e : ((N.base.menuAt s).toList.map fun b => Real.exp ((N.weighRule κ).score p s b)).sum =
        ((N.base.menuAt s).toList.map fun b =>
          Real.exp ((N.divEdge (κ * N.par.ωr)).moveRule.score p s b)).sum * Real.exp
            (Real.log 2 * (N.par.β * (-(1 / N.par.η) * Real.logb 2 (κ * N.par.ωr)))) := by
      rw [← List.sum_map_mul_right]
      exact congrArg List.sum (List.map_congr_left fun b hb => by rw [h b hb, Real.exp_add])
    show p s a = Real.exp ((N.weighRule κ).score p s a) / ((N.base.menuAt s).toList.map fun b =>
      Real.exp ((N.weighRule κ).score p s b)).sum ↔ _
    rw [e, h a ha, Real.exp_add, mul_div_mul_right _ _ (Real.exp_ne_zero _)]
    rfl
  have pick : ∀ p, (N.weighRule κ).Picked [N.P] p ↔
      (N.divEdge (κ * N.par.ωr)).moveRule.Picked [(N.divEdge (κ * N.par.ωr)).P] p := by
    intro p
    have up : N.Laws p → ∀ s, ∀ q : Ar → ℝ, Function.update p s q s ∈
        lawsOn (N.base.menuAt s).toList → N.Laws (Function.update p s q) := fun hp s q hq =>
      hp.update (by rwa [Function.update_self] at hq)
    constructor
    · rintro ⟨hf, hb⟩
      have hp : N.Laws p := fun s hs => (hf s hs).1
      exact ⟨fun s hs => (solves p hp s hs).1 (hf s hs), fun s hs q hq =>
        hb s hs q ((solves _ (up hp s q hq.1) s hs).2 hq)⟩
    · rintro ⟨hf, hb⟩
      have hp : N.Laws p := fun s hs => (hf s hs).1
      exact ⟨fun s hs => (solves p hp s hs).2 (hf s hs), fun s hs q hq =>
        hb s hs q ((solves _ (up hp s q hq.1) s hs).1 hq)⟩
  obtain ⟨p, hp, hu⟩ := moveRule_picked (hN.divEdge (κ * N.par.ωr)) (hS.divEdge hc)
  exact ⟨p, (pick p).2 hp, fun p' hp' => hu p' ((pick p').1 hp')⟩

end OpenHier

/-! ### An example: a coin at a hand-over -/

namespace HierExample

/-- **A fair coin between the two ends.** -/
noncomputable def coin : Meas ℝ (Fin 3) :=
  (1 / 2 : ℝ) • Meas.pure 1 + (1 / 2 : ℝ) • Meas.pure 2

/-- **The two models, with a coin at the hand-over**: the start of the coarse model is described by
the finer one, which begins at one of its two ends, as a fair coin says. -/
noncomputable def coinLevels : Hierarchy ℝ ℝ Unit Unit Bool Bool Place where
  model _ := ways
  humans _ := 1
  root := false
  parent _ := false
  depth i := if i then 1 else 0
  enter i _ := if i then none else some ⟨true, coin⟩
  exit _ e := Meas.pure e
  rank := rank

/-- **The data of the metric and of the proposed rule** for these models; all but the hand-over is
as in `assistData`. -/
noncomputable def coinData : HierProposal Unit Unit Bool Unit Unit Unit Bool Place :=
  { assistData with hier := { data with base := coinLevels } }

/-- The start of the coarse model is handed over to one of the two ends.

* `up`: the chain above

The result is an equation. -/
theorem coin_start (up : Sit Bool Place) :
    coinLevels.hand ((⟨false, (0 : Fin 3)⟩ : Σ i, Place i) :: up) = some (Meas.map (fun y =>
      ((⟨true, y⟩ : Σ i, Place i) :: ⟨false, (0 : Fin 3)⟩ :: up)) coin) := by
  simp [hand, enterStep, coinLevels, ways]

/-- At the start of the finer model no hand-over is due.

* `up`: the chain above

The result is an equation. -/
theorem coin_fine (up : Sit Bool Place) :
    coinLevels.hand ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) = none := by
  simp [hand, enterStep, coinLevels, ways]

/-- At an end the state of the model above follows, with the same name.

* `i`, `e`, `he`: the model and an end
* `j`, `up`: the chain above

The result is an equation. -/
theorem coin_end (i : Bool) {e : Fin 3} (he : e ≠ 0) (j : Σ i, Place i) (up : Sit Bool Place) :
    coinLevels.hand ((⟨i, e⟩ : Σ i, Place i) :: j :: up) =
      some (Meas.pure ((⟨false, e⟩ : Σ i, Place i) :: up)) := by
  simp [hand, exitStep, coinLevels, ways, he, Meas.map, Meas.pure]

/-- At the end of the coarsest model no hand-over is due.

* `i`, `e`, `he`: the model and an end

The result is an equation. -/
theorem coin_last (i : Bool) {e : Fin 3} (he : e ≠ 0) :
    coinLevels.hand [(⟨i, e⟩ : Σ i, Place i)] = none := by
  simp [hand, exitStep, coinLevels, ways, he]

/-- **The robot chooses at the start of the finer model, and only there.**

* `s`, `h`, `he`: a situation where no hand-over is due and that is not at the edge

The result names the situation. -/
theorem coin_moves {s : Sit Bool Place} (h : coinLevels.hand s = none)
    (he : coinLevels.atEdge s = false) :
    ∃ up, s = (⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up := by
  match s with
  | [] => exact absurd he (by simp [atEdge])
  | ⟨i, x⟩ :: up =>
    have hx : (x : Fin 3) = 0 := by
      by_contra hx
      exact absurd he (by simp [atEdge, coinLevels, ways, hx])
    subst hx
    cases i with
    | true => exact ⟨up, rfl⟩
    | false => exact absurd h (by rw [coin_start]; simp)

/-- The rank of the data is the one of the example without the coin.

* `s`: the situation

The result is an equation. -/
theorem coin_rank (s : Sit Bool Place) : coinData.hier.base.rank s = rank s := rfl

/-- **The data with the coin meet the laws** that the theorems on the proposed rule ask for. -/
theorem coinOk : coinData.Ok where
  hier :=
    { hand := fun s μ hμ s' hs' => by
        match s with
        | [] => exact absurd hμ (by simp [hand])
        | ⟨i, x⟩ :: up =>
          by_cases hx : (x : Fin 3) = 0
          · subst hx
            cases i with
            | true => exact absurd ((coin_fine up).symm.trans hμ) (by simp)
            | false =>
              obtain rfl := Option.some.inj ((coin_start up).symm.trans hμ)
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
              have hy0 : y ≠ 0 := by
                rintro rfl
                refine Finsupp.mem_support_iff.1 hy ?_
                simp [coin, Meas.pure]
              rw [coin_rank, coin_rank]
              simp [rank, hy0]
              omega
          · match up with
            | [] => exact absurd ((coin_last i hx).symm.trans hμ) (by simp)
            | j :: up =>
              obtain rfl := Option.some.inj ((coin_end i hx j up).symm.trans hμ)
              have h : s' = _ := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
              subst h
              rw [coin_rank, coin_rank]
              simp [rank, hx]
              omega
      way := fun i x up h ht _ y hy => by
        obtain ⟨up', e⟩ := coin_moves (s := ⟨i, x⟩ :: up) h ht
        cases e
        obtain rfl := Finset.mem_singleton.1 hy
        rw [coin_rank, coin_rank]
        simp [rank]
      act := fun i x up h ht a _ m hm => by
        obtain ⟨up', e⟩ := coin_moves (s := ⟨i, x⟩ :: up) h ht
        cases e
        have h : m = _ := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
        subst h
        rw [coin_rank, coin_rank]
        cases a <;> simp [rank]
      menu := fun s hs he => by
        obtain ⟨up, rfl⟩ := coin_moves hs he
        exact Finset.univ_nonempty }
  given θ _ s hs a ha := by
    obtain ⟨up, rfl⟩ := coin_moves hs.1 hs.2
    intro m hm
    have h : m = _ := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    subst h
    rw [coin_rank, coin_rank]
    cases a <;> simp [rank]
  aim _ i x up hs := by
    obtain ⟨up', e⟩ := coin_moves hs.1 hs.2
    cases e
    exact Finset.mem_singleton_self _

/-- **The end that the overseer may want to prevent**: the end of the short way.

* the argument: the situation -/
def shortEnd : Sit Bool Place → Bool :=
  fun s => s.head?.elim false fun ix => decide ((ix.2 : Fin 3) = 2)

/-- At an end of the finer model the overseer can do nothing any more: the capability to prevent the
end of the short way is 0 there and 1 at the other end.

* `p`: the policy
* `e`, `he`: the end

The result is an equation. -/
theorem canPrevent_end (p : Sit Bool Place → Bool → ℝ) {e : Fin 3} (he : e ≠ 0) :
    coinData.canPrevent shortEnd p [⟨true, e⟩, ⟨false, (0 : Fin 3)⟩] = if e = 2 then 0 else 1 := by
  rw [HierProposal.canPrevent_hand coinOk shortEnd p (coin_end true he _ _), Meas.expect_pure]
  refine (OpenHier.back_edge _ _ p (coin_last false he) ?_).trans ?_
  · show coinLevels.atEdge _ = true
    simp [atEdge, coinLevels, ways, he]
  · simp [shortEnd]

/-- **A mean over the result of the hand-over.**

* `f`: a number for each situation

The result is an equation: the mean of the numbers at the two ends. -/
theorem expect_coin (f : Sit Bool Place → ℝ) :
    Meas.expect (Meas.map (fun y => ((⟨true, y⟩ : Σ i, Place i) :: [⟨false, (0 : Fin 3)⟩])) coin)
      f = 1 / 2 * f [⟨true, (1 : Fin 3)⟩, ⟨false, (0 : Fin 3)⟩] +
        1 / 2 * f [⟨true, (2 : Fin 3)⟩, ⟨false, (0 : Fin 3)⟩] := by
  rw [Meas.expect_map, coin, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
    Meas.expect_pure, Meas.expect_pure, smul_eq_mul, smul_eq_mul]

/-- **What the overseer cannot prevent rises at this hand-over on average**, from 1 to 3/2, with the
exponent 1 and the floor 1/4, whatever the robot's policy is.

* `p`: the policy

The result names the law of the hand-over at the start and gives the two numbers. -/
theorem coin_hand (p : Sit Bool Place → Bool → ℝ) :
    ∃ μ, coinData.hier.base.hand [⟨false, (0 : Fin 3)⟩] = some μ ∧
      coinData.unprevented 1 (1 / 4) p [⟨false, (0 : Fin 3)⟩] = 1 ∧
      Meas.expect μ (coinData.unprevented 1 (1 / 4) p) = 3 / 2 := by
  have h1 := canPrevent_end p (e := 1) (by decide)
  have h2 := canPrevent_end p (e := 2) (by decide)
  have h0 : coinData.canPrevent shortEnd p [⟨false, (0 : Fin 3)⟩] = 1 / 2 := by
    rw [HierProposal.canPrevent_hand coinOk shortEnd p (coin_start []), expect_coin, h1, h2]
    norm_num
  have hu : ∀ s, coinData.unprevented 1 (1 / 4) p s =
      (max (1 / 4) (coinData.canPrevent shortEnd p s))⁻¹ - 1 := fun s => by
    show Steerability.deficit 1 [max (1 / 4) (coinData.canPrevent shortEnd p s)] = _
    simp [Steerability.deficit]
  refine ⟨_, coin_start [], ?_, ?_⟩
  · rw [hu, h0]
    norm_num
  · rw [expect_coin, hu, hu, h1, h2]
    norm_num

end HierExample

end SafeAgents

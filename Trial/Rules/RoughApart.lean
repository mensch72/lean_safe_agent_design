import SafeAgents.Power.CompoundStretch
import Trial.Rules.RoughForecast
import Trial.Rules.RoughTables
import Trial.Rules.TeamWeak

/-!
# Errors of the robot's model that have nothing to do with each other

The bounds of `Trial/Rules/RoughLimits.lean` allow all errors of the model to go in the same
direction: a chance `δ` that is misplaced in each of `n` steps can add up to `n δ`. Here the errors
are drawn by chance, those of different steps have nothing to do with each other, and in each step
the model is right on average.

* `Events.Apart`: what this means. Every situation belongs to a *part* of the play, and later
  situations belong to later parts. For each part an error is drawn, independently of the other
  parts, so a play meets each error at most once. The parts can be the moments of the play, or the
  single situations if there are finitely many.
* **On average over the draws the model is right** (`Events.Apart.mean_drawn`), for the mean of
  every number at the end of the play.
* **In a single world the error is of the size `√n δ` and not `n δ`** (`Events.Apart.square_drawn`):
  the mean square of the error is at most `n δ²`. So it is rarely much larger
  (`Events.Apart.rare_drawn`).
* What this means for a robot that helps within limits: on average over the draws its three limits
  hold without any error (`HierProposal.KeepsLimits.harm_apart`, `.power_apart`, `.steer_apart`),
  and in a single world the limit on harm is rarely missed by much more than `√n δ`
  (`HierProposal.KeepsLimits.harm_apart_rare`).
* **It is not enough that the model is right on average in each step, if the errors hang together**
  (`TwoBridges.together`): two bridges are built by the same firm, which builds only weak bridges or
  only sound ones. The robot knows that a bridge is weak with the chance 1/2 and takes the two for
  independent. Then it expects that both are weak with the chance 1/4, and it is 1/2.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

variable {H A Ar ι J Ξ : Type} {St : ι → Type}

/-! ### Means over the draws -/

section Draws

variable [Fintype J] [DecidableEq J] {t : J → Finset Ξ} {w : J → Ξ → ℝ}

/-- **The mean over the draws**: for each part `j` an error is drawn with the chances `w j`,
independently of the other parts.

* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances
* `J`: the parts of a play (implicit)
* `Ξ`: the possible errors (implicit)
* `F`: a number for each draw

The result is the mean, a number. -/
def drawMean (t : J → Finset Ξ) (w : J → Ξ → ℝ) (F : (J → Ξ) → ℝ) : ℝ :=
  ∑ θ ∈ Fintype.piFinset t, joint w θ * F θ

/-- Only draws that are possible matter.

* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `J`: the parts of a play (implicit)
* `Ξ`: the possible errors (implicit)
* `F`, `G`: a number for each draw (implicit)
* `h`: the two numbers agree for every possible draw

The result is the equation. -/
theorem drawMean_congr {F G : (J → Ξ) → ℝ} (h : ∀ θ ∈ Fintype.piFinset t, F θ = G θ) :
    drawMean t w F = drawMean t w G :=
  sum_congr rfl fun θ hθ => by rw [h θ hθ]

/-- The mean of a constant.

* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `J`: the parts of a play (implicit)
* `Ξ`: the possible errors (implicit)
* `hw`: they are chances
* `c`: a number

The result is the equation. -/
theorem drawMean_const (hw : w ∈ lawsOf t) (c : ℝ) : drawMean t w (fun _ => c) = c := by
  unfold drawMean
  rw [← Finset.sum_mul, laws_sum (joint_mem hw), one_mul]

/-- The mean is additive.

* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `J`, `Ξ`, `F`, `G`: as in `drawMean_congr`

The result is the equation. -/
theorem drawMean_add (F G : (J → Ξ) → ℝ) :
    drawMean t w (fun θ => F θ + G θ) = drawMean t w F + drawMean t w G := by
  unfold drawMean
  rw [← sum_add_distrib]
  exact sum_congr rfl fun θ _ => mul_add _ _ _

/-- A factor goes out of the mean.

* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `J`: the parts of a play (implicit)
* `Ξ`: the possible errors (implicit)
* `c`: a number
* `F`: a number for each draw

The result is the equation. -/
theorem drawMean_mul (c : ℝ) (F : (J → Ξ) → ℝ) :
    drawMean t w (fun θ => c * F θ) = c * drawMean t w F := by
  unfold drawMean
  rw [Finset.mul_sum]
  exact sum_congr rfl fun θ _ => by ring

/-- A number that is never larger has no larger mean.

* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `J`, `Ξ`, `F`, `G`: as in `drawMean_congr`
* `hw`: they are chances
* `h`: the first one is never larger

The result is the inequality. -/
theorem drawMean_mono (hw : w ∈ lawsOf t) {F G : (J → Ξ) → ℝ}
    (h : ∀ θ ∈ Fintype.piFinset t, F θ ≤ G θ) : drawMean t w F ≤ drawMean t w G :=
  sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_left (h θ hθ) ((joint_mem hw).1 θ)

/-- The mean over the draws and a mean over results can be taken in either order.

* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `J`: the parts of a play (implicit)
* `Ξ`: the possible errors (implicit)
* `α`, `μ`: the possible results and their probabilities
* `g`: the number for each draw and result

The result is the equation. -/
theorem drawMean_expect {α : Type} (μ : Meas ℝ α) (g : (J → Ξ) → α → ℝ) :
    drawMean t w (fun θ => Meas.expect μ (g θ)) =
      Meas.expect μ fun x => drawMean t w fun θ => g θ x := by
  unfold drawMean
  have h1 := compound_expect_sum_mul μ (Fintype.piFinset t) (fun θ x => g θ x) fun θ => joint w θ
  have h2 : (fun x => ∑ θ ∈ Fintype.piFinset t, joint w θ * g θ x) =
      fun x => ∑ θ ∈ Fintype.piFinset t, g θ x * joint w θ :=
    funext fun x => sum_congr rfl fun θ _ => mul_comm _ _
  rw [h2, h1]
  exact sum_congr rfl fun θ _ => mul_comm _ _

/-- **One error can be drawn first**, and then the others.

* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `J`: the parts of a play (implicit)
* `Ξ`: the possible errors (implicit)
* `[DecidableEq Ξ]`: equality of errors is decided
* `hw`: they are chances
* `j`: the part whose error is drawn first
* `F`: a number for each draw

The result is the equation. -/
theorem drawMean_split [DecidableEq Ξ] (hw : w ∈ lawsOf t) (j : J) (F : (J → Ξ) → ℝ) :
    drawMean t w F = ∑ x ∈ t j, w j x * drawMean t w fun θ => F (Function.update θ j x) := by
  unfold drawMean
  rw [← sum_meanIf t w j]
  exact sum_congr rfl fun x hx => by rw [meanIf_eq_mean hw hx]

end Draws

/-- The square of a mean is at most the mean of the squares.

* `α`, `μ`, `hμ`: the possible results and their probabilities
* `f`: the number for each result

The result is the inequality. -/
theorem sq_expect_le {α : Type} {μ : Meas ℝ α} (hμ : Meas.IsProb μ) (f : α → ℝ) :
    Meas.expect μ f ^ 2 ≤ Meas.expect μ fun x => f x ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = Meas.expect μ f := ⟨_, rfl⟩
  have h1 : 0 ≤ Meas.expect μ fun x => (f x - m) ^ 2 := by
    have h2 := Meas.expect_mono (f := fun _ => (0 : ℝ)) hμ.1 fun x _ => sq_nonneg (f x - m)
    rwa [compound_expect_const, zero_mul] at h2
  have h3 : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 + (-(2 * m) * f x + m ^ 2) :=
    funext fun x => by ring
  have h4 := Meas.expect_smul_fun μ (-(2 * m)) f
  simp only [smul_eq_mul] at h4
  rw [h3, Meas.expect_add_fun, Meas.expect_add_fun, h4, compound_expect_const, hμ.2, mul_one,
    ← hm] at h1
  rw [← hm]
  linarith

namespace Events

/-- **The world for given errors**: at each situation the law belongs to the error of its part.

* `ι`: the names of the models (implicit)
* `J`: the parts of a play (implicit)
* `Ξ`: the possible errors (implicit)
* `St`: the states of each model (implicit)
* `part`: the part of the play to which a situation belongs
* `L`: the law of the next situation for each error
* `θ`: the errors drawn

The result is the law of the next situation, for each past and situation. -/
def drawn (part : Sit ι St → J) (L : Ξ → Events ι St) (θ : J → Ξ) : Events ι St :=
  fun past s => L (θ (part s)) past s

variable [Fintype J] [DecidableEq J] [Preorder J]

/-- **Errors that have nothing to do with each other**: for each part of the play an error is drawn,
independently of the other parts, and in each step the model is right on average.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `t`, `w`: for each part the possible errors and their chances
* `J`: the parts of a play (implicit)
* `Ξ`: the possible errors (implicit)
* `[Preorder J]`: the parts have an order; a later part is smaller
* `N`: the hierarchy
* `part`: the part of the play to which a situation belongs
* `L`: the law of the next situation for each error
* `E₀`: the robot's model with what the robot does
* `n`: how many steps are left at most

The result is the statement about the errors. -/
structure Apart (N : OpenHier H A Ar ι St) (t : J → Finset Ξ) (w : J → Ξ → ℝ)
    (part : Sit ι St → J) (L : Ξ → Events ι St) (E₀ : Events ι St) (n : Sit ι St → ℕ) : Prop where
  /-- the chances of the errors are chances -/
  laws : w ∈ lawsOf t
  /-- for each error the chances of the next situations are chances -/
  prob : ∀ past s, N.ended s = false → ∀ x ∈ t (part s), Meas.IsProb (L x past s)
  /-- each step leaves fewer steps -/
  shorter : ∀ past s, N.ended s = false → ∀ x ∈ t (part s), ∀ s' ∈ (L x past s).support, n s' < n s
  /-- the next situation belongs to a later part -/
  later : ∀ past s, N.ended s = false → ∀ x ∈ t (part s), ∀ s' ∈ (L x past s).support,
    part s' < part s
  /-- in each step the model is right on average -/
  mean : ∀ past s, N.ended s = false → ∀ f : Sit ι St → ℝ,
    ∑ x ∈ t (part s), w (part s) x * Meas.expect (L x past s) f = Meas.expect (E₀ past s) f
  /-- by the model every play ends -/
  runs : N.Runs E₀ n

variable {N : OpenHier H A Ar ι St} {t : J → Finset Ξ} {w : J → Ξ → ℝ} {part : Sit ι St → J}
  {L : Ξ → Events ι St} {E₀ : Events ι St} {n : Sit ι St → ℕ}

/-- Every play ends, whatever is drawn.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `J`, `Ξ`, `[Preorder J]`, `N`, `part`, `L`, `E₀`, `n`: as in `Apart`
* `h`: the errors of different parts have nothing to do with each other
* `θ`, `hθ`: the errors drawn

The result is that every play ends. -/
theorem Apart.drawn_runs (h : Apart N t w part L E₀ n) {θ : J → Ξ}
    (hθ : θ ∈ Fintype.piFinset t) : N.Runs (drawn part L θ) n where
  prob past s hs := h.prob past s hs _ (Fintype.mem_piFinset.1 hθ _)
  shorter past s hs := h.shorter past s hs _ (Fintype.mem_piFinset.1 hθ _)

/-- What follows a situation depends on the errors of its part and of later parts only.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `J`, `Ξ`, `[Preorder J]`, `N`, `part`, `L`, `E₀`, `n`: as in `Apart`
* `h`: the errors of different parts have nothing to do with each other
* `e`: the number at the end of the play
* `θ`, `hθ`: the errors drawn
* `θ'`, `hθ'`: other errors that can be drawn
* `s`: the present situation
* `past`: the situations so far, the last one first

The result is the equation. -/
theorem Apart.drawn_blind (h : Apart N t w part L E₀ n) (e : Sit ι St → ℝ) {θ θ' : J → Ξ}
    (hθ : θ ∈ Fintype.piFinset t) (hθ' : θ' ∈ Fintype.piFinset t) (s : Sit ι St) :
    ∀ past, (∀ j, j ≤ part s → θ j = θ' j) →
      N.endIn (drawn part L θ) n e s past = N.endIn (drawn part L θ') n e s past := by
  refine OpenHier.runs_induction (h.drawn_runs hθ) (T := fun s past => (∀ j, j ≤ part s →
    θ j = θ' j) → N.endIn (drawn part L θ) n e s past = N.endIn (drawn part L θ') n e s past)
    (fun s past hs _ => ?_) (fun s past hs ih hj => ?_) s
  · rw [OpenHier.endIn_ended e hs, OpenHier.endIn_ended e hs]
  · rw [OpenHier.endIn_step (h.drawn_runs hθ) e hs, OpenHier.endIn_step (h.drawn_runs hθ') e hs]
    have h1 : drawn part L θ' past s = drawn part L θ past s := by
      show L (θ' (part s)) past s = L (θ (part s)) past s
      rw [hj _ (le_refl _)]
    rw [h1]
    exact Meas.expect_congr fun s' hs' => ih s' hs' fun j hj' =>
      hj j (hj'.trans (h.later past s hs _ (Fintype.mem_piFinset.1 hθ _) s' hs').le)

/-- One step, if the error of the present part is known: the rest does not depend on it.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `J`, `Ξ`, `[Preorder J]`, `N`, `part`, `L`, `E₀`, `n`: as in `Apart`
* `h`: the errors of different parts have nothing to do with each other
* `e`: the number at the end of the play
* `s`: the present situation (implicit)
* `hs`: the play has not ended
* `past`: the situations so far, the last one first
* `x`, `hx`: the error of the present part
* `θ`, `hθ`: the errors drawn

The result is the equation. -/
theorem Apart.drawn_step (h : Apart N t w part L E₀ n) (e : Sit ι St → ℝ) {s : Sit ι St}
    (hs : N.ended s = false) (past : List (Sit ι St)) {x : Ξ} (hx : x ∈ t (part s)) {θ : J → Ξ}
    (hθ : θ ∈ Fintype.piFinset t) :
    N.endIn (drawn part L (Function.update θ (part s) x)) n e s past =
      Meas.expect (L x past s) fun s' => N.endIn (drawn part L θ) n e s' (s :: past) := by
  have hu : Function.update θ (part s) x ∈ Fintype.piFinset t := Fintype.mem_piFinset.2 fun j => by
    obtain rfl | hj := eq_or_ne j (part s)
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact Fintype.mem_piFinset.1 hθ j
  rw [OpenHier.endIn_step (h.drawn_runs hu) e hs]
  have h1 : drawn part L (Function.update θ (part s) x) past s = L x past s := by
    show L (Function.update θ (part s) x (part s)) past s = _
    rw [Function.update_self]
  rw [h1]
  exact Meas.expect_congr fun s' hs' => h.drawn_blind e hu hθ s' _ fun j hj =>
    Function.update_of_ne (fun hj' =>
      absurd (h.later past s hs x hx s' hs') (not_lt_of_ge (hj'.ge.trans hj))) _ _

/-- **On average over the draws the model is right.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `J`: the parts of a play (implicit)
* `Ξ`: the possible errors (implicit)
* `[Preorder J]`: the parts have an order; a later part is smaller
* `N`: the hierarchy (implicit)
* `part`: the part of the play to which a situation belongs (implicit)
* `L`: the law of the next situation for each error (implicit)
* `E₀`: the robot's model with what the robot does (implicit)
* `n`: how many steps are left at most (implicit)
* `[DecidableEq Ξ]`: equality of errors is decided
* `h`: the errors of different parts have nothing to do with each other
* `e`: the number at the end of the play
* `s`: the present situation
* `past`: the situations so far, the last one first

The result is the equation. -/
theorem Apart.mean_drawn [DecidableEq Ξ] (h : Apart N t w part L E₀ n) (e : Sit ι St → ℝ)
    (s : Sit ι St) : ∀ past,
      drawMean t w (fun θ => N.endIn (drawn part L θ) n e s past) = N.endIn E₀ n e s past := by
  induction hk : n s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    intro past
    cases hs : N.ended s with
    | true =>
      simp only [OpenHier.endIn_ended e hs]
      exact drawMean_const h.laws _
    | false =>
      rw [drawMean_split h.laws (part s), OpenHier.endIn_step h.runs e hs, ← h.mean past s hs]
      refine sum_congr rfl fun x hx => congrArg (w (part s) x * ·) ?_
      rw [drawMean_congr fun θ hθ => h.drawn_step e hs past hx hθ, drawMean_expect]
      exact Meas.expect_congr fun s' hs' =>
        ih _ (hk ▸ h.shorter past s hs x hx s' hs') s' rfl _

/-- **In a single world the error is of the size `√n c`**: if in each step the error drawn there
changes the mean of what follows by the model by at most `c`, the mean square of the whole error is
at most `n c²`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `J`: the parts of a play (implicit)
* `Ξ`: the possible errors (implicit)
* `[Preorder J]`: the parts have an order; a later part is smaller
* `N`: the hierarchy (implicit)
* `part`: the part of the play to which a situation belongs (implicit)
* `L`: the law of the next situation for each error (implicit)
* `E₀`: the robot's model with what the robot does (implicit)
* `n`: how many steps are left at most (implicit)
* `[DecidableEq Ξ]`: equality of errors is decided
* `h`: the errors of different parts have nothing to do with each other
* `e`: the number at the end of the play
* `c`, `hc`: a bound on how much the error drawn at one step changes the mean of what follows by the
  model
* `s`: the present situation
* `past`: the situations so far, the last one first

The result is the inequality. -/
theorem Apart.square_drawn [DecidableEq Ξ] (h : Apart N t w part L E₀ n) (e : Sit ι St → ℝ) {c : ℝ}
    (hc : ∀ past s, N.ended s = false → ∀ x ∈ t (part s),
      |Meas.expect (L x past s) (fun s' => N.endIn E₀ n e s' (s :: past)) -
        Meas.expect (E₀ past s) fun s' => N.endIn E₀ n e s' (s :: past)| ≤ c) (s : Sit ι St) :
    ∀ past, drawMean t w (fun θ =>
      (N.endIn (drawn part L θ) n e s past - N.endIn E₀ n e s past) ^ 2) ≤ n s * c ^ 2 := by
  induction hk : n s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    intro past
    cases hs : N.ended s with
    | true =>
      simp only [OpenHier.endIn_ended e hs, sub_self]
      rw [drawMean_const h.laws]
      have h1 : 0 ≤ (m : ℝ) * c ^ 2 := by positivity
      simpa using h1
    | false =>
      obtain ⟨V, hV⟩ : ∃ V, V = fun s' => N.endIn E₀ n e s' (s :: past) := ⟨_, rfl⟩
      obtain ⟨v, hv⟩ : ∃ v, v = N.endIn E₀ n e s past := ⟨_, rfl⟩
      have hv' : v = Meas.expect (E₀ past s) V := by rw [hv, hV, OpenHier.endIn_step h.runs e hs]
      rw [← hv, drawMean_split h.laws (part s)]
      have key : ∀ x ∈ t (part s), drawMean t w (fun θ =>
          (N.endIn (drawn part L (Function.update θ (part s) x)) n e s past - v) ^ 2) ≤
            m * c ^ 2 := by
        intro x hx
        have hp := h.prob past s hs x hx
        obtain ⟨B, hB⟩ : ∃ B, B = Meas.expect (L x past s) V - v := ⟨_, rfl⟩
        have hBc : B ^ 2 ≤ c ^ 2 := by
          have h1 := hc past s hs x hx
          rw [← hV, ← hv', ← hB] at h1
          exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
        obtain ⟨X, hX⟩ : ∃ X, X = fun (θ : J → Ξ) s' =>
          N.endIn (drawn part L θ) n e s' (s :: past) := ⟨_, rfl⟩
        have h2 : ∀ θ ∈ Fintype.piFinset t,
            (N.endIn (drawn part L (Function.update θ (part s) x)) n e s past - v) ^ 2 =
              Meas.expect (L x past s) (fun s' => X θ s' - V s') ^ 2 +
                (2 * B * Meas.expect (L x past s) (fun s' => X θ s' - V s') + B ^ 2) := by
          intro θ hθ
          rw [h.drawn_step e hs past hx hθ, expect_sub_fun, hB]
          show (Meas.expect (L x past s) (fun s' => N.endIn (drawn part L θ) n e s' (s :: past)) -
            v) ^ 2 = _
          rw [hX]
          ring
        rw [drawMean_congr h2, drawMean_add, drawMean_add, drawMean_mul, drawMean_const h.laws]
        -- the mean of the part that is still to come is 0
        have h3 : drawMean t w (fun θ => Meas.expect (L x past s) fun s' => X θ s' - V s') = 0 := by
          rw [drawMean_expect]
          have h4 : ∀ s', drawMean t w (fun θ => X θ s' - V s') = 0 := fun s' => by
            have h5 := drawMean_add (t := t) (w := w) (fun θ => X θ s') fun _ => -V s'
            rw [drawMean_const h.laws] at h5
            simp only [← sub_eq_add_neg] at h5
            rw [h5, hX, hV]
            exact sub_eq_zero.2 (h.mean_drawn e s' (s :: past))
          simp only [h4]
          rw [compound_expect_const, zero_mul]
        have h4 : drawMean t w (fun θ => Meas.expect (L x past s) (fun s' => X θ s' - V s') ^ 2) ≤
            (m - 1) * c ^ 2 := by
          refine (drawMean_mono h.laws fun θ _ => sq_expect_le hp _).trans ?_
          rw [drawMean_expect]
          refine (Meas.expect_mono (g := fun _ => (m - 1) * c ^ 2) hp.1 fun s' hs' => ?_).trans_eq
            (by rw [compound_expect_const, hp.2, mul_one])
          have h5 := h.shorter past s hs x hx s' hs'
          have h6 := ih _ (hk ▸ h5) s' rfl (s :: past)
          have h7 : ((n s' : ℕ) : ℝ) ≤ m - 1 := by
            have h8 : n s' + 1 ≤ m := hk ▸ h5
            have h9 : ((n s' : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast h8
            linarith
          rw [hX, hV]
          exact h6.trans (mul_le_mul_of_nonneg_right h7 (sq_nonneg c))
        rw [h3]
        linarith
      calc _ ≤ ∑ x ∈ t (part s), w (part s) x * (m * c ^ 2) := sum_le_sum fun x hx =>
            mul_le_mul_of_nonneg_left (key x hx) ((h.laws (part s)).1 x)
        _ = m * c ^ 2 := by rw [← Finset.sum_mul, lawsOf_sum h.laws, one_mul]

/-- **A much larger error is rare**: the chance that a world is drawn in which the mean at the end
exceeds the one by the model by `a` or more is at most `n c²/a²`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `J`: the parts of a play (implicit)
* `Ξ`: the possible errors (implicit)
* `[Preorder J]`: the parts have an order; a later part is smaller
* `N`: the hierarchy (implicit)
* `part`: the part of the play to which a situation belongs (implicit)
* `L`: the law of the next situation for each error (implicit)
* `E₀`: the robot's model with what the robot does (implicit)
* `n`: how many steps are left at most (implicit)
* `[DecidableEq Ξ]`: equality of errors is decided
* `h`: the errors of different parts have nothing to do with each other
* `e`: the number at the end of the play
* `c`, `hc`: a bound on how much the error drawn at one step changes the mean of what follows by the
  model
* `a`, `ha`: how much larger, a positive number
* `s`: the present situation
* `past`: the situations so far, the last one first

The result is the inequality. -/
theorem Apart.rare_drawn [DecidableEq Ξ] (h : Apart N t w part L E₀ n) (e : Sit ι St → ℝ) {c : ℝ}
    (hc : ∀ past s, N.ended s = false → ∀ x ∈ t (part s),
      |Meas.expect (L x past s) (fun s' => N.endIn E₀ n e s' (s :: past)) -
        Meas.expect (E₀ past s) fun s' => N.endIn E₀ n e s' (s :: past)| ≤ c) {a : ℝ} (ha : 0 < a)
    (s : Sit ι St) (past : List (Sit ι St)) :
    drawMean t w (fun θ => if N.endIn E₀ n e s past + a ≤ N.endIn (drawn part L θ) n e s past
      then 1 else 0) ≤ n s * c ^ 2 / a ^ 2 := by
  have h1 := h.square_drawn e hc s past
  have h2 : drawMean t w (fun θ =>
      if N.endIn E₀ n e s past + a ≤ N.endIn (drawn part L θ) n e s past then 1 else 0) ≤
        drawMean t w fun θ => (a ^ 2)⁻¹ *
          (N.endIn (drawn part L θ) n e s past - N.endIn E₀ n e s past) ^ 2 := by
    refine drawMean_mono h.laws fun θ _ => ?_
    split_ifs with h3
    · rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ ha.le (by linarith) 2
    · positivity
  rw [drawMean_mul] at h2
  refine h2.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end Events

/-! ### The limit on harm -/

namespace HierProposal

variable {B Γ Θ : Type} {D : HierProposal H A Ar B Γ Θ ι St} [Fintype H] {b : Strengths} {κ : ℕ}
  {ε : ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ} {U : ℝ} {j : ℕ}
  {n k : Sit ι St → ℕ} {δ : ℝ} [Fintype J] [DecidableEq J] [Preorder J] {t : J → Finset Ξ}
  {w : J → Ξ → ℝ} {part : Sit ι St → J} {L : Ξ → Events ι St} {E₀ E : Events ι St}

omit [Fintype H] in
/-- The chance of harm lies between 0 and 1 in every world.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, the parts of a proposal (outcomes to be helped
  with, present goals, tasks of an overseer) (implicit)
* `D`: the hierarchy with what the robot wants to keep (implicit)
* `n`: how many steps are left at most (implicit)
* `E`, `hE`: the world, in which every play ends
* `s`: the present situation
* `past`: the situations so far, the last one first

The result is both inequalities. -/
theorem harmIn_range (hE : D.hier.Runs E n) (s : Sit ι St) :
    ∀ past, 0 ≤ D.harmIn E n s past ∧ D.harmIn E n s past ≤ 1 := by
  refine OpenHier.runs_induction hE (T := fun s past => 0 ≤ D.harmIn E n s past ∧
    D.harmIn E n s past ≤ 1) (fun s past hs => ?_) (fun s past hs ih => ?_) s
  · unfold harmIn
    rw [OpenHier.endIn_ended _ hs, harmEnd]
    split_ifs <;> norm_num
  · have hp := hE.prob past s hs
    have h1 := Meas.expect_mono (f := fun _ => (0 : ℝ)) hp.1 fun s' hs' => (ih s' hs').1
    have h2 := Meas.expect_mono (g := fun _ => (1 : ℝ)) hp.1 fun s' hs' => (ih s' hs').2
    rw [compound_expect_const, hp.2, mul_one] at h1 h2
    unfold harmIn at h1 h2 ⊢
    rw [OpenHier.endIn_step hE _ hs]
    exact ⟨h1, h2⟩

/-- **The limit on harm holds on average over the draws, without any error**: let the errors of
different parts have nothing to do with each other, and let the robot's model be right on average in
each step. Then the mean chance of harm is at most the least one in the model plus
`k (α U + ln j)/b_R`.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, the parts of a proposal (outcomes to be helped
  with, present goals, tasks of an overseer) (implicit)
* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `p`, `U`, `j`: what the robot does; a bound on what assistance is worth to it, and on the number
  of its actions at a choice (implicit)
* `J`: the parts of a play (implicit)
* `Ξ`: the possible errors (implicit)
* `D`: the hierarchy with what the robot wants to keep (implicit)
* `[Fintype H]`: finitely many players
* `b`: the strengths of the limits (implicit)
* `κ`, `ε`: the horizon and the error rate for the present goal (implicit)
* `r`, `m`: the references for long-term power and for what an overseer cannot prevent (implicit)
* `n`: how many steps are left at most (implicit)
* `k`: how many choices of the robot are still to come (implicit)
* `[Preorder J]`: the parts have an order; a later part is smaller
* `part`: the part of the play to which a situation belongs (implicit)
* `L`: the law of the next situation for each error (implicit)
* `E₀`: the robot's model with what the robot does (implicit)
* `[DecidableEq Ξ]`: equality of errors is decided
* `h`: the robot keeps the limits
* `hb`: the limit on harm has a positive strength
* `hD`: the hierarchy is well formed
* `hS`: all chances are chances
* `hA`: the errors of different parts have nothing to do with each other
* `hk`: at most this many choices of the robot are still to come
* `h0`: the model misplaces nothing against the hierarchy with what the robot does
* `s`: the present situation
* `past`: the situations so far, the last one first

The result is the inequality. -/
theorem KeepsLimits.harm_apart [DecidableEq Ξ] (h : D.KeepsLimits b κ ε D.harmLeast r m p U j)
    (hb : 0 < b.harm) (hD : D.Ok) (hS : D.hier.Sound) (hA : Events.Apart D.hier t w part L E₀ n)
    (hk : D.hier.Counts E₀ k) (h0 : D.hier.Close E₀ (fun _ => p) 0) (s : Sit ι St)
    (past : List (Sit ι St)) :
    drawMean t w (fun θ => D.harmIn (Events.drawn part L θ) n s past) ≤
      D.leastHarm s + k s * (budget b U j / b.harm) := by
  have h1 := h.harm_world hb hD hS hA.runs hk (le_refl 0) zero_le_one h0 s past
  rw [sub_zero, one_pow, sub_self, add_zero] at h1
  unfold harmIn at h1 ⊢
  rw [hA.mean_drawn]
  exact h1

/-- **The limit on long-term power holds on average over the draws, without any error**: averaged
over the draws, the long-term power of all falls by at most the budgets of the choices.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, the parts of a proposal (outcomes to be helped
  with, present goals, tasks of an overseer) (implicit)
* `J`, `[Fintype J]`, `[DecidableEq J]`, `[Preorder J]`: the parts of a play, finitely many, whose
  equality is decided; a later part is smaller
* `Ξ`, `[DecidableEq Ξ]`: the possible errors, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `part`: the part of the play to which a situation belongs (implicit)
* `L`: the law of the next situation for each error (implicit)
* `E₀`: the robot's model with what the robot does (implicit)
* `n`, `k`: how many steps and how many choices of the robot are left at most (implicit)
* `D`: the hierarchy with what the robot wants to keep (implicit)
* `b`: the strengths of the limits (implicit)
* `κ`, `ε`: the exponent and the floor in the measure of what the overseer can no longer prevent
  (implicit)
* `harm`, `r`, `m`: the way to count the contribution to harm, and the references for long-term
  power and for the overseer (implicit)
* `p`, `U`, `j`: what the robot does; a bound on what assistance is worth to it, and on the number
  of its actions at a choice (implicit)
* `h`: the robot keeps the limits
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `β`, `hβ0`, `hβ`: a lower bound on the strength of this limit, which is positive
* `hr`: the reference for long-term power is at least the present level
* `hη`: the exponent of the levels of long-term power is positive
* `hD`, `hS`: the hierarchy is well formed, and all chances are chances
* `lo`, `R`, `hL`: long-term power lies between `lo` and `lo + R`
* `hA`: the errors of different parts have nothing to do with each other
* `hk`: at most `k` choices of the robot are still to come
* `h0`: the model misplaces nothing against the hierarchy with what the robot does
* `s`: the present situation
* `past`: the situations so far, the last one first

The result is the inequality. -/
theorem KeepsLimits.power_apart [Nonempty H] [DecidableEq Ξ]
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (h : D.KeepsLimits b κ ε harm r m p U j)
    {β : ℝ} (hβ0 : 0 < β) (hβ : ∀ x, β ≤ b.power x)
    (hr : ∀ s, D.hier.Moves s → D.hier.L p s ≤ r p s) (hη : 0 < D.hier.par.η) (hD : D.Ok)
    (hS : D.hier.Sound) (hA : Events.Apart D.hier t w part L E₀ n) (hk : D.hier.Counts E₀ k)
    (h0 : D.hier.Close E₀ (fun _ => p) 0) {lo R : ℝ}
    (hL : ∀ s, lo ≤ D.hier.L p s ∧ D.hier.L p s ≤ lo + R) (s : Sit ι St)
    (past : List (Sit ι St)) :
    D.hier.L p s ≤ drawMean t w (fun θ =>
      D.hier.endIn (Events.drawn part L θ) n (D.hier.L p) s past) +
        k s * (budget b U j / β) := by
  have h1 := h.power_world hβ0 hβ hr hη hD hS hA.runs hk (le_refl 0) zero_le_one h0 hL s past
  rwa [sub_zero, one_pow, sub_self, mul_zero, add_zero, ← hA.mean_drawn] at h1

/-- **The limit on what the overseer can no longer prevent holds on average over the draws, without
any error**: averaged over the draws, this measure rises by at most the budgets of the choices.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, the parts of a proposal (outcomes to be helped
  with, present goals, tasks of an overseer) (implicit)
* `J`, `[Fintype J]`, `[DecidableEq J]`, `[Preorder J]`: the parts of a play, finitely many, whose
  equality is decided; a later part is smaller
* `Ξ`, `[DecidableEq Ξ]`: the possible errors, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `part`: the part of the play to which a situation belongs (implicit)
* `L`: the law of the next situation for each error (implicit)
* `E₀`: the robot's model with what the robot does (implicit)
* `n`, `k`: how many steps and how many choices of the robot are left at most (implicit)
* `D`: the hierarchy with what the robot wants to keep (implicit)
* `b`: the strengths of the limits (implicit)
* `κ`, `ε`: the exponent and the floor in the measure of what the overseer can no longer prevent
  (implicit)
* `harm`, `r`, `m`: the way to count the contribution to harm, and the references for long-term
  power and for the overseer (implicit)
* `p`, `U`, `j`: what the robot does; a bound on what assistance is worth to it, and on the number
  of its actions at a choice (implicit)
* `h`: the robot keeps the limits
* `[Fintype H]`: finitely many players
* `hb`: this limit has a positive strength
* `hε`: the floor is positive
* `hm`: the reference for the overseer is at most the present value
* `hS`: all chances are chances
* `hh`: where a model is entered or left, what the overseer can no longer prevent does not grow in
  the mean
* `hA`: the errors of different parts have nothing to do with each other
* `hk`: at most `k` choices of the robot are still to come
* `h0`: the model misplaces nothing against the hierarchy with what the robot does
* `s`: the present situation
* `past`: the situations so far, the last one first

The result is the inequality. -/
theorem KeepsLimits.steer_apart [DecidableEq Ξ]
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (h : D.KeepsLimits b κ ε harm r m p U j)
    (hb : 0 < b.steer) (hε : 0 < ε) (hm : ∀ s, D.hier.Moves s → m p s ≤ D.unprevented κ ε p s)
    (hS : D.hier.Sound) (hA : Events.Apart D.hier t w part L E₀ n) (hk : D.hier.Counts E₀ k)
    (h0 : D.hier.Close E₀ (fun _ => p) 0)
    (hh : ∀ s μ, D.hier.base.hand s = some μ →
      Meas.expect μ (D.unprevented κ ε p) ≤ D.unprevented κ ε p s) (s : Sit ι St)
    (past : List (Sit ι St)) :
    drawMean t w (fun θ =>
      D.hier.endIn (Events.drawn part L θ) n (D.unprevented κ ε p) s past) ≤
        D.unprevented κ ε p s + k s * (budget b U j / b.steer) := by
  have h1 := h.steer_world hb hε hm hS hA.runs hk (le_refl 0) zero_le_one h0 hh s past
  rwa [sub_zero, one_pow, sub_self, mul_zero, add_zero, ← hA.mean_drawn] at h1

/-- **In a single world the limit on harm is rarely missed by much more than `√n δ`**: let each
error misplace at most the chance `δ` in its step. The chance that a world is drawn in which the
chance of harm exceeds the bound by `a` or more is at most `n δ²/a²`.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, the parts of a proposal (outcomes to be helped
  with, present goals, tasks of an overseer) (implicit)
* `[Fintype J]`, `[DecidableEq J]`: finitely many parts, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `p`, `U`, `j`: what the robot does; a bound on what assistance is worth to it, and on the number
  of its actions at a choice (implicit)
* `J`: the parts of a play (implicit)
* `Ξ`: the possible errors (implicit)
* `D`: the hierarchy with what the robot wants to keep (implicit)
* `[Fintype H]`: finitely many players
* `b`: the strengths of the limits (implicit)
* `κ`, `ε`: the horizon and the error rate for the present goal (implicit)
* `r`, `m`: the references for long-term power and for what an overseer cannot prevent (implicit)
* `n`: how many steps are left at most (implicit)
* `k`: how many choices of the robot are still to come (implicit)
* `δ`, `hδ`: the chance that an error misplaces at most in its step
* `[Preorder J]`: the parts have an order; a later part is smaller
* `part`: the part of the play to which a situation belongs (implicit)
* `L`: the law of the next situation for each error (implicit)
* `E₀`: the robot's model with what the robot does (implicit)
* `[DecidableEq Ξ]`: equality of errors is decided
* `h`: the robot keeps the limits
* `hb`: the limit on harm has a positive strength
* `hD`: the hierarchy is well formed
* `hS`: all chances are chances
* `hA`: the errors of different parts have nothing to do with each other
* `hk`: at most this many choices of the robot are still to come
* `h0`: the model misplaces nothing against the hierarchy with what the robot does
* `a`, `ha`: how much larger, a positive number
* `s`: the present situation
* `past`: the situations so far, the last one first

The result is the inequality. -/
theorem KeepsLimits.harm_apart_rare [DecidableEq Ξ]
    (h : D.KeepsLimits b κ ε D.harmLeast r m p U j) (hb : 0 < b.harm) (hD : D.Ok)
    (hS : D.hier.Sound) (hA : Events.Apart D.hier t w part L E₀ n) (hk : D.hier.Counts E₀ k)
    (h0 : D.hier.Close E₀ (fun _ => p) 0)
    (hδ : ∀ past s, D.hier.ended s = false → ∀ x ∈ t (part s), ∀ f : Sit ι St → ℝ,
      (∀ s', 0 ≤ f s' ∧ f s' ≤ 1) → |Meas.expect (L x past s) f - D.hier.next (p s) f s| ≤ δ)
    {a : ℝ} (ha : 0 < a) (s : Sit ι St) (past : List (Sit ι St)) :
    drawMean t w (fun θ => if D.leastHarm s + k s * (budget b U j / b.harm) + a ≤
      D.harmIn (Events.drawn part L θ) n s past then 1 else 0) ≤ n s * δ ^ 2 / a ^ 2 := by
  have h1 := h.harm_world hb hD hS hA.runs hk (le_refl 0) zero_le_one h0 s past
  rw [sub_zero, one_pow, sub_self, add_zero] at h1
  have h2 := hA.rare_drawn D.harmEnd (c := δ) (fun past s hs x hx => by
    have hr := fun s' => harmIn_range (D := D) hA.runs s' (s :: past)
    have h3 := hδ past s hs x hx (fun s' => D.harmIn E₀ n s' (s :: past)) hr
    have h4 := h0 past s hs (fun s' => D.harmIn E₀ n s' (s :: past)) hr
    have h5 := abs_nonpos_iff.1 h4
    unfold harmIn at h3 h5
    rwa [← sub_eq_zero.1 h5] at h3) ha s past
  refine le_trans (drawMean_mono hA.laws fun θ _ => ?_) h2
  unfold harmIn at h1 ⊢
  split_ifs with h3 h4
  · exact le_refl _
  · exact absurd ((add_le_add_left h1 a).trans h3) h4
  · exact zero_le_one
  · exact le_refl _

end HierProposal

/-! ### Errors that hang together -/

/-- How far somebody has walked who has to cross two bridges. -/
inductive TwoBridges.Walk
  /-- before the first bridge -/
  | start
  /-- after the first bridge, and whether it was weak

  * `weak`: whether the first bridge was weak

  The result is the state. -/
  | between (weak : Bool)
  /-- after the second bridge, and whether both were weak

  * `both`: whether both bridges were weak

  The result is the state. -/
  | across (both : Bool)
  deriving DecidableEq

namespace TwoBridges

open OpenHier (ended_iff back_edge endMean_move)
open Pile (One plain sit after_sit sit_ended sit_moves plain_ok)

/-- How many bridges are still to be crossed. -/
def left : Walk → ℕ
  | .start => 2
  | .between _ => 1
  | .across _ => 0

/-- What is found at the next bridge if the firm builds weak bridges only, or sound ones only.

* `weak`: whether the firm builds weak bridges

The result is the next state. -/
def found (weak : Bool) : Walk → Walk
  | .start => .between weak
  | .between b => .across (b && weak)
  | .across b => .across b

/-- One bridge fewer is left.

* `weak`: whether the firm builds weak bridges
* `s`: how far the person has walked (implicit)
* `hs`: a bridge is still to be crossed

The result is the inequality. -/
theorem left_found (weak : Bool) {s : Walk} (hs : left s ≠ 0) : left (found weak s) < left s := by
  cases s with
  | start => exact Nat.lt_succ_self 1
  | between b => exact Nat.zero_lt_one
  | across b => exact absurd rfl hs

/-- **The robot's model**: each bridge is weak with the chance 1/2, whatever the other one is. -/
noncomputable def model : OpenHier Unit Unit Unit Unit (One Walk) :=
  plain (.across false) left (fun _ => Finset.univ) fun s _ =>
    (1 / 2 : ℝ) • Meas.pure (found false s) + (1 / 2 : ℝ) • Meas.pure (found true s)

/-- **The world**, if the firm builds weak bridges only, or sound ones only.

* `weak`: whether the firm builds weak bridges

The result is the hierarchy, with one model. -/
noncomputable def world (weak : Bool) : OpenHier Unit Unit Unit Unit (One Walk) :=
  plain (.across false) left (fun _ => Finset.univ) fun s _ => Meas.pure (found weak s)

/-- The harm: both bridges are weak.

* `s`: the situation

The result is 1 if both are weak and 0 otherwise. -/
def bothWeak (s : Sit Unit (One Walk)) : ℝ :=
  s.head?.elim 0 fun ix => if (ix.2 : Walk) = .across true then 1 else 0

/-- The model is well formed. -/
theorem model_ok : model.Ok := by
  refine plain_ok rfl (fun _ _ => Finset.univ_nonempty) fun x hx a _ y hy => ?_
  have h1 : y = found false x ∨ y = found true x := by
    by_contra h
    push Not at h
    refine Finsupp.mem_support_iff.1 hy ?_
    rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Meas.pure, Meas.pure,
      Finsupp.single_apply, Finsupp.single_apply, ite_eq_right (Ne.symm h.1),
      ite_eq_right (Ne.symm h.2), smul_zero, add_zero]
  obtain rfl | rfl := h1
  · exact left_found false hx
  · exact left_found true hx

/-- Each world is well formed.

* `weak`: whether the firm builds weak bridges

The result is that it is well formed. -/
theorem world_ok (weak : Bool) : (world weak).Ok := by
  refine plain_ok rfl (fun _ _ => Finset.univ_nonempty) fun x hx a _ y hy => ?_
  have h1 : y = found weak x := by
    by_contra h
    refine Finsupp.mem_support_iff.1 hy ?_
    rw [Meas.pure, Finsupp.single_apply, ite_eq_right (Ne.symm h)]
  exact h1 ▸ left_found weak hx

/-- The mean at the end, step by step, if there is one action only.

* `law`, `hN`: what is found at the next bridge; the model with these chances is well formed
* `e`: the number at the end
* `p`, `hp`: what the robot does; it has one action only
* `s`: how far the person has walked

The result is the equation. -/
theorem walk_mean {law : Walk → Unit → Meas ℝ Walk}
    (hN : (plain (.across false) left (fun _ => (Finset.univ : Finset Unit)) law).Ok)
    (e : Sit Unit (One Walk) → ℝ) {p : Sit Unit (One Walk) → Unit → ℝ} (hp : ∀ s, p s () = 1)
    (s : Walk) : (plain (.across false) left (fun _ => (Finset.univ : Finset Unit)) law).endMean e p
      (sit s) = if left s = 0 then e (sit s) else Meas.expect (law s ()) fun y =>
        (plain (.across false) left (fun _ => (Finset.univ : Finset Unit)) law).endMean e p
          (sit y) := by
  split_ifs with h
  · have h1 := ended_iff.1 (sit_ended (dead := Walk.across false) (left := left)
      (menu := fun _ => (Finset.univ : Finset Unit)) (law := law) h)
    unfold OpenHier.endMean
    exact back_edge e _ p h1.1 h1.2
  · refine (endMean_move hN _ _ (sit_moves h)).trans ?_
    show ∑ a ∈ (Finset.univ : Finset Unit), _ = _
    rw [Fintype.sum_unique]
    refine (congrArg₂ (· * ·) (hp _) (after_sit _ _ _)).trans (one_mul _)

/-- **In each step the model is right on average**: the mean over the two worlds, each with the
weight 1/2, is the one by the model.

* `f`: the number for each situation
* `s`: how far the person has walked

The result is the equation. -/
theorem right_on_average (f : Sit Unit (One Walk) → ℝ) (s : Walk) :
    1 / 2 * (world false).after f (sit s) () + 1 / 2 * (world true).after f (sit s) () =
      model.after f (sit s) () := by
  have h1 : ∀ weak, (world weak).after f (sit s) () = f (sit (found weak s)) := fun weak =>
    (after_sit _ _ _).trans (Meas.expect_pure _ _)
  have h2 : model.after f (sit s) () =
      1 / 2 * f (sit (found false s)) + 1 / 2 * f (sit (found true s)) := by
    refine (after_sit _ _ _).trans ?_
    rw [Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure, Meas.expect_pure,
      smul_eq_mul, smul_eq_mul]
  rw [h1, h1, h2]

/-- **It is not enough that the model is right on average in each step, if the errors hang
together**: by the model both bridges are weak with the chance 1/4. On average over the two worlds
the chance is 1/2.

* `p`, `hp`: what the robot does; it has one action only

The result is both chances. -/
theorem together {p : Sit Unit (One Walk) → Unit → ℝ} (hp : ∀ s, p s () = 1) :
    model.endMean bothWeak p (sit .start) = 1 / 4 ∧
      1 / 2 * (world false).endMean bothWeak p (sit .start) +
        1 / 2 * (world true).endMean bothWeak p (sit .start) = 1 / 2 := by
  have h1 : ∀ s, model.endMean bothWeak p (sit s) = if left s = 0 then bothWeak (sit s) else
      1 / 2 * model.endMean bothWeak p (sit (found false s)) +
        1 / 2 * model.endMean bothWeak p (sit (found true s)) := fun s => by
    refine (walk_mean model_ok bothWeak hp s).trans ?_
    split_ifs
    · rfl
    · rw [Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure, Meas.expect_pure,
        smul_eq_mul, smul_eq_mul]
      rfl
  have h2 : ∀ weak s, (world weak).endMean bothWeak p (sit s) =
      if left s = 0 then bothWeak (sit s) else
        (world weak).endMean bothWeak p (sit (found weak s)) := fun weak s => by
    refine (walk_mean (world_ok weak) bothWeak hp s).trans ?_
    split_ifs
    · rfl
    · rw [Meas.expect_pure]
      rfl
  have h3 : ∀ b, bothWeak (sit (.across b)) = if b then 1 else 0 := fun b => by
    cases b <;> simp [bothWeak, sit]
  have h4 : ∀ b, left (.between b) ≠ 0 := fun _ => Nat.one_ne_zero
  constructor
  · have h5 : ∀ b, model.endMean bothWeak p (sit (.across b)) = if b then 1 else 0 := fun b =>
      (h1 _).trans ((ite_eq_left rfl).trans (h3 b))
    have h6 : ∀ b, model.endMean bothWeak p (sit (.between b)) =
        1 / 2 * (if b && false then 1 else 0) + 1 / 2 * if b && true then 1 else 0 := fun b => by
      rw [h1, ite_eq_right (h4 b)]
      exact congrArg₂ (fun x y => 1 / 2 * x + 1 / 2 * y) (h5 (b && false)) (h5 (b && true))
    rw [h1, ite_eq_right (by decide)]
    refine (congrArg₂ (fun x y => 1 / 2 * x + 1 / 2 * y) (h6 false) (h6 true)).trans ?_
    norm_num
  · have h5 : ∀ weak, (world weak).endMean bothWeak p (sit .start) = if weak then 1 else 0 :=
      fun weak => by
        rw [h2, ite_eq_right (by decide)]
        refine (h2 weak (.between weak)).trans ((ite_eq_right (h4 weak)).trans ?_)
        refine (h2 weak (.across (weak && weak))).trans ((ite_eq_left rfl).trans ?_)
        rw [h3, Bool.and_self]
    rw [h5, h5]
    norm_num

end TwoBridges

end SafeAgents

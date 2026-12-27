import Trial.Rules.PrincipalsPlay

/-!
# What a person gains by exaggerating, over a whole play

**One lot before the play** (`Course.lotOnce`). By `Course.once_gain` no report gains person `i`
more than `w i` times the difference between `best`, the most that the robot can do for the person,
and `alone`, what it does if it helps nobody else. This difference comes from the softness of the
robot: it is at most `softness 0 T / α i` (`best_le_alone`), where `softness 0 T` adds the logarithm
of the number of actions for each choice of the robot on the way (the greatest sum over the robot's
actions, the mean over the events). The bound on the gain is sharp: who reports the values times `K`
is helped as with `K` times the strength (`alone_scale`), and with a great `K` the gain comes as
near to the bound as one likes (`once_exaggerate`).

**One sum** (`Course.oneSum`). Whatever the others have reported, each person has a report with
which the robot does almost the most that it can do for any number `u` of the ends that the person
chooses: `sum_takes` with a rate, `sum_takeOver_play` as near as one likes.

Definition: `Course.softness`.
-/

namespace SafeAgents.Constrained

open Finset

namespace Course

variable {Ω I : Type}

/-- **how much can be lost by choosing softly in a play**: for each choice of the robot `c` plus the
logarithm of the number of actions, added up over the play; the greatest number over the robot's
actions, the mean over the events.

* `Ω`: the ends of the play (implicit)
* `c`: a number that is added for each choice of the robot

The result is a number for each play. -/
noncomputable def softness (c : ℝ) : Course Ω → ℝ
  | done _ => 0
  | robot n next => c + Real.log (n + 1) + univ.sup' univ_nonempty fun k => softness c (next k)
  | chance _ p next => ∑ k, p k * softness c (next k)

/-- a soft choice of the strength 1 loses at most the logarithm of the number of actions.

* `n`: one less than the number of actions (implicit)
* `s`: the value of each action
* `j`: an action

The result is the inequality. -/
theorem soft_loss {n : ℕ} (s : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    s j - Real.log (n + 1) ≤ ∑ k, soft 1 s k * s k := by
  have hp := soft_law 1 s
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hZ : 0 < ∑ i, Real.exp (1 * s i) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  have key : ∀ k, soft 1 s k * (s j - s k) ≤
      1 / (n + 1) - soft 1 s k + soft 1 s k * Real.log (n + 1) := by
    intro k
    have pk := soft_pos 1 s k
    have h1 : s j - s k ≤ -Real.log (soft 1 s k) := by
      have h2 : Real.exp (s j) ≤ ∑ i, Real.exp (1 * s i) := by
        have := single_le_sum (f := fun i => Real.exp (1 * s i))
          (fun i _ => (Real.exp_pos _).le) (mem_univ j)
        simpa using this
      rw [soft, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp, one_mul]
      have := (Real.le_log_iff_exp_le hZ).2 h2
      linarith
    have h3 : Real.log (((n : ℝ) + 1) * soft 1 s k)⁻¹ ≤ (((n : ℝ) + 1) * soft 1 s k)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.2 (mul_pos hN pk))
    rw [Real.log_inv, Real.log_mul hN.ne' pk.ne'] at h3
    have h4 : s j - s k ≤ (((n : ℝ) + 1) * soft 1 s k)⁻¹ - 1 + Real.log (n + 1) := by linarith
    calc soft 1 s k * (s j - s k)
        ≤ soft 1 s k * ((((n : ℝ) + 1) * soft 1 s k)⁻¹ - 1 + Real.log (n + 1)) :=
          mul_le_mul_of_nonneg_left h4 pk.le
      _ = 1 / (n + 1) - soft 1 s k + soft 1 s k * Real.log (n + 1) := by
          have := pk.ne'
          field_simp
  have h5 := sum_le_sum fun k (_ : k ∈ univ) => key k
  have h6 : ∑ k, soft 1 s k * (s j - s k) = s j - ∑ k, soft 1 s k * s k := by
    simp only [mul_sub, sum_sub_distrib]
    rw [← sum_mul, hp.2, one_mul]
  have h7 : ∑ k : Fin (n + 1), (1 / ((n : ℝ) + 1) - soft 1 s k + soft 1 s k * Real.log (n + 1)) =
      Real.log (n + 1) := by
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hp.2]
    simp
    field_simp
    simp
  rw [h6, h7] at h5
  linarith

/-- a soft choice of the strength `α` is one of the strength 1 for the values times `α`.

* `α`: the strength
* `n`: one less than the number of actions (implicit)
* `q`: the value of each action

The result is the equation. -/
theorem soft_one (α : ℝ) {n : ℕ} (q : Fin (n + 1) → ℝ) : soft α q = soft 1 fun k => α * q k := by
  funext k
  simp [soft]

/-- the mean at the end of `K u` is `K` times the mean of `u`.

* `Ω`: the ends of the play (implicit)
* `α`: the strength
* `K`: the factor
* `y`: the values of the person
* `u`: a number for each end
* `T`: the play

The result is the equation. -/
theorem alone_mul (α K : ℝ) (y u : Ω → ℝ) :
    ∀ T : Course Ω, alone α y T (fun ω => K * u ω) = K * alone α y T u
  | done ω => rfl
  | robot n next => by
      rw [alone, alone, mul_sum]
      exact sum_congr rfl fun k _ => by rw [alone_mul α K y u (next k)]; ring
  | chance n p next => by
      rw [alone, alone, mul_sum]
      exact sum_congr rfl fun k _ => by rw [alone_mul α K y u (next k)]; ring

/-- **exaggerating is the same as being helped with a greater strength**: for the values `K y` and
the strength `α` the robot behaves as for the values `y` and the strength `α K`.

* `Ω`: the ends of the play (implicit)
* `α`: the strength
* `K`: the factor
* `y`: the values of the person
* `u`: a number for each end
* `T`: the play

The result is the equation. -/
theorem alone_scale (α K : ℝ) (y u : Ω → ℝ) :
    ∀ T : Course Ω, alone α (fun ω => K * y ω) T u = alone (α * K) y T u
  | done ω => rfl
  | robot n next => by
      have h : ∀ k (u : Ω → ℝ), alone α (fun ω => K * y ω) (next k) u =
          alone (α * K) y (next k) u := fun k u => alone_scale α K y u (next k)
      rw [alone, alone]
      simp only [h, alone_mul]
      refine sum_congr rfl fun k _ => ?_
      congr 1
      simp only [soft, mul_assoc]
  | chance n p next => by
      rw [alone, alone]
      exact sum_congr rfl fun k _ => by rw [alone_scale α K y u (next k)]

/-- **what the softness of the robot costs a person whom it helps alone** is at most `softness 0 T /
α`.

* `hα`: `0 < α`
* `Ω`: the ends of the play (implicit)
* `α`: the strength (implicit), with `hα`: positive
* `y`: the values of the person
* `T`: the play (implicit); its probabilities have to be laws

The result is the inequality. -/
theorem best_le_alone {α : ℝ} (hα : 0 < α) (y : Ω → ℝ) :
    ∀ {T : Course Ω}, T.Ok → best y T - softness 0 T / α ≤ alone α y T y
  | done ω, _ => by simp [best, softness, alone]
  | robot n next, h => by
      obtain ⟨k, _, hk⟩ := exists_mem_eq_sup' univ_nonempty fun k => best y (next k)
      have h1 := best_le_alone hα y (h k)
      have h2 : softness 0 (next k) ≤ univ.sup' univ_nonempty fun k => softness 0 (next k) :=
        le_sup' (fun k => softness 0 (next k)) (mem_univ k)
      have h3 := soft_loss (fun j => α * alone α y (next j) y) k
      rw [best, hk, alone, softness, soft_one]
      have h4 : ∑ j, soft 1 (fun j => α * alone α y (next j) y) j * (α * alone α y (next j) y) =
          α * ∑ j, soft 1 (fun j => α * alone α y (next j) y) j * alone α y (next j) y := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [h4] at h3
      have h5 : alone α y (next k) y - Real.log (n + 1) / α ≤
          ∑ j, soft 1 (fun j => α * alone α y (next j) y) j * alone α y (next j) y := by
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hα]
        linarith
      have h6 : softness 0 (next k) / α ≤
          (univ.sup' univ_nonempty fun k => softness 0 (next k)) / α :=
        div_le_div_of_nonneg_right h2 hα.le
      have h7 : (0 + Real.log (n + 1) + univ.sup' univ_nonempty fun k => softness 0 (next k)) / α =
          Real.log (n + 1) / α + (univ.sup' univ_nonempty fun k => softness 0 (next k)) / α := by
        ring
      rw [h7]
      linarith
  | chance n p next, h => by
      rw [best, softness, alone, sum_div, ← sum_sub_distrib]
      refine sum_le_sum fun k _ => ?_
      have := mul_le_mul_of_nonneg_left (best_le_alone hα y (h.2 k)) (h.1.1 k)
      calc p k * best y (next k) - p k * softness 0 (next k) / α =
          p k * (best y (next k) - softness 0 (next k) / α) := by ring
        _ ≤ _ := this

/-- `softness` is not negative.

* `hc`: `0 ≤ c`
* `Ω`: the ends of the play (implicit)
* `c`: a number that is added for each choice of the robot (implicit), with `hc`: not negative
* `T`: the play (implicit); its probabilities have to be laws

The result is the inequality. -/
theorem softness_nonneg {c : ℝ} (hc : 0 ≤ c) : ∀ {T : Course Ω}, T.Ok → 0 ≤ softness c T
  | done _, _ => le_rfl
  | robot n next, h => by
      have h1 : 0 ≤ univ.sup' univ_nonempty fun k => softness c (next k) :=
        (softness_nonneg hc (h 0)).trans (le_sup' (fun k => softness c (next k)) (mem_univ 0))
      have h2 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)])
      rw [softness]
      linarith
  | chance n p next, h => sum_nonneg fun k _ => mul_nonneg (h.1.1 k) (softness_nonneg hc (h.2 k))

variable [Fintype I] [DecidableEq I]

/-- **one lot before the play: the bound on the gain is sharp.** If person `i` reports the true
values times a number `K` that is great enough, the gain is as near to `w i · (best − alone)` as one
likes.

* `hα`, `hw`, `hT`, `hδ`: `0 < α i`; `IsLaw w`; `T.Ok`; `0 < δ`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: one can decide whether two persons are the same
* `α`: the strength of each person (implicit), with `hα`: that of `i` is positive
* `i`: a person (implicit)
* `w`: the weight of each person (implicit), with `hw`: a law
* `x`: the values of each person; those of `i` are the true ones
* `T`: the play (implicit), with `hT`: its probabilities are laws
* `δ`: how near (implicit), with `hδ`: positive

The result: such a factor `K` exists. -/
theorem once_exaggerate {α : I → ℝ} {i : I} (hα : 0 < α i) {w : I → ℝ} (hw : IsLaw w)
    (x : I → Ω → ℝ) {T : Course Ω} (hT : T.Ok) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧
      lotOnce α w x T (x i) + w i * (best (x i) T - alone (α i) (x i) T (x i)) - δ ≤
        lotOnce α w (Function.update x i fun ω => K * x i ω) T (x i) := by
  have hs := softness_nonneg le_rfl hT
  refine ⟨(softness 0 T + 1) / (α i * δ), by positivity, ?_⟩
  set K := (softness 0 T + 1) / (α i * δ) with hK
  have hK0 : 0 < K := by positivity
  rw [lotOnce_change, alone_scale]
  have h1 := best_le_alone (mul_pos hα hK0) (x i) hT
  have h2 : softness 0 T / (α i * K) ≤ δ := by
    rw [div_le_iff₀ (mul_pos hα hK0)]
    have : δ * (α i * K) = softness 0 T + 1 := by
      rw [hK]
      field_simp
    linarith
  have hw1 : w i ≤ 1 := by
    rw [← hw.2]
    exact single_le_sum (fun j _ => hw.1 j) (mem_univ i)
  have h3 : w i * (best (x i) T - alone (α i * K) (x i) T (x i)) ≤ δ := by
    calc _ ≤ w i * δ := mul_le_mul_of_nonneg_left (by linarith) (hw.1 i)
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hw1 hδ.le
      _ = δ := one_mul δ
  linarith

omit [DecidableEq I] in
/-- if the robot follows one sum, the mean of `u` is between any bounds of `u`.

* `hu`: `∀ (ω : Ω), m ≤ u ω ∧ u ω ≤ b`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person (implicit)
* `x`: the reported values of each person (implicit)
* `u`: a number for each end (implicit), with `hu`: between the bounds
* `m`: the lower bound (implicit)
* `b`: the upper bound (implicit)
* `T`: the play (implicit); its probabilities have to be laws

The result: the two inequalities. -/
theorem oneSum_between {α : I → ℝ} {x : I → Ω → ℝ} {u : Ω → ℝ} {m b : ℝ}
    (hu : ∀ ω, m ≤ u ω ∧ u ω ≤ b) :
    ∀ {T : Course Ω}, T.Ok → m ≤ oneSum α x T u ∧ oneSum α x T u ≤ b
  | done ω, _ => hu ω
  | robot _ _, h => mean_between (soft_law _ _) fun k => oneSum_between hu (h k)
  | chance _ _ _, h => mean_between h.1 fun k => oneSum_between hu (h.2 k)

omit [DecidableEq I] in
/-- if the robot follows one sum, the mean at the end of `K u` is `K` times the mean of `u`.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person
* `x`: the reported values of each person
* `K`: the factor
* `u`: a number for each end
* `T`: the play

The result is the equation. -/
theorem oneSum_mul (α : I → ℝ) (x : I → Ω → ℝ) (K : ℝ) (u : Ω → ℝ) :
    ∀ T : Course Ω, oneSum α x T (fun ω => K * u ω) = K * oneSum α x T u
  | done ω => rfl
  | robot n next => by
      rw [oneSum, oneSum, mul_sum]
      exact sum_congr rfl fun k _ => by rw [oneSum_mul α x K u (next k)]; ring
  | chance n p next => by
      rw [oneSum, oneSum, mul_sum]
      exact sum_congr rfl fun k _ => by rw [oneSum_mul α x K u (next k)]; ring

/-- **one sum: a person who reports `K u` gets almost the most that the robot can do for `u`.** What
is missing is at most `softness c T / (α i K)`, where `c` is twice the sum of what the others can
bring onto the scale.

* `hα`, `hx`, `hK`: `0 < α i`; `∀ (j : I) (ω : Ω), -C j ≤ x j ω ∧ x j ω ≤ C j`; `0 < K`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: one can decide whether two persons are the same
* `α`: the strength of each person (implicit), with `hα`: that of `i` is positive
* `i`: a person (implicit)
* `x`: the reported values of each person (implicit), with `hx`: they are bounded
* `C`: a bound of the values of each person (implicit)
* `u`: the number of each end that `i` wants to be great
* `K`: the factor of the report (implicit), with `hK`: positive
* `T`: the play (implicit); its probabilities have to be laws

The result is the inequality. -/
theorem sum_takes {α : I → ℝ} {i : I} (hα : 0 < α i) {x : I → Ω → ℝ} {C : I → ℝ}
    (hx : ∀ j ω, -C j ≤ x j ω ∧ x j ω ≤ C j) (u : Ω → ℝ) {K : ℝ} (hK : 0 < K) :
    ∀ {T : Course Ω}, T.Ok →
      best u T - softness (2 * ∑ j ∈ univ.erase i, |α j| * C j) T / (α i * K) ≤
        oneSum α (Function.update x i fun ω => K * u ω) T u
  | done ω, _ => by simp [best, softness, oneSum]
  | robot n next, h => by
      set x' := Function.update x i fun ω => K * u ω with hx'
      set R := ∑ j ∈ univ.erase i, |α j| * C j with hR
      have hαK := mul_pos hα hK
      obtain ⟨k, _, hk⟩ := exists_mem_eq_sup' univ_nonempty fun k => best u (next k)
      have h1 := sum_takes hα hx u hK (h k)
      have h2 : softness (2 * R) (next k) ≤
          univ.sup' univ_nonempty fun k => softness (2 * R) (next k) :=
        le_sup' (fun k => softness (2 * R) (next k)) (mem_univ k)
      set s : Fin (n + 1) → ℝ := fun j => ∑ l, α l * oneSum α x' (next j) (x' l) with hs
      set r : Fin (n + 1) → ℝ := fun j => ∑ l ∈ univ.erase i, α l * oneSum α x' (next j) (x l)
        with hr
      have hsr : ∀ j, s j = α i * K * oneSum α x' (next j) u + r j := by
        intro j
        simp only [hs, hr]
        rw [← add_sum_erase univ _ (mem_univ i)]
        congr 1
        · rw [hx', Function.update_self, ← hx', oneSum_mul]
          ring
        · refine sum_congr rfl fun l hl => ?_
          rw [show x' l = x l from Function.update_of_ne (ne_of_mem_erase hl) _ _]
      have hrR : ∀ j, |r j| ≤ R := by
        intro j
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_le.2 (oneSum_between (hx l) (h j))) (abs_nonneg _)
      have hp := soft_law 1 s
      have h3 := soft_loss s k
      have h4 : ∑ j, soft 1 s j * s j =
          α i * K * ∑ j, soft 1 s j * oneSum α x' (next j) u + ∑ j, soft 1 s j * r j := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [hsr j]; ring
      have h5 := (mean_between hp fun j => abs_le.1 (hrR j)).2
      have h6 := (abs_le.1 (hrR k)).1
      rw [best, hk, oneSum, softness]
      have h7 : oneSum α x' (next k) u - (2 * R + Real.log (n + 1)) / (α i * K) ≤
          ∑ j, soft 1 s j * oneSum α x' (next j) u := by
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hαK]
        have := hsr k
        nlinarith
      have h8 := div_le_div_of_nonneg_right h2 hαK.le
      have h9 : (2 * R + Real.log (n + 1) +
          univ.sup' univ_nonempty fun k => softness (2 * R) (next k)) / (α i * K) =
          (2 * R + Real.log (n + 1)) / (α i * K) +
            (univ.sup' univ_nonempty fun k => softness (2 * R) (next k)) / (α i * K) :=
        add_div _ _ _
      rw [h9]
      linarith
  | chance n p next, h => by
      rw [best, softness, oneSum, sum_div, ← sum_sub_distrib]
      refine sum_le_sum fun k _ => ?_
      have := mul_le_mul_of_nonneg_left (sum_takes hα hx u hK (h.2 k)) (h.1.1 k)
      calc _ = p k * (best u (next k) - softness (2 * ∑ j ∈ univ.erase i, |α j| * C j) (next k) /
            (α i * K)) := by ring
        _ ≤ _ := this

/-- **one sum: each person can take over the robot for the whole play**, whatever the others have
reported and for any number `u` of the ends.

* `hα`, `hx`, `hC`, `hT`, `hδ`: `0 < α i`; `∀ (j : I) (ω : Ω), -C j ≤ x j ω ∧ x j ω ≤ C j`; `∀ (j :
  I), 0 ≤ C j`; `T.Ok`; `0 < δ`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: one can decide whether two persons are the same
* `α`: the strength of each person (implicit), with `hα`: that of `i` is positive
* `i`: a person (implicit)
* `x`: the reported values of each person (implicit), with `hx`: they are bounded
* `C`: a bound of the values of each person (implicit), with `hC`: not negative
* `u`: the number of each end that `i` wants to be great
* `T`: the play (implicit), with `hT`: its probabilities are laws
* `δ`: how near to the most (implicit), with `hδ`: positive

The result: such a report `y` of person `i` exists. -/
theorem sum_takeOver_play {α : I → ℝ} {i : I} (hα : 0 < α i) {x : I → Ω → ℝ} {C : I → ℝ}
    (hx : ∀ j ω, -C j ≤ x j ω ∧ x j ω ≤ C j) (hC : ∀ j, 0 ≤ C j) (u : Ω → ℝ) {T : Course Ω}
    (hT : T.Ok) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : Ω → ℝ, best u T - δ ≤ oneSum α (Function.update x i y) T u := by
  set c := 2 * ∑ j ∈ univ.erase i, |α j| * C j with hc
  have hc0 : 0 ≤ c := mul_nonneg two_pos.le
    (sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hC j))
  have hs := softness_nonneg hc0 hT
  set K := (softness c T + 1) / (α i * δ) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨fun ω => K * u ω, ?_⟩
  have h1 := sum_takes hα hx u hK0 hT
  rw [← hc] at h1
  have h2 : softness c T / (α i * K) ≤ δ := by
    rw [div_le_iff₀ (mul_pos hα hK0)]
    have : δ * (α i * K) = softness c T + 1 := by
      rw [hK]
      field_simp
    linarith
  linarith

end Course

end SafeAgents.Constrained

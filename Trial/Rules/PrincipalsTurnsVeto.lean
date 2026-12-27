import Trial.Rules.PrincipalsPlayOwn
import Trial.Rules.PrincipalsTurns

/-!
# Taking turns: neither the bound on the say nor the one on the share can be improved

The **veto play** (`veto`) has `K` choices. In each choice the robot can stop, and then the play
ends in `a`, or go on. Before the next choice the play ends in `b` with a small chance `ρ`. After
the last choice it ends in `b`. A person who wants `a` very much is helped by stopping at once,
since waiting is a risk (`stops_surely`); a person who wants anything but `a` is helped by going on
(`goes_surely`). So the play ends in `a`, almost surely, exactly if a person who wants `a` is helped
at least once (`veto_stops`, `veto_goes`).

* **`turns_say_sharp`**: if one person changes their report from the second wish to the first, and
  all others have the second one, then the probability of `a` rises by almost the chance that this
  person is helped at least once.
* **`turns_share_sharp`**: if one person has the second wish and all others the first, then this
  person gets almost no more than the chance that they are helped in every choice, times what the
  robot would do for them alone.

Two different ends are enough. The strength of the help may be as small as one likes, since the
wishes may be strong.

Definitions: `veto`, `stopsNow`.
-/

namespace SafeAgents.Constrained.Course

open Finset

variable {Ω I S : Type}

/-- multiplying the wishes of a person by a number is the same as multiplying the strength of the
help by it.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `α`: the strength of the help for each person
* `c`: a number for each person
* `x`: for each person, how good each end is
* `T`: the play
* `h`: who is helped in the first, second, … choice of the robot
* `u`: a value for each end

The result: for each play, list and value of the ends the means are equal. -/
theorem tour_scale (α c : I → ℝ) (x : I → Ω → ℝ) :
    ∀ (T : Course Ω) (h : ℕ → I) (u : Ω → ℝ),
      tour α (fun i ω => c i * x i ω) T h u = tour (fun i => α i * c i) x T h u
  | done _, _, _ => rfl
  | robot n next, h, u => by
      have e : soft (α (h 0)) (fun j => alone (α (h 0)) (fun ω => c (h 0) * x (h 0) ω) (next j)
          fun ω => c (h 0) * x (h 0) ω) =
          soft (α (h 0) * c (h 0)) fun j => alone (α (h 0) * c (h 0)) (x (h 0)) (next j)
            (x (h 0)) := by
        rw [soft_one, soft_one (α (h 0) * c (h 0))]
        congr 1
        funext j
        rw [alone_mul, alone_scale, mul_assoc]
      simp only [tour, e]
      exact sum_congr rfl fun k _ => by rw [tour_scale α c x (next k) (fun t => h (t + 1)) u]
  | chance n p next, h, u => by
      simp only [tour]
      exact sum_congr rfl fun k _ => by rw [tour_scale α c x (next k) h u]

/-- **the veto play**: in each of `k` choices the robot can stop, which ends the play in `a`. If it
goes on, then the play ends in `b` with probability `ρ` before the next choice. After the last
choice it ends in `b`.

* `Ω`: the ends of the play (implicit)
* `a`: the end after a stop
* `b`: the end without a stop
* `ρ`: the chance that the play ends before the next choice

The result: for each number of choices, a play. -/
def veto (a b : Ω) (ρ : ℝ) : ℕ → Course Ω
  | 0 => done b
  | k + 1 => robot 1 ![done a, chance 1 ![ρ, 1 - ρ] ![done b, veto a b ρ k]]

/-- the chances in the veto play are laws.

* `Ω`: the ends of the play (implicit)
* `a`: the end after a stop
* `b`: the end without a stop
* `h0`: `0 ≤ ρ`
* `h1`: `ρ ≤ 1`
* `ρ`: the chance that the play ends before the next choice (implicit), with `h0` and `h1`: between
  0 and 1
* `k`: the number of choices

The result: this holds for each number of choices. -/
theorem veto_ok (a b : Ω) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : ∀ k, (veto a b ρ k).Ok
  | 0 => trivial
  | k + 1 => Fin.forall_fin_two.2 ⟨trivial,
      ⟨Fin.forall_fin_two.2 ⟨h0, sub_nonneg.2 h1⟩, (Fin.sum_univ_two _).trans (by simp)⟩,
      Fin.forall_fin_two.2 ⟨trivial, veto_ok a b h0 h1 k⟩⟩

/-- the veto play with `k` choices has `k` choices.

* `Ω`: the ends of the play (implicit)
* `a`: the end after a stop
* `b`: the end without a stop
* `ρ`: the chance that the play ends before the next choice
* `k`: the number of choices

The result: the equation for each number of choices. -/
theorem veto_choices (a b : Ω) (ρ : ℝ) : ∀ k, choices (veto a b ρ k) = k
  | 0 => rfl
  | k + 1 => by
      have e : ∀ f : Fin (1 + 1) → ℕ, univ.sup f = max (f 0) (f 1) := fun f => by
        rw [show (univ : Finset (Fin (1 + 1))) = {0, 1} from rfl, sup_insert, sup_singleton]
      show (univ.sup fun j => choices ((![done a, chance 1 ![ρ, 1 - ρ] ![done b, veto a b ρ k]] :
        Fin (1 + 1) → Course Ω) j)) + 1 = k + 1
      rw [e]
      show max 0 (univ.sup fun j => choices ((![done b, veto a b ρ k] :
        Fin (1 + 1) → Course Ω) j)) + 1 = k + 1
      rw [e]
      show max 0 (max 0 (choices (veto a b ρ k))) + 1 = k + 1
      rw [veto_choices a b ρ k, Nat.zero_max, Nat.zero_max]

/-- the probability that the robot stops in the first choice of the veto play with `k + 1` choices,
if it helps one person alone from now on.

* `Ω`: the ends of the play (implicit)
* `a`: the end after a stop
* `b`: the end without a stop
* `ρ`: the chance that the play ends before the next choice
* `M`: the strength of the help
* `k`: the number of choices after this one
* `y`: how good each end is for this person

The result is a number. -/
noncomputable def stopsNow (a b : Ω) (ρ M : ℝ) (k : ℕ) (y : Ω → ℝ) : ℝ :=
  soft M (fun j => alone M y ((![done a, chance 1 ![ρ, 1 - ρ] ![done b, veto a b ρ k]] :
    Fin (1 + 1) → Course Ω) j) y) 0

/-- a sum over two values.

* `f`: the two numbers

The result is the equation. -/
theorem sum_pair (f : Fin (1 + 1) → ℝ) : ∑ k, f k = f 0 + f 1 := Fin.sum_univ_two f

/-- the probability of a stop lies between 0 and 1.

* `Ω`: the ends of the play (implicit)
* `a`: the end after a stop
* `b`: the end without a stop
* `ρ`: the chance that the play ends before the next choice
* `M`: the strength of the help
* `k`: the number of choices after this one
* `y`: how good each end is for this person

The result: the two inequalities. -/
theorem stopsNow_between (a b : Ω) (ρ M : ℝ) (k : ℕ) (y : Ω → ℝ) :
    0 ≤ stopsNow a b ρ M k y ∧ stopsNow a b ρ M k y ≤ 1 :=
  ⟨(soft_law _ _).1 0, (soft_two _ _).2.2.1⟩

/-- the probability that the veto play ends in `a`, from one choice to the next: the robot stops
now, or goes on, the play goes on, and the robot stops later.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `hab`: `a ≠ b`
* `a`, `b`: two ends (implicit), with `hab`: they are different
* `ρ`: the chance that the play ends before the next choice
* `M`: the strength of the help, the same for all persons
* `k`: the number of choices after this one
* `x`: for each person, how good each end is
* `h`: who is helped in the first, second, … choice of the robot

The result is the equation. -/
theorem tour_veto {a b : Ω} (hab : a ≠ b) (ρ M : ℝ) (k : ℕ) (x : I → Ω → ℝ) (h : ℕ → I) :
    tour (fun _ => M) x (veto a b ρ (k + 1)) h (event {a}) =
      stopsNow a b ρ M k (x (h 0)) + (1 - stopsNow a b ρ M k (x (h 0))) *
        ((1 - ρ) * tour (fun _ => M) x (veto a b ρ k) (fun t => h (t + 1)) (event {a})) := by
  have ha : event ({a} : Set Ω) a = 1 := by simp [event]
  have hb : event ({a} : Set Ω) b = 0 := by simp [event, hab.symm]
  refine (sum_pair _).trans ?_
  have e1 : tour (fun _ : I => M) x (done a) (fun t => h (t + 1)) (event {a}) = 1 := ha
  have e2 : tour (fun _ : I => M) x (chance 1 ![ρ, 1 - ρ] ![done b, veto a b ρ k])
      (fun t => h (t + 1)) (event {a}) =
      (1 - ρ) * tour (fun _ => M) x (veto a b ρ k) (fun t => h (t + 1)) (event {a}) := by
    refine (sum_pair _).trans ?_
    show ρ * event {a} b + (1 - ρ) * _ = _
    rw [hb, mul_zero, zero_add]
    rfl
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) (soft_two _ _).1 e2)
  exact (congrArg (_ * ·) e1).trans (mul_one _)

/-- what a person gets if the robot goes on and helps this person alone.

* `Ω`: the ends of the play (implicit)
* `M`: the strength of the help
* `ρ`: the chance that the play ends before the next choice
* `a`: the end after a stop
* `b`: the end without a stop
* `k`: the number of choices after this one
* `y`: how good each end is for this person

The result is the equation. -/
theorem alone_pair (M ρ : ℝ) (a b : Ω) (k : ℕ) (y : Ω → ℝ) :
    alone M y (chance 1 ![ρ, 1 - ρ] ![done b, veto a b ρ k]) y =
      ρ * y b + (1 - ρ) * alone M y (veto a b ρ k) y :=
  sum_pair _

/-- a robot that helps a person who wants `a` stops at once, except with probability at most `exp(-M
ρ)`.

* `Ω`: the ends of the play (implicit)
* `hab`: `a ≠ b`
* `a`, `b`: two ends (implicit), with `hab`: they are different
* `h0`: `0 ≤ ρ`
* `h1`: `ρ ≤ 1`
* `ρ`: the chance that the play ends before the next choice (implicit), with `h0` and `h1`: between
  0 and 1
* `hM`: `0 ≤ M`
* `M`: the strength of the help (implicit), with `hM`: not negative
* `k`: the number of choices after this one

The result is the inequality. -/
theorem stops_surely {a b : Ω} (hab : a ≠ b) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {M : ℝ}
    (hM : 0 ≤ M) (k : ℕ) :
    1 - Real.exp (-(M * ρ)) ≤ stopsNow a b ρ M k (event {a}) := by
  have hb : event ({a} : Set Ω) b = 0 := by simp [event, hab.symm]
  have ha : event ({a} : Set Ω) a = 1 := by simp [event]
  have h2 := (alone_between (α := M) (y := event {a}) (event_between {a})
    (veto_ok a b h0 h1 k)).2
  have h3 : alone M (event {a}) (chance 1 ![ρ, 1 - ρ] ![done b, veto a b ρ k]) (event {a}) ≤
      1 - ρ := by
    rw [alone_pair, hb, mul_zero, zero_add]
    exact mul_le_of_le_one_right (sub_nonneg.2 h1) h2
  have h4 := soft_le M (fun j => alone M (event {a})
    ((![done a, chance 1 ![ρ, 1 - ρ] ![done b, veto a b ρ k]] : Fin (1 + 1) → Course Ω) j)
      (event {a})) 1 0
  have h5 : M * (alone M (event {a}) (chance 1 ![ρ, 1 - ρ] ![done b, veto a b ρ k]) (event {a}) -
      event {a} a) ≤ -(M * ρ) := by
    rw [ha]
    nlinarith
  have h6 := h4.trans (Real.exp_le_exp.2 h5)
  rw [(soft_two _ _).1] at h6
  unfold stopsNow
  linarith

/-- a robot that helps a person who wants anything but `a` goes on, except with probability at most
`exp(-M ρ)`.

* `Ω`: the ends of the play (implicit)
* `hab`: `a ≠ b`
* `a`, `b`: two ends (implicit), with `hab`: they are different
* `h0`: `0 ≤ ρ`
* `h1`: `ρ ≤ 1`
* `ρ`: the chance that the play ends before the next choice (implicit), with `h0` and `h1`: between
  0 and 1
* `hM`: `0 ≤ M`
* `M`: the strength of the help (implicit), with `hM`: not negative
* `k`: the number of choices after this one

The result is the inequality. -/
theorem goes_surely {a b : Ω} (hab : a ≠ b) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {M : ℝ}
    (hM : 0 ≤ M) (k : ℕ) :
    stopsNow a b ρ M k (event {a}ᶜ) ≤ Real.exp (-(M * ρ)) := by
  have hb : event ({a}ᶜ : Set Ω) b = 1 := by simp [event, hab.symm]
  have ha : event ({a}ᶜ : Set Ω) a = 0 := by simp [event]
  have h2 := (alone_between (α := M) (y := event {a}ᶜ) (event_between {a}ᶜ)
    (veto_ok a b h0 h1 k)).1
  have h3 : ρ ≤ alone M (event {a}ᶜ) (chance 1 ![ρ, 1 - ρ] ![done b, veto a b ρ k])
      (event {a}ᶜ) := by
    rw [alone_pair, hb, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h1) h2)
  have h4 := soft_le M (fun j => alone M (event {a}ᶜ)
    ((![done a, chance 1 ![ρ, 1 - ρ] ![done b, veto a b ρ k]] : Fin (1 + 1) → Course Ω) j)
      (event {a}ᶜ)) 0 1
  refine h4.trans (Real.exp_le_exp.2 ?_)
  show M * (event {a}ᶜ a - alone M (event {a}ᶜ) (chance 1 ![ρ, 1 - ρ] ![done b, veto a b ρ k])
    (event {a}ᶜ)) ≤ -(M * ρ)
  rw [ha]
  nlinarith

/-- if a person who wants `a` is helped at least once, then the veto play ends in `a`, almost
surely.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `hab`: `a ≠ b`
* `a`, `b`: two ends (implicit), with `hab`: they are different
* `h0`: `0 ≤ ρ`
* `h1`: `ρ ≤ 1`
* `ρ`: the chance that the play ends before the next choice (implicit), with `h0` and `h1`: between
  0 and 1
* `hM`: `0 ≤ M`
* `M`: the strength of the help (implicit), with `hM`: not negative
* `x`: for each person, how good each end is
* `k`: the number of choices
* `h`: who is helped in the first, second, … choice of the robot

The result: for each number `k` of choices and each such list of persons, the probability of `a` is
at least `1 - exp(-M ρ) - k ρ`. -/
theorem veto_stops {a b : Ω} (hab : a ≠ b) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {M : ℝ}
    (hM : 0 ≤ M) (x : I → Ω → ℝ) :
    ∀ (k : ℕ) (h : ℕ → I), (∃ t < k, x (h t) = event {a}) →
      1 - Real.exp (-(M * ρ)) - k * ρ ≤
        tour (fun _ => M) x (veto a b ρ k) h (event {a})
  | 0, _, ⟨_, ht, _⟩ => absurd ht (Nat.not_lt_zero _)
  | k + 1, h, ⟨t, ht, e⟩ => by
      rw [tour_veto hab]
      have p := stopsNow_between a b ρ M k (x (h 0))
      have q := tour_between (fun _ : I => M) x (event_between {a}) (veto_ok a b h0 h1 k)
        fun t => h (t + 1)
      have h2 := mul_nonneg (sub_nonneg.2 h1) q.1
      have h3 : (0 : ℝ) ≤ k * ρ := mul_nonneg (Nat.cast_nonneg k) h0
      push_cast
      rcases Nat.eq_zero_or_pos t with rfl | h4
      · have h5 := stops_surely hab h0 h1 hM k
        rw [← e] at h5
        have h6 := mul_nonneg (sub_nonneg.2 p.2) h2
        linarith
      · have h5 := veto_stops hab h0 h1 hM x k (fun t => h (t + 1))
          ⟨t - 1, by omega, by simpa [Nat.sub_add_cancel h4] using e⟩
        have h6 : (1 - ρ) * tour (fun _ => M) x (veto a b ρ k) (fun t => h (t + 1)) (event {a}) ≤
            1 := (mul_le_of_le_one_left q.1 (by linarith)).trans q.2
        nlinarith [mul_nonneg p.1 (sub_nonneg.2 h6), mul_le_of_le_one_right h0 q.2]

/-- if only persons are helped who want anything but `a`, then the veto play almost never ends in
`a`.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `hab`: `a ≠ b`
* `a`, `b`: two ends (implicit), with `hab`: they are different
* `h0`: `0 ≤ ρ`
* `h1`: `ρ ≤ 1`
* `ρ`: the chance that the play ends before the next choice (implicit), with `h0` and `h1`: between
  0 and 1
* `hM`: `0 ≤ M`
* `M`: the strength of the help (implicit), with `hM`: not negative
* `x`: for each person, how good each end is
* `k`: the number of choices
* `h`: who is helped in the first, second, … choice of the robot

The result: for each number `k` of choices and each such list of persons, the probability of `a` is
at most `k exp(-M ρ)`. -/
theorem veto_goes {a b : Ω} (hab : a ≠ b) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {M : ℝ}
    (hM : 0 ≤ M) (x : I → Ω → ℝ) :
    ∀ (k : ℕ) (h : ℕ → I), (∀ t < k, x (h t) = event {a}ᶜ) →
      tour (fun _ => M) x (veto a b ρ k) h (event {a}) ≤ k * Real.exp (-(M * ρ))
  | 0, _, _ => by
      show event {a} b ≤ _
      simp [event, hab.symm]
  | k + 1, h, e => by
      rw [tour_veto hab]
      have p := stopsNow_between a b ρ M k (x (h 0))
      have q := tour_between (fun _ : I => M) x (event_between {a}) (veto_ok a b h0 h1 k)
        fun t => h (t + 1)
      have h2 := mul_nonneg (sub_nonneg.2 h1) q.1
      have h3 := goes_surely hab h0 h1 hM k
      rw [← e 0 (Nat.succ_pos _)] at h3
      have h4 := veto_goes hab h0 h1 hM x k (fun t => h (t + 1)) fun t ht =>
        e (t + 1) (Nat.succ_lt_succ ht)
      have h5 : (1 - stopsNow a b ρ M k (x (h 0))) * ((1 - ρ) *
          tour (fun _ => M) x (veto a b ρ k) (fun t => h (t + 1)) (event {a})) ≤
          tour (fun _ => M) x (veto a b ρ k) (fun t => h (t + 1)) (event {a}) :=
        (mul_le_of_le_one_left h2 (by linarith)).trans (mul_le_of_le_one_left q.1 (by linarith))
      push_cast
      linarith

/-- the mean of a number plus a multiple of a value.

* `hq`: `IsLaw q`
* `q`: a law (implicit), with `hq`
* `n`: the number of values (implicit)
* `c`: the number that is added
* `d`: the factor
* `f`: the values

The result is the equation. -/
theorem mean_affine {n : ℕ} {q : Fin n → ℝ} (hq : IsLaw q) (c d : ℝ) (f : Fin n → ℝ) :
    ∑ k, q k * (c + d * f k) = c + d * ∑ k, q k * f k := by
  simp only [mul_add, sum_add_distrib, ← sum_mul, hq.2, one_mul]
  rw [mul_sum]
  exact congrArg (c + ·) (sum_congr rfl fun k _ => by ring)

/-- the mean at the end of a number plus a multiple of a value.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `α`: the strength of the help for each person
* `x`: for each person, how good each end is
* `c`: the number that is added
* `d`: the factor
* `u`: a value for each end
* `T`: the play (implicit)

The result: the equation for each play whose chances are laws and each list of persons. -/
theorem tour_affine (α : I → ℝ) (x : I → Ω → ℝ) (c d : ℝ) (u : Ω → ℝ) :
    ∀ {T : Course Ω}, T.Ok → ∀ h : ℕ → I,
      tour α x T h (fun ω => c + d * u ω) = c + d * tour α x T h u
  | done _, _, _ => rfl
  | robot n next, hT, h => by
      simp only [tour]
      rw [sum_congr rfl fun k _ => by rw [tour_affine α x c d u (hT k)]]
      exact mean_affine (soft_law _ _) c d _
  | chance n p next, hT, h => by
      simp only [tour]
      rw [sum_congr rfl fun k _ => by rw [tour_affine α x c d u (hT.2 k)]]
      exact mean_affine hT.1 c d _

/-- a small chance to end and a great strength with which the errors in the veto play are as small
as one likes.

* `K`: a number of choices
* `hε`: `0 < ε`
* `ε`: a small number (implicit), with `hε`: positive

The result: such numbers exist. -/
theorem veto_numbers (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ M : ℝ, 0 ≤ ρ ∧ ρ ≤ 1 ∧ 0 < M ∧ K * ρ + (K + 1) * Real.exp (-(M * ρ)) ≤ ε := by
  have hK : (0 : ℝ) < K + 1 := by positivity
  have h1 : 0 < ε / (2 * (K + 1)) := by positivity
  have h0 : 0 < min 1 (ε / (2 * (K + 1))) := lt_min one_pos h1
  refine ⟨min 1 (ε / (2 * (K + 1))), 2 * (K + 1) / ε / min 1 (ε / (2 * (K + 1))), h0.le,
    min_le_left _ _, by positivity, ?_⟩
  rw [div_mul_cancel₀ _ h0.ne']
  have h2 := exp_neg_le (show 0 < 2 * ((K : ℝ) + 1) / ε by positivity)
  have h3 : ((K : ℝ) + 1) * (1 / (2 * (K + 1) / ε)) = ε / 2 := by
    field_simp
  have h4 := mul_le_mul_of_nonneg_left h2 hK.le
  have h5 : (K : ℝ) * min 1 (ε / (2 * (K + 1))) ≤ (K + 1) * (ε / (2 * (K + 1))) :=
    mul_le_mul (by linarith) (min_le_right _ _) h0.le hK.le
  have h6 : ((K : ℝ) + 1) * (ε / (2 * (K + 1))) = ε / 2 := by
    field_simp
  linarith

/-- wishes that are divided by the strength of the help for a person and multiplied by `M` are
helped as with the strength `M` for all.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `hα`: `∀ (i : I), α i ≠ 0`
* `α`: the strength of the help for each person (implicit), with `hα`: not zero
* `M`: the new strength
* `σ`: the chance of each schedule
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `x`: for each person, how good each end is
* `T`: the play
* `u`: a value for each end

The result is the equation. -/
theorem turns_scaled [Fintype S] {α : I → ℝ} (hα : ∀ i, α i ≠ 0) (M : ℝ) (σ : S → ℝ)
    (h : S → ℕ → I) (x : I → Ω → ℝ) (T : Course Ω) (u : Ω → ℝ) :
    turns α σ h (fun i ω => M / α i * x i ω) T u = turns (fun _ => M) σ h x T u := by
  have e : (fun i => α i * (M / α i)) = fun _ => M := funext fun i => mul_div_cancel₀ _ (hα i)
  exact sum_congr rfl fun s _ => by rw [tour_scale, e]

/-- **the bound on the say cannot be improved**: there are a play with `K` choices, wishes, and
another report of person `i` that raises the probability of an event by almost the chance that this
person is helped at least once.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `hα`: `∀ (i : I), α i ≠ 0`
* `α`: the strength of the help for each person (implicit), with `hα`: not zero
* `hσ`: `IsLaw σ`
* `σ`: the chance of each schedule (implicit), with `hσ`: a law
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `hab`: `a ≠ b`
* `a`, `b`: two ends (implicit), with `hab`: they are different
* `K`: a number of choices
* `i`: a person
* `hε`: `0 < ε`
* `ε`: a small number (implicit), with `hε`: positive

The result: such a play and such wishes exist. -/
theorem turns_say_sharp [Fintype S] [DecidableEq I] {α : I → ℝ} (hα : ∀ i, α i ≠ 0)
    {σ : S → ℝ} (hσ : IsLaw σ) (h : S → ℕ → I) {a b : Ω} (hab : a ≠ b) (K : ℕ) (i : I) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (x : I → Ω → ℝ) (y : Ω → ℝ) (T : Course Ω), T.Ok ∧ choices T = K ∧
      sometime σ h K i - ε ≤ turns α σ h (Function.update x i y) T (event {a}) -
        turns α σ h x T (event {a}) := by
  classical
  obtain ⟨ρ, M, h0, h1, hM, hn⟩ := veto_numbers K hε
  have hδ := (Real.exp_pos (-(M * ρ))).le
  have hKδ : 0 ≤ (K : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg K) h0
  refine ⟨fun j ω => M / α j * event {a}ᶜ ω, fun ω => M / α i * event {a} ω, veto a b ρ K,
    veto_ok a b h0 h1 K, veto_choices a b ρ K, ?_⟩
  have e : Function.update (fun j ω => M / α j * event ({a}ᶜ : Set Ω) ω) i
      (fun ω => M / α i * event {a} ω) =
      fun j ω => M / α j * Function.update (fun _ => event ({a}ᶜ : Set Ω)) i (event {a}) j ω := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [e, turns_scaled hα, turns_scaled hα M σ h fun _ => event ({a}ᶜ : Set Ω), turns, turns,
    ← sum_sub_distrib]
  have e2 : sometime σ h K i - ε = ∑ s, ((if ∃ t < K, h s t = i then σ s else 0) - σ s * ε) := by
    rw [sum_sub_distrib, ← sum_mul, hσ.2, one_mul, sometime]
    congr 1
    exact sum_congr rfl fun s _ => by congr
  rw [e2]
  refine sum_le_sum fun s _ => ?_
  have h3 := veto_goes hab h0 h1 hM.le (fun _ : I => event ({a}ᶜ : Set Ω)) K (h s)
    fun _ _ => rfl
  rw [← mul_sub]
  split_ifs with hs
  · obtain ⟨t, ht, hi⟩ := hs
    have h4 := veto_stops hab h0 h1 hM.le
      (Function.update (fun _ => event ({a}ᶜ : Set Ω)) i (event {a})) K (h s)
      ⟨t, ht, by rw [hi, Function.update_self]⟩
    have h5 : 1 - ε ≤ tour (fun _ => M)
        (Function.update (fun _ => event ({a}ᶜ : Set Ω)) i (event {a})) (veto a b ρ K) (h s)
          (event {a}) - tour (fun _ => M) (fun _ => event {a}ᶜ) (veto a b ρ K) (h s)
          (event {a}) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (hσ.1 s)
    linarith
  · have h4 := (tour_between (fun _ : I => M)
      (Function.update (fun _ => event ({a}ᶜ : Set Ω)) i (event {a})) (event_between {a})
      (veto_ok a b h0 h1 K) (h s)).1
    have h5 : -ε ≤ tour (fun _ => M)
        (Function.update (fun _ => event ({a}ᶜ : Set Ω)) i (event {a})) (veto a b ρ K) (h s)
          (event {a}) - tour (fun _ => M) (fun _ => event {a}ᶜ) (veto a b ρ K) (h s)
          (event {a}) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (hσ.1 s)
    linarith

/-- the values of the opposite event.

* `Ω`: the ends of the play (implicit)
* `E`: an event
* `ω`: an end

The result is the equation. -/
theorem event_not (E : Set Ω) (ω : Ω) : event Eᶜ ω = 1 - event E ω := by
  by_cases h : ω ∈ E <;> simp [event, h]

/-- **the bound on the share cannot be improved**: there are a play with `K` choices and wishes, not
negative for person `i`, with which the robot would bring about almost `c` for this person alone,
but by the schedule almost no more than `c` times the chance that this person is helped in every
choice.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `hα`: `∀ (i : I), 0 < α i`
* `α`: the strength of the help for each person (implicit), with `hα`: positive
* `hσ`: `IsLaw σ`
* `σ`: the chance of each schedule (implicit), with `hσ`: a law
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `hab`: `a ≠ b`
* `a`, `b`: two ends (implicit), with `hab`: they are different
* `K`: a number of choices
* `i`: a person
* `hε`: `0 < ε`
* `ε`: a small number (implicit), with `hε`: positive

The result: such a play, such wishes and such a number `c` exist. -/
theorem turns_share_sharp [Fintype S] {α : I → ℝ} (hα : ∀ i, 0 < α i) {σ : S → ℝ}
    (hσ : IsLaw σ) (h : S → ℕ → I) {a b : Ω} (hab : a ≠ b) (K : ℕ) (i : I) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (x : I → Ω → ℝ) (T : Course Ω) (c : ℝ), T.Ok ∧ choices T = K ∧ 0 < c ∧
      (∀ ω, 0 ≤ x i ω) ∧ (1 - ε) * c ≤ alone (α i) (x i) T (x i) ∧
      turns α σ h x T (x i) ≤ (always σ h K i + ε) * c := by
  classical
  obtain ⟨ρ, M, h0, h1, hM, hn⟩ := veto_numbers K hε
  have hδ := (Real.exp_pos (-(M * ρ))).le
  have hKδ : 0 ≤ (K : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg K) h0
  have hKδ' : 0 ≤ (K : ℝ) * Real.exp (-(M * ρ)) := mul_nonneg (Nat.cast_nonneg K) hδ
  have hc : 0 < M / α i := div_pos hM (hα i)
  let z : I → Ω → ℝ := fun j => if j = i then event {a}ᶜ else event {a}
  have hzi : z i = event {a}ᶜ := ite_eq_left rfl
  have e : ∀ ω, M / α i * z i ω = M / α i + -(M / α i) * event {a} ω := fun ω => by
    rw [hzi, event_not]
    ring
  have key : ∀ g : ℕ → I, tour α (fun j ω => M / α j * z j ω) (veto a b ρ K) g
      (fun ω => M / α i * z i ω) =
        M / α i * (1 - tour (fun _ => M) z (veto a b ρ K) g (event {a})) := by
    intro g
    rw [show (fun ω => M / α i * z i ω) = fun ω => M / α i + -(M / α i) * event {a} ω from
      funext e, tour_affine _ _ _ _ _ (veto_ok a b h0 h1 K), tour_scale,
      show (fun j => α j * (M / α j)) = fun _ => M from
        funext fun j => mul_div_cancel₀ _ (hα j).ne']
    ring
  refine ⟨fun j ω => M / α j * z j ω, veto a b ρ K, M / α i, veto_ok a b h0 h1 K,
    veto_choices a b ρ K, hc, fun ω => ?_, ?_, ?_⟩
  · show 0 ≤ M / α i * z i ω
    rw [hzi]
    exact mul_nonneg hc.le (event_between _ ω).1
  · have h2 := key fun _ => i
    rw [tour_const] at h2
    rw [h2, mul_comm]
    have h3 := veto_goes hab h0 h1 hM.le z K (fun _ => i) fun _ _ => hzi
    exact mul_le_mul_of_nonneg_left (by linarith) hc.le
  · have e2 : turns α σ h (fun j ω => M / α j * z j ω) (veto a b ρ K)
        (fun ω => M / α i * z i ω) =
        (∑ s, σ s * (1 - tour (fun _ => M) z (veto a b ρ K) (h s) (event {a}))) * (M / α i) := by
      rw [turns, sum_mul]
      exact sum_congr rfl fun s _ => by rw [key]; ring
    refine e2.le.trans (mul_le_mul_of_nonneg_right ?_ hc.le)
    have e3 : always σ h K i + ε = ∑ s, ((if ∀ t < K, h s t = i then σ s else 0) + σ s * ε) := by
      rw [sum_add_distrib, ← sum_mul, hσ.2, one_mul, always]
    rw [e3]
    refine sum_le_sum fun s _ => ?_
    split_ifs with hs
    · have h4 := (tour_between (fun _ : I => M) z (event_between {a}) (veto_ok a b h0 h1 K)
        (h s)).1
      nlinarith [hσ.1 s, mul_nonneg (hσ.1 s) h4, mul_nonneg (hσ.1 s) hε.le]
    · push Not at hs
      obtain ⟨t, ht, hne⟩ := hs
      have h4 := veto_stops hab h0 h1 hM.le z K (h s) ⟨t, ht, ite_eq_right hne⟩
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (hσ.1 s)

end SafeAgents.Constrained.Course

import Trial.Rules.PrincipalsPlayShare

/-!
# Two axioms for whole plays, and the two lotteries that they leave

For one choice, a lottery between the persons is the only rule in which the probability of an action
reads only the probabilities that the action would have if the robot helped each person alone
(`lottery_iff` in `Principals.lean`). For a whole play the same idea can be asked in two ways.

* **For the whole play** (`Course.ReadsAlone`): the probability of each event at the end reads only
  the probabilities that this event would have if the robot helped each person alone, in the whole
  play. This holds exactly for *one lot before the play* (`lotOnce_iff`).
* **In every choice** (`Course.ReadsAloneNow`): the probability of an action reads only the
  probabilities that the action would have in this choice if the robot helped each person alone
  here, and later went on as it really does. Together with "it only looks ahead" this holds exactly
  for *a new lot in every choice*, with the same weights in all choices (`lotEach_iff`).

Both need at least three ends and strengths that are not 0. What sets the two apart is in
`PrincipalsPlayShare.lean`: the first one gives each person a share of the whole play, but has to
remember whom it helps; the second one only looks ahead, and a small weight can have a large say.

Definitions: `Course.GivesLaws`, `Course.event`, `Course.ReadsAlone`, `Course.ReadsAloneNow`,
`Course.Can`, `Course.three`, `Course.two`.
-/

namespace SafeAgents.Constrained

open Finset

namespace Course

variable {Ω I : Type}

/-- the way to help gives a law of the ends for each play: its numbers are means for one law,
whatever number of the ends one asks for.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype Ω]`: finitely many ends
* `P`: the way to help

The result is a proposition. -/
def GivesLaws [Fintype Ω] (P : Helps I Ω) : Prop :=
  ∀ (x : I → Ω → ℝ) (T : Course Ω), T.Ok → ∃ μ : Ω → ℝ, IsLaw μ ∧ ∀ u, P x T u = ∑ ω, μ ω * u ω

/-- an event at the end as a number: 1 for the ends in `E`, 0 for the others. Its mean is the
probability of `E`.

* `Ω`: the ends of the play (implicit)
* `E`: the set of ends

The result is a number for each end. -/
noncomputable def event (E : Set Ω) : Ω → ℝ := E.indicator fun _ => 1

/-- **for the whole play only what the robot would do for each person alone counts**: there is one
function that gives the probability of each event at the end from the probabilities that the event
would have if the robot helped each person alone.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `α`: the strength of each person
* `P`: the way to help

The result is a proposition. -/
def ReadsAlone (α : I → ℝ) (P : Helps I Ω) : Prop :=
  ∃ F : (I → ℝ) → ℝ, ∀ (x : I → Ω → ℝ) (T : Course Ω), T.Ok → ∀ E : Set Ω,
    P x T (event E) = F fun i => alone (α i) (x i) T (event E)

/-- **in every choice only what the robot would do for each person alone counts**: there is one
function that gives the probability of each action from the probabilities that it would have in this
choice if the robot helped each person alone here and later went on as it really does.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `α`: the strength of each person
* `P`: the way to help

The result is a proposition. -/
def ReadsAloneNow (α : I → ℝ) (P : Helps I Ω) : Prop :=
  ∃ F : (I → ℝ) → ℝ, ∀ (x : I → Ω → ℝ) (n : ℕ) (next : Fin (n + 1) → Course Ω) (u : Ω → ℝ),
    P x (robot n next) u =
      ∑ k, F (fun i => soft (α i) (fun j => P x (next j) (x i)) k) * P x (next k) u

/-- a mixture of laws of the ends is a law of the ends.

* `hp`, `hf`: `IsLaw p`; `∀ (k : Fin (n + 1)), ∃ (μ : Ω → ℝ), IsLaw μ ∧ ∀ (u : Ω → ℝ), f k u = ∑ ω,
  μ ω * u ω`
* `Ω`: the ends of the play (implicit)
* `[Fintype Ω]`: finitely many ends
* `n`: one less than the number of parts (implicit)
* `p`: the probability of each part (implicit), with `hp`: a law
* `f`: the mean in each part (implicit), with `hf`: each is the mean for a law

The result: such a law for the mixture exists. -/
theorem law_mix [Fintype Ω] {n : ℕ} {p : Fin (n + 1) → ℝ} (hp : IsLaw p)
    {f : Fin (n + 1) → (Ω → ℝ) → ℝ}
    (hf : ∀ k, ∃ μ : Ω → ℝ, IsLaw μ ∧ ∀ u, f k u = ∑ ω, μ ω * u ω) :
    ∃ μ : Ω → ℝ, IsLaw μ ∧ ∀ u, ∑ k, p k * f k u = ∑ ω, μ ω * u ω := by
  choose μ hμ h using hf
  refine ⟨fun ω => ∑ k, p k * μ k ω, ⟨fun ω => sum_nonneg fun k _ =>
    mul_nonneg (hp.1 k) ((hμ k).1 ω), ?_⟩, fun u => ?_⟩
  · rw [sum_comm]
    calc _ = ∑ k, p k := sum_congr rfl fun k _ => by rw [← mul_sum, (hμ k).2, mul_one]
      _ = 1 := hp.2
  · simp only [h, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- if the robot helps one person, the ends have a law.

* `Ω`: the ends of the play (implicit)
* `[Fintype Ω]`: finitely many ends
* `α`: the strength
* `y`: the values of the person
* `T`: the play (implicit); its probabilities have to be laws

The result: such a law exists. -/
theorem alone_law [Fintype Ω] (α : ℝ) (y : Ω → ℝ) :
    ∀ {T : Course Ω}, T.Ok → ∃ μ : Ω → ℝ, IsLaw μ ∧ ∀ u, alone α y T u = ∑ ω, μ ω * u ω
  | done ω, _ => by
      classical
      refine ⟨fun o => if o = ω then 1 else 0, ⟨fun o => ?_, by simp⟩, fun u => by simp [alone]⟩
      show (0 : ℝ) ≤ if o = ω then 1 else 0
      split_ifs <;> norm_num
  | robot _ _, h => law_mix (soft_law _ _) fun k => alone_law α y (h k)
  | chance _ _ _, h => law_mix h.1 fun k => alone_law α y (h.2 k)

/-- one lot before the play gives a law of the ends for each play.

* `hw`: `IsLaw w`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype Ω]`: finitely many ends
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person
* `w`: the weight of each person (implicit), with `hw`: a law

The result is the property. -/
theorem lotOnce_laws [Fintype Ω] [Fintype I] (α : I → ℝ) {w : I → ℝ} (hw : IsLaw w) :
    GivesLaws (lotOnce α w : Helps I Ω) := by
  intro x T hT
  choose μ hμ h using fun i => alone_law (α i) (x i) hT
  refine ⟨fun ω => ∑ i, w i * μ i ω, ⟨fun ω => sum_nonneg fun i _ =>
    mul_nonneg (hw.1 i) ((hμ i).1 ω), ?_⟩, fun u => ?_⟩
  · rw [sum_comm]
    calc _ = ∑ i, w i := sum_congr rfl fun i _ => by rw [← mul_sum, (hμ i).2, mul_one]
      _ = 1 := hw.2
  · simp only [lotOnce, h, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- a way to help that only looks ahead gives a law of the ends for each play.

* `hP`: `LooksAhead P`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype Ω]`: finitely many ends
* `P`: the way to help (implicit), with `hP`: it only looks ahead

The result is the property. -/
theorem ahead_laws [Fintype Ω] {P : Helps I Ω} (hP : LooksAhead P) : GivesLaws P := by
  intro x T
  induction T with
  | done ω =>
      intro _
      obtain ⟨μ, hμ, h⟩ := alone_law (Ω := Ω) 0 (fun _ => 0) (T := done ω) trivial
      exact ⟨μ, hμ, fun u => by rw [hP.done, ← h u, alone]⟩
  | robot n next ih =>
      intro hT
      obtain ⟨q, hq, h⟩ := hP.robot x n next
      obtain ⟨μ, hμ, h'⟩ := law_mix hq fun k => ih k (hT k)
      exact ⟨μ, hμ, fun u => by rw [h, h']⟩
  | chance n p next ih =>
      intro hT
      obtain ⟨μ, hμ, h'⟩ := law_mix hT.1 fun k => ih k (hT.2 k)
      exact ⟨μ, hμ, fun u => by rw [hP.chance, h']⟩

/-- an event at the end is possible in a play, if the robot may choose any action.

* `Ω`: the ends of the play (implicit)
* `E`: the set of ends

The result is a proposition about a play. -/
def Can (E : Set Ω) : Course Ω → Prop
  | done ω => ω ∈ E
  | robot _ next => ∃ k, Can E (next k)
  | chance _ p next => ∃ k, 0 < p k ∧ Can E (next k)

/-- the number of an event is between 0 and 1.

* `Ω`: the ends of the play (implicit)
* `E`: the set of ends
* `ω`: an end

The result: the two inequalities. -/
theorem event_between (E : Set Ω) (ω : Ω) : 0 ≤ event E ω ∧ event E ω ≤ 1 := by
  classical
  simp only [event, Set.indicator_apply]
  split_ifs <;> norm_num

/-- a possible event has a positive probability, whomever the robot helps: a soft choice excludes no
action.

* `Ω`: the ends of the play (implicit)
* `E`: the set of ends (implicit)
* `α`: the strength
* `y`: the values of the person
* `T`: the play (implicit); its probabilities have to be laws

The result is the inequality. -/
theorem can_pos {E : Set Ω} (α : ℝ) (y : Ω → ℝ) :
    ∀ {T : Course Ω}, T.Ok → Can E T → 0 < alone α y T (event E)
  | done ω, _, h => by
      have h' : ω ∈ E := h
      simp [alone, event, h']
  | robot n next, hT, h => by
      obtain ⟨k, hk⟩ := h
      exact sum_pos' (fun j _ => mul_nonneg (soft_pos _ _ _).le
        (alone_between (event_between E) (hT j)).1)
        ⟨k, mem_univ k, mul_pos (soft_pos _ _ _) (can_pos α y (hT k) hk)⟩
  | chance n p next, hT, h => by
      obtain ⟨k, hp, hk⟩ := h
      exact sum_pos' (fun j _ => mul_nonneg (hT.1.1 j)
        (alone_between (event_between E) (hT.2 j)).1)
        ⟨k, mem_univ k, mul_pos hp (can_pos α y (hT.2 k) hk)⟩

/-- an impossible event has the probability 0, whomever the robot helps.

* `Ω`: the ends of the play (implicit)
* `E`: the set of ends (implicit)
* `α`: the strength
* `y`: the values of the person
* `T`: the play (implicit); its probabilities have to be laws

The result is the equation. -/
theorem cannot_zero {E : Set Ω} (α : ℝ) (y : Ω → ℝ) :
    ∀ {T : Course Ω}, T.Ok → ¬ Can E T → alone α y T (event E) = 0
  | done ω, _, h => by
      have h' : ω ∉ E := h
      simp [alone, event, h']
  | robot n next, hT, h => by
      refine sum_eq_zero fun k _ => ?_
      rw [cannot_zero α y (hT k) fun hk => h ⟨k, hk⟩, mul_zero]
  | chance n p next, hT, h => by
      refine sum_eq_zero fun k _ => ?_
      rcases (hT.1.1 k).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · rw [cannot_zero α y (hT.2 k) fun hk => h ⟨k, h0, hk⟩, mul_zero]

/-- the probabilities of an event and of its opposite add up to 1.

* `hμ`: `IsLaw μ`
* `Ω`: the ends of the play (implicit)
* `[Fintype Ω]`: finitely many ends
* `μ`: the law of the ends (implicit), with `hμ`: a law
* `E`: the set of ends

The result is the equation. -/
theorem event_compl [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ) (E : Set Ω) :
    ∑ ω, μ ω * event E ω + ∑ ω, μ ω * event Eᶜ ω = 1 := by
  classical
  rw [← sum_add_distrib, ← hμ.2]
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ E <;> simp [event, h]

/-- a play with one choice of the robot between three ends.

* `Ω`: the ends of the play (implicit)
* `a`: the first end
* `b`: the second end
* `z`: the third end

The result is a play. -/
def three (a b z : Ω) : Course Ω := robot 2 ![done a, done b, done z]

/-- a play with one choice of the robot between two ends.

* `Ω`: the ends of the play (implicit)
* `a`: the first end
* `b`: the second end

The result is a play. -/
def two (a b : Ω) : Course Ω := robot 1 ![done a, done b]

/-- the play `three` has no events, so its probabilities are laws.

* `Ω`: the ends of the play (implicit)
* `a`: the first end
* `b`: the second end
* `z`: the third end

The result is the property. -/
theorem three_ok (a b z : Ω) : (three a b z).Ok := by
  intro k
  fin_cases k <;> exact trivial

/-- the play `two` has no events, so its probabilities are laws.

* `Ω`: the ends of the play (implicit)
* `a`: the first end
* `b`: the second end

The result is the property. -/
theorem two_ok (a b : Ω) : (two a b).Ok := by
  intro k
  fin_cases k <;> exact trivial

/-- each law with positive probabilities is the soft choice for some values.

* `hα`, `hu`, `h0`: `α ≠ 0`; `IsLaw u`; `∀ (k : Fin (n + 1)), 0 < u k`
* `α`: the strength (implicit), with `hα`: not 0
* `n`: one less than the number of actions (implicit)
* `u`: the probabilities (implicit), with `hu`: a law, and `h0`: positive

The result is the equation, for the values `log(u) / α`. -/
theorem soft_reached {α : ℝ} (hα : α ≠ 0) {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : IsLaw u)
    (h0 : ∀ k, 0 < u k) : soft α (fun k => Real.log (u k) / α) = u := by
  funext k
  have h : ∀ k, Real.exp (α * (Real.log (u k) / α)) = u k := fun k => by
    rw [mul_div_cancel₀ _ hα, Real.exp_log (h0 k)]
  simp only [soft, h, hu.2, div_one]

/-- there are values with which the soft choice between three ends has the probabilities that one
wants, for each person.

* `hα`, `hab`, `haz`, `hbz`, `hp`, `hq`, `hpq`: `∀ (i : I), α i ≠ 0`; `a ≠ b`; `a ≠ z`; `b ≠ z`;
  `∀ (i : I), 0 < p i`; `∀ (i : I), 0 < q i`; `∀ (i : I), p i + q i < 1`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[DecidableEq Ω]`: one can decide whether two ends are the same
* `α`: the strength of each person (implicit), with `hα`: not 0
* `a`: an end (implicit)
* `b`: another end (implicit), with `hab`: not `a`
* `z`: a third end (implicit), with `haz`, `hbz`: neither `a` nor `b`
* `p`: the probability of the first end for each person (implicit), with `hp`: positive
* `q`: the probability of the second end for each person (implicit), with `hq`: positive, and `hpq`:
  the third end keeps a positive probability

The result: such values exist. -/
theorem wanted [DecidableEq Ω] {α : I → ℝ} (hα : ∀ i, α i ≠ 0) {a b z : Ω} (hab : a ≠ b)
    (haz : a ≠ z) (hbz : b ≠ z) {p q : I → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hpq : ∀ i, p i + q i < 1) :
    ∃ x : I → Ω → ℝ, ∀ i, soft (α i) ![x i a, x i b, x i z] = ![p i, q i, 1 - p i - q i] := by
  refine ⟨fun i ω => if ω = a then Real.log (p i) / α i else if ω = b then Real.log (q i) / α i
    else Real.log (1 - p i - q i) / α i, fun i => ?_⟩
  have hl : IsLaw ![p i, q i, 1 - p i - q i] := by
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k
      exacts [(hp i).le, (hq i).le, by show 0 ≤ 1 - p i - q i; linarith [hpq i]]
    · simp [Fin.sum_univ_three]
  have h0 : ∀ k, 0 < ![p i, q i, 1 - p i - q i] k := by
    intro k
    fin_cases k
    exacts [hp i, hq i, by show 0 < 1 - p i - q i; linarith [hpq i]]
  rw [← soft_reached (hα i) hl h0]
  congr 1
  funext k
  fin_cases k
  · simp
  · simp [hab.symm]
  · simp [haz.symm, hbz.symm]

/-- there are values with which the soft choice between two ends has the probabilities that one
wants, for each person.

* `hα`, `hab`, `hp`: `∀ (i : I), α i ≠ 0`; `a ≠ b`; `∀ (i : I), 0 < p i ∧ p i < 1`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[DecidableEq Ω]`: one can decide whether two ends are the same
* `α`: the strength of each person (implicit), with `hα`: not 0
* `a`: an end (implicit)
* `b`: another end (implicit), with `hab`: not `a`
* `p`: the probability of the first end for each person (implicit), with `hp`: between 0 and 1

The result: such values exist. -/
theorem wanted_two [DecidableEq Ω] {α : I → ℝ} (hα : ∀ i, α i ≠ 0) {a b : Ω} (hab : a ≠ b)
    {p : I → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) :
    ∃ x : I → Ω → ℝ, ∀ i, soft (α i) ![x i a, x i b] = ![p i, 1 - p i] := by
  refine ⟨fun i ω => if ω = a then Real.log (p i) / α i else Real.log (1 - p i) / α i,
    fun i => ?_⟩
  have hl : IsLaw ![p i, 1 - p i] := by
    refine ⟨fun k => ?_, by simp⟩
    fin_cases k
    exacts [(hp i).1.le, by show 0 ≤ 1 - p i; linarith [(hp i).2]]
  have h0 : ∀ k, 0 < ![p i, 1 - p i] k := by
    intro k
    fin_cases k
    exacts [(hp i).1, by show 0 < 1 - p i; linarith [(hp i).2]]
  rw [← soft_reached (hα i) hl h0]
  congr 1
  funext k
  fin_cases k
  · simp
  · simp [hab.symm]

/-- with at least two actions no action is certain in a soft choice.

* `hn`: `0 < n`
* `α`: the strength
* `n`: one less than the number of actions (implicit), with `hn`: at least two actions
* `q`: the value of each action
* `k`: the action

The result is the inequality. -/
theorem soft_lt_one (α : ℝ) {n : ℕ} (hn : 0 < n) (q : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    soft α q k < 1 := by
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨j, hj⟩ := exists_ne k
  rw [← (soft_law α q).2, ← add_sum_erase univ _ (mem_univ k)]
  exact lt_add_of_pos_right _ (sum_pos (fun i _ => soft_pos α q i)
    ⟨j, mem_erase.2 ⟨hj, mem_univ j⟩⟩)

/-- a single action is certain.

* `α`: the strength
* `q`: the value of the action
* `k`: the action

The result is the equation. -/
theorem soft_single (α : ℝ) (q : Fin (0 + 1) → ℝ) (k : Fin (0 + 1)) : soft α q k = 1 := by
  have h := (soft_law α q).2
  have hk : ∀ j : Fin (0 + 1), j = k := fun j => Fin.ext (by omega)
  rw [sum_eq_single k (fun j _ hj => absurd (hk j) hj) fun h => absurd (mem_univ k) h] at h
  exact h

/-- a function of the probabilities for the single persons that adds up, is not negative and gives
three probabilities with the sum 1 for three actions is a mean with fixed weights.

* `h0`, `hadd`, `h1`: `∀ (p : I → ℝ), (∀ (i : I), 0 < p i ∧ p i < 1) → 0 ≤ F p`; it adds up; `F p +
  F q + F (1 - p - q) = 1`, each for probabilities strictly between 0 and 1
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `F`: the function (implicit), with `h0`, `hadd`, `h1`: the three conditions

The result: such weights exist, and they are a law. -/
theorem weights_of [Fintype I] {F : (I → ℝ) → ℝ}
    (h0 : ∀ p, (∀ i, 0 < p i ∧ p i < 1) → 0 ≤ F p)
    (hadd : ∀ p q : I → ℝ, (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∀ i, p i + q i < 1) →
      F (p + q) = F p + F q)
    (h1 : ∀ p q : I → ℝ, (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∀ i, p i + q i < 1) →
      F p + F q + F (1 - p - q) = 1) :
    ∃ w : I → ℝ, IsLaw w ∧ ∀ p, (∀ i, 0 < p i ∧ p i < 1) → F p = ∑ i, w i * p i := by
  classical
  obtain ⟨w, hw, h⟩ := linear_of_cube h0 hadd
  refine ⟨w, ⟨hw, ?_⟩, h⟩
  have e := h1 (fun _ => 1 / 3) (fun _ => 1 / 3) (fun _ => by norm_num) (fun _ => by norm_num)
    fun _ => by norm_num
  rw [h _ fun _ => by norm_num, h _ fun i => by
    show 0 < (1 : ℝ) - 1 / 3 - 1 / 3 ∧ (1 : ℝ) - 1 / 3 - 1 / 3 < 1
    norm_num] at e
  have : ∀ i, w i * ((1 - (fun _ => (1 : ℝ) / 3) - fun _ => 1 / 3 : I → ℝ) i) = w i * (1 / 3) :=
    fun i => by
      show w i * ((1 : ℝ) - 1 / 3 - 1 / 3) = _
      norm_num
  simp only [this, ← sum_mul] at e
  linarith

/-- **a new lot in every choice, by two axioms**: the robot only looks ahead, and in every choice
only what it would do for each person alone counts. The weights are the same in all choices.

* `hα`, `hab`, `haz`, `hbz`: `∀ (i : I), α i ≠ 0`; `a ≠ b`; `a ≠ z`; `b ≠ z`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype Ω]`: finitely many ends
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person (implicit), with `hα`: not 0
* `a`: an end (implicit)
* `b`: another end (implicit), with `hab`: not `a`
* `z`: a third end (implicit), with `haz`, `hbz`: neither `a` nor `b`
* `P`: the way to help

The result is the equivalence. -/
theorem lotEach_iff [Fintype Ω] [Fintype I] {α : I → ℝ} (hα : ∀ i, α i ≠ 0)
    {a b z : Ω} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (P : Helps I Ω) :
    (LooksAhead P ∧ ReadsAloneNow α P) ↔ ∃ w : I → ℝ, IsLaw w ∧ P = lotEach α w := by
  classical
  refine ⟨fun ⟨hP, F, hF⟩ => ?_, ?_⟩
  · have hthree : ∀ (x : I → Ω → ℝ) (u : Ω → ℝ), P x (three a b z) u =
        F (fun i => soft (α i) ![x i a, x i b, x i z] 0) * u a +
          F (fun i => soft (α i) ![x i a, x i b, x i z] 1) * u b +
            F (fun i => soft (α i) ![x i a, x i b, x i z] 2) * u z := by
      intro x u
      have e : ∀ i, (fun j => P x ((![done a, done b, done z] : Fin 3 → Course Ω) j) (x i)) =
          ![x i a, x i b, x i z] := by
        intro i
        funext j
        fin_cases j <;> exact hP.done _ _ _
      rw [three, hF]
      simp only [e]
      refine (Fin.sum_univ_three _).trans ?_
      congr 1
      · congr 1
        · exact congrArg _ (hP.done _ _ _)
        · exact congrArg _ (hP.done _ _ _)
      · exact congrArg _ (hP.done _ _ _)
    have htwo : ∀ (x : I → Ω → ℝ) (u : Ω → ℝ), P x (two a b) u =
        F (fun i => soft (α i) ![x i a, x i b] 0) * u a +
          F (fun i => soft (α i) ![x i a, x i b] 1) * u b := by
      intro x u
      have e : ∀ i, (fun j => P x ((![done a, done b] : Fin 2 → Course Ω) j) (x i)) =
          ![x i a, x i b] := by
        intro i
        funext j
        fin_cases j <;> exact hP.done _ _ _
      rw [two, hF]
      simp only [e]
      refine (Fin.sum_univ_two _).trans ?_
      congr 1
      · exact congrArg _ (hP.done _ _ _)
      · exact congrArg _ (hP.done _ _ _)
    have laws := ahead_laws hP
    have one : ∀ x {T : Course Ω}, T.Ok → P x T (fun _ => 1) = 1 := by
      intro x T hT
      obtain ⟨μ, hμ, h⟩ := laws x T hT
      rw [h]
      simpa using hμ.2
    have g2 : ∀ p : I → ℝ, (∀ i, 0 < p i ∧ p i < 1) → F p + F (1 - p) = 1 ∧ 0 ≤ F p := by
      intro p hp
      obtain ⟨x, hx⟩ := wanted_two hα hab hp
      have h1 := htwo x fun _ => 1
      have h2 := htwo x (event {a})
      rw [one x (two_ok a b)] at h1
      simp only [hx, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h1 h2
      obtain ⟨μ, hμ, h⟩ := laws x _ (two_ok a b)
      have h3 : 0 ≤ P x (two a b) (event {a}) := by
        rw [h]
        exact sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (event_between _ ω).1
      rw [h2] at h3
      simp only [event, Set.indicator_apply, Set.mem_singleton_iff, hab.symm, ite_true, ite_false,
        mul_one, mul_zero, add_zero] at h3
      exact ⟨h1.symm, h3⟩
    have g3 : ∀ p q : I → ℝ, (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∀ i, p i + q i < 1) →
        F p + F q + F (1 - p - q) = 1 := by
      intro p q hp hq hpq
      obtain ⟨x, hx⟩ := wanted hα hab haz hbz hp hq hpq
      have h1 := hthree x fun _ => 1
      rw [one x (three_ok a b z)] at h1
      simp only [hx, mul_one] at h1
      exact h1.symm
    obtain ⟨w, hw, h⟩ := weights_of (F := F) (fun p hp => (g2 p hp).2) (fun p q hp hq hpq => by
      have h1 := g3 p q hp hq hpq
      have h2 := (g2 (p + q) fun i => ⟨add_pos (hp i) (hq i), hpq i⟩).1
      rw [← sub_sub] at h2
      linarith) g3
    have full : F (fun _ => 1) = 1 := by
      have h1 := hF (fun _ _ => 0) 0 (fun _ => done a) fun _ => 1
      obtain ⟨q, hq, h2⟩ := hP.robot (fun _ _ => 0) 0 fun _ => done a
      have h3 := hq.2
      rw [h2] at h1
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hP.done, mul_one] at h1 h3
      rw [h3] at h1
      exact (congrArg F (funext fun i => (soft_single _ _ _).symm)).trans h1.symm
    refine ⟨w, hw, ?_⟩
    funext x T u
    induction T generalizing u with
    | done ω => rw [hP.done, lotEach]
    | chance n p next ih =>
        rw [hP.chance, lotEach]
        exact sum_congr rfl fun k _ => by rw [ih k u]
    | robot n next ih =>
        rw [hF, lotEach]
        refine sum_congr rfl fun k _ => ?_
        rw [ih k u]
        congr 1
        have e : ∀ i, (fun j => P x (next j) (x i)) = fun j => lotEach α w x (next j) (x i) :=
          fun i => funext fun j => ih j (x i)
        simp only [e]
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have e1 : ∀ i, soft (α i) (fun j => lotEach α w x (next j) (x i)) k = 1 := fun i =>
            soft_single _ _ _
          simp only [e1, full, mul_one, hw.2]
        · exact h _ fun i => ⟨soft_pos _ _ _, soft_lt_one _ hn _ _⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨lotEach_ahead α hw, fun p => ∑ i, w i * p i, fun x n next u => rfl⟩

/-- the mean at the end of a play with one choice between three ends.

* `Ω`: the ends of the play (implicit)
* `α`: the strength
* `y`: the values of the person
* `a`: the first end
* `b`: the second end
* `z`: the third end
* `u`: a number for each end

The result is the equation. -/
theorem three_event (α : ℝ) (y : Ω → ℝ) (a b z : Ω) (u : Ω → ℝ) :
    alone α y (three a b z) u = soft α ![y a, y b, y z] 0 * u a +
      soft α ![y a, y b, y z] 1 * u b + soft α ![y a, y b, y z] 2 * u z := by
  have e : (fun j => alone α y ((![done a, done b, done z] : Fin 3 → Course Ω) j) y) =
      ![y a, y b, y z] := by
    funext j
    fin_cases j <;> rfl
  rw [three, alone]
  simp only [e]
  exact Fin.sum_univ_three _

/-- **one lot before the play, by one axiom**: for the whole play only what the robot would do for
each person alone counts.

* `hα`, `hab`, `haz`, `hbz`: `∀ (i : I), α i ≠ 0`; `a ≠ b`; `a ≠ z`; `b ≠ z`
* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[Fintype Ω]`: finitely many ends
* `[Fintype I]`: finitely many persons
* `α`: the strength of each person (implicit), with `hα`: not 0
* `a`: an end (implicit)
* `b`: another end (implicit), with `hab`: not `a`
* `z`: a third end (implicit), with `haz`, `hbz`: neither `a` nor `b`
* `P`: the way to help

The result is the equivalence, for all plays whose probabilities are laws. -/
theorem lotOnce_iff [Fintype Ω] [Fintype I] {α : I → ℝ} (hα : ∀ i, α i ≠ 0)
    {a b z : Ω} (hab : a ≠ b) (haz : a ≠ z) (hbz : b ≠ z) (P : Helps I Ω) :
    (GivesLaws P ∧ ReadsAlone α P) ↔
      ∃ w : I → ℝ, IsLaw w ∧ ∀ x T, T.Ok → ∀ u, P x T u = lotOnce α w x T u := by
  classical
  refine ⟨fun ⟨hP, F, hF⟩ => ?_, ?_⟩
  · have zero : F (fun _ => 0) = 0 := by
      obtain ⟨μ, hμ, h⟩ := hP (fun _ _ => 0) (done a) trivial
      have h1 := hF (fun _ _ => 0) (done a) trivial ∅
      rw [h] at h1
      simpa [event, alone] using h1.symm
    have full : F (fun _ => 1) = 1 := by
      obtain ⟨μ, hμ, h⟩ := hP (fun _ _ => 0) (done a) trivial
      have h1 := hF (fun _ _ => 0) (done a) trivial Set.univ
      rw [h] at h1
      simp only [event, Set.indicator_univ, mul_one, alone, hμ.2] at h1
      exact h1.symm
    have key : ∀ p q : I → ℝ, (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∀ i, p i + q i < 1) →
        0 ≤ F p ∧ F (p + q) = F p + F q ∧ F p + F q + F (1 - p - q) = 1 := by
      intro p q hp hq hpq
      obtain ⟨x, hx⟩ := wanted hα hab haz hbz hp hq hpq
      obtain ⟨μ, hμ, h⟩ := hP x (three a b z) (three_ok a b z)
      have ev : ∀ E : Set Ω, ∑ ω, μ ω * event E ω =
          F fun i => p i * event E a + q i * event E b + (1 - p i - q i) * event E z := by
        intro E
        rw [← h, hF x _ (three_ok a b z)]
        congr 1
        funext i
        rw [three_event, hx]
        simp
      have e2 : ∀ ω, event {a, b} ω = event {a} ω + event {b} ω := by
        intro ω
        by_cases h1 : ω = a
        · simp [event, h1, hab]
        · by_cases h2 : ω = b <;> simp [event, h1, h2, hab.symm]
      have e3 : ∀ ω, event {a, b, z} ω = event {a} ω + event {b} ω + event {z} ω := by
        intro ω
        by_cases h1 : ω = a
        · simp [event, h1, hab, haz]
        · by_cases h2 : ω = b
          · simp [event, h2, hab.symm, hbz]
          · by_cases h3 : ω = z <;> simp [event, h1, h2, h3, haz.symm, hbz.symm]
      have ea : ∑ ω, μ ω * event {a} ω = F p := by
        rw [ev]
        congr 1
        funext i
        simp [event, hab.symm, haz.symm]
      have eb : ∑ ω, μ ω * event {b} ω = F q := by
        rw [ev]
        congr 1
        funext i
        simp [event, hab, hbz.symm]
      have ez : ∑ ω, μ ω * event {z} ω = F (1 - p - q) := by
        rw [ev]
        congr 1
        funext i
        simp [event, haz, hbz]
      have eab : ∑ ω, μ ω * event {a, b} ω = F (p + q) := by
        rw [ev]
        congr 1
        funext i
        simp [event, haz.symm, hbz.symm]
      have eall : ∑ ω, μ ω * event {a, b, z} ω = 1 := by
        refine (ev _).trans ((congrArg F (funext fun i => ?_)).trans full)
        simp [event]
      refine ⟨?_, ?_, ?_⟩
      · rw [← ea]
        exact sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (event_between _ ω).1
      · rw [← eab, ← ea, ← eb, ← sum_add_distrib]
        exact sum_congr rfl fun ω _ => by rw [e2, mul_add]
      · rw [← ea, ← eb, ← ez, ← eall, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun ω _ => by rw [e3, mul_add, mul_add]
    obtain ⟨w, hw, hl⟩ := weights_of (F := F) (fun p hp => (key p (fun i => (1 - p i) / 2)
      (fun i => (hp i).1) (fun i => by linarith [(hp i).2]) fun i => by linarith [(hp i).2]).1)
      (fun p q hp hq hpq => (key p q hp hq hpq).2.1) fun p q hp hq hpq => (key p q hp hq hpq).2.2
    refine ⟨w, hw, fun x T hT u => ?_⟩
    have ev : ∀ E : Set Ω, P x T (event E) = ∑ i, w i * alone (α i) (x i) T (event E) := by
      intro E
      rw [hF x T hT]
      by_cases h1 : Can E T
      · by_cases h2 : Can Eᶜ T
        · refine hl _ fun i => ⟨can_pos _ _ hT h1, ?_⟩
          obtain ⟨ν, hν, hν'⟩ := alone_law (α i) (x i) hT
          have h3 := can_pos (α i) (x i) hT h2
          have h4 := event_compl hν E
          rw [hν'] at h3 ⊢
          linarith
        · have h3 : ∀ i, alone (α i) (x i) T (event E) = 1 := by
            intro i
            obtain ⟨ν, hν, hν'⟩ := alone_law (α i) (x i) hT
            have h3 := cannot_zero (α i) (x i) hT h2
            have h4 := event_compl hν E
            rw [hν'] at h3 ⊢
            linarith
          simp only [h3, full, mul_one, hw.2]
      · simp only [cannot_zero _ _ hT h1, zero, mul_zero, sum_const_zero]
    obtain ⟨μ, hμ, h⟩ := hP x T hT
    choose ν hν hν' using fun i => alone_law (α i) (x i) hT
    have single : ∀ (ρ : Ω → ℝ) (o : Ω), ∑ ω, ρ ω * event {o} ω = ρ o := by
      intro ρ o
      simp [event, Set.indicator_apply]
    have hμν : ∀ o, μ o = ∑ i, w i * ν i o := by
      intro o
      have h1 := ev {o}
      rw [h, single] at h1
      rw [h1]
      exact sum_congr rfl fun i _ => by rw [hν' i, single]
    rw [h]
    simp only [hμν, lotOnce, hν', sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rintro ⟨w, hw, h⟩
    refine ⟨fun x T hT => ?_, fun p => ∑ i, w i * p i, fun x T hT E => h x T hT _⟩
    obtain ⟨μ, hμ, h'⟩ := lotOnce_laws α hw x T hT
    exact ⟨μ, hμ, fun u => by rw [h x T hT, h']⟩

end Course

end SafeAgents.Constrained

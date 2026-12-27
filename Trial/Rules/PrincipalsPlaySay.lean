import Trial.Rules.PrincipalsPlayOwn
import Trial.Rules.PrincipalsPlayGain
import Trial.Rules.Wishes

/-!
# One lot before the play, from agreement and a limit on what a report can change

Three demands on the way in which a robot helps several persons over a whole play
(`PrincipalsPlay.lean`):

* for each play and each report the ends have probabilities (`GivesLaws`);
* **agreement** (`UnanimousOnPlay`): if in a play the robot would do the same for each person alone,
  then it does this;
* **a report counts for its weight** (`SayCountsOnPlay`): if one person reports something else, then
  the probability of each event at the end changes by at most the weight of this person times the
  change that there would be if the person were helped alone.

**`lotOnce_iff_say`**: these three hold exactly if the robot draws one person before the play, with
the weights as chances, and helps this person in the whole play. The same holds for one choice
(`lottery_iff_say`) and for a robot that does not know the type of its principal
(`Wishes.draw_iff_say`: the drawn guess). There need not be three ends, other than for `lotOnce_iff`
in `PrincipalsPlayOwn.lean`, but the weights are given.

The proof is `lottery_of_say`. By the third demand, a change of all reports changes the probability
by at most the weighted sum of the changes for each person alone. Now compare with the case where
all persons want what the person with the greatest probability wants, and with the case where all
want what the one with the least wants. By the second demand the probability is known there. The two
bounds together leave one value, the weighted mean.
-/

namespace SafeAgents.Constrained

open Finset

variable {I A Ω : Type}

/-- if the report of one person changes a number `Φ` by at most the weight times what it changes in
`ψ`, then all reports together change it by at most the weighted sum.

* `D`: the reports that a person can make (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `h`: `∀ (x : I → D) (i : I) (r : D), |Φ (Function.update x i r) - Φ x| ≤ w i * |ψ i r - ψ i (x
  i)|`
* `Φ`: a number for each list of reports (implicit)
* `ψ`: for each person, a number for each report (implicit)
* `w`: the weight of each person (implicit)
* `x`: the reports before
* `y`: the reports after

The result is the inequality. -/
theorem say_sum {D : Type} [Fintype I] [DecidableEq I] {Φ : (I → D) → ℝ} {ψ : I → D → ℝ}
    {w : I → ℝ}
    (h : ∀ x i r, |Φ (Function.update x i r) - Φ x| ≤ w i * |ψ i r - ψ i (x i)|) (x y : I → D) :
    |Φ y - Φ x| ≤ ∑ i, w i * |ψ i (y i) - ψ i (x i)| := by
  have key : ∀ s : Finset I, |Φ (fun i => if i ∈ s then y i else x i) - Φ x| ≤
      ∑ i ∈ s, w i * |ψ i (y i) - ψ i (x i)| := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have e : (fun j => if j ∈ insert i s then y j else x j) =
          Function.update (fun j => if j ∈ s then y j else x j) i (y i) := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
      have h1 := h (fun j => if j ∈ s then y j else x j) i (y i)
      rw [← e] at h1
      simp only [hi, ite_false] at h1
      rw [sum_insert hi]
      exact (abs_sub_le _ _ _).trans (add_le_add h1 ih)
  simpa using key univ

/-- **agreement and a limit on what each report can change give the weighted mean.** `Φ` is a number
that depends on the reports of all, and `ψ i` is the number that there would be if person `i` were
helped alone.

* `D`: the reports that a person can make (implicit)
* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `hw`: `IsLaw w`
* `h`: `∀ (x : I → D) (i : I) (r : D), |Φ (Function.update x i r) - Φ x| ≤ w i * |ψ i r - ψ i (x
  i)|`
* `hu`: `∀ (i : I) (r : D), ∃ y, (∀ (j : I), ψ j (y j) = ψ i r) ∧ Φ y = ψ i r`: all persons can want
  the same as `i` does with the report `r`, and then this happens
* `Φ`: a number for each list of reports (implicit)
* `ψ`: for each person, a number for each report (implicit)
* `w`: the weight of each person (implicit), with `hw`: a law
* `x`: the reports

The result: `Φ` is the weighted mean of the numbers for the persons alone. -/
theorem lottery_of_say {D : Type} [Fintype I] [DecidableEq I] {Φ : (I → D) → ℝ}
    {ψ : I → D → ℝ} {w : I → ℝ} (hw : IsLaw w)
    (h : ∀ x i r, |Φ (Function.update x i r) - Φ x| ≤ w i * |ψ i r - ψ i (x i)|)
    (hu : ∀ i r, ∃ y : I → D, (∀ j, ψ j (y j) = ψ i r) ∧ Φ y = ψ i r) (x : I → D) :
    Φ x = ∑ i, w i * ψ i (x i) := by
  have hne : (univ : Finset I).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    have h1 := hw.2
    rw [h0, sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => ψ i (x i)) hne
  obtain ⟨j, _, hj⟩ := exists_min_image univ (fun i => ψ i (x i)) hne
  obtain ⟨y, hy, hy'⟩ := hu i (x i)
  obtain ⟨z, hz, hz'⟩ := hu j (x j)
  have mean : ∀ c : ℝ, ∑ k, w k * c = c := fun c => by rw [← sum_mul, hw.2, one_mul]
  have h1 := say_sum h x y
  have h2 := say_sum h x z
  have e1 : ∑ k, w k * |ψ k (y k) - ψ k (x k)| = ψ i (x i) - ∑ k, w k * ψ k (x k) := by
    refine (sum_congr rfl fun k _ => ?_).trans
      (sum_sub_distrib _ _ |>.trans (congrArg (· - _) (mean (ψ i (x i)))))
    rw [hy k, abs_of_nonneg (sub_nonneg.2 (hi k (mem_univ k))), mul_sub]
  have e2 : ∑ k, w k * |ψ k (z k) - ψ k (x k)| = ∑ k, w k * ψ k (x k) - ψ j (x j) := by
    refine (sum_congr rfl fun k _ => ?_).trans
      (sum_sub_distrib _ _ |>.trans (congrArg (_ - ·) (mean (ψ j (x j)))))
    rw [hz k, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hj k (mem_univ k))), mul_sub]
  rw [e1, hy'] at h1
  rw [e2, hz'] at h2
  have h3 := (abs_le.1 h1).2
  have h4 := (abs_le.1 h2).1
  linarith

/-- **agreement of all is followed**, for one choice: if each person alone would be helped in the
same way, then the rule does this.

* `I`: the persons (implicit)
* `A`: the actions (implicit)
* `α`: the strength of the help for each person
* `R`: a rule that reads how good each action is for each person

The result is a proposition. -/
def Unanimous (α : I → ℝ) (R : DataRule (I → ℝ) A) : Prop :=
  ∀ l x, IsMenu Set.univ l x →
    (∀ i j, ∀ a ∈ l, actProb (ownRule α i) l x a = actProb (ownRule α j) l x a) →
      ∀ i, ∀ a ∈ l, actProb R l x a = actProb (ownRule α i) l x a

/-- **a report counts for its weight**, for one choice: if one person reports something else, then
the probability of an action changes by at most the weight of the person times the change if the
person were helped alone.

* `I`: the persons (implicit)
* `A`: the actions (implicit)
* `α`: the strength of the help for each person
* `w`: the weight of each person
* `R`: a rule that reads how good each action is for each person

The result is a proposition. -/
def SayCounts (α w : I → ℝ) (R : DataRule (I → ℝ) A) : Prop :=
  ∀ l (x x' : A → I → ℝ) i, IsMenu Set.univ l x → (∀ a j, j ≠ i → x' a j = x a j) →
    ∀ a ∈ l, |actProb R l x' a - actProb R l x a| ≤
      w i * |actProb (ownRule α i) l x' a - actProb (ownRule α i) l x a|

/-- person `j` with the values of person `i` times `α i / α j` is helped as person `i` is.

* `I`: the persons (implicit)
* `A`: the actions (implicit)
* `hα`: `∀ (i : I), α i ≠ 0`
* `α`: the strength of the help for each person (implicit), with `hα`: not zero
* `i`, `j`: two persons
* `hl`: `l.Nodup`
* `l`: the menu (implicit), with `hl`: no action twice
* `h`: `∀ (b : A), x' b j = α i / α j * x b i`
* `x`: how good each action is for each person (implicit)
* `x'`: other values (implicit), with `h`: `j` has the values of `i` times `α i / α j`
* `ha`: `a ∈ l`
* `a`: an action (implicit), with `ha`: on the menu

The result: the probability of the action is the same. -/
theorem own_other {α : I → ℝ} (hα : ∀ i, α i ≠ 0) (i j : I) {l : List A} (hl : l.Nodup)
    {x x' : A → I → ℝ} (h : ∀ b, x' b j = α i / α j * x b i) {a : A} (ha : a ∈ l) :
    actProb (ownRule α j) l x' a = actProb (ownRule α i) l x a := by
  have e : ∀ b, α j * x' b j = α i * x b i := fun b => by
    rw [h b, ← mul_assoc, mul_div_cancel₀ _ (hα j)]
  rw [own_prob α j hl x' ha, own_prob α i hl x ha, e a,
    List.map_congr_left fun b _ => by rw [e b]]

/-- the probability of an action if person `i` is helped alone and has the values `r`.

* `I`: the persons (implicit)
* `A`: the actions (implicit)
* `α`: the strength of the help for each person
* `l`: the menu
* `a`: an action
* `i`: a person
* `r`: how good each action is for this person

The result is a number. -/
noncomputable def ownOf (α : I → ℝ) (l : List A) (a : A) (i : I) (r : A → ℝ) : ℝ :=
  actProb (ownRule α i) l (fun b _ => r b) a

/-- the rule for one person reads only the values of this person.

* `I`: the persons (implicit)
* `A`: the actions (implicit)
* `α`: the strength of the help for each person
* `hl`: `l.Nodup`
* `l`: the menu (implicit), with `hl`: no action twice
* `ha`: `a ∈ l`
* `a`: an action (implicit), with `ha`: on the menu
* `i`: a person
* `x`: how good each action is for each person

The result is the equation. -/
theorem ownOf_eq (α : I → ℝ) {l : List A} (hl : l.Nodup) {a : A} (ha : a ∈ l) (i : I)
    (x : A → I → ℝ) : actProb (ownRule α i) l x a = ownOf α l a i fun b => x b i :=
  own_reads α i hl (fun _ _ => rfl) ha

/-- each person can have values with which they are helped as person `i` is with the values `r`.

* `I`: the persons (implicit)
* `A`: the actions (implicit)
* `hα`: `∀ (i : I), α i ≠ 0`
* `α`: the strength of the help for each person (implicit), with `hα`: not zero
* `i`, `j`: two persons
* `hl`: `l.Nodup`
* `l`: the menu (implicit), with `hl`: no action twice
* `r`: how good each action is for person `i`
* `ha`: `a ∈ l`
* `a`: an action (implicit), with `ha`: on the menu

The result is the equation. -/
theorem ownOf_other {α : I → ℝ} (hα : ∀ i, α i ≠ 0) (i j : I) {l : List A} (hl : l.Nodup)
    (r : A → ℝ) {a : A} (ha : a ∈ l) :
    ownOf α l a j (fun b => α i / α j * r b) = ownOf α l a i r :=
  own_other hα i j hl (fun _ => rfl) ha

/-- a rule with which agreement is followed and a report counts for its weight gives each action the
weighted mean of its probabilities for each person alone.

* `I`: the persons (implicit)
* `A`: the actions (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `hα`: `∀ (i : I), α i ≠ 0`
* `α`: the strength of the help for each person (implicit), with `hα`: not zero
* `hw`: `IsLaw w`
* `w`: the weight of each person (implicit), with `hw`: a law
* `hs`: `SayCounts α w R`
* `hu`: `Unanimous α R`
* `R`: the rule (implicit), with `hs` and `hu`: the two demands
* `hm`: `IsMenu Set.univ l x`
* `l`: the menu (implicit), with `hm`: not empty and without repetitions
* `x`: how good each action is for each person (implicit)
* `ha`: `a ∈ l`
* `a`: an action (implicit), with `ha`: on the menu

The result is the equation. -/
theorem SayCounts.lottery [Fintype I] [DecidableEq I] {α w : I → ℝ} (hα : ∀ i, α i ≠ 0)
    (hw : IsLaw w) {R : DataRule (I → ℝ) A} (hs : SayCounts α w R) (hu : Unanimous α R)
    {l : List A} {x : A → I → ℝ} (hm : IsMenu Set.univ l x) {a : A} (ha : a ∈ l) :
    actProb R l x a = ∑ i, w i * ownOf α l a i fun b => x b i := by
  have hm' : ∀ x' : A → I → ℝ, IsMenu Set.univ l x' := fun x' =>
    ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩
  have h1 : ∀ (r : I → A → ℝ) i s,
      |actProb R l (fun b j => Function.update r i s j b) a - actProb R l (fun b j => r j b) a| ≤
        w i * |ownOf α l a i s - ownOf α l a i (r i)| := by
    intro r i s
    have h := hs l (fun b j => r j b) (fun b j => Function.update r i s j b) i (hm' _)
      (fun b j hj => congrFun (Function.update_of_ne hj _ _) b) a ha
    rw [ownOf_eq α hm.nodup ha i, ownOf_eq α hm.nodup ha i, Function.update_self] at h
    exact h
  have h2 : ∀ i (r : A → ℝ), ∃ y : I → A → ℝ, (∀ j, ownOf α l a j (y j) = ownOf α l a i r) ∧
      actProb R l (fun b j => y j b) a = ownOf α l a i r := by
    intro i r
    refine ⟨fun j b => α i / α j * r b, fun j => ownOf_other hα i j hm.nodup r ha, ?_⟩
    refine (hu l _ (hm' _) (fun j k b hb => ?_) i a ha).trans ?_
    · rw [ownOf_eq α hm.nodup hb j, ownOf_eq α hm.nodup hb k, ownOf_other hα i j hm.nodup r hb,
        ownOf_other hα i k hm.nodup r hb]
    · rw [ownOf_eq α hm.nodup ha i, ownOf_other hα i i hm.nodup r ha]
  exact lottery_of_say (Φ := fun r : I → A → ℝ => actProb R l (fun b j => r j b) a)
    (ψ := ownOf α l a) hw h1 h2 fun i b => x b i

/-- **a lot between the persons, from agreement and a limit on what a report can change.** For one
choice: a rule follows agreement, and a report counts for its weight, exactly if the rule draws one
person with the weights as chances and helps this person.

* `I`: the persons (implicit)
* `A`: the actions (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `hα`: `∀ (i : I), α i ≠ 0`
* `α`: the strength of the help for each person (implicit), with `hα`: not zero
* `hw`: `IsLaw w`
* `w`: the weight of each person (implicit), with `hw`: a law
* `R`: a rule that reads how good each action is for each person

The result is the equivalence. -/
theorem lottery_iff_say [Fintype I] [DecidableEq I] {α w : I → ℝ} (hα : ∀ i, α i ≠ 0)
    (hw : IsLaw w) (R : DataRule (I → ℝ) A) :
    (Unanimous α R ∧ SayCounts α w R) ↔ SameOn Set.univ R (lotteryRule α w) := by
  constructor
  · rintro ⟨hu, hs⟩ l x hm a ha
    rw [hs.lottery hα hw hu hm ha, lottery_prob α w hm.nodup x ha]
    exact sum_congr rfl fun i _ => by rw [ownOf_eq α hm.nodup ha i]
  · intro h
    refine ⟨fun l x hm he i a ha => ?_, fun l x x' i hm hx a ha => ?_⟩
    · rw [h l x hm a ha, lottery_prob α w hm.nodup x ha,
        sum_congr rfl fun j _ => by rw [he j i a ha], ← sum_mul, hw.2, one_mul]
    · have hm' : IsMenu Set.univ l x' := ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩
      rw [h l x hm a ha, h l x' hm' a ha, lottery_prob α w hm.nodup x ha,
        lottery_prob α w hm.nodup x' ha, ← sum_sub_distrib, sum_eq_single i]
      · rw [← mul_sub, abs_mul, abs_of_nonneg (hw.1 i)]
      · intro j _ hj
        rw [own_reads α j hm.nodup (fun b _ => hx b j hj) ha, sub_self]
      · exact fun hi => absurd (mem_univ i) hi

/-- **the drawn guess, from the same two demands.** The robot does not know the type of its
principal and has a belief. If all types would be helped in the same way, then this is done, and
what one type wants counts for its probability: exactly the rule that draws a type from the belief
does both.

* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: it can be decided whether two types are the same
* `hα`: `α ≠ 0`
* `α`: the strength of the help (implicit), with `hα`: not zero
* `R`: for each belief, a rule that reads how good each action is for each type

The result is the equivalence. -/
theorem Wishes.draw_iff_say {Θ : Type} [Fintype Θ] [DecidableEq Θ] {α : ℝ} (hα : α ≠ 0)
    (R : Wishes.BeliefRule Θ A) :
    (∀ b, IsLaw b → Unanimous (fun _ => α) (R b) ∧ SayCounts (fun _ => α) b (R b)) ↔
      ∀ b, IsLaw b → SameOn Set.univ (R b) (Wishes.drawRule α b) :=
  forall_congr' fun _ => imp_congr_right fun hb => lottery_iff_say (fun _ => hα) hb _

namespace Course

/-- **agreement of all is followed**, over a whole play: if the robot would bring about the same for
each person alone, then it does this.

* `I`: the persons (implicit)
* `Ω`: the ends of the play (implicit)
* `α`: the strength of the help for each person
* `P`: a way to help several persons

The result is a proposition. -/
def UnanimousOnPlay (α : I → ℝ) (P : Helps I Ω) : Prop :=
  ∀ (x : I → Ω → ℝ) (T : Course Ω), T.Ok →
    (∀ i j u, alone (α i) (x i) T u = alone (α j) (x j) T u) →
      ∀ i u, P x T u = alone (α i) (x i) T u

/-- **a report counts for its weight**, over a whole play: if one person reports something else,
then the probability of an event at the end changes by at most the weight of the person times the
change if the person were helped alone.

* `I`: the persons (implicit)
* `Ω`: the ends of the play (implicit)
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `α`: the strength of the help for each person
* `w`: the weight of each person
* `P`: a way to help several persons

The result is a proposition. -/
def SayCountsOnPlay [DecidableEq I] (α w : I → ℝ) (P : Helps I Ω) : Prop :=
  ∀ (x : I → Ω → ℝ) (T : Course Ω), T.Ok → ∀ (i : I) (y : Ω → ℝ) (E : Set Ω),
    |P (Function.update x i y) T (event E) - P x T (event E)| ≤
      w i * |alone (α i) y T (event E) - alone (α i) (x i) T (event E)|

/-- **one lot before the play, from agreement and a limit on what a report can change.** A way to
help several persons gives probabilities, follows agreement, and lets each report count for its
weight exactly if it draws one person before the play, with the weights as chances, and helps this
person in the whole play.

* `I`: the persons (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Ω]`: finitely many ends
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `hα`: `∀ (i : I), α i ≠ 0`
* `α`: the strength of the help for each person (implicit), with `hα`: not zero
* `hw`: `IsLaw w`
* `w`: the weight of each person (implicit), with `hw`: a law
* `P`: a way to help several persons

The result is the equivalence. -/
theorem lotOnce_iff_say [Fintype Ω] [Fintype I] [DecidableEq I] {α w : I → ℝ}
    (hα : ∀ i, α i ≠ 0) (hw : IsLaw w) (P : Helps I Ω) :
    (GivesLaws P ∧ UnanimousOnPlay α P ∧ SayCountsOnPlay α w P) ↔
      ∀ x T, T.Ok → ∀ u, P x T u = lotOnce α w x T u := by
  classical
  constructor
  · rintro ⟨hP, hu, hs⟩ x T hT u
    have ev : ∀ E : Set Ω, P x T (event E) = lotOnce α w x T (event E) := fun E =>
      lottery_of_say (Φ := fun x => P x T (event E))
        (ψ := fun i y => alone (α i) y T (event E)) hw (fun x i y => hs x T hT i y E)
        (fun i y => by
          have e : ∀ j u, alone (α j) (fun ω => α i / α j * y ω) T u = alone (α i) y T u :=
            fun j u => by rw [alone_scale, mul_div_cancel₀ _ (hα j)]
          exact ⟨fun j ω => α i / α j * y ω, fun j => e j _,
            (hu _ T hT (fun j k u => (e j u).trans (e k u).symm) i _).trans (e i _)⟩) x
    obtain ⟨μ, _, h1⟩ := hP x T hT
    obtain ⟨ν, _, h2⟩ := lotOnce_laws (Ω := Ω) α hw x T hT
    have single : ∀ (κ : Ω → ℝ) o, ∑ ω, κ ω * event {o} ω = κ o := fun κ o => by
      rw [sum_eq_single o (fun ω _ hω => by simp [event, hω]) fun h => absurd (mem_univ o) h]
      simp [event]
    rw [h1, h2]
    refine sum_congr rfl fun o _ => ?_
    have h3 := ev {o}
    rw [h1, h2, single, single] at h3
    rw [h3]
  · intro h
    refine ⟨fun x T hT => ?_, fun x T hT he i u => ?_, fun x T hT i y E => ?_⟩
    · obtain ⟨μ, hμ, h1⟩ := lotOnce_laws (Ω := Ω) α hw x T hT
      exact ⟨μ, hμ, fun u => (h x T hT u).trans (h1 u)⟩
    · rw [h x T hT, lotOnce, sum_congr rfl fun j _ => by rw [he j i u], ← sum_mul, hw.2, one_mul]
    · rw [h _ T hT, h _ T hT, lotOnce, lotOnce, ← sum_sub_distrib, sum_eq_single i]
      · rw [Function.update_self, ← mul_sub, abs_mul, abs_of_nonneg (hw.1 i)]
      · intro j _ hj
        rw [Function.update_of_ne hj, sub_self]
      · exact fun hi => absurd (mem_univ i) hi

end Course

end SafeAgents.Constrained

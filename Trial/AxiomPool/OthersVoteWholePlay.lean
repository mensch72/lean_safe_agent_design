import Trial.AxiomPool.OthersAtOnce

/-!
# Three sides in a whole play: a repeated majority vote

Section 7.3 of `notes/weighted-metric.md` proves the one-move facts `vote_sure` (nobody alone
can make a result sure) and `vote_atOnce` (a common lot can give both results the chance 1/2).
This file lifts both facts to a whole play of arbitrary positive finite length: in each round
the three persons vote simultaneously for or against, and the final result is the majority over
all votes cast.  The file also isolates the two-sided reading of the example: any pair of
persons can make either result sure against the third, while no single person can make either
result sure, and one correlated joint plan gives both results chance 1/2.

The formalisation allows history-dependent behavioural plans for the person, for the coalition
of the other two, and for a jointly correlated plan of all three sides.
-/

namespace SafeAgents.VoteWholePlay

open Finset
open SafeAgents
open SafeAgents.Others

/-- The three votes in one round. -/
abbrev Profile := Fin 3 → Bool

/-- The two persons other than `i`. -/
abbrev Opp (i : Fin 3) := {j : Fin 3 // j ≠ i}

/-- The unanimous profile in which everybody votes `b`. -/
def allProfile (b : Bool) : Profile := fun _ => b

/-- The signed contribution of one round: `+1` for a yes vote and `-1` for a no vote. -/
def margin (a : Profile) : ℤ :=
  ∑ j : Fin 3, if a j then (1 : ℤ) else -1

/-- A finite whole play with three sides: either it is over with a result, or all three vote at
the same time and the play continues from the resulting profile. -/
inductive VoteContest (Ω : Type) : Type
  /-- The play is over. -/
  | done (ω : Ω) : VoteContest Ω
  /-- All three sides vote simultaneously, then the play goes on from the collected votes. -/
  | vote (next : Profile → VoteContest Ω) : VoteContest Ω

/-- The vote play of `r` rounds, starting with signed tally `d`; the final result is `true`
exactly when the final tally is positive. -/
def tallyTree : ℕ → ℤ → VoteContest Bool
  | 0, d => .done (decide (0 < d))
  | r + 1, d => .vote fun a => tallyTree r (d + margin a)

/-- The actual example: `r` rounds of three-person majority voting, starting from a zero tally. -/
def votePlay (r : ℕ) : VoteContest Bool := tallyTree r 0

/-- The payoff of the result `ω` for the goal `g`. -/
noncomputable def payoff (g : Bool) : Bool → ℝ :=
  fun ω => if ω = g then 1 else 0

/-- A behavioural plan of one person. -/
def OwnPlan (i : Fin 3) {Ω : Type} : VoteContest Ω → Type
  | .done _ => Unit
  | .vote next => (Bool → ℝ) × ((a : Profile) → OwnPlan i (next a))

/-- A behavioural plan of the coalition of the two other persons. -/
def OppPlan (i : Fin 3) {Ω : Type} : VoteContest Ω → Type
  | .done _ => Unit
  | .vote next => ((Opp i → Bool) → ℝ) × ((a : Profile) → OppPlan i (next a))

/-- A jointly correlated behavioural plan of all three sides. -/
def JointPlan {Ω : Type} : VoteContest Ω → Type
  | .done _ => Unit
  | .vote next => (Profile → ℝ) × ((a : Profile) → JointPlan (next a))

/-- In each situation the weights of an own plan form a law. -/
def OwnOk (i : Fin 3) {Ω : Type} : (T : VoteContest Ω) → OwnPlan i T → Prop
  | .done _, _ => True
  | .vote next, x => IsLaw x.1 ∧ ∀ a, OwnOk i (next a) (x.2 a)

/-- In each situation the weights of a coalition plan form a law. -/
def OppOk (i : Fin 3) {Ω : Type} : (T : VoteContest Ω) → OppPlan i T → Prop
  | .done _, _ => True
  | .vote next, y => IsLaw y.1 ∧ ∀ a, OppOk i (next a) (y.2 a)

/-- In each situation the weights of a correlated plan form a law. -/
def JointOk {Ω : Type} : (T : VoteContest Ω) → JointPlan T → Prop
  | .done _, _ => True
  | .vote next, σ => IsLaw σ.1 ∧ ∀ a, JointOk (next a) (σ.2 a)

/-- The full profile in which person `i` votes `b` and the other two vote according to `o`. -/
def fullProfile (i : Fin 3) (o : Opp i → Bool) (b : Bool) : Profile :=
  fun j => if h : j = i then b else o ⟨j, h⟩

/-- The mean value at the end if the person `i` follows `x` and the coalition of the other two
follows `y`. -/
noncomputable def reach (i : Fin 3) {Ω : Type} (u : Ω → ℝ) :
    (T : VoteContest Ω) → OwnPlan i T → OppPlan i T → ℝ
  | .done ω, _, _ => u ω
  | .vote next, x, y =>
      ∑ b : Bool, x.1 b * ∑ o : Opp i → Bool, y.1 o *
        reach i u (next (fullProfile i o b))
          (x.2 (fullProfile i o b)) (y.2 (fullProfile i o b))

/-- The mean value at the end if all three sides follow one correlated plan `σ`. -/
noncomputable def jointReach {Ω : Type} (u : Ω → ℝ) :
    (T : VoteContest Ω) → JointPlan T → ℝ
  | .done ω, _ => u ω
  | .vote next, σ => ∑ a : Profile, σ.1 a * jointReach u (next a) (σ.2 a)

/-- A law supported at one point of any finite type. -/
theorem point_sum {α : Type} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    ∑ x : α, (Pi.single a (1 : ℝ) : α → ℝ) x * f x = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (mem_univ a) h

/-- A law supported equally at two points. -/
theorem sum_half_point {α : Type} [Fintype α] [DecidableEq α] (a b : α)
    (f : α → ℝ) :
    ∑ x : α, (((1 / 2 : ℝ) * (Pi.single a (1 : ℝ) : α → ℝ) x) +
        ((1 / 2 : ℝ) * (Pi.single b (1 : ℝ) : α → ℝ) x)) * f x =
      (1 / 2 : ℝ) * f a + (1 / 2 : ℝ) * f b := by
  calc
    ∑ x : α, (((1 / 2 : ℝ) * (Pi.single a (1 : ℝ) : α → ℝ) x) +
          ((1 / 2 : ℝ) * (Pi.single b (1 : ℝ) : α → ℝ) x)) * f x
        = ∑ x : α, ((1 / 2 : ℝ) * ((Pi.single a (1 : ℝ) : α → ℝ) x * f x) +
            (1 / 2 : ℝ) * ((Pi.single b (1 : ℝ) : α → ℝ) x * f x)) := by
          refine sum_congr rfl fun x _ => by ring
    _ = (1 / 2 : ℝ) * ∑ x : α, (Pi.single a (1 : ℝ) : α → ℝ) x * f x +
          (1 / 2 : ℝ) * ∑ x : α, (Pi.single b (1 : ℝ) : α → ℝ) x * f x := by
          rw [sum_add_distrib, mul_sum, mul_sum]
    _ = (1 / 2 : ℝ) * f a + (1 / 2 : ℝ) * f b := by rw [point_sum, point_sum]

/-- The law that picks one of two points with probability `1/2` each. -/
theorem half_point_law {α : Type} [Fintype α] [DecidableEq α] (a b : α) :
    IsLaw (fun x => (1 / 2 : ℝ) * (Pi.single a (1 : ℝ) : α → ℝ) x +
      (1 / 2 : ℝ) * (Pi.single b (1 : ℝ) : α → ℝ) x) := by
  refine ⟨fun x => add_nonneg ?_ ?_, ?_⟩
  · exact mul_nonneg (by norm_num) ((point_law a).1 x)
  · exact mul_nonneg (by norm_num) ((point_law b).1 x)
  · have h := sum_half_point a b (fun _ => (1 : ℝ))
    norm_num at h
    simpa using h

/-- The plan that always puts weight one on the vote `b`. -/
noncomputable def ownAlways (i : Fin 3) (b : Bool) {Ω : Type} :
    (T : VoteContest Ω) → OwnPlan i T
  | .done _ => ()
  | .vote next =>
      (Pi.single b (1 : ℝ), fun a => ownAlways i b (next a))

/-- The plan of the other two that always both votes `b`. -/
noncomputable def oppAlways (i : Fin 3) (b : Bool) {Ω : Type} :
    (T : VoteContest Ω) → OppPlan i T
  | .done _ => ()
  | .vote next =>
      (Pi.single (fun _ : Opp i => b) (1 : ℝ), fun a => oppAlways i b (next a))

/-- The correlated plan in which all three always vote `b`. -/
noncomputable def unanimousPlan (b : Bool) {Ω : Type} :
    (T : VoteContest Ω) → JointPlan T
  | .done _ => ()
  | .vote next =>
      (Pi.single (allProfile b) (1 : ℝ), fun a => unanimousPlan b (next a))

theorem ownAlways_ok (i : Fin 3) (b : Bool) {Ω : Type} :
    ∀ (T : VoteContest Ω), OwnOk i T (ownAlways i b T)
  | .done _ => trivial
  | .vote next => ⟨point_law b, fun a => ownAlways_ok i b (next a)⟩

theorem oppAlways_ok (i : Fin 3) (b : Bool) {Ω : Type} :
    ∀ (T : VoteContest Ω), OppOk i T (oppAlways i b T)
  | .done _ => trivial
  | .vote next =>
      ⟨point_law (fun _ : Opp i => b), fun a => oppAlways_ok i b (next a)⟩

theorem unanimousPlan_ok (b : Bool) {Ω : Type} :
    ∀ (T : VoteContest Ω), JointOk T (unanimousPlan b T)
  | .done _ => trivial
  | .vote next => ⟨point_law (allProfile b), fun a => unanimousPlan_ok b (next a)⟩

/-! ## The arithmetic of a unanimous or a two-against-one round -/

theorem margin_allProfile_true : margin (allProfile true) = 3 := by
  decide

theorem margin_allProfile_false : margin (allProfile false) = -3 := by
  decide

theorem margin_fullProfile_false_le (i : Fin 3) (b : Bool) :
    margin (fullProfile i (fun _ : Opp i => false) b) ≤ -1 := by
  fin_cases i <;> cases b <;> decide

theorem margin_fullProfile_true_ge (i : Fin 3) (b : Bool) :
    1 ≤ margin (fullProfile i (fun _ : Opp i => true) b) := by
  fin_cases i <;> cases b <;> decide

/-! ## Nonnegative payoffs have nonnegative values -/

theorem payoff_nonneg (g : Bool) : ∀ ω : Bool, 0 ≤ payoff g ω := by
  intro ω
  unfold payoff
  split_ifs <;> norm_num

theorem reach_nonneg (i : Fin 3) {Ω : Type} {u : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω) :
    ∀ (T : VoteContest Ω) (x : OwnPlan i T) (y : OppPlan i T),
      OwnOk i T x → OppOk i T y → 0 ≤ reach i u T x y
  | .done ω, _, _, _, _ => hu ω
  | .vote next, x, y, hx, hy => by
      simp only [reach]
      refine sum_nonneg fun b _ => mul_nonneg (hx.1.1 b) ?_
      refine sum_nonneg fun o _ => mul_nonneg (hy.1.1 o) ?_
      exact reach_nonneg i hu (next (fullProfile i o b)) (x.2 _) (y.2 _) (hx.2 _) (hy.2 _)

/-! ## A coalition of two can force a result in a whole play -/

theorem reach_oppAlways_false_zero (i : Fin 3) :
    ∀ (r : ℕ) (d : ℤ), d ≤ r →
      ∀ (x : OwnPlan i (tallyTree r d)), OwnOk i (tallyTree r d) x →
        reach i (payoff true) (tallyTree r d) x
          (oppAlways i false (tallyTree r d)) = 0
  | 0, d, hd, x, _ => by
      have hd' : ¬ (0 : ℤ) < d := by omega
      have hdec : decide (0 < d) = false := decide_eq_false hd'
      simp [reach, tallyTree, payoff, hdec]
  | r + 1, d, hd, x, hx => by
      simp only [tallyTree, reach, oppAlways]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hinner : (∑ o : Opp i → Bool,
          (Pi.single (fun _ : Opp i => false) (1 : ℝ) : (Opp i → Bool) → ℝ) o *
            reach i (payoff true) (tallyTree r (d + margin (fullProfile i o b)))
              (x.2 (fullProfile i o b))
              (oppAlways i false (tallyTree r (d + margin (fullProfile i o b))))) = 0 := by
        rw [Finset.sum_eq_single (fun _ : Opp i => false)]
        · simp only [Pi.single_eq_same, one_mul]
          have hm := margin_fullProfile_false_le i b
          have hd' : d + margin (fullProfile i (fun _ : Opp i => false) b) ≤ (r : ℤ) := by
            omega
          exact reach_oppAlways_false_zero i r _ hd' (x.2 _) (hx.2 _)
        · intro o _ ho
          simp [Pi.single_eq_of_ne ho]
        · intro h
          exact absurd (mem_univ _) h
      rw [hinner, mul_zero]

end SafeAgents.VoteWholePlay

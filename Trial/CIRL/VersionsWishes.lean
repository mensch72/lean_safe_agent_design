import SafeAgents.CIRL.Utility
import SafeAgents.Mind.BeliefExact
import SafeAgents.Mind.BeliefFactor
import SafeAgents.Mind.BeliefOcc
import SafeAgents.Models.Discount

/-!
# Wishes that change during the play

In an assistance game the label says what the principal wants.  Here the label is a part of the
state that moves may change, also moves of the robot (`labelOf`, any function of the state; its
value is `labelValue`, by the wish that holds at each moment).

* A filter that predicts with the moves of the label is right about the present label
  (`present_label_exact`), and the mean of any value over all visits with one content of the memory
  is the mean under this belief (`mean_over_visits`).
* So values can be computed step by step from beliefs about the present state and label, without
  ever knowing the label (`labelValue_belief_step`).  As for a fixed label, discount times factor
  has to show in what is perceived; otherwise the step has to carry it along
  (`labelValue_mixed_step`).
* Example (`Talked`): the robot can try to bring something rare, which works with chance 1/2, or
  talk the principal into something common, which works with chance 3/4.  Judged by the wish at the
  end the talk has the greater value, 3/4 against 1/2; judged by the wish at the start it has the
  smaller one, 0 against 1/2 (`Talked.talk_gains`, `Talked.talk_loses`).
-/

namespace SafeAgents.CIRL

open EventGameForm Mind

variable {S : GameSig} {X K D Γ Ω Mem : Type}

/-- A right belief is the measure that it explains, up to the mass.

* `X`, `K`: the states and the scalars
* `[CommSemiring K]`: the arithmetic of the scalars
* `b`: the belief
* `j`: the measure of which it is a posterior
* `h`: the hypothesis that it is one

The result is `j = mass j • b`. -/
theorem eq_mass_smul_of_isPosteriorOf [CommSemiring K] {b j : Meas K X} (h : IsPosteriorOf b j) :
    j = Meas.mass j • b := by
  ext x
  rw [Finsupp.smul_apply, smul_eq_mul, mul_comm, h x]

/-- Means under the measure are the mass times means under the right belief.

* `X`, `K`: the states and the scalars
* `[CommSemiring K]`: the arithmetic of the scalars
* `b`: the belief
* `j`: the measure of which it is a posterior
* `h`: the hypothesis that it is one
* `f`: the function whose mean is taken

The result is the equation between the two means. -/
theorem expect_of_isPosteriorOf [CommSemiring K] {b j : Meas K X} (h : IsPosteriorOf b j)
    (f : X → K) : Meas.expect j f = Meas.mass j * Meas.expect b f := by
  conv_lhs => rw [eq_mass_smul_of_isPosteriorOf h]
  rw [Meas.expect_smul, smul_eq_mul]

/-- What is right about the state is right about each part of the state.

* `X`, `K`, `Γ`: the states, the scalars and the labels
* `[CommSemiring K]`: the arithmetic of the scalars
* `b`: the belief about the state
* `j`: the measure of which it is a posterior
* `h`: the hypothesis that it is one
* `f`: the part of the state

The result is that the image of the belief is a posterior of the image of the measure. -/
theorem isPosteriorOf_map [CommSemiring K] {b j : Meas K X} (h : IsPosteriorOf b j) (f : X → Γ) :
    IsPosteriorOf (Meas.map f b) (Meas.map f j) := by
  intro y
  have h1 : Meas.map f j = Meas.mass j • Meas.map f b := by
    conv_lhs => rw [eq_mass_smul_of_isPosteriorOf h]
    exact Finsupp.mapDomain_smul _ _
  rw [Meas.mass_map, mul_comm]
  conv_rhs => rw [h1]
  rw [Finsupp.smul_apply, smul_eq_mul]

section Filtered

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] [DecidableEq Ω]
  [DecidableEq Mem] (F : Mind.Filter Ω Mem K X) (G : EventGameForm S X K D)
  (σ : StatePolicy S X K) (see : Sensor S X Ω) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
  (hF : F.IsBayes G σ see) (x₀ : X) (μ₀ : Mem)
  (h₀ : IsPosteriorOf (F.bel μ₀).toFinsupp (Meas.pure x₀))
include hG hσ hF h₀

/-- **The belief about the present wish is right** if the filter predicts with the moves of the
wish.

* `S`, `X`, `K`, `D`, `Γ`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting
  times, the labels, the perceptions and the contents of the memory
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[WaitWF D]`: which laws of waiting times are admissible
* `[DecidableEq Ω]`: equality of the perceptions can be decided
* `[DecidableEq Mem]`: equality of the contents of the memory can be decided
* `F`: the filter: a belief about the state for each content of the memory, and the update
* `G`: the model, whose moves may change the label
* `σ`: the policy of all players
* `see`: what is perceived of each move
* `hG`, `hσ`: the hypotheses that the model is well-formed and the policy is one
* `hF`: the hypothesis that the filter updates by Bayes' rule
* `x₀`, `μ₀`: the first state and the first content of the memory
* `h₀`: the hypothesis that the first belief is right
* `labelOf`: the present wish, a part of the state

The result is that over the play the image of the belief is right about the present wish. -/
theorem present_label_exact (labelOf : X → Γ) :
    IsBeliefAt (withMind G see F.upd) (fun e z => σ e z.1) (x₀, μ₀) Prod.snd
      (fun z => labelOf z.1) fun μ => (F.bel μ).map labelOf := by
  intro μ
  have h := isPosteriorOf_map (F.exact G σ see hG hσ hF x₀ μ₀ h₀ μ) labelOf
  rw [Meas.map_map] at h
  rw [FinDist.toFinsupp_map]
  exact h

/-- **Values from the belief are right**: the mean over all visits with one content of the memory is
the chance of these visits times the mean under the belief.

* `S`, `X`, `K`, `D`, `Γ`, `Ω`, `Mem`: the signature, the states, the scalars, the laws of waiting
  times, the labels, the perceptions and the contents of the memory
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[WaitWF D]`: which laws of waiting times are admissible
* `[DecidableEq Ω]`: equality of the perceptions can be decided
* `[DecidableEq Mem]`: equality of the contents of the memory can be decided
* `F`: the filter: a belief about the state for each content of the memory, and the update
* `G`: the model, whose moves may change the label
* `σ`: the policy of all players
* `see`: what is perceived of each move
* `hG`, `hσ`: the hypotheses that the model is well-formed and the policy is one
* `hF`: the hypothesis that the filter updates by Bayes' rule
* `x₀`, `μ₀`: the first state and the first content of the memory
* `h₀`: the hypothesis that the first belief is right
* `𝒰`: what each label stands for
* `labelOf`: the present wish, a part of the state
* `μ`: the content of the memory

The result is the equation between the two means of the value by the present wish. -/
theorem mean_over_visits (𝒰 : UtilFamily S X K D Γ) (labelOf : X → Γ) (μ : Mem) :
    Meas.expect (fibre Prod.snd (occ (withMind G see F.upd) (fun e z => σ e z.1) (x₀, μ₀)) μ)
        (fun z => labelValue G 𝒰 labelOf σ z.1)
      = Meas.mass (fibre Prod.snd (occ (withMind G see F.upd) (fun e z => σ e z.1) (x₀, μ₀)) μ)
        * (F.bel μ).expect (labelValue G 𝒰 labelOf σ) := by
  have h := expect_of_isPosteriorOf (F.exact G σ see hG hσ hF x₀ μ₀ h₀ μ)
    (labelValue G 𝒰 labelOf σ)
  rwa [Meas.expect_map, Meas.mass_map, FinDist.expect_toFinsupp] at h

end Filtered

section Step

variable [CommSemiring K] (G : EventGameForm S X K D) (𝒰 : UtilFamily S X K D Γ) (labelOf : X → Γ)
  (σ : StatePolicy S X K)

/-- What a state yields at once, by the present wish: the value of the end, or the mean of what the
next move brings, discounted.

* `S`, `X`, `K`, `D`, `Γ`: the signature, the states, the scalars, the laws of waiting times and the
  labels
* `[CommSemiring K]`: the arithmetic of the scalars
* `G`: the model
* `𝒰`: what each label stands for
* `labelOf`: the present wish, a part of the state
* `σ`: the policy of all players
* `x`: the state

The result is a number. -/
def presentGain (x : X) : K :=
  (if G.isTerminal x then (𝒰.meaning (labelOf x)).final x else 0)
    + (G.moveLaw σ x).expect fun m =>
        (𝒰.meaning (labelOf m.src)).disc (G.hold m) * (𝒰.meaning (labelOf m.src)).reward m

/-- Discount times factor of a move, by the wish that holds before it.

* `S`, `X`, `K`, `D`, `Γ`: the signature, the states, the scalars, the laws of waiting times and the
  labels
* `[CommSemiring K]`: the arithmetic of the scalars
* `G`: the model
* `𝒰`: what each label stands for
* `labelOf`: the present wish, a part of the state
* `m`: the move

The result is a number. -/
def presentFactor (m : Move S X) : K :=
  (𝒰.meaning (labelOf m.src)).disc (G.hold m) * (𝒰.meaning (labelOf m.src)).factor m

/-- The value by the present wish, one move ahead.

* `S`, `X`, `K`, `D`, `Γ`: the signature, the states, the scalars, the laws of waiting times and the
  labels
* `[CommSemiring K]`: the arithmetic of the scalars
* `G`: the model
* `𝒰`: what each label stands for
* `labelOf`: the present wish, a part of the state
* `σ`: the policy of all players
* `hG`, `hσ`: the hypotheses that the rank falls and that the policy stays on the menus
* `x`: the state

The result is what the state yields at once plus the weighted mean of the later value. -/
theorem labelValue_eq (hG : G.RankLaw) (hσ : σ.OnMenu G) (x : X) :
    labelValue G 𝒰 labelOf σ x = presentGain G 𝒰 labelOf σ x
      + (G.moveLaw σ x).expect fun m =>
          presentFactor G 𝒰 labelOf m * labelValue G 𝒰 labelOf σ m.dst := by
  rw [labelValue, linValue_eq G hG _ σ hσ, moveLawAt, FinDist.expect_reweight, presentGain,
    add_assoc, ← FinDist.expect_add_fun]
  congr 2
  funext m
  simp only [presentFactor, smul_eq_mul, mul_add, mul_assoc]

variable [Fintype Ω] [DecidableEq Ω]

/-- **Values step by step from beliefs, in general**: the later parts are taken under beliefs that
carry discount times factor along.

* `S`, `X`, `K`, `D`, `Γ`, `Ω`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the perceptions
* `[CommSemiring K]`: the arithmetic of the scalars
* `[Fintype Ω]`: the perceptions are finitely many
* `[DecidableEq Ω]`: equality of the perceptions can be decided
* `G`: the model
* `𝒰`: what each label stands for
* `labelOf`: the present wish, a part of the state
* `σ`: the policy of all players
* `see`: what is perceived of each move, out of finitely many perceptions
* `hG`, `hσ`: the hypotheses that the rank falls and that the policy stays on the menus
* `b`: the belief about the state and, in it, the present wish

The result is that the mean value is the mean gain at once plus, summed over what may be perceived,
the mean of the later value under the weighted moves that fit the perception. -/
theorem labelValue_mixed_step (see : Sensor S X Ω) (hG : G.RankLaw) (hσ : σ.OnMenu G)
    (b : FinDist K X) :
    b.expect (labelValue G 𝒰 labelOf σ) = b.expect (presentGain G 𝒰 labelOf σ)
      + ∑ ω, ((b.bind (G.moveLaw σ)).filter fun m => decide (see.ofMove m = ω)).expect fun m =>
          presentFactor G 𝒰 labelOf m * labelValue G 𝒰 labelOf σ m.dst := by
  have h1 : b.expect (labelValue G 𝒰 labelOf σ) = b.expect fun x => presentGain G 𝒰 labelOf σ x
      + (G.moveLaw σ x).expect fun m =>
          presentFactor G 𝒰 labelOf m * labelValue G 𝒰 labelOf σ m.dst :=
    congrArg _ (funext fun x => labelValue_eq G 𝒰 labelOf σ hG hσ x)
  rw [h1, FinDist.expect_add_fun, ← FinDist.expect_bind]
  congr 1
  simp only [FD.expect_filter, decide_eq_true_eq]
  rw [← Mind.FD.expect_finset_sum]
  exact congrArg _ (funext fun m => by simp)

/-- **Values step by step from the plain belief about the present wish**: where discount times
factor shows in the perception, the next belief is the one that Bayes' rule gives.

* `S`, `X`, `K`, `D`, `Γ`, `Ω`: the signature, the states, the scalars, the laws of waiting times,
  the labels and the perceptions
* `[CommSemiring K]`: the arithmetic of the scalars
* `[Fintype Ω]`: the perceptions are finitely many
* `[DecidableEq Ω]`: equality of the perceptions can be decided
* `G`: the model
* `𝒰`: what each label stands for
* `labelOf`: the present wish, a part of the state
* `σ`: the policy of all players
* `see`: what is perceived of each move, out of finitely many perceptions
* `hG`, `hσ`: the hypotheses that the rank falls and that the policy stays on the menus
* `g`: discount times factor, as told by the perception
* `hg`: the hypothesis that it is told rightly for all moves
* `b`: the belief about the state and, in it, the present wish

The result is that the mean value is the mean gain at once plus, summed over what may be perceived,
the factor times the mean of the later value under the updated belief (not yet divided by its mass,
which is the chance of the perception). -/
theorem labelValue_belief_step (see : Sensor S X Ω) (hG : G.RankLaw) (hσ : σ.OnMenu G) (g : Ω → K)
    (hg : ∀ m, presentFactor G 𝒰 labelOf m = g (see.ofMove m)) (b : FinDist K X) :
    b.expect (labelValue G 𝒰 labelOf σ) = b.expect (presentGain G 𝒰 labelOf σ)
      + ∑ ω, g ω * (bayesStep G σ see b ω).expect (labelValue G 𝒰 labelOf σ) := by
  rw [labelValue_mixed_step G 𝒰 labelOf σ see hG hσ b]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [bayesStep, FinDist.expect_map, ← smul_eq_mul, ← FD.expect_smul_fun]
  refine FinDist.expect_congr _ _ _ fun p hp _ => ?_
  have hω : see.ofMove p.1 = ω := by
    have := (List.mem_filter.1 hp).2
    simpa using this
  rw [hg, hω, smul_eq_mul]

end Step

/-! ## Talking somebody into something else -/

namespace Talked

/-- Two things that may be wanted. -/
inductive Item | rare | common
  deriving DecidableEq

/-- The states: the start, and the ends with what was got (if anything) and the wish at the end.
The wish at the start is always the rare thing. -/
inductive St
  /-- the start -/
  | start
  /-- An end.

  * `got`, `wish`: what was got, if anything, and the wish at the end -/
  | done (got : Option Item) (wish : Item)
  deriving DecidableEq

/-- One player, the robot, moves once: it tries to get the rare thing (`false`) or talks the
principal into the common one (`true`). -/
def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Bool
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [true, false]

/-- The model.  The rare thing is got with chance 1/2, and the wish stays.  If the robot talks, it
brings the common thing, and the talk changes the wish with chance 3/4. -/
def game : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .start => ⟨[(((), .start), 1)]⟩
    | .done _ _ => ⟨[]⟩
  land := fun _ _ a => match (a : Bool) with
    | true => ⟨[(.done (some .common) .common, 3 / 4), (.done (some .common) .rare, 1 / 4)]⟩
    | false => ⟨[(.done (some .rare) .rare, 1 / 2), (.done none .rare, 1 / 2)]⟩
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun
    | .start => 1
    | .done _ _ => 0

/-- What a wish stands for: 1 if the wished thing was got, nothing else, and no discount. -/
def wishes : UtilFamily sig St ℚ (WaitLaw ℚ) Item :=
  .ofMeanings (fun _ => True) fun θ =>
    { reward := fun _ => 0
      factor := fun _ => 1
      final := fun | .start => 0 | .done got _ => if got = some θ then 1 else 0
      disc := fun _ => 1 }

/-- The wish that holds now.

The argument is the state; the result is the wish in it, at the start the rare thing. -/
def now : St → Item
  | .start => .rare
  | .done _ θ => θ

/-- The policy that takes one action.

* `a`: the action: `true` is to talk

The result is the policy that takes it always. -/
def always (a : Bool) : StatePolicy sig St ℚ := fun _ _ => FinDist.pure a

/-- The policy stays on the menu.

* `a`: the action

The result is this fact. -/
theorem always_onMenu (a : Bool) : (always a).OnMenu game := fun _ _ b h => by
  rw [FinDist.Charges.of_pure h]
  cases a
  exacts [.tail _ (.head _), .head _]

/-- The rank falls with each move. -/
theorem game_rankLaw : game.RankLaw := by
  rintro ⟨x, e, y, a, x'⟩ ⟨h1, -, h2⟩
  cases x with
  | done _ _ => obtain ⟨w, hw, -⟩ := h1; exact absurd hw List.not_mem_nil
  | start =>
    cases x' with
    | done _ _ => exact Nat.zero_lt_one
    | start =>
      obtain ⟨w, hw, -⟩ := h2
      change Bool at a
      cases a <;> simp [game] at hw

/-- The model is well-formed. -/
theorem game_wf : game.WF where
  pre_nonneg x := by cases x <;> simp [game, FinDist.NonNeg]
  pre_mass x := by cases x <;> simp [game, EventGameForm.isTerminal, FinDist.mass]
  menu_ok x p _ := by simp [EventGameForm.menuAt, sig]
  chance_forced x p _ h := by simp [sig] at h
  land_prob x p _ a _ := by
    change Bool at a
    cases a <;> norm_num [game, FinDist.IsProb, FinDist.NonNeg, FinDist.mass]
  rank_lt := game_rankLaw
  hold_wf _ _ := WaitLaw.none_wf

/-- The mean over the moves from the start.

* `f`: the function of the move
* `a`: the action

The result is the mean written out. -/
theorem expect_start (f : Move sig St → ℚ) (a : Bool) :
    (game.moveLaw (always a) .start).expect f = if a
      then 3 / 4 * f ⟨.start, (), .start, true, .done (some .common) .common⟩
        + 1 / 4 * f ⟨.start, (), .start, true, .done (some .common) .rare⟩
      else 1 / 2 * f ⟨.start, (), .start, false, .done (some .rare) .rare⟩
        + 1 / 2 * f ⟨.start, (), .start, false, .done none .rare⟩ := by
  cases a <;>
    simp [game, EventGameForm.moveLaw, FinDist.bind, FinDist.map, FinDist.pure, FinDist.expect,
      always]

/-- The value of one action, judged by a wish that may depend on the state.

* `labelOf`: the wish by which the state is judged
* `a`: the action

The result is the value written out. -/
theorem value_eq (labelOf : St → Item) (a : Bool) :
    labelValue game wishes labelOf (always a) .start = if a
      then 3 / 4 * (if labelOf (.done (some .common) .common) = .common then 1 else 0)
        + 1 / 4 * (if labelOf (.done (some .common) .rare) = .common then 1 else 0)
      else 1 / 2 * (if labelOf (.done (some .rare) .rare) = .rare then 1 else 0) := by
  have hd : ∀ got θ, labelValue game wishes labelOf (always a) (.done got θ)
      = if got = some (labelOf (.done got θ)) then 1 else 0 := fun got θ => by
    rw [labelValue_eq game wishes labelOf (always a) game_rankLaw (always_onMenu a)]
    simp [presentGain, game, EventGameForm.isTerminal, EventGameForm.moveLaw, FinDist.bind,
      FinDist.expect, wishes, UtilFamily.ofMeanings]
  rw [labelValue_eq game wishes labelOf (always a) game_rankLaw (always_onMenu a), presentGain,
    expect_start, expect_start]
  cases a <;>
    simp only [hd, presentFactor, Bool.false_eq_true, ite_true, ite_false] <;>
    simp [game, EventGameForm.isTerminal, wishes, UtilFamily.ofMeanings, eq_comm]

/-- **Judged by the wish at the end, the robot gains by the talk**: 3/4 against 1/2. -/
theorem talk_gains : labelValue game wishes now (always true) .start = 3 / 4 ∧
    labelValue game wishes now (always false) .start = 1 / 2 := by
  constructor <;> rw [value_eq] <;> norm_num [now]

/-- **Judged by the wish at the start, the robot loses by the talk**: 0 against 1/2. -/
theorem talk_loses : labelValue game wishes (fun _ => .rare) (always true) .start = 0 ∧
    labelValue game wishes (fun _ => .rare) (always false) .start = 1 / 2 := by
  constructor <;> rw [value_eq] <;> norm_num

end Talked

end SafeAgents.CIRL

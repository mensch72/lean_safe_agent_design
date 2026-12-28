import Trial.Rules.WideProposal

/-!
# What the rule with limits can cost over a whole play, on a continuum of states

The limits of the rule in `Trial/Rules/WideProposal.lean` are soft: an action that violates a limit
is less likely, not impossible. For finite models `notes/proposed-rule.md` (Sections 6 and 8) bounds
what this can cost over a whole play. This file has such bounds for models whose states may fill a
continuum.

An action *keeps everything* (`KeepsAll`) if it meets the present goal well enough, does not let
long-term power fall below the reference nor what the overseer cannot prevent rise above the cap,
and adds nothing to the chance of harm. Suppose that some action does so at each state where the
model goes on, and that no action is worth more than `U` above it for the principal (`KeptBy`). Let
`C = α·U + ln n`, where `n` is the number of the robot's actions.

* `mean_loss_le`: in one choice the four losses, each times its strength, are together at most `C`
  on average.
* **`losses_le`**: over the whole play they are together at most `rank·C` on average. The rank
  bounds the number of moves that are left.
* **`harm_least_le`**: if the others do what is predicted, the chance that the play ends in harm is
  at most the least one that the robot can reach, plus `rank·C/b_R`.
* **`harm_worst_le`**: whatever the people do, with probabilities that may depend on the state and
  on the robot's action, the chance of harm is at most the least one that the robot can promise,
  plus `rank·C/b_R`, if the rule reads the worst that they may do.

All of them rest on one bound for numbers that are found backwards (`WideOpen.along_le`).

Definitions: `WideOpen.along`, `WideOpen.Law`, `loss`, `KeepsAll`, `Limits.Nonneg`, `KeptBy`.
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained Filter Set
open Responsibility (lmin lmax)

namespace Constrained

/-- **What a soft choice loses.** If actions are taken with probabilities in proportion to `exp` of
their score, the mean score is at most `ln n` below that of any one of the `n` actions.

* `A`: the actions, finitely many (implicit)
* `[Fintype A]`: finitely many actions of the players
* `f`: the score
* `a`: one of the actions

The result is an inequality. -/
theorem expLaw_regret {A : Type} [Fintype A] (f : A → ℝ) (a : A) :
    ∑ c, expLaw Finset.univ f c * (f a - f c) ≤ Real.log (Fintype.card A) := by
  have : Nonempty A := ⟨a⟩
  set Z := ∑ c, Real.exp (f c) with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun c _ => Real.exp_pos _) Finset.univ_nonempty
  have hn : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ c, expLaw Finset.univ f c = Real.exp (f c) / Z :=
    fun c => expLaw_of (Finset.mem_univ c)
  have h2 : ∑ c, Real.exp (f c) / Z = 1 := by rw [← Finset.sum_div, ← hZ, div_self hZ0.ne']
  have h3 : f a ≤ Real.log Z := by
    rw [Real.le_log_iff_exp_le hZ0]
    exact Finset.single_le_sum (f := fun c => Real.exp (f c)) (fun c _ => (Real.exp_pos _).le)
      (Finset.mem_univ a)
  have h4 : ∀ c, Real.exp (f c) / Z * (f a - f c) ≤ Real.exp (f c) / Z * Real.log (Fintype.card A) +
      (1 / Fintype.card A - Real.exp (f c) / Z) := fun c => by
    have hp : 0 < Real.exp (f c) / Z := div_pos (Real.exp_pos _) hZ0
    have h5 : f c = Real.log (Real.exp (f c) / Z) + Real.log Z := by
      rw [Real.log_div (Real.exp_pos _).ne' hZ0.ne', Real.log_exp, sub_add_cancel]
    have h6 := Real.log_le_sub_one_of_pos (div_pos (div_pos one_pos hn) hp)
    rw [Real.log_div (div_pos one_pos hn).ne' hp.ne', one_div, Real.log_inv] at h6
    generalize Real.exp (f c) / Z = q at *
    have h7 : q * ((Fintype.card A : ℝ)⁻¹ / q - 1) = (Fintype.card A : ℝ)⁻¹ - q := by field_simp
    have h8 := mul_le_mul_of_nonneg_left h6 hp.le
    rw [h7] at h8
    rw [h5, one_div]
    have h9 := mul_le_mul_of_nonneg_left h3 hp.le
    linarith
  simp only [h1]
  refine (Finset.sum_le_sum fun c _ => h4 c).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, h2, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel hn.ne']
  ring

end Constrained

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y} [Fintype Ar]

open Classical in
variable (O) in
/-- **A number that is found backwards along the play**: where the model ends it is given; at the
other states it is a mean over the robot's action, of something that is added there and of the mean
of the number at the next state. With 0 at the end it is the expected sum of what is added. With 1
or 0 at the end and nothing added it is the chance that the play ends in a given set.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `[Fintype Ar]`: finitely many actions of the robot
* `law`: the chance per volume of each landing, for each state and action of the robot
* `φ`: the robot's behaviour
* `last`: the number where the model ends
* `add`: what is added at a state for each action of the robot

The result is a real for each state. -/
noncomputable def along (law : S → Ar → Y → ℝ) (φ : S → Ar → ℝ) (last : S → ℝ)
    (add : S → Ar → ℝ) : S → ℝ :=
  rankFix O.rank (fun x v => if x ∈ O.terminal then last x else
    ∑ b, φ x b * (add x b + ∫ z, law x b z * v (O.next x z) ∂O.vol x)) fun _ => 0

open Classical in
/-- The number meets its equation, if landings only count at states of a lower rank.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `law`, `φ`, `last`,
  `add`: as in `along`
* `h`: landings only count at states of a lower rank
* `x`: the state

The result is an equality. -/
theorem along_eq {law : S → Ar → Y → ℝ} (h : ∀ x ∉ O.terminal, ∀ b z,
    O.rank x ≤ O.rank (O.next x z) → law x b z = 0) (φ : S → Ar → ℝ) (last : S → ℝ)
    (add : S → Ar → ℝ) (x : S) : O.along law φ last add x = if x ∈ O.terminal then last x else
      ∑ b, φ x b * (add x b + ∫ z, law x b z * O.along law φ last add (O.next x z) ∂O.vol x) := by
  refine rankFix_eq (rank := O.rank) (F := fun x v => if x ∈ O.terminal then last x else
    ∑ b, φ x b * (add x b + ∫ z, law x b z * v (O.next x z) ∂O.vol x)) ?_ _ x
  intro x v v' hv
  show (if x ∈ O.terminal then last x else _) = if x ∈ O.terminal then last x else _
  by_cases hx : x ∈ O.terminal
  · rw [ite_eq_left hx, ite_eq_left hx]
  · rw [ite_eq_right hx, ite_eq_right hx]
    refine Finset.sum_congr rfl fun b _ => congrArg (fun q => φ x b * (add x b + q)) ?_
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show law x b z * v (O.next x z) = law x b z * v' (O.next x z)
    rcases lt_or_ge (O.rank (O.next x z)) (O.rank x) with hz | hz
    · rw [hv _ hz]
    · rw [h x hx b z hz, zero_mul, zero_mul]

/-- A mean of a number that is at most `c` above another one is at most `c` above the mean of the
other one, if the chances add up to at most 1.

* `Y`: the landings (implicit)
* `[MeasurableSpace Y]`: the sets of landings that have a volume
* `μ`: the volume (implicit)
* `f`, `h0`, `hf`, `h1`: the chance per volume; it is not negative, and its integral exists and is
  at most 1
* `v`: the number whose mean is bounded (implicit)
* `g`, `hg`, `hfg`: the other number; it is not negative and can be averaged
* `c`, `hc`, `h`: the difference where the chance is not 0; it is at most `c`, which is not negative

The result is an inequality. -/
theorem integral_le_add {μ : Measure Y} {f v g : Y → ℝ} {c : ℝ} (h0 : ∀ z, 0 ≤ f z)
    (hf : Integrable f μ) (h1 : ∫ z, f z ∂μ ≤ 1) (hc : 0 ≤ c) (hg : ∀ z, 0 ≤ g z)
    (hfg : Integrable (fun z => f z * g z) μ) (h : ∀ z, f z ≠ 0 → v z ≤ g z + c) :
    ∫ z, f z * v z ∂μ ≤ ∫ z, f z * g z ∂μ + c := by
  by_cases hi : Integrable (fun z => f z * v z) μ
  · calc ∫ z, f z * v z ∂μ ≤ ∫ z, (f z * g z + f z * c) ∂μ :=
          integral_mono hi (hfg.add (hf.mul_const c)) fun z => by
            show f z * v z ≤ f z * g z + f z * c
            rw [← mul_add]
            by_cases hz : f z = 0
            · rw [hz, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (h z hz) (h0 z)
      _ = ∫ z, f z * g z ∂μ + (∫ z, f z ∂μ) * c := by
          rw [integral_add hfg (hf.mul_const c), integral_mul_const]
      _ ≤ ∫ z, f z * g z ∂μ + c := by
          have := mul_le_mul_of_nonneg_right h1 hc
          linarith
  · rw [integral_undef hi]
    exact add_nonneg (integral_nonneg fun z => mul_nonneg (h0 z) (hg z)) hc

variable (O) in
/-- **A law of the landing** for each state and each action of the robot, as a chance per volume.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `law`: the chance per volume of each landing, for each state and action of the robot

The result is a proposition, the conjunction of the fields. -/
structure Law (law : S → Ar → Y → ℝ) : Prop where
  /-- chances are not negative -/
  nonneg : ∀ x b z, 0 ≤ law x b z
  /-- they can be added up over the landings -/
  int : ∀ x b, Integrable (law x b) (O.vol x)
  /-- their total is at most 1 -/
  le_one : ∀ x ∉ O.terminal, ∀ b, ∫ z, law x b z ∂O.vol x ≤ 1
  /-- a move leads to a state of a lower rank -/
  rank : ∀ x ∉ O.terminal, ∀ b z, O.rank x ≤ O.rank (O.next x z) → law x b z = 0

/-- Where the model goes on the rank is not 0.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `O`: the model without a behaviour of the robot (implicit)
* `hO`: the conditions on the model at each state
* `x`, `hx`: a state where the model goes on

The result is an inequality. -/
theorem rank_pos [Nonempty Ar] (hO : O.Fits) {x : S} (hx : x ∉ O.terminal) : 0 < O.rank x := by
  classical
  obtain ⟨b⟩ := ‹Nonempty Ar›
  by_contra h
  have h1 := (hO _ (isBehaviour_single b)).move_prob b x hx
  have h2 : ∀ z, O.move b x z = 0 := fun z =>
    (hO _ (isBehaviour_single b)).move_rank b x hx z (by
      show O.rank x ≤ _
      omega)
  have h3 : ∫ z, O.move b x z ∂O.vol x = 1 := h1
  simp only [h2, integral_zero] at h3
  exact zero_ne_one h3

/-- **A bound along the play.** If one move raises the mean by at most `c` above `V`, the number
that is found backwards is at most `V` plus `c` times the rank.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `O`: the model without a behaviour of the robot (implicit)
* `hO`: the conditions on the model at each state
* `law`, `hlaw`: the chance per volume of each landing, for each state and action of the robot; it
  is a law of the landing
* `φ`, `hφ`: the robot's behaviour: probabilities of its actions at each state
* `last`: the number where the model ends (implicit)
* `add`: what is added at a state for each action of the robot (implicit)
* `V`: the number that bounds it, apart from what each move may add (implicit)
* `c`, `hc`: what one move may add; it is not negative
* `hV`: the number that bounds it is not negative
* `hlast`: where the model ends it is a bound
* `hint`: it can be averaged over the next state
* `h`: one move raises the mean by at most `c` above it
* `x`: the state

The result is an inequality. -/
theorem along_le [Nonempty Ar] (hO : O.Fits) {law : S → Ar → Y → ℝ} (hlaw : O.Law law)
    {φ : S → Ar → ℝ} (hφ : IsBehaviour φ) {last : S → ℝ} {add : S → Ar → ℝ} {V : S → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hV : ∀ x, 0 ≤ V x) (hlast : ∀ x ∈ O.terminal, last x ≤ V x)
    (hint : ∀ x b, Integrable (fun z => law x b z * V (O.next x z)) (O.vol x))
    (h : ∀ x ∉ O.terminal,
      ∑ b, φ x b * (add x b + ∫ z, law x b z * V (O.next x z) ∂O.vol x) ≤ V x + c) (x : S) :
    O.along law φ last add x ≤ V x + O.rank x * c := by
  classical
  induction hn : O.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [along_eq hlaw.rank]
    by_cases hx : x ∈ O.terminal
    · rw [ite_eq_left hx]
      exact (hlast x hx).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hc))
    · rw [ite_eq_right hx]
      have h1 : 1 ≤ n := hn ▸ rank_pos hO hx
      have h2 : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast h1)
      have h3 : ∀ b, ∫ z, law x b z * O.along law φ last add (O.next x z) ∂O.vol x ≤
          ∫ z, law x b z * V (O.next x z) ∂O.vol x + ((n : ℝ) - 1) * c := fun b => by
        refine integral_le_add (hlaw.nonneg x b) (hlaw.int x b) (hlaw.le_one x hx b)
          (mul_nonneg h2 hc) (fun z => hV _) (hint x b) fun z hz => ?_
        have h4 : O.rank (O.next x z) < n := by
          by_contra h5
          exact hz (hlaw.rank x hx b z (by omega))
        refine (ih _ h4 _ rfl).trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ hc) _)
        rw [le_sub_iff_add_le]
        exact_mod_cast h4
      calc ∑ b, φ x b * (add x b + ∫ z, law x b z * O.along law φ last add (O.next x z) ∂O.vol x)
          ≤ ∑ b, (φ x b * (add x b + ∫ z, law x b z * V (O.next x z) ∂O.vol x) +
              φ x b * (((n : ℝ) - 1) * c)) := Finset.sum_le_sum fun b _ => by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left (by linarith [h3 b]) (hφ.nonneg x b)
        _ ≤ V x + c + ((n : ℝ) - 1) * c := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hφ.sum_one, one_mul]
            exact add_le_add_left (h x hx) _
        _ = V x + n * c := by ring

end WideOpen

namespace WideProposal

variable {H A Ar J S Y Θ Γ B C K : Type} [MeasurableSpace Y] [Fintype Ar] [Fintype Θ] [Fintype C]
  [Fintype K] {D : WideProposal H A Ar J S Y Θ Γ B C K} {l : Limits Ar} {p : Y → Y}
  {w : Column Θ Γ C × S → ℝ} {x : S} {Q : Ar → ℝ}

variable (D l p w x Q) in
/-- **The four losses of an action**, each times its strength: how far the present goal falls short,
how far long-term power falls below the reference, how far what the overseer cannot prevent rises
above the cap, and the contribution to harm.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `[Fintype K]`: the people may do finitely many things
* `D`: the data of the rule
* `l`: the parameters of the rule
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `w`: the numbers that are found backwards, at each state
* `x`: the state
* `Q`: the values of the robot's actions in the metric
* `b`: the robot's action

The result is a real. -/
noncomputable def loss (b : Ar) : ℝ :=
  l.weights.aspire * max 0 (D.enough x - D.reach p w x b) +
    l.weights.power (l.ref (D.refAt x) Q) * max 0 (l.ref (D.refAt x) Q - Q b) +
    l.weights.steer * max 0 (D.lostAfter l p w x b - l.cap (D.capAt x) (D.lostAfter l p w x)) +
    l.weights.harm * (D.harmAfter p w x b l.harm -
      lmin (fun c => D.harmAfter p w x c l.harm) Finset.univ.toList)

variable (D l p w x Q) in
/-- **An action keeps everything**: it violates none of the four limits.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `[Fintype K]`: the people may do finitely many things
* `D`: the data of the rule
* `l`: the parameters of the rule
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid
* `w`: the numbers that are found backwards, at each state
* `x`: the state
* `Q`: the values of the robot's actions in the metric
* `b`: the robot's action

The result is a proposition, the conjunction of the fields. -/
structure KeepsAll (b : Ar) : Prop where
  /-- the present goal is still met with a chance that is good enough -/
  reach : D.enough x ≤ D.reach p w x b
  /-- long-term power does not fall below the reference -/
  power : l.ref (D.refAt x) Q ≤ Q b
  /-- what the overseer cannot prevent does not rise above the cap -/
  steer : D.lostAfter l p w x b ≤ l.cap (D.capAt x) (D.lostAfter l p w x)
  /-- no other action leads to less harm -/
  harm : ∀ c, D.harmAfter p w x b l.harm ≤ D.harmAfter p w x c l.harm

omit [Fintype Ar] [Fintype Θ] [Fintype C] [Fintype K] in
/-- **No strength of the rule is negative.**

* `Ar`: the robot's actions (implicit)
* `l`: the parameters of the rule

The result is a proposition, the conjunction of the fields. -/
structure Limits.Nonneg (l : Limits Ar) : Prop where
  /-- the weight of assistance is not negative -/
  alpha : 0 ≤ l.weights.alpha
  /-- nor is the strength of the first limit -/
  aspire : 0 ≤ l.weights.aspire
  /-- nor that of the second one, whatever the reference is -/
  power : ∀ r, 0 ≤ l.weights.power r
  /-- nor that of the third one -/
  steer : 0 ≤ l.weights.steer
  /-- nor that of the fourth one -/
  harm : 0 ≤ l.weights.harm

/-- The score is the assistance value times its weight, less the four losses.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype C]`, `[Fintype K]`, `D`, `l`, `p`, `w`, `x`, `Q`, `b`: as in `loss`
* `[Fintype Θ]`: finitely many types of the principal

The result is an equality. -/
theorem score_eq_sub (b : Ar) :
    D.score l p w x Q b = l.weights.alpha * D.assist p w x b - D.loss l p w x Q b := by
  unfold score loss
  ring

omit [Fintype Θ] [Fintype C] in
/-- The contribution of an action to harm is not negative.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in `loss`
* `[Fintype Ar]`, `[Fintype K]`, `D`, `l`, `p`, `w`, `x`, `b`: as in `loss`

The result is an inequality. -/
theorem harm_nonneg (b : Ar) : 0 ≤ D.harmAfter p w x b l.harm -
    lmin (fun c => D.harmAfter p w x c l.harm) Finset.univ.toList :=
  sub_nonneg.2 (Responsibility.lmin_le (fun c => D.harmAfter p w x c l.harm)
    (Finset.mem_toList.2 (Finset.mem_univ b)))

omit [Fintype Θ] in
/-- An action that keeps everything has no loss.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype C]`, `[Fintype K]`, `D`, `l`, `p`, `w`, `x`, `Q`, `b`: as in `loss`
* `h`: an action that keeps everything

The result is an equality. -/
theorem KeepsAll.loss_eq {b : Ar} (h : D.KeepsAll l p w x Q b) : D.loss l p w x Q b = 0 := by
  have h1 : D.harmAfter p w x b l.harm =
      lmin (fun c => D.harmAfter p w x c l.harm) Finset.univ.toList :=
    le_antisymm (Responsibility.le_lmin _ (List.ne_nil_of_mem (Finset.mem_toList.2
      (Finset.mem_univ b))) fun c _ => h.harm c) (sub_nonneg.1 (harm_nonneg b))
  unfold loss
  rw [max_eq_left (sub_nonpos.2 h.reach), max_eq_left (sub_nonpos.2 h.power),
    max_eq_left (sub_nonpos.2 h.steer), ← h1, sub_self]
  ring

/-- **The mean loss in one choice** is at most `α·U + ln n`, if some action keeps everything and no
action is worth more than `U` above it for the principal.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype Θ]`: finitely many types of the principal
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `[Fintype K]`: the people may do finitely many things
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `p`: the point at which the numbers are read for a landing: the landing itself on the continuum,
  and the point of its cell on a grid (implicit)
* `w`: the numbers that are found backwards, at each state (implicit)
* `x`: the state (implicit)
* `Q`: the values of the robot's actions in the metric (implicit)
* `hl`: no strength of the rule is negative
* `b`, `h`: an action that keeps everything
* `U`, `hU`: how much more another action can be worth for the principal, at most

The result is an inequality. -/
theorem mean_loss_le (hl : l.Nonneg) {b : Ar} (h : D.KeepsAll l p w x Q b) {U : ℝ}
    (hU : ∀ c, D.assist p w x c - D.assist p w x b ≤ U) :
    ∑ c, expLaw Finset.univ (D.score l p w x Q) c * D.loss l p w x Q c ≤
      l.weights.alpha * U + Real.log (Fintype.card Ar) := by
  set q := expLaw Finset.univ (D.score l p w x Q) with hq
  have h0 : ∀ c, q c = Real.exp (D.score l p w x Q c) / ∑ c, Real.exp (D.score l p w x Q c) :=
    fun c => expLaw_of (Finset.mem_univ c)
  have hZ : 0 < ∑ c, Real.exp (D.score l p w x Q c) :=
    Finset.sum_pos (fun c _ => Real.exp_pos _) ⟨b, Finset.mem_univ b⟩
  have h1 : ∑ c, q c = 1 := by
    rw [Finset.sum_congr rfl fun c _ => h0 c, ← Finset.sum_div, div_self hZ.ne']
  have h2 : ∀ c, 0 ≤ q c := fun c => by
    rw [h0]
    exact (div_pos (Real.exp_pos _) hZ).le
  have h3 := expLaw_regret (D.score l p w x Q) b
  have h4 : ∀ c, D.loss l p w x Q c = l.weights.alpha * (D.assist p w x c - D.assist p w x b) +
      (D.score l p w x Q b - D.score l p w x Q c) := fun c => by
    rw [score_eq_sub, score_eq_sub, h.loss_eq]
    ring
  calc ∑ c, q c * D.loss l p w x Q c
      ≤ ∑ c, (q c * (l.weights.alpha * U) +
          q c * (D.score l p w x Q b - D.score l p w x Q c)) := Finset.sum_le_sum fun c _ => by
        rw [h4 c, mul_add]
        exact add_le_add_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hU c) hl.alpha) (h2 c)) _
    _ ≤ l.weights.alpha * U + Real.log (Fintype.card Ar) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]
        exact add_le_add_right h3 _

omit [Fintype Θ] in
/-- What an action takes from long-term power, times its strength, is at most the whole loss.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`: as in `mean_loss_le`
* `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype C]`, `[Fintype K]`: as in `mean_loss_le`
* `D`, `l`, `p`, `w`, `x`, `Q`, `hl`: as in `mean_loss_le`
* `b`: the robot's action

The result is an inequality. -/
theorem power_le_loss (hl : l.Nonneg) (b : Ar) : l.weights.power (l.ref (D.refAt x) Q) *
    max 0 (l.ref (D.refAt x) Q - Q b) ≤ D.loss l p w x Q b := by
  unfold loss
  have h1 := mul_nonneg hl.aspire (le_max_left 0 (D.enough x - D.reach p w x b))
  have h2 := mul_nonneg hl.steer
    (le_max_left 0 (D.lostAfter l p w x b - l.cap (D.capAt x) (D.lostAfter l p w x)))
  have h3 := mul_nonneg hl.harm (harm_nonneg (D := D) (l := l) (p := p) (w := w) (x := x) b)
  linarith

omit [Fintype Θ] in
/-- What an action adds to the lack of control, times its strength, is at most the whole loss.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`: as in `mean_loss_le`
* `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype C]`, `[Fintype K]`: as in `mean_loss_le`
* `D`, `l`, `p`, `w`, `x`, `Q`, `hl`: as in `mean_loss_le`
* `b`: the robot's action

The result is an inequality. -/
theorem steer_le_loss (hl : l.Nonneg) (b : Ar) : l.weights.steer *
    max 0 (D.lostAfter l p w x b - l.cap (D.capAt x) (D.lostAfter l p w x)) ≤
      D.loss l p w x Q b := by
  unfold loss
  have h1 := mul_nonneg hl.aspire (le_max_left 0 (D.enough x - D.reach p w x b))
  have h2 := mul_nonneg (hl.power (l.ref (D.refAt x) Q))
    (le_max_left 0 (l.ref (D.refAt x) Q - Q b))
  have h3 := mul_nonneg hl.harm (harm_nonneg (D := D) (l := l) (p := p) (w := w) (x := x) b)
  linarith

omit [Fintype Θ] in
/-- The contribution to harm, times its strength, is at most the whole loss.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`: as in `mean_loss_le`
* `[MeasurableSpace Y]`, `[Fintype Ar]`, `[Fintype C]`, `[Fintype K]`: as in `mean_loss_le`
* `D`, `l`, `p`, `w`, `x`, `Q`, `hl`: as in `mean_loss_le`
* `b`: the robot's action

The result is an inequality. -/
theorem harm_le_loss (hl : l.Nonneg) (b : Ar) : l.weights.harm * (D.harmAfter p w x b l.harm -
    lmin (fun c => D.harmAfter p w x c l.harm) Finset.univ.toList) ≤ D.loss l p w x Q b := by
  have h1 := mul_nonneg hl.aspire (le_max_left 0 (D.enough x - D.reach p w x b))
  have h2 := mul_nonneg (hl.power (l.ref (D.refAt x) Q)) (le_max_left 0 (l.ref (D.refAt x) Q - Q b))
  have h3 := mul_nonneg hl.steer (le_max_left 0 (D.lostAfter l p w x b -
    l.cap (D.capAt x) (D.lostAfter l p w x)))
  unfold loss
  linarith

/-! ## Over a whole play -/

section Play

variable [Fintype Γ] [Fintype B] [Fintype A] [Fintype H] {m : MetricPar} {Vbar : H → S → ℝ}
  {VLbar : S → ℝ} {φ : S → Ar → ℝ}

variable (D l m Vbar VLbar φ w) in
/-- **At each state where the model goes on some action keeps everything**, and no action is worth
more than `U` above it for the principal.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[Fintype Θ]`: finitely many types of the principal
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `[Fintype K]`: the people may do finitely many things
* `D`: the data of the rule
* `l`: the parameters of the rule
* `w`: the numbers that are found backwards, at each state
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `m`: the parameters of the metric
* `Vbar`: the counts of the players where the model ends
* `VLbar`: the numbers of long-term power where the model ends
* `φ`: the robot's behaviour
* `U`: how much more another action can be worth for the principal, at most

The result is a proposition. -/
def KeptBy (U : ℝ) : Prop :=
  ∀ x ∉ D.model.terminal,
    ∃ b, D.KeepsAll l id w x ((D.model.under φ).wideQ m Vbar VLbar x) b ∧
      ∀ c, D.assist id w x c - D.assist id w x b ≤ U

/-- The bound on the mean loss in one choice is not negative.

* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `Ar`, `l`, `hl`, `U`: as in `mean_loss_le`
* `hU`: how much more another action can be worth for the principal, at most; it is not negative

The result is an inequality. -/
theorem nonneg_bound [Nonempty Ar] (hl : l.Nonneg) {U : ℝ} (hU : 0 ≤ U) :
    0 ≤ l.weights.alpha * U + Real.log (Fintype.card Ar) :=
  add_nonneg (mul_nonneg hl.alpha hU) (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))

omit [Fintype Γ] [Fintype B] in
/-- **The losses over a whole play**: the expected sum of the four losses, each times its strength,
is at most the rank times `α·U + ln n`. So is the sum of any part of them.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`: finitely many types of the principal
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `[Fintype K]`: the people may do finitely many things
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `w`: the numbers that are found backwards, at each state (implicit)
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`: the robot's behaviour: probabilities of its actions at each state
* `hO`: the conditions on the model at each state
* `hl`: no strength of the rule is negative
* `h`: its probabilities are in proportion to `exp` of the score
* `U`, `hU`: how much more another action can be worth for the principal, at most; it is not
  negative
* `hk`: at each state where the model goes on some action keeps everything
* `part`, `hpart`: a part of the four losses, for example one of them; it is at most the whole loss
* `x`: the state

The result is an inequality. -/
theorem losses_le [Nonempty Ar] (hO : D.model.Fits) (hl : l.Nonneg)
    (hφ : WideOpen.IsBehaviour φ) (h : ∀ x ∉ D.model.terminal,
      φ x = expLaw Finset.univ (D.score l id w x ((D.model.under φ).wideQ m Vbar VLbar x)))
    {U : ℝ} (hU : 0 ≤ U) (hk : D.KeptBy l w m Vbar VLbar φ U) {part : S → Ar → ℝ}
    (hpart : ∀ x b, part x b ≤ D.loss l id w x ((D.model.under φ).wideQ m Vbar VLbar x) b) (x : S) :
    D.model.along (fun x b => D.model.move b x) φ (fun _ => 0) part x ≤
      D.model.rank x * (l.weights.alpha * U + Real.log (Fintype.card Ar)) := by
  classical
  have hs := fun b => hO _ (WideOpen.isBehaviour_single (S := S) b)
  have h1 := WideOpen.along_le (O := D.model) hO (law := fun x b => D.model.move b x)
    ⟨fun x b z => (hs b).move_nonneg b x z, fun x b => (hs b).move_int b x,
      fun x hx b => ((hs b).move_prob b x hx).le, fun x hx b z hz => (hs b).move_rank b x hx z hz⟩
    hφ (last := fun _ => 0) (add := part) (V := fun _ => 0) (nonneg_bound hl hU) (fun _ => le_rfl)
    (fun _ _ => le_rfl) (fun x b => by simp) (fun x hx => ?_) x
  · rwa [zero_add] at h1
  · obtain ⟨b, hb, hUb⟩ := hk x hx
    simp only [mul_zero, integral_zero, add_zero, zero_add]
    refine le_trans (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hpart x c)
      (hφ.nonneg x c)) ?_
    rw [h x hx]
    exact mean_loss_le hl hb hUb

open Classical in
omit [Fintype Γ] in
/-- **The chance of harm over a whole play** is at most the number that the rule finds backwards,
plus the rank times `(α·U + ln n)/b_R`. This holds for each law of the landing under which harm is
not likelier than the rule takes it to be.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`: finitely many types of the principal
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `[Fintype K]`: the people may do finitely many things
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `w`: the numbers that are found backwards, at each state (implicit)
* `[Fintype B]`: the overseer can do finitely many things
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`: the robot's behaviour: probabilities of its actions at each state
* `hO`: the conditions on the model at each state
* `hl`: no strength of the rule is negative
* `hharm`: the strength of the limit on harm is positive
* `hread`: the rule does not find the chance of harm from its own behaviour
* `hw`: they belong to the robot's behaviour
* `h`: its probabilities are in proportion to `exp` of the score
* `U`, `hU`: how much more another action can be worth for the principal, at most; it is not
  negative
* `hk`: at each state where the model goes on some action keeps everything
* `law`, `hlaw`: the chance per volume of each landing, for each state and action of the robot; it
  is a law of the landing
* `h0`: the chance of harm that the rule reads is not negative
* `hint`: it can be averaged over the next state
* `hle`: its mean under the law is at most what the rule reads after the action
* `x`: the state

The result is an inequality. -/
theorem harm_le [Nonempty Ar] (hO : D.model.Fits) (hl : l.Nonneg) (hharm : 0 < l.weights.harm)
    (hread : l.harm ≠ .given) (hφ : WideOpen.IsBehaviour φ) (hw : D.IsNumbers l id φ w)
    (h : ∀ x ∉ D.model.terminal,
      φ x = expLaw Finset.univ (D.score l id w x ((D.model.under φ).wideQ m Vbar VLbar x)))
    {U : ℝ} (hU : 0 ≤ U) (hk : D.KeptBy l w m Vbar VLbar φ U) {law : S → Ar → Y → ℝ}
    (hlaw : D.model.Law law) (h0 : ∀ x, 0 ≤ w (.harm, x))
    (hint : ∀ x b, Integrable (fun z => law x b z * w (.harm, D.model.next x z)) (D.model.vol x))
    (hle : ∀ x ∉ D.model.terminal, ∀ b, ∫ z, law x b z * w (.harm, D.model.next x z)
      ∂D.model.vol x ≤ D.harmAfter id w x b l.harm) (x : S) :
    D.model.along law φ (fun x => if x ∈ D.harmful then 1 else 0) (fun _ _ => 0) x ≤
      w (.harm, x) + D.model.rank x * ((l.weights.alpha * U + Real.log (Fintype.card Ar)) /
        l.weights.harm) := by
  refine WideOpen.along_le hO hlaw hφ (V := fun x => w (.harm, x))
    (div_nonneg (nonneg_bound hl hU) hharm.le) h0 (fun x hx => ?_) hint (fun x hx => ?_) x
  · rw [hw.harm x, ite_eq_left hx]
  · obtain ⟨b, hb, hUb⟩ := hk x hx
    have h1 : w (.harm, x) = lmin (fun c => D.harmAfter id w x c l.harm) Finset.univ.toList := by
      rw [hw.harm x, ite_eq_right hx]
      revert hread
      cases l.harm <;> intro hread
      exacts [rfl, absurd rfl hread, rfl, rfl]
    have h2 := mean_loss_le hl hb hUb
    rw [← h x hx] at h2
    have h3 : l.weights.harm * ∑ c, φ x c * (D.harmAfter id w x c l.harm - w (.harm, x)) ≤
        l.weights.alpha * U + Real.log (Fintype.card Ar) := by
      refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (harm_le_loss (Q := (D.model.under φ).wideQ m Vbar VLbar x) hl c) (hφ.nonneg x c)).trans h2)
      rw [Finset.mul_sum, h1]
      exact Finset.sum_congr rfl fun c _ => by ring
    have h4 : ∑ c, φ x c * (D.harmAfter id w x c l.harm - w (.harm, x)) ≤
        (l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.harm := by
      rw [le_div_iff₀ hharm, mul_comm]
      exact h3
    have h5 : ∑ c, φ x c * (D.harmAfter id w x c l.harm - w (.harm, x)) =
        ∑ c, φ x c * D.harmAfter id w x c l.harm - w (.harm, x) := by
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hφ.sum_one, one_mul]
    simp only [zero_add]
    calc ∑ c, φ x c * ∫ z, law x c z * w (.harm, D.model.next x z) ∂D.model.vol x
        ≤ ∑ c, φ x c * D.harmAfter id w x c l.harm := Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (hle x hx c) (hφ.nonneg x c)
      _ ≤ _ := by linarith

omit [Fintype Θ] [Fintype C] [Fintype Γ] [Fintype A] [Fintype H] in
/-- The chance of harm that the rule reads is not negative.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Ar]`,
  `[Fintype K]`, `D`, `l`, `w`, `[Fintype B]`, `φ`, `hw`, `x`: as in `harm_le`
* `hD`: the conditions on the model at each state
* `hφ`: the robot's behaviour; no probability is negative
* `hmay`: the chances under what the people do are not negative
* `hrank`: they are 0 for landings at a state that is not of a lower rank

The result is an inequality. -/
theorem IsNumbers.harm_nonneg (hD : D.model.Fits) (hw : D.IsNumbers l id φ w)
    (hφ : ∀ x b, 0 ≤ φ x b) (hmay : ∀ k b x y, 0 ≤ D.may k b x y)
    (hrank : ∀ k b, ∀ x ∉ D.model.terminal, ∀ y,
      D.model.rank x ≤ D.model.rank (D.model.next x y) → D.may k b x y = 0) (x : S) :
    0 ≤ w (.harm, x) := by
  classical
  induction hn : D.model.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [hw.harm x]
    by_cases hx : x ∈ D.model.terminal
    · rw [ite_eq_left hx]
      split_ifs
      exacts [zero_le_one, le_rfl]
    · rw [ite_eq_right hx]
      have h1 : ∀ f : Y → ℝ, (∀ z, 0 ≤ f z) →
          (∀ z, D.model.rank x ≤ D.model.rank (D.model.next x z) → f z = 0) →
            0 ≤ ∫ z, f z * w (.harm, D.model.next x z) ∂D.model.vol x := fun f h0 h2 =>
        integral_nonneg fun z => by
          show 0 ≤ f z * w (.harm, D.model.next x z)
          rcases lt_or_ge (D.model.rank (D.model.next x z)) (D.model.rank x) with hz | hz
          · exact mul_nonneg (h0 z) (ih _ (hn ▸ hz) _ rfl)
          · rw [h2 z hz, zero_mul]
      have h2 : ∀ b, 0 ≤ ∫ z, D.model.move b x z * w (.harm, D.model.next x z) ∂D.model.vol x :=
        fun b => h1 _ ((hD _ (WideOpen.isBehaviour_single b)).move_nonneg b x)
          fun z hz => (hD _ (WideOpen.isBehaviour_single b)).move_rank b x hx z hz
      have h3 : ∀ k b, 0 ≤ ∫ z, D.may k b x z * w (.harm, D.model.next x z) ∂D.model.vol x :=
        fun k b => h1 _ (hmay k b x) fun z hz => hrank k b x hx z hz
      have h4 : ∀ {α : Type} (f : α → ℝ) (t : List α), (∀ a, 0 ≤ f a) →
          0 ≤ lmin f t ∧ 0 ≤ lmax f t := fun f t hf => by
        rcases eq_or_ne t [] with rfl | ht
        · exact ⟨le_rfl, le_rfl⟩
        · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil t ht
          exact ⟨Responsibility.le_lmin f ht fun a _ => hf a,
            (hf a).trans (Responsibility.le_lmax f ha)⟩
      have h5 : ∀ b, 0 ≤ D.harmAfter id w x b l.harm := fun b => by
        cases l.harm
        exacts [h2 b, h2 b, (h4 _ _ fun k => h3 k b).2, (h4 _ _ fun k => h3 k b).1]
      cases h6 : l.harm <;> rw [h6] at h5
      · exact (h4 _ _ h5).1
      · exact Finset.sum_nonneg fun b _ => mul_nonneg (hφ x b) (h5 b)
      · exact (h4 _ _ h5).1
      · exact (h4 _ _ h5).1

end Play

/-! ## The chance of harm -/

section Harm

variable [Fintype Γ] [Fintype B] [Fintype A] [Fintype H] {m : MetricPar} {Vbar : H → S → ℝ}
  {VLbar : S → ℝ} {φ : S → Ar → ℝ} [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [TopologicalSpace S] [CompactSpace S] [FirstCountableTopology S] [MeasurableSpace S]
  [OpensMeasurableSpace S] [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y]
  [MeasurableSingletonClass Y] [Nonempty H] [Nonempty Ar]

/-- The numbers behind the rule are tame, for the behaviour that obeys it.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `D`, `l`, `w`,
  `[Fintype A]`, `m`, `Vbar`, `VLbar`, `φ`, `hw`: as in `harm_le`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype C]`, `[Fintype K]`, `[Fintype Γ]`, `[Fintype B]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `hD`: the conditions on the data
* `hl`: the conditions on the parameters
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: these counts are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `hφ`: the robot's behaviour on the continuum; it obeys the rule
* `e`: the name of the number

The result is a tame function. -/
theorem tame_harm (hD : D.Ok) (hl : l.Ok) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hφ : D.Obeys l m Vbar VLbar φ) (hw : D.IsNumbers l id φ w)
    (e : Column Θ Γ C) : Tame D.model.border fun x => w (e, x) := by
  have h2 := (WideRule.good_numbers (R := D.rule l) (ok_rule hD hl) hζ hp hωr hV h1 hVL h0
    ((obeys_iff hD.model.fits (lowers_rule hD) hζ).1 hφ)).tame e
  rw [hw.eq_more (WideOpen.lowers hD.model.fits hζ) (lowers_rule hD) m
    (D.model.numbers m Vbar VLbar φ)]
  exact h2

omit [Fintype Ar] [Fintype Θ] [Fintype C] [Fintype K] [Fintype Γ] [Fintype B] [Fintype A]
  [Fintype H] [CompactSpace J] [Nonempty J] [CompactSpace S] [FirstCountableTopology S]
  [OpensMeasurableSpace S] [CompactSpace Y] [BorelSpace Y] [MeasurableSingletonClass Y]
  [Nonempty H] [Nonempty Ar] in
/-- A tame number at the next state can be averaged under each law of the landing.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideOpen` (all but the instance
  implicit)
* `x`: the state (implicit)
* `[TopologicalSpace J]`: nearness of ways to aim
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets of states that have a measure
* `[PseudoMetricSpace Y]`: the distances between landings
* `O`: the model without a behaviour of the robot (implicit)
* `hO`: the conditions on the model
* `f`, `hf`: the law of the landing; it can be added up
* `v`, `hv`: the number at each state; it is tame

The result is an integrability.

* `N`: the exceptions (implicit)

The result is an integrability. -/
theorem integrable_next {O : WideOpen H A Ar J S Y} (hO : O.Ok) {f : Y → ℝ}
    (hf : Integrable f (O.vol x)) {N : Set S} {v : S → ℝ} (hv : Tame N v) :
    Integrable (fun z => f z * v (O.next x z)) (O.vol x) := by
  obtain ⟨M, hM⟩ := hv.bdd
  exact hf.mul_bdd (c := M) (hv.meas.comp (hO.lands.next_meas x)).aestronglyMeasurable
    (Eventually.of_forall fun z => hM _)

omit [Fintype Γ] [CompactSpace J] [Nonempty J] [CompactSpace S] [FirstCountableTopology S]
  [OpensMeasurableSpace S] [MeasurableSingletonClass Y] [Nonempty H] in
open Classical in
/-- **The chance that the play ends in harm, if the others do what is predicted**: the bound of
`harm_least_le` for a behaviour that chooses by the scores and under which the least chance of harm
is bounded and measurable.

The result is an inequality.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`: finitely many types of the principal
* `[Fintype C]`: finitely many outcomes that the overseer may want to prevent
* `[Fintype K]`: the people may do finitely many things
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `w`, `hw`: the numbers that are found backwards; they belong to the behaviour
* `[Fintype B]`: the overseer can do finitely many things
* `[Fintype A]`: finitely many actions of the players
* `[Fintype H]`: finitely many players
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`: the robot's behaviour: probabilities of its actions at each state, measurable in the
  state
* `[TopologicalSpace J]`: nearness of ways to aim
* `[TopologicalSpace S]`: nearness of states
* `[MeasurableSpace S]`: the sets of states that have a measure
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `hO`: the conditions on the model
* `hl'`: no strength of the rule is negative
* `hharm`: the strength of the limit on harm is positive
* `hread`: the rule reads the least chance of harm if the others do what is predicted
* `hmay`: the chances under what the people do are not negative
* `hrank`: they are 0 for landings at a state that is not of a lower rank
* `h`: its probabilities are in proportion to `exp` of the score
* `N`, `hwt`: the chance of harm is bounded, measurable, and continuous outside of `N`
* `U`, `hU`: how much more another action can be worth for the principal, at most; it is not
  negative
* `hk`: at each state where the model goes on some action keeps everything
* `x`: the state

The result is an inequality. -/
theorem harm_least_of (hO : D.model.Ok) (hl' : l.Nonneg) (hharm : 0 < l.weights.harm)
    (hread : l.harm = .least) (hmay : ∀ k b x y, 0 ≤ D.may k b x y)
    (hrank : ∀ k b, ∀ x ∉ D.model.terminal, ∀ y,
      D.model.rank x ≤ D.model.rank (D.model.next x y) → D.may k b x y = 0)
    (hφ : WideOpen.IsBehaviour φ) (hw : D.IsNumbers l id φ w)
    (h : ∀ x ∉ D.model.terminal,
      φ x = expLaw Finset.univ (D.score l id w x ((D.model.under φ).wideQ m Vbar VLbar x)))
    {N : Set S} (hwt : Tame N fun x => w (.harm, x)) {U : ℝ} (hU : 0 ≤ U)
    (hk : D.KeptBy l w m Vbar VLbar φ U) (x : S) :
    D.model.along (fun x b => D.model.move b x) φ (fun x => if x ∈ D.harmful then 1 else 0)
        (fun _ _ => 0) x ≤ w (.harm, x) + D.model.rank x *
          ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.harm) := by
  have hs := fun b => hO.fits _ (WideOpen.isBehaviour_single (S := S) b)
  refine harm_le hO.fits hl' hharm (by rw [hread]; exact fun h => by cases h) hφ hw h hU hk
    ⟨fun x b z => (hs b).move_nonneg b x z, fun x b => (hs b).move_int b x,
      fun x hx b => ((hs b).move_prob b x hx).le, fun x hx b z hz => (hs b).move_rank b x hx z hz⟩
    (hw.harm_nonneg hO.fits hφ.nonneg hmay hrank)
    (fun x b => integrable_next hO ((hs b).move_int b x) hwt) (fun x _ b => ?_) x
  rw [hread]
  exact le_rfl

omit [Fintype Γ] [CompactSpace J] [Nonempty J] [FirstCountableTopology S]
  [OpensMeasurableSpace S] [MeasurableSingletonClass Y] [Nonempty H] in
open Classical in
/-- **The chance that the play ends in harm, whatever the people do**: the bound of `harm_worst_le`
for a behaviour that chooses by the scores and under which the least chance of harm that the robot
can promise is bounded and measurable.

The result is an inequality.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`, `[Fintype Θ]`,
  `[Fintype C]`, `[Fintype K]`, `D`, `l`, `w`, `[Fintype B]`, `[Fintype A]`, `[Fintype H]`, `m`,
  `Vbar`, `VLbar`, `φ`, `[TopologicalSpace J]`, `[MeasurableSpace S]`, `[BorelSpace Y]`, `hO`,
  `hl'`, `hharm`, `hmay`, `hrank`, `hφ`, `hw`, `h`, `N`, `hwt`, `U`, `hU`, `hk`, `x`: as in
  `harm_least_of`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`: the states form a compact space
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `hread`: the rule reads the least chance of harm that the robot can promise
* `hcont`: they are continuous in the state and the landing
* `hmay1`: they add up to at most 1
* `ν`, `hν0`, `hν1`: with which probabilities the people do each thing, for each state and action of
  the robot

The result is an inequality. -/
theorem harm_worst_of (hO : D.model.Ok) (hl' : l.Nonneg) (hharm : 0 < l.weights.harm)
    (hread : l.harm = .worst) (hmay : ∀ k b x y, 0 ≤ D.may k b x y)
    (hrank : ∀ k b, ∀ x ∉ D.model.terminal, ∀ y,
      D.model.rank x ≤ D.model.rank (D.model.next x y) → D.may k b x y = 0)
    (hcont : ∀ k b, Continuous fun q : S × Y => D.may k b q.1 q.2)
    (hmay1 : ∀ k b, ∀ x ∉ D.model.terminal, ∫ y, D.may k b x y ∂D.model.vol x ≤ 1)
    (hφ : WideOpen.IsBehaviour φ) (hw : D.IsNumbers l id φ w)
    (h : ∀ x ∉ D.model.terminal,
      φ x = expLaw Finset.univ (D.score l id w x ((D.model.under φ).wideQ m Vbar VLbar x)))
    {N : Set S} (hwt : Tame N fun x => w (.harm, x)) {U : ℝ} (hU : 0 ≤ U)
    (hk : D.KeptBy l w m Vbar VLbar φ U) {ν : S → Ar → K → ℝ} (hν0 : ∀ x b k, 0 ≤ ν x b k)
    (hν1 : ∀ x b, ∑ k, ν x b k = 1) (x : S) :
    D.model.along (fun x b z => ∑ k, ν x b k * D.may k b x z) φ
        (fun x => if x ∈ D.harmful then 1 else 0) (fun _ _ => 0) x ≤
      w (.harm, x) + D.model.rank x *
        ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.harm) := by
  have h6 : ∀ k b x, Integrable (D.may k b x) (D.model.vol x) := fun k b x => by
    have := hO.lands.steady.finite x
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont k b).continuousOn
    exact Integrable.of_bound ((hcont k b).comp
      (Continuous.prodMk_right x)).measurable.aestronglyMeasurable M
        (Eventually.of_forall fun z => hM (x, z) (mem_univ _))
  have h7 : ∀ x b, Integrable (fun z => ∑ k, ν x b k * D.may k b x z) (D.model.vol x) :=
    fun x b => integrable_finsetSum _ fun k _ => (h6 k b x).const_mul _
  refine harm_le hO.fits hl' hharm (by rw [hread]; exact fun h => by cases h) hφ hw h hU hk
    ⟨fun x b z => Finset.sum_nonneg fun k _ => mul_nonneg (hν0 x b k) (hmay k b x z), h7,
      fun x hx b => ?_, fun x hx b z hz => Finset.sum_eq_zero fun k _ => by
        rw [hrank k b x hx z hz, mul_zero]⟩
    (hw.harm_nonneg hO.fits hφ.nonneg hmay hrank)
    (fun x b => integrable_next hO (h7 x b) hwt) (fun x hx b => ?_) x
  · rw [integral_finsetSum _ fun k _ => (h6 k b x).const_mul _]
    simp only [integral_const_mul]
    refine (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hmay1 k b x hx)
      (hν0 x b k)).trans (le_of_eq ?_)
    simp only [mul_one, hν1]
  · have h8 : ∀ z, (∑ k, ν x b k * D.may k b x z) * w (.harm, D.model.next x z) =
        ∑ k, ν x b k * (D.may k b x z * w (.harm, D.model.next x z)) := fun z => by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    simp only [h8]
    rw [integral_finsetSum _ fun k _ => (integrable_next hO (h6 k b x) hwt).const_mul _]
    simp only [integral_const_mul]
    rw [hread]
    calc ∑ k, ν x b k * ∫ z, D.may k b x z * w (.harm, D.model.next x z) ∂D.model.vol x
        ≤ ∑ k, ν x b k * D.harmAfter id w x b .worst := Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (Responsibility.le_lmax _ (Finset.mem_toList.2
            (Finset.mem_univ k))) (hν0 x b k)
      _ = D.harmAfter id w x b .worst := by rw [← Finset.sum_mul, hν1, one_mul]

open Classical in
/-- **The chance that the play ends in harm, if the others do what is predicted**, is at most the
least one that the robot can reach, plus the rank times `(α·U + ln n)/b_R`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype C]`, `[Fintype K]`, `[Fintype Γ]`, `[Fintype B]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `w`: the numbers that are found backwards, at each state (implicit)
* `[Fintype A]`: finitely many actions of the players
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`: the robot's behaviour on the continuum; it obeys the rule
* `hD`: the conditions on the data
* `hl`: the conditions on the parameters
* `hl'`: no strength of the rule is negative
* `hharm`: the strength of the limit on harm is positive
* `hread`: the rule reads the least chance of harm if the others do what is predicted
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: these counts are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `hmay`: the chances under what the people do are not negative
* `hw`: they belong to the robot's behaviour
* `U`, `hU`: how much more another action can be worth for the principal, at most; it is not
  negative
* `hk`: at each state where the model goes on some action keeps everything
* `x`: the state

The result is an inequality. -/
theorem harm_least_le (hD : D.Ok) (hl : l.Ok) (hl' : l.Nonneg) (hharm : 0 < l.weights.harm)
    (hread : l.harm = .least) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hmay : ∀ k b x y, 0 ≤ D.may k b x y)
    (hφ : D.Obeys l m Vbar VLbar φ) (hw : D.IsNumbers l id φ w) {U : ℝ} (hU : 0 ≤ U)
    (hk : D.KeptBy l w m Vbar VLbar φ U) (x : S) :
    D.model.along (fun x b => D.model.move b x) φ (fun x => if x ∈ D.harmful then 1 else 0)
        (fun _ _ => 0) x ≤ w (.harm, x) + D.model.rank x *
          ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.harm) := by
  have hO := hD.model.fits
  have h2 := tame_harm hD hl hζ hp hωr hV h1 hVL h0 hφ hw .harm
  obtain ⟨h3, w', hw', h4⟩ := hφ
  have h5 : w' = w := (hw'.eq_more (WideOpen.lowers hO hζ) (lowers_rule hD) m fun _ => 0).trans
    (hw.eq_more (WideOpen.lowers hO hζ) (lowers_rule hD) m fun _ => 0).symm
  subst h5
  exact harm_least_of hD.model hl' hharm hread hmay hD.may_rank h3 hw h4 h2 hU hk x

open Classical in
/-- **The chance that the play ends in harm, whatever the people do**, is at most the least one that
the robot can promise, plus the rank times `(α·U + ln n)/b_R`. The probabilities of what the people
do may depend on the state and on the robot's action.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `Θ`, `Γ`, `B`, `C`, `K`, `[MeasurableSpace Y]`: as in
  `WideProposal` (all but the instance implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `[Fintype Θ]`, `[Fintype C]`, `[Fintype K]`, `[Fintype Γ]`, `[Fintype B]`: finitely many types of
  the principal, goals, things that the overseer can do, outcomes, and things that the people may do
* `D`: the data of the rule (implicit)
* `l`: the parameters of the rule (implicit)
* `w`: the numbers that are found backwards, at each state (implicit)
* `[Fintype A]`: finitely many actions of the players
* `m`: the parameters of the metric (implicit)
* `Vbar`: the counts of the players where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `φ`, `hφ`: the robot's behaviour on the continuum; it obeys the rule
* `hD`: the conditions on the data
* `hl`: the conditions on the parameters
* `hl'`: no strength of the rule is negative
* `hharm`: the strength of the limit on harm is positive
* `hread`: the rule reads the least chance of harm that the robot can promise
* `hζ`: `ζ` is positive
* `hp`: `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts of the players where the model ends are continuous
* `h1`: these counts are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: these numbers are positive
* `hmay`: the chances under what the people do are not negative
* `hmay1`: they add up to at most 1
* `hw`: they belong to the robot's behaviour
* `U`, `hU`: how much more another action can be worth for the principal, at most; it is not
  negative
* `hk`: at each state where the model goes on some action keeps everything
* `ν`, `hν0`, `hν1`: with which probabilities the people do each thing, for each state and action of
  the robot
* `x`: the state

The result is an inequality. -/
theorem harm_worst_le (hD : D.Ok) (hl : l.Ok) (hl' : l.Nonneg) (hharm : 0 < l.weights.harm)
    (hread : l.harm = .worst) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (hVL : Continuous VLbar)
    (h0 : ∀ x, 0 < VLbar x) (hmay : ∀ k b x y, 0 ≤ D.may k b x y)
    (hmay1 : ∀ k b, ∀ x ∉ D.model.terminal, ∫ y, D.may k b x y ∂D.model.vol x ≤ 1)
    (hφ : D.Obeys l m Vbar VLbar φ) (hw : D.IsNumbers l id φ w) {U : ℝ} (hU : 0 ≤ U)
    (hk : D.KeptBy l w m Vbar VLbar φ U) {ν : S → Ar → K → ℝ} (hν0 : ∀ x b k, 0 ≤ ν x b k)
    (hν1 : ∀ x b, ∑ k, ν x b k = 1) (x : S) :
    D.model.along (fun x b z => ∑ k, ν x b k * D.may k b x z) φ
        (fun x => if x ∈ D.harmful then 1 else 0) (fun _ _ => 0) x ≤
      w (.harm, x) + D.model.rank x *
        ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.harm) := by
  have hO := hD.model.fits
  have h2 := tame_harm hD hl hζ hp hωr hV h1 hVL h0 hφ hw .harm
  obtain ⟨h3, w', hw', h4⟩ := hφ
  have h5 : w' = w := (hw'.eq_more (WideOpen.lowers hO hζ) (lowers_rule hD) m fun _ => 0).trans
    (hw.eq_more (WideOpen.lowers hO hζ) (lowers_rule hD) m fun _ => 0).symm
  subst h5
  exact harm_worst_of hD.model hl' hharm hread hmay hD.may_rank hD.may_cont hmay1 h3 hw h4 h2 hU hk
    hν0 hν1 x

end Harm

end WideProposal

end SafeAgents

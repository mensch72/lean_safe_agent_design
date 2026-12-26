import Trial.Power.EndlessAxioms

/-!
# Trial: the axioms characterise the complete metric also where plays never end

**Theorem** (`endless_iff`): a power metric with values that may be infinite meets the axioms
`EndlessAxioms` of `EndlessAxioms.lean`, with the yardstick `p₀ > 0`, if and only if it has the
values of the note's metric `endlessMetric n p₀` for some choice `n` of the six numbers, with the
signs of `Numbers.Ok`.

* `endlessMetric_extends`: where every play ends the note's metric has its usual values.
* `endlessMetric_limitOfCuts`: elsewhere its values are the limits of those for cut plays, for
  long-term power where time runs on.
* `EndlessMetric.same_of_limits`: a metric is determined by its values where every play ends, if it
  is the limit of cut plays.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Filter Topology WholeLow WholeMetric Endless
open scoped ENNReal

variable {H A Ar ι : Type} {St : ι → Type}

/-! ### Where every play ends -/

namespace Hierarchy

variable {Hy : Hierarchy ℝ RandTime H A Ar ι St} {Vbar : H → Sit ι St → ℝ}

/-- A hierarchy with sound data whose plays end is in the class of the metric for such plays.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `he`: every play ends
* `hs`, `hV`: `Hy.Sound`; `∀ (h : H) (s : Sit ι St), 1 ≤ Vbar h s`
* `Hy`: the hierarchy (implicit), with `he`: every play ends, and `hs`: its data are sound
* `Vbar`: the counts at the edge (implicit), with `hV`: they are at least 1

The result is `TimeClass`. -/
theorem Ends.timeClass (he : Hy.Ends) (hs : Hy.Sound) (hV : ∀ h s, 1 ≤ Vbar h s) :
    TimeClass ι St Hy Vbar := ⟨he.1, hs, he.2, hV⟩

/-- What a step adds to the count of powerlessness is not negative.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hs`: `Hy.Sound`
* `low`, `VLbar`, `tw`: the lack of power now, the values at the edge and the weight of the present
  (implicit)
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `h0`, `ht`, `hb`: these three are not negative
* `s`: the situation

The result is the inequality. -/
theorem lowConst_nonneg {low VLbar : Sit ι St → ℝ} {tw : RandTime → ℝ} (hs : Hy.Sound)
    (h0 : ∀ s, 0 ≤ low s) (ht : ∀ d, 0 ≤ tw d) (hb : ∀ s, 0 ≤ VLbar s) (s : Sit ι St) :
    0 ≤ Hy.lowConst low tw VLbar s := by
  unfold lowConst
  split_ifs with h1 h2
  · exact le_rfl
  · exact hb s
  · refine mul_nonneg (h0 s) ?_
    rcases s with _ | ⟨⟨i, x⟩, up⟩
    · exact le_rfl
    · have hx : (Hy.model i).terminal x = false := Bool.eq_false_iff.2 h2
      exact Meas.expect_nonneg ((hs.model i).move_prob x hx).1 fun m _ => ht m.1

/-- Where every play ends the count of powerlessness is positive, if the values at the edge are.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hs`, `hκ`, `hω`: `Hy.Sound`; `0 ≤ κ`; `0 ≤ ω`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `he`: every play ends
* `low`, `VLbar`: the lack of power now and the values at the edge (implicit)
* `κ`, `ω`: the unit and the discount rate (implicit), with `hκ`, `hω`: they are not negative
* `h0`, `hb`: the lack of power now is not negative, and the values at the edge are positive
* `s`: the situation

The result is the inequality. -/
theorem Sound.lowCount_pos (hs : Hy.Sound) (he : Hy.Ends) {low VLbar : Sit ι St → ℝ}
    {κ ω : ℝ} (hκ : 0 ≤ κ) (hω : 0 ≤ ω) (h0 : ∀ s, 0 ≤ low s) (hb : ∀ s, 0 < VLbar s)
    (s : Sit ι St) :
    0 < Hy.lowCount low (fun d => κ * (1 - RandTime.disc ω d)) (RandTime.disc ω) VLbar s := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | some μ =>
      rw [Hy.lowCount_hand he.1.hand he.2 _ _ _ _ hμ]
      exact expect_pos_on (hs.hand_prob hμ) fun s' hs' =>
        ih _ (hn ▸ he.1.hand s μ hμ s' hs') s' rfl
    | none =>
      cases ha : Hy.atEdge s with
      | true =>
        rw [Hy.lowCount_edge _ _ _ _ hμ ha]
        exact hb s
      | false =>
        rcases s with _ | ⟨⟨i, x⟩, up⟩
        · exact absurd ha (by simp [atEdge])
        · have hx : (Hy.model i).terminal x = false := ha
          rw [Hy.lowCount_move he.1.hand he.2 _ _ _ _ hμ hx]
          refine expect_pos_on ((hs.model i).move_prob x hx) fun m hm => ?_
          have h1 := RandTime.disc_mem hω m.1
          refine add_pos_of_nonneg_of_pos (mul_nonneg (h0 _) (mul_nonneg hκ (sub_nonneg.2 h1.2)))
            (mul_pos h1.1 (ih _ (hn ▸ he.2 i x up hμ hx m hm) _ rfl))

end Hierarchy

variable {Hy : Hierarchy ℝ RandTime H A Ar ι St} {Vbar : H → Sit ι St → ℝ}

namespace TimeClass

variable (hC : TimeClass ι St Hy Vbar) {n : Numbers} (hn : n.Ok) {p₀ : ℝ} (hp : 0 < p₀)
include hC hn hp

/-- Where every play ends the count is that of the note.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hC`, `hn`, `hp`: `TimeClass ι St Hy Vbar`; `n.Ok`; `0 < p₀`
* `Hy`, `Vbar`: the hierarchy and the counts at its edge (implicit), with `hC`: they are in the
  class, so every play ends
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `h`, `s`: the player and the situation

The result is the equation. -/
theorem endCount_eq (h : H) (s : Sit ι St) : Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s =
    ENNReal.ofReal (Hy.count (termReal n.ζ) p₀ (RandTime.disc n.ωH) Vbar h s) :=
  iSup_ofReal_of_ge (hC.sound.cutCount_mono (termReal_nonneg' n.ζ) hp.le
    (fun d => (RandTime.disc_mem hn.ωH_nonneg d).1.le) (hC.one_le h) h s) (N := Hy.rank s + 1)
    fun k hk => Hierarchy.cutCount_eq_count hC.lawful.hand hC.lawful.way _ _ _ Vbar h k s (by omega)

/-- Where every play ends the power of a player is that of the note.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hC`, `hn`, `hp`: `TimeClass ι St Hy Vbar`; `n.Ok`; `0 < p₀`
* `Hy`, `Vbar`: the hierarchy and the counts at its edge (implicit), with `hC`: they are in the
  class, so every play ends
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `h`, `s`: the player and the situation

The result is the equation. -/
theorem bits_endCount (h : H) (s : Sit ι St) :
    bits (1 / n.ζ) (Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s) =
      (levelI n.ζ (Hy.count (termReal n.ζ) p₀ (RandTime.disc n.ωH) Vbar h s) : EReal) := by
  rw [hC.endCount_eq hn hp]
  exact bits_levelI _ (zero_lt_one.trans_le (hC.one_le_count n.ζ hn.ωH_nonneg hp.le h s))

/-- Where every play ends the power of all is that of the note.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hC`, `hn`, `hp`: `TimeClass ι St Hy Vbar`; `n.Ok`; `0 < p₀`
* `Hy`, `Vbar`: the hierarchy and the counts at its edge (implicit), with `hC`: they are in the
  class, so every play ends
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `s`: the situation

The result is the equation. -/
theorem powerAll_eq [Fintype H] [Nonempty H] (s : Sit ι St) :
    powerAll n.ξ Hy.humans (fun h => bits (1 / n.ζ) (Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s)) =
      (levelP n.ξ Hy.humans fun h =>
        levelI n.ζ (Hy.count (termReal n.ζ) p₀ (RandTime.disc n.ωH) Vbar h s) : ℝ) := by
  simp only [hC.bits_endCount hn hp]
  exact powerAll_coe _ hC.sound.humans_pos _

/-- Where every play ends the count of powerlessness is that of the note.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hC`, `hn`, `hp`: `TimeClass ι St Hy Vbar`; `n.Ok`; `0 < p₀`
* `Hy`, `Vbar`: the hierarchy and the counts at its edge (implicit), with `hC`: they are in the
  class, so every play ends
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `Lbar`: long-term power at the edge
* `s`: the situation

The result is the equation. -/
theorem endLow_eq [Fintype H] [Nonempty H] (Lbar : Sit ι St → ℝ) (s : Sit ι St) :
    Hy.endLow n.η n.κ n.ωr (fun s => powerAll n.ξ Hy.humans fun h =>
      bits (1 / n.ζ) (Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s)) Lbar s =
      ENNReal.ofReal (Hy.lowCount (fun s => lowOf n.η (levelP n.ξ Hy.humans fun h =>
        levelI n.ζ (Hy.count (termReal n.ζ) p₀ (RandTime.disc n.ωH) Vbar h s)))
        (fun d => n.κ * (1 - RandTime.disc n.ωr d)) (RandTime.disc n.ωr)
        (fun s => lowOf n.η (Lbar s)) s) := by
  have hr := fun d => RandTime.disc_mem hn.ωr_pos.le d
  have e : (fun s => (lack n.η (powerAll n.ξ Hy.humans fun h =>
      bits (1 / n.ζ) (Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s))).toReal) =
      fun s => lowOf n.η (levelP n.ξ Hy.humans fun h =>
        levelI n.ζ (Hy.count (termReal n.ζ) p₀ (RandTime.disc n.ωH) Vbar h s)) := funext fun s => by
    rw [hC.powerAll_eq hn hp, lack_coe, ENNReal.toReal_ofReal (lowOf_pos _ _).le]
  unfold Hierarchy.endLow
  rw [e]
  have hk := hC.sound.lowKern_subProb (fun d => (hr d).1.le) (fun d => (hr d).2)
  refine iSup_ofReal_of_ge (iter_mono (k := Hy.lowKern (RandTime.disc n.ωr))
    (fun s => (hk s).1) (fun _ _ => rfl) (fun s => ?_) s) (N := Hy.rank s + 1)
    fun k hk => Hierarchy.cutLow_eq_lowCount hC.lawful.hand hC.flow _ _ _ _ _ k s (by omega)
  refine add_nonneg (Hierarchy.lowConst_nonneg hC.sound (fun s => (lowOf_pos _ _).le)
    (fun d => mul_nonneg hn.κ_pos.le (sub_nonneg.2 (hr d).2)) (fun s => (lowOf_pos _ _).le) s) ?_
  exact Meas.expect_nonneg (hk s).1 fun _ _ => le_rfl

end TimeClass

/-- **Where every play ends the metric has the values of the note's metric** `timeMetric`.

* `hn`, `hp`: `n.Ok`; `0 < p₀`
* `A`, `Ar`: the actions of the players and of the robot (implicit)
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive

The result is `EndlessMetric.Extends`. -/
theorem endlessMetric_extends {n : Numbers} (hn : n.Ok) {p₀ : ℝ} (hp : 0 < p₀) :
    (endlessMetric n p₀ : EndlessMetric A Ar).Extends (timeMetric n p₀) := by
  intro H _ _ ι St Hy Vbar hC s
  refine ⟨fun h => hC.endCount_eq hn hp h s, fun h => hC.bits_endCount hn hp h s,
    hC.powerAll_eq hn hp s, fun Lbar => ?_⟩
  refine (congrArg (bits (-(1 / n.η))) (hC.endLow_eq hn hp Lbar s)).trans (bits_levelL _ ?_)
  exact hC.sound.lowCount_pos ⟨hC.lawful, hC.flow⟩ hn.κ_pos.le hn.ωr_pos.le
    (fun s => (lowOf_pos _ _).le) (fun s => lowOf_pos _ _) s

/-! ### The limits -/

namespace Hierarchy

/-- The count of the situation with `k` steps to go is the count after `k` steps. (The empty
situation has the counter 1 for every `k`, but no step changes its value.)

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hk`: `1 ≤ k`
* `Hy`: the hierarchy (implicit)
* `term`: the term of a waypoint, a function of its volume and its capability
* `p₀`: the yardstick of volumes
* `disc`: the discount factor of a time
* `Vb`: the counts at the edge
* `h`: the player
* `k`: the number of steps (implicit), with `hk`: it is at least 1
* `s`: the situation

The result is the equation. -/
theorem cutCount_start (term : ℝ → ℝ → ℝ) (p₀ : ℝ) (disc : RandTime → ℝ) (Vb : Sit ι St → ℝ) (h : H)
    {k : ℕ} (hk : 1 ≤ k) (s : Sit ι St) :
    Hy.cutCount term p₀ disc Vb h (cutLeft (cutStart k s)) s =
      Hy.cutCount term p₀ disc Vb h k s := by
  rcases s with _ | ⟨ix, up⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact (Hy.countStep_edge term p₀ disc Vb h _ rfl rfl).trans
      (Hy.countStep_edge term p₀ disc Vb h _ rfl rfl).symm
  · rw [cutLeft_start k (List.cons_ne_nil _ _)]

/-- The same for the count of powerlessness.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hk`: `1 ≤ k`
* `Hy`: the hierarchy (implicit)
* `low`: the lack of power now, for each number of steps left
* `tw`, `disc`: the weight of the present and the discount factor
* `Vb`, `b`: the values at the edge and at the cut
* `k`: the number of steps (implicit), with `hk`: it is at least 1
* `s`: the situation

The result is the equation. -/
theorem cutLow_start (low : ℕ → Sit ι St → ℝ) (tw disc : RandTime → ℝ) (Vb : Sit ι St → ℝ) (b : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (s : Sit ι St) :
    Hy.cutLow low tw disc Vb b (cutLeft (cutStart k s)) s = Hy.cutLow low tw disc Vb b k s := by
  rcases s with _ | ⟨ix, up⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact (Hy.lowStep_edge _ tw disc Vb _ rfl rfl).trans
      (Hy.lowStep_edge _ tw disc Vb _ rfl rfl).symm
  · rw [cutLeft_start k (List.cons_ne_nil _ _)]

variable (Hy) in
/-- **The lack of power of all now in a play that is cut after `k` steps**, `2^(-η P)`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `Hy`: the hierarchy
* `n`: the six numbers
* `p₀`: the yardstick of volumes
* `Vbar`: the counts at the edge
* `k`: the number of steps
* `s`: the situation

The result is a real. -/
noncomputable def lackCut [Fintype H] (n : Numbers) (p₀ : ℝ) (Vbar : H → Sit ι St → ℝ) (k : ℕ)
    (s : Sit ι St) : ℝ :=
  lowOf n.η (levelP n.ξ Hy.humans fun h =>
    levelI n.ζ (Hy.cutCount (termReal n.ζ) p₀ (RandTime.disc n.ωH) (Vbar h) h k s))

end Hierarchy

section Limits

variable (hs : Hy.Sound) (hV : ∀ h s, 1 ≤ Vbar h s) {n : Numbers} (hn : n.Ok) {p₀ : ℝ} (hp : 0 < p₀)
include hs hV hn hp

/-- The count of a cut play is at least 1.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hs`, `hV`, `hn`, `hp`: `Hy.Sound`; `∀ (h : H) (s : Sit ι St), 1 ≤ Vbar h s`; `n.Ok`; `0 < p₀`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `Vbar`: the counts at the edge (implicit), with `hV`: they are at least 1
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `h`: the player
* `k`: the number of steps
* `s`: the situation

The result is the inequality. -/
theorem one_le_cutCount' (h : H) (k : ℕ) (s : Sit ι St) :
    1 ≤ Hy.cutCount (termReal n.ζ) p₀ (RandTime.disc n.ωH) (Vbar h) h k s :=
  hs.one_le_cutCount (termReal_nonneg' n.ζ) hp.le
    (fun d => (RandTime.disc_mem hn.ωH_nonneg d).1.le) (hV h) h k s

/-- **The counts of the cut plays converge to the count.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hs`, `hV`, `hn`, `hp`: `Hy.Sound`; `∀ (h : H) (s : Sit ι St), 1 ≤ Vbar h s`; `n.Ok`; `0 < p₀`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `Vbar`: the counts at the edge (implicit), with `hV`: they are at least 1
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `h`, `s`: the player and the situation

The result is the limit, in `[0, ∞]`. -/
theorem tendsto_cutCount (h : H) (s : Sit ι St) : Tendsto (fun k => ENNReal.ofReal
    (Hy.cutCount (termReal n.ζ) p₀ (RandTime.disc n.ωH) (Vbar h) h k s)) atTop
      (𝓝 (Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s)) :=
  tendsto_atTop_iSup fun _ _ hij => ENNReal.ofReal_le_ofReal
    (hs.cutCount_mono (termReal_nonneg' n.ζ) hp.le
      (fun d => (RandTime.disc_mem hn.ωH_nonneg d).1.le) (hV h) h s hij)

/-- The lack of power of all in a cut play is at most what it is if nobody has any power.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hs`, `hV`, `hn`, `hp`: `Hy.Sound`; `∀ (h : H) (s : Sit ι St), 1 ≤ Vbar h s`; `n.Ok`; `0 < p₀`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `Vbar`: the counts at the edge (implicit), with `hV`: they are at least 1
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `k`: the number of steps
* `s`: the situation

The result is the inequality. -/
theorem lackCut_le [Fintype H] [Nonempty H] (k : ℕ) (s : Sit ι St) :
    Hy.lackCut n p₀ Vbar k s ≤ lowOf n.η (0 - 1 / n.ξ * Real.logb 2 (∑ h, Hy.humans h)) :=
  lowOf_levelP_le hn.ξ_pos hn.η_pos hs.humans_pos fun h =>
    mul_nonneg (one_div_pos.2 hn.ζ_pos).le
      (Real.logb_nonneg one_lt_two (one_le_cutCount' hs hV hn hp h k s))

/-- The lacks of power of all in the cut plays converge to the lack of power of all.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hs`, `hV`, `hn`, `hp`: `Hy.Sound`; `∀ (h : H) (s : Sit ι St), 1 ≤ Vbar h s`; `n.Ok`; `0 < p₀`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `Vbar`: the counts at the edge (implicit), with `hV`: they are at least 1
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `s`: the situation

The result is the limit, in `[0, ∞]`. -/
theorem tendsto_ofReal_lackCut [Fintype H] [Nonempty H] (s : Sit ι St) :
    Tendsto (fun k => ENNReal.ofReal (Hy.lackCut n p₀ Vbar k s)) atTop
      (𝓝 (lack n.η (powerAll n.ξ Hy.humans fun h =>
        bits (1 / n.ζ) (Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s)))) := by
  have h1 : Tendsto (fun k => lack n.η (powerAll n.ξ Hy.humans fun h => bits (1 / n.ζ)
      (ENNReal.ofReal (Hy.cutCount (termReal n.ζ) p₀ (RandTime.disc n.ωH) (Vbar h) h k s)))) atTop
      (𝓝 (lack n.η (powerAll n.ξ Hy.humans fun h =>
        bits (1 / n.ζ) (Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s)))) :=
    ((continuous_lack _).tendsto _).comp (tendsto_powerAll _ _ fun h =>
      ((continuous_bits _).tendsto _).comp (tendsto_cutCount hs hV hn hp h s))
  have h2 : ∀ k, lack n.η (powerAll n.ξ Hy.humans fun h => bits (1 / n.ζ)
      (ENNReal.ofReal (Hy.cutCount (termReal n.ζ) p₀ (RandTime.disc n.ωH) (Vbar h) h k s))) =
      ENNReal.ofReal (Hy.lackCut n p₀ Vbar k s) := fun k => by
    have h3 : ∀ h, bits (1 / n.ζ) (ENNReal.ofReal
        (Hy.cutCount (termReal n.ζ) p₀ (RandTime.disc n.ωH) (Vbar h) h k s)) = _ := fun h =>
      bits_levelI n.ζ (zero_lt_one.trans_le (one_le_cutCount' hs hV hn hp h k s))
    simp only [h3]
    rw [powerAll_coe _ hs.humans_pos, lack_coe]
    rfl
  simp only [h2] at h1
  exact h1

/-- The lack of power of all is at most what it is if nobody has any power, so it is finite.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hs`, `hV`, `hn`, `hp`: `Hy.Sound`; `∀ (h : H) (s : Sit ι St), 1 ≤ Vbar h s`; `n.Ok`; `0 < p₀`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `Vbar`: the counts at the edge (implicit), with `hV`: they are at least 1
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `s`: the situation

The result is the inequality. -/
theorem lack_power_le [Fintype H] [Nonempty H] (s : Sit ι St) :
    lack n.η (powerAll n.ξ Hy.humans fun h =>
      bits (1 / n.ζ) (Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s)) ≤
        ENNReal.ofReal (lowOf n.η (0 - 1 / n.ξ * Real.logb 2 (∑ h, Hy.humans h))) :=
  le_of_tendsto' (tendsto_ofReal_lackCut hs hV hn hp s) fun k =>
    ENNReal.ofReal_le_ofReal (lackCut_le hs hV hn hp k s)

/-- The same limit in the real numbers.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hs`, `hV`, `hn`, `hp`: `Hy.Sound`; `∀ (h : H) (s : Sit ι St), 1 ≤ Vbar h s`; `n.Ok`; `0 < p₀`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `Vbar`: the counts at the edge (implicit), with `hV`: they are at least 1
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `s`: the situation

The result is the limit. -/
theorem tendsto_lackCut [Fintype H] [Nonempty H] (s : Sit ι St) :
    Tendsto (fun k => Hy.lackCut n p₀ Vbar k s) atTop
      (𝓝 (lack n.η (powerAll n.ξ Hy.humans fun h =>
        bits (1 / n.ζ) (Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s))).toReal) := by
  have h4 := lack_power_le hs hV hn hp s
  refine ((ENNReal.tendsto_toReal (h4.trans_lt ENNReal.ofReal_lt_top).ne).comp
    (tendsto_ofReal_lackCut hs hV hn hp s)).congr fun k => ?_
  exact ENNReal.toReal_ofReal (lowOf_pos _ _).le

/-- **The count of powerlessness on the cut hierarchy** is its value after as many steps of the
recursion as there are to go.

* `H`, `A`, `Ar`, `ι`: the players, the players' actions, the robot's actions, the names of the
  models (implicit)
* `[Fintype H]`, `[Nonempty H]`, `[∀ (i : ι), Nonempty (St i)]`: `H` is finite; `H` is not empty;
  each `St i` is not empty
* `hs`, `hV`, `hn`, `hp`: `Hy.Sound`; `∀ (h : H) (s : Sit ι St), 1 ≤ Vbar h s`; `n.Ok`; `0 < p₀`
* `hk`: `1 ≤ k`
* `Hy`: the hierarchy (implicit), with `hs`: its data are sound
* `Vbar`: the counts at the edge (implicit), with `hV`: they are at least 1
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `St`: the states of each model, with at least one state in each
* `Lbar`, `b`: long-term power at the edge and at the cut
* `k`: the number of steps (implicit), with `hk`: it is at least 1
* `s`: the situation

The result is the equation. -/
theorem endLow_cut [Fintype H] [Nonempty H] [∀ i, Nonempty (St i)] (Lbar : Sit ι St → ℝ) (b : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (s : Sit ι St) :
    Hy.cut.endLow n.η n.κ n.ωr (fun s => powerAll n.ξ Hy.cut.humans fun h =>
      bits (1 / n.ζ) (Hy.cut.endCount n.ζ p₀ n.ωH (cutEdge 1 (Vbar h)) h s)) (cutEdge b Lbar)
      (cutStart k s) =
      ENNReal.ofReal (Hy.cutLow (Hy.lackCut n p₀ Vbar) (fun d => n.κ * (1 - RandTime.disc n.ωr d))
        (RandTime.disc n.ωr) (fun s => lowOf n.η (Lbar s)) (lowOf n.η b) k s) := by
  refine ((cut_timeClass hs hV).endLow_eq hn hp (cutEdge b Lbar) (cutStart k s)).trans ?_
  have e1 : (fun s => lowOf n.η (cutEdge b Lbar s)) =
      cutEdge (lowOf n.η b) fun s => lowOf n.η (Lbar s) := funext fun s => by
    unfold cutEdge
    split_ifs <;> rfl
  have e2 := Hy.lowCount_cut (low := Hy.lackCut n p₀ Vbar)
    (low' := fun s => lowOf n.η (levelP n.ξ Hy.cut.humans fun h => levelI n.ζ
      (Hy.cut.count (termReal n.ζ) p₀ (RandTime.disc n.ωH) (fun h => cutEdge 1 (Vbar h)) h s)))
    (fun s => by simp only [Hy.count_cut]; rfl)
    (fun d => n.κ * (1 - RandTime.disc n.ωr d)) (RandTime.disc n.ωr)
    (fun s => lowOf n.η (Lbar s)) (lowOf n.η b) (cutStart k s)
  rw [e1, e2, cutErase_start, Hierarchy.cutLow_start _ _ _ _ _ hk]

end Limits

/-- **The values of the note's metric are the limits of those for cut plays.**

* `hn`, `hp`: `n.Ok`; `0 < p₀`
* `A`, `Ar`: the actions of the players and of the robot (implicit)
* `n`: the six numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive

The result is `EndlessMetric.LimitOfCuts`. -/
theorem endlessMetric_limitOfCuts {n : Numbers} (hn : n.Ok) {p₀ : ℝ} (hp : 0 < p₀) :
    (endlessMetric n p₀ : EndlessMetric A Ar).LimitOfCuts := by
  intro H _ _ ι St _ Hy Vbar hs hV s
  have hcV : ∀ h, Tendsto (fun k => Hy.cut.endCount n.ζ p₀ n.ωH (cutEdge 1 (Vbar h)) h
      (cutStart k s)) atTop (𝓝 (Hy.endCount n.ζ p₀ n.ωH (Vbar h) h s)) := fun h => by
    refine (tendsto_cutCount hs hV hn hp h s).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    refine Eq.symm (((cut_timeClass hs hV).endCount_eq hn hp h (cutStart k s)).trans ?_)
    rw [Hy.count_cut, cutErase_start, Hierarchy.cutCount_start _ _ _ _ _ hk]
  have hcI := fun h => ((continuous_bits (1 / n.ζ)).tendsto _).comp (hcV h)
  refine ⟨hcV, hcI, tendsto_powerAll n.ξ Hy.humans hcI, fun Lbar B hr hB b => ?_⟩
  refine ((continuous_bits (-(1 / n.η))).tendsto _).comp ?_
  have hm := fun d => RandTime.disc_mem hn.ωr_pos.le d
  set C₁ : ℝ := lowOf n.η (0 - 1 / n.ξ * Real.logb 2 (∑ h, Hy.humans h))
  have hlow : ∀ {x y : ℝ}, x ≤ y → lowOf n.η y ≤ lowOf n.η x := fun h =>
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (neg_le_neg (mul_le_mul_of_nonneg_left h hn.η_pos.le))
  have h1 := hs.tendsto_cutLow (disc := RandTime.disc n.ωr) (κ := n.κ)
    (C := max (n.κ * C₁) (max (lowOf n.η B) (lowOf n.η b))) (b := lowOf n.η b)
    (low := Hy.lackCut n p₀ Vbar) (VLbar := fun s => lowOf n.η (Lbar s))
    (fun d => (hm d).1.le) (fun d => (hm d).2) (hr n.ωr hn.ωr_pos) hn.κ_pos.le
    (tendsto_lackCut hs hV hn hp) (fun _ _ => (lowOf_pos _ _).le)
    (fun k s => (mul_le_mul_of_nonneg_left (lackCut_le hs hV hn hp k s) hn.κ_pos.le).trans
      (le_max_left _ _))
    (fun _ => (lowOf_pos _ _).le)
    (fun s => (hlow (hB s)).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (lowOf_pos _ _).le ((le_max_right _ _).trans (le_max_right _ _)) s
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (endLow_cut hs hV hn hp Lbar b hk s).symm

/-! ### The theorem -/

/-- **The values where every play ends determine all others**: two metrics that are limits of cut
plays, and agree where every play ends, have the same values.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `h₀`: `M₀.Same M₀'`
* `M`, `M'`: the two metrics (implicit)
* `M₀`, `M₀'`: their values where every play ends (implicit), with `h₀`: they are the same
* `h`, `h'`: the two metrics extend them
* `hl`, `hl'`: the two metrics are limits of cut plays

The result is `EndlessMetric.Same`. -/
theorem EndlessMetric.same_of_limits {M M' : EndlessMetric A Ar} {M₀ M₀' : TimeMetric A Ar}
    (h₀ : M₀.Same M₀') (h : M.Extends M₀) (h' : M'.Extends M₀') (hl : M.LimitOfCuts)
    (hl' : M'.LimitOfCuts) : M.Same M' := by
  have key : ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ RandTime H A Ar ι St) (Vbar : H → Sit ι St → ℝ), TimeClass ι St Hy Vbar →
      ∀ s, (∀ h, M.V H ι St Hy Vbar h s = M'.V H ι St Hy Vbar h s) ∧
        (∀ h, M.I H ι St Hy Vbar h s = M'.I H ι St Hy Vbar h s) ∧
        M.P H ι St Hy Vbar s = M'.P H ι St Hy Vbar s ∧
        ∀ Lbar, M.L H ι St Hy Vbar Lbar s = M'.L H ι St Hy Vbar Lbar s := by
    intro H _ _ ι St Hy Vbar hC s
    obtain ⟨a, b, c, d⟩ := h H ι St Hy Vbar hC s
    obtain ⟨a', b', c', d'⟩ := h' H ι St Hy Vbar hC s
    obtain ⟨e1, e2, e3, e4⟩ := h₀ H ι St Hy Vbar hC
    exact ⟨fun h => by rw [a, a', e1], fun h => by rw [b, b', e2], by rw [c, c', e3],
      fun Lbar => by rw [d, d', e4]⟩
  intro H _ _ ι St Hy Vbar hs hV hc s
  by_cases he : Hy.Ends
  · obtain ⟨a, b, c, d⟩ := key H ι St Hy Vbar (he.timeClass hs hV) s
    exact ⟨a, b, c, fun Lbar _ => d Lbar⟩
  · have hc := hc.resolve_right he
    have hC := cut_timeClass hs hV
    obtain ⟨a, b, c, d⟩ := hl H ι St Hy Vbar hs hV s
    obtain ⟨a', b', c', d'⟩ := hl' H ι St Hy Vbar hs hV s
    have hk := fun k => key H ι _ Hy.cut _ hC (cutStart k s)
    refine ⟨fun h => ?_, fun h => ?_, ?_, fun Lbar hL => ?_⟩
    · exact tendsto_nhds_unique (a h) ((a' h).congr fun k => ((hk k).1 h).symm)
    · exact tendsto_nhds_unique (b h) ((b' h).congr fun k => ((hk k).2.1 h).symm)
    · exact tendsto_nhds_unique c (c'.congr fun k => (hk k).2.2.1.symm)
    · obtain ⟨hr, B, hB⟩ := hL.resolve_left he
      exact tendsto_nhds_unique (d Lbar B hr hB 0)
        ((d' Lbar B hr hB 0).congr fun k => ((hk k).2.2.2 _).symm)

/-- **The characterisation of the complete metric where plays may never end.**

* `hp`: `0 < p₀`
* `A`, `Ar`: the actions of the players and of the robot (implicit)
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `M`: the metric

The result is the equivalence: `M` meets the axioms if and only if it has the values of the note's
metric for some choice of the six numbers with their signs. -/
theorem endless_iff {p₀ : ℝ} (hp : 0 < p₀) (M : EndlessMetric A Ar) :
    EndlessAxioms M p₀ ↔ ∃ n : Numbers, n.Ok ∧ M.Same (endlessMetric n p₀) := by
  constructor
  · rintro ⟨⟨M₀, h₀, he⟩, hl⟩
    obtain ⟨n, hn, hs⟩ := (timeMetricAxioms_iff hp M₀).1 h₀
    exact ⟨n, hn, EndlessMetric.same_of_limits hs he (endlessMetric_extends hn hp) hl
      (endlessMetric_limitOfCuts hn hp)⟩
  · rintro ⟨n, hn, hs⟩
    refine ⟨⟨timeMetric n p₀, timeMetric_axioms hn hp, fun H _ _ ι St Hy Vbar hC s => ?_⟩, ?_⟩
    · obtain ⟨a, b, c, d⟩ := hs H ι St Hy Vbar hC.sound hC.one_le (Or.inr ⟨hC.lawful, hC.flow⟩) s
      obtain ⟨a', b', c', d'⟩ := endlessMetric_extends (A := A) (Ar := Ar) hn hp H ι St Hy Vbar hC s
      exact ⟨fun h => (a h).trans (a' h), fun h => (b h).trans (b' h), c.trans c',
        fun Lbar => (d Lbar (Or.inl ⟨hC.lawful, hC.flow⟩)).trans (d' Lbar)⟩
    · intro H _ _ ι St _ Hy Vbar hsd hV s
      have hC := cut_timeClass hsd hV
      obtain ⟨a, b, c, d⟩ := hs H ι St Hy Vbar hsd hV (Or.inl inferInstance) s
      have hk := fun k => hs H ι _ Hy.cut _ hC.sound hC.one_le (Or.inr ⟨hC.lawful, hC.flow⟩)
        (cutStart k s)
      obtain ⟨a', b', c', d'⟩ := endlessMetric_limitOfCuts (A := A) (Ar := Ar) hn hp H ι St Hy Vbar
        hsd hV s
      refine ⟨fun h => ?_, fun h => ?_, ?_, fun Lbar B hr hB b₁ => ?_⟩
      · rw [a h]
        exact (a' h).congr fun k => ((hk k).1 h).symm
      · rw [b h]
        exact (b' h).congr fun k => ((hk k).2.1 h).symm
      · rw [c]
        exact c'.congr fun k => (hk k).2.2.1.symm
      · rw [d Lbar (Or.inr ⟨hr, B, hB⟩)]
        exact (d' Lbar B hr hB b₁).congr fun k =>
          ((hk k).2.2.2 _ (Or.inl ⟨hC.lawful, hC.flow⟩)).symm

end SafeAgents

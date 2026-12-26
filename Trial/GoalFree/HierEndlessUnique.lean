import Trial.GoalFree.HierEndless

/-!
# Trial: the axioms without goals where plays may never end: one choice of the six numbers

* `hierEndless_iff_unique`: a metric on hierarchies whose plays may never end, with prospects at the
  edge, meets the axioms without goals if and only if there is **exactly one** choice of the six
  numbers for which it has the values of the note's metric.

The numbers are found on hierarchies whose plays end after one move, with prospects at the edge at
which one can stay (`SameNow`):

* two outcomes of volume 1 that come at once have the count 2, so one human has the power `1/ζ`;
* one outcome of volume 1 now, or one after the time 1, have the count `1 + e^(-ζ ω_H)`;
* one player that stands for two humans and can only stay gives the power `-1/ξ` of all;
* one move of the robot shows the rule for long-term power, and so `η`, `ω_r` and `κ`
  (`lowRuleUnit_numbers`).

**Status**: the definition is for review; every theorem is proved in Lean, with the standard axioms
only.
-/

namespace SafeAgents

open Filter Topology MeasureTheory WholeLow WholeAgg WholeMetric Endless GoalFree
open scoped ENNReal

variable {A Ar H ι : Type} {St : ι → Type}

/-! ### Exactly one choice of the numbers -/

section Numbers

variable {n n' : Numbers} {p₀ : ℝ}

/-- **Two choices of numbers that no hierarchy tells apart whose plays end and where one can stay at
the edge** (for review): the note's metrics with these numbers give the same power of all and the
same long-term power.

* `A`, `Ar`: the actions of the players and of the robot
* `n`, `n'`: the two choices of numbers
* `p₀`: the yardstick of volumes

The result is a proposition. -/
def SameNow (A Ar : Type) (n n' : Numbers) (p₀ : ℝ) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (B : H → Sit ι St → Prospect), EdgeClass ι St Hy B →
      (∀ h s, (B h s).CanStay) → ∀ s,
        (noteOutlook n p₀).P H ι St Hy B s = (noteOutlook n' p₀).P H ι St Hy B s ∧
        ∀ Lbar, (noteOutlook n p₀).L H ι St Hy B Lbar s =
          (noteOutlook n' p₀).L H ι St Hy B Lbar s

/-- Two choices of numbers that fit the same metric are not told apart where every play ends.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `hn`, `hn'`, `hp`: `n.Ok`; `n'.Ok`; `0 < p₀`
* `M`: the metric (implicit)
* `n`, `n'`: the two choices of numbers (implicit), with `hn`, `hn'`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `h`, `h'`: `M` has the values of the note's metric for `n` and for `n'`

The result is `SameNow`. -/
theorem sameNow_of_same {M : EndlessOutlookMetric A Ar} (hn : n.Ok) (hn' : n'.Ok) (hp : 0 < p₀)
    (h : M.Same (endlessOutlook n p₀)) (h' : M.Same (endlessOutlook n' p₀)) :
    SameNow A Ar n n' p₀ := by
  intro H _ _ ι St Hy B hC hB s
  have he : Hy.Ends := ⟨hC.lawful, hC.flow⟩
  have ho : ∀ h s, (B h s).Ok ∧ (B h s).CanStay := fun h s => ⟨hC.ok h s, hB h s⟩
  obtain ⟨-, a, b⟩ := h H ι St Hy B hC.sound ho (Or.inr he) s
  obtain ⟨-, a', b'⟩ := h' H ι St Hy B hC.sound ho (Or.inr he) s
  obtain ⟨-, c, d⟩ := endlessOutlook_extends (A := A) (Ar := Ar) hn hp H ι St Hy B hC hB s
  obtain ⟨-, c', d'⟩ := endlessOutlook_extends (A := A) (Ar := Ar) hn' hp H ι St Hy B hC hB s
  exact ⟨EReal.coe_injective ((c.symm.trans a.symm).trans (a'.trans c')), fun Lbar =>
    EReal.coe_injective (((d Lbar).symm.trans (b Lbar (Or.inl he)).symm).trans
      ((b' Lbar (Or.inl he)).trans (d' Lbar)))⟩

/-- **One player at the edge shows the power of one player.**

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `h`, `hn`, `hn'`, `hp`: `SameNow A Ar n n' p₀`; `n.Ok`; `n'.Ok`; `0 < p₀`
* `hw`, `hS`, `hS'`: `0 < w`; `S.Ok`; `S.CanStay`
* `n`, `n'`: the two choices of numbers (implicit), with `h`: they are not told apart, and `hn`,
  `hn'`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `ar`: an action of the robot
* `w`: the number of humans that the player stands for (implicit), with `hw`: it is positive
* `S`: the prospect of the player (implicit), with `hS`: its laws, and `hS'`: one can stay

The result is that the powers of this group of one player are the same. -/
theorem SameNow.one (h : SameNow A Ar n n' p₀) (hn : n.Ok) (hn' : n'.Ok) (hp : 0 < p₀) (ar : Ar)
    {w : ℝ} (hw : 0 < w) {S : Prospect} (hS : S.Ok) (hS' : S.CanStay) :
    peoplePower n.ξ (prospectPower n.ζ n.ωH) {(w, S)} =
      peoplePower n'.ξ (prospectPower n'.ζ n'.ωH) {(w, S)} := by
  have hL : IsMoveLaw (Meas.pure ((0 : RandTime), (0 : ℝ))) := isMoveLaw_pure le_rfl 0
  have hC := oneMove_edgeClass (A := A) (w := fun _ : Unit => w) (fun _ => hw) ar hL
    (B := fun _ _ => S) fun _ _ => hS
  have hs0 : ((0 : RandTime), (0 : ℝ)) ∈
      (Meas.pure ((0 : RandTime), (0 : ℝ)) : Meas ℝ (RandTime × ℝ)).support := by
    rw [Finsupp.mem_support_iff, Meas.pure, Finsupp.single_eq_same]
    exact one_ne_zero
  let e : Sit Unit fun _ =>
      Option (Meas.pure ((0 : RandTime), (0 : ℝ)) : Meas ℝ (RandTime × ℝ)).support :=
    [⟨(), some ⟨_, hs0⟩⟩]
  have eo : (oneMoveHier (fun _ : Unit => w) ar (Meas.pure ((0 : RandTime), (0 : ℝ))) :
      Hierarchy ℝ RandTime _ A Ar Unit _).outlooks p₀ (fun _ _ => S) e = {(w, S)} := by
    have e1 : ∀ i : Unit, (oneMoveHier (fun _ : Unit => w) ar
        (Meas.pure ((0 : RandTime), (0 : ℝ))) : Hierarchy ℝ RandTime _ A Ar Unit _).outlook p₀ i
          (fun _ => S) e = S := fun i => Hierarchy.outlook_edge hC.lawful p₀ i _ rfl rfl
    rw [Hierarchy.outlooks]
    exact (Multiset.map_congr rfl fun i _ => congrArg (Prod.mk _) (e1 i)).trans rfl
  have h1 := hC.people_outlooks hn hp e
  have h2 := hC.people_outlooks hn' hp e
  rw [eo] at h1 h2
  exact h1.trans ((h _ _ _ _ _ hC (fun _ _ => hS') e).1.trans h2.symm)

/-- The count of the choice between one outcome of volume 1 now and one after the time 1.

* `ζ`, `r`: the exponent and the rate

The result is the equation. -/
theorem value_stay_point (ζ r : ℝ) :
    prospectValue ζ r ((Prospect.point 1 1 0).choice (Prospect.point 1 1 1)) =
      1 + Real.exp (-r) ^ ζ := by
  have h : prospectValue ζ r (Prospect.point 1 1 1) = Real.exp (-r) ^ ζ := by
    have h1 : prospectValue ζ r (sure 1 1).toProspect = value ζ r (sure 1 1) :=
      Finset.sum_congr rfl fun y _ => congrArg (fun b => (1 : ℝ) ^ (1 - ζ) * b ^ ζ)
        (best_toProspect (ok_sure one_pos zero_le_one) r y)
    rw [toProspect_sure] at h1
    rw [h1, value_sure, Real.one_rpow, one_mul, mul_one]
  rw [prospectValue_choice, prospectValue_point_one, h]

/-- The count of the choice between two outcomes of volume 1 that come at once.

* `ζ`, `r`: the exponent and the rate

The result is the equation. -/
theorem value_stay_twice (ζ r : ℝ) :
    prospectValue ζ r ((Prospect.point 1 1 0).choice (Prospect.point 1 1 0)) = 2 := by
  rw [prospectValue_choice, prospectValue_point_one]
  norm_num

/-- **Two choices of numbers that are not told apart are the same.**

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `h`, `hn`, `hn'`, `hp`: `SameNow A Ar n n' p₀`; `n.Ok`; `n'.Ok`; `0 < p₀`
* `n`, `n'`: the two choices of numbers (implicit), with `h`: they are not told apart, and `hn`,
  `hn'`: their signs
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `[Nonempty Ar]`: the robot has an action

The result is `n = n'`. -/
theorem SameNow.numbers [Nonempty Ar] (h : SameNow A Ar n n' p₀) (hn : n.Ok) (hn' : n'.Ok)
    (hp : 0 < p₀) : n = n' := by
  obtain ⟨ar⟩ := ‹Nonempty Ar›
  have o1 := ok_point_one
  have o2 : (Prospect.point 1 1 1).Ok := Prospect.ok_point one_pos le_rfl one_pos zero_le_one
  -- one human alone
  have ha : ∀ {S : Prospect}, S.Ok → S.CanStay →
      prospectPower n.ζ n.ωH S = prospectPower n'.ζ n'.ωH S := fun {S} hS hS' => by
    have := h.one hn hn' hp ar one_pos hS hS'
    rw [← alone_peoplePower hn.ξ_pos.ne' (prospectPower n.ζ n.ωH) S,
      ← alone_peoplePower hn'.ξ_pos.ne' (prospectPower n'.ζ n'.ωH) S]
    exact this
  -- two outcomes at once give the exponent
  have e2 : n.ζ = n'.ζ := by
    have h2 := ha (o1.choice o1) (canStay_point.choice _)
    rw [prospectPower, prospectPower, value_stay_twice, value_stay_twice, Real.logb_self_eq_one
      one_lt_two, mul_one, mul_one] at h2
    exact inv_injective (by simpa only [one_div] using h2)
  -- the wait 1 gives the rate
  have e3 : n.ωH = n'.ωH := by
    have h3 := ha (o1.choice o2) (canStay_point.choice _)
    rw [prospectPower, prospectPower, value_stay_point, value_stay_point, ← e2] at h3
    have h4 := mul_left_cancel₀ (one_div_ne_zero hn.ζ_pos.ne') h3
    have p : ∀ r : ℝ, 0 < 1 + Real.exp (-r) ^ n.ζ := fun r =>
      add_pos one_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _)
    have h5 := add_left_cancel (Real.logb_injOn_pos one_lt_two (p _) (p _) h4)
    have h6 := (Real.rpow_left_inj (Real.exp_pos _).le (Real.exp_pos _).le hn.ζ_pos.ne').1 h5
    exact neg_injective (Real.exp_injective h6)
  -- a player that stands for two humans gives the exponent across humans
  have e1 : n.ξ = n'.ξ := by
    have h1 := h.one hn hn' hp ar two_pos o1 canStay_point
    have e : ∀ ζ r : ℝ, prospectPower ζ r (Prospect.point 1 1 0) = 0 := fun ζ r => by
      rw [prospectPower, prospectValue_point_one, Real.logb_one, mul_zero]
    have v : ∀ ξ ζ r : ℝ, peoplePower ξ (prospectPower ζ r) {((2 : ℝ), Prospect.point 1 1 0)} =
        -(1 / ξ) := fun ξ ζ r => by
      rw [peoplePower, Multiset.map_singleton, aggOf, aggLow, Multiset.map_singleton,
        Multiset.sum_singleton, e, lowOf, mul_zero, neg_zero, Real.rpow_zero, mul_one, levelL,
        Real.logb_self_eq_one one_lt_two, mul_one]
    rw [v, v] at h1
    exact inv_injective (by simpa only [one_div] using neg_injective h1)
  obtain ⟨e4, e5, e6⟩ := lowRuleUnit_numbers hn.η_pos hn.ωr_pos hn.κ_pos hn'.η_pos
    hn'.ωr_pos hn'.κ_pos fun lam hlam => by
      have hl : IsMoveLaw (Meas.map (fun m : ℝ × ℝ => (RandTime.sure m.1, m.2)) lam) :=
        ⟨hlam.prob.map _, fun m _ => RandTime.zero_le m.1⟩
      have hC := oneMove_edgeClass (A := A) (w := fun _ : Unit => 1) (fun _ => one_pos) ar hl
        (B := fun _ _ => Prospect.point 1 1 0) fun _ _ => ok_point_one
      rw [← lowRuleUnit_sure _ _ _ _ hlam, ← lowRuleUnit_sure _ _ _ _ hlam,
        ← oneMove_long (A := A) hn hp ar hl, ← oneMove_long (A := A) hn' hp ar hl]
      exact (h _ _ _ _ _ hC (fun _ _ => canStay_point) _).2 _
  exact Numbers.ext e2 e3 e1 e4 e5 e6

/-- **The characterisation without goals where plays may never end, with exactly one choice of the
numbers.**

* `[Nonempty Ar]`: `Ar` is not empty
* `hp`: `0 < p₀`
* `A`, `Ar`: the actions of the players and of the robot (implicit); `[Nonempty Ar]`: the robot has
  an action
* `p₀`: the yardstick of volumes (implicit), with `hp`: it is positive
* `M`: a metric on hierarchies whose edge is given by prospects, with values that may be infinite

The result is the equivalence: `M` meets the axioms if and only if there is exactly one choice of
the six numbers, with the signs of `Numbers.Ok` and with `ζ ≥ 1`, for which `M` has the values of
the note's metric. -/
theorem hierEndless_iff_unique [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀)
    (M : EndlessOutlookMetric A Ar) : EndlessOutlookAxioms M p₀ ↔
      ∃! n : Numbers, (n.Ok ∧ 1 ≤ n.ζ) ∧ M.Same (endlessOutlook n p₀) := by
  rw [hierEndless_iff hp M]
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨n, ⟨hn, h⟩, fun n' hn' => (sameNow_of_same hn'.1.1 hn.1 hp hn'.2 h).numbers
      hn'.1.1 hn.1 hp⟩
  · rintro ⟨n, hn, -⟩
    exact ⟨n, hn⟩

end Numbers

end SafeAgents

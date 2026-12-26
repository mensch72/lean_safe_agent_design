import Trial.GoalFree.ProspectsNeededList

/-!
# Trial: nothing can be left out of the shorter list for the characterisation on hierarchies

`hier_iff` (`HierComplete.lean`) characterises the complete metric of the published note on
hierarchies of models with random times by the axioms `HierAxioms`. By `hierAxioms_iff_short` the
seventeen conditions of `HierClause` say the same (`ProspectsNeededList.lean`): the axioms without
two of them and without one clause of the axiom (L2) on cuts, which follow from the rest.

**`hier_needed`**: none of the seventeen can be left out. For each there are a value `Φ` of groups
and a rule `R` for one move that meet the other sixteen and not this one. A metric on hierarchies
that reads the outlooks of the players with this `Φ` and follows this `R` exists (`ruleMetric`).
Its values are fixed by `Φ` and `R` (`OutlookMetric.Follows.same`), and they are the values of the
note's metric for no choice of the six numbers with their signs and `ζ ≥ 1`.

The step from `Φ` and `R` to hierarchies is `hierAxioms_of_same`: a metric that follows `Φ` and `R`
and has the values of the note's metric shows `Φ` on every group (`exists_group`) and `R` on every
law of a move at every present power (`oneMove_power`). So `Φ` and `R` then meet all axioms.

**Status**: every theorem is proved in Lean, with the standard axioms only. A definition for review:
`ruleMetric`.
-/

namespace SafeAgents

open MeasureTheory WholeAgg WholeLow WholeMetric GoalFree

variable {A Ar : Type}

/-! ### Metrics on hierarchies that follow a value of groups and a rule -/

/-- **The metric that reads the outlooks with `Φ` and follows the rule `R`** (for review).

* `A`, `Ar`: the actions of the players and of the robot (implicit)
* `p₀`: the yardstick, the weight of volume 1
* `Φ`: the value of a group
* `R`: the rule for one move

The result is a power metric on hierarchies whose edge is given by prospects. -/
noncomputable def ruleMetric (p₀ : ℝ) (Φ : Multiset (ℝ × Prospect) → ℝ) (R : MoveRule RandTime) :
    OutlookMetric A Ar where
  I _ _ _ _ Hy B h s := alone Φ (Hy.outlook p₀ h (B h) s)
  P _ _ _ _ Hy B s := Φ (Hy.outlooks p₀ B s)
  L _ _ ι St Hy B Lbar := ruleLong R ι St Hy (fun s => Φ (Hy.outlooks p₀ B s)) Lbar

/-- it does so, for every `Φ` and every `R`.

* `A`, `Ar`: the actions (implicit)
* `p₀`: the yardstick
* `Φ`, `R`: the value of a group and the rule

The result is `Follows`. -/
theorem ruleMetric_follows (p₀ : ℝ) (Φ : Multiset (ℝ × Prospect) → ℝ) (R : MoveRule RandTime) :
    (ruleMetric p₀ Φ R : OutlookMetric A Ar).Follows p₀ Φ R :=
  fun H _ _ ι St Hy _ hC => ⟨fun _ _ => rfl, fun _ => rfl, fun Lbar =>
    have h : HasRule (ruleLong R : HierLong RandTime H A Ar) R := hasRule_ruleLong le_rfl R
    ⟨h.edge ι St Hy hC.timed _ Lbar, h.step ι St Hy hC.timed _ Lbar⟩⟩

/-- **`Φ` and `R` fix the metric**: two metrics that follow them have the same values.

* `hM`, `hM'`: `M.Follows p₀ Φ R`; `M'.Follows p₀ Φ R`
* `A`, `Ar`: the actions (implicit)
* `p₀`: the yardstick (implicit)
* `Φ`, `R`: the value of a group and the rule (implicit)
* `M`, `M'`: the two metrics (implicit), with `hM`, `hM'`: they follow `Φ` and `R`

The result is `M.Same M'`: equal values on every hierarchy of the class. -/
theorem OutlookMetric.Follows.same {p₀ : ℝ} {Φ : Multiset (ℝ × Prospect) → ℝ}
    {R : MoveRule RandTime} {M M' : OutlookMetric A Ar} (hM : M.Follows p₀ Φ R)
    (hM' : M'.Follows p₀ Φ R) : M.Same M' := by
  intro H _ _ ι St Hy B hC
  obtain ⟨hI, hP, hL⟩ := hM H ι St Hy B hC
  obtain ⟨hI', hP', hL'⟩ := hM' H ι St Hy B hC
  have eP : M.P H ι St Hy B = M'.P H ι St Hy B := funext fun s => (hP s).trans (hP' s).symm
  refine ⟨funext fun h => funext fun s => (hI h s).trans (hI' h s).symm, eP, fun Lbar => ?_⟩
  obtain ⟨he, hs⟩ := hL Lbar
  obtain ⟨he', hs'⟩ := hL' Lbar
  rw [← eP] at hs'
  exact eq_of_rule le_rfl R hC.timed (M.P H ι St Hy B) Lbar he hs he' hs'

/-- **Every group occurs in a hierarchy**, at the edge of a hierarchy of one move.

* `ar`: an action of the robot
* `hm`: `GoalFree.IsPeople m`
* `A`, `Ar`: the actions; `ar`: an action of the robot
* `p₀`: the yardstick
* `m`: the group (implicit), with `hm`

The result is a hierarchy of the class with prospects at its edge and a situation at which the
players and their outlooks are the group `m`. -/
theorem exists_group (A : Type) (ar : Ar) (p₀ : ℝ) {m : Multiset (ℝ × Prospect)}
    (hm : IsPeople m) : ∃ (k : ℕ) (_ : Nonempty (Fin k)) (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ RandTime (Fin k) A Ar ι St) (B : Fin k → Sit ι St → Prospect)
      (s : Sit ι St), EdgeClass ι St Hy B ∧ Hy.outlooks p₀ B s = m := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  have hl : l ≠ [] := fun e => hm.ne_zero (congrArg _ e)
  have hmem : ∀ i : Fin l.length, 0 < (l.get i).1 ∧ (l.get i).2.Ok := fun i =>
    hm.member _ (Multiset.mem_coe.2 (l.get_mem i))
  have hL : IsMoveLaw (Meas.pure ((0 : RandTime), (0 : ℝ))) := isMoveLaw_pure le_rfl 0
  have hC := oneMove_edgeClass (A := A) (w := fun i : Fin l.length => (l.get i).1)
    (fun i => (hmem i).1) ar hL (B := fun i _ => (l.get i).2) fun i _ => (hmem i).2
  have hs0 : ((0 : RandTime), (0 : ℝ)) ∈
      (Meas.pure ((0 : RandTime), (0 : ℝ)) : Meas ℝ (RandTime × ℝ)).support := by
    rw [Finsupp.mem_support_iff, Meas.pure, Finsupp.single_eq_same]
    exact one_ne_zero
  refine ⟨l.length, ⟨⟨0, List.length_pos_iff.2 hl⟩⟩, _, _, _, _, [⟨(), some ⟨_, hs0⟩⟩], hC, ?_⟩
  refine (Multiset.map_congr rfl fun i _ => congrArg (Prod.mk _)
    (Hierarchy.outlook_edge hC.lawful p₀ i _ rfl rfl)).trans ?_
  refine (Fin.univ_val_map fun i : Fin l.length => l.get i).trans ?_
  rw [List.ofFn_get]
  rfl

/-- **Every present power occurs at the start of a move**: one player without a waypoint who stands
for `2^(−ξ p)` humans.

* `ar`: an action of the robot
* `hn`, `hp`, `h`: `n.Ok`; `0 < p₀`; `WholeLow.IsMoveLaw lam`
* `A`, `Ar`: the actions (implicit); `ar`: an action of the robot
* `n`: the numbers (implicit), with `hn`: their signs
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `p`: the present power
* `lam`: the law of the move (implicit), with `h`: it is one

The result is that the power of all is `p` there in the note's metric. -/
theorem oneMove_power {n : Numbers} {p₀ : ℝ} (hn : n.Ok) (hp : 0 < p₀) (ar : Ar) (p : ℝ)
    {lam : Meas ℝ (RandTime × ℝ)} (h : IsMoveLaw lam) :
    (noteOutlook n p₀ : OutlookMetric A Ar).P Unit Unit _
      (oneMoveHier (fun _ : Unit => lowOf n.ξ p) ar lam) (fun _ _ => Prospect.point 1 1 0)
        (oneMoveStart lam) = p := by
  have hC := oneMove_edgeClass (A := A) (w := fun _ : Unit => lowOf n.ξ p)
    (fun _ => lowOf_pos _ _) ar h (B := fun _ _ => Prospect.point 1 1 0) fun _ _ => ok_point_one
  have hV : prospectValue n.ζ n.ωH ((oneMoveHier (fun _ : Unit => lowOf n.ξ p) ar lam :
      Hierarchy ℝ RandTime Unit A Ar Unit _).outlook p₀ () (fun _ => Prospect.point 1 1 0)
        (oneMoveStart lam)) = 1 := by
    rw [oneMoveStart, Hierarchy.outlook_move hC.lawful p₀ () _ rfl rfl,
      (hC.sound.model ()).prospectValue_outlook n.ζ hn.ωH_nonneg hp () none
        fun y hy => absurd hy (Finset.notMem_empty y)]
    exact (congrArg (1 + ·) Finset.sum_empty).trans (add_zero 1)
  rw [← hC.people_outlooks hn hp, Hierarchy.outlooks]
  show aggOf n.ξ {(lowOf n.ξ p, prospectPower n.ζ n.ωH _)} = p
  rw [aggOf, aggLow_singleton, prospectPower, hV, Real.logb_one, mul_zero, lowOf_zero, mul_one,
    levelL_lowOf hn.ξ_pos.ne']

/-- **A metric that follows `Φ` and `R` and has the values of the note's metric shows that `Φ` and
`R` meet all axioms.**

* `[Nonempty Ar]`: `Ar` is not empty
* `hp`, `hM`, `hn`: `0 < p₀`; `M.Follows p₀ Φ R`; `n.Ok ∧ 1 ≤ n.ζ`
* `A`, `Ar`: the actions (implicit); `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `M`: the metric (implicit)
* `Φ`, `R`: the value of a group and the rule (implicit), with `hM`: `M` follows them
* `n`: the numbers (implicit), with `hn`: their signs and `ζ ≥ 1`
* `h`: `M` has the values of the note's metric with these numbers

The result is `HierAxioms Φ R`. -/
theorem hierAxioms_of_same [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) {M : OutlookMetric A Ar}
    {Φ : Multiset (ℝ × Prospect) → ℝ} {R : MoveRule RandTime} (hM : M.Follows p₀ Φ R)
    {n : Numbers} (hn : n.Ok ∧ 1 ≤ n.ζ) (h : M.Same (noteOutlook n p₀)) : HierAxioms Φ R := by
  obtain ⟨ar⟩ := ‹Nonempty Ar›
  refine (hierAxioms_iff Φ R).2 ⟨n, hn, fun m hm => ?_, fun p lam hlam => ?_⟩
  · obtain ⟨k, hk, ι, St, Hy, B, s, hC, rfl⟩ := exists_group A ar p₀ hm
    rw [hC.people_outlooks hn.1 hp s, ← (hM _ _ _ _ _ hC).2.1 s, (h _ _ _ _ _ hC).2.1]
  · have hC := oneMove_edgeClass (A := A) (w := fun _ : Unit => lowOf n.ξ p)
      (fun _ => lowOf_pos _ _) ar hlam (B := fun _ _ => Prospect.point 1 1 0)
        fun _ _ => ok_point_one
    have hP := oneMove_power (A := A) hn.1 hp ar p hlam
    obtain ⟨-, eP, eL⟩ := h _ _ _ _ _ hC
    have hi : ¬ (oneMoveHier (fun _ : Unit => lowOf n.ξ p) ar lam :
        Hierarchy ℝ RandTime Unit A Ar Unit _).IsEdge (oneMoveStart lam) :=
      fun hs' => Bool.false_ne_true hs'.2
    -- the value at the start, once with `R` and once with the rule of the note
    obtain ⟨he, hs⟩ := (hM _ _ _ _ _ hC).2.2 (oneMoveEdge lam)
    have e1 := hs _ hi
    rw [oneMove_data _ ar lam _ he, eP, hP] at e1
    obtain ⟨he', hs'⟩ := longUnit_rule (A := A) (Ar := Ar) hC.timed hn.1.η_pos hn.1.κ_pos
      (RandTime.isDisc_disc hn.1.ωr_pos) ((noteOutlook n p₀ : OutlookMetric A Ar).P Unit Unit _
        (oneMoveHier (fun _ : Unit => lowOf n.ξ p) ar lam) fun _ _ => Prospect.point 1 1 0)
        (oneMoveEdge lam)
    have e2 := hs' _ hi
    rw [oneMove_data _ ar lam _ he', hP] at e2
    exact (e1.symm.trans (congrFun (eL (oneMoveEdge lam)) (oneMoveStart lam))).trans e2

/-! ### Nothing can be left out -/

/-- **No condition of the shorter list can be left out of the characterisation of the note's metric
on hierarchies with random times.**

* `[Nonempty Ar]`: `Ar` is not empty
* `hp`: `0 < p₀`
* `A`, `Ar`: the actions (implicit); `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `c`: the condition

The result is a value `Φ` of groups and a rule `R` for one move that meet exactly the conditions
other than `c`; some metric on hierarchies follows them, and no such metric has the values of the
note's metric for numbers with the signs of `Numbers.Ok` and with `ζ ≥ 1`. -/
theorem hier_needed [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (c : HierClause) :
    ∃ (Φ : Multiset (ℝ × Prospect) → ℝ) (R : MoveRule RandTime),
      (∀ c' : HierClause, c'.Holds Φ R ↔ c' ≠ c) ∧
      (∃ M : OutlookMetric A Ar, M.Follows p₀ Φ R) ∧
      ∀ M : OutlookMetric A Ar, M.Follows p₀ Φ R →
        ¬ ∃ n : Numbers, (n.Ok ∧ 1 ≤ n.ζ) ∧ M.Same (noteOutlook n p₀) := by
  obtain ⟨Φ, R, h⟩ := hierClause_needed c
  refine ⟨Φ, R, h, ⟨_, ruleMetric_follows p₀ Φ R⟩, fun M hM ⟨n, hn, e⟩ => ?_⟩
  exact (h c).1 ((hierAxioms_iff_short Φ R).1 (hierAxioms_of_same hp hM hn e) c) rfl

end SafeAgents

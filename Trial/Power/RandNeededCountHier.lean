import Trial.Power.RandNeededCountFan
import Trial.Power.RandNeededCountList

/-!
# Trial: nothing can be left out of the shorter list for durations with any law

`timeMetricAxioms_iff_unique` (`RandMetricSure.lean`) characterises the complete metric of the
published note on hierarchies with random durations by the axioms `TimeMetricAxioms`. By
`timeMetricAxioms_iff_short` (`RandNeededCount.lean`) the 25 conditions of `TimeMetricClause` say
the same: 28 conditions without three that follow from the rest.

So the shorter list holds exactly for the note's metric (`timeMetricShort_iff_unique`).

**`time_needed`**: none of the 25 can be left out. For each there are four functions, the count `Φ`
from the data, the power `f` of one player, the power `Ψ` of all players and the rule `R` for one
move, that meet the other 24 and not this one. Some metric on hierarchies follows them
(`partsMetric`), they fix its values (`TimeMetric.Follows.same`), and no metric that follows them
meets `TimeMetricAxioms`, not even with other functions. The action of a human is needed for
`sameData` only. In short
(`exists_timeOnlyBreaks`): for each condition there is a metric on hierarchies that meets all the
others and not the list.

The step from the functions to hierarchies is `timeParts_of_same`: a metric that follows the four
functions and has the values of the note's metric shows `Φ` on every list of data that occurs
(`exists_timeData`), `f` on every count, `Ψ` on every profile and `R` on every law of a move at
every present power. So the four functions are those of the note.

**Status**: every theorem is proved in Lean, with the standard axioms only. A definition for review:
`partsMetric`.
-/

namespace SafeAgents

open MeasureTheory Set WholeCount WholeLow WholeAgg WholeMetric
open scoped ENNReal

variable {A Ar : Type}

/-! ### Metrics on hierarchies that follow four functions -/

/-- **The metric that follows the four functions** (for review).

* `A`, `Ar`: the actions of the players and of the robot (implicit)
* `p₀`: the yardstick, the weight of volume 1
* `Φ`: the count as a function of the data of the waypoints
* `f`: the power of one player as a function of the count
* `Ψ`: the power of all players as a function of the numbers of humans and the powers
* `R`: the rule for one move

The result is a power metric on hierarchies with random durations. -/
noncomputable def partsMetric (p₀ : ℝ) (Φ : Multiset TimeDatum → ℝ) (f : ℝ → ℝ)
    (Ψ : Multiset (ℝ × ℝ) → ℝ) (R : MoveRule RandTime) : TimeMetric A Ar where
  V _ _ _ _ Hy Vbar := timeSolve Hy p₀ Φ Vbar
  I _ _ _ _ Hy Vbar h s := f (timeSolve Hy p₀ Φ Vbar h s)
  P _ _ _ _ Hy Vbar s := Ψ (Hy.profileAt (fun h s => f (timeSolve Hy p₀ Φ Vbar h s)) s)
  L _ _ ι St Hy Vbar Lbar := ruleLong R ι St Hy
    (fun s => Ψ (Hy.profileAt (fun h s => f (timeSolve Hy p₀ Φ Vbar h s)) s)) Lbar

/-- **`partsMetric` follows the four functions**, whatever they are.

* `A`, `Ar`: the actions (implicit)
* `p₀`, `Φ`, `f`, `Ψ`, `R`: as in `partsMetric`

The result is `TimeMetric.Follows`. -/
theorem partsMetric_follows (p₀ : ℝ) (Φ : Multiset TimeDatum → ℝ) (f : ℝ → ℝ)
    (Ψ : Multiset (ℝ × ℝ) → ℝ) (R : MoveRule RandTime) :
    (partsMetric p₀ Φ f Ψ R : TimeMetric A Ar).Follows p₀ Φ f Ψ R :=
  fun H _ _ ι St Hy Vbar hC => ⟨countFollows_timeSolve hC.lawful p₀ Φ Vbar, fun _ _ => rfl,
    fun _ => rfl, fun Lbar =>
      have h : HasRule (ruleLong R : HierLong RandTime H A Ar) R := hasRule_ruleLong le_rfl R
      ⟨h.edge ι St Hy hC.timed _ Lbar, h.step ι St Hy hC.timed _ Lbar⟩⟩

/-- **The four functions fix the metric**: two metrics that follow them have the same values.

* `hM`, `hM'`: `M.Follows p₀ Φ f Ψ R`; `M'.Follows p₀ Φ f Ψ R`
* `A`, `Ar`: the actions (implicit)
* `p₀`: the yardstick (implicit)
* `Φ`, `f`, `Ψ`, `R`: the four functions (implicit)
* `M`, `M'`: the two metrics (implicit), with `hM`, `hM'`: they follow the four functions

The result is `M.Same M'`: equal values on every hierarchy of the class. -/
theorem TimeMetric.Follows.same {p₀ : ℝ} {Φ : Multiset TimeDatum → ℝ} {f : ℝ → ℝ}
    {Ψ : Multiset (ℝ × ℝ) → ℝ} {R : MoveRule RandTime} {M M' : TimeMetric A Ar}
    (hM : M.Follows p₀ Φ f Ψ R) (hM' : M'.Follows p₀ Φ f Ψ R) : M.Same M' := by
  intro H _ _ ι St Hy Vbar hC
  obtain ⟨hV, hI, hP, hL⟩ := hM H ι St Hy Vbar hC
  obtain ⟨hV', hI', hP', hL'⟩ := hM' H ι St Hy Vbar hC
  have eV : M.V H ι St Hy Vbar = M'.V H ι St Hy Vbar := by
    funext h s
    induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
    | _ n ih =>
      cases hμ : Hy.hand s with
      | some μ =>
        rw [hV.hand h s μ hμ, hV'.hand h s μ hμ]
        exact Meas.expect_congr fun s₁ hs₁ => ih _ (hn ▸ hC.lawful.hand s μ hμ s₁ hs₁) s₁ rfl
      | none =>
        cases he : Hy.atEdge s with
        | true => rw [hV.edge h s hμ he, hV'.edge h s hμ he]
        | false =>
          rw [hV.data h s hμ he, hV'.data h s hμ he, Hierarchy.timeData_congr hC.lawful p₀ h hμ he
            fun s' _ hr => ih _ (hn ▸ hr) s' rfl]
  have eI : M.I H ι St Hy Vbar = M'.I H ι St Hy Vbar := funext fun h => funext fun s =>
    (hI h s).trans ((congrArg f (congrFun (congrFun eV h) s)).trans (hI' h s).symm)
  have eP : M.P H ι St Hy Vbar = M'.P H ι St Hy Vbar := funext fun s =>
    (hP s).trans ((congrArg (fun I => Ψ (Hy.profileAt I s)) eI).trans (hP' s).symm)
  refine ⟨eV, eI, eP, fun Lbar => ?_⟩
  obtain ⟨he, hs⟩ := hL Lbar
  obtain ⟨he', hs'⟩ := hL' Lbar
  rw [← eP] at hs'
  exact eq_of_rule le_rfl R hC.timed (M.P H ι St Hy Vbar) Lbar he hs he' hs'

/-! ### From the metric back to the functions -/

/-- **A metric that follows four functions and has the values of the note's metric shows that the
four functions are those of the note**, on all arguments that occur.

* `[Nonempty Ar]`: `Ar` is not empty
* `hp`, `hM`, `hn`: `0 < p₀`; `M.Follows p₀ Φ f Ψ R`; `n.Ok`
* `A`, `Ar`: the actions (implicit); `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `M`: the metric (implicit)
* `Φ`, `f`, `Ψ`, `R`: the four functions (implicit), with `hM`: `M` follows them
* `n`: the numbers (implicit), with `hn`: their signs
* `h`: `M` has the values of the note's metric with these numbers

The result has four parts: the count on good data whose actions have the weight 1 or one given by
some positive weights `ψ`; the power of one player at counts from 1 on; the power of all players on
profiles; the rule on laws of a move. -/
theorem timeParts_of_same [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) {M : TimeMetric A Ar}
    {Φ : Multiset TimeDatum → ℝ} {f : ℝ → ℝ} {Ψ : Multiset (ℝ × ℝ) → ℝ} {R : MoveRule RandTime}
    (hM : M.Follows p₀ Φ f Ψ R) {n : Numbers} (hn : n.Ok) (h : M.Same (timeMetric n p₀)) :
    (∀ ψ : A → ℝ, (∀ a, 0 < ψ a) → ∀ m : Multiset TimeDatum,
      (∀ e ∈ m, e.Good ∧ (e.act = 1 ∨ ∃ a, ψ a = e.act)) → Φ m = timeCount n.ζ n.ωH m) ∧
    (∀ x, 1 ≤ x → f x = levelI n.ζ x) ∧ (∀ m, IsProfile m → Ψ m = aggOf n.ξ m) ∧
      ∀ p lam, IsMoveLaw lam → R p lam = lowRuleUnit n.η n.κ (RandTime.disc n.ωr) p lam := by
  have hlam : IsMoveLaw (Meas.pure ((0 : RandTime), (0 : ℝ))) := isMoveLaw_pure le_rfl 0
  have hs0 : ((0 : RandTime), (0 : ℝ)) ∈
      (Meas.pure ((0 : RandTime), (0 : ℝ)) : Meas ℝ (RandTime × ℝ)).support := by
    rw [Finsupp.mem_support_iff, Meas.pure, Finsupp.single_eq_same]
    exact one_ne_zero
  refine ⟨fun ψ hψ m hm => ?_, fun x hx => ?_, fun m hm => ?_, fun p lam hl => ?_⟩
  · obtain ⟨X, Hy, Vbar, s, hC, h1, h2, h3⟩ := exists_timeData (Ar := Ar) Unit hp hψ m hm
    have a := (hM Unit _ _ Hy Vbar hC).1
    have b := hC.countFollows n.ζ hn.ωH_nonneg hp
    have ea := a.data () s h1 h2
    have eb := b.data () s h1 h2
    rw [h3 () _ (a.edge ())] at ea
    rw [h3 () _ (b.edge ())] at eb
    exact ea.symm.trans ((congrFun (congrFun (h Unit _ _ Hy Vbar hC).1 ()) s).trans eb)
  · obtain ⟨ar⟩ := ‹Nonempty Ar›
    have hC := oneMove_timeClass (A := A) (w := fun _ : Unit => 1) (fun _ => one_pos) ar hlam
      (Vbar := fun _ _ => x) fun _ _ => hx
    obtain ⟨a, e, -, -⟩ := hM _ _ _ _ _ hC
    have b := hC.countFollows n.ζ hn.ωH_nonneg hp
    have e1 := e () [⟨(), some ⟨_, hs0⟩⟩]
    rw [a.edge () [⟨(), some ⟨_, hs0⟩⟩] rfl rfl, (h _ _ _ _ _ hC).2.1] at e1
    refine e1.symm.trans (congrArg (levelI n.ζ) ?_)
    exact b.edge () [⟨(), some ⟨_, hs0⟩⟩] rfl rfl
  · obtain ⟨ar⟩ := ‹Nonempty Ar›
    obtain ⟨k, hk, St, Hy, Vbar, s, hC, hs⟩ := exists_timeProfile A ar hn.ζ_pos hm
    have e1 := (hM _ _ _ _ _ hC).2.2.1 s
    obtain ⟨-, eI, eP, -⟩ := h _ _ _ _ _ hC
    have e2 := hs _ (hC.countFollows n.ζ hn.ωH_nonneg hp).edge
    have e3 := aggOf_profileAt n.ξ Hy ((timeMetric n p₀ : TimeMetric A Ar).I _ _ _ Hy Vbar) s
    rw [eI, eP] at e1
    exact (e1.trans (congrArg Ψ e2)).symm.trans (e3.symm.trans (congrArg (aggOf n.ξ) e2))
  · obtain ⟨ar⟩ := ‹Nonempty Ar›
    have hC := oneMove_timeClass (A := A) (w := fun _ : Unit => lowOf n.ξ p)
      (fun _ => lowOf_pos _ _) ar hl (Vbar := fun _ _ => 1) fun _ _ => le_rfl
    obtain ⟨-, -, eP, eL⟩ := h _ _ _ _ _ hC
    have b := hC.countFollows n.ζ hn.ωH_nonneg hp
    -- the present power at the start is `p`
    have hP : (timeMetric n p₀ : TimeMetric A Ar).P Unit Unit _
        (oneMoveHier (fun _ : Unit => lowOf n.ξ p) ar lam) (fun _ _ => 1) (oneMoveStart lam) =
          p := by
      have e1 := (b.data () (oneMoveStart lam) rfl rfl).trans (timeCount_zero n.ζ n.ωH)
      refine (aggOf_profileAt n.ξ _ ((timeMetric n p₀ : TimeMetric A Ar).I Unit Unit _
        (oneMoveHier (fun _ : Unit => lowOf n.ξ p) ar lam) fun _ _ => 1) _).symm.trans ?_
      show aggOf n.ξ {(lowOf n.ξ p, levelI n.ζ (Hierarchy.count _ (termReal n.ζ) p₀
        (RandTime.disc n.ωH) (fun _ _ => 1) () (oneMoveStart lam)))} = p
      rw [e1, aggOf, aggLow_singleton, levelI, Real.logb_one, mul_zero, lowOf_zero, mul_one,
        levelL_lowOf hn.ξ_pos.ne']
    have hi : ¬ (oneMoveHier (fun _ : Unit => lowOf n.ξ p) ar lam :
        Hierarchy ℝ RandTime Unit A Ar Unit _).IsEdge (oneMoveStart lam) :=
      fun hs' => Bool.false_ne_true hs'.2
    -- the value at the start, once with `R` and once with the rule of the note
    obtain ⟨he, hs⟩ := (hM _ _ _ _ _ hC).2.2.2 (oneMoveEdge lam)
    have e1 := hs _ hi
    rw [oneMove_data _ ar lam _ he, eP, hP] at e1
    obtain ⟨he', hs'⟩ := longUnit_rule (A := A) (Ar := Ar) hC.timed hn.η_pos hn.κ_pos
      (RandTime.isDisc_disc hn.ωr_pos) ((timeMetric n p₀ : TimeMetric A Ar).P Unit Unit _
        (oneMoveHier (fun _ : Unit => lowOf n.ξ p) ar lam) fun _ _ => 1) (oneMoveEdge lam)
    have e2 := hs' _ hi
    rw [oneMove_data _ ar lam _ he', hP] at e2
    exact (e1.symm.trans (congrFun (eL (oneMoveEdge lam)) (oneMoveStart lam))).trans e2

/-! ### Nothing can be left out -/

/-- **The shorter list holds exactly for the note's metric**, for exactly one choice of the six
numbers.

* `[Nonempty Ar]`: `Ar` is not empty
* `hp`: `0 < p₀`
* `A`, `Ar`: the actions (implicit); `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `M`: the metric

The result is the equivalence: four functions that meet the 25 conditions and that `M` follows, or
one choice of the numbers whose metric has the values of `M`. -/
theorem timeMetricShort_iff_unique [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (M : TimeMetric A Ar) :
    (∃ Φ f Ψ R, (∀ c : TimeMetricClause, c.Holds Φ f Ψ R) ∧ M.Follows p₀ Φ f Ψ R) ↔
      ∃! n : Numbers, n.Ok ∧ M.Same (timeMetric n p₀) :=
  (timeMetricAxioms_iff_short M p₀).symm.trans (timeMetricAxioms_iff_unique hp M)

/-- **No condition of the shorter list can be left out of the characterisation of the note's metric
for durations with any law.**

* `[Nonempty Ar]`: `Ar` is not empty
* `hp`: `0 < p₀`
* `A`, `Ar`: the actions of the players and of the robot; `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `c`: the condition
* `hA`: if it is `sameData`, the players have an action

The result is a choice of four functions that meet exactly the conditions other than `c`; some
metric on hierarchies follows them, and no such metric meets `TimeMetricAxioms`. -/
theorem time_needed (A Ar : Type) [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (c : TimeMetricClause)
    (hA : c = .count .sameData → Nonempty A) :
    ∃ (Φ : Multiset TimeDatum → ℝ) (f : ℝ → ℝ) (Ψ : Multiset (ℝ × ℝ) → ℝ) (R : MoveRule RandTime),
      (∀ c' : TimeMetricClause, c'.Holds Φ f Ψ R ↔ c' ≠ c) ∧
      (∃ M : TimeMetric A Ar, M.Follows p₀ Φ f Ψ R) ∧
      ∀ M : TimeMetric A Ar, M.Follows p₀ Φ f Ψ R → ¬ TimeMetricAxioms M p₀ := by
  obtain ⟨Φ, f, Ψ, R, h, hs⟩ := timeMetricClause_needed c
  refine ⟨Φ, f, Ψ, R, h, ⟨_, partsMetric_follows p₀ Φ f Ψ R⟩, fun M hM hax => ?_⟩
  obtain ⟨n, hn, e⟩ := (timeMetricAxioms_iff hp M).1 hax
  obtain ⟨eΦ, ef, eΨ, eR⟩ := timeParts_of_same hp hM hn e
  have hT := timeCountAxioms_timeCount hn.ζ_pos hn.ωH_nonneg
  have joint : ∀ {d : TimeDatum}, d.Good → d.joint.Good := fun hd =>
    ⟨one_pos, mul_pos hd.act_pos hd.vol_pos, hd.wait, hd.one_le⟩
  by_cases hc : c = .count .sameData
  · -- one waypoint whose action has another weight than 1
    obtain ⟨d, hd, hne⟩ := hs hc
    obtain ⟨a₀⟩ := hA hc
    have one : ∀ {a : TimeDatum}, (a.Good ∧ (a.act = 1 ∨ ∃ _ : A, d.act = a.act)) →
        ∀ b ∈ ({a} : Multiset TimeDatum), b.Good ∧ (b.act = 1 ∨ ∃ _ : A, d.act = b.act) :=
      fun ha b hb => by rw [Multiset.mem_singleton.1 hb]; exact ha
    refine hne ?_
    rw [eΦ (fun _ => d.act) (fun _ => hd.act_pos) _
        (one ⟨hd, Or.inr ⟨a₀, rfl⟩⟩),
      eΦ (fun _ => d.act) (fun _ => hd.act_pos) _ (one ⟨joint hd, Or.inl rfl⟩)]
    exact hT.sameData {d} fun b hb => by rw [Multiset.mem_singleton.1 hb]; exact hd
  · -- the four functions are those of the note, so `c` holds
    have hS : TimeCountClause.sameData.Holds Φ := (h (.count .sameData)).2 (Ne.symm hc)
    have eΦ' : ∀ m : Multiset TimeDatum, (∀ a ∈ m, a.Good) → Φ m = timeCount n.ζ n.ωH m :=
      fun m hm => (hS m hm).trans ((eΦ (fun _ => 1) (fun _ => one_pos) _ fun a ha => by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
        exact ⟨joint (hm b hb), Or.inl rfl⟩).trans (hT.sameData m hm).symm)
    have hpow : PowerAxioms Φ f := by
      have pw := powerAxioms_levelI (ω := n.ωH) hn.ζ_pos
      have h0 : Φ 0 = 1 := (eΦ' 0 fun a ha => absurd ha (Multiset.notMem_zero a)).trans
        (timeCount_zero _ _)
      refine ⟨by rw [h0, ef 1 le_rfl, levelI, Real.logb_one, mul_zero],
        fun k m c x x' hc0 hc1 hx hx' hk hm e => ?_⟩
      have cons : ∀ {a : TimeDatum}, a.Good → ∀ b ∈ a ::ₘ m, b.Good := fun ha b hb => by
        rcases Multiset.mem_cons.1 hb with rfl | hb
        exacts [ha, hm b hb]
      rw [eΦ' _ (cons (a := { k with law := ENNReal.ofReal c • Measure.dirac 0, later := x })
          ⟨hk.act_pos, hk.vol_pos, isTimeLaw_now hc1, hx⟩),
        eΦ' _ (cons (a := { k with law := Measure.dirac 0, later := x' })
          ⟨hk.act_pos, hk.vol_pos, isTimeLaw_dirac le_rfl, hx'⟩)] at e
      rw [ef x hx, ef x' hx']
      exact pw.bits k m c x x' hc0 hc1 hx hx' hk hm e
    have hlow := (lowRand_iff R).2 ⟨n.η, n.κ, n.ωr, hn.η_pos, hn.κ_pos, hn.ωr_pos, eR⟩
    exact (h c).1 ((timeParts_iff_short Φ f Ψ R).1 ⟨(timeCount_iff Φ).2
      ⟨n.ζ, n.ωH, hn.ζ_pos, hn.ωH_nonneg, eΦ'⟩, hpow,
        (aggAxioms_iff Ψ).2 ⟨n.ξ, hn.ξ_pos, eΨ⟩, hlow.1, hlow.2⟩ c) rfl

/-- **For each condition there is a metric on hierarchies with random durations that meets all the
others and not the list.**

* `[Nonempty A]`, `[Nonempty Ar]`: `A` is not empty; `Ar` is not empty
* `hp`: `0 < p₀`
* `A`, `Ar`: the actions; `[Nonempty A]`, `[Nonempty Ar]`: there are actions
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `c`: the condition

The result is the metric: it follows four functions that meet every other condition, and it does not
meet `TimeMetricAxioms`. -/
theorem exists_timeOnlyBreaks (A Ar : Type) [Nonempty A] [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀)
    (c : TimeMetricClause) :
    ∃ M : TimeMetric A Ar, (∃ Φ f Ψ R, (∀ c' : TimeMetricClause, c' ≠ c → c'.Holds Φ f Ψ R) ∧
      M.Follows p₀ Φ f Ψ R) ∧ ¬ TimeMetricAxioms M p₀ := by
  obtain ⟨Φ, f, Ψ, R, h, ⟨M, hM⟩, hn⟩ := time_needed A Ar hp c fun _ => ‹_›
  exact ⟨M, ⟨Φ, f, Ψ, R, fun c' hc => (h c').2 hc, hM⟩, hn M hM⟩

end SafeAgents

import Trial.GoalFree.ProspectsOwn
import Trial.GoalFree.Unique

/-!
# Situations among the prospects

A situation (`Situations.lean`) is a prospect in which each outcome comes after a fixed delay, one
outcome always comes, and there are finitely many plans (`Situation.toProspect`).

* The constructions agree: two situations one after the other, a seen lot, a choice and a fair lot
  in its place are the same, read as situations or as prospects (`toProspect_andThen`,
  `toProspect_lot`, `toProspect_choice`, `toProspect_coin`).
* The note's metric agrees (`prospectPower_toProspect`).
* A metric that meets the five axioms on prospects meets them on situations
  (`ProspectAxioms.fixed`). So on situations it is the note's metric, with two numbers
  (`ProspectAxioms.exists_numbers`).

**Status**: trial, all proved, no `sorry`.
-/

namespace SafeAgents

open Pool MeasureTheory Set

open scoped ENNReal

namespace GoalFree

/-! ### Laws and constructions -/

/-- a situation keeps its laws as a prospect.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws

The result is `Prospect.Ok`. -/
theorem Situation.Ok.toProspect {S : Situation} (hS : S.Ok) : S.toProspect.Ok where
  mass := fun a => by
    change ∑ y, (ENNReal.ofReal (S.menu.law a y) • Measure.dirac (S.delay y)) univ ≤ 1
    simp only [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => (hS.menu a).1 y, (hS.menu a).2,
      ENNReal.ofReal_one]
  later := fun a y => by
    change (ENNReal.ofReal (S.menu.law a y) • Measure.dirac (S.delay y)) (Iio 0) = 0
    rw [_root_.smul_apply, Measure.dirac_apply' _ measurableSet_Iio,
      indicator_of_notMem (by simpa using hS.delay y), smul_zero]
  vol := hS.vol
  some := by
    obtain ⟨a⟩ := S.menu.ne
    have h1 := (hS.menu a).2
    obtain ⟨y, hy⟩ : ∃ y, 0 < S.menu.law a y := by
      by_contra hn
      push Not at hn
      have := Finset.sum_nonpos fun y (_ : y ∈ Finset.univ) => hn y
      linarith
    refine ⟨a, y, fun h => ?_⟩
    have h2 : (ENNReal.ofReal (S.menu.law a y) • Measure.dirac (S.delay y)) univ = 0 := by
      have h3 : ENNReal.ofReal (S.menu.law a y) • Measure.dirac (S.delay y) = 0 := h
      rw [h3]
      rfl
    rw [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.ofReal_eq_zero] at h2
    linarith

/-- two situations one after the other, read as a prospect.

* `hS`: `S.Ok`
* `S`, `T`: the two situations (implicit), with `hS`: the laws of the first

The result is the equation of the two prospects. -/
theorem toProspect_andThen {S T : Situation} (hS : S.Ok) :
    (S.andThen T).toProspect = S.toProspect.andThen T.toProspect := by
  have e : ∀ (a : S.menu.Opt × (S.Out → T.menu.Opt)) (z : S.Out × T.Out),
      ENNReal.ofReal (S.menu.law a.1 z.1 * T.menu.law (a.2 z.1) z.2) •
        Measure.dirac (S.delay z.1 + T.delay z.2) =
      (ENNReal.ofReal (S.menu.law a.1 z.1) • Measure.dirac (S.delay z.1)) ∗
        (ENNReal.ofReal (T.menu.law (a.2 z.1) z.2) • Measure.dirac (T.delay z.2)) := fun a z => by
    rw [ENNReal.ofReal_mul ((hS.menu a.1).1 z.1), Measure.conv_smul_left, Measure.conv_smul_right,
      Measure.dirac_conv_dirac, smul_smul]
  unfold Situation.toProspect Situation.andThen Prospect.andThen
  congr 1
  funext a z
  exact e a z

/-- a seen lot over situations, read as a prospect.

* `[Fintype C]`: `C` is finite
* `h0`: `∀ (c : C), 0 ≤ γ c`
* `C`: the results of the lot (implicit)
* `γ`: their chances (implicit), with `h0`: not negative
* `S`: the situation after each result

The result is the equation of the two prospects. -/
theorem toProspect_lot {C : Type} [Fintype C] {γ : C → ℝ} (h0 : ∀ c, 0 ≤ γ c)
    (S : C → Situation) :
    (GoalFree.lot γ S).toProspect = Prospect.lot γ fun c => (S c).toProspect := by
  unfold Situation.toProspect GoalFree.lot Prospect.lot
  congr 1
  funext f z
  rw [ENNReal.ofReal_mul (h0 z.1), ← smul_smul]

/-- a choice between two situations, read as a prospect.

* `S`, `T`: the two situations

The result is the equation of the two prospects. -/
theorem toProspect_choice (S T : Situation) :
    (S.choice T).toProspect = S.toProspect.choice T.toProspect := by
  unfold Situation.toProspect Situation.choice Prospect.choice Menu.apart
  congr 1
  funext a z
  rcases a with a | b <;> rcases z with y | z <;> simp

/-- a fair lot in the place of the choice between two situations, read as a prospect.

* `S`, `T`: the two situations

The result is the equation of the two prospects. -/
theorem toProspect_coin (S T : Situation) :
    (S.coin T).toProspect = S.toProspect.coin T.toProspect := by
  have e : ∀ x : ℝ,
      ENNReal.ofReal (x / 2) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal x := fun x => by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  unfold Situation.toProspect Situation.coin Prospect.coin
  congr 1
  funext a z
  rcases z with y | z
  · simp only [Sum.elim_inl]
    rw [e, smul_smul]
  · simp only [Sum.elim_inr]
    rw [e, smul_smul]

/-! ### The metric -/

/-- the best discounted chance of an outcome of a situation.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws
* `r`: the rate
* `y`: the outcome

The result is the equation. -/
theorem best_toProspect {S : Situation} (hS : S.Ok) (r : ℝ) (y : S.Out) :
    S.toProspect.best r y = Real.exp (-(r * S.delay y)) * S.menu.reach y := by
  have h0 : 0 ≤ S.menu.reach y := by
    obtain ⟨i, hi⟩ := S.menu.exists_reach y
    exact hi ▸ (hS.menu i).1 y
  have e : ⨆ a, meanDisc r (S.toProspect.law a y) =
      ENNReal.ofReal (Real.exp (-(r * S.delay y)) * S.menu.reach y) := by
    have h : ∀ a, meanDisc r (S.toProspect.law a y) =
        ENNReal.ofReal (Real.exp (-(r * S.delay y)) * S.menu.law a y) := fun a => by
      change meanDisc r (ENNReal.ofReal (S.menu.law a y) • Measure.dirac (S.delay y)) = _
      rw [meanDisc_smul, meanDisc_dirac, mul_comm, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [h]
    refine le_antisymm (iSup_le fun a => ENNReal.ofReal_le_ofReal ?_) ?_
    · exact mul_le_mul_of_nonneg_left (S.menu.le_reach y a) (Real.exp_pos _).le
    · obtain ⟨i, hi⟩ := S.menu.exists_reach y
      rw [hi]
      exact le_iSup (fun a => ENNReal.ofReal (Real.exp (-(r * S.delay y)) * S.menu.law a y)) i
  unfold Prospect.best
  rw [e, ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le h0)]

/-- the note's metric is the same for a situation and for the prospect that it is.

* `hS`: `S.Ok`
* `ζ`, `r`: the exponent and the rate
* `S`: the situation (implicit), with `hS`: its laws

The result is the equation. -/
theorem prospectPower_toProspect (ζ r : ℝ) {S : Situation} (hS : S.Ok) :
    prospectPower ζ r S.toProspect = power ζ r S := by
  unfold prospectPower power prospectValue value
  congr 2
  exact Finset.sum_congr rfl fun y _ =>
    congrArg (fun b => S.vol y ^ (1 - ζ) * b ^ ζ) (best_toProspect hS r y)

/-! ### The axioms -/

variable {X : Prospect → ℝ}

/-- **One plan at a time**: if each plan of the first prospect is no sooner and no surer than one
plan of the second, then the first has at most the power of the second.

* `[Fintype Ω]`, `[Nonempty A]`, `[Nonempty B]`: `Ω` is finite; `A` is not empty; `B` is not empty
* `hX`: `GoalFree.Prospect.AxiomMorePlans X`
* `hP`: `{ Out := Ω, fin := inst✝², Opt := A, ne := inst✝¹, law := P, vol := v }.Ok`
* `hQ`: `{ Out := Ω, fin := inst✝², Opt := B, ne := inst✝, law := Q, vol := v }.Ok`
* `X`: the metric (implicit), with `hX`: the axiom on further plans
* `Ω`, `v`, `A`, `B`, `P`, `Q`: as in the axiom (implicit), with `hP`, `hQ`: the laws of the two
  prospects
* `h`: to each plan of the first the plan of the second

The result is the inequality. -/
theorem Prospect.AxiomMorePlans.pure (hX : Prospect.AxiomMorePlans X) {Ω : Type} [Fintype Ω]
    {v : Ω → ℝ} {A B : Type} [Nonempty A] [Nonempty B] {P : A → Ω → Measure ℝ}
    {Q : B → Ω → Measure ℝ} (hP : (⟨Ω, A, P, v⟩ : Prospect).Ok) (hQ : (⟨Ω, B, Q, v⟩ : Prospect).Ok)
    (h : ∀ a, ∃ b, ∀ y t, P a y (Iic t) ≤ Q b y (Iic t)) :
    X ⟨Ω, A, P, v⟩ ≤ X ⟨Ω, B, Q, v⟩ := by
  classical
  refine hX Ω v A B P Q hP hQ fun a => ?_
  obtain ⟨b, hb⟩ := h a
  refine ⟨PMF.pure b, fun y t => (hb y t).trans (le_of_eq ?_)⟩
  rw [tsum_eq_single b fun b' hb' => by rw [PMF.pure_apply, ite_eq_right hb', zero_mul],
    PMF.pure_apply, ite_eq_left rfl, one_mul]

/-- **A metric that meets the four shared axioms on prospects meets them on situations.**

* `hX`: `GoalFree.ProspectShared X`
* `X`: the metric (implicit), with `hX`: the axioms on prospects

The result is the list of axioms on situations, for the metric read on them. -/
theorem ProspectShared.fixed (hX : ProspectShared X) :
    AxiomsShared fun S => X S.toProspect := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S Ω _ κ d hS hκ hz hd
    have hN : (S.noise κ d).Ok := ⟨fun i => ⟨fun z => Finset.sum_nonneg fun y _ =>
        mul_nonneg ((hS.menu i).1 y) (hκ.1 y z), by
          change ∑ z, ∑ y, S.menu.law i y * κ y z = 1
          rw [Finset.sum_comm]
          simp only [← Finset.mul_sum, hκ.2, mul_one]
          exact (hS.menu i).2⟩, (hS.toProspect.noise hκ hz).vol, fun z => by
        obtain ⟨y, hy⟩ := hz z
        exact (hS.delay y).trans (hd y z hy)⟩
    refine le_trans ?_ (hX.unsteered S.toProspect Ω κ hS.toProspect hκ hz)
    refine hX.morePlans.pure hN.toProspect (hS.toProspect.noise hκ hz) fun a => ⟨a, fun z t => ?_⟩
    change (ENNReal.ofReal (∑ y, S.menu.law a y * κ y z) • Measure.dirac (d z)) (Iic t) ≤
      (∑ y, ENNReal.ofReal (κ y z) • ENNReal.ofReal (S.menu.law a y) •
        Measure.dirac (S.delay y)) (Iic t)
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg ((hS.menu a).1 y) (hκ.1 y z),
      _root_.smul_apply, smul_eq_mul, Finset.sum_mul, _root_.sum_apply]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [_root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.ofReal_mul ((hS.menu a).1 y), mul_comm (ENNReal.ofReal (S.menu.law a y)), mul_assoc]
    by_cases h0 : κ y z = 0
    · simp [h0]
    · gcongr ENNReal.ofReal _ * (ENNReal.ofReal _ * ?_)
      rw [Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic]
      by_cases ht : d z ≤ t
      · rw [indicator_of_mem (mem_Iic.2 ((hd y z h0).trans ht)), indicator_of_mem (mem_Iic.2 ht)]
        exact le_of_eq rfl
      · rw [indicator_of_notMem (by simpa using ht)]
        exact zero_le
  · intro Ω _ v d M L hv hd hM hL h
    refine hX.morePlans Ω v M.Opt L.Opt _ _
      (Situation.Ok.toProspect (S := ⟨Ω, M, v, d⟩) ⟨hM, hv, hd⟩)
      (Situation.Ok.toProspect (S := ⟨Ω, L, v, d⟩) ⟨hL, hv, hd⟩) fun i => ?_
    obtain ⟨q, h0, h1, h2⟩ := h i
    refine ⟨PMF.ofFintype (fun j => ENNReal.ofReal (q j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j, h1, ENNReal.ofReal_one]), fun y t => ?_⟩
    rw [tsum_fintype]
    change (ENNReal.ofReal (M.law i y) • Measure.dirac (d y)) (Iic t) ≤
      ∑ j, ENNReal.ofReal (q j) * (ENNReal.ofReal (L.law j y) • Measure.dirac (d y)) (Iic t)
    rw [h2 y, ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (h0 j) ((hL j).1 y),
      _root_.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [_root_.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (h0 j), mul_assoc]
  · intro S T hS hT
    change X (S.andThen T).toProspect = X S.toProspect + X T.toProspect
    rw [toProspect_andThen hS]
    exact hX.oneAfterOther _ _ hS.toProspect hT.toProspect
  · obtain ⟨φ, hφ, h⟩ := hX.seenLot
    refine ⟨φ, hφ, fun C _ γ S h0 h1 hS => ?_⟩
    change φ (X (GoalFree.lot γ S).toProspect) = _
    rw [toProspect_lot fun c => (h0 c).le]
    exact h C γ _ h0 h1 fun c => (hS c).toProspect

/-- **A metric that meets the five axioms on prospects meets them on situations.**

* `hX`: `GoalFree.ProspectAxioms X`
* `X`: the metric (implicit), with `hX`: the axioms on prospects

The result is the list of axioms on situations, for the metric read on them. -/
theorem ProspectAxioms.fixed (hX : ProspectAxioms X) :
    GoalFreeAxioms fun S => X S.toProspect := by
  refine ⟨hX.toProspectShared.fixed, fun S T hS hT => ?_⟩
  rw [toProspect_coin, toProspect_choice]
  exact hX.lotForChoice _ _ hS.toProspect hT.toProspect

/-- **On situations a metric that meets the axioms is the note's metric**, with two numbers.

* `hX`: `GoalFree.ProspectAxioms X`
* `X`: the metric (implicit), with `hX`: the axioms on prospects

The result is the existence of the exponent and the rate. -/
theorem ProspectAxioms.exists_numbers (hX : ProspectAxioms X) : ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧
    ∀ S : Situation, S.Ok → X S.toProspect = power ζ r S := goalFree_unique hX.fixed

end GoalFree

end SafeAgents

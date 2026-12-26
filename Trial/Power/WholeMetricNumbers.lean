import Trial.Power.WholeMetricIff

/-!
# Trial: the numbers of the complete weighted metric are determined by its values

`metricAxiomsUnit_iff` (`Trial/Power/WholeMetricIff.lean`) says that a power metric on hierarchies
meets the axioms if and only if it is the metric of the note for some numbers `ζ`, `ω_H`, `ξ`, `η`,
`ω_r` and a unit `κ`. This file adds that there is only one choice of them.

* `metric_numbers_unique`: two choices with the same values on every hierarchy of the class are the
  same. Which hierarchies tell them apart: for `ζ` a gate that opens with the probability 1/2 and
  for `ω_H` a sure wait (`par_eq`); for `ξ` one player who stands for two humans
  (`oneMove_metricP`); for `η` one move without a wait to one of two later values, for `ω_r` and `κ`
  one move with the wait 1 to two later values (`lowRule_numbers`).
* `metricAxiomsUnit_iff_unique`: the characterisation with "exactly one": a power metric meets the
  axioms with a free unit if and only if there is exactly one choice of the six numbers (`Numbers`,
  with the signs of `Numbers.Ok`) for which it has the values of the note's metric.

Not determined: the number `β_r` in `MetricPar`, which belongs to the robot's rule and occurs in no
value, and the yardstick `p₀`, which is given.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace WholeMetric

variable {A Ar : Type}

/-! ### The numbers of the rule for one move -/

/-- **One present power tells the numbers of the rule of level L**: if the rules with the numbers
`η, ω, c` and `η', ω', c'` give the same value at every law of a move, where `c` is the present
power that the rule reads, then the numbers are the same.

* `η`, `η'`: the exponents (implicit)
* `ω`, `ω'`: the discount rates (implicit)
* `c`, `c'`: the present powers (implicit)
* `hη`, `hη'`: the exponents are positive
* `hω`, `hω'`: the rates are positive
* `h`: the rules agree at every law of a move

The result is `η = η'`, `ω = ω'` and `c = c'`. -/
theorem lowRule_numbers {η η' ω ω' c c' : ℝ} (hη : 0 < η) (hη' : 0 < η') (hω : 0 < ω)
    (hω' : 0 < ω') (h : ∀ lam : Meas ℝ (ℝ × ℝ), IsMoveLaw lam →
      lowRule η (expFactor ω) c lam = lowRule η' (expFactor ω') c' lam) :
    η = η' ∧ ω = ω' ∧ c = c' := by
  have ha : IsDisc (expFactor ω) := isDisc_exp hω
  have ha' : IsDisc (expFactor ω') := isDisc_exp hω'
  have hc : ∀ {ζ : ℝ}, 0 < ζ → ∀ {b : ℝ → ℝ}, IsDisc b → ∀ (q : ℝ) (μ : Meas ℝ ℝ),
      lowRule ζ b q (afterWait 0 μ) = certEquiv ζ μ := fun hζ b hb q μ => by
    rw [lowRule, lowMean_chance hb, certEquiv, ite_eq_right hζ.ne']
    rfl
  have e : η = η' := certEquiv_unique fun μ hμ => by
    rw [← hc hη ha c, ← hc hη' ha' c']
    exact h _ (isMoveLaw_afterWait le_rfl hμ)
  subst e
  have e : ∀ x : ℝ, (1 - expFactor ω 1) * lowOf η c + expFactor ω 1 * lowOf η x =
      (1 - expFactor ω' 1) * lowOf η c' + expFactor ω' 1 * lowOf η x := fun x => by
    have e := congrArg (lowOf η) (h _ (isMoveLaw_pure zero_le_one x))
    rwa [lowRule, lowRule, lowOf_levelL hη.ne' (lowMean_pos ha η c (isMoveLaw_pure zero_le_one x)),
      lowOf_levelL hη.ne' (lowMean_pos ha' η c' (isMoveLaw_pure zero_le_one x)), lowMean_pure,
      lowMean_pure] at e
  have hlt : lowOf η 1 < lowOf η 0 := (lowOf_lt_iff hη).2 one_pos
  have e1 : expFactor ω 1 = expFactor ω' 1 := by
    have h' : (expFactor ω 1 - expFactor ω' 1) * (lowOf η 0 - lowOf η 1) = 0 := by
      linarith [e 0, e 1]
    rcases mul_eq_zero.1 h' with h' | h' <;> linarith
  have e2 : ω = ω' := by
    have h' := Real.exp_injective e1
    linarith
  refine ⟨rfl, e2, lowOf_inj hη.ne' ?_⟩
  have h' : (1 - expFactor ω 1) * (lowOf η c - lowOf η c') = 0 := by
    have h'' := e 0
    rw [← e1] at h''
    linarith
  rcases mul_eq_zero.1 h' with h' | h'
  · exact absurd h' (sub_pos.2 (ha.lt_one 1 one_pos)).ne'
  · linarith

/-! ### One move with nobody aiming -/

/-- the hierarchy of one move belongs to the class: nobody aims at anything there.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `H`: the players (implicit)
* `ω`: the numbers of humans (implicit)
* `hω`: they are positive
* `ar`: the robot's action
* `lam`: the law of the wait and the later value (implicit)
* `h`: it is the law of a move
* `Vbar`: the counts at the edge (implicit)
* `hV`: they are at least 1

The result is `MetricClass` for that hierarchy. -/
theorem oneMove_class {H : Type} {ω : H → ℝ} (hω : ∀ h, 0 < ω h) (ar : Ar)
    {lam : Meas ℝ (ℝ × ℝ)} (h : IsMoveLaw lam)
    {Vbar : H → Sit Unit (fun _ => Option lam.support) → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) :
    MetricClass Unit _ (oneMoveHier ω ar lam : Hierarchy ℝ ℝ H A Ar Unit _) Vbar where
  timed := oneMove_timed hω ar h
  aim_nonneg _ _ _ _ d hd := by
    change d ∈ (0 : Meas ℝ ℝ).support at hd
    rw [Finsupp.support_zero] at hd
    exact absurd hd (Finset.notMem_empty d)
  one_le := hV

/-- **The note's power now at the start of the hierarchy of one move**, for one player: there is no
waypoint, so the count is 1 and only the number of humans counts.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `m`: the parameters
* `hp`: the yardstick is positive
* `w`: the number of humans for whom the player stands (implicit)
* `hw`: it is positive
* `ar`: the robot's action
* `lam`: the law of the wait and the later value (implicit)
* `h`: it is the law of a move
* `Vbar`: the counts at the edge (implicit)
* `hV`: they are at least 1

The result is `P = −(1/ξ) log₂ w` at the start. -/
theorem oneMove_metricP (m : MetricPar) (hp : 0 < m.p₀) {w : ℝ} (hw : 0 < w) (ar : Ar)
    {lam : Meas ℝ (ℝ × ℝ)} (h : IsMoveLaw lam)
    {Vbar : Unit → Sit Unit (fun _ => Option lam.support) → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) :
    (oneMoveHier (fun _ : Unit => w) ar lam : Hierarchy ℝ ℝ Unit A Ar Unit _).metricP m Vbar
      (oneMoveStart lam) = -(1 / m.ξ) * Real.logb 2 w := by
  have hs : (oneMoveHier (fun _ : Unit => w) ar lam : Hierarchy ℝ ℝ Unit A Ar Unit _).metricV
      m Vbar () (oneMoveStart lam) = 1 := by
    rw [metricV_shows (oneMove_class (fun _ => hw) ar h hV) m hp (D := 0)
      ⟨rfl, rfl, rfl⟩, dataCount_zero]
  show levelP m.ξ _ (fun u : Unit => Hierarchy.metricI _ m Vbar u (oneMoveStart lam)) = _
  rw [levelP, Fintype.sum_unique]
  show -(1 / m.ξ) * Real.logb 2 (w * (2 : ℝ) ^ (-(m.ξ * levelI m.ζ _))) = _
  rw [hs, levelI, Real.logb_one, mul_zero, mul_zero, neg_zero, Real.rpow_zero, mul_one]

/-- the note's long-term power at the start of the hierarchy of one move is the rule at the present
power of the unit.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `m`: the parameters
* `hp`: the yardstick is positive
* `hη`, `hω`: the exponent and the rate of level L are positive
* `κ`: the unit (implicit)
* `hκ`: it is positive
* `ar`: the robot's action
* `lam`: the law of the wait and the later value (implicit)
* `h`: it is the law of a move

The result is `L = R(−(1/η) log₂ κ, lam)` for the rule `R` of the note. -/
theorem oneMove_metricL (m : MetricPar) (hp : 0 < m.p₀) (hη : 0 < m.η) (hω : 0 < m.ωr) {κ : ℝ}
    (hκ : 0 < κ) (ar : Ar) {lam : Meas ℝ (ℝ × ℝ)} (h : IsMoveLaw lam) :
    (oneMoveHier (fun _ : Unit => 1) ar lam : Hierarchy ℝ ℝ Unit A Ar Unit _).metricLUnit m κ
      (fun _ _ => 1) (oneMoveEdge lam) (oneMoveStart lam) =
        lowRule m.η (expFactor m.ωr) (levelL m.η κ) lam := by
  have hT : (oneMoveHier (fun _ : Unit => 1) ar lam : Hierarchy ℝ ℝ Unit A Ar Unit _).Timed :=
    oneMove_timed (fun _ => one_pos) ar h
  obtain ⟨he, hs⟩ := metricLUnit_rule hT m hη hω hκ (fun _ _ => 1) (oneMoveEdge lam)
  have hi : ¬ (oneMoveHier (fun _ : Unit => 1) ar lam : Hierarchy ℝ ℝ Unit A Ar Unit _).IsEdge
      (oneMoveStart lam) := fun hs' => Bool.false_ne_true hs'.2
  rw [hs _ hi, oneMove_metricP m hp one_pos ar h fun _ _ => le_rfl,
    Real.logb_one, mul_zero, zero_add, oneMove_data _ ar lam _ he]

/-! ### The theorem -/

/-- **The numbers of the metric are determined by its values**: if two choices of the numbers give
the same count, the same power now and the same long-term power on every hierarchy of the class,
they are the same choice.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `m`, `m'`: the parameters (implicit)
* `κ`, `κ'`: the units of long-term power (implicit)
* `hp`: the yardstick is positive
* `hp'`: it is the same in both
* `hζ`: the exponent of the count of `m` is positive
* `hωH`: the discount rate of the humans of `m` is not negative
* `hξ`: the exponent of the aggregate of `m` is positive
* `hη`, `hη'`: the exponents of level L are positive
* `hω`, `hω'`: the rates of level L are positive
* `hκ`, `hκ'`: the units are positive
* `h`: the values agree

The result is the equality of `ζ`, `ω_H`, `ξ`, `η`, `ω_r` and `κ`. -/
theorem metric_numbers_unique [Nonempty Ar] {m m' : MetricPar} {κ κ' : ℝ} (hp : 0 < m.p₀)
    (hp' : m'.p₀ = m.p₀) (hζ : 0 < m.ζ) (hωH : 0 ≤ m.ωH) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hη' : 0 < m'.η) (hω : 0 < m.ωr) (hω' : 0 < m'.ωr) (hκ : 0 < κ) (hκ' : 0 < κ')
    (h : ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
        Hy.metricV m Vbar = Hy.metricV m' Vbar ∧ Hy.metricP m Vbar = Hy.metricP m' Vbar ∧
          ∀ Lbar, Hy.metricLUnit m κ Vbar Lbar = Hy.metricLUnit m' κ' Vbar Lbar) :
    m.ζ = m'.ζ ∧ m.ωH = m'.ωH ∧ m.ξ = m'.ξ ∧ m.η = m'.η ∧ m.ωr = m'.ωr ∧ κ = κ' := by
  obtain ⟨ar⟩ := ‹Nonempty Ar›
  have : Nonempty Ar := ⟨ar⟩
  obtain ⟨e1, e2⟩ := par_eq (M := (noteMetric m κ : HierMetric A Ar))
    ((metricAxiomsUnit_iff hp _).2 ⟨m, κ, rfl, hζ, hωH, hξ, hη, hω, hκ,
      fun _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩).now.across Unit Unit hp rfl hp' hζ
    (fun _ _ _ _ _ => rfl) (fun ι St Hy Vbar hC => (h Unit ι St Hy Vbar hC).1)
  have hl : IsMoveLaw (Meas.pure ((0 : ℝ), (0 : ℝ))) := isMoveLaw_pure le_rfl 0
  have e3 : m.ξ = m'.ξ := by
    have e := congrFun (h Unit Unit _ _ (fun _ _ => 1)
      (oneMove_class (A := A) (fun _ => two_pos) ar hl fun _ _ => le_rfl)).2.1 (oneMoveStart _)
    rw [oneMove_metricP m hp two_pos ar hl fun _ _ => le_rfl,
      oneMove_metricP m' (hp' ▸ hp) two_pos ar hl fun _ _ => le_rfl,
      Real.logb_self_eq_one one_lt_two, mul_one, mul_one, neg_inj, one_div, one_div, inv_inj] at e
    exact e
  obtain ⟨e4, e5, e6⟩ := lowRule_numbers hη hη' hω hω' (c := levelL m.η κ) (c' := levelL m'.η κ')
    fun lam hlam => by
      rw [← oneMove_metricL (A := A) m hp hη hω hκ ar hlam,
        ← oneMove_metricL (A := A) m' (hp' ▸ hp) hη' hω' hκ' ar hlam]
      exact congrFun ((h Unit Unit _ _ _
        (oneMove_class (fun _ => one_pos) ar hlam fun _ _ => le_rfl)).2.2 _) _
  refine ⟨e1, e2, e3, e4, e5, ?_⟩
  rw [← lowOf_levelL hη.ne' hκ, e6, e4, lowOf_levelL hη'.ne' hκ']

/-! ### Exactly one choice of six numbers -/

/-- **The six free numbers of the complete weighted metric.** -/
@[ext] structure Numbers where
  /-- `ζ`: the exponent of the capabilities in the count, which rewards sureness -/
  ζ : ℝ
  /-- `ω_H`: the rate at which the humans discount the wait until a waypoint -/
  ωH : ℝ
  /-- `ξ`: the exponent of the aggregate over the humans, their inequality aversion -/
  ξ : ℝ
  /-- `η`: the exponent of level L -/
  η : ℝ
  /-- `ω_r`: the rate at which level L discounts -/
  ωr : ℝ
  /-- `κ`: the unit of long-term power -/
  κ : ℝ

/-- **The signs of the six numbers.**

* `n`: the numbers

The result is a proposition, the conjunction of the fields. -/
structure Numbers.Ok (n : Numbers) : Prop where
  /-- `ζ` is positive -/
  ζ_pos : 0 < n.ζ
  /-- `ω_H` is not negative; with 0 the humans do not discount -/
  ωH_nonneg : 0 ≤ n.ωH
  /-- `ξ` is positive -/
  ξ_pos : 0 < n.ξ
  /-- `η` is positive -/
  η_pos : 0 < n.η
  /-- `ω_r` is positive -/
  ωr_pos : 0 < n.ωr
  /-- `κ` is positive -/
  κ_pos : 0 < n.κ

/-- the parameters of the note with these numbers. The number `β_r` of the robot's rule occurs in no
value of the metric; it is set to 0.

* `n`: the numbers
* `p₀`: the yardstick

The result is `MetricPar`. -/
def Numbers.par (n : Numbers) (p₀ : ℝ) : MetricPar where
  ζ := n.ζ
  ξ := n.ξ
  η := n.η
  β := 0
  p₀ := p₀
  ωH := n.ωH
  ωr := n.ωr

/-- **Two power metrics have the same values** on every hierarchy of the class, for every finite
type of players that is not empty.

* `A`, `Ar`: the actions (implicit)
* `M`, `M'`: the two power metrics

The result is a proposition. -/
def _root_.SafeAgents.HierMetric.Same (M M' : HierMetric A Ar) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
      M.V H ι St Hy Vbar = M'.V H ι St Hy Vbar ∧ M.I H ι St Hy Vbar = M'.I H ι St Hy Vbar ∧
        M.P H ι St Hy Vbar = M'.P H ι St Hy Vbar ∧
          ∀ Lbar, M.L H ι St Hy Vbar Lbar = M'.L H ι St Hy Vbar Lbar

/-- **The characterisation with exactly one choice of the numbers**: a power metric on hierarchies
of models meets the axioms with a free unit of long-term power if and only if there is exactly one
choice of the six numbers, with the signs of `Numbers.Ok`, for which it has the values of the note's
metric on every hierarchy of the class.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: it is positive
* `M`: the power metric

The result is the equivalence. -/
theorem metricAxiomsUnit_iff_unique [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (M : HierMetric A Ar) :
    MetricAxiomsUnit M p₀ ↔
      ∃! n : Numbers, n.Ok ∧ M.Same (noteMetric (n.par p₀) n.κ) := by
  rw [metricAxiomsUnit_iff hp M]
  constructor
  · rintro ⟨m, κ, rfl, h1, h2, h3, h4, h5, h6, h⟩
    refine ⟨⟨m.ζ, m.ωH, m.ξ, m.η, m.ωr, κ⟩, ⟨⟨h1, h2, h3, h4, h5, h6⟩, h⟩, fun n hn => ?_⟩
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := metric_numbers_unique (A := A) (Ar := Ar)
      (m := n.par m.p₀) (m' := m) (κ := n.κ) (κ' := κ) hp rfl hn.1.ζ_pos hn.1.ωH_nonneg
      hn.1.ξ_pos hn.1.η_pos h4 hn.1.ωr_pos h5 hn.1.κ_pos h6 fun H _ _ ι St Hy Vbar hC =>
        ⟨(hn.2 H ι St Hy Vbar hC).1.symm.trans (h H ι St Hy Vbar hC).1,
          (hn.2 H ι St Hy Vbar hC).2.2.1.symm.trans (h H ι St Hy Vbar hC).2.2.1,
          fun Lbar => ((hn.2 H ι St Hy Vbar hC).2.2.2 Lbar).symm.trans
            ((h H ι St Hy Vbar hC).2.2.2 Lbar)⟩
    exact Numbers.ext e1 e2 e3 e4 e5 e6
  · rintro ⟨n, ⟨ho, h⟩, -⟩
    exact ⟨n.par p₀, n.κ, rfl, ho.ζ_pos, ho.ωH_nonneg, ho.ξ_pos, ho.η_pos, ho.ωr_pos, ho.κ_pos, h⟩

end WholeMetric

end SafeAgents

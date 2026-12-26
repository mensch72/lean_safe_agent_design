import Trial.Power.RandMetricIff
import Trial.Power.RandNeededCuts
import Trial.Power.WholeMetricClauses

/-!
# Trial: the complete list for durations with any law, without the axioms that follow

`TimeMetricAxioms` (`RandMetric.lean`) characterises the complete metric of the published note on
hierarchies whose durations may have any law. It asks ten axioms on the count, two on the power of
one player, five on the power of all players and eight on the rule for one move; the axiom (L2) on
cuts has four clauses. So there are 28 conditions. Three of them follow from the others:

* **(V5) a larger probability counts more**, from two parts of (V4) and the axiom on bits
  (`likelier_of_rest`). The axiom that an earlier arrival does not count less compares laws with
  different masses too. So a larger probability does not count less. If two probabilities `q < p′`
  counted alike, the same chance `1 − p′` could be added to both: then the probability
  `q + 1 − p′ < 1` would count like certainty, at the cost of no bit.
* the steady state (L5′) and the clause of (L2) that two chance moves without a wait are one
  (`RandNeededSteady.lean`, `RandNeededCuts.lean`).

`TimeMetricClause` lists the other 25. **`timeMetricAxioms_iff_short`**: a metric meets the axioms
if and only if it follows four functions that meet these 25 conditions. `RandNeededCountHier.lean`
shows that none of the 25 can be left out.

**Status**: every theorem is proved in Lean, with the standard axioms only. Definitions for review:
`TimeCountClause`, `TimeCountClause.Holds`, `TimeMetricClause`, `TimeMetricClause.Holds`,
`TimeMetric.Follows`.
-/

namespace SafeAgents

open MeasureTheory Set WholeCount WholeLow WholeAgg WholeMetric
open scoped ENNReal

/-! ### The conditions by name -/

/-- **The axioms on the count that are left, by name** (for review): those of `TimeCountAxioms`
without the one that a larger probability counts more. `TimeCountClause.Holds` says what each name
means. -/
inductive WholeCount.TimeCountClause
  /-- (V0) with no waypoint the count is 1 -/
  | theEnd
  /-- (V1) of the weight of the action and the volume only the product counts -/
  | sameData
  /-- (V2) the difference that a waypoint makes does not depend on the other waypoints -/
  | separate
  /-- (V3) a goal is a path: waypoints after a waypoint may be listed as waypoints themselves -/
  | flat
  /-- (V4) if by every time the arrival is at least as likely, the waypoint does not count less -/
  | sooner
  /-- (V4) some wait leaves something -/
  | someWait
  /-- (V4) laws that count alike may be exchanged -/
  | exchange
  /-- (V5) one more goal as good as staying doubles the count -/
  | unit
  /-- (V6) a state split in two counts the same -/
  | split

/-- **A function of the data meets the axiom with the given name** (for review); the statements are
the fields of `TimeCountAxioms`.

* `Φ`: the function of the data
* the last argument: the name

The result is a proposition. -/
def WholeCount.TimeCountClause.Holds (Φ : Multiset TimeDatum → ℝ) : TimeCountClause → Prop
  | .theEnd => Φ 0 = 1
  | .sameData => ∀ m : Multiset TimeDatum, (∀ e ∈ m, e.Good) → Φ m = Φ (m.map TimeDatum.joint)
  | .separate => ∀ (e : TimeDatum) m n, e.Good → (∀ a ∈ m, a.Good) → (∀ a ∈ n, a.Good) →
      Φ (e ::ₘ m) - Φ m = Φ (e ::ₘ n) - Φ n
  | .flat => ∀ (k : TimeDatum) m n, k.Good → (∀ a ∈ m, a.Good) → (∀ a ∈ n, a.Good) → 1 ≤ Φ m →
      Φ ({ k with later := Φ m } ::ₘ n) = Φ ({ k with later := Φ 0 } ::ₘ (m.map k.after + n))
  | .sooner => ∀ (k : TimeDatum) (μ : Measure ℝ) n, k.Good → IsTimeLaw μ → (∀ a ∈ n, a.Good) →
      (∀ t, k.law (Iic t) ≤ μ (Iic t)) → Φ (k ::ₘ n) ≤ Φ ({ k with law := μ } ::ₘ n)
  | .someWait => ∃ d p : ℝ, 0 < d ∧ 0 < p ∧ p ≤ 1 ∧ ∀ (k : TimeDatum) n, k.Good →
      (∀ a ∈ n, a.Good) → Φ ({ k with law := ENNReal.ofReal p • Measure.dirac 0 } ::ₘ n) ≤
        Φ ({ k with law := Measure.dirac d } ::ₘ n)
  | .exchange => ∀ (k : TimeDatum) (μ ν : Measure ℝ) n, k.Good → IsTimeLaw μ →
      IsTimeLaw (k.law + ν) → IsTimeLaw (μ + ν) → (∀ a ∈ n, a.Good) →
        Φ (k ::ₘ n) = Φ ({ k with law := μ } ::ₘ n) →
          Φ ({ k with law := k.law + ν } ::ₘ n) = Φ ({ k with law := μ + ν } ::ₘ n)
  | .unit => Φ {⟨1, 1, Measure.dirac 0, Φ 0⟩} = 2 * Φ 0
  | .split => ∀ (k : TimeDatum) (v v' : ℝ) n, 0 < v → 0 < v' → k.Good → (∀ a ∈ n, a.Good) →
      Φ ({ k with vol := v + v' } ::ₘ n) =
        Φ ({ k with vol := v, law := ENNReal.ofReal (v / (v + v')) • k.law } ::ₘ
          { k with vol := v', law := ENNReal.ofReal (v' / (v + v')) • k.law } ::ₘ n)

/-- **The conditions that are left of the complete list, by name** (for review): 25 of the 28
conditions of `TimeMetricAxioms`. The other three follow (`timeParts_iff_short`).
`TimeMetricClause.Holds` says what each name means. -/
inductive WholeMetric.TimeMetricClause
  /-- one of the nine axioms on the count

  * `a`: an element of `WholeCount.TimeCountClause` -/
  | count (a : TimeCountClause)
  /-- no waypoint, no power -/
  | noPower
  /-- halving a chance costs one bit -/
  | bits
  /-- an axiom (P1) to (P5) on the power of all players

  * `b`: a clause of the list of axioms -/
  | together (b : AggClause)
  /-- moves, (L1): without a wait the present power plays no role -/
  | noTime
  /-- moves, (L2): a wait at constant present power may be cut in two -/
  | cutWait
  /-- moves, (L2): chance may be resolved before a wait -/
  | chanceBefore
  /-- moves, (L2): chance may be resolved after a wait -/
  | chanceAfter
  /-- moves, (L3): a common shift of the present power and of all later values shifts the value -/
  | shift
  /-- moves, (L4): strictly increasing in each later value -/
  | monoLater
  /-- moves, (L4): strictly increasing in the present power, for a positive wait -/
  | monoPower
  /-- moves, (L6): no present power makes up for everything that comes later -/
  | noCompTime
  /-- moves, (L7): only the joint law of the time and of the later value counts -/
  | lawOnly

/-- **A condition of the shorter list holds** (for review).

* `Φ`: the count as a function of the data of the waypoints
* `f`: the power of one player as a function of the count
* `Ψ`: the power of all players as a function of the numbers of humans and the powers
* `R`: the rule for one move
* the last argument: the condition

The result is the axiom or clause with that name, read for the function that it is about. -/
def WholeMetric.TimeMetricClause.Holds (Φ : Multiset TimeDatum → ℝ) (f : ℝ → ℝ)
    (Ψ : Multiset (ℝ × ℝ) → ℝ) (R : MoveRule RandTime) : TimeMetricClause → Prop
  | .count a => a.Holds Φ
  | .noPower => f (Φ 0) = 0
  | .bits => ∀ (k : TimeDatum) (n : Multiset TimeDatum) (c x x' : ℝ), 0 < c → c ≤ 1 → 1 ≤ x →
      1 ≤ x' → k.Good → (∀ a ∈ n, a.Good) →
        Φ ({ k with law := ENNReal.ofReal c • Measure.dirac 0, later := x } ::ₘ n) =
          Φ ({ k with law := Measure.dirac 0, later := x' } ::ₘ n) → f x' = f x + Real.logb 2 c
  | .together b => b.Holds Ψ
  | .noTime => AxiomNoTime R
  | .cutWait => AxiomCutWait R
  | .chanceBefore => AxiomChanceBefore R
  | .chanceAfter => AxiomChanceAfter R
  | .shift => AxiomShift R
  | .monoLater => AxiomMonoLater R
  | .monoPower => AxiomMonoPower R
  | .noCompTime => WholeLow.AxiomNoComp R
  | .lawOnly => AxiomLawOnly R

/-! ### A larger probability counts more -/

/-- two chances to be there at once add up.

* `ha`, `hb`: `0 ≤ a`; `0 ≤ b`
* `a`, `b`: the two chances (implicit), with `ha`, `hb`: they are not negative

The result is `a δ₀ + b δ₀ = (a + b) δ₀`. -/
theorem ofReal_smul_dirac_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal a • Measure.dirac (0 : ℝ) + ENNReal.ofReal b • Measure.dirac 0 =
      ENNReal.ofReal (a + b) • Measure.dirac 0 := by
  rw [ENNReal.ofReal_add ha hb, add_smul]

/-- a chance to be there at once is a law of a wait.

* `hp`: `p ≤ 1`
* `p`: the chance (implicit), with `hp`: it is at most 1

The result is `IsTimeLaw (p δ₀)`. -/
theorem isTimeLaw_now {p : ℝ} (hp : p ≤ 1) :
    IsTimeLaw (ENNReal.ofReal p • Measure.dirac (0 : ℝ)) :=
  (isTimeLaw_dirac le_rfl).smul (by simpa using hp)

/-- **(V5) that a larger probability counts more follows** from two parts of (V4) and the axiom on
bits.

* `hp`, `hpp`, `hp'`, `hk`: `0 ≤ p`; `p < p'`; `p' ≤ 1`; `k.Good`
* `hn`: `∀ a ∈ n, a.Good`
* `Φ`, `f`: the count from the data and the power from the count (implicit)
* `hs`: an earlier arrival does not count less
* `he`: laws that count alike may be exchanged
* `hf`: halving a chance to be there at once costs one bit of power
* `k`: a waypoint, with `hk`: it is good; its law is replaced
* `p`, `p'`: the two chances to be there at once, with `hp`: `0 ≤ p`, `hpp`: `p < p'`,
  `hp'`: `p' ≤ 1`
* `n`: the other waypoints, with `hn`: they are good

The result is that the chance `p'` counts more, the field `likelier` of `TimeCountAxioms`. -/
theorem likelier_of_rest {Φ : Multiset TimeDatum → ℝ} {f : ℝ → ℝ}
    (hs : TimeCountClause.sooner.Holds Φ) (he : TimeCountClause.exchange.Holds Φ)
    (hf : ∀ (k : TimeDatum) (n : Multiset TimeDatum) (c x x' : ℝ), 0 < c → c ≤ 1 → 1 ≤ x →
      1 ≤ x' → k.Good → (∀ a ∈ n, a.Good) →
        Φ ({ k with law := ENNReal.ofReal c • Measure.dirac 0, later := x } ::ₘ n) =
          Φ ({ k with law := Measure.dirac 0, later := x' } ::ₘ n) → f x' = f x + Real.logb 2 c)
    (k : TimeDatum) (p p' : ℝ) (n : Multiset TimeDatum) (hp : 0 ≤ p) (hpp : p < p') (hp' : p' ≤ 1)
    (hk : k.Good) (hn : ∀ a ∈ n, a.Good) :
    Φ ({ k with law := ENNReal.ofReal p • Measure.dirac 0 } ::ₘ n) <
      Φ ({ k with law := ENNReal.ofReal p' • Measure.dirac 0 } ::ₘ n) := by
  have good : ∀ c : ℝ, c ≤ 1 →
      TimeDatum.Good { k with law := ENNReal.ofReal c • Measure.dirac 0 } := fun c hc =>
    ⟨hk.act_pos, hk.vol_pos, isTimeLaw_now hc, hk.one_le⟩
  have mono : ∀ c c' : ℝ, c ≤ c' → c' ≤ 1 →
      Φ ({ k with law := ENNReal.ofReal c • Measure.dirac 0 } ::ₘ n) ≤
        Φ ({ k with law := ENNReal.ofReal c' • Measure.dirac 0 } ::ₘ n) := fun c c' h h' =>
    hs { k with law := ENNReal.ofReal c • Measure.dirac 0 } _ n (good c (h.trans h'))
      (isTimeLaw_now h') hn fun t => by
        show (ENNReal.ofReal c • Measure.dirac (0 : ℝ)) (Iic t) ≤
          (ENNReal.ofReal c' • Measure.dirac (0 : ℝ)) (Iic t)
        rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _
  -- half-way between the two chances
  obtain ⟨q, hq, hpq, hqp⟩ : ∃ q : ℝ, 0 < q ∧ p ≤ q ∧ q < p' :=
    ⟨(p + p') / 2, by linarith, by linarith, by linarith⟩
  refine (mono p q hpq (hqp.le.trans hp')).trans_lt
    (lt_of_le_of_ne (mono q p' hqp.le hp') fun e => ?_)
  have h0 : 0 ≤ 1 - p' := sub_nonneg.2 hp'
  have e1 := ofReal_smul_dirac_add hq.le h0
  have e2 : ENNReal.ofReal p' • Measure.dirac (0 : ℝ) + ENNReal.ofReal (1 - p') • Measure.dirac 0 =
      Measure.dirac 0 := by
    rw [ofReal_smul_dirac_add (hq.le.trans hqp.le) h0, add_sub_cancel, ENNReal.ofReal_one, one_smul]
  have h1 := he { k with law := ENNReal.ofReal q • Measure.dirac 0 }
    (ENNReal.ofReal p' • Measure.dirac 0) (ENNReal.ofReal (1 - p') • Measure.dirac 0) n
    (good q (hqp.le.trans hp')) (isTimeLaw_now hp') (by
      show IsTimeLaw (ENNReal.ofReal q • Measure.dirac (0 : ℝ) + _)
      rw [e1]
      exact isTimeLaw_now (by linarith)) (by
      rw [e2]
      exact isTimeLaw_dirac le_rfl) hn e
  have h2 : Φ ({ k with law := ENNReal.ofReal (q + (1 - p')) • Measure.dirac 0 } ::ₘ n) =
      Φ ({ k with law := Measure.dirac 0 } ::ₘ n) :=
    (congrArg (fun L => Φ ({ k with law := L } ::ₘ n)) e1.symm).trans
      (h1.trans (congrArg (fun L => Φ ({ k with law := L } ::ₘ n)) e2))
  have h3 := hf k n (q + (1 - p')) k.later k.later (by linarith) (by linarith) hk.one_le hk.one_le
    hk hn h2
  have h4 : Real.logb 2 (q + (1 - p')) < 0 :=
    Real.logb_neg one_lt_two (by linarith) (by linarith)
  linarith

/-! ### The shorter list says the same -/

/-- **The shorter list says the same**: the axioms on the four functions hold if and only if the 25
conditions of the shorter list hold.

* `Φ`, `f`, `Ψ`, `R`: the four functions, as in `TimeMetricClause.Holds`

The result is the equivalence. -/
theorem timeParts_iff_short (Φ : Multiset TimeDatum → ℝ) (f : ℝ → ℝ) (Ψ : Multiset (ℝ × ℝ) → ℝ)
    (R : MoveRule RandTime) :
    (TimeCountAxioms Φ ∧ PowerAxioms Φ f ∧ AggAxioms Ψ ∧ LowAxiomsUnit R ∧ AxiomLawOnly R) ↔
      ∀ c : TimeMetricClause, c.Holds Φ f Ψ R := by
  constructor
  · rintro ⟨h, hf, hΨ, hR, h7⟩ c
    cases c with
    | count a =>
      cases a
      exacts [h.theEnd, h.sameData, h.separate, h.flat, h.sooner, h.someWait, h.exchange, h.unit,
        h.split]
    | together b => exact (aggAxioms_iff_clauses Ψ).1 hΨ b
    | noPower => exact hf.noPower
    | bits => exact hf.bits
    | noTime => exact hR.noTime
    | cutWait => exact hR.cut.cutWait
    | chanceBefore => exact hR.cut.chanceBefore
    | chanceAfter => exact hR.cut.chanceAfter
    | shift => exact hR.shift
    | monoLater => exact hR.monoLater
    | monoPower => exact hR.monoPower
    | noCompTime => exact hR.noComp
    | lawOnly => exact h7
  · intro h
    obtain ⟨hs, h7⟩ := (lowAxiomsShort_iff_clauses R).2 ⟨h .noTime, h .cutWait, h .chanceBefore,
      h .chanceAfter, h .shift, h .monoLater, h .monoPower, h .noCompTime, h .lawOnly⟩
    exact ⟨⟨h (.count .theEnd), h (.count .sameData), h (.count .separate), h (.count .flat),
      h (.count .sooner), h (.count .someWait), h (.count .exchange),
      likelier_of_rest (h (.count .sooner)) (h (.count .exchange)) (h .bits), h (.count .unit),
      h (.count .split)⟩, ⟨h .noPower, h .bits⟩,
      (aggAxioms_iff_clauses Ψ).2 fun b => h (.together b), (lowAxiomsUnit_iff_short R h7).2 hs, h7⟩

variable {A Ar : Type}

/-- **A power metric follows four functions** (for review), on every hierarchy of the class: the
count follows `Φ`, the power of each player is `f` of the count, the power of all players is `Ψ` of
the numbers of humans and the powers, and long-term power follows the rule `R`. It is the second
part of `TimeMetricAxioms`.

* `A`, `Ar`: the actions of the players and of the robot (implicit)
* `M`: the metric
* `p₀`: the yardstick, the weight of volume 1
* `Φ`, `f`, `Ψ`, `R`: the four functions

The result is a proposition. -/
def TimeMetric.Follows (M : TimeMetric A Ar) (p₀ : ℝ) (Φ : Multiset TimeDatum → ℝ) (f : ℝ → ℝ)
    (Ψ : Multiset (ℝ × ℝ) → ℝ) (R : MoveRule RandTime) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (Vbar : H → Sit ι St → ℝ), TimeClass ι St Hy Vbar →
      Hy.CountFollows p₀ Φ Vbar (M.V H ι St Hy Vbar) ∧
      (∀ h s, M.I H ι St Hy Vbar h s = f (M.V H ι St Hy Vbar h s)) ∧
      (∀ s, M.P H ι St Hy Vbar s = Ψ (Hy.profileAt (M.I H ι St Hy Vbar) s)) ∧
      ∀ Lbar : Sit ι St → ℝ,
        (∀ s, Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s = Lbar s) ∧
        ∀ s, ¬ Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s =
          R (M.P H ι St Hy Vbar s) (Hy.nextData (M.L H ι St Hy Vbar Lbar) s)

/-- **The shorter list characterises the same metrics.**

* `A`, `Ar`: the actions (implicit)
* `M`: a power metric on hierarchies with random durations
* `p₀`: the yardstick

The result is: `M` meets `TimeMetricAxioms` if and only if it follows four functions that meet the
25 conditions of `TimeMetricClause`. By `timeMetricAxioms_iff_unique` these are the metrics with the
values of the note's metric for one choice of the six numbers. -/
theorem timeMetricAxioms_iff_short (M : TimeMetric A Ar) (p₀ : ℝ) :
    TimeMetricAxioms M p₀ ↔ ∃ (Φ : Multiset TimeDatum → ℝ) (f : ℝ → ℝ)
      (Ψ : Multiset (ℝ × ℝ) → ℝ) (R : MoveRule RandTime),
        (∀ c : TimeMetricClause, c.Holds Φ f Ψ R) ∧ M.Follows p₀ Φ f Ψ R :=
  ⟨fun ⟨Φ, f, Ψ, R, h, hM⟩ => ⟨Φ, f, Ψ, R, (timeParts_iff_short Φ f Ψ R).1 h, hM⟩,
    fun ⟨Φ, f, Ψ, R, h, hM⟩ => ⟨Φ, f, Ψ, R, (timeParts_iff_short Φ f Ψ R).2 h, hM⟩⟩

end SafeAgents

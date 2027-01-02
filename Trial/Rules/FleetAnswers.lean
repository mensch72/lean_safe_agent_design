import Trial.Rules.FleetChecker
import Trial.Rules.WholePlaySelection
import Mathlib

/-!
# Models that answer the behaviour they cause

This draft formalizes task 15 of `notes/fleet-failure-modes.md`.  The first result keeps the
actual checker and its candidate lists: both the proposal rule and the world may be functions of a
behaviour `q`, and the listed-harm bound needs no fixed-point assumption.  The remaining results
are about the performative map `q ↦ R (M q)` on finite behaviour spaces and on complete metric
spaces.
-/

namespace SafeAgents

namespace Prices

variable {Ω S Rb Act J Q : Type} [Fintype J] [Fintype Rb]
variable {P : Prices S Rb Act J}
variable {cand : Q → S → (Rb → Act) → List (FinDist ℚ S)}
variable {e f : J → S → ℚ}
variable {propose : Q → Ω → (Rb → J → ℚ) → S → Meas ℝ (Ω × (Rb → Act))}
variable {world : Q → Ω → S → (Rb → Act) → Meas ℝ (Ω × S)}

/-- **Listed harms when the world answers the fleet's behaviour.**

* `q`: the behaviour whose answers are used; `propose q` is the fleet rule and `world q` is `M(q)`
* `hP`: the prices and tables pass the test for the candidate list `cand q`
* `hp`, `hw`: the proposal and answer laws are probabilities, and each answer is a mixture of the
  listed candidates
* `m`, `hm`: the initial allowances and their nonnegativity
* `ω`, `s`, `n`, `j`: the initial memory and situation, the number of turns, and the listed harm

The result is the usual `Tested.harm_le` bound for the behaviour-dependent fleet.  In particular,
`q` need not be a fixed point. -/
theorem Tested.harm_le_performative (q : Q) (hP : P.Tested (cand q) e f)
    (hp : ∀ ω m s, Meas.IsProb (propose q ω m s))
    (hw : ∀ ω s a, P.Allowed s a → Meas.IsProb (world q ω s a) ∧
      MixOf (cand q s a) (Meas.map Prod.snd (world q ω s a)))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (ω : Ω) (s : S) (n : ℕ) (j : J) :
    Meas.expect ((P.guard (propose q) (world q)).play n (ω, m) s)
      (fun z => (e j z.2 : ℝ)) ≤ ((f j s + ∑ i, m i j : ℚ) : ℝ) :=
  hP.harm_le hp hw hm ω s n j

end Prices

namespace FleetAnswers

open Filter Function Topology
open scoped BigOperators NNReal
open SafeAgents.Constrained
open SafeAgents.OpenHier
open SafeAgents.OpenHier.WholePlaySelection

/-- A behaviour fits a model map `M` and a rule map `R` when `q = R (M q)`. -/
def Fits {I A D : Type} {c : I → Prop} {l : I → List A}
    (M : ↥(behaviours c l) → D) (R : D → I → A → ℝ)
    (q : ↥(behaviours c l)) : Prop :=
  R (M q) = q.1

/-- **A continuous performative rule on finitely many situations has a fitting behaviour.**

* `I`, `A`, `D`: the finite situations, actions, and model descriptions
* `c`, `l`: where the robot chooses and the finite action menus
* `hne`: the behaviour space is nonempty
* `M`, `R`: the model and behaviour maps
* `hR`: every answer is a behaviour on the same menus
* `hcont`: the composite answer map is continuous

The result is a behaviour `q` with `R (M q) = q`. -/
theorem exists_fits_of_continuous {I A D : Type} [Finite I] {c : I → Prop} {l : I → List A}
    (hne : (behaviours c l).Nonempty) (M : ↥(behaviours c l) → D)
    (R : D → I → A → ℝ) (hR : ∀ q, R (M q) ∈ behaviours c l)
    (hcont : Continuous fun q => R (M q)) :
    ∃ q : ↥(behaviours c l), Fits M R q := by
  exact Constrained.fixed_on_behaviours hne hR hcont

/-- **A performative decomposition of the finite whole-play rule has a fitting behaviour.**

* `R`: a `WholeRule` on the finite recurrent set `F` of an `OpenHier`
* `M`, `rule`: any model map and answer map whose composite is `R.ruleMap`
* `hmap`: the decomposition equation for every behaviour

The result uses `WholeRule.exists_fits` and `WholeRule.fixed_iff_fits`; it is the bridge from the
continuous soft whole-play rule to a model/rule pair `q ↦ rule (M q)`. -/
theorem WholeRule.exists_performative_fits_of_ruleMap_eq
    {H A Ar ι : Type} {St : ι → Type} [Fintype H]
    {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}
    (R : WholeRule N F) {D : Type} (M : ↥(behavioursOn N F) → D)
    (rule : D → OnSet F → Ar → ℝ) (hmap : ∀ q, rule (M q) = R.ruleMap q) :
    ∃ q : ↥(behavioursOn N F), Fits M rule q := by
  obtain ⟨q, hq⟩ := R.exists_fits
  refine ⟨q, ?_⟩
  change rule (M q) = q.1
  rw [hmap q]
  exact (R.fixed_iff_fits q).2 hq

/-! ### One situation with two actions -/

/-- The one-situation choice predicate: the robot always chooses. -/
def boolChoice : Unit → Prop := fun _ => True

/-- The one-situation menu containing both Boolean actions. -/
def boolMenu : Unit → List Bool := fun _ => [false, true]

/-- Behaviours on the one-situation, two-action menu. -/
abbrev BoolBehaviour := ↥(behaviours boolChoice boolMenu)

/-- The deterministic behaviour that always takes `b`. -/
def boolPoint (b : Bool) : Unit → Bool → ℝ := fun _ a => if a = b then 1 else 0

/-- A deterministic Boolean behaviour belongs to the two-action behaviour space. -/
theorem boolPoint_mem (b : Bool) : boolPoint b ∈ behaviours boolChoice boolMenu := by
  intro i
  constructor
  · intro _
    cases b <;> simp [boolPoint, boolMenu, lawsOn]
  · intro h
    exact (h trivial).elim

/-- The two deterministic behaviours are distinct. -/
theorem boolPoint_false_ne_true : boolPoint false ≠ boolPoint true := by
  intro h
  have := congrFun (congrFun h ()) false
  norm_num [boolPoint] at this

/-- The deterministic behaviours as points of `BoolBehaviour`. -/
def boolBehaviourPoint (b : Bool) : BoolBehaviour := ⟨boolPoint b, boolPoint_mem b⟩

/-- A law on the Boolean menu with probability `p` of `false` and `1 - p` of `true`. -/
def boolLaw (p : ℝ) : Unit → Bool → ℝ := fun _ a => if a then 1 - p else p

/-- A Boolean law with parameter between zero and one belongs to the behaviour space. -/
theorem boolLaw_mem {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    boolLaw p ∈ behaviours boolChoice boolMenu := by
  intro i
  constructor
  · intro _
    refine ⟨?_, ?_, ?_⟩
    · intro a
      cases a <;> simp [boolLaw] <;> linarith
    · intro a ha
      cases a <;> simp [boolMenu] at ha
    · simp [boolLaw, boolMenu]
  · intro h
    exact (h trivial).elim

/-- The model reads the probability of `false` in the present behaviour. -/
def boolModel (q : BoolBehaviour) : ℝ := q.1 () false

/-- The model reading is continuous on the finite behaviour space. -/
theorem continuous_boolModel : Continuous boolModel := by
  exact (continuous_apply false).comp ((continuous_apply ()).comp continuous_subtype_val)

/-- The probability of `false` in a behaviour is between zero and one. -/
theorem boolModel_mem_Icc (q : BoolBehaviour) : boolModel q ∈ Set.Icc (0 : ℝ) 1 := by
  have hq := (q.2 ()).1 trivial
  have h0 := hq.1 false
  have h1 := hq.1 true
  have hs := hq.2.2
  simp [boolMenu] at hs
  constructor
  · exact h0
  · dsimp [boolModel]
    linarith

/-! ### A best-response rule need not have a fitting behaviour -/

/-- The action with the larger payoff; ties go to `true`. -/
noncomputable def bestChoice (m : ℝ) : Bool := if (1 / 2 : ℝ) ≤ m then true else false

/-- The payoff used by the best-response counterexample. -/
def bestPayoff (m : ℝ) (a : Bool) : ℝ := if a then m else 1 - m

/-- `bestChoice` really maximizes `bestPayoff`, including at the tie. -/
theorem bestChoice_isBest (m : ℝ) (a : Bool) :
    bestPayoff m a ≤ bestPayoff m (bestChoice m) := by
  cases a
  · by_cases h : (1 / 2 : ℝ) ≤ m
    · have hc : bestChoice m = true := by unfold bestChoice; rw [ite_eq_left h]
      simp [bestPayoff, hc]
      linarith
    · have hc : bestChoice m = false := by unfold bestChoice; rw [ite_eq_right h]
      simp [bestPayoff, hc]
  · by_cases h : (1 / 2 : ℝ) ≤ m
    · have hc : bestChoice m = true := by unfold bestChoice; rw [ite_eq_left h]
      simp [bestPayoff, hc]
    · have hc : bestChoice m = false := by unfold bestChoice; rw [ite_eq_right h]
      simp [bestPayoff, hc]
      linarith

/-- The deterministic best-response rule. -/
noncomputable def bestRule (m : ℝ) : Unit → Bool → ℝ := boolPoint (bestChoice m)

/-- Every best-response answer is a behaviour on the Boolean menu. -/
theorem bestRule_mem (q : BoolBehaviour) :
    bestRule (boolModel q) ∈ behaviours boolChoice boolMenu :=
  boolPoint_mem _

/-- **Best response can have no performative fixed point.** If the model reads the probability of
`false`, and the rule chooses `true` exactly when that probability is at least one half, then the
answer always moves the probability to the other side of the threshold. -/
theorem bestRule_no_fixedPoint : ¬ ∃ q : BoolBehaviour, Fits boolModel bestRule q := by
  rintro ⟨q, hq⟩
  change bestRule (boolModel q) = q.1 at hq
  have h := congrFun (congrFun hq ()) false
  by_cases hhalf : (1 / 2 : ℝ) ≤ boolModel q
  · have hc : bestChoice (boolModel q) = true := by
      unfold bestChoice
      rw [ite_eq_left hhalf]
    have hr : bestRule (boolModel q) = boolPoint true := by rw [bestRule, hc]
    rw [hr] at h
    norm_num [boolPoint] at h
    have hp : boolModel q = 0 := by dsimp [boolModel]; linarith
    rw [hp] at hhalf
    norm_num at hhalf
  · have hc : bestChoice (boolModel q) = false := by
      unfold bestChoice
      rw [ite_eq_right hhalf]
    have hr : bestRule (boolModel q) = boolPoint false := by rw [bestRule, hc]
    rw [hr] at h
    norm_num [boolPoint] at h
    have hp : boolModel q = 1 := by dsimp [boolModel]; linarith
    rw [hp] at hhalf
    norm_num at hhalf

/-! ### A continuous performative rule can have several fitting behaviours -/

/-- The continuous answer map whose `false` probability is the square of the model reading. -/
def squareRule (m : ℝ) : Unit → Bool → ℝ := boolLaw (m ^ 2)

/-- The square answer is a behaviour whenever the model reading comes from a behaviour. -/
theorem squareRule_mem (q : BoolBehaviour) :
    squareRule (boolModel q) ∈ behaviours boolChoice boolMenu := by
  apply boolLaw_mem (sq_nonneg _)
  have hq := boolModel_mem_Icc q
  have hp := hq.1
  have hp1 := hq.2
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hp1)]

/-- The square answer map is continuous on the finite behaviour space. -/
theorem continuous_squareRule : Continuous fun q : BoolBehaviour => squareRule (boolModel q) := by
  have hmodel : Continuous boolModel := continuous_boolModel
  apply continuous_pi
  intro i
  apply continuous_pi
  intro a
  cases a <;> simp [squareRule, boolLaw, pow_two] <;> fun_prop

/-- Both deterministic behaviours fit the square answer map. -/
theorem squareRule_fits_points (b : Bool) :
    Fits boolModel squareRule (boolBehaviourPoint b) := by
  apply funext
  intro i
  apply funext
  intro a
  cases b <;> cases a <;> norm_num [Fits, boolModel, boolBehaviourPoint, boolPoint,
    squareRule, boolLaw]

/-- **There can be two distinct fitting behaviours.** The continuous square map fixes both
 deterministic behaviours; its fixed-point equation is `p² = p`. -/
theorem squareRule_two_fixedPoints :
    ∃ q₁ q₂ : BoolBehaviour, q₁ ≠ q₂ ∧
      Fits boolModel squareRule q₁ ∧ Fits boolModel squareRule q₂ := by
  refine ⟨boolBehaviourPoint true, boolBehaviourPoint false, ?_,
    squareRule_fits_points true, squareRule_fits_points false⟩
  intro h
  have h' := congrArg Subtype.val h
  exact boolPoint_false_ne_true h'.symm

/-! ### Version iteration and model error -/

/-- One version of a performative rule: compute the model, then compute the behaviour it induces. -/
def versionMap {Q D : Type} (M : Q → D) (R : D → Q) (q : Q) : Q := R (M q)

/-- A behaviour is fitting when one version leaves it unchanged. -/
def IsFitting {Q D : Type} (M : Q → D) (R : D → Q) (q : Q) : Prop :=
  Function.IsFixedPt (versionMap M R) q

/-- The model discrepancy caused by one version change. -/
def versionError {Q D : Type} [MetricSpace Q] [MetricSpace D]
    (M : Q → D) (R : D → Q) (q : Q) : ℝ :=
  dist (M q) (M (versionMap M R q))

/-- The composite of two Lipschitz maps is a contraction when the product of their constants is
less than one.

* `M`, `R`: the model and rule maps
* `hM`, `hR`: their Lipschitz bounds, with constants `ℓM` and `ℓR`
* `hprod`: `ℓR * ℓM < 1`

The result is a `ContractingWith` proof for `versionMap M R`. -/
theorem contracting_versionMap {Q D : Type} [MetricSpace Q] [MetricSpace D]
    {M : Q → D} {R : D → Q} {ℓM ℓR : ℝ≥0}
    (hM : LipschitzWith ℓM M) (hR : LipschitzWith ℓR R) (hprod : ℓR * ℓM < 1) :
    ContractingWith (ℓR * ℓM) (versionMap M R) := by
  refine ⟨hprod, ?_⟩
  unfold versionMap
  exact hR.comp hM

/-- **A contracting performative rule has exactly one fitting behaviour.**

* `Q`, `D`: a nonempty complete metric behaviour space and a metric model space
* `M`, `R`: the model and rule maps
* `hM`, `hR`: their Lipschitz bounds
* `hprod`: the product of the constants is less than one

The result is existence and uniqueness of `q` with `R (M q) = q`. -/
theorem existsUnique_isFitting {Q D : Type} [MetricSpace Q] [MetricSpace D]
    [CompleteSpace Q] [Nonempty Q] {M : Q → D} {R : D → Q} {ℓM ℓR : ℝ≥0}
    (hM : LipschitzWith ℓM M) (hR : LipschitzWith ℓR R) (hprod : ℓR * ℓM < 1) :
    ∃! q, IsFitting M R q := by
  let T := versionMap M R
  have hT : ContractingWith (ℓR * ℓM) T := contracting_versionMap hM hR hprod
  refine ⟨hT.fixedPoint T, ?_, ?_⟩
  · exact hT.fixedPoint_isFixedPt
  · intro q hq
    exact hT.fixedPoint_unique hq

/-- One version multiplies the distance to any fitting behaviour by at most the contraction
constant.

* `T`: the version map
* `hT`: its contraction proof, with constant `K`
* `q`: the present behaviour
* `qstar` and `hqstar`: a fitting behaviour and its fixed-point equation

The result is `dist (T q) qstar ≤ K * dist q qstar`. -/
theorem dist_versionMap_fitting_le {Q : Type} [MetricSpace Q] {T : Q → Q} {K : ℝ≥0}
    (hT : ContractingWith K T) (q : Q) {qstar : Q} (hqstar : Function.IsFixedPt T qstar) :
    dist (T q) qstar ≤ (K : ℝ) * dist q qstar := by
  have h := hT.dist_le_mul q qstar
  rwa [hqstar.eq] at h

/-- Every iterate has the geometric distance bound to a fitting behaviour.

* `T`, `hT`, `K`: the version map and its contraction proof
* `q`: the initial behaviour
* `qstar`, `hqstar`: a fitting behaviour and its fixed-point equation
* `n`: the number of versions

The result is `dist (T^[n] q) qstar ≤ K^n * dist q qstar`. -/
theorem dist_iterate_fitting_le {Q : Type} [MetricSpace Q] {T : Q → Q} {K : ℝ≥0}
    (hT : ContractingWith K T) (q : Q) {qstar : Q} (hqstar : Function.IsFixedPt T qstar) (n : ℕ) :
    dist (T^[n] q) qstar ≤ (K : ℝ) ^ n * dist q qstar := by
  have h := (hT.toLipschitzWith.iterate n).dist_le_mul q qstar
  have hfix : (T^[n]) qstar = qstar := (hqstar.iterate n).eq
  rw [hfix] at h
  simpa [NNReal.coe_pow] using h

/-- The geometric bound specialized to the performative version map and its canonical unique
fitting behaviour.  The constant is exactly `ℓR * ℓM` (equivalently `ℓM * ℓR`). -/
theorem dist_version_iterate_isFitting_le {Q D : Type} [MetricSpace Q] [MetricSpace D]
    [CompleteSpace Q] [Nonempty Q] {M : Q → D} {R : D → Q} {ℓM ℓR : ℝ≥0}
    (hM : LipschitzWith ℓM M) (hR : LipschitzWith ℓR R) (hprod : ℓR * ℓM < 1)
    (q : Q) (n : ℕ) :
    dist ((versionMap M R)^[n] q)
      ((contracting_versionMap hM hR hprod).fixedPoint (versionMap M R)) ≤
    (↑(ℓR * ℓM) : ℝ) ^ n * dist q
      ((contracting_versionMap hM hR hprod).fixedPoint (versionMap M R)) := by
  exact dist_iterate_fitting_le (contracting_versionMap hM hR hprod) q
    (contracting_versionMap hM hR hprod).fixedPoint_isFixedPt n

/-- Versions converge to the unique fitting behaviour of a contracting performative rule.

* `M`, `R`: the model and rule maps
* `hM`, `hR`, `hprod`: the Lipschitz bounds and the product hypothesis
* `q`: the initial behaviour

The result is convergence of `versionMap M R^[n] q` to the canonical fixed point. -/
theorem tendsto_versionMap_isFitting {Q D : Type} [MetricSpace Q] [MetricSpace D]
    [CompleteSpace Q] [Nonempty Q] {M : Q → D} {R : D → Q} {ℓM ℓR : ℝ≥0}
    (hM : LipschitzWith ℓM M) (hR : LipschitzWith ℓR R) (hprod : ℓR * ℓM < 1) (q : Q) :
    Tendsto (fun n => ((versionMap M R)^[n]) q) atTop
      (𝓝 ((contracting_versionMap hM hR hprod).fixedPoint (versionMap M R))) := by
  exact (contracting_versionMap hM hR hprod).tendsto_iterate_fixedPoint q

/-- **The model error is at most `ℓM` times the behaviour change in one version.**

* `M`, `R`: the model and rule maps
* `hM`: the Lipschitz bound for `M`, with constant `ℓM`
* `q`: the present behaviour

The result bounds `versionError M R q` by `ℓM * dist q (R (M q))`; no contraction is needed. -/
theorem versionError_le {Q D : Type} [MetricSpace Q] [MetricSpace D]
    {M : Q → D} {R : D → Q} {ℓM : ℝ≥0} (hM : LipschitzWith ℓM M) (q : Q) :
    versionError M R q ≤ (ℓM : ℝ) * dist q (versionMap M R q) := by
  exact hM.dist_le_mul q (versionMap M R q)

/-- If one version changes behaviour by at most `ε`, its model error is at most `ℓM * ε`. -/
theorem versionError_le_of_change_le {Q D : Type} [MetricSpace Q] [MetricSpace D]
    {M : Q → D} {R : D → Q} {ℓM : ℝ≥0} (hM : LipschitzWith ℓM M)
    (q : Q) {ε : ℝ} (hε : dist q (versionMap M R q) ≤ ε) :
    versionError M R q ≤ (ℓM : ℝ) * ε := by
  exact (versionError_le hM q).trans (mul_le_mul_of_nonneg_left hε ℓM.coe_nonneg)

/-- **The accumulated model error over `n` versions is at most `n * ℓM * ε`.**

* `M`, `R`: the model and rule maps
* `hM`: the Lipschitz bound for `M`
* `q`: the sequence of versions
* `hq`: each successor is the next performative version
* `hε`: every version changes behaviour by at most `ε`
* `n`: the number of terms

The result sums the real model discrepancies, rather than assuming a per-step error bound. -/
theorem sum_versionError_le {Q D : Type} [MetricSpace Q] [MetricSpace D]
    {M : Q → D} {R : D → Q} {ℓM : ℝ≥0} (hM : LipschitzWith ℓM M)
    (q : ℕ → Q) (hq : ∀ k, q (k + 1) = versionMap M R (q k))
    {ε : ℝ} (hε : ∀ k, dist (q k) (q (k + 1)) ≤ ε) (n : ℕ) :
    ∑ k ∈ Finset.range n, versionError M R (q k) ≤ (n : ℝ) * (ℓM : ℝ) * ε := by
  calc
    ∑ k ∈ Finset.range n, versionError M R (q k)
        ≤ ∑ _k ∈ Finset.range n, (ℓM : ℝ) * ε := by
          apply Finset.sum_le_sum
          intro k hk
          apply versionError_le_of_change_le hM
          rw [← hq k]
          exact hε k
    _ = (n : ℝ) * (ℓM : ℝ) * ε := by
      simp [nsmul_eq_mul, mul_assoc]

end FleetAnswers

end SafeAgents

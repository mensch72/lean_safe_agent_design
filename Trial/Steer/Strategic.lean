import SafeAgents.Core.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Trial: steerability in the strategic setting (plan task 2.2, part (A))

The specification is `notes/steerability.md`, Sections 1.1, 2 and 5; the source is the
steerability note (Heitzig 2026a), cited by section, equation and proposition.  Every quantity
here is a candidate (decision 16), not a definition of the library.  The file changes nothing in
the core and in the other trial files.

* **The functionals.**  At count level over the ordered field `K` with natural parameters
  (decision 7): `deficit`, `prevCount` (2^(−S/ζ′) for ζ′ = 1/κ), `steerInfCount` and
  `steerMinCount` (the ends ζ′ = ∞ and ζ′ → 0), `attCount`, `fleetCount`, `fleet0Count`.  Over ℝ:
  `steer` (6), `steerInf`, `steerMin`, `steerAtt` (4), `fleet` (5), `fleet0` (17).  The linking
  lemmas are proved: `steer_eq_prevCount`, `steerInf_eq_steerInfCount`, `steerMin_eq`,
  `steerAtt_eq_attCount`, `fleet_eq_fleetCount`, `fleet0_eq_fleet0Count`,
  `fleet_eq_fleetCount_att`, and on settings `steerR_eq_steerCount`, `attSteer_eq_attSteerCount`.
* **The setting** (§1): `StratSetting` with `WF`, `cellsOf`, `StratSetting.ofForm` (the path law
  of a finite event game form), `prob`, `cap` (a fold of `max` from the head, as in
  `Staged.withChoice`), `prevCap`, `attCap`; the robots' values `steerCount`, `steerR`,
  `attSteerCount`, `attSteer`; `jointCells`, `jointAttSteer`, `unionCells`, `unionSteer`;
  `fleetSteer`, `fleetSteer0`, `fleetAttSteer`; `OpenLoop`; `coalition`; `StratSetting.prod`.
* **Statements of the narrow scope** (Section 2.3 of the specification).  Proved: the count-level
  parts of Prop. 7(a) (`prop7a_count`), 7(c) and 9(a) (`deficit_flatten`, `fleet0Count_one`), the
  first claim of Prop. 7(b) (`prop7b_joint`), the representative merge of Prop. 7(a) over ℝ
  (`prop7a_real`), Prop. 2(a) at count level (`prop2a_count`), Prop. 2(c) (`prop2c`), and the
  statements on settings that compose the list statements (`prop7b_prod`, `prop9a_setting`).
  Left `sorry` (their proofs belong to task 4.5, plan rule 37): `prop2a_real`, `prop2b_count`,
  `prop2b_real`, `prop2b_bounds_count`, `prop2b_bounds_real`, `eq16_real`, `eq16_count`,
  `prop8a_prod` (Prop. 8(a), entering only as a lemma of 7(b); question C30), `prop7b_transfer`,
  `prop7b_two`, `prop7c_real`, `prop7c_sP6`, `prop9a_real`, `prop9a_count`.
* **Examples over ℚ**, evaluated by the kernel: `StrategicExample`.

Helpers that the specification does not list and that the statements need: `maxD`, `minD` (folds
from the head with a value for the empty list), `conjCells`, `unionMerge` (the merge of
Prop. 7(c)), `seqLaw` (the product law), `freeRobot` (a deterministic robot with freely
selectable behaviours, for Prop. 7(b)), `Transfer` (the transfer of (sP6) in the reading of
Table 1 of the note).
-/

namespace SafeAgents

namespace Steerability

variable {K : Type}

/-! ### Folds of `max` and `min` from the head -/

section Folds

variable [LinearOrder K]

/-- the maximum of a list, a fold of `max` from its head as in `Staged.withChoice`; `d` for the
empty list.

* `K`: the values, a linear order
* `[LinearOrder K]`: the order that `max` reads
* `d`: the value for the empty list

The list (the unnamed argument) is folded from its head; the result is its maximum, or `d`. -/
def maxD (d : K) : List K → K
  | [] => d
  | a :: l => l.foldl max a

/-- the minimum of a list, a fold of `min` from its head; `d` for the empty list.

* `K`: the values, a linear order
* `[LinearOrder K]`: the order that `min` reads
* `d`: the value for the empty list

The list (the unnamed argument) is folded from its head; the result is its minimum, or `d`. -/
def minD (d : K) : List K → K
  | [] => d
  | a :: l => l.foldl min a

/-- the fold of `max` from `a` over a list of copies of `a` is `a`.

* `K`: the values
* `[LinearOrder K]`: the order that `max` reads
* `a`: the start value and the value of every member
* `l`: the list

With the unnamed hypothesis that every member of `l` is `a`, the result is `l.foldl max a = a`. -/
theorem foldl_max_eq_of_forall (a : K) : ∀ l : List K, (∀ x ∈ l, x = a) → l.foldl max a = a
  | [], _ => rfl
  | x :: l, h => by
      simp only [List.foldl_cons]
      rw [h x (by simp), max_self]
      exact foldl_max_eq_of_forall a l fun y hy => h y (by simp [hy])

/-- the fold of `max` over a list of equal values is that value.

* `K`: the values
* `[LinearOrder K]`: the order that `max` reads
* `d`: the value for the empty list (not used)
* `a`: the common value
* `l`: the list
* `hne`: the hypothesis `l ≠ []`
* `h`: the hypothesis that every member of `l` is `a`

The result is `maxD d l = a`. -/
theorem maxD_eq_of_forall (d a : K) (l : List K) (hne : l ≠ []) (h : ∀ x ∈ l, x = a) :
    maxD d l = a := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x l =>
    simp only [maxD]
    rw [h x (by simp)]
    exact foldl_max_eq_of_forall a l fun y hy => h y (by simp [hy])

end Folds

/-! ### The functionals at count level, over `K` -/

section Count

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Candidate (decision 16).**  The deficit of a list of capabilities for natural κ:
Σ_x ((x⁻¹)^κ − 1), the note's D for ζ′ = 1/κ (§7, before Prop. 9).

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `κ`: the natural exponent, `κ = 1/ζ′`
* `caps`: the capabilities `x`, one per cell

The result is the element `∑_x (x⁻¹^κ − 1)` of `K`. -/
def deficit (κ : ℕ) (caps : List K) : K := (caps.map fun x => x⁻¹ ^ κ - 1).sum

/-- **Candidate (decision 16).**  The count-level form of the steerability functional (6):
`1 + deficit κ caps`, which is 2^(−S/ζ′) for ζ′ = 1/κ (decision 7).

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `κ`: the natural exponent, `κ = 1/ζ′`
* `caps`: the capabilities

The result is `1 + deficit κ caps`, an element of `K`. -/
def prevCount (κ : ℕ) (caps : List K) : K := 1 + deficit κ caps

/-- the count-level form of `steerInf` (ζ′ = ∞): the product of the capabilities, 2^S.

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `caps`: the capabilities

The result is `∏_x x`, an element of `K`. -/
def steerInfCount (caps : List K) : K := caps.prod

/-- the count-level form of `steerMin` (ζ′ → 0): the minimum of the capabilities, with the
minimum of the empty list 1.

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `caps`: the capabilities

The result is `minD 1 caps`, an element of `K`. -/
def steerMinCount (caps : List K) : K := minD 1 caps

/-- **Candidate (decision 16).**  The count-level form of the attainment functional (4) for
ζ′₊ = n natural: Σ_x x^n.

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `n`: the natural exponent, `ζ′₊ = n`
* `caps`: the capabilities

The result is `∑_x x^n`, an element of `K`. -/
def attCount (n : ℕ) (caps : List K) : K := (caps.map fun x => x ^ n).sum

/-- **Candidate (decision 16).**  The additive quantity of F (5) at count level: Σ c^e for an
integer e (e = ξ′ζ′ on the values 2^(−S_r/ζ′); e = −ξ′ on the values 2^(S_r⁺)).

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `e`: the integer exponent
* `counts`: the values `c`, one per robot

The result is `∑_c c^e`, an element of `K`. -/
def fleetCount (e : ℤ) (counts : List K) : K := (counts.map fun c => c ^ e).sum

/-- **Candidate (decision 16).**  The additive quantity of F⁰ (17) at count level: Σ (c^e − 1).

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `e`: the integer exponent
* `counts`: the values `c`, one per robot

The result is `∑_c (c^e − 1)`, an element of `K`. -/
def fleet0Count (e : ℤ) (counts : List K) : K := (counts.map fun c => c ^ e - 1).sum

end Count

/-! ### The functionals over ℝ -/

noncomputable section OverReals

/-- **Candidate (decision 16).**  The steerability functional (6), (7) for real ζ′ > 0 on a list
of capabilities: −ζ′ log₂(1 + Σ_x (x^(−1/ζ′) − 1)).

* `ζ'`: the parameter `ζ′ > 0` of the functional
* `caps`: the capabilities `x`, one per cell

The result is the real number `−ζ′ log₂(1 + ∑_x (x^(−1/ζ′) − 1))`. -/
def steer (ζ' : ℝ) (caps : List ℝ) : ℝ :=
  -ζ' * Real.logb 2 (1 + (caps.map fun x => x ^ (-1 / ζ') - 1).sum)

/-- the case ζ′ = ∞ of (6): Σ_x log₂ x.

* `caps`: the capabilities

The result is the real number `∑_x log₂ x`. -/
def steerInf (caps : List ℝ) : ℝ := (caps.map (Real.logb 2)).sum

/-- the limit ζ′ → 0 of (6) (Prop. 1(c)): log₂ of the minimum, with the minimum of the empty
list 1.

* `caps`: the capabilities

The result is the real number `log₂ (minD 1 caps)`. -/
def steerMin (caps : List ℝ) : ℝ := Real.logb 2 (steerMinCount caps)

/-- **Candidate (decision 16).**  The attainment functional (4): log₂ Σ_x x^ζ′₊.

* `ζp`: the parameter `ζ′₊` of the attainment functional
* `caps`: the attainment capabilities `x`, one per cell

The result is the real number `log₂ ∑_x x^ζ′₊`. -/
def steerAtt (ζp : ℝ) (caps : List ℝ) : ℝ := Real.logb 2 (caps.map fun x => x ^ ζp).sum

/-- **Candidate (decision 16), the default of question C14.**  The fleet aggregate (5) for real
ξ′ > 0: −(1/ξ′) log₂ Σ_r 2^(−ξ′ v_r).

* `ξ'`: the parameter `ξ′ > 0` of the aggregate
* `vals`: the robots' values `v_r`

The result is the real number `−(1/ξ′) log₂ ∑_r 2^(−ξ′ v_r)`. -/
def fleet (ξ' : ℝ) (vals : List ℝ) : ℝ :=
  -(1 / ξ') * Real.logb 2 (vals.map fun v => (2 : ℝ) ^ (-ξ' * v)).sum

/-- **Candidate (decision 16), a named variant (question C14).**  The fleet aggregate (17):
−(1/ξ′) log₂(1 + Σ_r (2^(−ξ′ v_r) − 1)).

* `ξ'`: the parameter `ξ′ > 0` of the aggregate
* `vals`: the robots' values `v_r`

The result is the real number `−(1/ξ′) log₂(1 + ∑_r (2^(−ξ′ v_r) − 1))`. -/
def fleet0 (ξ' : ℝ) (vals : List ℝ) : ℝ :=
  -(1 / ξ') * Real.logb 2 (1 + (vals.map fun v => (2 : ℝ) ^ (-ξ' * v) - 1).sum)

end OverReals

/-! ### Linking lemmas: the forms over ℝ and at count level -/

/-- **(6) at count level**: for ζ′ = 1/κ and non-negative capabilities,
`steer ζ′ caps = −ζ′ log₂ (prevCount κ caps)`.

* `κ`: the natural exponent, `ζ′ = 1/κ`
* `hκ`: the hypothesis `κ ≠ 0`
* `caps`: the capabilities
* `hc`: the hypothesis that every capability is `≥ 0`

The result is `steer (1/κ) caps = −(1/κ) log₂ (prevCount κ caps)`. -/
theorem steer_eq_prevCount (κ : ℕ) (hκ : κ ≠ 0) (caps : List ℝ) (hc : ∀ x ∈ caps, 0 ≤ x) :
    steer (1 / κ) caps = -(1 / κ) * Real.logb 2 (prevCount κ caps) := by
  have hκ' : (κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hκ
  have he : (-1 / (1 / (κ : ℝ))) = -(κ : ℝ) := by field_simp
  have hmap : (caps.map fun x => x ^ (-1 / (1 / (κ : ℝ))) - 1)
      = caps.map fun x => x⁻¹ ^ κ - 1 := by
    apply List.map_congr_left
    intro x hx
    rw [he, Real.rpow_neg (hc x hx), Real.rpow_natCast, inv_pow]
  simp only [steer, prevCount, deficit, hmap]

/-- the case ζ′ = ∞: Σ log₂ x = log₂ of the product, for positive capabilities.

* `caps`: the capabilities
* `hc`: the hypothesis that every capability is `> 0`

The result is `steerInf caps = log₂ (steerInfCount caps)`. -/
theorem steerInf_eq_steerInfCount (caps : List ℝ) (hc : ∀ x ∈ caps, 0 < x) :
    steerInf caps = Real.logb 2 (steerInfCount caps) := by
  induction caps with
  | nil => simp [steerInf, steerInfCount]
  | cons x l ih =>
    have hx := hc x (by simp)
    have hl : ∀ y ∈ l, 0 < y := fun y hy => hc y (by simp [hy])
    have hp : 0 < l.prod := List.prod_pos hl
    have ih' := ih hl
    simp only [steerInf, steerInfCount] at ih'
    simp only [steerInf, steerInfCount, List.map_cons, List.sum_cons, List.prod_cons]
    rw [Real.logb_mul hx.ne' hp.ne', ih']

/-- the limit ζ′ → 0: log₂ of the minimum.

* `caps`: the capabilities

The result is `steerMin caps = log₂ (steerMinCount caps)`, by definition. -/
theorem steerMin_eq (caps : List ℝ) : steerMin caps = Real.logb 2 (steerMinCount caps) := rfl

/-- **(4) at count level**: for ζ′₊ = n natural.

* `n`: the natural exponent `ζ′₊`
* `caps`: the capabilities

The result is `steerAtt n caps = log₂ (attCount n caps)`. -/
theorem steerAtt_eq_attCount (n : ℕ) (caps : List ℝ) :
    steerAtt n caps = Real.logb 2 (attCount n caps) := by
  simp only [steerAtt, attCount, Real.rpow_natCast]

/-- **(5) at count level**: with m = ξ′ζ′ natural, on the values 2^(−v/ζ′).

* `ξ'`, `ζ'`: the parameters of the aggregate and of the robots' functional
* `hζ`: the hypothesis `ζ′ ≠ 0`
* `m`: the natural number `ξ′ζ′`
* `hm`: the hypothesis `m = ξ′ζ′`
* `vals`: the robots' values `v`

The result is `fleet ξ′ vals = −(1/ξ′) log₂ (fleetCount m (2^(−v/ζ′))_v)`. -/
theorem fleet_eq_fleetCount (ξ' ζ' : ℝ) (hζ : ζ' ≠ 0) (m : ℕ) (hm : (m : ℝ) = ξ' * ζ')
    (vals : List ℝ) :
    fleet ξ' vals
      = -(1 / ξ') * Real.logb 2 (fleetCount (m : ℤ) (vals.map fun v => (2 : ℝ) ^ (-v / ζ'))) := by
  have hmap : (vals.map fun v => (2 : ℝ) ^ (-ξ' * v))
      = (vals.map fun v => (2 : ℝ) ^ (-v / ζ')).map fun c => c ^ (m : ℤ) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply, zpow_natCast]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hm]
    congr 1
    field_simp
  simp only [fleet, fleetCount, hmap]

/-- **(17) at count level**: with m = ξ′ζ′ natural, on the values 2^(−v/ζ′).

* `ξ'`, `ζ'`: the parameters of the aggregate and of the robots' functional
* `hζ`: the hypothesis `ζ′ ≠ 0`
* `m`: the natural number `ξ′ζ′`
* `hm`: the hypothesis `m = ξ′ζ′`
* `vals`: the robots' values `v`

The result is `fleet0 ξ′ vals = −(1/ξ′) log₂ (1 + fleet0Count m (2^(−v/ζ′))_v)`. -/
theorem fleet0_eq_fleet0Count (ξ' ζ' : ℝ) (hζ : ζ' ≠ 0) (m : ℕ) (hm : (m : ℝ) = ξ' * ζ')
    (vals : List ℝ) :
    fleet0 ξ' vals = -(1 / ξ')
      * Real.logb 2 (1 + fleet0Count (m : ℤ) (vals.map fun v => (2 : ℝ) ^ (-v / ζ'))) := by
  have hmap : (vals.map fun v => (2 : ℝ) ^ (-ξ' * v) - 1)
      = (vals.map fun v => (2 : ℝ) ^ (-v / ζ')).map fun c => c ^ (m : ℤ) - 1 := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply, zpow_natCast]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hm]
    congr 2
    field_simp
  simp only [fleet0, fleet0Count, hmap]

/-- **F⁺ at count level**: for ξ′ = n natural, on the values 2^v, with the integer exponent −n.

* `n`: the natural parameter `ξ′ = n`
* `vals`: the robots' values `v`

The result is `fleet n vals = −(1/n) log₂ (fleetCount (−n) (2^v)_v)`. -/
theorem fleet_eq_fleetCount_att (n : ℕ) (vals : List ℝ) :
    fleet n vals
      = -(1 / n) * Real.logb 2 (fleetCount (-(n : ℤ)) (vals.map fun v => (2 : ℝ) ^ v)) := by
  have hmap : (vals.map fun v => (2 : ℝ) ^ (-(n : ℝ) * v))
      = (vals.map fun v => (2 : ℝ) ^ v).map fun c => c ^ (-(n : ℤ)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply, zpow_neg, zpow_natCast]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    ring_nf
  simp only [fleet, fleetCount, hmap]

/-! ### The strategic setting (§1) -/

/-- **The strategic setting** (§1): the overseer's strategies, the law of the outcome for each
strategy, and the robots, each given by its cells as events on the outcomes.
Mathematically the data `(Σ, (P_σ)_σ, (cells_r)_r)` of §1: the outcome `ω ∈ Ω` has the law `P_σ`
under the overseer's strategy `σ`, and robot `r` is known by the cells of its behaviour.

* `K`: the scalars, the probabilities
* `Str`: the overseer's strategies
* `Ω`: the outcomes

The result is the type of such settings. -/
structure StratSetting (K Str Ω : Type) where
  /-- the overseer's strategies -/
  strats : List Str
  /-- the law of the outcome under each strategy -/
  law : Str → FinDist K Ω
  /-- the robots: for each, its list of cells, as events on the outcomes -/
  robots : List (List (Ω → Bool))

/-- the cells of a robot as events on the outcomes, from a behaviour map and a partition of the
behaviours: `c ∘ β`.

* `Ω`: the outcomes
* `Bh`: the behaviours of the robot
* `β`: the behaviour map, from outcomes to behaviours
* `part`: the partition of the behaviours, as a list of indicators

The result is the list of the events `c ∘ β` on the outcomes, one per cell `c` of `part`. -/
def cellsOf {Ω Bh : Type} (β : Ω → Bh) (part : List (Bh → Bool)) : List (Ω → Bool) :=
  part.map fun c => c ∘ β

namespace StratSetting

variable {Str Ω : Type}

/-- the laws of a setting: the list of strategies is not empty, every law is a probability, and
the cells of every robot partition the outcomes.

* `K`, `Str`, `Ω`: the scalars, the strategies and the outcomes of `s`
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and the order in which `IsProb` is stated
* `s`: the setting

The result is a proposition, the conjunction of its three fields. -/
structure WF [Semiring K] [PartialOrder K] (s : StratSetting K Str Ω) : Prop where
  /-- the list of the overseer's strategies is not empty -/
  strats_ne : s.strats ≠ []
  /-- the law of every listed strategy is a probability -/
  law_prob : ∀ σ ∈ s.strats, (s.law σ).IsProb
  /-- for every robot and every outcome `ω`, exactly one cell of the robot holds at `ω` -/
  partition : ∀ cells ∈ s.robots, ∀ ω, cells.countP (fun c => c ω) = 1

/-- **The setting of a finite event game form** (plan task 2.2 (A)): the outcomes are the
histories, the law of σ is the path law from `x₀` when the overseer `h` follows σ and the others
follow `base`, and each robot is given by a behaviour map on the histories with a partition of
its behaviours.

* `K`: the scalars of `G`
* `S`: the signature of `G`
* `X`: the states
* `D`: the type of the laws of waiting times
* `Bh`: the robots' behaviours
* `[Semiring K]`: the arithmetic of the path law
* `G`: the finite event game form
* `base`: the state policy of all movers, used for the movers other than `h`
* `h`: the overseer, the mover whose policy is the strategy
* `strats`: the overseer's strategies, state policies
* `x₀`: the start state of the paths
* `robots`: the robots, each a behaviour map on histories and a partition of the behaviours

The result is a setting whose outcomes are the histories of `G`. -/
def ofForm {S : GameSig} {X D Bh : Type} [Semiring K] (G : EventGameForm S X K D)
    (base : StatePolicy S X K) (h : S.M) (strats : List (StatePolicy S X K)) (x₀ : X)
    (robots : List ((List (Move S X) → Bh) × List (Bh → Bool))) :
    StratSetting K (StatePolicy S X K) (List (Move S X)) where
  strats := strats
  law σ := G.pathLawFrom (base.update h σ) x₀
  robots := robots.map fun r => cellsOf r.1 r.2

section Caps

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- P_σ(g): the mass of the event g under the law of σ.

* `K`: the scalars, the type of the probabilities and capabilities
* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `[Field K]`: the field operations of the scalars
* `s`: the setting
* `σ`: the strategy
* `g`: the event on the outcomes

The result is `P_σ(g) = (law σ).filter g` as a mass, an element of `K`. -/
def prob (s : StratSetting K Str Ω) (σ : Str) (g : Ω → Bool) : K := ((s.law σ).filter g).mass

/-- **Candidate (decision 16).**  p(g) (1): the maximum of P_σ(g) over the strategies, a fold of
`max` from the head of the list (0 for the empty list, which `WF` excludes).

* `K`: the scalars, the type of the probabilities and capabilities
* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `s`: the setting
* `g`: the event

The result is `maxD 0 [P_σ(g) | σ ∈ strats]`, an element of `K`. -/
def cap (s : StratSetting K Str Ω) (g : Ω → Bool) : K := maxD 0 (s.strats.map fun σ => s.prob σ g)

/-- q(c) (2): the capability of the complement of c.

* `K`: the scalars, the type of the probabilities and capabilities
* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `s`: the setting
* `c`: the cell

The result is `cap` of the complement of `c`, an element of `K`. -/
def prevCap (s : StratSetting K Str Ω) (c : Ω → Bool) : K := s.cap fun ω => !c ω

/-- p(c): the attainment capability of the cell c.

* `K`: the scalars, the type of the probabilities and capabilities
* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `s`: the setting
* `c`: the cell

The result is `cap c`, an element of `K`. -/
def attCap (s : StratSetting K Str Ω) (c : Ω → Bool) : K := s.cap c

end Caps

end StratSetting

open StratSetting

variable {Str Ω : Type}

/-! ### The robots' values and the fleet -/

section Values

/-- the conjunctions of one cell of each robot of a list, in list order.

* `Ω`: the outcomes
* `rs`: the robots, each a list of cells

The result is the list of the events `ω ↦ ∧_r c_r(ω)` over the choices of one cell `c_r` of each
robot (`List.sections`). -/
def conjCells (rs : List (List (Ω → Bool))) : List (Ω → Bool) :=
  rs.sections.map fun cs ω => cs.all fun c => c ω

/-- the joint goal set G_R (4): conjunctions of one cell of each robot.

* `K`, `Str`, `Ω`: the scalars, the strategies and the outcomes of `s`
* `s`: the setting

The result is `conjCells s.robots`. -/
def jointCells (s : StratSetting K Str Ω) : List (Ω → Bool) := conjCells s.robots

/-- the union goal set (§7, before Prop. 9): all cells of all robots.

* `K`, `Str`, `Ω`: the scalars, the strategies and the outcomes of `s`
* `s`: the setting

The result is the list of all cells of all robots. -/
def unionCells (s : StratSetting K Str Ω) : List (Ω → Bool) := s.robots.flatten

/-- robot i is open-loop (§1): the probability of each of its cells is the same under all
strategies.

* `K`, `Str`, `Ω`: the scalars, the strategies and the outcomes of `s`
* `[AddMonoid K]`: the masses that `prob`-like sums need
* `s`: the setting
* `i`: the index of the robot

The result is the proposition that every cell of robot `i` has the same mass under the laws of
any two listed strategies. -/
def OpenLoop [AddMonoid K] (s : StratSetting K Str Ω) (i : ℕ) : Prop :=
  ∀ c ∈ s.robots.getD i [], ∀ σ ∈ s.strats, ∀ τ ∈ s.strats,
    ((s.law σ).filter c).mass = ((s.law τ).filter c).mass

/-- **the coalition merge** (§6, before Prop. 7): each block of robots becomes one robot whose
cells are the conjunctions of its members' cells.

* `K`, `Str`, `Ω`: the scalars, the strategies and the outcomes of `s`
* `s`: the setting
* `blocks`: the grouping of the robots into blocks, each a list of robots (lists of cells)

The result is `s` with the robots `conjCells b` for the blocks `b`. -/
def coalition (s : StratSetting K Str Ω) (blocks : List (List (List (Ω → Bool)))) :
    StratSetting K Str Ω :=
  { s with robots := blocks.map conjCells }

/-- the union merge of Prop. 7(c): each block of robots becomes one robot with the union of its
members' cells.

* `K`, `Str`, `Ω`: the scalars, the strategies and the outcomes of `s`
* `s`: the setting
* `blocks`: the grouping of the robots into blocks

The result is `s` with one robot per block, whose cells are all the cells of the block. -/
def unionMerge (s : StratSetting K Str Ω) (blocks : List (List (List (Ω → Bool)))) :
    StratSetting K Str Ω :=
  { s with robots := blocks.map List.flatten }

/-- the product of a list of laws: the law of the list of independent draws.
Mathematically `P_1 ⊗ … ⊗ P_n` on lists.

* `K`: the scalars
* `Ω`: the outcomes of each draw
* `[One K]`, `[Mul K]`: the weights of the point mass and of the products

The list of laws (the unnamed argument) is read from its head; the result is a weighted list of
lists of outcomes. -/
def seqLaw [One K] [Mul K] : List (FinDist K Ω) → FinDist K (List Ω)
  | [] => FinDist.pure []
  | d :: ds => d.bind fun ω => (seqLaw ds).map (ω :: ·)

/-- **the product fleet** (§6, before Prop. 7) of a list of one-robot settings: a strategy is a
list of one strategy per component, an outcome a list of one outcome per component, the law is
the product, and the cells of robot i read coordinate i.

* `K`, `Str`, `Ω`: the scalars, the strategies and the outcomes of the components
* `[One K]`, `[Mul K]`: the arithmetic of the product law
* `ss`: the list of the component settings, each with one robot

The result is a setting with strategies `List Str` and outcomes `List Ω`. -/
def StratSetting.prod [One K] [Mul K] (ss : List (StratSetting K Str Ω)) :
    StratSetting K (List Str) (List Ω) where
  strats := (ss.map StratSetting.strats).sections
  law σs := seqLaw (List.zipWith (fun s σ => s.law σ) ss σs)
  robots := ss.mapIdx fun i s => (s.robots.headD []).map fun c ω => ω[i]?.any c

/-- a deterministic robot with `k` freely selectable behaviours: strategy j yields outcome j for
sure, and the cells are the single outcomes 0, …, k − 1.

* `K`: the scalars
* `[One K]`: the weight 1 of the point mass
* `k`: the number of behaviours

The result is a setting with strategies and outcomes in `ℕ`. -/
def freeRobot (K : Type) [One K] (k : ℕ) : StratSetting K ℕ ℕ where
  strats := List.range k
  law σ := FinDist.pure σ
  robots := [(List.range k).map fun j ω => ω == j]

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Candidate (decision 16).**  The count-level standard steerability of robot i (7):
`prevCount κ` of its list of q(c).

* `K`: the scalars, the type of the probabilities and capabilities
* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `κ`: the natural exponent, `κ = 1/ζ′`
* `s`: the setting
* `i`: the index of the robot

The result is `prevCount κ [q(c) | c a cell of robot i]`, an element of `K`. -/
def steerCount (κ : ℕ) (s : StratSetting K Str Ω) (i : ℕ) : K :=
  prevCount κ ((s.robots.getD i []).map s.prevCap)

/-- **Candidate (decision 16).**  The count-level attainment steerability of robot i (4).

* `K`: the scalars, the type of the probabilities and capabilities
* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `n`: the natural exponent `ζ′₊`
* `s`: the setting
* `i`: the index of the robot

The result is `attCount n [p(c) | c a cell of robot i]`, an element of `K`. -/
def attSteerCount (n : ℕ) (s : StratSetting K Str Ω) (i : ℕ) : K :=
  attCount n ((s.robots.getD i []).map s.attCap)

end Values

noncomputable section ValuesReal

/-- **Candidate (decision 16).**  S_r (7) of robot i over ℝ.

* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `ζ'`: the parameter of the functional
* `s`: the setting over ℝ
* `i`: the index of the robot

The result is the real number `steer ζ′ [q(c) | c a cell of robot i]`. -/
def steerR (ζ' : ℝ) (s : StratSetting ℝ Str Ω) (i : ℕ) : ℝ :=
  steer ζ' ((s.robots.getD i []).map s.prevCap)

/-- **Candidate (decision 16).**  S_r⁺ (4) of robot i over ℝ.

* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `ζp`: the parameter `ζ′₊`
* `s`: the setting over ℝ
* `i`: the index of the robot

The result is the real number `steerAtt ζ′₊ [p(c) | c a cell of robot i]`. -/
def attSteer (ζp : ℝ) (s : StratSetting ℝ Str Ω) (i : ℕ) : ℝ :=
  steerAtt ζp ((s.robots.getD i []).map s.attCap)

/-- **Candidate (decision 16).**  S_R⁺ (4): the attainment functional on the joint cells.

* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `ζp`: the parameter `ζ′₊`
* `s`: the setting over ℝ

The result is the real number `steerAtt ζ′₊ [p(c) | c ∈ jointCells s]`. -/
def jointAttSteer (ζp : ℝ) (s : StratSetting ℝ Str Ω) : ℝ :=
  steerAtt ζp ((jointCells s).map s.attCap)

/-- **Candidate (decision 16).**  S_R^∪ (§7): the steerability functional on the union goal
set.

* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `ζ'`: the parameter of the functional
* `s`: the setting over ℝ

The result is the real number `steer ζ′ [q(c) | c ∈ unionCells s]`. -/
def unionSteer (ζ' : ℝ) (s : StratSetting ℝ Str Ω) : ℝ :=
  steer ζ' ((unionCells s).map s.prevCap)

/-- **Candidate (decision 16).**  F (5) of the robots' values S_r.

* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `ξ'`: the parameter of the aggregate
* `ζ'`: the parameter of the robots' functional
* `s`: the setting over ℝ

The result is the real number `fleet ξ′ (S_r)_r`. -/
def fleetSteer (ξ' ζ' : ℝ) (s : StratSetting ℝ Str Ω) : ℝ :=
  fleet ξ' (s.robots.map fun cells => steer ζ' (cells.map s.prevCap))

/-- **Candidate (decision 16), a named variant.**  F⁰ (17) of the robots' values S_r.

* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `ξ'`: the parameter of the aggregate
* `ζ'`: the parameter of the robots' functional
* `s`: the setting over ℝ

The result is the real number `fleet0 ξ′ (S_r)_r`. -/
def fleetSteer0 (ξ' ζ' : ℝ) (s : StratSetting ℝ Str Ω) : ℝ :=
  fleet0 ξ' (s.robots.map fun cells => steer ζ' (cells.map s.prevCap))

/-- **Candidate (decision 16).**  F⁺: F (5) of the robots' values S_r⁺.

* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `ξ'`: the parameter of the aggregate
* `ζp`: the parameter `ζ′₊` of the robots' attainment functional
* `s`: the setting over ℝ

The result is the real number `fleet ξ′ (S_r⁺)_r`. -/
def fleetAttSteer (ξ' ζp : ℝ) (s : StratSetting ℝ Str Ω) : ℝ :=
  fleet ξ' (s.robots.map fun cells => steerAtt ζp (cells.map s.attCap))

/-- the transfer of (sP6) in the reading of Table 1 of the note: δ > 0 of steerability moves
from robot j to the less steerable robot i, and the order is kept.

* `vals`: the robots' values before
* `vals'`: the robots' values after

The result is the proposition that there are indices `i`, `j` and `δ > 0` with
`vals[i] + δ ≤ vals[j] − δ` and `vals'` equal to `vals` with `δ` added at `i` and taken at `j`. -/
def Transfer (vals vals' : List ℝ) : Prop :=
  ∃ i j : ℕ, ∃ δ : ℝ, i < vals.length ∧ j < vals.length ∧ 0 < δ ∧
    vals.getD i 0 + δ ≤ vals.getD j 0 - δ ∧
    vals' = (vals.set i (vals.getD i 0 + δ)).set j (vals.getD j 0 - δ)

end ValuesReal

/-! ### Linking lemmas on settings -/

/-- S_r at count level, for ζ′ = 1/κ.

* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `κ`: the natural exponent, `ζ′ = 1/κ`
* `hκ`: the hypothesis `κ ≠ 0`
* `s`: the setting over ℝ
* `i`: the index of the robot
* `hc`: the hypothesis that `q(c) ≥ 0` for every cell `c` of robot `i`

The result is `steerR (1/κ) s i = −(1/κ) log₂ (steerCount κ s i)`. -/
theorem steerR_eq_steerCount (κ : ℕ) (hκ : κ ≠ 0) (s : StratSetting ℝ Str Ω) (i : ℕ)
    (hc : ∀ c ∈ s.robots.getD i [], 0 ≤ s.prevCap c) :
    steerR (1 / κ) s i = -(1 / κ) * Real.logb 2 (steerCount κ s i) :=
  steer_eq_prevCount κ hκ _ fun x hx => by
    obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hx
    exact hc c hc'

/-- S_r⁺ at count level, for ζ′₊ = n natural.

* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `n`: the natural exponent `ζ′₊`
* `s`: the setting over ℝ
* `i`: the index of the robot

The result is `attSteer n s i = log₂ (attSteerCount n s i)`. -/
theorem attSteer_eq_attSteerCount (n : ℕ) (s : StratSetting ℝ Str Ω) (i : ℕ) :
    attSteer n s i = Real.logb 2 (attSteerCount n s i) :=
  steerAtt_eq_attCount n _

/-! ### Statements of the narrow scope: Proposition 2 -/

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Prop. 2(a), count level.**  For capabilities in (0, 1] and κ ≥ 1: 1 ≤ `prevCount κ caps`,
with equality iff every capability is 1.

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the natural exponent
* `hκ`: the hypothesis `1 ≤ κ`
* `caps`: the capabilities
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is `1 ≤ prevCount κ caps`, with equality iff every capability is 1. -/
theorem prop2a_count (κ : ℕ) (hκ : 1 ≤ κ) (caps : List K) (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    1 ≤ prevCount κ caps ∧ (prevCount κ caps = 1 ↔ ∀ x ∈ caps, x = 1) := by
  have hterm : ∀ x ∈ caps, 0 ≤ x⁻¹ ^ κ - 1 := fun x hx => by
    have h1 : 1 ≤ x⁻¹ := (one_le_inv₀ (hc x hx).1).2 (hc x hx).2
    exact sub_nonneg.2 (one_le_pow₀ h1)
  have hD : 0 ≤ deficit κ caps :=
    List.sum_nonneg fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact hterm x hx
  refine ⟨le_add_of_nonneg_right hD, ?_⟩
  unfold prevCount
  rw [add_eq_left]
  constructor
  · intro h x hx
    have h0 : x⁻¹ ^ κ - 1 = 0 := by
      exact List.all_zero_of_le_zero_le_of_sum_eq_zero (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact hterm z hz) h (List.mem_map.2 ⟨x, hx, rfl⟩)
    have hx1 : x⁻¹ ^ κ = 1 := sub_eq_zero.1 h0
    have hinv : x⁻¹ = 1 :=
      (pow_eq_one_iff_of_nonneg (inv_nonneg.2 (hc x hx).1.le) (by omega)).1 hx1
    exact inv_eq_one.1 hinv
  · intro h
    have hmap : caps.map (fun x => x⁻¹ ^ κ - 1) = caps.map fun _ => (0 : K) :=
      List.map_congr_left fun x hx => by rw [h x hx, inv_one, one_pow, sub_self]
    unfold deficit
    rw [hmap]
    simp

/-- **Prop. 2(a) over ℝ.**  `steer ζ′ caps ≤ 0`, with equality iff every capability is 1.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `caps`: the capabilities
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is `steer ζ′ caps ≤ 0`, with equality iff every capability is 1. -/
theorem prop2a_real (ζ' : ℝ) (hζ : 0 < ζ') (caps : List ℝ) (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    steer ζ' caps ≤ 0 ∧ (steer ζ' caps = 0 ↔ ∀ x ∈ caps, x = 1) := by
  sorry

/-- **Prop. 2(b), count level.**  For natural θ ≥ 1: `prevCount (θκ) ≤ (prevCount κ)^θ`.

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the natural exponent
* `θ`: the natural factor
* `hθ`: the hypothesis `1 ≤ θ`
* `caps`: the capabilities
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is `prevCount (θκ) caps ≤ (prevCount κ caps)^θ`. -/
theorem prop2b_count (κ θ : ℕ) (hθ : 1 ≤ θ) (caps : List K) (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    prevCount (θ * κ) caps ≤ prevCount κ caps ^ θ := by
  sorry

/-- **Prop. 2(b) over ℝ.**  ζ′ ↦ `steer ζ′ caps` is antitone on (0, ∞).

* `caps`: the capabilities
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is that `ζ′ ↦ steer ζ′ caps` is antitone on `(0, ∞)`. -/
theorem prop2b_real (caps : List ℝ) (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    AntitoneOn (fun ζ' => steer ζ' caps) (Set.Ioi 0) := by
  sorry

/-- **Prop. 2(b), the bounds (8) at count level**, for a non-empty list of n capabilities in
(0, 1]: `(min)⁻¹^κ ≤ prevCount κ ≤ min(n·(min)⁻¹^κ, (prod)⁻¹^κ)`.

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the natural exponent
* `caps`: the capabilities
* `hne`: the hypothesis `caps ≠ []`
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is the two bounds on `prevCount κ caps` above. -/
theorem prop2b_bounds_count (κ : ℕ) (caps : List K) (hne : caps ≠ [])
    (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    (steerMinCount caps)⁻¹ ^ κ ≤ prevCount κ caps ∧
      prevCount κ caps
        ≤ min (caps.length * (steerMinCount caps)⁻¹ ^ κ) ((steerInfCount caps)⁻¹ ^ κ) := by
  sorry

/-- **Prop. 2(b), the bounds (8) over ℝ**: Σ log₂ x ≤ S ≤ log₂ min and S ≥ log₂ min − ζ′ log₂ n.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `caps`: the capabilities
* `hne`: the hypothesis `caps ≠ []`
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is the three bounds on `steer ζ′ caps` above. -/
theorem prop2b_bounds_real (ζ' : ℝ) (hζ : 0 < ζ') (caps : List ℝ) (hne : caps ≠ [])
    (hc : ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    steerInf caps ≤ steer ζ' caps ∧ steer ζ' caps ≤ steerMin caps ∧
      steerMin caps - ζ' * Real.logb 2 caps.length ≤ steer ζ' caps := by
  sorry

/-- the probability of the complement of an event under a probability.

* `Ω`: the outcomes
* `L`: the scalars
* `[Ring L]`: the subtraction of masses
* `d`: the weighted list of outcomes
* `g`: the event

The result is `(d.filter (¬g)).mass = d.mass − (d.filter g).mass`. -/
theorem mass_filter_not {L : Type} [Ring L] (d : FinDist L Ω) (g : Ω → Bool) :
    (d.filter fun ω => !g ω).mass = d.mass - (d.filter g).mass := by
  obtain ⟨l⟩ := d
  simp only [FinDist.mass, FinDist.filter]
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases hp : g p.1 = true
    · simp only [hp, Bool.not_true, List.filter_cons, Bool.false_eq_true, ite_false, ite_true,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      abel
    · simp only [Bool.not_eq_true] at hp
      simp only [hp, Bool.not_false, List.filter_cons, Bool.false_eq_true, ite_false, ite_true,
        List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      abel

omit [IsStrictOrderedRing K] in
/-- **Prop. 2(c).**  If robot i is open-loop and shows its cell c with probability π under every
strategy, then q(c) = 1 − π.

* `K`: the scalars, the type of the probabilities and capabilities
* `Str`: the overseer's strategies
* `Ω`: the outcomes
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `s`: the setting
* `hs`: the hypothesis that `s` satisfies its laws
* `i`: the index of the robot
* `_hi`: the hypothesis that robot `i` is open-loop
* `c`: the cell
* `_hc`: the hypothesis that `c` is a cell of robot `i`
* `π`: the common probability of `c`
* `hπ`: the hypothesis `P_σ(c) = π` for every listed strategy `σ`

The result is `s.prevCap c = 1 − π`. -/
theorem prop2c (s : StratSetting K Str Ω) (hs : s.WF) (i : ℕ) (_hi : OpenLoop s i)
    (c : Ω → Bool) (_hc : c ∈ s.robots.getD i []) (π : K)
    (hπ : ∀ σ ∈ s.strats, s.prob σ c = π) : s.prevCap c = 1 - π := by
  unfold prevCap cap
  apply maxD_eq_of_forall
  · simpa using hs.strats_ne
  · intro x hx
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hx
    unfold prob
    rw [mass_filter_not, (hs.law_prob σ hσ).2]
    exact congrArg (1 - ·) (hπ σ hσ)

/-! ### Equation (16) -/

/-- **(16) over ℝ**, for a non-empty list of n reals: min − (log₂ n)/ξ′ ≤ F ≤ min.

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `0 < ξ′`
* `vals`: the robots' values
* `hne`: the hypothesis `vals ≠ []`

The result is `minD 0 vals − (log₂ n)/ξ′ ≤ fleet ξ′ vals ≤ minD 0 vals`, for `n` the length. -/
theorem eq16_real (ξ' : ℝ) (hξ : 0 < ξ') (vals : List ℝ) (hne : vals ≠ []) :
    minD 0 vals - Real.logb 2 vals.length / ξ' ≤ fleet ξ' vals ∧ fleet ξ' vals ≤ minD 0 vals := by
  sorry

/-- **(16) at count level**: max ≤ Σ ≤ n·max on the positive values c^e.

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `e`: the integer exponent
* `counts`: the values
* `hc`: the hypothesis that every value is `> 0`

The result is `max c^e ≤ fleetCount e counts ≤ n · max c^e`, for `n` the length. -/
theorem eq16_count (e : ℤ) (counts : List K) (hc : ∀ c ∈ counts, 0 < c) :
    maxD 0 (counts.map fun c => c ^ e) ≤ fleetCount e counts ∧
      fleetCount e counts ≤ counts.length * maxD 0 (counts.map fun c => c ^ e) := by
  sorry

/-! ### Proposition 7 -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Prop. 7(a) at count level**: the additive quantity of F is a sum, so grouping the values
into blocks and adding the blocks' sums gives the same.

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `e`: the integer exponent
* `blocks`: the values grouped into blocks

The result is `fleetCount e blocks.flatten = ∑_b fleetCount e b`. -/
theorem prop7a_count (e : ℤ) (blocks : List (List K)) :
    fleetCount e blocks.flatten = (blocks.map (fleetCount e)).sum := by
  simp only [fleetCount, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  rfl

/-- the value of a block under `fleet` gives back its additive quantity.

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `ξ′ ≠ 0`
* `b`: the block of values
* `hb`: the hypothesis `b ≠ []`

The result is `2^(−ξ′ · fleet ξ′ b) = ∑_v 2^(−ξ′ v)`. -/
theorem rpow_neg_mul_fleet (ξ' : ℝ) (hξ : ξ' ≠ 0) (b : List ℝ) (hb : b ≠ []) :
    (2 : ℝ) ^ (-ξ' * fleet ξ' b) = (b.map fun v => (2 : ℝ) ^ (-ξ' * v)).sum := by
  have hpos : 0 < (b.map fun v => (2 : ℝ) ^ (-ξ' * v)).sum := by
    cases b with
    | nil => exact absurd rfl hb
    | cons v l =>
      simp only [List.map_cons, List.sum_cons]
      exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by norm_num) _)
        (List.sum_nonneg fun y hy => by
          obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
          exact (Real.rpow_pos_of_pos (by norm_num) _).le)
  have he : -ξ' * fleet ξ' b = Real.logb 2 (b.map fun v => (2 : ℝ) ^ (-ξ' * v)).sum := by
    unfold fleet
    field_simp
  rw [he, Real.rpow_logb (by norm_num) (by norm_num) hpos]

/-- **Prop. 7(a) over ℝ, representative merges**: for every grouping of a list of reals into
non-empty blocks, F of the blocks' values is F of the whole list.

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `ξ′ ≠ 0`
* `blocks`: the values grouped into blocks
* `hne`: the hypothesis that no block is empty

The result is `fleet ξ′ (fleet ξ′ b)_b = fleet ξ′ blocks.flatten`. -/
theorem prop7a_real (ξ' : ℝ) (hξ : ξ' ≠ 0) (blocks : List (List ℝ))
    (hne : ∀ b ∈ blocks, b ≠ []) :
    fleet ξ' (blocks.map (fleet ξ')) = fleet ξ' blocks.flatten := by
  have hmap : ((blocks.map (fleet ξ')).map fun v => (2 : ℝ) ^ (-ξ' * v))
      = blocks.map fun b => (b.map fun v => (2 : ℝ) ^ (-ξ' * v)).sum := by
    rw [List.map_map]
    exact List.map_congr_left fun b hb => rpow_neg_mul_fleet ξ' hξ b (hne b hb)
  have h1 : fleet ξ' (blocks.map (fleet ξ'))
      = -(1 / ξ') * Real.logb 2 ((blocks.map (fleet ξ')).map fun v => (2 : ℝ) ^ (-ξ' * v)).sum :=
    rfl
  rw [h1, hmap]
  unfold fleet
  rw [List.map_flatten, List.sum_flatten, List.map_map]
  rfl

/-- **Prop. 8(a)** on product fleets, entering only as a lemma of Prop. 7(b) (question C30):
S_R⁺ is the sum of the robots' S_r⁺.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `0 < ζ′₊`
* `ss`: the component settings
* `hss`: the hypothesis that every component satisfies its laws and has one robot

The result is `jointAttSteer ζ′₊ (prod ss) = ∑_s attSteer ζ′₊ s 0`. -/
theorem prop8a_prod (ζp : ℝ) (hζ : 0 < ζp) (ss : List (StratSetting ℝ Str Ω))
    (hss : ∀ s ∈ ss, s.WF ∧ s.robots.length = 1) :
    jointAttSteer ζp (StratSetting.prod ss) = (ss.map fun s => attSteer ζp s 0).sum := by
  sorry

/-- **Prop. 7(b), first claim.**  A function of settings that equals S_r⁺ on settings with one
robot and is invariant under coalition merges is S_R⁺.

* `Str`, `Ω`: the strategies and the outcomes of the settings
* `ζp`: the parameter `ζ′₊`
* `F`: the function of settings
* `h1`: the hypothesis that `F` is `attSteer ζ′₊ · 0` on settings with one robot
* `hc`: the hypothesis that `F` is invariant under the coalition merges of every grouping of the
  robots
* `s`: the setting

The result is `F s = jointAttSteer ζ′₊ s`. -/
theorem prop7b_joint (ζp : ℝ) (F : StratSetting ℝ Str Ω → ℝ)
    (h1 : ∀ s : StratSetting ℝ Str Ω, s.robots.length = 1 → F s = attSteer ζp s 0)
    (hc : ∀ (s : StratSetting ℝ Str Ω) blocks, blocks.flatten.Perm s.robots →
      F (coalition s blocks) = F s)
    (s : StratSetting ℝ Str Ω) : F s = jointAttSteer ζp s := by
  rw [← hc s [s.robots] (by simp), h1 _ (by simp [coalition])]
  rfl

/-- **Prop. 7(b) on product fleets**: such a function is the sum of the robots' S_r⁺.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `0 < ζ′₊`
* `F`: the function of settings over lists
* `h1`: the hypothesis that `F` is `attSteer ζ′₊ · 0` on settings with one robot
* `hc`: the hypothesis that `F` is invariant under coalition merges
* `ss`: the component settings
* `hss`: the hypothesis that every component satisfies its laws and has one robot

The result is `F (prod ss) = ∑_s attSteer ζ′₊ s 0`. -/
theorem prop7b_prod (ζp : ℝ) (hζ : 0 < ζp) (F : StratSetting ℝ (List Str) (List Ω) → ℝ)
    (h1 : ∀ s : StratSetting ℝ (List Str) (List Ω), s.robots.length = 1 →
      F s = attSteer ζp s 0)
    (hc : ∀ (s : StratSetting ℝ (List Str) (List Ω)) blocks, blocks.flatten.Perm s.robots →
      F (coalition s blocks) = F s)
    (ss : List (StratSetting ℝ Str Ω)) (hss : ∀ s ∈ ss, s.WF ∧ s.robots.length = 1) :
    F (StratSetting.prod ss) = (ss.map fun s => attSteer ζp s 0).sum := by
  rw [prop7b_joint ζp F h1 hc, prop8a_prod ζp hζ ss hss]

/-- **Prop. 7(b), the violation of (sP6) in the reading of Table 1**: two product fleets of
deterministic robots, with 4 and 1 and with 2 and 2 freely selectable behaviours, whose values
S_r⁺ (2, 0) and (1, 1) differ by a transfer from the more to the less steerable robot, and on
which such a function is equal.

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `0 < ζ′₊`
* `F`: the function of settings
* `h1`: the hypothesis that `F` is `attSteer ζ′₊ · 0` on settings with one robot
* `hc`: the hypothesis that `F` is invariant under coalition merges

The result is the values 2, 0 and 1 of `attSteer` on the free robots with 4, 1 and 2 behaviours,
`Transfer [2, 0] [1, 1]`, and the equality of `F` on the two product fleets. -/
theorem prop7b_transfer (ζp : ℝ) (hζ : 0 < ζp) (F : StratSetting ℝ (List ℕ) (List ℕ) → ℝ)
    (h1 : ∀ s : StratSetting ℝ (List ℕ) (List ℕ), s.robots.length = 1 → F s = attSteer ζp s 0)
    (hc : ∀ (s : StratSetting ℝ (List ℕ) (List ℕ)) blocks, blocks.flatten.Perm s.robots →
      F (coalition s blocks) = F s) :
    attSteer ζp (freeRobot ℝ 4) 0 = 2 ∧ attSteer ζp (freeRobot ℝ 1) 0 = 0 ∧
      attSteer ζp (freeRobot ℝ 2) 0 = 1 ∧ Transfer [2, 0] [1, 1] ∧
      F (StratSetting.prod [freeRobot ℝ 4, freeRobot ℝ 1])
        = F (StratSetting.prod [freeRobot ℝ 2, freeRobot ℝ 2]) := by
  sorry

/-- **Prop. 7(b), two robots with two freely selectable behaviours each**: such a function has the
value 2, and F⁺ = 1 − 1/ξ′.

* `ζp`: the parameter `ζ′₊`
* `ξ'`: the parameter of the aggregate
* `hζ`: the hypothesis `0 < ζ′₊`
* `hξ`: the hypothesis `0 < ξ′`
* `F`: the function of settings
* `h1`: the hypothesis that `F` is `attSteer ζ′₊ · 0` on settings with one robot
* `hc`: the hypothesis that `F` is invariant under coalition merges

The result is `F (prod [freeRobot 2, freeRobot 2]) = 2` and `fleetAttSteer ξ′ ζ′₊` of it is
`1 − 1/ξ′`. -/
theorem prop7b_two (ζp ξ' : ℝ) (hζ : 0 < ζp) (hξ : 0 < ξ')
    (F : StratSetting ℝ (List ℕ) (List ℕ) → ℝ)
    (h1 : ∀ s : StratSetting ℝ (List ℕ) (List ℕ), s.robots.length = 1 → F s = attSteer ζp s 0)
    (hc : ∀ (s : StratSetting ℝ (List ℕ) (List ℕ)) blocks, blocks.flatten.Perm s.robots →
      F (coalition s blocks) = F s) :
    F (StratSetting.prod [freeRobot ℝ 2, freeRobot ℝ 2]) = 2 ∧
      fleetAttSteer ξ' ζp (StratSetting.prod [freeRobot ℝ 2, freeRobot ℝ 2]) = 1 - 1 / ξ' := by
  sorry

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Prop. 7(c) and 9(a) at count level**: the deficit of a union is the sum of the deficits.

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `κ`: the natural exponent
* `ls`: the capabilities grouped by robot

The result is `deficit κ ls.flatten = ∑_l deficit κ l`. -/
theorem deficit_flatten (κ : ℕ) (ls : List (List K)) :
    deficit κ ls.flatten = (ls.map (deficit κ)).sum := by
  simp only [deficit, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Prop. 7(c) at count level (m = 1)**: the additive quantity of F⁰ on the values 1 + D_r is
the sum of the deficits.

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `Ds`: the deficits `D_r`

The result is `fleet0Count 1 (1 + D_r)_r = ∑_r D_r`. -/
theorem fleet0Count_one (Ds : List K) : fleet0Count 1 (Ds.map (1 + ·)) = Ds.sum := by
  simp only [fleet0Count, List.map_map, Function.comp_def, zpow_one, add_sub_cancel_left,
    List.map_id']

/-- **Prop. 7(c) over ℝ.**  For ξ′ = 1/ζ′ and every grouping of the robots into blocks, each
block one robot with the union of its members' cells, F⁰ is unchanged.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ'`: the parameter of the robots' functional
* `hζ`: the hypothesis `0 < ζ′`
* `s`: the setting over ℝ
* `blocks`: the grouping of the robots into blocks
* `hb`: the hypothesis that the blocks, concatenated, are a permutation of the robots
* `hcap`: the hypothesis that `q(c) ∈ (0, 1]` for every cell

The result is `fleetSteer0 (1/ζ′) ζ′ (unionMerge s blocks) = fleetSteer0 (1/ζ′) ζ′ s`. -/
theorem prop7c_real (ζ' : ℝ) (hζ : 0 < ζ') (s : StratSetting ℝ Str Ω)
    (blocks : List (List (List (Ω → Bool)))) (hb : blocks.flatten.Perm s.robots)
    (hcap : ∀ c ∈ s.robots.flatten, 0 < s.prevCap c ∧ s.prevCap c ≤ 1) :
    fleetSteer0 (1 / ζ') ζ' (unionMerge s blocks) = fleetSteer0 (1 / ζ') ζ' s := by
  sorry

/-- **Prop. 7(c), (sP6) in the reading of Table 1**: on non-positive values, a transfer from a
more to a less steerable robot with the order kept raises F⁰.

* `ξ'`: the parameter of the aggregate
* `hξ`: the hypothesis `0 < ξ′`
* `vals`, `vals'`: the robots' values before and after the transfer
* `hv`: the hypothesis that every value of `vals` is `≤ 0`
* `ht`: the hypothesis `Transfer vals vals'`

The result is `fleet0 ξ′ vals < fleet0 ξ′ vals'`. -/
theorem prop7c_sP6 (ξ' : ℝ) (hξ : 0 < ξ') (vals vals' : List ℝ) (hv : ∀ v ∈ vals, v ≤ 0)
    (ht : Transfer vals vals') : fleet0 ξ' vals < fleet0 ξ' vals' := by
  sorry

/-! ### Proposition 9(a) -/

/-- **Prop. 9(a) over ℝ**, on lists of capabilities in (0, 1]: S^∪ = −ζ′ log₂(1 + Σ_r D_r) is
F⁰ with ξ′ = 1/ζ′, and Σ_r S_r ≤ S^∪ ≤ min_r S_r.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `rs`: the capabilities grouped by robot
* `hc`: the hypothesis that every capability lies in `(0, 1]`

The result is the equation and the two bounds above. -/
theorem prop9a_real (ζ' : ℝ) (hζ : 0 < ζ') (rs : List (List ℝ))
    (hc : ∀ caps ∈ rs, ∀ x ∈ caps, 0 < x ∧ x ≤ 1) :
    steer ζ' rs.flatten = fleet0 (1 / ζ') (rs.map (steer ζ')) ∧
      (rs.map (steer ζ')).sum ≤ steer ζ' rs.flatten ∧
      (rs ≠ [] → steer ζ' rs.flatten ≤ minD 0 (rs.map (steer ζ'))) := by
  sorry

/-- **Prop. 9(a) on a setting**: S_R^∪ = F⁰ with ξ′ = 1/ζ′.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `s`: the setting over ℝ
* `hcap`: the hypothesis that `q(c) ∈ (0, 1]` for every cell

The result is `unionSteer ζ′ s = fleetSteer0 (1/ζ′) ζ′ s`. -/
theorem prop9a_setting (ζ' : ℝ) (hζ : 0 < ζ') (s : StratSetting ℝ Str Ω)
    (hcap : ∀ c ∈ s.robots.flatten, 0 < s.prevCap c ∧ s.prevCap c ≤ 1) :
    unionSteer ζ' s = fleetSteer0 (1 / ζ') ζ' s := by
  have h := (prop9a_real ζ' hζ (s.robots.map fun cells => cells.map s.prevCap) (by
    intro caps hcaps x hx
    obtain ⟨cells, hcells, rfl⟩ := List.mem_map.1 hcaps
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact hcap c (List.mem_flatten.2 ⟨cells, hcells, hc⟩))).1
  rw [← List.map_flatten, List.map_map] at h
  exact h

/-- **Prop. 9(a) at count level**: the deficit of the union is Σ_r D_r, and for D_r ≥ 0,
max_r (1 + D_r) ≤ 1 + Σ_r D_r ≤ Π_r (1 + D_r).

* `K`: the scalars, the type of the probabilities and capabilities
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the natural exponent
* `rs`: the capabilities grouped by robot
* `hD`: the hypothesis that every robot's deficit is `≥ 0`

The result is the equation and the two bounds above. -/
theorem prop9a_count (κ : ℕ) (rs : List (List K)) (hD : ∀ caps ∈ rs, 0 ≤ deficit κ caps) :
    deficit κ rs.flatten = (rs.map (deficit κ)).sum ∧
      maxD 0 (rs.map (prevCount κ)) ≤ prevCount κ rs.flatten ∧
      prevCount κ rs.flatten ≤ (rs.map (prevCount κ)).prod := by
  refine ⟨deficit_flatten κ rs, ?_⟩
  sorry

/-! ### Examples over ℚ, evaluated by the kernel -/

namespace StrategicExample

/-- two strategies, three outcomes; strategy 0 gives outcome 0 or 1 with probability 1/2 each,
strategy 1 gives 1 with probability 1/4 and 2 with 3/4; one robot whose cells are the outcomes.
It has no parameters; the result is a setting over ℚ with strategies and outcomes in `ℕ`. -/
def ex : StratSetting ℚ ℕ ℕ where
  strats := [0, 1]
  law σ := if σ = 0 then ⟨[(0, 1 / 2), (1, 1 / 2)]⟩ else ⟨[(1, 1 / 4), (2, 3 / 4)]⟩
  robots := [[fun ω => ω == 0, fun ω => ω == 1, fun ω => ω == 2]]

/-- q(c) of the three cells: 1, 3/4, 1 -/
example : (ex.robots.getD 0 []).map ex.prevCap = [1, 3 / 4, 1] := by decide +kernel

/-- p(c) of the three cells: 1/2, 1/2, 3/4 -/
example : (ex.robots.getD 0 []).map ex.attCap = [1 / 2, 1 / 2, 3 / 4] := by decide +kernel

/-- 2^(−S_r) for ζ′ = 1 is 1 + (4/3 − 1) = 4/3 -/
example : steerCount 1 ex 0 = 4 / 3 := by decide +kernel

/-- 2^(S_r⁺) for ζ′₊ = 1 is 1/2 + 1/2 + 3/4 -/
example : attSteerCount 1 ex 0 = 7 / 4 := by decide +kernel

/-- the count-level functional on two capabilities: 1 + (2 − 1) + (4 − 1) = 5, and for κ = 2:
1 + 3 + 15 = 19 -/
example : prevCount 1 ([1 / 2, 1 / 4] : List ℚ) = 5 ∧
    prevCount 2 ([1 / 2, 1 / 4] : List ℚ) = 19 := by
  decide +kernel

end StrategicExample

end Steerability

end SafeAgents

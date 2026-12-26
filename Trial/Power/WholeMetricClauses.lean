import Trial.Power.WholeMetricNumbers
import Trial.Power.WholeLowGen

/-!
# Trial: the list of axioms on the complete weighted metric, clause by clause

`MetricAxioms` (`Trial/Power/WholeMetric.lean`) puts the axioms on the count `V`, on the power `I`
of one player, on the power `P` of all players and on long-term power `L` into one list. This file
gives each of them a name, so that one can speak about the list with one axiom left out
(`Trial/Power/WholeMetricIndep.lean`).

* `AggClause`: the names of (P1) to (P5); `MetricClause`: the names of the 31 axioms, that is 12 on
  `V` for one type of players, one that compares types of players, 3 on `I`, 5 on `P`, 10 on `L`.
* `HierMetric.HasProfile`, (P0): `P` is a function `Φ` of the numbers of humans and the powers of
  the players. `HierMetric.HasRule`, (L0): `L` follows a rule `R` for one move. These two are the
  frame: the axioms on `P` speak about `Φ`, those on `L` about `R`.
* `metricAxioms_iff_clauses`: the list is the frame together with the 31 clauses.
* `metricOf`: the power metric with given `V`, `I`, `Φ` and `R`; it is in the frame.
* `exists_profile_class`, `exists_move_class`: with the note's `V` and `I`, every profile occurs in
  the class, and with the note's `P` every pair of a present power and a law of a move. So `Φ` and
  `R` are determined by the metric where the axioms read them.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeLow WholeCount

namespace WholeMetric

variable {A Ar : Type}

/-! ### The names -/

/-- **The names of the axioms (P1) to (P5)** on a function of the profile. -/
inductive AggClause
  /-- (P1) `WholeAgg.AxiomSplit` -/
  | split
  /-- (P2) `WholeAgg.AxiomSeparable` -/
  | separable
  /-- (P3) `WholeAgg.AxiomRatio` -/
  | ratio
  /-- (P4) `WholeAgg.AxiomNoComp` -/
  | noComp
  /-- (P5) `WholeAgg.AxiomUnit` -/
  | unit

/-- the function `Φ` meets the axiom with the given name.

* `Φ`: the function of the profile
* the last argument: the name

The result is a proposition. -/
def AggClause.Holds (Φ : Multiset (ℝ × ℝ) → ℝ) : AggClause → Prop
  | .split => WholeAgg.AxiomSplit Φ
  | .separable => WholeAgg.AxiomSeparable Φ
  | .ratio => WholeAgg.AxiomRatio Φ
  | .noComp => WholeAgg.AxiomNoComp Φ
  | .unit => WholeAgg.AxiomUnit Φ

/-- the axioms on the function of the profile are the five clauses.

* `Φ`: the function

The result is `AggAxioms Φ ↔ ∀ b, b.Holds Φ`. -/
theorem aggAxioms_iff_clauses (Φ : Multiset (ℝ × ℝ) → ℝ) :
    WholeAgg.AggAxioms Φ ↔ ∀ b : AggClause, b.Holds Φ :=
  ⟨fun h b => by cases b; exacts [h.split, h.separable, h.ratio, h.noComp, h.unit],
    fun h => ⟨h .split, h .separable, h .ratio, h .noComp, h .unit⟩⟩

/-- **The names of the axioms on a power metric on hierarchies.** -/
inductive MetricClause
  /-- an axiom (V0) to (V6) on the count, for each type of players

  * `a`: an element of `CountAxiom` -/
  | count (a : CountAxiom)
  /-- it does not matter who else plays, `AxiomSameAcross` -/
  | across
  /-- equal counts, equal power, `AxiomSamePower` -/
  | samePower
  /-- halving a chance costs one bit, `AxiomBits` -/
  | bits
  /-- no waypoint, no power, `AxiomNoPower` -/
  | noPower
  /-- an axiom (P1) to (P5) on the power of all players

  * `b`: a clause of the list of axioms -/
  | together (b : AggClause)
  /-- a clause of (L1) to (L6) on long-term power

  * `c`: an element of `WholeLow.LowClause` -/
  | long (c : LowClause)

/-! ### The frame -/

/-- **(P0) for a power metric** (for review): the power of all players at a situation is `Φ` of the
multiset of the pairs (number of humans, power) of the players.

* `A`, `Ar`: the actions (implicit)
* `M`: the metric
* `Φ`: the function of the profile

The result is a proposition. -/
def _root_.SafeAgents.HierMetric.HasProfile (M : HierMetric A Ar) (Φ : Multiset (ℝ × ℝ) → ℝ) :
    Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
    ∀ s, M.P H ι St Hy Vbar s = Φ (Hy.profileAt (M.I H ι St Hy Vbar) s)

/-- **(L0) for a power metric** (for review): at the edge long-term power is the given value, and
elsewhere it is `R` of the present power and of the joint law of the wait and of the later value.

* `A`, `Ar`: the actions (implicit)
* `M`: the metric
* `R`: the rule for one move

The result is a proposition. -/
def _root_.SafeAgents.HierMetric.HasRule (M : HierMetric A Ar) (R : MoveRule ℝ) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
    ∀ Lbar : Sit ι St → ℝ,
      (∀ s, Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s = Lbar s) ∧
      ∀ s, ¬ Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s =
        R (M.P H ι St Hy Vbar s) (Hy.nextData (M.L H ι St Hy Vbar Lbar) s)

/-- **A power metric in the frame meets the axiom with the given name** (for review).

* `A`, `Ar`: the actions (implicit)
* `M`: the metric
* `Φ`: the function that gives its `P`
* `R`: the rule that gives its `L`
* `p₀`: the yardstick, the weight of volume 1
* the last argument: the name

The result is a proposition. -/
def MetricClause.Holds (M : HierMetric A Ar) (Φ : Multiset (ℝ × ℝ) → ℝ) (R : MoveRule ℝ) (p₀ : ℝ) :
    MetricClause → Prop
  | .count a => ∀ (H : Type) [Fintype H] [Nonempty H], a.Holds (M.V H) p₀ MetricClass
  | .across => AxiomSameAcross M p₀
  | .samePower => AxiomSamePower M
  | .bits => AxiomBits M p₀
  | .noPower => AxiomNoPower M p₀
  | .together b => b.Holds Φ
  | .long c => c.Holds R

/-- **The list of axioms is the frame together with the 31 clauses.**

* `A`, `Ar`: the actions (implicit)
* `M`: the metric
* `p₀`: the yardstick

The result is the equivalence. -/
theorem metricAxioms_iff_clauses (M : HierMetric A Ar) (p₀ : ℝ) :
    MetricAxioms M p₀ ↔ ∃ Φ R, M.HasProfile Φ ∧ M.HasRule R ∧
      ∀ c : MetricClause, c.Holds M Φ R p₀ := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, Φ, hΦ, hP⟩, R, hR, hL⟩
    refine ⟨Φ, R, hP, hL, fun c => ?_⟩
    cases c with
    | count a => exact fun H _ _ => countAxioms_iff_holds.1 (h1 H) a
    | across => exact h2
    | samePower => exact h3
    | bits => exact h4
    | noPower => exact h5
    | together b => exact (aggAxioms_iff_clauses Φ).1 hΦ b
    | long c => exact (lowAxioms_iff_clauses R).1 hR c
  · rintro ⟨Φ, R, hP, hL, h⟩
    exact ⟨⟨fun H _ _ => countAxioms_iff_holds.2 fun a => h (.count a) H, h .across,
      h .samePower, h .bits, h .noPower, Φ, (aggAxioms_iff_clauses Φ).2 fun b => h (.together b),
      hP⟩, R, (lowAxioms_iff_clauses R).2 fun c => h (.long c), hL⟩

/-! ### Metrics in the frame -/

/-- **The power metric with given parts** (for review): the counts, the powers of the players, the
function of the profile and the rule for one move.

* `A`, `Ar`: the actions (implicit)
* `V`: the count, for each type of players
* `J`: the power of one player, for each type of players
* `Φ`: the function that gives the power of all players
* `R`: the rule that gives long-term power

The result is the metric. -/
noncomputable def metricOf (V J : (H : Type) → [Fintype H] → HierCount ℝ ℝ H A Ar)
    (Φ : Multiset (ℝ × ℝ) → ℝ) (R : MoveRule ℝ) : HierMetric A Ar where
  V H _ := V H
  I H _ := J H
  P H _ ι St Hy Vbar s := Φ (Hy.profileAt (J H ι St Hy Vbar) s)
  L H _ ι St Hy Vbar Lbar :=
    ruleLong R ι St Hy (fun s => Φ (Hy.profileAt (J H ι St Hy Vbar) s)) Lbar

section MetricOf

variable (V J : (H : Type) → [Fintype H] → HierCount ℝ ℝ H A Ar) (Φ : Multiset (ℝ × ℝ) → ℝ)
  (R : MoveRule ℝ)

/-- the metric with given parts has the function of the profile.

* `A`, `Ar`: the actions (implicit)
* `V`, `J`, `Φ`, `R`: the parts

The result is `HasProfile`. -/
theorem metricOf_hasProfile : (metricOf V J Φ R).HasProfile Φ :=
  fun _ _ _ _ _ _ _ _ _ => rfl

/-- the metric with given parts has the rule for one move.

* `A`, `Ar`: the actions (implicit)
* `V`, `J`, `Φ`, `R`: the parts

The result is `HasRule`. -/
theorem metricOf_hasRule : (metricOf V J Φ R).HasRule R := fun H _ _ ι St Hy Vbar hC Lbar =>
  have h : HasRule (ruleLong R : HierLong ℝ H A Ar) R := hasRule_ruleLong le_rfl R
  ⟨h.edge ι St Hy hC.timed (fun s => Φ (Hy.profileAt (J H ι St Hy Vbar) s)) Lbar,
    h.step ι St Hy hC.timed (fun s => Φ (Hy.profileAt (J H ι St Hy Vbar) s)) Lbar⟩

end MetricOf

/-! ### Every profile and every move occurs -/

/-- **With the note's power of one player every profile occurs** in the class.

* `A`, `Ar`: the actions
* `[Nonempty Ar]`: the robot has an action
* `par`: the parameters
* `hζ`: `ζ` is positive
* `m`: the profile
* `hm`: it is one: not empty, positive numbers of humans, powers of at least 0

The result is a type of players, a hierarchy of the class with counts at the edge, and a situation
with this profile. -/
theorem exists_profile_class (A Ar : Type) [Nonempty Ar] (par : MetricPar) (hζ : 0 < par.ζ)
    (m : Multiset (ℝ × ℝ)) (hm : WholeAgg.IsProfile m) :
    ∃ (H : Type) (_ : Fintype H) (_ : Nonempty H) (St : Unit → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar Unit St) (Vbar : H → Sit Unit St → ℝ) (s : Sit Unit St),
        MetricClass Unit St Hy Vbar ∧ Hy.profileAt (Hy.metricI par Vbar) s = m := by
  obtain ⟨l, rfl⟩ : ∃ l : List (ℝ × ℝ), (l : Multiset (ℝ × ℝ)) = m := Quot.exists_rep m
  obtain ⟨ar⟩ := ‹Nonempty Ar›
  have hlen : 0 < l.length := by
    refine List.length_pos_iff.2 fun e => hm.ne_zero ?_
    subst e
    rfl
  have hmem : ∀ i : Fin l.length, l.get i ∈ (l : Multiset (ℝ × ℝ)) := fun i =>
    Multiset.mem_coe.2 (List.get_mem l i)
  obtain ⟨lam, hlam⟩ : ∃ lam : Meas ℝ (ℝ × ℝ), lam = Meas.pure (0, 0) := ⟨_, rfl⟩
  have hl : IsMoveLaw lam := by
    rw [hlam]
    exact isMoveLaw_pure le_rfl 0
  have hs : ((0 : ℝ), (0 : ℝ)) ∈ lam.support := by
    rw [hlam, Finsupp.mem_support_iff, Meas.pure, Finsupp.single_eq_same]
    exact one_ne_zero
  have hC : MetricClass Unit _
      (oneMoveHier (fun i => (l.get i).1) ar lam : Hierarchy ℝ ℝ (Fin l.length) A Ar Unit _)
      fun i _ => (2 : ℝ) ^ (par.ζ * (l.get i).2) :=
    oneMove_class (fun i => hm.weight_pos _ (hmem i)) ar hl fun i _ =>
      Real.one_le_rpow one_le_two (mul_nonneg hζ.le (hm.power_nonneg _ (hmem i)))
  refine ⟨Fin l.length, inferInstance, ⟨⟨0, hlen⟩⟩, _, _, _, [⟨(), some ⟨_, hs⟩⟩], hC, ?_⟩
  have e1 : ∀ i : Fin l.length,
      (oneMoveHier (fun i => (l.get i).1) ar lam : Hierarchy ℝ ℝ (Fin l.length) A Ar Unit _).metricI
        par (fun i _ => (2 : ℝ) ^ (par.ζ * (l.get i).2)) i [⟨(), some ⟨_, hs⟩⟩] = (l.get i).2 := by
    intro i
    rw [Hierarchy.metricI, Hierarchy.metricV, Hierarchy.count_edge _ _ _ _ _ _ rfl rfl, levelI,
      Real.logb_rpow two_pos (by norm_num)]
    field_simp
  rw [Hierarchy.profileAt, Multiset.map_congr rfl fun i _ => by rw [e1 i]]
  show Finset.univ.val.map (fun i => ((l.get i).1, (l.get i).2)) = _
  have e2 : (Finset.univ : Finset (Fin l.length)).val = (List.finRange l.length : Multiset _) := rfl
  rw [e2, Multiset.map_coe]
  congr 1
  exact List.map_get_finRange l

/-- **With the note's power of all players every pair of a present power and a law of a move
occurs** in the class.

* `A`, `Ar`: the actions
* `[Nonempty Ar]`: the robot has an action
* `m`: the parameters
* `hp`, `hξ`: the yardstick and `ξ` are positive
* `p`: the present power
* `lam`: the law of the wait and the later value
* `hlam`: it is the law of a move

The result is a hierarchy of the class for one player, with values at the edge, and a situation away
from the edge whose present power is `p` and whose next step has the law `lam`, for every function
with these values at the edge. -/
theorem exists_move_class (A Ar : Type) [Nonempty Ar] (m : MetricPar) (hp : 0 < m.p₀)
    (hξ : 0 < m.ξ) (p : ℝ) (lam : Meas ℝ (ℝ × ℝ)) (hlam : IsMoveLaw lam) :
    ∃ (St : Unit → Type) (Hy : Hierarchy ℝ ℝ Unit A Ar Unit St) (Vbar : Unit → Sit Unit St → ℝ)
      (s : Sit Unit St) (Lbar : Sit Unit St → ℝ), MetricClass Unit St Hy Vbar ∧ ¬ Hy.IsEdge s ∧
        Hy.metricP m Vbar s = p ∧
          ∀ v : Sit Unit St → ℝ, (∀ s', Hy.IsEdge s' → v s' = Lbar s') → Hy.nextData v s = lam := by
  obtain ⟨ar⟩ := ‹Nonempty Ar›
  have hw : (0 : ℝ) < 2 ^ (-(m.ξ * p)) := Real.rpow_pos_of_pos two_pos _
  have hV : ∀ (h : Unit) (s : Sit Unit fun _ => Option lam.support), (1 : ℝ) ≤ (fun _ _ => 1) h s :=
    fun _ _ => le_rfl
  refine ⟨_, oneMoveHier (fun _ => (2 : ℝ) ^ (-(m.ξ * p))) ar lam, fun _ _ => 1, oneMoveStart lam,
    oneMoveEdge lam, oneMove_class (fun _ => hw) ar hlam hV,
    fun he => Bool.false_ne_true he.2, ?_, oneMove_data _ ar lam⟩
  rw [oneMove_metricP m hp hw ar hlam hV, Real.logb_rpow two_pos (by norm_num)]
  field_simp

end WholeMetric

end SafeAgents

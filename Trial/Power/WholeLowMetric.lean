import Trial.Power.CompoundMetric
import Trial.Power.WholeLowReal

/-!
# Trial: the axioms on long-term power characterise the note's level L

For the long-term powers on hierarchies of `WholeLowHier.lean` and the axioms (L1) to (L6) of
`WholeLowRule.lean`.

* **The axioms on a long-term power** (`LongAxioms`): it is local, (L0), and its rule for one move
  meets (L1) to (L6). By `longAxioms_iff_all` this is a property of the long-term power alone: all
  its rules meet the axioms.
* **`longAxioms_iff`**: a long-term power meets the axioms if and only if, on every hierarchy, for
  every present power and every continuation value, it is `L = −(1/η) log₂ V`, where `V` solves
  the linear system of the note, `V(s) = E[(1 − a(D)) 2^(−η P(s)) + a(D) V(s′)]`
  (`Hierarchy.lowCount`), for one exponent `η > 0` and one discount `a`.
* **`longAxioms_iff_real`**: for real waits `a(d) = e^(−ω d)` with `ω > 0`.
* **`LongAxioms.eq_metricL`**: with the present power `P` of the note, such a long-term power is the
  note's `metricL` minus the constant `(1/η) log₂ ω_r`. The constant comes from the factor
  `1/ω_r` in the note's weight of a stay, `(1 − e^(−ω_r d))/ω_r`; `WholeLowUnit.lean` states the
  axioms that the note's `metricL` meets without a constant.

What the theorem does not say: which `η` and which `ω`. They are free parameters.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {D H A Ar ι : Type} {St : ι → Type}

namespace Hierarchy

/-- **The equation of the powerlessness count as one equation**: off the edge the count is the
expectation, over the wait `d` and the next situation `s′`, of the weight of the stay times the
present powerlessness plus the discounted count at `s′`. Hand-overs are included: they are steps
whose wait is 0.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Zero D]`: the wait 0 of a hand-over
* `Hy`: the hierarchy
* `hh`, `hf`: the rank laws
* `low`: the powerlessness of each situation
* `tw`: the weight of a stay of a given duration (implicit)
* `h0`: a stay of duration 0 has the weight 0
* `discR`: the discount of a duration (implicit)
* `h1`: the duration 0 has the discount 1
* `VLbar`: the continuation powerlessness
* `s`: the situation (implicit)
* `hs`: it is not at the edge

The result is that equation. -/
theorem lowCount_next [Zero D] (Hy : Hierarchy ℝ D H A Ar ι St) (hh : Hy.HandLaw)
    (hf : Hy.FlowLaw) (low : Sit ι St → ℝ) {tw : D → ℝ} (h0 : tw 0 = 0) {discR : D → ℝ}
    (h1 : discR 0 = 1) (VLbar : Sit ι St → ℝ) {s : Sit ι St} (hs : ¬ Hy.IsEdge s) :
    Hy.lowCount low tw discR VLbar s = Meas.expect (Hy.nextLaw s) fun m =>
      low s * tw m.1 + discR m.1 * Hy.lowCount low tw discR VLbar m.2 := by
  rcases hand_or_move hs with ⟨μ, hμ⟩ | ⟨ix, up, rfl, hn, ht⟩
  · rw [Hy.lowCount_hand hh hf low tw discR VLbar hμ, Hy.nextLaw_hand hμ, Meas.expect_map]
    exact Meas.expect_congr fun s' _ => by simp only [h0, h1, mul_zero, zero_add, one_mul]
  · rw [Hy.lowCount_move hh hf low tw discR VLbar hn ht, Hy.nextLaw_move hn, Meas.expect_map]

/-- **A common factor on the weights of the stays and on the continuation powerlessness** is a
factor of the count.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `Hy`: the hierarchy (implicit)
* `hT`: it is timed
* `hD`: the wait 0 is not negative
* `low`: the powerlessness of each situation
* `tw`: the weight of a stay of a given duration (implicit)
* `h0`: a stay of duration 0 has the weight 0
* `discR`: the discount of a duration (implicit)
* `h1`: the duration 0 has the discount 1
* `VLbar`: the continuation powerlessness
* `c`: the factor
* `s`: the situation

The result is that equation. -/
theorem Timed.lowCount_mul [Zero D] [LE D] {Hy : Hierarchy ℝ D H A Ar ι St} (hT : Hy.Timed)
    (hD : (0 : D) ≤ 0) (low : Sit ι St → ℝ) {tw : D → ℝ} (h0 : tw 0 = 0) {discR : D → ℝ}
    (h1 : discR 0 = 1) (VLbar : Sit ι St → ℝ) (c : ℝ) (s : Sit ι St) :
    Hy.lowCount low (fun d => c * tw d) discR (fun s => c * VLbar s) s =
      c * Hy.lowCount low tw discR VLbar s := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : Hy.IsEdge s
    · rw [Hy.lowCount_edge _ _ _ _ hs.1 hs.2, Hy.lowCount_edge _ _ _ _ hs.1 hs.2]
    · have h0' : (fun d => c * tw d) (0 : D) = 0 := by simp only [h0, mul_zero]
      rw [Hy.lowCount_next hT.lawful.hand hT.flow low h0' h1 _ hs,
        Hy.lowCount_next hT.lawful.hand hT.flow low h0 h1 _ hs, ← smul_eq_mul,
        ← Meas.expect_smul_fun]
      refine Meas.expect_congr fun m hm => ?_
      rw [ih _ (hn ▸ ((hT.nextLaw_spec hD hs).2 m hm).2) m.2 rfl, smul_eq_mul]
      ring

end Hierarchy

namespace WholeLow

/-- **The axioms on a long-term power on hierarchies**: it is local, (L0), that is, it has a rule
for one move; and this rule meets (L1) to (L6). (The rule is unique on the laws of moves, and each
of them occurs: `HasRule.rule_unique`, `HasRule.exists_eq`.)

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[AddCommMonoid D]`, `[PartialOrder D]`: the durations, with sums and an order
* `L`: the long-term power

The result is a proposition. -/
def LongAxioms [AddCommMonoid D] [PartialOrder D] (L : HierLong D H A Ar) : Prop :=
  ∃ R : MoveRule D, HasRule L R ∧ LowAxioms R

section General

variable [AddCommMonoid D] [PartialOrder D]

/-- the axioms read a rule on the laws of moves only.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `R`, `R'`: two rules (implicit)
* `h`: `R` meets the axioms
* `e`: the rules agree on the laws of moves

The result is `LowAxioms R'`. -/
theorem LowAxioms.congr [IsOrderedAddMonoid D] {R R' : MoveRule D} (h : LowAxioms R)
    (e : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → R p lam = R' p lam) :
    LowAxioms R' := by
  obtain ⟨η, a, hη, ha, hR⟩ := lowRule_of_axioms h
  obtain ⟨d, hd, _⟩ := h.noComp
  exact lowRule_axioms ⟨d, hd⟩ hη ha fun p lam hlam => (e p lam hlam).symm.trans (hR p lam hlam)

/-- **The axioms are a property of the long-term power, not of the rule picked for it**: they hold
if and only if there is a rule and every rule meets them.

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `[Nonempty Ar]`: the robot has an action
* `L`: the long-term power

The result is the equivalence. -/
theorem longAxioms_iff_all [IsOrderedAddMonoid D] [Nonempty Ar] (L : HierLong D H A Ar) :
    LongAxioms L ↔ (∃ R, HasRule L R) ∧ ∀ R, HasRule L R → LowAxioms R :=
  ⟨fun ⟨R, hR, h⟩ => ⟨⟨R, hR⟩, fun _ hR' => h.congr fun p lam hlam =>
    hR.rule_unique hR' p lam hlam⟩, fun ⟨⟨R, hR⟩, h⟩ => ⟨R, hR, h R hR⟩⟩

/-- **The powerlessness of a long-term power with a rule of the note is the powerlessness count of
the note**, the solution of its linear system.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `L`: the long-term power (implicit)
* `η`: the exponent (implicit)
* `hη`: it is not 0
* `a`: the discount (implicit)
* `ha`: it is one
* `hL`: `L` has the rule `lowRule η a`
* `Hy`: the hierarchy (implicit)
* `hT`: it is timed
* `pow`: the present power
* `Lbar`: the continuation value
* `s`: the situation

The result is `2^(−η L(s)) = V(s)`, with `V` the count for `2^(−η P)`, `1 − a`, `a` and
`2^(−η L̄)`. -/
theorem HasRule.lowOf_eq {L : HierLong D H A Ar} {η : ℝ} (hη : η ≠ 0) {a : D → ℝ}
    (ha : IsDisc a) (hL : HasRule L (lowRule η a)) {Hy : Hierarchy ℝ D H A Ar ι St}
    (hT : Hy.Timed) (pow Lbar : Sit ι St → ℝ) (s : Sit ι St) :
    lowOf η (L ι St Hy pow Lbar s) = Hy.lowCount (fun s => lowOf η (pow s)) (fun d => 1 - a d) a
      (fun s => lowOf η (Lbar s)) s := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : Hy.IsEdge s
    · rw [Hy.lowCount_edge _ _ _ _ hs.1 hs.2, hL.edge ι St Hy hT pow Lbar s hs]
    · rw [hL.step ι St Hy hT pow Lbar s hs, lowRule,
        lowOf_levelL hη (lowMean_pos ha η _ (hT.isMoveLaw_nextData le_rfl _ hs)),
        Hy.lowCount_next hT.lawful.hand hT.flow _ (by rw [ha.zero, sub_self]) ha.zero _ hs,
        lowMean, Hierarchy.nextData, Meas.expect_map]
      refine Meas.expect_congr fun m hm => ?_
      rw [← ih _ (hn ▸ ((hT.nextLaw_spec le_rfl hs).2 m hm).2) m.2 rfl]
      ring

/-- **The axioms characterise the note's level L, any durations**: a long-term power meets the
axioms if and only if there are an exponent `η > 0` and a discount `a` such that on every timed
hierarchy, for every present power and every continuation value,
`L = −(1/η) log₂ V` with `V(s) = E[(1 − a(D)) 2^(−η P(s)) + a(D) V(s′)]`.

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `hD`: some duration is positive
* `L`: the long-term power

The result is the equivalence. -/
theorem longAxioms_iff [IsOrderedAddMonoid D] (hD : ∃ d : D, 0 < d) (L : HierLong D H A Ar) :
    LongAxioms L ↔ ∃ (η : ℝ) (a : D → ℝ), 0 < η ∧ IsDisc a ∧
      ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ D H A Ar ι St), Hy.Timed →
        ∀ (pow Lbar : Sit ι St → ℝ) (s : Sit ι St), L ι St Hy pow Lbar s =
          levelL η (Hy.lowCount (fun s => lowOf η (pow s)) (fun d => 1 - a d) a
            (fun s => lowOf η (Lbar s)) s) := by
  constructor
  · rintro ⟨R, hR, h⟩
    obtain ⟨η, a, hη, ha, e⟩ := lowRule_of_axioms h
    refine ⟨η, a, hη, ha, fun ι St Hy hT pow Lbar s => ?_⟩
    rw [← (hR.congr le_rfl e).lowOf_eq hη.ne' ha hT pow Lbar s, levelL_lowOf hη.ne']
  · rintro ⟨η, a, hη, ha, h⟩
    have hr : HasRule (ruleLong (lowRule η a) : HierLong D H A Ar) (lowRule η a) :=
      hasRule_ruleLong le_rfl _
    have e : ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ D H A Ar ι St), Hy.Timed →
        ∀ pow Lbar : Sit ι St → ℝ, L ι St Hy pow Lbar =
          (ruleLong (lowRule η a) : HierLong D H A Ar) ι St Hy pow Lbar :=
      fun ι St Hy hT pow Lbar => funext fun s => by
        rw [h ι St Hy hT pow Lbar s, ← hr.lowOf_eq hη.ne' ha hT pow Lbar s, levelL_lowOf hη.ne']
    exact ⟨lowRule η a, ⟨fun ι St Hy hT pow Lbar s hs => by
        rw [e ι St Hy hT pow Lbar, hr.edge ι St Hy hT pow Lbar s hs],
      fun ι St Hy hT pow Lbar s hs => by
        rw [e ι St Hy hT pow Lbar, hr.step ι St Hy hT pow Lbar s hs]⟩,
      lowRule_axioms hD hη ha fun _ _ _ => rfl⟩

end General

/-! ### Real waits, and the note's `metricL` -/

/-- **The axioms characterise the note's level L, real waits**: a long-term power meets the axioms
if and only if there are an exponent `η > 0` and a rate `ω > 0` such that on every timed hierarchy,
for every present power and every continuation value, `L = −(1/η) log₂ V` with
`V(s) = E[(1 − e^(−ω D)) 2^(−η P(s)) + e^(−ω D) V(s′)]`.

* `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `L`: the long-term power

The result is the equivalence. -/
theorem longAxioms_iff_real (L : HierLong ℝ H A Ar) :
    LongAxioms L ↔ ∃ η ω : ℝ, 0 < η ∧ 0 < ω ∧
      ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St), Hy.Timed →
        ∀ (pow Lbar : Sit ι St → ℝ) (s : Sit ι St), L ι St Hy pow Lbar s =
          levelL η (Hy.lowCount (fun s => lowOf η (pow s)) (fun d => 1 - expFactor ω d)
            (expFactor ω) (fun s => lowOf η (Lbar s)) s) := by
  constructor
  · rintro ⟨R, hR, h⟩
    obtain ⟨η, ω, hη, hω, e⟩ := (lowAxioms_iff_real R).1 h
    refine ⟨η, ω, hη, hω, fun ι St Hy hT pow Lbar s => ?_⟩
    have e1 := (hR.congr le_rfl e).lowOf_eq hη.ne' (isDisc_exp hω) hT pow Lbar s
    rw [← levelL_lowOf hη.ne' (L ι St Hy pow Lbar s), e1]
    rfl
  · rintro ⟨η, ω, hη, hω, h⟩
    exact (longAxioms_iff ⟨1, one_pos⟩ L).2 ⟨η, expFactor ω, hη, isDisc_exp hω, h⟩

/-- **With the note's present power, a long-term power that meets the axioms is the note's `metricL`
up to a constant.** For the exponent `η` and the rate `ω` of the axioms, and all parameters of
the note with `η` and `ω_r = ω`: if the present power is the note's level P and the continuation
values are those of the note minus the constant, then `L = metricL − (1/η) log₂ ω_r`.

* `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `L`: the long-term power (implicit)
* `h`: it meets the axioms

The result is `η > 0`, `ω > 0` and that equation on every timed hierarchy, for all data `V̄` of the
count and all positive continuation powerlessness `V̄_L`. -/
theorem LongAxioms.eq_metricL {L : HierLong ℝ H A Ar} (h : LongAxioms L) :
    ∃ η ω : ℝ, 0 < η ∧ 0 < ω ∧
      ∀ [Fintype H] (m : MetricPar), m.η = η → m.ωr = ω →
        ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St), Hy.Timed →
          ∀ (Vbar : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ), (∀ s, 0 < VLbar s) →
            ∀ s : Sit ι St, L ι St Hy (Hy.metricP m Vbar)
              (fun s => levelL η (VLbar s) - 1 / η * Real.logb 2 ω) s =
                Hy.metricL m Vbar VLbar s - 1 / η * Real.logb 2 ω := by
  obtain ⟨R, hR, h⟩ := h
  obtain ⟨η, ω, hη, hω, e⟩ := (lowAxioms_iff_real R).1 h
  refine ⟨η, ω, hη, hω, fun {_} m hm hmω ι St Hy hT Vbar VLbar hpos s => ?_⟩
  subst hm hmω
  have hlev : ∀ {y : ℝ}, 0 < y → levelL m.η (m.ωr * y) =
      levelL m.η y - 1 / m.η * Real.logb 2 m.ωr := fun {y} hy => by
    rw [levelL, levelL, Real.logb_mul hω.ne' hy.ne']
    ring
  have hrule := hR.congr le_rfl e
  have e1 := hrule.lowOf_eq hη.ne' (isDisc_exp hω) hT (Hy.metricP m Vbar)
    (fun s => levelL m.η (VLbar s) - 1 / m.η * Real.logb 2 m.ωr) s
  have hedge : (fun s => lowOf m.η (levelL m.η (VLbar s) - 1 / m.η * Real.logb 2 m.ωr)) =
      fun s => m.ωr * VLbar s := funext fun s => by
    rw [← hlev (hpos s), lowOf_levelL hη.ne' (mul_pos hω (hpos s))]
  have htw : (fun d : ℝ => 1 - Real.exp (-(m.ωr * d))) = fun d => m.ωr * stayExp m.ωr d :=
    funext fun d => by rw [stayExp, expFactor, mul_div_cancel₀ _ hω.ne']
  have h0 : stayExp m.ωr 0 = 0 := by simp [stayExp, expFactor]
  have h1 : expFactor m.ωr 0 = 1 := by simp [expFactor]
  rw [hedge, htw] at e1
  have e2 := (hT.lowCount_mul le_rfl (fun s => lowOf m.η (Hy.metricP m Vbar s)) h0 h1 VLbar m.ωr s)
  have e3 : lowOf m.η (L ι St Hy (Hy.metricP m Vbar)
      (fun s => levelL m.η (VLbar s) - 1 / m.η * Real.logb 2 m.ωr) s) =
        m.ωr * Hy.metricVL m Vbar VLbar s := e1.trans e2
  have hV : 0 < Hy.metricVL m Vbar VLbar s := by
    have := lowOf_pos m.η (L ι St Hy (Hy.metricP m Vbar)
      (fun s => levelL m.η (VLbar s) - 1 / m.η * Real.logb 2 m.ωr) s)
    rw [e3] at this
    exact (mul_pos_iff_of_pos_left hω).1 this
  rw [Hierarchy.metricL, ← hlev hV, ← e3, levelL_lowOf hη.ne']

end WholeLow

end SafeAgents

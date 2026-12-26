import Trial.Power.WholeLowMetric

/-!
# Trial: the axioms that the note's `metricL` meets without a constant

The steady state axiom (L5) of `WholeLowRule.lean` fixes the unit of long-term power: a present
power that never changes is its own long-term power. The note's level L has another unit. Its
weight of a stay is `(1 − e^(−ω d))/ω`, so a present power `p` that never changes has the long-term
power `p + (1/η) log₂ ω`.

* `AxiomSteadyUnit`, (L5′): a present power `p` that never changes has the long-term power `p + c`,
  with one constant `c`.
* **`lowAxiomsUnit_iff`** (one move) and **`longAxiomsUnit_iff_real`** (hierarchies): (L0) to
  (L4), (L5′) and (L6) hold exactly for the form of `WholeLowMetric.lean` with a free factor `κ > 0`
  on the present powerlessness, `V(s) = E[κ (1 − e^(−ω D)) 2^(−η P(s)) + e^(−ω D) V(s′)]`.
* **`noteLong_axioms`**, `metricL_eq_noteLong`: the note's `metricL` is the case `κ = 1/ω`, so it
  meets these axioms, for all `η > 0` and `ω > 0`.
* `noteLong_longAxioms_iff`: it meets (L5) itself exactly for `ω = 1`.

The factor `κ` is a unit: it adds `−(1/η) log₂ κ` to every present power, and none of the axioms
fixes it but (L5), which gives `κ = 1`.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {D H A Ar ι : Type} {St : ι → Type}

namespace WholeLow

section General

variable [AddCommMonoid D] [PartialOrder D]

/-- **(L5′), steady state up to a constant**: there is a number `c` such that a present power `p`
followed, after any wait, by the long-term power `p + c` has the long-term power `p + c`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule

The result is a proposition. -/
def AxiomSteadyUnit (R : MoveRule D) : Prop :=
  ∃ c : ℝ, ∀ (p : ℝ) (d : D), 0 ≤ d → valueSure R p d (p + c) = p + c

/-- **The axioms with a free unit**: (L1) to (L4) and (L6) as in `LowAxioms`, and (L5′) for (L5).

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule

The result is a proposition, the conjunction of the fields. -/
structure LowAxiomsUnit (R : MoveRule D) : Prop where
  /-- (L1) without a wait the present power plays no role -/
  noTime : AxiomNoTime R
  /-- (L2) the value does not depend on how a process is cut into moves -/
  cut : AxiomCut R
  /-- (L3) a common shift of the present power and of all later values shifts the value -/
  shift : AxiomShift R
  /-- (L4) strictly increasing in each later value -/
  monoLater : AxiomMonoLater R
  /-- (L4) strictly increasing in the present power, for a positive wait -/
  monoPower : AxiomMonoPower R
  /-- (L5′) a power that never changes is its own long-term power up to a constant -/
  steady : AxiomSteadyUnit R
  /-- (L6) no present power makes up for everything that comes later -/
  noComp : AxiomNoComp R

/-- **The rule of the note with a factor `κ` on the present powerlessness**:
`−(1/η) log₂ E[κ (1 − a(D)) 2^(−η p) + a(D) 2^(−η x)]`.

* `D`: the durations (implicit)
* `η`: the exponent
* `κ`: the factor, `1/ω_r` in the note
* `a`: the discount

The result is a rule for one move. -/
noncomputable def lowRuleUnit (η κ : ℝ) (a : D → ℝ) : MoveRule D := fun p lam =>
  levelL η (Meas.expect lam fun m => κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2)

omit [AddCommMonoid D] [PartialOrder D] in
/-- the factor `κ` is a shift of the present power, by the level L of `κ`.

* `D`: the durations
* `η`: the exponent (implicit)
* `hη`: it is not 0
* `κ`: the factor (implicit)
* `hκ`: it is positive
* `a`: the discount
* `p`: the present power
* `lam`: the law

The result is `lowRuleUnit η κ a p lam = lowRule η a (p + levelL η κ) lam`. -/
theorem lowRuleUnit_eq {η : ℝ} (hη : η ≠ 0) {κ : ℝ} (hκ : 0 < κ) (a : D → ℝ) (p : ℝ)
    (lam : Meas ℝ (D × ℝ)) :
    lowRuleUnit η κ a p lam = lowRule η a (p + levelL η κ) lam := by
  rw [lowRuleUnit, lowRule, lowMean]
  refine congrArg (levelL η) (Meas.expect_congr fun m _ => ?_)
  rw [lowOf_add, lowOf_levelL hη hκ]
  ring

/-- **The free unit is a shift of the present power**: a rule meets the axioms with a free unit if
and only if the rule that reads the present power minus some constant meets (L1) to (L6).

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule

The result is the equivalence. -/
theorem lowAxiomsUnit_iff_shift (R : MoveRule D) :
    LowAxiomsUnit R ↔ ∃ c : ℝ, LowAxioms fun p lam => R (p - c) lam := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h4', ⟨c, h5⟩, d, hd, x, B, h6⟩
    refine ⟨c, fun p p' μ hμ => h1 _ _ μ hμ, fun p M hM h => h2 _ M hM h, fun p t lam hlam => ?_,
      fun p => h4 _, fun p p' d x hp hd => h4' _ _ d x (by linarith) hd, fun p d hd => ?_,
      d, hd, x, B, fun p => h6 _⟩
    · show R (p + t - c) _ = _
      rw [show p + t - c = p - c + t by ring]
      exact h3 (p - c) t lam hlam
    · have e := h5 (p - c) d hd
      rwa [sub_add_cancel] at e
  · rintro ⟨c, h1, h2, h3, h4, h4', h5, d, hd, x, B, h6⟩
    have hc : ∀ p, p = p + c - c := fun p => (add_sub_cancel_right p c).symm
    refine ⟨fun p p' μ hμ => ?_, fun p M hM h => ?_, fun p t lam hlam => ?_, fun p => ?_,
      fun p p' d x hp hd => ?_, ⟨c, fun p d hd => ?_⟩, d, hd, x, B, fun p => ?_⟩
    · have e := h1 (p + c) (p' + c) μ hμ
      simp only [valueChance, add_sub_cancel_right] at e
      exact e
    · have e := h2 (p + c) M hM h
      simp only [add_sub_cancel_right] at e
      exact e
    · have e := h3 (p + c) t lam hlam
      simp only [add_sub_cancel_right, show p + c + t - c = p + t by ring] at e
      exact e
    · have e := h4 (p + c)
      simp only [add_sub_cancel_right] at e
      exact e
    · have e := h4' (p + c) (p' + c) d x (by linarith) hd
      simp only [valueSure, add_sub_cancel_right] at e
      exact e
    · have e := h5 (p + c) d hd
      simp only [valueSure, add_sub_cancel_right] at e
      exact e
    · have e := h6 (p + c)
      simp only [valueSure, add_sub_cancel_right] at e
      exact e

/-- **The characterisation with a free unit, for one move**: a rule meets (L1) to (L4), (L5′) and
(L6) if and only if, on every law of a move, it is
`L = −(1/η) log₂ E[κ (1 − a(D)) 2^(−η P) + a(D) 2^(−η L′)]` for some exponent `η > 0`, some factor
`κ > 0` and some discount `a`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `hD`: some duration is positive
* `R`: the rule

The result is the equivalence. -/
theorem lowAxiomsUnit_iff [IsOrderedAddMonoid D] (hD : ∃ d : D, 0 < d) (R : MoveRule D) :
    LowAxiomsUnit R ↔ ∃ (η κ : ℝ) (a : D → ℝ), 0 < η ∧ 0 < κ ∧ IsDisc a ∧
      ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → R p lam = lowRuleUnit η κ a p lam := by
  rw [lowAxiomsUnit_iff_shift]
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨η, a, hη, ha, e⟩ := lowRule_of_axioms h
    refine ⟨η, lowOf η c, a, hη, lowOf_pos η c, ha, fun p lam hlam => ?_⟩
    have e1 := e (p + c) lam hlam
    simp only [add_sub_cancel_right] at e1
    rw [lowRuleUnit_eq hη.ne' (lowOf_pos η c), levelL_lowOf hη.ne', e1]
  · rintro ⟨η, κ, a, hη, hκ, ha, e⟩
    refine ⟨levelL η κ, lowRule_axioms hD hη ha fun p lam hlam => ?_⟩
    show R (p - levelL η κ) lam = _
    rw [e _ lam hlam, lowRuleUnit_eq hη.ne' hκ, sub_add_cancel]

/-- **The axioms with a free unit on a long-term power on hierarchies**: it is local, (L0), and its
rule for one move meets (L1) to (L4), (L5′) and (L6).

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[AddCommMonoid D]`, `[PartialOrder D]`: the durations, with sums and an order
* `L`: the long-term power

The result is a proposition. -/
def LongAxiomsUnit (L : HierLong D H A Ar) : Prop :=
  ∃ R : MoveRule D, HasRule L R ∧ LowAxiomsUnit R

/-- the long-term power that reads the present power minus a constant has the rule that does.

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `L`: the long-term power (implicit)
* `R`: the rule (implicit)
* `h`: `L` has the rule `R`
* `c`: the constant

The result is `HasRule` of the two shifted functions. -/
theorem HasRule.sub_const {L : HierLong D H A Ar} {R : MoveRule D} (h : HasRule L R) (c : ℝ) :
    HasRule (fun ι St Hy pow Lbar => L ι St Hy (fun s => pow s - c) Lbar)
      fun p lam => R (p - c) lam :=
  ⟨fun ι St Hy hT _ Lbar s hs => h.edge ι St Hy hT _ Lbar s hs,
    fun ι St Hy hT _ Lbar s hs => h.step ι St Hy hT _ Lbar s hs⟩

/-- **The free unit on hierarchies**: a long-term power meets the axioms with a free unit if and
only if, read at the present power minus some constant, it meets the axioms of
`WholeLowMetric.lean`.

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `L`: the long-term power

The result is the equivalence. -/
theorem longAxiomsUnit_iff_shift (L : HierLong D H A Ar) : LongAxiomsUnit L ↔
    ∃ c : ℝ, LongAxioms (D := D) fun ι St Hy pow Lbar => L ι St Hy (fun s => pow s - c) Lbar := by
  constructor
  · rintro ⟨R, hR, h⟩
    obtain ⟨c, hc⟩ := (lowAxiomsUnit_iff_shift R).1 h
    exact ⟨c, _, hR.sub_const c, hc⟩
  · rintro ⟨c, R, hR, h⟩
    have h1 := hR.sub_const (-c)
    simp only [sub_neg_eq_add, add_sub_cancel_right] at h1
    refine ⟨_, h1, (lowAxiomsUnit_iff_shift _).2 ⟨c, ?_⟩⟩
    simp only [sub_add_cancel]
    exact h

end General

/-! ### Real waits, and the note's `metricL` -/

/-- **The note's level L as a long-term power**: for every present power and every continuation
value `L̄`, the level `−(1/η) log₂` of the powerlessness count with the weight `(1 − e^(−ω d))/ω`
of a stay, the discount `e^(−ω d)` and the continuation powerlessness `2^(−η L̄)`.

* `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `η`: the exponent
* `ω`: the robot's discount rate

The result is a long-term power on hierarchies with real waits; with the present power `metricP`
it is `metricL` (`metricL_eq_noteLong`). -/
noncomputable def noteLong (η ω : ℝ) : HierLong ℝ H A Ar := fun _ _ Hy pow Lbar s =>
  levelL η (Hy.lowCount (fun s => lowOf η (pow s)) (stayExp ω) (expFactor ω)
    (fun s => lowOf η (Lbar s)) s)

/-- **The note's `metricL` is `noteLong`** at the note's present power and at the level L of its
continuation powerlessness.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy
* `m`: the parameters of the note
* `hη`: the exponent `η` is not 0
* `Vbar`: the continuation count at the edge
* `VLbar`: the continuation powerlessness at the edge (implicit)
* `hV`: it is positive
* `s`: the situation

The result is that equation. -/
theorem metricL_eq_noteLong [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (hη : m.η ≠ 0) (Vbar : H → Sit ι St → ℝ) {VLbar : Sit ι St → ℝ} (hV : ∀ s, 0 < VLbar s)
    (s : Sit ι St) : Hy.metricL m Vbar VLbar s =
      noteLong m.η m.ωr ι St Hy (Hy.metricP m Vbar) (fun s => levelL m.η (VLbar s)) s := by
  have e : (fun s => lowOf m.η (levelL m.η (VLbar s))) = VLbar :=
    funext fun s => lowOf_levelL hη (hV s)
  simp only [noteLong, e]
  rfl

/-- a factor on the present powerlessness of every situation is a factor on the weights of the
stays.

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

The result is that equation between two powerlessness counts. -/
theorem lowCount_low_mul [Zero D] [LE D] {Hy : Hierarchy ℝ D H A Ar ι St} (hT : Hy.Timed)
    (hD : (0 : D) ≤ 0) (low : Sit ι St → ℝ) {tw : D → ℝ} (h0 : tw 0 = 0) {discR : D → ℝ}
    (h1 : discR 0 = 1) (VLbar : Sit ι St → ℝ) (c : ℝ) (s : Sit ι St) :
    Hy.lowCount (fun s => c * low s) tw discR VLbar s =
      Hy.lowCount low (fun d => c * tw d) discR VLbar s := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : Hy.IsEdge s
    · rw [Hy.lowCount_edge _ _ _ _ hs.1 hs.2, Hy.lowCount_edge _ _ _ _ hs.1 hs.2]
    · have h0' : (fun d => c * tw d) (0 : D) = 0 := by simp only [h0, mul_zero]
      rw [Hy.lowCount_next hT.lawful.hand hT.flow _ h0 h1 _ hs,
        Hy.lowCount_next hT.lawful.hand hT.flow _ h0' h1 _ hs]
      refine Meas.expect_congr fun m hm => ?_
      rw [ih _ (hn ▸ ((hT.nextLaw_spec hD hs).2 m hm).2) m.2 rfl]
      ring

/-- **The characterisation with a free unit, on hierarchies with real waits**: a long-term power
meets (L0) to (L4), (L5′) and (L6) if and only if there are an exponent `η > 0`, a rate `ω > 0`
and a factor `κ > 0` such that on every timed hierarchy, for every present power and every
continuation value, `L = −(1/η) log₂ V` with
`V(s) = E[κ (1 − e^(−ω D)) 2^(−η P(s)) + e^(−ω D) V(s′)]`. The note has `κ = 1/ω`.

* `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `L`: the long-term power

The result is the equivalence. -/
theorem longAxiomsUnit_iff_real (L : HierLong ℝ H A Ar) :
    LongAxiomsUnit L ↔ ∃ η ω κ : ℝ, 0 < η ∧ 0 < ω ∧ 0 < κ ∧
      ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St), Hy.Timed →
        ∀ (pow Lbar : Sit ι St → ℝ) (s : Sit ι St), L ι St Hy pow Lbar s =
          levelL η (Hy.lowCount (fun s => lowOf η (pow s)) (fun d => κ * (1 - expFactor ω d))
            (expFactor ω) (fun s => lowOf η (Lbar s)) s) := by
  have h0 : ∀ ω : ℝ, (fun d => 1 - expFactor ω d) 0 = 0 := fun ω => by simp [expFactor]
  have h1 : ∀ ω : ℝ, expFactor ω 0 = 1 := fun ω => by simp [expFactor]
  rw [longAxiomsUnit_iff_shift]
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨η, ω, hη, hω, e⟩ := (longAxioms_iff_real _).1 h
    refine ⟨η, ω, lowOf η c, hη, hω, lowOf_pos η c, fun ι St Hy hT pow Lbar s => ?_⟩
    have e1 := e ι St Hy hT (fun s => pow s + c) Lbar s
    simp only [add_sub_cancel_right] at e1
    rw [e1, ← lowCount_low_mul hT le_rfl _ (h0 ω) (h1 ω)]
    simp only [lowOf_add, mul_comm]
  · rintro ⟨η, ω, κ, hη, hω, hκ, e⟩
    refine ⟨levelL η κ, (longAxioms_iff_real _).2 ⟨η, ω, hη, hω,
      fun ι St Hy hT pow Lbar s => ?_⟩⟩
    have hlow : (fun s => κ * lowOf η (pow s - levelL η κ)) = fun s => lowOf η (pow s) :=
      funext fun s => by
        have e2 := lowOf_add η (pow s - levelL η κ) (levelL η κ)
        rw [sub_add_cancel, lowOf_levelL hη.ne' hκ] at e2
        rw [e2, mul_comm]
    show L ι St Hy (fun s => pow s - levelL η κ) Lbar s = _
    rw [e ι St Hy hT, ← lowCount_low_mul hT le_rfl _ (h0 ω) (h1 ω), hlow]

/-- **The note's level L meets the axioms with a free unit**, for every exponent `η > 0` and every
rate `ω > 0`.

* `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `η`, `ω`: the exponent and the rate (implicit)
* `hη`, `hω`: they are positive

The result is `LongAxiomsUnit (noteLong η ω)`. -/
theorem noteLong_axioms {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω) :
    LongAxiomsUnit (noteLong η ω : HierLong ℝ H A Ar) := by
  refine (longAxiomsUnit_iff_real _).2 ⟨η, ω, 1 / ω, hη, hω, one_div_pos.2 hω,
    fun ι St Hy _ pow Lbar s => ?_⟩
  have e : stayExp ω = fun d => 1 / ω * (1 - expFactor ω d) := funext fun d => by
    rw [stayExp]
    ring
  rw [noteLong, e]

/-! ### Which rate makes the unit of (L5) itself -/

/-- **The unit of the axioms is unique**: if a long-term power meets (L1) to (L6), then no other
shift of the present power gives one that meets them.

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `[Nonempty Ar]`: the robot has an action
* `hD`: some duration is positive
* `L`: the long-term power (implicit)
* `h`: it meets the axioms
* `c`: the shift (implicit)
* `h'`: the long-term power that reads the present power minus `c` meets them too

The result is `c = 0`. -/
theorem LongAxioms.eq_zero_of_shift {D H A Ar : Type} [AddCommMonoid D] [PartialOrder D]
    [IsOrderedAddMonoid D] [Nonempty Ar] (hD : ∃ d : D, 0 < d) {L : HierLong D H A Ar}
    (h : LongAxioms L) {c : ℝ}
    (h' : LongAxioms (D := D) fun ι St Hy pow Lbar => L ι St Hy (fun s => pow s - c) Lbar) :
    c = 0 := by
  obtain ⟨d, hd⟩ := hD
  obtain ⟨R, hR, hax⟩ := h
  have hax' := ((longAxioms_iff_all _).1 h').2 _ (hR.sub_const c)
  -- the same sure move, at the present powers 0 and −c, is worth 0
  have e : valueSure R 0 d 0 = 0 := hax.steady 0 d hd.le
  have e' : valueSure R (0 - c) d 0 = 0 := hax'.steady 0 d hd.le
  rcases lt_trichotomy c 0 with hc | hc | hc
  · exact absurd (e.trans e'.symm) (hax.monoPower 0 (0 - c) d 0 (by linarith) hd).ne
  · exact hc
  · exact absurd (e'.trans e.symm) (hax.monoPower (0 - c) 0 d 0 (by linarith) hd).ne

/-- **The note's level L meets (L5) itself exactly at the rate 1.** At any other rate the factor
`1/ω` on the present powerlessness moves its steady states: it meets the axioms with a free unit
(`noteLong_axioms`), and (L1) to (L6) after a constant is taken off the present power.

* `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[Nonempty Ar]`: the robot has an action
* `η`, `ω`: the exponent and the rate (implicit)
* `hη`, `hω`: they are positive

The result is `LongAxioms (noteLong η ω) ↔ ω = 1`. -/
theorem noteLong_longAxioms_iff [Nonempty Ar] {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω) :
    LongAxioms (noteLong η ω : HierLong ℝ H A Ar) ↔ ω = 1 := by
  have hκ : 0 < 1 / ω := one_div_pos.2 hω
  have key : LongAxioms (D := ℝ) fun ι St Hy pow Lbar =>
      (noteLong η ω : HierLong ℝ H A Ar) ι St Hy (fun s => pow s - levelL η (1 / ω)) Lbar := by
    refine (longAxioms_iff_real _).2 ⟨η, ω, hη, hω, fun ι St Hy hT pow Lbar s => ?_⟩
    have h0 : (fun d => 1 - expFactor ω d) 0 = 0 := by simp [expFactor]
    have h1 : expFactor ω 0 = 1 := by simp [expFactor]
    have e : stayExp ω = fun d => 1 / ω * (1 - expFactor ω d) := funext fun d => by
      rw [stayExp]
      ring
    have hlow : (fun s => 1 / ω * lowOf η (pow s - levelL η (1 / ω))) = fun s => lowOf η (pow s) :=
      funext fun s => by
        have e2 := lowOf_add η (pow s - levelL η (1 / ω)) (levelL η (1 / ω))
        rw [sub_add_cancel, lowOf_levelL hη.ne' hκ] at e2
        rw [e2, mul_comm]
    rw [noteLong, e, ← lowCount_low_mul hT le_rfl _ h0 h1, hlow]
  constructor
  · intro h
    have e := h.eq_zero_of_shift ⟨1, one_pos⟩ key
    have e1 := lowOf_levelL hη.ne' hκ
    rw [e, lowOf_zero] at e1
    rw [eq_div_iff hω.ne', one_mul] at e1
    exact e1
  · rintro rfl
    have e : levelL η (1 / 1) = 0 := by rw [levelL, div_one, Real.logb_one, mul_zero]
    simpa only [e, sub_zero] using key

end WholeLow

end SafeAgents

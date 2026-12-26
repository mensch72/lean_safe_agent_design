import Trial.Power.WholeMetricClauses
import Trial.Power.WholeCountIndep
import Trial.Power.WholeLowIndep

/-!
# Trial: power metrics that break exactly one axiom on the count

First half of the proof that each axiom of the complete list is independent of all the others; the
second half and the theorem are in `Trial/Power/WholeMetricIndep.lean`.

* `OnlyBreaks M Φ R p₀ a`: the metric `M` is in the frame (P0), (L0), meets every axiom of the list
  (`MetricClause`, `Trial/Power/WholeMetricClauses.lean`) but `a`, with (L5) among them, and does
  not meet the list, not even the one with the free unit, (L5′).
* `CountRival`: a count that meets exactly the axioms on the count but one, and in which a waypoint
  behind a gate with the probability `c`, with the count `x` after it, adds `w c^ζ g(x)`. With it
  goes the power `I = (1/ζ) log₂ (g(V)/g(V₀))` of one player, `V₀` the count without a waypoint
  (`famPower`). The three axioms on `I` hold for it, so the metric `rivalMetric` breaks exactly the
  axiom that the count breaks (`CountRival.onlyBreaks`).
* **`exists_countRival`**: there is one for each of the twelve axioms on the count. Ten of them are
  the examples of `countAxioms_independent`. Two are others, since the exponent `ζ` of an example
  must not be 0 and must be the same for all players:

| Axiom left out | Example |
|---|---|
| `sameData` | the weight of an action plays no role: `V = 1 + ∑ v_state^(−1) κ² V(s′)` |
| `likelier` | `ζ = −1`: `V = 1 + ∑ v² κ^(−1) V(s′)`, a smaller chance counts more |

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeLow WholeCount

namespace WholeMetric

variable {A Ar : Type}

/-! ### What is shown -/

/-- **A power metric that breaks exactly one axiom of the list** (for review).

* `A`, `Ar`: the actions (implicit)
* `M`: the metric
* `Φ`: the function that gives its `P`
* `R`: the rule that gives its `L`
* `p₀`: the yardstick, the weight of volume 1
* `a`: the axiom

The result is a proposition, the conjunction of the fields. -/
structure OnlyBreaks (M : HierMetric A Ar) (Φ : Multiset (ℝ × ℝ) → ℝ) (R : MoveRule ℝ) (p₀ : ℝ)
    (a : MetricClause) : Prop where
  /-- (P0) holds -/
  profile : M.HasProfile Φ
  /-- (L0) holds -/
  rule : M.HasRule R
  /-- the other axioms hold -/
  others : ∀ c : MetricClause, c ≠ a → c.Holds M Φ R p₀
  /-- the list does not hold, with whatever function of the profile and rule; not even the one with
  a free unit, (L5′) in place of (L5) -/
  not_list : ¬ MetricAxiomsUnit M p₀

/-- such a metric does not meet the list with (L5) either.

* `A`, `Ar`, `M`, `Φ`, `R`, `p₀`, `a`: as in `OnlyBreaks` (implicit)
* `h`: `M` breaks only `a`

The result is `¬ MetricAxioms M p₀`. -/
theorem OnlyBreaks.not_axioms {M : HierMetric A Ar} {Φ : Multiset (ℝ × ℝ) → ℝ} {R : MoveRule ℝ}
    {p₀ : ℝ} {a : MetricClause} (h : OnlyBreaks M Φ R p₀ a) : ¬ MetricAxioms M p₀ := fun hM =>
  h.not_list ⟨hM.now, let ⟨R', hR, hL⟩ := hM.long
    ⟨R', ⟨hR.noTime, hR.cut, hR.shift, hR.monoLater, hR.monoPower, ⟨0, fun p d hd => by
      rw [add_zero]; exact hR.steady p d hd⟩, hR.noComp⟩, hL⟩⟩

/-- the note's function of the profile, with `ξ = 1`, meets the five axioms on it.

* `b`: the axiom

The result is that it holds. -/
theorem agg_holds (b : AggClause) : b.Holds (WholeAgg.aggOf 1) :=
  (aggAxioms_iff_clauses _).1 ((WholeAgg.aggAxioms_iff _).2 ⟨1, one_pos, fun _ _ => rfl⟩) b

/-- the note's rule for one move, with `η = ω_r = 1`, meets the ten axioms on it.

* `c`: the axiom

The result is that it holds. -/
theorem low_holds (c : LowClause) : c.Holds (lowRule 1 expDisc) :=
  (lowAxioms_iff_clauses _).1
    ((lowAxioms_iff_real _).2 ⟨1, 1, one_pos, one_pos, fun _ _ _ => rfl⟩) c

/-! ### Rival counts, with the power that goes with them -/

/-- **The power of one player that goes with a rival count** (for review):
`(1/ζ) log₂ (g(x)/g(f(1)))` at the count `x`, where `f(1)` is the count without a waypoint.

* `f`, `g`: the scale of the count, and how the count after a waypoint is read
* `ζ`: the exponent of a chance
* `x`: the count

The result is the power in bits. -/
noncomputable def famPower (f g : ℝ → ℝ) (ζ x : ℝ) : ℝ :=
  1 / ζ * (Real.logb 2 (g x) - Real.logb 2 (g (f 1)))

/-- halving a chance costs one bit of that power.

* `f`, `g`, `ζ`: as in `famPower` (implicit)
* `hζ`: `ζ` is not 0
* `c`: a chance (implicit)
* `hc`: it is positive
* `x`, `y`: two counts (implicit)
* `hx`: `0 < g x`
* `h`: `y` counts as much as a chance `c` of `x`

The result is `famPower f g ζ y = famPower f g ζ x + log₂ c`. -/
theorem famPower_gate {f g : ℝ → ℝ} {ζ : ℝ} (hζ : ζ ≠ 0) {c : ℝ} (hc : 0 < c) {x y : ℝ}
    (hx : 0 < g x) (h : g y = c ^ ζ * g x) :
    famPower f g ζ y = famPower f g ζ x + Real.logb 2 c := by
  rw [famPower, famPower, h, Real.logb_mul (Real.rpow_pos_of_pos hc _).ne' hx.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hc]
  field_simp
  ring

/-- the scale of a member of the family takes each value once.

* `f`, `g`, `B`: the member of the family (implicit)
* `hF`: it is a count that is at least 1
* `x`, `y`: two numbers (implicit)
* `hx`, `hy`: they are at least 1
* `e`: they have the same value

The result is `x = y`. -/
theorem famBase_inj {f g : ℝ → ℝ} {B : Meas ℝ ℝ → ℝ} (hF : FamBase f g B) {x y : ℝ} (hx : 1 ≤ x)
    (hy : 1 ≤ y) (e : f x = f y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact absurd e (hF.f_lt _ _ hx h).ne
  · exact h
  · exact absurd e (hF.f_lt _ _ hy h).ne'

/-- **What the examples on the count have in common**: for each type of players a count that meets
exactly the other axioms, and that is one and the same member of the family `famCount` at every
situation that shows data; a chance `c` enters it as the factor `c^ζ`, with `ζ ≠ 0`.

* `A`, `Ar`: the actions (implicit)
* `p₀`: the yardstick
* `a`: the axiom left out
* `V`: the counts
* `f`, `g`, `β`, `α`, `B`: the member of the family
* `ζ`: the exponent of a chance

The result is a proposition, the conjunction of the fields. -/
structure CountRival (p₀ : ℝ) (a : CountAxiom)
    (V : (H : Type) → [Fintype H] → HierCount ℝ ℝ H A Ar) (f g : ℝ → ℝ) (β α : ℝ)
    (B : Meas ℝ ℝ → ℝ) (ζ : ℝ) : Prop where
  /-- each count meets exactly the other axioms -/
  holds_iff : ∀ (H : Type) [Fintype H] [Nonempty H] (b : CountAxiom),
    b.Holds (V H) p₀ MetricClass ↔ b ≠ a
  /-- each count is the member of the family at every situation that shows data -/
  reads : ∀ (H : Type) [Fintype H], (V H).Reads p₀ MetricClass (famCount f g β α B)
  /-- the counts at settled situations are at least 1 -/
  one_le : ∀ (H : Type) [Fintype H] (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar → ∀ h s, Hy.hand s = none →
      1 ≤ V H ι St Hy Vbar h s
  /-- the member is a count that is at least 1 -/
  base : FamBase f g B
  /-- the exponent is not 0 -/
  exp_ne : ζ ≠ 0
  /-- what comes at once for sure counts -/
  now_pos : 0 < B (Meas.pure 0)
  /-- a chance `c` enters as the factor `c^ζ` -/
  gate : ∀ c : ℝ, 0 < c → B (c • Meas.pure 0) = c ^ ζ * B (Meas.pure 0)

section Rival

variable {p₀ : ℝ} {a : CountAxiom} {V : (H : Type) → [Fintype H] → HierCount ℝ ℝ H A Ar}
  {f g : ℝ → ℝ} {β α : ℝ} {B : Meas ℝ ℝ → ℝ} {ζ : ℝ}

/-- **The metric with a rival count**: the power of one player is `famPower`, and `P` and `L` are
the note's with `ξ = η = ω_r = 1`.

* `A`, `Ar`: the actions (implicit)
* `V`: the counts
* `f`, `g`, `ζ`: as in `famPower`

The result is the metric. -/
noncomputable def rivalMetric (V : (H : Type) → [Fintype H] → HierCount ℝ ℝ H A Ar) (f g : ℝ → ℝ)
    (ζ : ℝ) : HierMetric A Ar :=
  metricOf V (fun H _ ι St Hy Vbar h s => famPower f g ζ (V H ι St Hy Vbar h s))
    (WholeAgg.aggOf 1) (lowRule 1 expDisc)

/-- the waypoints of a situation of the class are good data for a rival count.

* the implicit arguments: as in `CountRival`
* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `[Fintype H]`: `H` is finite
* `p₀`: the yardstick (implicit)
* `a`: an element of `CountAxiom`
* `V`: the counts (implicit)
* `f`, `g`: a function of a number (implicit)
* `β`, `α`: a number (implicit)
* `B`: a function of a law on the numbers (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `e`: data about a waypoint
* `r`: the rival
* `hp`: `0 < p₀`
* `H`, `ι`, `St`, `Hy`, `Vbar`: a hierarchy (implicit, up to `hC`)
* `hC`: it is in the class
* `h`, `s`, `m`: a player, a situation and its data (implicit)
* `hs`: the situation shows them

The result is that each of the data is good. -/
theorem CountRival.good (r : CountRival p₀ a V f g β α B ζ) (hp : 0 < p₀) {H : Type} [Fintype H]
    {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St} {Vbar : H → Sit ι St → ℝ}
    (hC : MetricClass ι St Hy Vbar) {h : H} {s : Sit ι St} {m : Multiset WayDatum}
    (hs : Hy.Shows p₀ (V H ι St Hy Vbar h) h s m) : ∀ e ∈ m, e.Good := by
  intro e he
  obtain ⟨h1, h2, h3, s', h4, _, h5⟩ :=
    Hierarchy.of_mem_wayData hC.countClass hp hs.settled hs.inside (hs.data ▸ he)
  exact ⟨h1, h2, h3, h5 ▸ r.one_le H ι St Hy Vbar hC h s' h4⟩

/-- **The metric with a rival count breaks exactly the axiom that the count breaks.**

* the implicit arguments: as in `CountRival`
* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `p₀`: the yardstick (implicit)
* `a`: an element of `CountAxiom`
* `V`: the counts (implicit)
* `f`, `g`: a function of a number (implicit)
* `β`, `α`: a number (implicit)
* `B`: a function of a law on the numbers (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the rival
* `hp`: `0 < p₀`

The result is `OnlyBreaks`. -/
theorem CountRival.onlyBreaks (r : CountRival p₀ a V f g β α B ζ) (hp : 0 < p₀) :
    OnlyBreaks (rivalMetric V f g ζ) (WholeAgg.aggOf 1) (lowRule 1 expDisc) p₀ (.count a) where
  profile := metricOf_hasProfile _ _ _ _
  rule := metricOf_hasRule _ _ _ _
  others c hc := by
    cases c with
    | count b => exact fun H _ _ => (r.holds_iff H b).2 fun e => hc (e ▸ rfl)
    | across =>
      intro H _ ι St Hy Vbar hC H' _ ι' St' Hy' Vbar' hC' h h' s s' m hs hs'
      exact (r.reads H ι St Hy h _ ⟨Vbar, hC, rfl⟩ s m hs).trans
        (r.reads H' ι' St' Hy' h' _ ⟨Vbar', hC', rfl⟩ s' m hs').symm
    | samePower =>
      intro H _ ι St Hy Vbar hC H' _ ι' St' Hy' Vbar' hC' h h' s s' e
      exact congrArg (famPower f g ζ) e
    | bits =>
      intro H _ ι St Hy Vbar hC h k n c s s' s₁ s₂ hc _ g₁ g₂ e
      have q₁ := r.good hp hC g₁
      have q₂ := r.good hp hC g₂
      have v₁ := r.reads H ι St Hy h _ ⟨Vbar, hC, rfl⟩ _ _ g₁
      have v₂ := r.reads H ι St Hy h _ ⟨Vbar, hC, rfl⟩ _ _ g₂
      have k₁ := q₁ _ (Multiset.mem_cons_self _ _)
      have n₁ := famSum_nonneg (β := β) (α := α) r.base q₁
      have n₂ := famSum_nonneg (β := β) (α := α) r.base q₂
      have e₁ := v₁.symm.trans (Eq.trans e v₂)
      rw [famCount, famCount] at e₁
      have e₂ := famBase_inj r.base (by linarith) (by linarith) e₁
      have hw : 0 < k.act ^ β * k.vol ^ α := mul_pos (Real.rpow_pos_of_pos k₁.act_pos _)
        (Real.rpow_pos_of_pos k₁.vol_pos _)
      have hg : 0 < g (V H ι St Hy Vbar h s) := r.base.g_pos _ k₁.one_le
      refine famPower_gate r.exp_ne hc hg ?_
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons] at e₂
      have e₃ : k.act ^ β * k.vol ^ α * (c ^ ζ * B (Meas.pure 0)) * g (V H ι St Hy Vbar h s) =
          k.act ^ β * k.vol ^ α * B (Meas.pure 0) * g (V H ι St Hy Vbar h s') := by
        rw [← r.gate c hc]
        exact add_right_cancel (add_left_cancel e₂)
      have hB := r.now_pos
      have e₄ : k.act ^ β * k.vol ^ α * B (Meas.pure 0) * (c ^ ζ * g (V H ι St Hy Vbar h s)) =
          k.act ^ β * k.vol ^ α * B (Meas.pure 0) * g (V H ι St Hy Vbar h s') := by
        rw [← e₃]
        ring
      exact (mul_left_cancel₀ (mul_pos hw hB).ne' e₄).symm
    | noPower =>
      intro H _ ι St Hy Vbar hC h s hs
      show famPower f g ζ (V H ι St Hy Vbar h s) = 0
      have v := r.reads H ι St Hy h _ ⟨Vbar, hC, rfl⟩ _ _ hs
      rw [v, famCount, Multiset.map_zero, Multiset.sum_zero, add_zero, famPower, sub_self, mul_zero]
    | together b => exact agg_holds b
    | long c => exact low_holds c
  not_list h := ((r.holds_iff Unit a).1 (countAxioms_iff_holds.1 (h.now.count Unit) a)) rfl

end Rival

/-! ### The axioms on the count -/

/-- the note's reading of a landing at once with the chance `c`.

* `ζ`, `ω`: exponent and discount rate
* `c`: the chance

The result is `c^ζ`. -/
theorem capRead_now (ζ ω c : ℝ) : capRead ζ ω (c • Meas.pure 0) = c ^ ζ := by
  rw [capRead_sure, expFactor_zero, mul_one]

/-- the note's reading of a sure landing at once.

* `ζ`, `ω`: exponent and discount rate

The result is 1. -/
theorem capRead_pure (ζ ω : ℝ) : capRead ζ ω (Meas.pure 0) = 1 := by
  rw [capRead, Meas.expect_pure, expFactor_zero, Real.one_rpow]

/-- **A member of the family that fails one axiom on some data is a rival.**

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `a`, `f`, `g`, `β`, `α`, `B`: the axiom and the member (implicit)
* `base`: the member is a count that is at least 1
* `cond`: it meets the conditions of the other axioms
* `ψ`: weights of the actions (implicit)
* `hψ`: they are positive
* `fails`: the axiom fails on data that these weights admit
* `ζ`: the exponent of a chance (implicit)
* `hζ`: it is not 0
* `h1`, `hc`: what comes at once is read as `c^ζ`

The result is `CountRival`. -/
theorem countRival_of_fails [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) {a : CountAxiom} {f g : ℝ → ℝ}
    {β α : ℝ} {B : Meas ℝ ℝ → ℝ} (base : FamBase f g B) (cond : ∀ b, b ≠ a → FamCond f g β α B b)
    {ψ : A → ℝ} (hψ : ∀ x, 0 < ψ x) (fails : ¬ a.OnData (famCount f g β α B) (WayDatum.Fits ψ))
    {ζ : ℝ} (hζ : ζ ≠ 0) (h1 : B (Meas.pure 0) = 1)
    (hc : ∀ c : ℝ, 0 < c → B (c • Meas.pure 0) = c ^ ζ) :
    CountRival (A := A) (Ar := Ar) p₀ a (fun _ _ => localCount p₀ (famCount f g β α B)) f g β α B
      ζ where
  holds_iff H _ _ b := by
    refine ⟨?_, fun hb => famCount_holds metricClass_rich hp base (cond b hb)⟩
    rintro hb rfl
    obtain ⟨h₀⟩ := ‹Nonempty H›
    obtain ⟨r⟩ := ‹Nonempty Ar›
    exact fails (holds_onData metricClass_rich hp r h₀ (localCount_reads metricClass_rich p₀ _)
      (localCount_edge metricClass_rich p₀ _) hψ hb)
  reads H _ := localCount_reads metricClass_rich p₀ _
  one_le H _ ι St Hy Vbar hC h s _ :=
    one_le_localCount hC.countClass hp (one_le_famCount base) h s
  base := base
  exp_ne := hζ
  now_pos := h1 ▸ one_pos
  gate c h := by rw [hc c h, h1, mul_one]

/-- the examples of `countAxioms_independent` that stand in the family are rivals.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `a`, `f`, `g`, `β`, `α`, `B`: the axiom and the example (implicit)
* `h`: it is an example
* `ζ`: the exponent of a chance (implicit)
* `hζ`: it is not 0
* `h1`, `hc`: what comes at once is read as `c^ζ`

The result is `CountRival`. -/
theorem countRival_of_except [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) {a : CountAxiom} {f g : ℝ → ℝ}
    {β α : ℝ} {B : Meas ℝ ℝ → ℝ} (h : FamExcept A a f g β α B) {ζ : ℝ} (hζ : ζ ≠ 0)
    (h1 : B (Meas.pure 0) = 1) (hc : ∀ c : ℝ, 0 < c → B (c • Meas.pure 0) = c ^ ζ) :
    CountRival (A := A) (Ar := Ar) p₀ a (fun _ _ => localCount p₀ (famCount f g β α B)) f g β α B
      ζ :=
  countRival_of_fails hp h.base h.cond (fun _ => one_pos) h.fails hζ h1 hc

/-- the conditions of the axioms for the note's reading without time and with any exponent that is
not 0: only "likelier" needs a positive one.

* `ζ`: the exponent (implicit)
* `hζ`: it is not 0
* `a`: the axiom
* `ha`: for "likelier" the exponent is positive

The result is the condition. -/
theorem famCond_timeless {ζ : ℝ} (hζ : ζ ≠ 0) (a : CountAxiom) (ha : a = .likelier → 0 < ζ) :
    FamCond id id (1 - ζ) (1 - ζ) (capRead ζ 0) a := by
  have hcap : ∀ μ, IsWaitLaw μ → 0 ≤ Meas.expect μ (expFactor 0) := fun μ h =>
    Meas.expect_nonneg h.sub.1 fun d _ => (Real.exp_pos _).le
  have hone : ∀ d : ℝ, expFactor 0 d = 1 := fun d => by
    rw [expFactor, zero_mul, neg_zero, Real.exp_zero]
  refine famCond_reading (fun _ μ ν hμ hν => ?_) (fun _ p d d' _ _ => ?_)
    (fun _ => ⟨1, 1, one_pos, one_pos, le_rfl, ?_⟩) (fun _ μ μ' ν h1 h2 _ _ e => ?_)
    (fun h => famCond_note (ha h) .likelier (by simp)) (fun _ => capRead_pure ζ 0)
    fun _ μ r hμ hr => ?_
  · rw [capRead, expect_waitConv (expFactor_add 0), Real.mul_rpow (hcap μ hμ) (hcap ν hν)]
    rfl
  · rw [capRead_sure, capRead_sure, hone, hone]
  · rw [capRead_now, Real.one_rpow, capRead, Meas.expect_pure, hone, Real.one_rpow]
  · have e' := (Real.rpow_left_inj (hcap μ h1) (hcap μ' h2) hζ).1 e
    rw [capRead, capRead, Meas.expect_add, Meas.expect_add, e']
  · rw [capRead, Meas.expect_smul, smul_eq_mul, Real.mul_rpow hr.le (hcap μ hμ), sub_sub_cancel]
    rfl

/-- **"Same waypoints" is not redundant**: the weight of an action plays no role,
`V = 1 + ∑ v_state^(−1) κ² V(s′)`.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty A]`, `[Nonempty Ar]`: there are actions
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`

The result is `CountRival`. -/
theorem countRival_sameData [Nonempty A] [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) :
    CountRival (A := A) (Ar := Ar) p₀ .sameData
      (fun _ _ => localCount p₀ (famCount id id 0 (1 - 2) (capRead 2 0))) id id 0 (1 - 2)
      (capRead 2 0) 2 := by
  refine countRival_of_fails hp (famBase_note 2 0) (fun b hb => ?_) (ψ := fun _ => 2)
    (fun _ => two_pos) (fun h => ?_) two_ne_zero (capRead_pure 2 0) fun c _ => capRead_now 2 0 c
  · have h := famCond_timeless (ζ := 2) two_ne_zero b fun _ => two_pos
    cases b with
    | sameData => exact absurd rfl hb
    | _ => exact h
  · obtain ⟨x⟩ := ‹Nonempty A›
    have h' := h {⟨2, 1, Meas.pure 0, 1⟩} fun e he => by
      rw [Multiset.mem_singleton.1 he]
      exact ⟨Or.inr ⟨x, rfl⟩, one_pos, isWaitLaw_pure le_rfl, le_rfl⟩
    simp only [famCount, WayDatum.joint, Multiset.map_singleton, Multiset.sum_singleton,
      capRead_pure, Real.rpow_zero, Real.one_rpow, id, one_mul, mul_one] at h'
    norm_num at h'

/-- **"Likelier is more" is not redundant**: the exponent `ζ = −1`, `V = 1 + ∑ v² κ^(−1) V(s′)`.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`

The result is `CountRival`. -/
theorem countRival_likelier [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) :
    CountRival (A := A) (Ar := Ar) p₀ .likelier
      (fun _ _ => localCount p₀ (famCount id id (1 - -1) (1 - -1) (capRead (-1) 0))) id id (1 - -1)
      (1 - -1) (capRead (-1) 0) (-1) := by
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  refine countRival_of_fails hp (famBase_note (-1) 0)
    (fun b hb => famCond_timeless hne b fun h => absurd h hb) (ψ := fun _ => 1) (fun _ => one_pos)
    (fun h => ?_) hne (capRead_pure (-1) 0) fun c _ => capRead_now (-1) 0 c
  have h' := h ⟨1, 1, 0, 1⟩ (1 / 2) 1 0 (by norm_num)
    (lawDatum_fits (isWaitLaw_sure le_rfl (by norm_num) (by norm_num)))
    (lawDatum_fits (isWaitLaw_sure le_rfl zero_le_one le_rfl)) forall_none
  have h2 : ((1 : ℝ) / 2) ^ (-1 : ℝ) = 2 := by rw [Real.rpow_neg_one]; norm_num
  simp only [famCount, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
    capRead_now, h2, Real.one_rpow, id, one_mul, mul_one, add_zero] at h'
  norm_num at h'

/-- the examples for the edge and for the hand-overs are rivals too: they differ from a member of
the family only where no data are shown.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `a`: the axiom (implicit)
* `ha`: it is one of these two

The result is `CountRival`. -/
theorem countRival_edge_hand [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) {a : CountAxiom}
    (ha : a = .edge ∨ a = .handOver) :
    CountRival (A := A) (Ar := Ar) p₀ a (fun _ _ => exceptCount p₀ a) id id 0 0 (capRead 1 0)
      1 where
  holds_iff H _ _ b := countAxioms_independent metricClass_rich hp a b
  reads H _ := by
    rintro ι St Hy h _ hV s m hs
    rcases ha with rfl | rfl
    · exact exceptCount_shows metricClass_rich hV hs
    · exact exceptCount_shows metricClass_rich hV hs
  one_le H _ ι St Hy Vbar hC h s hs := by
    rcases ha with rfl | rfl
    · exact one_le_localCount hC.countClass.ones hp (one_le_famCount (famBase_note 1 0)) h s
    · show 1 ≤ if (Hy.hand s).isSome then 0 else
        localCount p₀ (exceptData 1 .handOver) ι St Hy Vbar h s
      rw [hs]
      exact one_le_localCount hC.countClass hp (one_le_famCount (famBase_note 1 0)) h s
  base := famBase_note 1 0
  exp_ne := one_ne_zero
  now_pos := by rw [capRead_pure]; exact one_pos
  gate c _ := by rw [capRead_now, capRead_pure, mul_one]

/-- **A rival for each axiom on the count.**

* `A`, `Ar`: the actions (implicit)
* `[Nonempty A]`, `[Nonempty Ar]`: there are actions
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `a`: the axiom

The result is the existence of a `CountRival`. -/
theorem exists_countRival [Nonempty A] [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (a : CountAxiom) :
    ∃ (V : (H : Type) → [Fintype H] → HierCount ℝ ℝ H A Ar) (f g : ℝ → ℝ) (β α : ℝ)
      (B : Meas ℝ ℝ → ℝ) (ζ : ℝ), CountRival p₀ a V f g β α B ζ := by
  have h1 : ∀ ω, capRead 1 ω (Meas.pure 0) = 1 := capRead_pure 1
  have hc : ∀ ω c : ℝ, 0 < c → capRead 1 ω (c • Meas.pure 0) = c ^ (1 : ℝ) := fun ω c _ =>
    capRead_now 1 ω c
  cases a with
  | edge => exact ⟨_, _, _, _, _, _, _, countRival_edge_hand hp (Or.inl rfl)⟩
  | handOver => exact ⟨_, _, _, _, _, _, _, countRival_edge_hand hp (Or.inr rfl)⟩
  | sameData => exact ⟨_, _, _, _, _, _, _, countRival_sameData hp⟩
  | likelier => exact ⟨_, _, _, _, _, _, _, countRival_likelier hp⟩
  | theEnd => exact ⟨_, _, _, _, _, _, _,
      countRival_of_except hp (except_theEnd A) one_ne_zero (h1 0) (hc 0)⟩
  | separate => exact ⟨_, _, _, _, _, _, _,
      countRival_of_except hp (except_separate A) one_ne_zero (h1 0) (hc 0)⟩
  | flat => exact ⟨_, _, _, _, _, _, _,
      countRival_of_except hp (except_flat A) one_ne_zero (h1 0) (hc 0)⟩
  | longer => exact ⟨_, _, _, _, _, _, _,
      countRival_of_except hp (except_longer A) one_ne_zero (h1 (-1)) (hc (-1))⟩
  | unit => exact ⟨_, _, _, _, _, _, _,
      countRival_of_except hp (except_unit A) one_ne_zero (h1 0) (hc 0)⟩
  | split => exact ⟨_, _, _, _, _, _, _,
      countRival_of_except hp (except_split A) one_ne_zero (h1 0) (hc 0)⟩
  | someWait =>
    refine ⟨_, _, _, _, _, _, _, countRival_of_except hp (except_someWait A) one_ne_zero ?_
      fun c _ => ?_⟩
    · exact Finsupp.single_eq_same
    · rw [Real.rpow_one]
      show c • (Meas.pure 0 : Meas ℝ ℝ) 0 = c
      rw [show (Meas.pure 0 : Meas ℝ ℝ) 0 = 1 from Finsupp.single_eq_same, smul_eq_mul, mul_one]
  | exchange =>
    refine ⟨_, _, _, _, _, _, _, countRival_of_except hp (except_exchange A) (ζ := 2) two_ne_zero ?_
      fun c _ => ?_⟩
    · show Meas.mass (Meas.pure 0 : Meas ℝ ℝ) *
        Meas.expect (Meas.pure 0 : Meas ℝ ℝ) (expFactor 1) = 1
      rw [Meas.mass_pure, Meas.expect_pure, expFactor_zero, one_mul]
    · show Meas.mass (c • Meas.pure 0 : Meas ℝ ℝ) *
        Meas.expect (c • Meas.pure 0) (expFactor 1) = c ^ (2 : ℝ)
      rw [mass_smul, Meas.mass_pure, Meas.expect_smul, Meas.expect_pure, expFactor_zero,
        smul_eq_mul, mul_one, Real.rpow_two, sq]

end WholeMetric

end SafeAgents

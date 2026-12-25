import SafeAgents.Power.Axioms.Common
import Trial.Steer.StrategicProps

/-!
# Trial: the axioms for the fleet aggregate F (plan task 4.5, part (A); question C14)

The steerability note obtains the fleet aggregate F (its equation (5)) by renaming the humans of
the characterisation of present aggregate power to robots (its Observation 1), and says that the
proof uses only that the values range over all reals.  This file holds the statement's vocabulary;
nothing here chooses an aggregate.

* **A fleet functional** is a function `Φ` on finite lists of reals: the entry `i` is the
  steerability of robot `i`.  So `Φ` depends only on the robots' values, which is the axiom (sP0).
* **`D`** is the set of values that a robot's steerability can take (`ValuesIn`): all reals for
  the attainment steerability S_r⁺, `(−∞, 0]` for the standard steerability S_r (`prop2a_real`).
* **The axioms** (Table 1 of the note), each reading named after the reading of
  `SafeAgents/Power/Axioms/P.lean` that it renames: `AxiomSP1a`, `AxiomSP1b`, `AxiomSP2a` (the
  parts `SPIncreasing` and `SPContinuous`), `AxiomSP3a`, `AxiomSP4b`, `AxiomSP4'`, `AxiomSP5n`,
  `AxiomSP5e`, `AxiomSP6a`, `AxiomSP7a`, `AxiomSP8`.
* **The forms**: `FleetSumForm` (F up to a positive factor), `FleetMeanForm` (F with the mean in
  place of the sum, `fleetMean`).
* **First relations** (proved): (sP1b) implies (sP1a), (sP5e) implies (sP5n); a smaller `D` gives
  weaker axioms, (sP7a) excepted; on `(−∞, 0]` the axioms (sP4b) and (sP7a) hold for every
  functional (`axiomSP4b_Iic_zero`, `axiomSP7a_Iic_zero`), since no value there tends to `∞` and
  none lies above 0.
-/

namespace SafeAgents

namespace Steerability

open Set

/-! ### The values -/

/-- every entry of the list is a value in `D`.

* `D`: the set of values that a robot's steerability can take
* `l`: the list of the robots' values

The result is the proposition `∀ x ∈ l, x ∈ D`. -/
def ValuesIn (D : Set ℝ) (l : List ℝ) : Prop := ∀ x ∈ l, x ∈ D

/-- every list of reals has its values in the set of all reals.

* `l`: the list

The result is `ValuesIn univ l`. -/
theorem valuesIn_univ (l : List ℝ) : ValuesIn univ l := fun _ _ => mem_univ _

/-- the values of a list with a robot added at some place.

* `D`: the set of values (implicit)
* `l₁`, `l₂`: the values before and after the place (implicit)
* `x`: the value of the added robot (implicit)

The result is: `ValuesIn D (l₁ ++ x :: l₂)` iff `x ∈ D`, `ValuesIn D l₁` and `ValuesIn D l₂`. -/
theorem valuesIn_append_cons {D : Set ℝ} {l₁ l₂ : List ℝ} {x : ℝ} :
    ValuesIn D (l₁ ++ x :: l₂) ↔ x ∈ D ∧ ValuesIn D l₁ ∧ ValuesIn D l₂ := by
  simp only [ValuesIn, List.mem_append, List.mem_cons]
  constructor
  · exact fun h => ⟨h x (Or.inr (Or.inl rfl)), fun z hz => h z (Or.inl hz),
      fun z hz => h z (Or.inr (Or.inr hz))⟩
  · rintro ⟨hx, h₁, h₂⟩ z (hz | rfl | hz)
    · exact h₁ z hz
    · exact hx
    · exact h₂ z hz

/-- values in a smaller set are values in a larger one.

* `D`, `D'`: the two sets of values (implicit)
* `h`: `D' ⊆ D`
* `l`: the list (implicit)
* `hl`: the values of `l` lie in `D'`

The result is `ValuesIn D l`. -/
theorem ValuesIn.mono {D D' : Set ℝ} (h : D' ⊆ D) {l : List ℝ} (hl : ValuesIn D' l) :
    ValuesIn D l := fun x hx => h (hl x hx)

/-! ### The axioms -/

/-- **Axiom (sP1), reading (sP1a)** (renames (P1a)): robots are interchangeable; the aggregate
depends only on the multiset of the values.  In a formula: `Φ l = Φ l'` for `l'` a permutation of
`l`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def AxiomSP1a (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ l l' : List ℝ, ValuesIn D l → l.Perm l' → Φ l = Φ l'

/-- **Axiom (sP1), reading (sP1b)** (renames (P1b)): the aggregate depends only on the relative
frequencies of the values.  In a formula: for non-empty `l`, `l'` with `|l'| • l = |l| • l'` as
multisets, `Φ l = Φ l'`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def AxiomSP1b (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ l l' : List ℝ, l ≠ [] → l' ≠ [] → ValuesIn D l → ValuesIn D l' →
    l'.length • (l : Multiset ℝ) = l.length • (l' : Multiset ℝ) → Φ l = Φ l'

/-- the monotonicity part of (sP2): the aggregate is strictly increasing in the value of one robot
while the others stay.  In a formula: `Φ (l₁ ++ x :: l₂) < Φ (l₁ ++ y :: l₂)` for `x < y`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def SPIncreasing (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ (l₁ l₂ : List ℝ) (x y : ℝ), ValuesIn D l₁ → ValuesIn D l₂ → x ∈ D → y ∈ D → x < y →
    Φ (l₁ ++ x :: l₂) < Φ (l₁ ++ y :: l₂)

/-- the continuity part of (sP2), jointly in all values: for every `ε > 0` there is `δ > 0` such
that `|Φ l' − Φ l| < ε` whenever every value of `l'` differs from that of `l` by less than `δ`
(`NearList`).

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def SPContinuous (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ l : List ℝ, ValuesIn D l → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ l' : List ℝ, ValuesIn D l' → NearList δ l l' → |Φ l' - Φ l| < ε

/-- **Axiom (sP2), reading (sP2a)** (renames (P2a)): strictly increasing in each value and
continuous jointly in all values.  In a formula: `SPIncreasing D Φ ∧ SPContinuous D Φ`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def AxiomSP2a (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop := SPIncreasing D Φ ∧ SPContinuous D Φ

/-- **Axiom (sP3), reading (sP3a)** (renames (P3a)): if one robot has the same value `z` in two
fleets with the same number of robots, the order of the two aggregates does not depend on `z`.
In a formula, for `|l₁| = |m₁|` and `|l₂| = |m₂|`:
`Φ (l₁ ++ z :: l₂) < Φ (m₁ ++ z :: m₂) ↔ Φ (l₁ ++ z' :: l₂) < Φ (m₁ ++ z' :: m₂)`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def AxiomSP3a (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ (l₁ l₂ m₁ m₂ : List ℝ) (z z' : ℝ), l₁.length = m₁.length → l₂.length = m₂.length →
    ValuesIn D l₁ → ValuesIn D l₂ → ValuesIn D m₁ → ValuesIn D m₂ → z ∈ D → z' ∈ D →
    (Φ (l₁ ++ z :: l₂) < Φ (m₁ ++ z :: m₂) ↔ Φ (l₁ ++ z' :: l₂) < Φ (m₁ ++ z' :: m₂))

/-- **Axiom (sP4), reading (sP4b)** (renames (P4b)): adding a robot whose steerability tends to
`∞` does not change the aggregate; the added robot is the last one.  In a formula: for `l ≠ []`
and `ε > 0` there is `B` with `|Φ (l ++ [x]) − Φ l| < ε` for every `x ∈ D` above `B`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def AxiomSP4b (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ l : List ℝ, l ≠ [] → ValuesIn D l → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ x ∈ D, B < x →
    |Φ (l ++ [x]) - Φ l| < ε

/-- **Axiom (sP4′)**, the variant of (sP4) in Section 6 of the note: adding a robot of
steerability 0 does not change the aggregate; the added robot is the last one.  In a formula: if
`0 ∈ D`, then `Φ (l ++ [0]) = Φ l` for `l ≠ []`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def AxiomSP4' (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  (0 : ℝ) ∈ D → ∀ l : List ℝ, l ≠ [] → ValuesIn D l → Φ (l ++ [0]) = Φ l

/-- **Axiom (sP5), reading (sP5n)**: a common discount factor `γ ∈ (0, 1)` on all capabilities
does not change the order of two fleets with the same number of robots.  It adds
`d = ζ′₊ log₂ γ < 0` to every S_r⁺ (`steerAtt_discount`), so in a formula: for `d < 0` and
`|l| = |l'|`, `Φ l < Φ l'` gives `Φ (l + d) < Φ (l' + d)`, with `d` added to every value.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def AxiomSP5n (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ (l l' : List ℝ) (d : ℝ), d < 0 → l.length = l'.length → ValuesIn D l → ValuesIn D l' →
    ValuesIn D (l.map (· + d)) → ValuesIn D (l'.map (· + d)) →
    Φ l < Φ l' → Φ (l.map (· + d)) < Φ (l'.map (· + d))

/-- **Axiom (sP5), reading (sP5e)** (renames (P5e)): as (sP5n), for two non-empty fleets of any
sizes.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def AxiomSP5e (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ (l l' : List ℝ) (d : ℝ), d < 0 → l ≠ [] → l' ≠ [] → ValuesIn D l → ValuesIn D l' →
    ValuesIn D (l.map (· + d)) → ValuesIn D (l'.map (· + d)) →
    Φ l < Φ l' → Φ (l.map (· + d)) < Φ (l'.map (· + d))

/-- **Axiom (sP6), reading (sP6a)** (renames (P6a)): moving steerability from a more to a less
steerable robot, with their order kept (`Transfer`), raises the aggregate.  In a formula:
`Transfer l l' → Φ l < Φ l'`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def AxiomSP6a (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ l l' : List ℝ, ValuesIn D l → ValuesIn D l' → Transfer l l' → Φ l < Φ l'

/-- **Axiom (sP7), reading (sP7a)** (renames (P7a)): some loss of steerability of one robot cannot
be made up by another equally steerable robot.  In a formula: there are `x₁ < x₂`, the same for
all fleets, such that for no `x₃ > x₂` the aggregate rises when, of two robots `i ≠ j` with the
value `x₂`, robot `i` goes down to `x₁` and robot `j` up to `x₃`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def AxiomSP7a (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∃ x₁ ∈ D, ∃ x₂ ∈ D, x₁ < x₂ ∧ ∀ x₃ ∈ D, x₂ < x₃ → ∀ (l : List ℝ) (i j : ℕ), ValuesIn D l →
    i < l.length → j < l.length → i ≠ j → l.getD i 0 = x₂ → l.getD j 0 = x₂ →
    ¬ Φ l < Φ ((l.set i x₁).set j x₃)

/-- **Axiom (sP8)**: for a single robot the aggregate is additive over independent product models.
The steerability of the robot itself is additive there ((sI7) of the note), so in a formula:
`Φ [x + y] = Φ [x] + Φ [y]`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def AxiomSP8 (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x + y ∈ D → Φ [x + y] = Φ [x] + Φ [y]

/-! ### The forms -/

/-- the variant of the fleet aggregate (5) with the mean in place of the sum:
`−(1/ξ′) log₂((1/n) ∑_r 2^(−ξ′ v_r))`.  It renames the mean form of present aggregate power
(`PPLogMeanForm`).

* `ξ'`: the parameter `ξ′ > 0` of the aggregate
* `vals`: the robots' values `v_r`, `n` of them

The result is that real number. -/
noncomputable def fleetMean (ξ' : ℝ) (vals : List ℝ) : ℝ :=
  -(1 / ξ') * Real.logb 2 ((vals.map fun v => (2 : ℝ) ^ (-ξ' * v)).sum / vals.length)

/-- **The sum form**: the functional is the fleet aggregate F of the note, (5), up to a positive
factor (renames `PPLogSumForm`).  In a formula: there are `κ, ξ > 0` with `Φ l = κ · fleet ξ l` for
every non-empty `l`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def FleetSumForm (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∃ κ ξ : ℝ, 0 < κ ∧ 0 < ξ ∧ ∀ l : List ℝ, l ≠ [] → ValuesIn D l → Φ l = κ * fleet ξ l

/-- **The mean form**: the functional is `fleetMean` up to a positive factor (renames
`PPLogMeanForm`).  In a formula: there are `κ, ξ > 0` with `Φ l = κ · fleetMean ξ l` for every
non-empty `l`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def FleetMeanForm (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∃ κ ξ : ℝ, 0 < κ ∧ 0 < ξ ∧ ∀ l : List ℝ, l ≠ [] → ValuesIn D l → Φ l = κ * fleetMean ξ l

/-! ### First relations between the readings -/

variable {D : Set ℝ} {Φ : List ℝ → ℝ}

/-- **(sP1b) implies (sP1a)**: permuted lists have the same relative frequencies.

* `D`: the set of values (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: (sP1b)

The result is `AxiomSP1a D Φ`. -/
theorem AxiomSP1b.sP1a (h : AxiomSP1b D Φ) : AxiomSP1a D Φ := by
  intro l l' hl hp
  rcases eq_or_ne l [] with rfl | hne
  · rw [List.nil_perm.1 hp]
  · refine h l l' hne (fun e => hne (List.perm_nil.1 (e ▸ hp))) hl
      (fun x hx => hl x (hp.mem_iff.2 hx)) ?_
    rw [hp.length_eq, Multiset.coe_eq_coe.2 hp]

/-- **(sP5e) implies (sP5n)**: fleets of the same size are fleets of some sizes; for two empty
fleets there is nothing to show.

* `D`: the set of values (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: (sP5e)

The result is `AxiomSP5n D Φ`. -/
theorem AxiomSP5e.sP5n (h : AxiomSP5e D Φ) : AxiomSP5n D Φ := by
  intro l l' d hd hlen hl hl' hld hld' hlt
  rcases eq_or_ne l [] with rfl | hne
  · rw [List.length_nil] at hlen
    rw [List.length_eq_zero_iff.1 hlen.symm] at hlt
    exact absurd hlt (lt_irrefl _)
  · refine h l l' d hd hne (fun e => hne ?_) hl hl' hld hld' hlt
    rw [e, List.length_nil] at hlen
    exact List.length_eq_zero_iff.1 hlen

/-- **A smaller set of values gives weaker axioms**, all readings but (sP7a), which asks for two
values.

* `D`: the set of values (implicit)
* `Φ`: the fleet functional (implicit)
* `D'`: the smaller set (implicit)
* `h`: `D' ⊆ D`

The result is the conjunction of the implications from `D` to `D'` for (sP1a), (sP1b), (sP2a),
(sP3a), (sP4b), (sP5n), (sP5e), (sP6a) and (sP8), in this order. -/
theorem axiomsSP_mono {D' : Set ℝ} (h : D' ⊆ D) :
    (AxiomSP1a D Φ → AxiomSP1a D' Φ) ∧ (AxiomSP1b D Φ → AxiomSP1b D' Φ) ∧
    (AxiomSP2a D Φ → AxiomSP2a D' Φ) ∧ (AxiomSP3a D Φ → AxiomSP3a D' Φ) ∧
    (AxiomSP4b D Φ → AxiomSP4b D' Φ) ∧ (AxiomSP5n D Φ → AxiomSP5n D' Φ) ∧
    (AxiomSP5e D Φ → AxiomSP5e D' Φ) ∧ (AxiomSP6a D Φ → AxiomSP6a D' Φ) ∧
    (AxiomSP8 D Φ → AxiomSP8 D' Φ) := by
  refine ⟨fun a l l' hl hp => a l l' (hl.mono h) hp,
    fun a l l' hne hne' hl hl' e => a l l' hne hne' (hl.mono h) (hl'.mono h) e,
    fun a => ⟨fun l₁ l₂ x y h₁ h₂ hx hy hxy =>
      a.1 l₁ l₂ x y (h₁.mono h) (h₂.mono h) (h hx) (h hy) hxy, fun l hl ε hε => ?_⟩,
    fun a l₁ l₂ m₁ m₂ z z' e₁ e₂ h₁ h₂ h₃ h₄ hz hz' =>
      a l₁ l₂ m₁ m₂ z z' e₁ e₂ (h₁.mono h) (h₂.mono h) (h₃.mono h) (h₄.mono h) (h hz) (h hz'),
    fun a l hne hl ε hε => ?_,
    fun a l l' d hd e h₁ h₂ h₃ h₄ => a l l' d hd e (h₁.mono h) (h₂.mono h) (h₃.mono h) (h₄.mono h),
    fun a l l' d hd e e' h₁ h₂ h₃ h₄ =>
      a l l' d hd e e' (h₁.mono h) (h₂.mono h) (h₃.mono h) (h₄.mono h),
    fun a l l' hl hl' ht => a l l' (hl.mono h) (hl'.mono h) ht,
    fun a x hx y hy hxy => a x (h hx) y (h hy) (h hxy)⟩
  · obtain ⟨δ, hδ, H⟩ := a.2 l (hl.mono h) ε hε
    exact ⟨δ, hδ, fun l' hl' hn => H l' (hl'.mono h) hn⟩
  · obtain ⟨B, hB⟩ := a l hne (hl.mono h) ε hε
    exact ⟨B, fun x hx hBx => hB x (h hx) hBx⟩

/-! ### The values of the standard steerability: (sP4b) and (sP7a) hold emptily -/

/-- **On the values `≤ 0` of the standard steerability, (sP4b) says nothing**: no value tends to
`∞`, so the axiom holds for every functional.

* `Φ`: the fleet functional

The result is `AxiomSP4b (Iic 0) Φ`. -/
theorem axiomSP4b_Iic_zero (Φ : List ℝ → ℝ) : AxiomSP4b (Iic 0) Φ :=
  fun _ _ _ _ _ => ⟨0, fun _ hx hB => absurd hB (not_lt.2 (mem_Iic.1 hx))⟩

/-- **On the values `≤ 0` of the standard steerability, (sP7a) says nothing**: with `x₂ = 0` there
is no value `x₃ > x₂`, so the axiom holds for every functional.

* `Φ`: the fleet functional

The result is `AxiomSP7a (Iic 0) Φ`. -/
theorem axiomSP7a_Iic_zero (Φ : List ℝ → ℝ) : AxiomSP7a (Iic 0) Φ :=
  ⟨-1, mem_Iic.2 (by norm_num), 0, mem_Iic.2 le_rfl, by norm_num,
    fun _ hx hB => absurd hB (not_lt.2 (mem_Iic.1 hx))⟩

/-! ### What a common discount factor does to the attainment steerability -/

/-- **A common factor on the capabilities shifts the attainment functional**: for `γ > 0` and
non-negative capabilities with a positive one, `log₂ ∑ (γ x)^ζ′₊ = log₂ ∑ x^ζ′₊ + ζ′₊ log₂ γ`.  This
is the shift in (sP5n) and (sP5e).

* `ζp`: the parameter `ζ′₊`
* `γ`: the common factor
* `hγ`: `0 < γ`
* `caps`: the capabilities
* `hc`: every capability is at least 0
* `hpos`: some capability is positive

The result is `steerAtt ζ′₊ (γ caps) = steerAtt ζ′₊ caps + ζ′₊ log₂ γ`. -/
theorem steerAtt_discount (ζp γ : ℝ) (hγ : 0 < γ) (caps : List ℝ) (hc : ∀ x ∈ caps, 0 ≤ x)
    (hpos : ∃ x ∈ caps, 0 < x) :
    steerAtt ζp (caps.map (γ * ·)) = steerAtt ζp caps + ζp * Real.logb 2 γ := by
  have hsum : ((caps.map (γ * ·)).map fun x => x ^ ζp).sum
      = γ ^ ζp * (caps.map fun x => x ^ ζp).sum := by
    rw [List.map_map, ← List.sum_map_mul_left]
    exact congrArg List.sum
      (List.map_congr_left fun x hx => Real.mul_rpow hγ.le (hc x hx))
  have hS : 0 < (caps.map fun x => x ^ ζp).sum := by
    obtain ⟨x, hx, hx0⟩ := hpos
    refine lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ζp)
      (List.single_le_sum (fun y hy => ?_) _ (List.mem_map.2 ⟨x, hx, rfl⟩))
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact Real.rpow_nonneg (hc z hz) ζp
  unfold steerAtt
  rw [hsum, Real.logb_mul (Real.rpow_pos_of_pos hγ ζp).ne' hS.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hγ]
  ring

end Steerability

end SafeAgents

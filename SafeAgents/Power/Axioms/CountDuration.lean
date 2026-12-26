import SafeAgents.Power.Axioms.CountTreeFirst

/-!
# Step G3 of the bridge: durations

Step J10 of `notes/phase-a-g-semimarkov.md`, Section 6: the step G3 of the note's Section 5.3, in
the note's own reading, on the rule of a state: a state with the wait `d` and the pairs `(q, x)`
of its successors (aim probability, count) has the count `c(d) + δ(d) Σ q^ζ x` (`durRule`, the
shape of the note with REC and unit weights).

* **The axioms of G3.** (a) `AxiomG3Split`: splitting the wait `d₁ + d₂` of a state into the wait
  `d₁` and a copy with the wait `d₂`, reached surely, leaves the count; (b) `AxiomG3Unit`: at
  `d = 1` the rule is N2 (`n2Rule`); (c) `AxiomG3Zero` (R0): inserting an event of duration 0,
  reached surely, leaves the count.
* `FirstTheoremCountDuration` (`firstTheoremCountDuration`): (a) and (b), with `δ > 0` monotone
  or antitone, give D-t, `δ(d) = a^(ζd)` and `c(d) = (1 − a^(ζd))/(1 − a^ζ)` for `a ≠ 1`, by
  Lemma D (`lemmaD_mul`, `lemmaD`); `durationCount_one`: for `a = 1` and `c` monotone,
  `δ(d) = 1` and `c(d) = d`. D-t (`dtRule`) meets (a), (b) and (c) (`dtRule_split`,
  `dtRule_unit`, `dtRule_zero`), and at `d = 1` it is N2 (`dtRule_unit`).
* **The per-state reading** (ruling 112), the variant beside it: `V(s) = 1 + a^(ζd) Σ q^ζ V(c)`
  (`perStateRule`, the note's reading of the SemiMarkov sum form with singleton goals, taken as
  given). It meets (b) (`perStateRule_unit`) but not (a) (`not_perStateRule_split`) nor (c)
  (`not_perStateRule_zero`), and its count differs from that of D-t at every duration but 1
  (`dtRule_ne_perStateRule`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set

/-- **The rule of a count with durations** (the shape of the note's Section 5.3): a state with
the wait `d` and the pairs `(q, x)` of its successors has the count `c(d) + δ(d) Σ q^ζ x`.

* `c`: the count of the state's own goal, by the wait
* `δ`: the discount of the successors, by the wait
* `ζ`: the exponent
* `d`: the wait
* `m`: the pairs `(q, x)` of the successors

The result is a real. -/
noncomputable def durRule (c δ : ℝ → ℝ) (ζ d : ℝ) (m : Multiset (ℝ × ℝ)) : ℝ :=
  c d + δ d * (m.map fun p => p.1 ^ ζ * p.2).sum

/-- **Axiom (a) of G3, the split of a wait**: a state with the wait `d₁ + d₂` and the pairs `m`
has the count of a state with the wait `d₁` whose only successor, reached surely, is a copy with
the wait `d₂` and the pairs `m`.

* `R`: the rule, a count from the wait and the pairs

The result is that proposition. -/
def AxiomG3Split (R : ℝ → Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ d₁ d₂ : ℝ, 0 ≤ d₁ → 0 ≤ d₂ → ∀ m : Multiset (ℝ × ℝ), PairsIn (Ici 0) m →
    R (d₁ + d₂) m = R d₁ ((1, R d₂ m) ::ₘ 0)

/-- **Axiom (b) of G3**: at the wait 1 the rule is N2, `1 + Σ (a q)^ζ x`.

* `R`: the rule
* `a`: the discount per step
* `ζ`: the exponent

The result is that proposition. -/
def AxiomG3Unit (R : ℝ → Multiset (ℝ × ℝ) → ℝ) (a ζ : ℝ) : Prop :=
  ∀ m : Multiset (ℝ × ℝ), PairsIn (Ici 0) m → R 1 m = n2Rule a ζ m

/-- **Axiom (c) of G3, (R0)**: an event of duration 0 whose only successor, of count `x`, is
reached surely, has the count `x`.

* `R`: the rule

The result is that proposition. -/
def AxiomG3Zero (R : ℝ → Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → R 0 ((1, x) ::ₘ 0) = x

/-- **D-t** (the note's Section 5.3): `c(d) = (1 − a^(ζd))/(1 − a^ζ)` and `δ(d) = a^(ζd)`.

* `a`: the discount per step
* `ζ`: the exponent

The result is a rule. -/
noncomputable def dtRule (a ζ : ℝ) : ℝ → Multiset (ℝ × ℝ) → ℝ :=
  durRule (fun d => (1 - a ^ (ζ * d)) / (1 - a ^ ζ)) (fun d => a ^ (ζ * d)) ζ

/-- **The per-state reading** (the note's Section 5.3, the variant): `c(d) = 1` and
`δ(d) = a^(ζd)`, `V(s) = 1 + a^(ζd) Σ q^ζ V(c)`.

* `a`: the discount per step
* `ζ`: the exponent

The result is a rule. -/
noncomputable def perStateRule (a ζ : ℝ) : ℝ → Multiset (ℝ × ℝ) → ℝ :=
  durRule (fun _ => 1) (fun d => a ^ (ζ * d)) ζ

/-- the rule with durations at no successor and at one successor reached surely.

* `c`, `δ`: as in `durRule`
* `ζ`: the exponent
* `d`: the wait
* `x`: the count of the successor

The result is the two values `c(d)` and `c(d) + δ(d) x`. -/
theorem durRule_zero_one (c δ : ℝ → ℝ) (ζ d x : ℝ) :
    durRule c δ ζ d 0 = c d ∧ durRule c δ ζ d ((1, x) ::ₘ 0) = c d + δ d * x := by
  simp [durRule]

/-- the empty multiset and a single pair `(1, x)` with `x ≥ 0` have their pairs in
`[0, 1] × [0, ∞)`.

* `x`: the count
* `hx`: `0 ≤ x`

The result is the two propositions. -/
theorem pairsIn_zero_one {x : ℝ} (hx : 0 ≤ x) :
    PairsIn (Ici 0) 0 ∧ PairsIn (Ici 0) ((1, x) ::ₘ 0) := by
  refine ⟨fun p hp => by simp at hp, fun p hp => ?_⟩
  rcases Multiset.mem_cons.1 hp with rfl | hp'
  · exact ⟨zero_le_one, le_rfl, hx⟩
  · simp at hp'

/-- `a^ζ ≠ 1` for `0 < a ≠ 1` and `ζ ≠ 0`.

* `a`, `ζ`: the discount and the exponent (implicit)
* `ha`: `0 < a`
* `ha1`: `a ≠ 1`
* `hζ`: `ζ ≠ 0`

The result is `a ^ ζ ≠ 1`. -/
theorem rpow_ne_one_of {a ζ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hζ : ζ ≠ 0) : a ^ ζ ≠ 1 := by
  intro h
  have := congrArg Real.log h
  rw [Real.log_rpow ha, Real.log_one] at this
  rcases mul_eq_zero.1 this with h' | h'
  · exact hζ h'
  · rcases Real.log_eq_zero.1 h' with h'' | h'' | h''
    · linarith
    · exact ha1 h''
    · linarith

/-- **The split of a wait gives D-t** (step G3, the note's Section 5.3): a rule with durations
`c(d) + δ(d) Σ q^ζ x` meeting (a) and (b), with `δ > 0` monotone or antitone on `[0, ∞)`, has
`δ(d) = a^(ζd)` and `c(d) = (1 − a^(ζd))/(1 − a^ζ)` for `d ≥ 0`, for `0 < a ≠ 1` and `ζ > 0`.

**Status**: proved in Lean (`firstTheoremCountDuration`).

The result is the proposition. -/
def FirstTheoremCountDuration : Prop :=
  ∀ (c δ : ℝ → ℝ) (a ζ : ℝ), 0 < a → a ≠ 1 → 0 < ζ → (∀ d, 0 ≤ d → 0 < δ d) →
    (MonotoneOn δ (Ici 0) ∨ AntitoneOn δ (Ici 0)) → AxiomG3Split (durRule c δ ζ) →
    AxiomG3Unit (durRule c δ ζ) a ζ →
    ∀ d, 0 ≤ d → δ d = a ^ (ζ * d) ∧ c d = (1 - a ^ (ζ * d)) / (1 - a ^ ζ)

/-- the equations of the split and of the unit wait: `c(1) = 1`, `δ(1) = a^ζ`,
`c(d₁ + d₂) = c(d₁) + δ(d₁) c(d₂)` and `δ(d₁ + d₂) = δ(d₁) δ(d₂)`, from (a) and (b) at no
successor and at one successor of count 1 reached surely.

* `c`, `δ`: as in `durRule` (implicit)
* `a`, `ζ`: the discount and the exponent (implicit)
* `hS`: (a)
* `hU`: (b)

The result is the four equations. -/
theorem durRule_equations {c δ : ℝ → ℝ} {a ζ : ℝ} (hS : AxiomG3Split (durRule c δ ζ))
    (hU : AxiomG3Unit (durRule c δ ζ) a ζ) :
    c 1 = 1 ∧ δ 1 = a ^ ζ ∧
      (∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ → c (d₁ + d₂) = c d₁ + δ d₁ * c d₂) ∧
      ∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ → δ (d₁ + d₂) = δ d₁ * δ d₂ := by
  obtain ⟨h0, h1⟩ := pairsIn_zero_one (zero_le_one' ℝ)
  have u0 := hU 0 h0
  have u1 := hU _ h1
  simp only [durRule, n2Rule, Multiset.map_zero, Multiset.sum_zero, mul_zero, add_zero,
    Multiset.map_cons, Multiset.sum_cons, Real.one_rpow, mul_one] at u0 u1
  have hc1 : c 1 = 1 := u0
  have hδ1 : δ 1 = a ^ ζ := by linarith
  have hc : ∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ → c (d₁ + d₂) = c d₁ + δ d₁ * c d₂ := by
    intro d₁ d₂ h₁ h₂
    have := hS d₁ d₂ h₁ h₂ 0 h0
    simpa [durRule] using this
  refine ⟨hc1, hδ1, hc, fun d₁ d₂ h₁ h₂ => ?_⟩
  have := hS d₁ d₂ h₁ h₂ _ h1
  simp only [durRule, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
    Multiset.sum_zero, Real.one_rpow, add_zero, one_mul] at this
  rw [hc d₁ d₂ h₁ h₂] at this
  linear_combination this

/-- `FirstTheoremCountDuration` holds: by `durRule_equations`, `δ` is multiplicative, so
`δ(d) = δ(1)^d = (a^ζ)^d` (`lemmaD_mul`), and `c(d₁ + d₂) = c(d₁) + (a^ζ)^(d₁) c(d₂)` with
`a^ζ ≠ 1`, so `c(d) = c(1) (1 − (a^ζ)^d)/(1 − a^ζ)` (`lemmaD`).

The result is `FirstTheoremCountDuration`. -/
theorem firstTheoremCountDuration : FirstTheoremCountDuration := by
  intro c δ a ζ ha ha1 hζ hpos hmono hS hU
  obtain ⟨hc1, hδ1, hc, hδ⟩ := durRule_equations hS hU
  have hδd : ∀ d, 0 ≤ d → δ d = a ^ (ζ * d) := by
    intro d hd
    rw [lemmaD_mul hpos hmono (fun d hd d' hd' => hδ d d' hd hd') d hd, hδ1, Real.rpow_mul ha.le]
  have hγ : a ^ ζ ≠ 1 := rpow_ne_one_of ha ha1 hζ.ne'
  have hw : ∀ d, 0 ≤ d → ∀ d', 0 ≤ d' → c (d + d') = c d + (a ^ ζ) ^ d * c d' := by
    intro d hd d' hd'
    rw [hc d d' hd hd', hδd d hd, Real.rpow_mul ha.le]
  intro d hd
  refine ⟨hδd d hd, ?_⟩
  rw [lemmaD hγ hw d hd, hc1, one_mul, Real.rpow_mul ha.le]

/-- **The case `a = 1`**: with (a) and (b) for `a = 1`, `δ > 0` monotone or antitone and `c`
monotone on `[0, ∞)`, `δ(d) = 1` and `c(d) = d` for `d ≥ 0` (the limit of D-t at `a = 1`).

* `d`: the wait
* `c`, `δ`: as in `durRule` (implicit)
* `ζ`: the exponent (implicit)
* `hpos`: `δ > 0` on `[0, ∞)`
* `hmono`: `δ` is monotone or antitone on `[0, ∞)`
* `hcm`: `c` is monotone on `[0, ∞)`
* `hS`: (a)
* `hU`: (b) with `a = 1`

The result is `δ d = 1 ∧ c d = d` for `d ≥ 0`. -/
theorem durationCount_one {c δ : ℝ → ℝ} {ζ : ℝ} (hpos : ∀ d, 0 ≤ d → 0 < δ d)
    (hmono : MonotoneOn δ (Ici 0) ∨ AntitoneOn δ (Ici 0)) (hcm : MonotoneOn c (Ici 0))
    (hS : AxiomG3Split (durRule c δ ζ)) (hU : AxiomG3Unit (durRule c δ ζ) 1 ζ) :
    ∀ d, 0 ≤ d → δ d = 1 ∧ c d = d := by
  obtain ⟨hc1, hδ1, hc, hδ⟩ := durRule_equations hS hU
  have hδd : ∀ d, 0 ≤ d → δ d = 1 := by
    intro d hd
    rw [lemmaD_mul hpos hmono (fun d hd d' hd' => hδ d d' hd hd') d hd, hδ1, Real.one_rpow,
      Real.one_rpow]
  intro d hd
  refine ⟨hδd d hd, ?_⟩
  have hadd : ∀ x, 0 ≤ x → ∀ y, 0 ≤ y → c (x + y) = c x + c y := fun x hx y hy => by
    rw [hc x y hx hy, hδd x hx, one_mul]
  rw [additive_monotoneOn_linear hcm hadd d hd, hc1, one_mul]

/-- **D-t meets (a)**, for `a > 0` with `a^ζ ≠ 1`.

* `a`, `ζ`: the discount and the exponent (implicit)
* `ha`: `0 < a`
* `hγ`: `a ^ ζ ≠ 1`

The result is `AxiomG3Split (dtRule a ζ)`. -/
theorem dtRule_split {a ζ : ℝ} (ha : 0 < a) (hγ : a ^ ζ ≠ 1) : AxiomG3Split (dtRule a ζ) := by
  intro d₁ d₂ _ _ m _
  have h1 : (1 : ℝ) - a ^ ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  simp only [dtRule, durRule, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
    Multiset.sum_zero, Real.one_rpow, add_zero, one_mul]
  rw [mul_add, Real.rpow_add ha]
  field_simp
  ring

/-- **D-t meets (b)**: at the wait 1 it is N2, for `0 < a` with `a^ζ ≠ 1`.

* `a`, `ζ`: the discount and the exponent (implicit)
* `ha`: `0 < a`
* `hγ`: `a ^ ζ ≠ 1`

The result is `AxiomG3Unit (dtRule a ζ) a ζ`. -/
theorem dtRule_unit {a ζ : ℝ} (ha : 0 < a) (hγ : a ^ ζ ≠ 1) : AxiomG3Unit (dtRule a ζ) a ζ := by
  intro m hm
  have h1 : (1 : ℝ) - a ^ ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  simp only [dtRule, durRule, n2Rule, mul_one, div_self h1]
  congr 1
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
  rw [Real.mul_rpow ha.le (hm p hp).1]
  ring

/-- **D-t meets (c)**: `c(0) = 0` and `δ(0) = 1`.

* `a`, `ζ`: the discount and the exponent

The result is `AxiomG3Zero (dtRule a ζ)`. -/
theorem dtRule_zero (a ζ : ℝ) : AxiomG3Zero (dtRule a ζ) := by
  intro x _
  simp [dtRule, durRule]

/-- **The per-state reading meets (b)**, for `a ≥ 0`.

* `a`, `ζ`: the discount and the exponent (implicit)
* `ha`: `0 ≤ a`

The result is `AxiomG3Unit (perStateRule a ζ) a ζ`. -/
theorem perStateRule_unit {a ζ : ℝ} (ha : 0 ≤ a) : AxiomG3Unit (perStateRule a ζ) a ζ := by
  intro m hm
  simp only [perStateRule, durRule, n2Rule, mul_one]
  congr 1
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
  rw [Real.mul_rpow ha (hm p hp).1]
  ring

/-- **The per-state reading fails (a)**: the split of a wait adds the goal of the copy; at the
waits `0 + 0` without successors the counts are `1` and `1 + a^0 = 2`.

* `a`, `ζ`: the discount and the exponent

The result is `¬ AxiomG3Split (perStateRule a ζ)`. -/
theorem not_perStateRule_split (a ζ : ℝ) : ¬ AxiomG3Split (perStateRule a ζ) := by
  intro h
  have := h 0 0 le_rfl le_rfl 0 (pairsIn_zero_one le_rfl).1
  simp only [perStateRule, durRule, Multiset.map_zero, Multiset.sum_zero, mul_zero, add_zero,
    Multiset.map_cons, Multiset.sum_cons, Real.one_rpow, mul_one] at this
  norm_num at this

/-- **The per-state reading fails (c)**: an inserted event of duration 0 adds its own goal,
`1 + x ≠ x`.

* `a`, `ζ`: the discount and the exponent

The result is `¬ AxiomG3Zero (perStateRule a ζ)`. -/
theorem not_perStateRule_zero (a ζ : ℝ) : ¬ AxiomG3Zero (perStateRule a ζ) := by
  intro h
  have := h 0 le_rfl
  simp [perStateRule, durRule] at this

/-- **D-t and the per-state reading differ** (the note's Section 5.3, second reading): their
discounts agree, and their own terms are `c(d)` and 1, so at a state with the wait `d` and any
pairs their counts agree exactly at `d = 1`, for `0 < a ≠ 1` and `ζ ≠ 0`.

* `a`, `ζ`: the discount and the exponent (implicit)
* `ha`: `0 < a`
* `ha1`: `a ≠ 1`
* `hζ`: `ζ ≠ 0`
* `d`: the wait
* `m`: the pairs of the successors

The result is `dtRule a ζ d m = perStateRule a ζ d m ↔ d = 1`. -/
theorem dtRule_ne_perStateRule {a ζ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hζ : ζ ≠ 0) (d : ℝ)
    (m : Multiset (ℝ × ℝ)) : dtRule a ζ d m = perStateRule a ζ d m ↔ d = 1 := by
  have hγ := rpow_ne_one_of ha ha1 hζ
  have h1 : (1 : ℝ) - a ^ ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
  have hlog : Real.log a ≠ 0 := fun h => by
    rcases Real.log_eq_zero.1 h with h' | h' | h'
    · linarith
    · exact ha1 h'
    · linarith
  simp only [dtRule, perStateRule, durRule, add_left_inj]
  constructor
  · intro h
    rw [div_eq_one_iff_eq h1] at h
    have h' : a ^ (ζ * d) = a ^ (ζ * 1) := by rw [mul_one]; linarith
    have := congrArg Real.log h'
    rw [Real.log_rpow ha, Real.log_rpow ha] at this
    have := mul_right_cancel₀ hlog this
    exact mul_left_cancel₀ hζ this
  · rintro rfl
    rw [mul_one, div_self h1]

end SafeAgents

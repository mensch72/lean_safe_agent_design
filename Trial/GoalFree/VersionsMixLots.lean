import Trial.GoalFree.VersionsCoinAtLeast

/-!
# A lot between a free choice and one sure outcome

The simplest situation in which it matters what kind of mean a metric takes after a seen lot: with
the chance `c` the person may choose freely among `2^n` outcomes, otherwise one outcome is sure
(`luckyChoice`). Three metrics are read here: one for which a seen lot is worth the mean in bits
(`luckyChoice_bits`), one for which the numbers of options are averaged (`luckyChoice_options`), and
the two ends of the family between the version of the EMPO paper and `ζ` times the individual power
(`ends_axioms`). `Trial/GoalFree/VersionsMix.lean` uses this for a mix of the two ends.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {ζ r : ℝ}

/-! ### What the two ends are in one lot -/

/-- **A lot between a free choice among `2^n` outcomes and one sure outcome.**

* `c`: the chance of the free choice
* `n`: the number of bits of the free choice

The result is a situation. -/
noncomputable def luckyChoice (c : ℝ) (n : ℕ) : Situation :=
  lot (fun b : Bool => cond b c (1 - c)) fun b => cond b (copies (freeChoice Bool) n) (sure 1 0)

/-- both sides of this lot have a positive chance, and the chances add up to 1.

* `h0`, `h1`: the chance lies strictly between 0 and 1
* `c`: the chance (implicit)

The result is the conjunction. -/
theorem luckyChoice_lot {c : ℝ} (h0 : 0 < c) (h1 : c < 1) :
    (∀ b : Bool, 0 < cond b c (1 - c)) ∧ ∑ b : Bool, cond b c (1 - c) = 1 := by
  refine ⟨fun b => ?_, by rw [Fintype.sum_bool]; exact add_sub_cancel _ _⟩
  cases b
  · exact sub_pos.2 h1
  · exact h0

/-- both sides of this lot are situations with their laws.

* `n`: the number of bits of the free choice
* `b`: the side: the free choice, or nothing to choose

The result is the statement for both sides. -/
theorem luckyChoice_sides (n : ℕ) :
    ∀ b : Bool, (cond b (copies (freeChoice Bool) n) (sure 1 0)).Ok :=
  ok_cond (ok_copies (ok_freeChoice Bool) n) (ok_sure one_pos le_rfl)

/-- this lot is a situation with its laws.

* `h0`, `h1`: the chance lies strictly between 0 and 1
* `n`: the number of bits of the free choice
* `c`: the chance (implicit)

The result is the statement. -/
theorem ok_luckyChoice {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (n : ℕ) : (luckyChoice c n).Ok :=
  ok_lot (luckyChoice_lot h0 h1).1 (luckyChoice_lot h0 h1).2 (luckyChoice_sides n)

/-- the value of this lot if the metric takes the mean in bits.

* `hX`, `ho`: the four shared axioms; options add up
* `hb`: after a seen lot the metric is the mean, in bits
* `h0`, `h1`: the chance lies strictly between 0 and 1
* `n`: the number of bits of the free choice
* `X`: the metric (implicit)
* `c`: the chance (implicit)

The result is the equation. -/
theorem luckyChoice_bits (hX : AxiomsShared X) (ho : AxiomOptionsAdd X) (hb : AxiomSeenLotBits X)
    {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (n : ℕ) : X (luckyChoice c n) = c * n := by
  rw [luckyChoice, hb Bool _ _ (luckyChoice_lot h0 h1).1 (luckyChoice_lot h0 h1).2
    (luckyChoice_sides n), Fintype.sum_bool]
  show c * X (copies (freeChoice Bool) n) + (1 - c) * X (sure 1 0) = _
  rw [copies_power hX (ok_freeChoice Bool), freeChoice_bool hX ho, sureWorld_of hX]
  ring

/-- the value of this lot if the metric takes the plain mean of the numbers of options.

* `hX`, `ho`: the four shared axioms; options add up
* `hm`: after a seen lot the metric takes the plain mean of the numbers of options
* `h0`, `h1`: the chance lies strictly between 0 and 1
* `n`: the number of bits of the free choice
* `X`: the metric (implicit)
* `c`: the chance (implicit)

The result is the equation. -/
theorem luckyChoice_options (hX : AxiomsShared X) (ho : AxiomOptionsAdd X)
    (hm : AxiomSeenLotOptions X) {c : ℝ} (h0 : 0 < c) (h1 : c < 1) (n : ℕ) :
    (2 : ℝ) ^ X (luckyChoice c n) = c * 2 ^ n + (1 - c) := by
  rw [luckyChoice, hm Bool _ _ (luckyChoice_lot h0 h1).1 (luckyChoice_lot h0 h1).2
    (luckyChoice_sides n), Fintype.sum_bool]
  show c * (2 : ℝ) ^ X (copies (freeChoice Bool) n) + (1 - c) * 2 ^ X (sure 1 0) = _
  rw [copies_power hX (ok_freeChoice Bool), freeChoice_bool hX ho, sureWorld_of hX, mul_one,
    Real.rpow_natCast, Real.rpow_zero, mul_one]

/-- what the two ends satisfy.

* `hζ`, `hr`: `ζ ≥ 1`, `r ≥ 0`
* `ζ`, `r`: the two numbers (implicit)

The result: `ζ` times the individual power meets the option axioms, the shared axioms and takes the
plain mean of the options; the version of the EMPO paper meets the option axioms, the shared axioms
and takes the mean in bits. -/
theorem ends_axioms (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    (OptionAxioms (fun S => ζ * power ζ r S) ∧ AxiomsShared (fun S => ζ * power ζ r S) ∧
      AxiomSeenLotOptions fun S => ζ * power ζ r S) ∧
    (OptionAxioms (regKlyubin ζ r) ∧ AxiomsShared (regKlyubin ζ r) ∧
      AxiomSeenLotBits (regKlyubin ζ r)) := by
  obtain ⟨hA, hA2⟩ := (optionsMean_iff _).2 ⟨ζ, r, hζ, hr, fun _ _ => rfl⟩
  have hB := regAxioms_regKlyubin hζ hr
  exact ⟨⟨hA, hA.shared_of_mean hA2, hA2⟩, optionAxioms_regKlyubin hζ hr, hB.shared,
    hB.seenLotBits⟩

end GoalFree

end SafeAgents

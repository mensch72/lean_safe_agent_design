import SafeAgents.Power.Axioms.CountSMCherry
import Trial.Power.CountSMCounts

/-!
# Trial: The count on models with durations: the axioms leave one count

The characterisation of step G3 (`notes/phase-a-g-semimarkov.md`, Section 5.3) on models, in
full: `Trial/Power/CountSMFirst.lean` gives the functions `c`, `δ` of the shape; here the
exponent of the shape and the equality of the count with D-t follow.

* **Unit waits** (`shape_unit_values`): a count with a shape that is N2 with `a`, `ζ` at unit
  waits has `c(1) = 1` and `δ(1) = a^ζ` (the chain of four states).
* **The exponent** (`shape_exponent`): its exponent of the aim probabilities is `ζ`: in the
  cherry with the aim probabilities ½ and unit waits the shape gives `1 + a^ζ · 2 (½)^ζ'` and N2
  gives `1 + 2 (a/2)^ζ`.
* **The count is D-t** `FirstTheoremCountSMFull` (`firstTheoremCountSMFull`): compatibility with
  G1, the shape with `δ > 0` monotone or antitone, and the split of a wait, on the domain with
  terminal waits 1, give `a > 0` with: the exponent of the shape is positive, the count is N2
  with `a` and that exponent at unit waits, and on every model of the domain the count is
  `dtCount` (for `a ≠ 1`) or `dtCountOne` (for `a = 1` and `c` monotone).

**Status**: every claim here is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set

/-- **the unit values of a shape**: a count with the shape `c(d) + δ(d) Σ q^ζ' V(c)` that is N2
with `a`, `ζ` at unit waits has `c(1) = 1` and `δ(1) = a^ζ` (the last two states of the chain of
four states with unit waits).

* `V`: the count (implicit)
* `c`, `δ`, `ζ'`: the shape (implicit)
* `a`, `ζ`: the discount per step and the exponent of N2 (implicit)
* `hU`: `AxiomG3UnitSM V a ζ`
* `hSh`: the shape on the domain with terminal waits 1

The result is `c 1 = 1 ∧ δ 1 = a ^ ζ`. -/
theorem shape_unit_values {V : SMCountObject ℝ} {c δ : ℝ → ℝ} {ζ' a ζ : ℝ}
    (hU : AxiomG3UnitSM V a ζ) (hSh : G3ShapeWith V durDagDomainT c δ ζ') :
    c 1 = 1 ∧ δ 1 = a ^ ζ := by
  obtain ⟨e3, e2, -, -⟩ := chain4_vals hSh (d := fun _ => 1) (fun _ => zero_le_one) rfl
  have u3 : V.val (SemiMarkovModel.ofRound chain4Model) unitPolicy 0 3 = 1 :=
    (hU chain4Model unitPolicy 0 3 chain4_adm).trans (chain4_n2_three a ζ)
  have u2 : V.val (SemiMarkovModel.ofRound chain4Model) unitPolicy 0 2 = 1 + a ^ ζ :=
    (hU chain4Model unitPolicy 0 2 chain4_adm).trans (chain4_n2_two a ζ)
  have hc1 : c 1 = 1 := e3.symm.trans u3
  refine ⟨hc1, ?_⟩
  have e : V.val (SemiMarkovModel.ofRound chain4Model) unitPolicy 0 2 =
      c 1 + δ 1 * V.val (SemiMarkovModel.ofRound chain4Model) unitPolicy 0 3 := e2
  rw [u2, u3, hc1] at e
  linarith

/-- **the exponent of a shape is the exponent of N2**: a count with the shape
`c(d) + δ(d) Σ q^ζ' V(c)` that is N2 with `a > 0` and `ζ` at unit waits has `ζ' = ζ` (the cherry
with the aim probabilities ½ and unit waits).

* `V`: the count (implicit)
* `c`, `δ`, `ζ'`: the shape (implicit)
* `a`, `ζ`: the discount per step and the exponent of N2 (implicit)
* `ha`: `0 < a`
* `hU`: `AxiomG3UnitSM V a ζ`
* `hSh`: the shape on the domain with terminal waits 1

The result is `ζ' = ζ`. -/
theorem shape_exponent {V : SMCountObject ℝ} {c δ : ℝ → ℝ} {ζ' a ζ : ℝ} (ha : 0 < a)
    (hU : AxiomG3UnitSM V a ζ) (hSh : G3ShapeWith V durDagDomainT c δ ζ') : ζ' = ζ := by
  obtain ⟨hc1, hδ1⟩ := shape_unit_values hU hSh
  have hD : durDagDomainT cherryHalf (fun _ => (1 : ℝ)) :=
    ⟨cherryHalf_singletonDag, fun _ => zero_le_one, fun _ _ => rfl⟩
  have hrec : ∀ i : Fin 3, CountRecD V durDagDomainT 1
      (durPairs V cherryHalf (fun _ => 1) unitPolicy 0 i)
      (V.val (SemiMarkovModel.ofDur cherryHalf fun _ => 1) unitPolicy 0 i) :=
    fun i => ⟨1, Fin 3, Unit, TreeAct (Fin 3), Fin 3, cherryHalf, fun _ => 1, unitPolicy, 0, i,
      hD, cherryHalf_policy, rfl, rfl, rfl⟩
  have r0 := hSh _ _ _ (hrec 0)
  have r1 := hSh _ _ _ (hrec 1)
  have r2 := hSh _ _ _ (hrec 2)
  have p0 : durPairs V cherryHalf (fun _ => 1) unitPolicy 0 0 =
      (1 / 2, V.val (SemiMarkovModel.ofDur cherryHalf fun _ => 1) unitPolicy 0 1) ::ₘ
        (1 / 2, V.val (SemiMarkovModel.ofDur cherryHalf fun _ => 1) unitPolicy 0 2) ::ₘ 0 :=
    cherryHalf_pairs_root (V.val (SemiMarkovModel.ofDur cherryHalf fun _ => 1) unitPolicy 0)
  have p1 : durPairs V cherryHalf (fun _ => 1) unitPolicy 0 1 = 0 :=
    (cherryHalf_pairs_leaf (V.val (SemiMarkovModel.ofDur cherryHalf fun _ => 1) unitPolicy 0)).1
  have p2 : durPairs V cherryHalf (fun _ => 1) unitPolicy 0 2 = 0 :=
    (cherryHalf_pairs_leaf (V.val (SemiMarkovModel.ofDur cherryHalf fun _ => 1) unitPolicy 0)).2
  rw [p1] at r1
  rw [p2] at r2
  rw [p0, r1, r2] at r0
  simp only [durRule, Multiset.map_zero, Multiset.sum_zero, mul_zero, add_zero,
    Multiset.map_cons, Multiset.sum_cons, hc1, hδ1, mul_one] at r0
  have n0 : V.val (SemiMarkovModel.ofRound cherryHalf) unitPolicy 0 0 =
      1 + ((a * (1 / 2)) ^ ζ + (a * (1 / 2)) ^ ζ) :=
    (hU cherryHalf unitPolicy 0 0 cherryHalf_adm).trans (cherryHalf_n2_root a ζ)
  have e : (1 : ℝ) + a ^ ζ * ((1 / 2) ^ ζ' + (1 / 2) ^ ζ') =
      1 + ((a * (1 / 2)) ^ ζ + (a * (1 / 2)) ^ ζ) := r0.symm.trans n0
  exact exponent_eq_of_half ha (add_left_cancel e)

/-- **The count of G3 on models is D-t** (step G3, the note's Section 5.3, on SemiMarkov models
with durations): a count that is compatible with G1 on the models of the Round domain, has the
shape `c(d) + δ(d) Σ q^ζ V(c)` with `δ > 0` monotone or antitone, and meets the split of a wait,
all on the domain in which terminal states have the wait 1, has `ζ > 0` and, for some `a > 0`:
it is N2 with `a`, `ζ` at unit waits; for `a ≠ 1` it is `dtCount a ζ` on every model of the
domain; for `a = 1` and `c` monotone it is `dtCountOne ζ` there.

**Status**: proved in Lean (`firstTheoremCountSMFull`).

The result is the proposition. -/
def FirstTheoremCountSMFull : Prop :=
  ∀ (V : SMCountObject ℝ) (c δ : ℝ → ℝ) (ζ : ℝ), AxiomG3CompatSM V →
    (∀ d, 0 ≤ d → 0 < δ d) → (MonotoneOn δ (Ici 0) ∨ AntitoneOn δ (Ici 0)) →
    G3ShapeWith V durDagDomainT c δ ζ → AxiomG3SplitSM V durDagDomainT →
    ∃ a : ℝ, 0 < a ∧ 0 < ζ ∧ AxiomG3UnitSM V a ζ ∧
      (a ≠ 1 → ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ)
        (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), durDagDomainT M d →
        IsPolicy M.robotMenu πr →
        V.val (SemiMarkovModel.ofDur M d) πr h s =
          (dtCount a ζ).val (SemiMarkovModel.ofDur M d) πr h s) ∧
      (a = 1 → MonotoneOn c (Ici 0) → ∀ {n : ℕ} {St Ar Ah Γ : Type}
        (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n)
        (s : St), durDagDomainT M d → IsPolicy M.robotMenu πr →
        V.val (SemiMarkovModel.ofDur M d) πr h s =
          (dtCountOne ζ).val (SemiMarkovModel.ofDur M d) πr h s)

/-- `FirstTheoremCountSMFull` holds: `firstTheoremCountSMT` gives `a`, the exponent of N2 and
the functions `c`, `δ`; `shape_exponent` identifies the exponent of the shape with that of N2;
`eq_durShapeCount_of_shape` gives the equality of the counts.

The result is `FirstTheoremCountSMFull`. -/
theorem firstTheoremCountSMFull : FirstTheoremCountSMFull := by
  intro V c δ ζ' hC hpos hmono hSh hSp
  obtain ⟨a, ζ, ha, hζ, hU, hδ, hc, hc1⟩ :=
    firstTheoremCountSMT V c δ ζ' hC hpos hmono hSh hSp
  obtain rfl : ζ' = ζ := shape_exponent ha hU hSh
  refine ⟨a, ha, hζ, hU, fun ha1 => ?_, fun ha1 hcm => ?_⟩
  · intro n St Ar Ah Γ M d πr h s hD hπ
    exact eq_durShapeCount_of_shape (c' := fun d => (1 - a ^ (ζ' * d)) / (1 - a ^ ζ'))
      (δ' := fun d => a ^ (ζ' * d)) hSh (fun w hw => hc ha1 w hw) (fun w hw => hδ w hw)
      hD hπ h s
  · intro n St Ar Ah Γ M d πr h s hD hπ
    exact eq_durShapeCount_of_shape (c' := fun d => d) (δ' := fun _ => 1) hSh
      (fun w hw => hc1 ha1 hcm w hw) (fun w hw => by rw [hδ w hw, ha1, Real.one_rpow])
      hD hπ h s

end SafeAgents

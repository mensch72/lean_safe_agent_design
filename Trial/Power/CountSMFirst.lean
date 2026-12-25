import SafeAgents.Power.Axioms.CountSMChain
import Trial.Power.CountSM

/-!
# Trial: step G3 of the bridge on SemiMarkov models with durations: the characterisation

The split of a wait gives D-t on models (`notes/phase-a-g-semimarkov.md`, Section 5.3), with the
statements of `Trial/Power/CountSM.lean`.

* **The chain with durations**: the chain `0 → 1 → 2 → 3` (`chain4Model`) with the waits
  `x`, `y`, `z`, `1` (`dur4`) lies in the domain with terminal waits 1 and realises, for a count
  with the shape, a state of wait `z` before a successor of count `c(1)`, and two states before
  it (`chain4_rec`, `chain4_vals`, `chain4_recs`).
* **The characterisation** `FirstTheoremCountSMT` (`firstTheoremCountSMT`): compatibility, the
  shape with `δ > 0` monotone or antitone, and the split, all on the domain with terminal waits
  1, give N2 with some `a, ζ > 0` at unit waits, `δ(d) = a^(ζd)` and, for `a ≠ 1`,
  `c(d) = (1 − a^(ζd))/(1 − a^ζ)`: D-t; for `a = 1` and `c` monotone, `c(d) = d`. The split is
  read before a successor of count 1 and before one of count `1 + a^ζ`.
* `FirstTheoremCountSM` (`firstTheoremCountSM`): the same on 𝒟₃, where the axioms say more.

**Status**: every claim here is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set

/-! ### The chain of four states with durations -/

/-- the durations `x`, `y`, `z`, `1` of the four states of the chain.

* `x`, `y`, `z`: the waits of the states `0`, `1`, `2`
* `i`: the state

The result is the wait of the state `i` (1 at the terminal state `3`). -/
noncomputable def dur4 (x y z : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then x else if i = 1 then y else if i = 2 then z else 1

/-- the values of `dur4` at the four states.

* `x`, `y`, `z`: the waits of the states `0`, `1`, `2`

The result is the four values `x`, `y`, `z`, `1`. -/
theorem dur4_val (x y z : ℝ) :
    dur4 x y z 0 = x ∧ dur4 x y z 1 = y ∧ dur4 x y z 2 = z ∧ dur4 x y z 3 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- the values of `dur4` are at least 0 if the three waits are.

* `x`, `y`, `z`: the waits (implicit)
* `hx`, `hy`, `hz`: they are at least 0
* `i`: the state

The result is `0 ≤ dur4 x y z i`. -/
theorem dur4_nonneg {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (i : Fin 4) :
    0 ≤ dur4 x y z i := by
  unfold dur4
  split_ifs
  · exact hx
  · exact hy
  · exact hz
  · exact zero_le_one

/-- the chain with durations at least 0 and the wait 1 at its terminal state realises, at each
state, its wait, its pairs and its count, on the domain with terminal waits 1.

* `V`: the count
* `d`: the durations (implicit)
* `hd`: `0 ≤ d i` for every `i`
* `hd3`: `d 3 = 1`
* `i`: the state

The result is `CountRecD` of the wait `d i`, the pairs and the count of `i`. -/
theorem chain4_rec (V : SMCountObject ℝ) {d : Fin 4 → ℝ} (hd : ∀ i, 0 ≤ d i) (hd3 : d 3 = 1)
    (i : Fin 4) :
    CountRecD V durDagDomainT (d i) (durPairs V chain4Model d unitPolicy 0 i)
      (V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0 i) :=
  ⟨1, Fin 4, Unit, TreeAct (Fin 4), Fin 4, chain4Model, d, unitPolicy, 0, i,
    ⟨chain4_singletonDag, hd, fun s hs => by rw [chain4_terminal hs]; exact hd3⟩, chain4_policy,
    rfl, rfl, rfl⟩

/-- the pairs of the successors in the chain with durations: none at `3`, and the next state,
reached surely, elsewhere.

* `V`: the count
* `d`: the durations

The result is the four multisets of pairs. -/
theorem chain4_durPairs (V : SMCountObject ℝ) (d : Fin 4 → ℝ) :
    durPairs V chain4Model d unitPolicy 0 3 = 0 ∧
    durPairs V chain4Model d unitPolicy 0 2 =
      (1, V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0 3) ::ₘ 0 ∧
    durPairs V chain4Model d unitPolicy 0 1 =
      (1, V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0 2) ::ₘ 0 ∧
    durPairs V chain4Model d unitPolicy 0 0 =
      (1, V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0 1) ::ₘ 0 :=
  ⟨chain4_pairs_three (V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0),
    chain4_pairs_two (V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0),
    chain4_pairs_one (V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0),
    chain4_pairs_zero (V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0)⟩

/-- **the counts along the chain**, for a count with the shape `c(d) + δ(d) Σ q^ζ x`: `c(1)` at
the terminal state, and `c(d i) + δ(d i)` times the count of the next state elsewhere.

* `V`: the count (implicit)
* `c`, `δ`, `ζ`: the shape (implicit)
* `hSh`: the shape on the domain with terminal waits 1
* `d`: the durations (implicit)
* `hd`: `0 ≤ d i` for every `i`
* `hd3`: `d 3 = 1`

The result is the four equations. -/
theorem chain4_vals {V : SMCountObject ℝ} {c δ : ℝ → ℝ} {ζ : ℝ}
    (hSh : G3ShapeWith V durDagDomainT c δ ζ) {d : Fin 4 → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hd3 : d 3 = 1) :
    V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0 3 = c 1 ∧
    V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0 2 =
      c (d 2) + δ (d 2) * V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0 3 ∧
    V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0 1 =
      c (d 1) + δ (d 1) * V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0 2 ∧
    V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0 0 =
      c (d 0) + δ (d 0) * V.val (SemiMarkovModel.ofDur chain4Model d) unitPolicy 0 1 := by
  obtain ⟨p3, p2, p1, p0⟩ := chain4_durPairs V d
  have r3 := hSh _ _ _ (chain4_rec V hd hd3 3)
  have r2 := hSh _ _ _ (chain4_rec V hd hd3 2)
  have r1 := hSh _ _ _ (chain4_rec V hd hd3 1)
  have r0 := hSh _ _ _ (chain4_rec V hd hd3 0)
  rw [p3] at r3
  rw [p2] at r2
  rw [p1] at r1
  rw [p0] at r0
  simp only [durRule, Multiset.map_zero, Multiset.sum_zero, mul_zero, add_zero,
    Multiset.map_cons, Multiset.sum_cons, Real.one_rpow, one_mul] at r3 r2 r1 r0
  rw [hd3] at r3
  exact ⟨r3, r2, r1, r0⟩

/-- **the realisations of the chain with the waits `x`, `y`, `z`, `1`**, for a count with the
shape: the state `2` has the wait `z`, a successor of count `c(1)` reached surely, and the count
`c(z) + δ(z) c(1)`; the states `1` and `0` stand before it in the same way.

* `V`: the count (implicit)
* `c`, `δ`, `ζ`: the shape (implicit)
* `hSh`: the shape on the domain with terminal waits 1
* `x`, `y`, `z`: the waits of the states `0`, `1`, `2` (implicit)
* `hx`, `hy`, `hz`: they are at least 0

The result is the three realisations. -/
theorem chain4_recs {V : SMCountObject ℝ} {c δ : ℝ → ℝ} {ζ : ℝ}
    (hSh : G3ShapeWith V durDagDomainT c δ ζ) {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) :
    CountRecD V durDagDomainT z ((1, c 1) ::ₘ 0) (c z + δ z * c 1) ∧
    CountRecD V durDagDomainT y ((1, c z + δ z * c 1) ::ₘ 0)
      (c y + δ y * (c z + δ z * c 1)) ∧
    CountRecD V durDagDomainT x ((1, c y + δ y * (c z + δ z * c 1)) ::ₘ 0)
      (c x + δ x * (c y + δ y * (c z + δ z * c 1))) := by
  obtain ⟨d0, d1, d2, d3⟩ := dur4_val x y z
  have hd : ∀ i, 0 ≤ dur4 x y z i := dur4_nonneg hx hy hz
  obtain ⟨p3, p2, p1, p0⟩ := chain4_durPairs V (dur4 x y z)
  obtain ⟨e3, e2, e1, e0⟩ := chain4_vals hSh hd d3
  have r2 := chain4_rec V hd d3 2
  have r1 := chain4_rec V hd d3 1
  have r0 := chain4_rec V hd d3 0
  rw [p2, e2, e3, d2] at r2
  rw [p1, e1, e2, e3, d1, d2] at r1
  rw [p0, e0, e1, e2, e3, d0, d1, d2] at r0
  exact ⟨r2, r1, r0⟩

/-! ### The characterisation -/

/-- **The split of a wait gives D-t on models, with terminal waits 1** (step G3, the note's
Section 5.3, on SemiMarkov models with durations): a count that is compatible with G1 on the
models of the Round domain, has the shape `c(d) + δ(d) Σ q^ζ V(c)` with `δ > 0` monotone or
antitone, and meets the split of a wait, all on the domain in which terminal states have the
wait 1, is N2 with some `a, ζ > 0` at unit waits and has `δ(d) = a^(ζd)`; for `a ≠ 1`,
`c(d) = (1 − a^(ζd))/(1 − a^ζ)`; for `a = 1` and `c` monotone, `c(d) = d`.

**Status**: proved in Lean (`firstTheoremCountSMT`).

The result is the proposition. -/
def FirstTheoremCountSMT : Prop :=
  ∀ (V : SMCountObject ℝ) (c δ : ℝ → ℝ) (ζ' : ℝ), AxiomG3CompatSM V →
    (∀ d, 0 ≤ d → 0 < δ d) → (MonotoneOn δ (Ici 0) ∨ AntitoneOn δ (Ici 0)) →
    G3ShapeWith V durDagDomainT c δ ζ' → AxiomG3SplitSM V durDagDomainT →
    ∃ a ζ : ℝ, 0 < a ∧ 0 < ζ ∧ AxiomG3UnitSM V a ζ ∧ (∀ d, 0 ≤ d → δ d = a ^ (ζ * d)) ∧
      (a ≠ 1 → ∀ d, 0 ≤ d → c d = (1 - a ^ (ζ * d)) / (1 - a ^ ζ)) ∧
      (a = 1 → MonotoneOn c (Ici 0) → ∀ d, 0 ≤ d → c d = d)

/-- `FirstTheoremCountSMT` holds: the count of G1 is N2 (`firstTheoremCountGraphN2`); the chain
with unit waits gives `c(1) = 1` and `δ(1) = a^ζ`; the split, read in chains with the waits
`(0, 0, d₁ + d₂, 1)` and `(0, d₁, d₂, 1)`, and with `(0, d₁ + d₂, 1, 1)` and `(d₁, d₂, 1, 1)`,
gives the two equations of `durEquations_of_chain` with `y = 1 + a^ζ`; then
`dt_cases_of_equations`.

The result is `FirstTheoremCountSMT`. -/
theorem firstTheoremCountSMT : FirstTheoremCountSMT := by
  intro V c δ ζ' hC hpos hmono hSh hSp
  obtain ⟨V₁, ⟨h0, h1, h2, h3, h4, h5, h6⟩, hV₁⟩ := hC
  obtain ⟨a, ζ, ha, hζ, hN⟩ := firstTheoremCountGraphN2 V₁ h0 h1 h2 h3 h4 h5 h6
  have hU : AxiomG3UnitSM V a ζ := fun M πr h s hA =>
    (hV₁ M πr h s hA).trans (hN M πr h s hA)
  refine ⟨a, ζ, ha, hζ, hU, ?_⟩
  -- the chain with unit waits
  obtain ⟨e3, e2, -, -⟩ := chain4_vals hSh (d := fun _ => 1) (fun _ => zero_le_one) rfl
  have u3 : V.val (SemiMarkovModel.ofRound chain4Model) unitPolicy 0 3 = 1 :=
    (hU chain4Model unitPolicy 0 3 chain4_adm).trans (chain4_n2_three a ζ)
  have u2 : V.val (SemiMarkovModel.ofRound chain4Model) unitPolicy 0 2 = 1 + a ^ ζ :=
    (hU chain4Model unitPolicy 0 2 chain4_adm).trans (chain4_n2_two a ζ)
  have hc1 : c 1 = 1 := e3.symm.trans u3
  have hδ1 : δ 1 = a ^ ζ := by
    have e : V.val (SemiMarkovModel.ofRound chain4Model) unitPolicy 0 2 =
        c 1 + δ 1 * V.val (SemiMarkovModel.ofRound chain4Model) unitPolicy 0 3 := e2
    rw [u2, u3, hc1] at e
    linarith
  -- the split before a successor of count 1
  have E1 : ∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ →
      c (d₁ + d₂) + δ (d₁ + d₂) * 1 = c d₁ + δ d₁ * (c d₂ + δ d₂ * 1) := by
    intro d₁ d₂ h₁ h₂
    obtain ⟨A, -, -⟩ := chain4_recs hSh (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (add_nonneg h₁ h₂)
    obtain ⟨B2, B1, -⟩ := chain4_recs hSh (le_refl (0 : ℝ)) h₁ h₂
    have key := hSp d₁ d₂ _ _ _ _ A B2 B1
    rw [hc1] at key
    exact key
  -- the split before a successor of count `1 + a^ζ`
  have E2 : ∀ d₁ d₂, 0 ≤ d₁ → 0 ≤ d₂ → c (d₁ + d₂) + δ (d₁ + d₂) * (1 + a ^ ζ * 1) =
      c d₁ + δ d₁ * (c d₂ + δ d₂ * (1 + a ^ ζ * 1)) := by
    intro d₁ d₂ h₁ h₂
    obtain ⟨-, A, -⟩ := chain4_recs hSh (le_refl (0 : ℝ)) (add_nonneg h₁ h₂) zero_le_one
    obtain ⟨-, B1, B0⟩ := chain4_recs hSh h₁ h₂ zero_le_one
    have key := hSp d₁ d₂ _ _ _ _ A B1 B0
    rw [hc1, hδ1] at key
    exact key
  have hy : 1 + a ^ ζ * 1 ≠ 1 := by
    have := Real.rpow_pos_of_pos ha ζ
    intro h
    linarith
  obtain ⟨hδ, hc⟩ := durEquations_of_chain hy E1 E2
  exact dt_cases_of_equations ha hζ hpos hmono hc1 hδ1 hc hδ

/-- **The split of a wait gives D-t on models, on 𝒟₃**: `FirstTheoremCountSMT` with the shape
and the split read on all of 𝒟₃ (terminal states with any wait at least 0).

**Status**: proved in Lean (`firstTheoremCountSM`).

The result is the proposition. -/
def FirstTheoremCountSM : Prop :=
  ∀ (V : SMCountObject ℝ) (c δ : ℝ → ℝ) (ζ' : ℝ), AxiomG3CompatSM V →
    (∀ d, 0 ≤ d → 0 < δ d) → (MonotoneOn δ (Ici 0) ∨ AntitoneOn δ (Ici 0)) →
    G3ShapeWith V durDagDomain c δ ζ' → AxiomG3SplitSM V durDagDomain →
    ∃ a ζ : ℝ, 0 < a ∧ 0 < ζ ∧ AxiomG3UnitSM V a ζ ∧ (∀ d, 0 ≤ d → δ d = a ^ (ζ * d)) ∧
      (a ≠ 1 → ∀ d, 0 ≤ d → c d = (1 - a ^ (ζ * d)) / (1 - a ^ ζ)) ∧
      (a = 1 → MonotoneOn c (Ici 0) → ∀ d, 0 ≤ d → c d = d)

/-- `FirstTheoremCountSM` holds: the shape and the split on 𝒟₃ give those on its part with
terminal waits 1 (`countRecD_mono`), and `firstTheoremCountSMT` applies.

The result is `FirstTheoremCountSM`. -/
theorem firstTheoremCountSM : FirstTheoremCountSM := by
  intro V c δ ζ' hC hpos hmono hSh hSp
  have hm : ∀ {w : ℝ} {m : Multiset (ℝ × ℝ)} {v : ℝ}, CountRecD V durDagDomainT w m v →
      CountRecD V durDagDomain w m v := fun hr => countRecD_mono (fun hD => durDagDomainT_sub hD) hr
  exact firstTheoremCountSMT V c δ ζ' hC hpos hmono (fun w m v hr => hSh w m v (hm hr))
    fun d₁ d₂ m v x v' r₁ r₂ r₃ => hSp d₁ d₂ m v x v' (hm r₁) (hm r₂) (hm r₃)

end SafeAgents

import SafeAgents.Power.Axioms.CountSMFold
import Trial.Power.CountSMFirst

/-!
# Trial: step G3 on SemiMarkov models: the counts with a wait as counts on models (wave 12)

The two readings of step G3 (`notes/phase-a-g-semimarkov.md`, Section 5.3) as counts on the
SemiMarkov domain as a type, with the statements of `Trial/Power/CountSM.lean`. The definitions
carry meaning and are for review (plan rule 37); the claims are proved.

* **The wait read from the model** (`SemiMarkovModel.durAt`, a device): the mean of the law of
  the wait of the round from a state. In a model with durations it is the duration
  (`durAt_ofDur`); for random waits (step G5) nothing is claimed.
* **The counts** `durShapeCount c δ ζ` (the recursion `V(s) = c(d) + δ(d) Σ q^ζ V(c)` over the
  successors, by the fold `RoundModel.stateVal`), **D-t** `dtCount a ζ`
  (`c(d) = (1 − a^(ζd))/(1 − a^ζ)`, `δ(d) = a^(ζd)`), its case `a = 1` `dtCountOne ζ`
  (`c(d) = d`, `δ = 1`), and **the per-state count** `perStateCount a ζ` (`c = 1`,
  `δ(d) = a^(ζd)`).
* **The recursion and the shape** (`durShapeCount_ofDur`, `durShapeCount_rec`,
  `durShapeCount_shape`): on 𝒟₃ the count has the shape with its own `c`, `δ`, `ζ`, so it meets
  REC with the wait (`axiomCN1D_of_shape`).
* **Unit waits** (`durShapeCount_unit`, `durShapeCount_compat`): with `c(1) = 1` and
  `δ(1) = a^ζ` the count is N2 on the models of the Round domain of 𝒟₁, so it is compatible with
  G1.
* **Uniqueness** (`eq_durShapeCount_of_shape`): a count with the shape on the domain with
  terminal waits 1 is `durShapeCount` there, for any `c'`, `δ'` that agree with `c`, `δ` on
  `[0, ∞)`.

**Status**: every claim here is proved in Lean, with the standard axioms only; the definitions
are for review.
-/

namespace SafeAgents

open Set

namespace SemiMarkovModel

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **The wait of the round from a state, read from the model** (a device of the counts below):
the mean of the law of the wait of the round that begins at `s`, read at the landing `s`. In a
model with durations `ofDur M d` it is `d s` (`durAt_ofDur`), and only these values are used;
where the wait is random or depends on the actions or the landing, the value has no meaning here
(random waits are step G5).

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model of the SemiMarkov domain
* `s`: the state

The result is a real number. -/
noncomputable def durAt (M : SemiMarkovModel n St Ar Ah Γ ℝ) (s : St) : ℝ :=
  (M.wait (RoundState.round s) s).mean

/-- in a model with durations the wait read from the model is the duration.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `durAt` (implicit)
* `M`: the model of the Round domain
* `d`: the durations

The result is `(ofDur M d).durAt = d`. -/
theorem durAt_ofDur (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ) : (ofDur M d).durAt = d := by
  funext s
  exact WaitLaw.mean_fixed (d s)

end SemiMarkovModel

/-! ### The counts -/

/-- **The count with the shape `c(d) + δ(d) Σ q^ζ V(c)`**: at a state `s` with the wait `d`,
`V(s) = c(d) + δ(d) Σ_c q_h(s, c)^ζ V(c)` over the successors `c` of `s` (`durRule`), by the fold
over the rank; the wait is `SemiMarkovModel.durAt`.

* `c`: the count of the state's own goal, by the wait
* `δ`: the discount of the successors, by the wait
* `ζ`: the exponent of the aim probabilities

The result is a count on the SemiMarkov domain as a type. -/
noncomputable def durShapeCount (c δ : ℝ → ℝ) (ζ : ℝ) : SMCountObject ℝ where
  val M πr h s := M.toRoundModel.stateVal πr h (fun x => durRule c δ ζ (M.durAt x)) s

/-- **D-t as a count on models** (the note's Section 5.3): the own goal of a state with the wait
`d` counts `(1 − a^(ζd))/(1 − a^ζ)` and its successors are discounted by `a^(ζd)`; the rule is
`dtRule a ζ`. It is meant for `a > 0`, `a ≠ 1`, `ζ > 0`.

* `a`: the discount per unit of time
* `ζ`: the exponent

The result is a count on the SemiMarkov domain as a type. -/
noncomputable def dtCount (a ζ : ℝ) : SMCountObject ℝ :=
  durShapeCount (fun d => (1 - a ^ (ζ * d)) / (1 - a ^ ζ)) (fun d => a ^ (ζ * d)) ζ

/-- **D-t without discounting** (`a = 1`): the own goal of a state with the wait `d` counts `d`
and the successors are not discounted, `V(s) = d + Σ q^ζ V(c)`; the limit of `dtCount a ζ` as
`a → 1`.

* `ζ`: the exponent

The result is a count on the SemiMarkov domain as a type. -/
noncomputable def dtCountOne (ζ : ℝ) : SMCountObject ℝ :=
  durShapeCount (fun d => d) (fun _ => 1) ζ

/-- **The per-state count as a count on models** (the note's Section 5.3, the second reading):
every state counts 1 for its own goal, whatever its wait, and its successors are discounted by
`a^(ζd)`, `V(s) = 1 + a^(ζd) Σ q^ζ V(c)`; the rule is `perStateRule a ζ`.

* `a`: the discount per unit of time
* `ζ`: the exponent

The result is a count on the SemiMarkov domain as a type. -/
noncomputable def perStateCount (a ζ : ℝ) : SMCountObject ℝ :=
  durShapeCount (fun _ => 1) (fun d => a ^ (ζ * d)) ζ

/-! ### The recursion and the shape -/

/-- in a model with durations the count with a shape is the value of its rule at the durations.

* `c`, `δ`, `ζ`: as in `durShapeCount`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model of the Round domain
* `d`: the durations
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is `(durShapeCount c δ ζ).val (ofDur M d) πr h s =
M.stateVal πr h (fun x => durRule c δ ζ (d x)) s`. -/
theorem durShapeCount_ofDur (c δ : ℝ → ℝ) (ζ : ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ ℝ) (d : St → ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (durShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) πr h s =
      M.stateVal πr h (fun x => durRule c δ ζ (d x)) s := by
  show M.stateVal πr h (fun x => durRule c δ ζ ((SemiMarkovModel.ofDur M d).durAt x)) s = _
  rw [SemiMarkovModel.durAt_ofDur]

/-- **the recursion of the count with a shape**, in a model with durations and the laws of the
form.

* `c`, `δ`, `ζ`: as in `durShapeCount`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model of the Round domain (implicit)
* `hM`: the laws of the form of `M`
* `d`: the durations
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is that the count at `s` is `durRule c δ ζ (d s)` of the pairs of the successors. -/
theorem durShapeCount_rec (c δ : ℝ → ℝ) (ζ : ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF) (d : St → ℝ)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (durShapeCount c δ ζ).val (SemiMarkovModel.ofDur M d) πr h s =
      durRule c δ ζ (d s) (durPairs (durShapeCount c δ ζ) M d πr h s) := by
  rw [durShapeCount_ofDur, RoundModel.stateVal_eq hM]
  simp only [durPairs, durShapeCount_ofDur]

/-- **the count with a shape has its shape on 𝒟₃**.

* `c`, `δ`, `ζ`: as in `durShapeCount`

The result is `G3ShapeWith (durShapeCount c δ ζ) durDagDomain c δ ζ`. -/
theorem durShapeCount_shape (c δ : ℝ → ℝ) (ζ : ℝ) :
    G3ShapeWith (durShapeCount c δ ζ) durDagDomain c δ ζ := by
  rintro w m v ⟨n, St, Ar, Ah, Γ, M, d, πr, h, s, hD, -, rfl, rfl, rfl⟩
  exact durShapeCount_rec c δ ζ hD.1.1.form d πr h s

/-- **a count with a shape meets REC with the wait**: two realised states with the same wait and
the same pairs have the same count.

* `V`: the count (implicit)
* `𝒟`: the domain (implicit)
* `c`, `δ`, `ζ`: the shape (implicit)
* `hSh`: `G3ShapeWith V 𝒟 c δ ζ`

The result is `AxiomCN1D V 𝒟`. -/
theorem axiomCN1D_of_shape {V : SMCountObject ℝ} {𝒟 : DurDomain} {c δ : ℝ → ℝ} {ζ : ℝ}
    (hSh : G3ShapeWith V 𝒟 c δ ζ) : AxiomCN1D V 𝒟 :=
  fun w m v v' r r' => (hSh w m v r).trans (hSh w m v' r').symm

/-! ### Unit waits -/

/-- **with `c(1) = 1` and `δ(1) = a^ζ` the count with a shape is N2 at unit waits**: on the
models of the Round domain of 𝒟₁ it is `n2Count a ζ`, since N2 meets the recursion
(`RoundModel.stateVal_unique`).

* `c`, `δ`: the shape (implicit)
* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 ≤ a`
* `hc`: `c 1 = 1`
* `hδ`: `δ 1 = a ^ ζ`

The result is `AxiomG3UnitSM (durShapeCount c δ ζ) a ζ`. -/
theorem durShapeCount_unit {c δ : ℝ → ℝ} {a ζ : ℝ} (ha : 0 ≤ a) (hc : c 1 = 1)
    (hδ : δ 1 = a ^ ζ) : AxiomG3UnitSM (durShapeCount c δ ζ) a ζ := by
  intro n St Ar Ah Γ M πr h s hA
  have hM : M.WF := hA.1.1
  show (durShapeCount c δ ζ).val (SemiMarkovModel.ofDur M fun _ => 1) πr h s = _
  rw [durShapeCount_ofDur]
  refine (RoundModel.stateVal_unique hM.form πr h _ (fun s => (n2Count a ζ).val M πr h s)
    (fun s => ?_) s).symm
  show (n2Count a ζ).val M πr h s = durRule c δ ζ 1 (childPairs (n2Count a ζ) M πr h s)
  rw [n2Count_val a ζ hM.form πr h s]
  refine (durRule_one_eq_n2Rule ha hc hδ fun p hp => ?_).symm
  have hp' : p ∈ (M.children s).val.map fun x =>
      (M.aimProb πr h s x, (n2Count a ζ).val M πr h x) := hp
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hp'
  exact RoundModel.aimProb_nonneg hM hA.2 (RoundModel.mem_children.1 hx)

/-- **with `c(1) = 1` and `δ(1) = a^ζ` the count with a shape is compatible with G1**: on the
models of the Round domain it is N2, which meets (CN0) to (CN6) on 𝒟₁ (`n2Count_axioms`).

* `c`, `δ`: the shape (implicit)
* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`
* `hc`: `c 1 = 1`
* `hδ`: `δ 1 = a ^ ζ`

The result is `AxiomG3CompatSM (durShapeCount c δ ζ)`. -/
theorem durShapeCount_compat {c δ : ℝ → ℝ} {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) (hc : c 1 = 1)
    (hδ : δ 1 = a ^ ζ) : AxiomG3CompatSM (durShapeCount c δ ζ) :=
  ⟨n2Count a ζ, n2Count_axioms ha hζ singletonDagDomain_sub,
    fun M πr h s hA => durShapeCount_unit ha.le hc hδ M πr h s hA⟩

/-! ### Uniqueness -/

/-- **a count with a shape is the count with that shape**, on the domain with terminal waits 1:
its values meet the recursion of the rule, which has one solution.

* `V`: the count (implicit)
* `c`, `δ`: the shape of `V` (implicit)
* `c'`, `δ'`: functions that agree with `c`, `δ` on `[0, ∞)` (implicit)
* `ζ`: the exponent (implicit)
* `hSh`: `G3ShapeWith V durDagDomainT c δ ζ`
* `hc`: `c d = c' d` for `d ≥ 0`
* `hδ`: `δ d = δ' d` for `d ≥ 0`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`, `d`: the model and the durations (implicit)
* `hD`: `durDagDomainT M d`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human
* `s`: the state

The result is `V.val (ofDur M d) πr h s = (durShapeCount c' δ' ζ).val (ofDur M d) πr h s`. -/
theorem eq_durShapeCount_of_shape {V : SMCountObject ℝ} {c δ c' δ' : ℝ → ℝ} {ζ : ℝ}
    (hSh : G3ShapeWith V durDagDomainT c δ ζ) (hc : ∀ d, 0 ≤ d → c d = c' d)
    (hδ : ∀ d, 0 ≤ d → δ d = δ' d) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {d : St → ℝ} (hD : durDagDomainT M d)
    {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) (h : Fin n) (s : St) :
    V.val (SemiMarkovModel.ofDur M d) πr h s =
      (durShapeCount c' δ' ζ).val (SemiMarkovModel.ofDur M d) πr h s := by
  rw [durShapeCount_ofDur]
  refine RoundModel.stateVal_unique hD.1.1.form πr h _
    (fun s => V.val (SemiMarkovModel.ofDur M d) πr h s) (fun s => ?_) s
  have r := hSh _ _ _ ⟨n, St, Ar, Ah, Γ, M, d, πr, h, s, hD, hπ, rfl, rfl, rfl⟩
  show V.val (SemiMarkovModel.ofDur M d) πr h s =
    durRule c' δ' ζ (d s) (durPairs V M d πr h s)
  rw [r]
  simp only [durRule, hc _ (hD.2.1 s), hδ _ (hD.2.1 s)]

end SafeAgents

import Trial.Power.CountSMCounts

/-!
# Trial: step G3 on SemiMarkov models: D-t meets the axioms, the per-state count does not

The two readings of step G3 (`notes/phase-a-g-semimarkov.md`, Section 5.3) on models, with the
counts of `Trial/Power/CountSMCounts.lean` and the axioms of `Trial/Power/CountSM.lean`.

* **Parts of a domain** (`g3ShapeWith_of_sub`, `axiomG3SplitSM_of_sub`, `axiomG3ZeroSM_of_sub`):
  the shape, the split of a wait and (R0) on a domain give them on each of its parts.
* **D-t meets the axioms on 𝒟₃** (`dtCount_axioms`), for `0 < a ≠ 1` and `ζ > 0`: it is
  compatible with G1 (`dtCount_compat`), has the shape with `δ > 0` monotone or antitone, meets
  REC with the wait, the split of a wait (`dtCount_split`) and (R0) (`dtCount_zero`). So the
  hypotheses of `FirstTheoremCountSM` and of `FirstTheoremCountSMT` are met together.
* **The per-state count**: it is compatible with G1 (`perStateCount_compat`) and has its shape,
  so it meets REC with the wait; it fails the split of a wait and (R0), on the domain with
  terminal waits 1 and on 𝒟₃ (`not_perStateCount_split`, `not_perStateCount_zero`, and the two
  `_dag` forms), for all `a`, `ζ`: a state with the wait 0 before a terminal state counts 2.
* **The two counts differ** (`dtCount_ne_perStateCount`), at that state: D-t counts 1 there.

**Status**: every claim here is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set

/-! ### Parts of a domain -/

/-- the shape on a domain gives the shape on each of its parts.

* `V`: the count (implicit)
* `𝒟`, `𝒟'`: the part and the domain (implicit)
* `c`, `δ`, `ζ`: the shape (implicit)
* `hsub`: every pair of `𝒟` is one of `𝒟'`
* `h`: `G3ShapeWith V 𝒟' c δ ζ`

The result is `G3ShapeWith V 𝒟 c δ ζ`. -/
theorem g3ShapeWith_of_sub {V : SMCountObject ℝ} {𝒟 𝒟' : DurDomain} {c δ : ℝ → ℝ} {ζ : ℝ}
    (hsub : ∀ {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {d : St → ℝ},
      𝒟 M d → 𝒟' M d) (h : G3ShapeWith V 𝒟' c δ ζ) : G3ShapeWith V 𝒟 c δ ζ :=
  fun w m v r => h w m v (countRecD_mono (fun hD => hsub hD) r)

/-- the split of a wait on a domain gives it on each of its parts.

* `V`: the count (implicit)
* `𝒟`, `𝒟'`: the part and the domain (implicit)
* `hsub`: every pair of `𝒟` is one of `𝒟'`
* `h`: `AxiomG3SplitSM V 𝒟'`

The result is `AxiomG3SplitSM V 𝒟`. -/
theorem axiomG3SplitSM_of_sub {V : SMCountObject ℝ} {𝒟 𝒟' : DurDomain}
    (hsub : ∀ {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {d : St → ℝ},
      𝒟 M d → 𝒟' M d) (h : AxiomG3SplitSM V 𝒟') : AxiomG3SplitSM V 𝒟 :=
  fun d₁ d₂ m v x v' r₁ r₂ r₃ => h d₁ d₂ m v x v' (countRecD_mono (fun hD => hsub hD) r₁)
    (countRecD_mono (fun hD => hsub hD) r₂) (countRecD_mono (fun hD => hsub hD) r₃)

/-- (R0) on a domain gives it on each of its parts.

* `V`: the count (implicit)
* `𝒟`, `𝒟'`: the part and the domain (implicit)
* `hsub`: every pair of `𝒟` is one of `𝒟'`
* `h`: `AxiomG3ZeroSM V 𝒟'`

The result is `AxiomG3ZeroSM V 𝒟`. -/
theorem axiomG3ZeroSM_of_sub {V : SMCountObject ℝ} {𝒟 𝒟' : DurDomain}
    (hsub : ∀ {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {d : St → ℝ},
      𝒟 M d → 𝒟' M d) (h : AxiomG3ZeroSM V 𝒟') : AxiomG3ZeroSM V 𝒟 :=
  fun x v r => h x v (countRecD_mono (fun hD => hsub hD) r)

/-! ### D-t -/

/-- every realised state of 𝒟₃ has the count of the rule of D-t.

* `a`, `ζ`: the discount per unit of time and the exponent
* `w`, `m`, `v`: the wait, the pairs and the count (implicit)
* `r`: `CountRecD (dtCount a ζ) durDagDomain w m v`

The result is `v = dtRule a ζ w m`. -/
theorem dtCount_rule (a ζ : ℝ) {w : ℝ} {m : Multiset (ℝ × ℝ)} {v : ℝ}
    (r : CountRecD (dtCount a ζ) durDagDomain w m v) : v = dtRule a ζ w m :=
  durShapeCount_shape (fun d => (1 - a ^ (ζ * d)) / (1 - a ^ ζ)) (fun d => a ^ (ζ * d)) ζ
    w m v r

/-- **D-t is compatible with G1**: on the models of the Round domain of 𝒟₁ it is N2 with the
same `a` and `ζ`, for `0 < a ≠ 1` and `ζ > 0`.

* `a`, `ζ`: the discount per unit of time and the exponent (implicit)
* `ha`: `0 < a`
* `ha1`: `a ≠ 1`
* `hζ`: `0 < ζ`

The result is `AxiomG3CompatSM (dtCount a ζ)`. -/
theorem dtCount_compat {a ζ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hζ : 0 < ζ) :
    AxiomG3CompatSM (dtCount a ζ) := by
  have hγ : a ^ ζ ≠ 1 := rpow_ne_one_of ha ha1 hζ.ne'
  refine durShapeCount_compat (c := fun d => (1 - a ^ (ζ * d)) / (1 - a ^ ζ))
    (δ := fun d => a ^ (ζ * d)) ha hζ ?_ ?_
  · show (1 - a ^ (ζ * 1)) / (1 - a ^ ζ) = 1
    rw [mul_one]
    exact div_self (sub_ne_zero.2 (Ne.symm hγ))
  · show a ^ (ζ * 1) = a ^ ζ
    rw [mul_one]

/-- **D-t meets the split of a wait on 𝒟₃**, for `a > 0` and `a^ζ ≠ 1` (`dtRule_split_all`).

* `a`, `ζ`: the discount per unit of time and the exponent (implicit)
* `ha`: `0 < a`
* `hγ`: `a ^ ζ ≠ 1`

The result is `AxiomG3SplitSM (dtCount a ζ) durDagDomain`. -/
theorem dtCount_split {a ζ : ℝ} (ha : 0 < a) (hγ : a ^ ζ ≠ 1) :
    AxiomG3SplitSM (dtCount a ζ) durDagDomain := by
  intro d₁ d₂ m v x v' r₁ r₂ r₃
  rw [dtCount_rule a ζ r₁, dtCount_rule a ζ r₃, dtCount_rule a ζ r₂]
  exact dtRule_split_all ha hγ d₁ d₂ m

/-- **D-t meets (R0) on 𝒟₃** (`dtRule_zero_all`): a state with the wait 0 before one successor
reached surely counts as that successor.

* `a`, `ζ`: the discount per unit of time and the exponent

The result is `AxiomG3ZeroSM (dtCount a ζ) durDagDomain`. -/
theorem dtCount_zero (a ζ : ℝ) : AxiomG3ZeroSM (dtCount a ζ) durDagDomain := by
  intro x v r
  rw [dtCount_rule a ζ r]
  exact dtRule_zero_all a ζ x

/-- **D-t meets the axioms of G3 on models**, for `0 < a ≠ 1` and `ζ > 0`: compatibility with
G1, the shape with a positive discount that is monotone or antitone, REC with the wait, the
split of a wait and (R0), on 𝒟₃ (hence on its part with terminal waits 1). So the hypotheses of
`FirstTheoremCountSM` and `FirstTheoremCountSMT` are met together.

* `a`, `ζ`: the discount per unit of time and the exponent (implicit)
* `ha`: `0 < a`
* `ha1`: `a ≠ 1`
* `hζ`: `0 < ζ`

The result is the conjunction of the seven statements. -/
theorem dtCount_axioms {a ζ : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (hζ : 0 < ζ) :
    AxiomG3CompatSM (dtCount a ζ) ∧ (∀ d : ℝ, 0 ≤ d → 0 < a ^ (ζ * d)) ∧
      (MonotoneOn (fun d : ℝ => a ^ (ζ * d)) (Ici 0) ∨
        AntitoneOn (fun d : ℝ => a ^ (ζ * d)) (Ici 0)) ∧
      G3ShapeWith (dtCount a ζ) durDagDomain (fun d => (1 - a ^ (ζ * d)) / (1 - a ^ ζ))
        (fun d => a ^ (ζ * d)) ζ ∧
      AxiomCN1D (dtCount a ζ) durDagDomain ∧ AxiomG3SplitSM (dtCount a ζ) durDagDomain ∧
      AxiomG3ZeroSM (dtCount a ζ) durDagDomain := by
  have hSh : G3ShapeWith (dtCount a ζ) durDagDomain (fun d => (1 - a ^ (ζ * d)) / (1 - a ^ ζ))
      (fun d => a ^ (ζ * d)) ζ :=
    durShapeCount_shape (fun d => (1 - a ^ (ζ * d)) / (1 - a ^ ζ)) (fun d => a ^ (ζ * d)) ζ
  exact ⟨dtCount_compat ha ha1 hζ, fun d _ => Real.rpow_pos_of_pos ha _, dt_delta_mono ha hζ,
    hSh, axiomCN1D_of_shape hSh, dtCount_split ha (rpow_ne_one_of ha ha1 hζ.ne'),
    dtCount_zero a ζ⟩

/-! ### The per-state count -/

/-- every realised state of 𝒟₃ has the count of the per-state rule.

* `a`, `ζ`: the discount per unit of time and the exponent
* `w`, `m`, `v`: the wait, the pairs and the count (implicit)
* `r`: `CountRecD (perStateCount a ζ) durDagDomain w m v`

The result is `v = perStateRule a ζ w m`. -/
theorem perStateCount_rule (a ζ : ℝ) {w : ℝ} {m : Multiset (ℝ × ℝ)} {v : ℝ}
    (r : CountRecD (perStateCount a ζ) durDagDomain w m v) : v = perStateRule a ζ w m :=
  durShapeCount_shape (fun _ => 1) (fun d => a ^ (ζ * d)) ζ w m v r

/-- **the per-state count is compatible with G1**: on the models of the Round domain of 𝒟₁ it
is N2 with the same `a` and `ζ`, for `a > 0` and `ζ > 0`. So it meets (b).

* `a`, `ζ`: the discount per unit of time and the exponent (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`

The result is `AxiomG3CompatSM (perStateCount a ζ)`. -/
theorem perStateCount_compat {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) :
    AxiomG3CompatSM (perStateCount a ζ) := by
  refine durShapeCount_compat (c := fun _ => 1) (δ := fun d => a ^ (ζ * d)) ha hζ rfl ?_
  show a ^ (ζ * 1) = a ^ ζ
  rw [mul_one]

/-- the per-state count has its shape on the domain with terminal waits 1.

* `a`, `ζ`: the discount per unit of time and the exponent

The result is `G3ShapeWith (perStateCount a ζ) durDagDomainT (fun _ => 1) (a ^ (ζ * ·)) ζ`. -/
theorem perStateCount_shapeT (a ζ : ℝ) :
    G3ShapeWith (perStateCount a ζ) durDagDomainT (fun _ => 1) (fun d => a ^ (ζ * d)) ζ :=
  g3ShapeWith_of_sub (fun hD => durDagDomainT_sub hD)
    (durShapeCount_shape (fun _ => 1) (fun d => a ^ (ζ * d)) ζ)

/-- **the per-state count fails the split of a wait**, with terminal waits 1, for all `a`, `ζ`:
in the chain with the waits `0, 0, 0, 1`, the state before the terminal state counts 2, and the
state before it counts 3; the split of the wait `0 = 0 + 0` asks for `2 = 3` (a split adds a
goal, the note's Section 5.3).

* `a`, `ζ`: the discount per unit of time and the exponent

The result is `¬ AxiomG3SplitSM (perStateCount a ζ) durDagDomainT`. -/
theorem not_perStateCount_split (a ζ : ℝ) :
    ¬ AxiomG3SplitSM (perStateCount a ζ) durDagDomainT := by
  intro hSp
  obtain ⟨A, B, -⟩ := chain4_recs (perStateCount_shapeT a ζ) (le_refl (0 : ℝ))
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  have A' : CountRecD (perStateCount a ζ) durDagDomainT (0 + 0) ((1, (1 : ℝ)) ::ₘ 0)
      (1 + a ^ (ζ * 0) * 1) := by
    rw [add_zero]
    exact A
  have key := hSp 0 0 _ _ _ _ A' A B
  norm_num at key

/-- **the per-state count fails the split of a wait on 𝒟₃**, for all `a`, `ζ`.

* `a`, `ζ`: the discount per unit of time and the exponent

The result is `¬ AxiomG3SplitSM (perStateCount a ζ) durDagDomain`. -/
theorem not_perStateCount_split_dag (a ζ : ℝ) :
    ¬ AxiomG3SplitSM (perStateCount a ζ) durDagDomain := fun h =>
  not_perStateCount_split a ζ (axiomG3SplitSM_of_sub (fun hD => durDagDomainT_sub hD) h)

/-- **the per-state count fails (R0)**, with terminal waits 1, for all `a`, `ζ`: a state with
the wait 0 before a terminal state counts 2, not 1 (an inserted event of duration 0 adds a
goal).

* `a`, `ζ`: the discount per unit of time and the exponent

The result is `¬ AxiomG3ZeroSM (perStateCount a ζ) durDagDomainT`. -/
theorem not_perStateCount_zero (a ζ : ℝ) :
    ¬ AxiomG3ZeroSM (perStateCount a ζ) durDagDomainT := by
  intro hZ
  obtain ⟨A, -, -⟩ := chain4_recs (perStateCount_shapeT a ζ) (le_refl (0 : ℝ))
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  have key := hZ _ _ A
  norm_num at key

/-- **the per-state count fails (R0) on 𝒟₃**, for all `a`, `ζ`.

* `a`, `ζ`: the discount per unit of time and the exponent

The result is `¬ AxiomG3ZeroSM (perStateCount a ζ) durDagDomain`. -/
theorem not_perStateCount_zero_dag (a ζ : ℝ) :
    ¬ AxiomG3ZeroSM (perStateCount a ζ) durDagDomain := fun h =>
  not_perStateCount_zero a ζ (axiomG3ZeroSM_of_sub (fun hD => durDagDomainT_sub hD) h)

/-- **D-t and the per-state count differ as counts on models**, for all `a`, `ζ`: at the state
with the wait 0 before the terminal state of the chain, the per-state count is 2 and D-t is 1.
(At unit waits both are N2, `dtCount_compat` and `perStateCount_compat`.)

* `a`, `ζ`: the discount per unit of time and the exponent

The result is `dtCount a ζ ≠ perStateCount a ζ`. -/
theorem dtCount_ne_perStateCount (a ζ : ℝ) : dtCount a ζ ≠ perStateCount a ζ := by
  intro h
  obtain ⟨A, -, -⟩ := chain4_recs (perStateCount_shapeT a ζ) (le_refl (0 : ℝ))
    (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
  rw [← h] at A
  have e := dtCount_rule a ζ (countRecD_mono (fun hD => durDagDomainT_sub hD) A)
  rw [dtRule_zero_all] at e
  norm_num at e

end SafeAgents

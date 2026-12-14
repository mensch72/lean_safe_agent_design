import Trial.Power.Axioms.FirstTheorems

/-!
# Trial: the findings of part (e) as statements

The results that the derivations by hand of part (e) report, as statements on the abstract
objects.  A tag says how each is known: **[read]** (seen by reading the formula), **[by hand]**
(derived by hand), **[a sketch]** (derived by hand with a step not checked in detail).  The
results tagged [read] or [by hand] are theorems whose proofs are left as `sorry`; those tagged
[a sketch] are `def … : Prop`, stated and not claimed.  The implications between readings are
proved, except `ReadingRelationsTFirst`.  The models of the first domain that the derivations
use (products among them) are assumed to lie in it; the trial states `prod_wf` and
`addHuman_wf` without proof.

Contents: the forms of Propositions 4, 5 and 6 of the EMPO paper on realised pairs; the
conflicts of (I7) and of (P8) with the levels below on the first domain; the delay axioms on a
domain with coverage; (T8), (L5), (T4) and (T7) against the forms of Proposition 5; what the
EMPO paper's formulas satisfy and fail, the corrected forms included; implications between
readings.
-/

namespace SafeAgents

/-! ### The forms of Propositions 4 to 6, on realised pairs -/

/-- **the aggregate has the exponential inner function of Proposition 4**: on realised pairs,
`P = F(∑_h 2^(−ξ I_h))` for some `ξ > 0` and some `F` strictly decreasing on the positive reals;
`F` is left free.  The EMPO paper's `P` has it with `F(y) = −ld y`. -/
def PPExpForm (I : SyncIPObject ℝ) (P : SyncPPObject ℝ) (𝒟 : SyncDomain ℝ) : Prop :=
  ∃ (ξ : ℝ) (F : ℝ → ℝ), 0 < ξ ∧ StrictAntiOn F (Set.Ioi 0) ∧
    ∀ (m : Multiset ℝ) (v : ℝ), PPAt I P 𝒟 m v → v = F (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum

/-- on realised pairs, trajectory-specific power is the function `Φ` of the sequence of present
aggregate power -/
def TPOfSeq (P : SyncPPObject ℝ) (T : SyncTPObject ℝ) (𝒟 : SyncDomain ℝ)
    (Φ : List ℝ → ℝ) : Prop :=
  ∀ (xs : List ℝ) (v : ℝ), TPAt P T 𝒟 xs v → v = Φ xs

/-- **the first form of Proposition 5**: `T = λ ∑_u γ_r^u P(s_u)`, `λ > 0`, `γ_r ∈ (0, 1)` -/
def TPFirstForm (P : SyncPPObject ℝ) (T : SyncTPObject ℝ) (𝒟 : SyncDomain ℝ) : Prop :=
  ∃ lam γ : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ TPOfSeq P T 𝒟 fun xs => lam * discSum γ xs

/-- **the second form of Proposition 5**: `T = λ ld ∑_u γ_r^u 2^(−η P(s_u))` with `η < 0` -/
def TPSecondForm (P : SyncPPObject ℝ) (T : SyncTPObject ℝ) (𝒟 : SyncDomain ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ η < 0 ∧
    TPOfSeq P T 𝒟 fun xs => lam * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))

/-- **the third form of Proposition 5**: `T = −λ ld ∑_u γ_r^u 2^(−η P(s_u))` with `η > 0`; the
EMPO paper's `T` (its equation (4)) is this form with `λ = 1` -/
def TPThirdForm (P : SyncPPObject ℝ) (T : SyncTPObject ℝ) (𝒟 : SyncDomain ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧
    TPOfSeq P T 𝒟 fun xs =>
      -(lam * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x)))))

/-- on realised pairs, long-term power is the function `Ψ` of the law of trajectory-specific
power -/
def LPOfLaw (T : SyncTPObject ℝ) (L : SyncLPObject ℝ) (𝒟 : SyncDomain ℝ)
    (Ψ : Meas ℝ ℝ → ℝ) : Prop :=
  ∀ (ℓ : Meas ℝ ℝ) (v : ℝ), LPAt T L 𝒟 ℓ v → v = Ψ ℓ

/-- **the first form of Proposition 6**: `L = λ E T`.  The EMPO paper names no sign of `λ`;
`λ ≠ 0` is asked here, since `λ = 0` gives the constant `0`. -/
def LPFirstForm (T : SyncTPObject ℝ) (L : SyncLPObject ℝ) (𝒟 : SyncDomain ℝ) : Prop :=
  ∃ lam : ℝ, lam ≠ 0 ∧ LPOfLaw T L 𝒟 fun ℓ => lam * ℓ.sum fun x w => w * x

/-- **the second form of Proposition 6**: `L = λ ld E 2^(−ρT)` with `ρ < 0`, `λ ≠ 0` -/
def LPSecondForm (T : SyncTPObject ℝ) (L : SyncLPObject ℝ) (𝒟 : SyncDomain ℝ) : Prop :=
  ∃ lam ρ : ℝ, lam ≠ 0 ∧ ρ < 0 ∧
    LPOfLaw T L 𝒟 fun ℓ => lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))

/-- **the third form of Proposition 6**: `L = −λ ld E 2^(−ρT)` with `ρ > 0`, `λ ≠ 0`; the
EMPO paper's `L` is this form with `λ = 1` -/
def LPThirdForm (T : SyncTPObject ℝ) (L : SyncLPObject ℝ) (𝒟 : SyncDomain ℝ) : Prop :=
  ∃ lam ρ : ℝ, lam ≠ 0 ∧ 0 < ρ ∧
    LPOfLaw T L 𝒟 fun ℓ => -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))

/-! ### The conflicts of (I7) and (P8) with the levels below -/

section Conflict

/-- **the goals of the model are absorbing**: a play that is in a goal stays in it -/
def SyncModel.GoalsAbsorbing {K : Type} [Zero K] {n : ℕ} {St Ar Ah Γ : Type}
    (M : SyncModel n St Ar Ah Γ K) : Prop :=
  ∀ h, ∀ g ∈ M.goals h, ∀ s, M.target g s = true → M.terminal s = false →
    ∀ ar ∈ M.robotMenu s, ∀ as, M.JointAction s as → ∀ s', (M.trans s ar as).Charges s' →
      M.target g s' = true

/-- the part of the first domain whose models have absorbing goals -/
def absorbingDomain (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    SyncDomain K :=
  fun _ _ _ _ _ M => M.WF ∧ M.GoalsAbsorbing

/-- **The conflict of (I7) under coverage, with (C4a)** [by hand].  On the first domain, over
every linearly ordered field, no capability and individual power satisfy (C2a), (C3w), (C4a),
(I1a), (I2a), (I4a) and (I7o).  Two models of two states `s → t` suffice: `A`, with one goal of
both states, and `B`, with the goals `{s}` and `{t}`.  (I7o) on `A × A` gives power 0 to the
profile `(1)`, on `B × B` (with goals of empty sets added by (I4a)) power 0 to the profile
`(1, γ)` with `γ ≠ 0`; with (I4a) the profile `(1, 0)` has power 0 too, against the strict part
of (I2a).  Neither discounting nor multiplicativity is used: a goal that contains the present
state and not the next one cannot be attained at the same time as a goal of the other component
that lies one step ahead.  Since (I7) implies (I7o) (`ReadingRelationsI`), (I7) conflicts with
the same readings.  The products are assumed to lie in the first domain (`prod_wf`, stated in
the trial without proof). -/
theorem ConflictI7Coverage (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ ∃ (C : SyncGACObject K) (I : SyncIPObject K),
      AxiomC2a C (firstDomain K) ∧ AxiomC3w C (firstDomain K) ∧ AxiomC4a C (firstDomain K) ∧
      AxiomI1a C I (firstDomain K) ∧ AxiomI2a C I (firstDomain K) ∧
      AxiomI4a C I (firstDomain K) ∧ AxiomI7o I (firstDomain K) := by
  sorry

/-- **The conflict of (I7) under coverage, with (C1a) in place of (C4a), over an Archimedean
field** [by hand], with the products `Bⁿ`: the argument ends with `n Φ(1, c) ≤ Φ(1, 1)` for all
`n` and `Φ(1, c) > 0`, which needs the field to be Archimedean; it passes from the profile
`(1, 0)` to `(1)` by (I4a), for which the capabilities of the old goals must stay, which (C1a)
gives. -/
theorem ConflictI7CoverageArch (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] :
    ¬ ∃ (C : SyncGACObject K) (I : SyncIPObject K),
      AxiomC1a C (firstDomain K) ∧ AxiomC2a C (firstDomain K) ∧ AxiomC3w C (firstDomain K) ∧
      AxiomI1a C I (firstDomain K) ∧ AxiomI2a C I (firstDomain K) ∧
      AxiomI4a C I (firstDomain K) ∧ AxiomI7o I (firstDomain K) := by
  sorry

/-- **The conflict of (P8) under coverage** [by hand].  For one human, (P0a), (P1a) and (P2a)
give `P = Ψ(I_h)` with `Ψ` strictly increasing on realised values; with `Ψ ∘ Φ` in place of `Φ`,
the derivation of `ConflictI7Coverage` applies, without (I7).  Since (P8a) implies (P8o),
(P8a) conflicts with the same readings. -/
theorem ConflictP8Coverage (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ ∃ (C : SyncGACObject K) (I : SyncIPObject K) (P : SyncPPObject K),
      AxiomC2a C (firstDomain K) ∧ AxiomC3w C (firstDomain K) ∧ AxiomC4a C (firstDomain K) ∧
      AxiomI1a C I (firstDomain K) ∧ AxiomI2a C I (firstDomain K) ∧
      AxiomI4a C I (firstDomain K) ∧ AxiomP0a I P (firstDomain K) ∧
      AxiomP1a I P (firstDomain K) ∧ AxiomP2a I P (firstDomain K) ∧
      AxiomP8o P (firstDomain K) := by
  sorry

/-- **The conflict of (P8) under coverage, with (C1a) in place of (C4a), over an Archimedean
field** [by hand; the conditions as in `ConflictI7CoverageArch`]. -/
theorem ConflictP8CoverageArch (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] :
    ¬ ∃ (C : SyncGACObject K) (I : SyncIPObject K) (P : SyncPPObject K),
      AxiomC1a C (firstDomain K) ∧ AxiomC2a C (firstDomain K) ∧ AxiomC3w C (firstDomain K) ∧
      AxiomI1a C I (firstDomain K) ∧ AxiomI2a C I (firstDomain K) ∧
      AxiomI4a C I (firstDomain K) ∧ AxiomP0a I P (firstDomain K) ∧
      AxiomP1a I P (firstDomain K) ∧ AxiomP2a I P (firstDomain K) ∧
      AxiomP8o P (firstDomain K) := by
  sorry

/-- **The conflict between (C3) and (I7), as the plan words it**: no capability and individual
power satisfy (C1a) to (C6a) with (C3), (CM), (I1a) to (I6a) and (I7o).  On the first domain it
follows from `ConflictI7Coverage`, which has fewer hypotheses [by hand]. -/
theorem ConflictC3I7 :
    ¬ ∃ (C : SyncGACObject ℝ) (I : SyncIPObject ℝ),
      AxiomC1a C (firstDomain ℝ) ∧ AxiomC2a C (firstDomain ℝ) ∧ AxiomC3 C (firstDomain ℝ) ∧
      AxiomC4a C (firstDomain ℝ) ∧ AxiomC5a C (firstDomain ℝ) ∧ AxiomC6a C (firstDomain ℝ) ∧
      AxiomCM C (firstDomain ℝ) ∧
      AxiomI1a C I (firstDomain ℝ) ∧ AxiomI2a C I (firstDomain ℝ) ∧
      AxiomI3a C I (firstDomain ℝ) ∧ AxiomI4a C I (firstDomain ℝ) ∧
      AxiomI5a C I (firstDomain ℝ) ∧ AxiomI6a C I (firstDomain ℝ) ∧
      AxiomI7o I (firstDomain ℝ) := by
  sorry

/-- **The conflict between (C3) and (I7) where goals are absorbing** [a sketch; stated, not
claimed]: the same statement on the part of the first domain with absorbing goals, where the
conflict of `ConflictI7Coverage` does not arise and the strict part of (C3) is what (I7o)
contradicts. -/
def ConflictC3I7Absorbing : Prop :=
  ¬ ∃ (C : SyncGACObject ℝ) (I : SyncIPObject ℝ),
    AxiomC1a C (absorbingDomain ℝ) ∧ AxiomC2a C (absorbingDomain ℝ) ∧
    AxiomC3 C (absorbingDomain ℝ) ∧ AxiomC4a C (absorbingDomain ℝ) ∧
    AxiomC5a C (absorbingDomain ℝ) ∧ AxiomC6a C (absorbingDomain ℝ) ∧
    AxiomCM C (absorbingDomain ℝ) ∧
    AxiomI1a C I (absorbingDomain ℝ) ∧ AxiomI2a C I (absorbingDomain ℝ) ∧
    AxiomI3a C I (absorbingDomain ℝ) ∧ AxiomI4a C I (absorbingDomain ℝ) ∧
    AxiomI5a C I (absorbingDomain ℝ) ∧ AxiomI6a C I (absorbingDomain ℝ) ∧
    AxiomI7o I (absorbingDomain ℝ)

end Conflict

/-! ### The delay axioms on a domain with coverage -/

section Delay

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Every realised profile has an entry 1, and no entry above 1** [by hand].  By coverage
(G1) some goal of the human contains the state, and by (C3w) its capability is 1.  So no
realised profile lies in a set of profiles without an entry 1, such as the set on which the
EMPO paper defines the dependence in its proof of Proposition 2. -/
theorem FindingProfileHasOne :
    ∀ (C : SyncGACObject K) (I : SyncIPObject K) (m : Multiset K) (v : K),
      AxiomC3w C (firstDomain K) → IPAt C I (firstDomain K) m v → 1 ∈ m ∧ ∀ x ∈ m, x ≤ 1 := by
  sorry

/-- **(I6a) holds for every individual power on a part of the first domain** [by hand].  The
premise asks `1 = γ C^g(s₂)` for a goal `g` that contains `s₁`, so `C^g(s₂) = 1/γ > 1`, which
(C3w) excludes. -/
theorem FindingI6aEmpty :
    ∀ (𝒟 : SyncDomain K) (C : SyncGACObject K) (I : SyncIPObject K),
      SubDomain 𝒟 (firstDomain K) → AxiomC3w C 𝒟 → AxiomI6a C I 𝒟 := by
  sorry

/-- **(I6e) holds for every individual power on the first domain** [by hand]: every realised
profile has an entry 1 (`FindingProfileHasOne`), and the scaled profile `γ m` has none, so it
is never realised. -/
theorem FindingI6eEmpty :
    ∀ (C : SyncGACObject K) (I : SyncIPObject K),
      AxiomC3w C (firstDomain K) → AxiomI6e C I (firstDomain K) := by
  sorry

/-- **(P5a) holds for every aggregate on a part of the first domain** [by hand]: as
`FindingI6aEmpty`, for a counted human. -/
theorem FindingP5aEmpty :
    ∀ (𝒟 : SyncDomain K) (C : SyncGACObject K) (P : SyncPPObject K),
      SubDomain 𝒟 (firstDomain K) → AxiomC3w C 𝒟 → AxiomP5a C P 𝒟 := by
  sorry

/-- **(T7c) holds for every trajectory-specific power on a part of the first domain** [by hand]:
the premise at the first states of the two trajectories is that of (I6a). -/
theorem FindingT7cEmpty :
    ∀ (𝒟 : SyncDomain K) (C : SyncGACObject K) (T : SyncTPObject K),
      SubDomain 𝒟 (firstDomain K) → AxiomC3w C 𝒟 → AxiomT7c C T 𝒟 := by
  sorry

/-- **(L4b) holds for every long-term power on a part of the first domain** [by hand]: the
premise at `s₁` and `s₂` is that of (I6a), and on the first domain the law of the trajectories
from a state charges some trajectory. -/
theorem FindingL4bEmpty :
    ∀ (𝒟 : SyncDomain K) (C : SyncGACObject K) (L : SyncLPObject K),
      SubDomain 𝒟 (firstDomain K) → AxiomC3w C 𝒟 → AxiomL4b C L 𝒟 := by
  sorry

/-- **(I6d) and (P5d) hold for every object on the first domain** [read: the trial's
`SyncModel.delay_not_wf`]: a model with a delay never lies in the first domain. -/
theorem FindingDelayOpEmpty :
    (∀ I : SyncIPObject K, AxiomI6d I (firstDomain K)) ∧
    (∀ P : SyncPPObject K, AxiomP5d P (firstDomain K)) := by
  sorry

end Delay

/-! ### The counter-models of Propositions 2 and 4, and (P5e) -/

/-- **`I'` satisfies (I1a) to (I6a) and is not of the power form** [by hand, with `γ_h = 1/2` and
four one-shot models whose roots have the profiles `(1, 9/25, 0)`, `(1, 1/5, 1/5)`,
`(1, 9/50, 0)`, `(1, 1/10, 1/10)`].  With `PaperCSatisfies` this makes the third part of
`FirstTheoremIP` false. -/
theorem FindingIPPowerCounter :
    AxiomI1a (paperC (1 / 2)) (counterI (1 / 2)) (firstDomain ℝ) ∧
    AxiomI2a (paperC (1 / 2)) (counterI (1 / 2)) (firstDomain ℝ) ∧
    AxiomI3a (paperC (1 / 2)) (counterI (1 / 2)) (firstDomain ℝ) ∧
    AxiomI4a (paperC (1 / 2)) (counterI (1 / 2)) (firstDomain ℝ) ∧
    AxiomI5a (paperC (1 / 2)) (counterI (1 / 2)) (firstDomain ℝ) ∧
    AxiomI6a (paperC (1 / 2)) (counterI (1 / 2)) (firstDomain ℝ) ∧
    ¬ IPPower (paperC (1 / 2)) (counterI (1 / 2)) (firstDomain ℝ) := by
  sorry

/-- **`P'` satisfies (P0a) to (P4a), (P5a), (P6a), (P7a) and has no exponential inner function**
[by hand: at terminal states in `k_h` goals `I_h = ld k_h`; `P'(3,3) > P'(2,8)` but
`P'(12,12) < P'(8,32)`].  So the second claim of Proposition 4 fails on the first domain. -/
theorem FindingPPExpCounter :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      AxiomP0a (paperIP γh ζ) (counterP γh ζ) (firstDomain ℝ) ∧
      AxiomP1a (paperIP γh ζ) (counterP γh ζ) (firstDomain ℝ) ∧
      AxiomP2a (paperIP γh ζ) (counterP γh ζ) (firstDomain ℝ) ∧
      AxiomP3a (paperIP γh ζ) (counterP γh ζ) (firstDomain ℝ) ∧
      AxiomP4a (paperIP γh ζ) (counterP γh ζ) (firstDomain ℝ) ∧
      AxiomP5a (paperC γh) (counterP γh ζ) (firstDomain ℝ) ∧
      AxiomP6a (paperIP γh ζ) (counterP γh ζ) (firstDomain ℝ) ∧
      AxiomP7a (paperIP γh ζ) (counterP γh ζ) (firstDomain ℝ) ∧
      ¬ PPExpForm (paperIP γh ζ) (counterP γh ζ) (firstDomain ℝ) := by
  sorry

/-- **(P5e) excludes `P'`** [by hand]: the profiles `(ld 12, ld 12)` and `(3, 5)` are realised
and, shifted by `δ = −2`, give `(ld 3, ld 3)` and `(1, 3)`, also realised; `P'` orders the first
pair one way and the shifted pair the other.  So (P5e), unlike (P5a), is not empty on the first
domain. -/
theorem FindingP5eExcludesCounter :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      ¬ AxiomP5e (paperIP γh ζ) (counterP γh ζ) (firstDomain ℝ) := by
  sorry

/-! ### (T8), (L5), (T4) and (T7) against the forms of Proposition 5 -/

/-- **(T8a) excludes the second and the third form of Proposition 5** [by hand].  In the model
`A` (`s → t`, one goal `{s, t}`) and in `A × A` every state has the capability profile `(1)` by
(C3w), so by (I1a) and (P1a) the same `P`, which (P8a) makes `0`.  Both plays have the sequence
`(0, 0)`, and (T8a) gives `Φ(0, 0) = 2 Φ(0, 0)`, so `Φ(0, 0) = 0`; the second and third forms
give `± λ ld(1 + γ_r) ≠ 0`. -/
theorem FindingT8aForms :
    ∀ (C : SyncGACObject ℝ) (I : SyncIPObject ℝ) (P : SyncPPObject ℝ) (T : SyncTPObject ℝ),
      AxiomC3w C (firstDomain ℝ) → AxiomI1a C I (firstDomain ℝ) →
      AxiomP1a I P (firstDomain ℝ) → AxiomP8a P (firstDomain ℝ) → AxiomT8a T (firstDomain ℝ) →
      ¬ TPSecondForm P T (firstDomain ℝ) ∧ ¬ TPThirdForm P T (firstDomain ℝ) := by
  sorry

/-- **(L5a), with any form of Proposition 6, excludes the second and the third form of
Proposition 5** [by hand].  In `A` and `A × A` the law of `T` is the point mass at the same
value `τ` (as in `FindingT8aForms`), so `L(A × A) = L(A)`, and (L5a) gives `L(A) = 0`; each form
of Proposition 6 then gives `τ = 0`, which the second and third forms of Proposition 5
exclude. -/
theorem FindingL5aForms :
    ∀ (C : SyncGACObject ℝ) (I : SyncIPObject ℝ) (P : SyncPPObject ℝ) (T : SyncTPObject ℝ)
      (L : SyncLPObject ℝ),
      AxiomC3w C (firstDomain ℝ) → AxiomI1a C I (firstDomain ℝ) →
      AxiomP1a I P (firstDomain ℝ) → AxiomP8a P (firstDomain ℝ) → AxiomL5a L (firstDomain ℝ) →
      (LPFirstForm T L (firstDomain ℝ) ∨ LPSecondForm T L (firstDomain ℝ) ∨
        LPThirdForm T L (firstDomain ℝ)) →
      ¬ TPSecondForm P T (firstDomain ℝ) ∧ ¬ TPThirdForm P T (firstDomain ℝ) := by
  sorry

/-- **(T8b) does not separate the forms of Proposition 5** [by hand].  On a trajectory of one
state each form is a multiple of `P`, so where `P` adds at pairs of terminal states (as (P8a)
gives), every form satisfies (T8b).  (T8b) fixes the outer transform only at the values that `P`
takes at terminal states, a discrete set for one human: the transform is left free
elsewhere. -/
theorem FindingT8bForms :
    ∀ (P : SyncPPObject ℝ) (T : SyncTPObject ℝ), AxiomP8a P (firstDomain ℝ) →
      (TPFirstForm P T (firstDomain ℝ) ∨ TPSecondForm P T (firstDomain ℝ) ∨
        TPThirdForm P T (firstDomain ℝ)) → AxiomT8b T (firstDomain ℝ) := by
  sorry

/-- **(T4a) excludes the first and the second form of Proposition 5** where some realised
sequence has realised extensions by arbitrarily large final values [by hand]: the first form
changes by `λ γ_r^n y`, the second by at least `λ ld(1 + γ_r^n 2^(−η y) / S)`, both without
bound in `y`. -/
theorem FindingT4aForms :
    ∀ (P : SyncPPObject ℝ) (T : SyncTPObject ℝ),
      (∃ (xs : List ℝ) (v : ℝ), TPAt P T (firstDomain ℝ) xs v ∧
        ∀ B : ℝ, ∃ y v' : ℝ, B < y ∧ TPAt P T (firstDomain ℝ) (xs ++ [y]) v') →
      AxiomT4a P T (firstDomain ℝ) →
      ¬ TPFirstForm P T (firstDomain ℝ) ∧ ¬ TPSecondForm P T (firstDomain ℝ) := by
  sorry

/-- **(T4a) and (T8a) together admit no form of Proposition 5** under the hypotheses of
`FindingT8aForms` and `FindingT4aForms` [by hand: the conjunction of the two]. -/
theorem FindingT4aT8aNoForm :
    ∀ (C : SyncGACObject ℝ) (I : SyncIPObject ℝ) (P : SyncPPObject ℝ) (T : SyncTPObject ℝ),
      AxiomC3w C (firstDomain ℝ) → AxiomI1a C I (firstDomain ℝ) →
      AxiomP1a I P (firstDomain ℝ) → AxiomP8a P (firstDomain ℝ) → AxiomT8a T (firstDomain ℝ) →
      (∃ (xs : List ℝ) (v : ℝ), TPAt P T (firstDomain ℝ) xs v ∧
        ∀ B : ℝ, ∃ y v' : ℝ, B < y ∧ TPAt P T (firstDomain ℝ) (xs ++ [y]) v') →
      AxiomT4a P T (firstDomain ℝ) →
      ¬ TPFirstForm P T (firstDomain ℝ) ∧ ¬ TPSecondForm P T (firstDomain ℝ) ∧
        ¬ TPThirdForm P T (firstDomain ℝ) := by
  sorry

/-- **(T7a), read across lengths, excludes the first form of Proposition 5** [by hand].  With
`c > 0`, the first form puts `(c)` below `(c, c)`; shifted by `δ = −c` both become sequences of
zeros with the value `0`.  The second and third forms satisfy (T7a); every form satisfies
(T7d). -/
theorem FindingT7aExcludesFirst :
    ∀ (P : SyncPPObject ℝ) (T : SyncTPObject ℝ) (c : ℝ), 0 < c →
      (∃ v, TPAt P T (firstDomain ℝ) [c] v) → (∃ v, TPAt P T (firstDomain ℝ) [c, c] v) →
      (∃ v, TPAt P T (firstDomain ℝ) [0] v) → (∃ v, TPAt P T (firstDomain ℝ) [0, 0] v) →
      TPFirstForm P T (firstDomain ℝ) → ¬ AxiomT7a P T (firstDomain ℝ) := by
  sorry

/-! ### What the EMPO paper's formulas satisfy and fail -/

/-- **The EMPO paper's capability satisfies (C1a), (C2a), (C3), (C4a), (C5a) and (C6a)** for
`γ_h ∈ (0, 1)` [read: outside the goal and the terminal states `C(s) = γ_h E C(s′)`]. -/
theorem PaperCSatisfies :
    ∀ γh : ℝ, 0 < γh → γh < 1 →
      AxiomC1a (paperC γh) (firstDomain ℝ) ∧ AxiomC2a (paperC γh) (firstDomain ℝ) ∧
      AxiomC3 (paperC γh) (firstDomain ℝ) ∧ AxiomC4a (paperC γh) (firstDomain ℝ) ∧
      AxiomC5a (paperC γh) (firstDomain ℝ) ∧ AxiomC6a (paperC γh) (firstDomain ℝ) := by
  sorry

/-- **The EMPO paper's individual power satisfies (I1a) to (I5a)** in the paper's ranges [read:
`0^ζ = 0` gives (I4a), `ζ > 1` gives (I5a)]; (I6a) holds emptily (`FindingI6aEmpty`). -/
theorem PaperISatisfies :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      AxiomI1a (paperC γh) (paperIP γh ζ) (firstDomain ℝ) ∧
      AxiomI2a (paperC γh) (paperIP γh ζ) (firstDomain ℝ) ∧
      AxiomI3a (paperC γh) (paperIP γh ζ) (firstDomain ℝ) ∧
      AxiomI4a (paperC γh) (paperIP γh ζ) (firstDomain ℝ) ∧
      AxiomI5a (paperC γh) (paperIP γh ζ) (firstDomain ℝ) := by
  sorry

/-- **The EMPO paper's individual power fails (I1b) and (I7o)** [by hand: for (I1b), the
profiles `(1)` (power `0`) and `(1, 1)` (power `1`) have the same relative frequencies; for
(I7o), in the model `B` (goals `{s}` and `{t}`) and in `B × B` the power at the root is
`ld(1 + γ_h^ζ)`, not twice that]. -/
theorem PaperIFails :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      ¬ AxiomI1b (paperC γh) (paperIP γh ζ) (firstDomain ℝ) ∧
      ¬ AxiomI7o (paperIP γh ζ) (firstDomain ℝ) := by
  sorry

/-- **The EMPO paper's individual power fails (I6n)** [by hand]: with `S = ∑ x^ζ` over the goals
not yet attained, it is `ld(k + S)`, which scales to `ld(k + γ^ζ S)`; the pairs `(k, S) = (2, 0)`
and `(1, 1.2)` give `2 < 2.2`, and at `γ^ζ = 1/2` they give `2 > 1.6`. -/
theorem PaperIFailsI6n :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      ¬ AxiomI6n (paperC γh) (paperIP γh ζ) (firstDomain ℝ) := by
  sorry

/-- **The EMPO paper's individual power satisfies the corrected forms (I7-S), (I6-E) and
(I-RK)** [by hand]: a static component in which the human lies in `k` goals multiplies the sum
`∑ C^ζ` by `k`; a gadget with factor `c = γ_h (p + q γ_h)` turns the sum `S` at the state after
it into `1 + (γ_h q)^ζ + (γ_h r)^ζ + c^ζ S`, strictly increasing in `S`. -/
theorem PaperICorrected :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      AxiomI7S (paperIP γh ζ) (firstDomain ℝ) ∧ AxiomI6ERandom (paperIP γh ζ) (firstDomain ℝ) ∧
      AxiomIRK (paperIP γh ζ) (firstDomain ℝ) := by
  sorry

/-- **The EMPO paper's aggregate satisfies (P0a), (P1a), (P5e), (P6a) and (P7a)** in the paper's
ranges [read: a shift by `δ` adds `ξ δ` to `P`; `2^(−ξx)` is strictly convex; for (P7a) take
`x₂ − x₁ ≥ 1/ξ`]. -/
theorem PaperPSatisfies :
    ∀ γh ζ ξ : ℝ, 0 < γh → γh < 1 → 1 < ζ → 0 < ξ →
      AxiomP0a (paperIP γh ζ) (paperPP γh ζ ξ) (firstDomain ℝ) ∧
      AxiomP1a (paperIP γh ζ) (paperPP γh ζ ξ) (firstDomain ℝ) ∧
      AxiomP5e (paperIP γh ζ) (paperPP γh ζ ξ) (firstDomain ℝ) ∧
      AxiomP6a (paperIP γh ζ) (paperPP γh ζ ξ) (firstDomain ℝ) ∧
      AxiomP7a (paperIP γh ζ) (paperPP γh ζ ξ) (firstDomain ℝ) := by
  sorry

/-- **The EMPO paper's aggregate fails (P1b) and (P8o)** [by hand: for (P1b), the profiles `(x)`
and `(x, x)` give `ξ x` and `ξ x − 1`; for (P8o), for one human `P = ξ I`, and (I7o) fails]. -/
theorem PaperPFails :
    ∀ γh ζ ξ : ℝ, 0 < γh → γh < 1 → 1 < ζ → 0 < ξ →
      ¬ AxiomP1b (paperIP γh ζ) (paperPP γh ζ ξ) (firstDomain ℝ) ∧
      ¬ AxiomP8o (paperPP γh ζ ξ) (firstDomain ℝ) := by
  sorry

/-- **The EMPO paper's aggregate satisfies the corrected forms (P5-S), (P5-SC) and (P8-S)**
[by hand]: with (I7-S) for its individual power, a static component in which every counted human
lies in `k` goals adds `ld k` to every individual power, hence `ξ ld k` to `P`. -/
theorem PaperPCorrected :
    ∀ γh ζ ξ : ℝ, 0 < γh → γh < 1 → 1 < ζ → 0 < ξ →
      AxiomP5S (paperPP γh ζ ξ) (firstDomain ℝ) ∧ AxiomP5SC (paperPP γh ζ ξ) (firstDomain ℝ) ∧
      AxiomP8S (paperPP γh ζ ξ) (firstDomain ℝ) := by
  sorry

/-- **The EMPO paper's trajectory-specific and long-term power fail (T8a) and (L5a)** [by hand:
in `A` and `A × A`, `T = −ld(1 + γ_r)` and `L = T`, where (T8a) and (L5a) ask for twice
that]. -/
theorem PaperTLFail :
    ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
      ¬ AxiomT8a (paperTP γh ζ ξ γr η) (firstDomain ℝ) ∧
      ¬ AxiomL5a (paperLP γh ζ ξ γr η ρ) (firstDomain ℝ) := by
  sorry

/-- **The EMPO paper's trajectory-specific and long-term power satisfy (T8b) and (L5b)** [by
hand: on a trajectory of one state `T = η P` and `L = T`, and at a pair of terminal states the
paper's `P` adds, since the pair lies in `k₁ k₂` goals]. -/
theorem PaperTLTerminal :
    ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
      AxiomT8b (paperTP γh ζ ξ γr η) (firstDomain ℝ) ∧
      AxiomL5b (paperLP γh ζ ξ γr η ρ) (firstDomain ℝ) := by
  sorry

/-- **The EMPO paper's trajectory-specific and long-term power satisfy the corrected forms
(T8-S), (L4-S), (L4-SC) and (L5-S)** [by hand]: along a play of a product with a static
component, `P` is raised by the same amount `c` at every state, so `T` is raised by `η c`, and
so is `L`. -/
theorem PaperTLCorrected :
    ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
      AxiomT8S (paperTP γh ζ ξ γr η) (firstDomain ℝ) ∧
      AxiomL4S (paperLP γh ζ ξ γr η ρ) (firstDomain ℝ) ∧
      AxiomL4SC (paperLP γh ζ ξ γr η ρ) (firstDomain ℝ) ∧
      AxiomL5S (paperLP γh ζ ξ γr η ρ) (firstDomain ℝ) := by
  sorry

/-- **The EMPO paper's long-term power fails (L2b)** [a sketch; stated, not claimed]: a branch
of probability `ε` with many humans of power `0` moves `E 2^(−ρT)` by an unbounded amount, and
`SyncModel.addGoal` and `addHuman` realise such laws. -/
def PaperL2bFails : Prop :=
  ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
    ¬ AxiomL2b (paperTP γh ζ ξ γr η) (paperLP γh ζ ξ γr η ρ) (firstDomain ℝ)

/-- **The EMPO paper's long-term power fails (L3b)** [a sketch; stated, not claimed]: two
trajectories of the same probability `z` and different values of `T`; that the four laws are
realised is not checked. -/
def PaperL3bFails : Prop :=
  ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
    ¬ AxiomL3b (paperTP γh ζ ξ γr η) (paperLP γh ζ ξ γr η ρ) (firstDomain ℝ)

/-! ### Implications between readings

Proved by unfolding the definitions: the premises of the weaker statement give those of the
stronger, except where a hypothesis of the domain is named. -/

section Relations

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- **implications between the readings at the level C, on every domain** -/
theorem ReadingRelationsC :
    ∀ (𝒟 : SyncDomain K) (C : SyncGACObject K),
      (AxiomC1c C 𝒟 → AxiomC1a C 𝒟) ∧ (AxiomC1d C 𝒟 → AxiomC1a C 𝒟) ∧
      (AxiomC1a C 𝒟 → AxiomC1b C 𝒟) ∧ (AxiomC3 C 𝒟 → AxiomC3w C 𝒟) ∧
      (AxiomC4a C 𝒟 → AxiomC4c C 𝒟) ∧ (AxiomC4c C 𝒟 → AxiomC4b C 𝒟) ∧
      (AxiomC6c C 𝒟 → AxiomC6a C 𝒟) ∧ (AxiomC6a C 𝒟 → AxiomC6b C 𝒟) := by
  intro 𝒟 C
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h n₁ n₂ St Ar₁ Ah₁ Γ₁ Ar₂ Ah₂ Γ₂ M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hM₁ hM₂ hg₁ hg₂ ht hr
    apply h M₁ π₁ h₁ g₁ s M₂ π₂ h₂ g₂ s hM₁ hM₂ hg₁ hg₂
    unfold SyncForm.hitLaw
    rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map, hr, ht]
  · intro h n₁ n₂ St Ar₁ Ah₁ Γ₁ Ar₂ Ah₂ Γ₂ M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hM₁ hM₂ hg₁ hg₂ ht hr
    exact h M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hM₁ hM₂ hg₁ hg₂ hr fun _ _ x _ => congrFun ht x
  · intro h n St Ar Ah Γ₁ Γ₂ M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hM₁ hM₂ _ hg₁ hg₂ ht hr
    exact h M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hM₁ hM₂ hg₁ hg₂ ht hr
  · intro h n St Ar Ah Γ M πr hh g s hM hg
    obtain ⟨h1, h2⟩ := h M πr hh g s hM hg
    exact ⟨h1, fun hs => (h2 hs).le⟩
  · intro h n St Ar Ah Γ M πr h₁ h₂ g₁ g₂ s₁ s₂ hM hg₁ hg₂ ht₁ hT₁ ht₂ hT₂ hℓ
    exact h _ _ _ ⟨n, St, Ar, Ah, Γ, M, πr, h₁, g₁, s₁, hM, hg₁, ht₁, hT₁, rfl, rfl⟩
      ⟨n, St, Ar, Ah, Γ, M, πr, h₂, g₂, s₂, hM, hg₂, ht₂, hT₂, hℓ.symm, rfl⟩
  · intro h n St Ar Ah Γ M πr hh g s₁ s₂ hM hg ht₁ hT₁ ht₂ hT₂ hℓ
    exact h M πr hh hh g g s₁ s₂ hM hg hg ht₁ hT₁ ht₂ hT₂ hℓ
  · intro h μ₁ μ₂ p x x' c₁ c₂ c₁' c₂' hp h1 h2 h3 h4
    have hnn : ∀ z : K, ∀ y, 0 ≤ (Finsupp.single z p : Meas K K) y := fun z y => by
      by_cases hzy : z = y <;> simp [hzy, hp.le]
    exact h μ₁ μ₂ (Finsupp.single x p) (Finsupp.single x' p) c₁ c₂ c₁' c₂' (hnn x) (hnn x')
      (by simp [Meas.mass, Finsupp.sum_single_index]) h1 h2 h3 h4
  · intro h μ₁ μ₂ p x x' c₁ c₂ c₁' c₂' hp _ _ h1 h2 h3 h4
    exact h μ₁ μ₂ p x x' c₁ c₂ c₁' c₂' hp h1 h2 h3 h4

/-- **(C1a) follows from (C2a), (C3w) and (C4a) on the first domain** [a sketch; stated, not
claimed]: by induction on the rank, the capability at a state is fixed by the law of the
trajectories from it and the set of states of the goal. -/
def FindingC1aFromC4a : Prop :=
  ∀ C : SyncGACObject K, AxiomC2a C (firstDomain K) → AxiomC3w C (firstDomain K) →
    AxiomC4a C (firstDomain K) → AxiomC1a C (firstDomain K)

omit [IsStrictOrderedRing K] in
/-- **implications between the readings at the level I, on every domain** -/
theorem ReadingRelationsI :
    ∀ (𝒟 : SyncDomain K) (C : SyncGACObject K) (I : SyncIPObject K),
      (AxiomI1a C I 𝒟 → AxiomI1c C I 𝒟) ∧ (AxiomI7 I 𝒟 → AxiomI7o I 𝒟) := by
  intro 𝒟 C I
  refine ⟨?_, ?_⟩
  · intro h n St Ar Ah Γ M π₁ π₂ hh s₁ s₂ hM₁ hM₂ he
    exact h _ _ _ ⟨n, St, Ar, Ah, Γ, M, π₁, hh, s₁, hM₁, rfl, rfl⟩
      ⟨n, St, Ar, Ah, Γ, M, π₂, hh, s₂, hM₂, he.symm, rfl⟩
  · intro h n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ hh s₁ s₂ hM₁ hM₂ hD hO₁ hO₂
    obtain ⟨T₁, hT₁, e₁⟩ := hO₁
    obtain ⟨T₂, hT₂, e₂⟩ := hO₂
    exact h M₁ π₁ M₂ π₂ hh s₁ s₂ hM₁ hM₂ hD ⟨T₁, T₂, hT₁, hT₂, e₁.trans e₂.symm⟩

omit [IsStrictOrderedRing K] in
/-- **(I1b) implies (I1a) on the first domain.**  (I1b) says nothing about the empty profile,
so on a domain that realises it (a human without goals) the implication can fail; on the first
domain coverage makes every realised profile non-empty. -/
theorem ReadingRelationsIFirst :
    ∀ (C : SyncGACObject K) (I : SyncIPObject K),
      AxiomI1b C I (firstDomain K) → AxiomI1a C I (firstDomain K) := by
  intro C I h m v v' h1 h2
  have hm : m ≠ 0 := by
    obtain ⟨n, St, Ar, Ah, Γ, M, πr, hh, s, ⟨hWF, -⟩, hcap, -⟩ := h1
    have hW : M.WF := hWF
    obtain ⟨g, hg, -⟩ := hW.coverage hh s
    rw [← hcap, capProfile, Ne, Multiset.coe_eq_zero, List.map_eq_nil_iff]
    exact List.ne_nil_of_mem hg
  exact h m m v v' hm hm rfl h1 h2

omit [IsStrictOrderedRing K] in
/-- **implications between the readings at the level P, on every domain** -/
theorem ReadingRelationsP :
    ∀ (𝒟 : SyncDomain K) (I : SyncIPObject K) (P : SyncPPObject K),
      (AxiomP1b I P 𝒟 → AxiomP1a I P 𝒟) ∧ (AxiomP1a I P 𝒟 → AxiomP1c I P 𝒟) ∧
      (AxiomP1a I P 𝒟 → AxiomP0a I P 𝒟) ∧ (AxiomP7a I P 𝒟 → AxiomP7b I P 𝒟) ∧
      (AxiomP8b P 𝒟 → AxiomP8a P 𝒟) ∧ (AxiomP8a P 𝒟 → AxiomP8o P 𝒟) := by
  intro 𝒟 I P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h m v v' h1 h2
    have hm : m ≠ 0 := by
      obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, -, -, hne, hprof, -⟩ := h1
      rw [← hprof, ipProfile, Ne, Multiset.coe_eq_zero, List.map_eq_nil_iff]
      exact hne
    exact h m m v v' hm hm rfl h1 h2
  · intro h n St Ar Ah Γ M π₁ π₂ who₁ who₂ s₁ s₂ hM₁ hM₂ hn₁ he₁ hn₂ he₂ hp
    exact h _ _ _ ⟨n, St, Ar, Ah, Γ, M, π₁, who₁, s₁, hM₁, hn₁, he₁, rfl, rfl⟩
      ⟨n, St, Ar, Ah, Γ, M, π₂, who₂, s₂, hM₂, hn₂, he₂, hp.symm, rfl⟩
  · intro h n St Ar Ah Γ M πr s St' Ar' Ah' Γ' M' πr' s' who hM hM' hnd hne heq
    refine h (ipProfile I M πr who s) _ _ ⟨n, St, Ar, Ah, Γ, M, πr, who, s, hM, hnd, hne, rfl, rfl⟩
      ⟨n, St', Ar', Ah', Γ', M', πr', who, s', hM', hnd, hne, ?_, rfl⟩
    unfold ipProfile
    congr 1
    exact List.map_congr_left fun h' hh' => (heq h' hh').symm
  · intro h r
    obtain ⟨x₁, x₂, hlt, hall⟩ := h
    exact ⟨x₁, x₂, hlt, fun x₃ v v' h3 h1 h2 => hall x₃ r v v' h3 h1 h2⟩
  · intro h St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ hM₁ hM₂ hD hS
    exact h M₁ π₁ M₂ π₂ 0 s₁ s₂ hM₁ hM₂ hD hS
  · intro h St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ hM₁ hM₂ hD hO₁ hO₂
    obtain ⟨T₁, hT₁, e₁⟩ := hO₁
    obtain ⟨T₂, hT₂, e₂⟩ := hO₂
    exact h M₁ π₁ M₂ π₂ s₁ s₂ hM₁ hM₂ hD ⟨T₁, T₂, hT₁, hT₂, e₁.trans e₂.symm⟩

omit [IsStrictOrderedRing K] in
/-- **implications between the readings at the level T, on every domain** -/
theorem ReadingRelationsT :
    ∀ (𝒟 : SyncDomain K) (P : SyncPPObject K) (T : SyncTPObject K),
      (AxiomT1c P T 𝒟 → AxiomT1a P T 𝒟) ∧ (AxiomT1a P T 𝒟 → AxiomT1d P T 𝒟) ∧
      (AxiomT5b P T 𝒟 → AxiomT5a P T 𝒟) ∧ (AxiomT7a P T 𝒟 → AxiomT7d P T 𝒟) ∧
      (AxiomT8a T 𝒟 → AxiomT8c T 𝒟) := by
  intro 𝒟 P T
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h xs v v' h1 h2
    obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, rest, hM, hnd, hne, -, hseq, hval⟩ := h1
    obtain ⟨n', St', Ar', Ah', Γ', M', πr', who', s', rest', hM', hnd', hne', -, hseq', hval'⟩ :=
      h2
    exact h xs v v' ⟨n, St, Ar, Ah, Γ, M, πr, who, s, rest, hM, hnd, hne, hseq, hval⟩
      ⟨n', St', Ar', Ah', Γ', M', πr', who', s', rest', hM', hnd', hne', hseq', hval'⟩
  · intro h n St Ar Ah Γ M π₁ π₂ who₁ who₂ s₁ s₂ rest₁ rest₂ hM₁ hM₂ hn₁ he₁ hn₂ he₂ hp₁ hp₂
      hseq
    exact h _ _ _ ⟨n, St, Ar, Ah, Γ, M, π₁, who₁, s₁, rest₁, hM₁, hn₁, he₁, hp₁, rfl, rfl⟩
      ⟨n, St, Ar, Ah, Γ, M, π₂, who₂, s₂, rest₂, hM₂, hn₂, he₂, hp₂, hseq.symm, rfl⟩
  · intro h xs ys z a b a' b' h1 h2 h3 h4 hab
    exact (h xs ys z a b a' b' h1 h2 h3 h4).1 hab
  · intro h xs ys δ a b a' b' hδ _ h1 h2 h3 h4 hab
    exact h xs ys δ a b a' b' hδ h1 h2 h3 h4 hab
  · intro h St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ rest₁ rest₂ hM₁ hM₂ hD _ _ hO₁ hO₂
      hp₁ hp₂
    exact h M₁ π₁ M₂ π₂ s₁ s₂ rest₁ rest₂ hM₁ hM₂ hD hO₁ hO₂ hp₁ hp₂

/-- **(T1a) implies (T1b) on the first domain** [by hand]: a trajectory of positive probability
under a policy of the robot and the believed behaviour without a goal is a possible one. -/
theorem ReadingRelationsTFirst :
    ∀ (P : SyncPPObject K) (T : SyncTPObject K),
      AxiomT1a P T (firstDomain K) → AxiomT1b P T (firstDomain K) := by
  sorry

omit [IsStrictOrderedRing K] in
/-- **implications between the readings at the level L, on every domain** -/
theorem ReadingRelationsL :
    ∀ (𝒟 : SyncDomain K) (T : SyncTPObject K) (L : SyncLPObject K),
      (AxiomL1a T L 𝒟 → AxiomL1b T L 𝒟) ∧ (AxiomL5a L 𝒟 → AxiomL5c L 𝒟) := by
  intro 𝒟 T L
  refine ⟨?_, ?_⟩
  · intro h n St Ar Ah Γ M π₁ π₂ who₁ who₂ s₁ s₂ hM₁ hM₂ hn₁ he₁ hn₂ he₂ hℓ
    exact h _ _ _ ⟨n, St, Ar, Ah, Γ, M, π₁, who₁, s₁, hM₁, hn₁, he₁, rfl, rfl⟩
      ⟨n, St, Ar, Ah, Γ, M, π₂, who₂, s₂, hM₂, hn₂, he₂, hℓ.symm, rfl⟩
  · intro h St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ hM₁ hM₂ hD _ _ hO₁ hO₂
    exact h M₁ π₁ M₂ π₂ s₁ s₂ hM₁ hM₂ hD hO₁ hO₂

end Relations

end SafeAgents

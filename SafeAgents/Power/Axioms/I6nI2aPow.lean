import SafeAgents.Power.Axioms.I6nI2aZero
import SafeAgents.Power.Axioms.LevelCSelectionForms
import SafeAgents.Power.Axioms.TickPowMono

/-!
# (M7) under the power form of the capability: (I6n) conflicts with (I2a)

Under the forms `SMGACPowForm` and `TickGACPowForm` of the level C (plan task 3.8 (d)) the six
profiles that the argument of (M7) reads are realised, so the conflict of
`SafeAgents/Power/Axioms/I6nI2aZero.lean` needs no hypothesis on realised profiles: for every
capability object of the power form, no individual power meets (I4b), (I2a) and (I6n).

## What is here

* `I6nI2a.tgS`, `I6nI2a.profile_gsit`, `I6nI2a.sm_real`: in the gadget `SMPowMono.gsit` without
  waits, with `k` goals of the target `goalT` and `m ≥ 1` of the target `endT`, the profile at
  `mid ()` is `m · {1} + k · {u^s}`; so every profile `m · {1} + k · {y}`, `y ∈ [0, 1]`, is
  realised on the SemiMarkov domain.
* `I6nI2a.profile_wsit`, `I6nI2a.tick_real`: the same in the gadget `TickPowMono.wsit` at
  `node false 0`, on the Tick domain.
* `FindingI6nI2aSMPow`, `FindingI6nI2aTickPow`: the claims (variants of `FindingI6nI2aSM` and
  `FindingI6nI2aTick`, ruling 112); `findingI6nI2aSMPow`, `findingI6nI2aTickPow`: they hold.

**Status**: every result is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace I6nI2a

open Set
open SMGadget (Mv)

/-! ### The SemiMarkov domain -/

/-- the discount of a hit at once is 1.

* `a`: the base

The result is `SMPowMono.disc a (some 0) = 1`. -/
theorem disc_zero (a : ℝ) : SMPowMono.disc a (some 0) = 1 := Real.rpow_zero a

/-- **the targets of the gadget**: `k` goals with the target `goalT`, then `m` with `endT`.

* `k`: the number of goals with the target `goalT`
* `m`: the number of goals with the target `endT`

The result is the targets of the goals `Fin (k + m)`. -/
def tgS (k m : ℕ) : Fin (k + m) → SMGadget.St Unit → Bool :=
  Fin.append (fun _ => SMPowMono.goalT) (fun _ => SMPowMono.endT)

/-- The first `k` goals have the target `goalT`.

* `k`, `m`: the numbers of goals
* `i`: the index

The result is `tgS k m (Fin.castAdd m i) = goalT`. -/
theorem tgS_left (k m : ℕ) (i : Fin k) : tgS k m (Fin.castAdd m i) = SMPowMono.goalT :=
  Fin.append_left _ _ i

/-- The last `m` goals have the target `endT`.

* `k`, `m`: the numbers of goals
* `i`: the index

The result is `tgS k m (Fin.natAdd k i) = endT`. -/
theorem tgS_right (k m : ℕ) (i : Fin m) : tgS k m (Fin.natAdd k i) = SMPowMono.endT :=
  Fin.append_right _ _ i

/-- **The profile at `mid ()` in the gadget without waits** is `m · {1} + k · {u^s}`: the event at
`mid ()` has the duration 0 and ends at `goal ()` with the probability `u`, else at `dead ()`; a
goal with the target `endT` is hit at once, one with the target `goalT` with the probability `u`.

* `C`: the capability object (implicit)
* `s`: the exponent of the form (implicit)
* `a`: the base of the form (implicit)
* `hform`: `C` has the form `SMPowMono.FormOn C s a`
* `u`: the probability of `goal ()` (implicit)
* `hu`: `u ∈ [0, 1]`
* `k`: the number of goals with the target `goalT`
* `m`: the number of goals with the target `endT` (implicit)
* `hm`: `0 < m`

The result is that equality of profiles. -/
theorem profile_gsit {C : GACObject ℝ} {s a : ℝ} (hform : SMPowMono.FormOn C s a) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (k : ℕ) {m : ℕ} (hm : 0 < m) :
    (((List.finRange (k + m)).map fun g =>
        (SMPowMono.gsit 0 0 u (k + m) (tgS k m)).capv C Mv.human g (SMGadget.St.mid ()) :
          List ℝ) : Multiset ℝ)
      = Multiset.replicate m 1 + Multiset.replicate k (u ^ s) := by
  have hj₀ : tgS k m (Fin.natAdd k ⟨0, hm⟩) = SMPowMono.endT := tgS_right k m _
  have hF : (fun g : Fin (k + m) =>
      (SMPowMono.gsit 0 0 u (k + m) (tgS k m)).capv C Mv.human g (SMGadget.St.mid ()))
      = Fin.append (fun _ : Fin k => u ^ s) (fun _ : Fin m => (1 : ℝ)) := by
    funext g
    refine Fin.addCases (fun i => ?_) (fun i => ?_) g
    · have ht := tgS_left k m i
      rw [Fin.append_left, SMPowMono.capv_mid hform le_rfl le_rfl hu _ hj₀ (Fin.castAdd m i)
        (by rw [ht]; rfl), ht]
      show (u * SMPowMono.disc a (some 0) + (1 - u) * SMPowMono.disc a none) ^ s = u ^ s
      rw [disc_zero, show SMPowMono.disc a none = 0 from rfl, mul_one, mul_zero, add_zero]
    · have ht := tgS_right k m i
      rw [Fin.append_right, SMPowMono.capv_mid hform le_rfl le_rfl hu _ hj₀ (Fin.natAdd k i)
        (by rw [ht]; rfl), ht]
      show (u * SMPowMono.disc a (some 0) + (1 - u) * SMPowMono.disc a (some 0)) ^ s = 1
      rw [disc_zero, show u * 1 + (1 - u) * 1 = (1 : ℝ) by ring, Real.one_rpow]
  rw [hF, ← List.ofFn_eq_map, List.ofFn_fin_append, List.ofFn_const, List.ofFn_const,
    ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate, add_comm]

/-- **Every profile `m · {1} + k · {y}` with `m ≥ 1` and `y ∈ [0, 1]` is realised on the
SemiMarkov domain**, for a capability of the power form: `profile_gsit` with `u = y^(1/s)`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `s`: the exponent of the form (implicit)
* `a`: the base of the form (implicit)
* `hs`: `0 < s`
* `hform`: `C` has the form `SMPowMono.FormOn C s a`
* `m`: the number of entries 1
* `k`: the number of entries `y`
* `y`: the other value
* `hm`: `0 < m`
* `hy0`: `0 ≤ y`
* `hy1`: `y ≤ 1`

The result is `∃ v, SMIPAt C I (m · {1} + k · {y}) v`. -/
theorem sm_real {C : GACObject ℝ} {I : IPObject ℝ} {s a : ℝ} (hs : 0 < s)
    (hform : SMPowMono.FormOn C s a) (m k : ℕ) (y : ℝ) (hm : 0 < m) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) :
    ∃ v, SMIPAt C I (Multiset.replicate m 1 + Multiset.replicate k y) v := by
  have hu : y ^ s⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hy0 _, Real.rpow_le_one hy0 hy1 (inv_nonneg.2 hs.le)⟩
  have hus : (y ^ s⁻¹) ^ s = y := Real.rpow_inv_rpow hy0 hs.ne'
  have hA := SMPowMono.gsit_adm (d₀ := 0) (D := 0) le_rfl le_rfl hu (Fin.natAdd k ⟨0, hm⟩)
    (tgS_right k m _)
  refine ⟨_, (SMPowMono.gsit 0 0 (y ^ s⁻¹) (k + m) (tgS k m)).toSemiMarkovSit, Mv.human,
    SMGadget.St.mid (), List.finRange (k + m), tgS k m, fun _ => 1, hA.1,
    List.mem_singleton.2 rfl, rfl, List.nodup_finRange _, rfl, ?_, rfl⟩
  have h := profile_gsit hform hu k hm
  rw [hus] at h
  exact h

/-! ### The Tick domain -/

/-- **The profile at `node false 0` in the gadget of the Tick domain** is `m · {1} + k · {u^s}`:
the event there has the duration 0 and ends at `goal false` with the probability `u`, else at
`dead false` (`TickPowMono.capv_node_A`, `TickPowMono.capv_node_E`).

* `C`: the capability object (implicit)
* `s`: the exponent of the form (implicit)
* `a`: the base of the form (implicit)
* `hform`: `C` has the form `TickPowMono.TFormOn C s a`
* `u`: the probability of the goal (implicit)
* `hu`: `u ∈ [0, 1]`
* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE` (implicit)
* `hm`: `0 < m`

The result is that equality of profiles. -/
theorem profile_wsit {C : GACObject ℝ} {s a : ℝ} (hform : TickPowMono.TFormOn C s a) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (k : ℕ) {m : ℕ} (hm : 0 < m) :
    (((List.finRange (k + m)).map fun g =>
        (TickPowMono.wsit 0 0 u k m).capv C Mv.human g (TickGadget.St.node false 0) :
          List ℝ) : Multiset ℝ)
      = Multiset.replicate m 1 + Multiset.replicate k (u ^ s) := by
  have hp : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hF : (fun g : Fin (k + m) =>
      (TickPowMono.wsit 0 0 u k m).capv C Mv.human g (TickGadget.St.node false 0))
      = Fin.append (fun _ : Fin k => u ^ s) (fun _ : Fin m => (1 : ℝ)) := by
    funext g
    refine Fin.addCases (fun i => ?_) (fun i => ?_) g
    · rw [Fin.append_left]
      exact TickPowMono.capv_node_A hform hp 0 hu hm i
    · rw [Fin.append_right]
      exact TickPowMono.capv_node_E hform hp 0 hu hm i
  rw [hF, ← List.ofFn_eq_map, List.ofFn_fin_append, List.ofFn_const, List.ofFn_const,
    ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate, add_comm]

/-- **Every profile `m · {1} + k · {y}` with `m ≥ 1` and `y ∈ [0, 1]` is realised on the Tick
domain**, for a capability of the power form: `profile_wsit` with `u = y^(1/s)`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `s`: the exponent of the form (implicit)
* `a`: the base of the form (implicit)
* `hs`: `0 < s`
* `hform`: `C` has the form `TickPowMono.TFormOn C s a`
* `m`: the number of entries 1
* `k`: the number of entries `y`
* `y`: the other value
* `hm`: `0 < m`
* `hy0`: `0 ≤ y`
* `hy1`: `y ≤ 1`

The result is `∃ v, TickIPAt C I (m · {1} + k · {y}) v`. -/
theorem tick_real {C : GACObject ℝ} {I : IPObject ℝ} {s a : ℝ} (hs : 0 < s)
    (hform : TickPowMono.TFormOn C s a) (m k : ℕ) (y : ℝ) (hm : 0 < m) (hy0 : 0 ≤ y)
    (hy1 : y ≤ 1) :
    ∃ v, TickIPAt C I (Multiset.replicate m 1 + Multiset.replicate k y) v := by
  have hu : y ^ s⁻¹ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hy0 _, Real.rpow_le_one hy0 hy1 (inv_nonneg.2 hs.le)⟩
  have hus : (y ^ s⁻¹) ^ s = y := Real.rpow_inv_rpow hy0 hs.ne'
  refine ⟨_, TickPowMono.wsit 0 0 (y ^ s⁻¹) k m, Mv.human, TickGadget.St.node false 0,
    List.finRange (k + m), TickPowMono.tg k m, fun _ => 1,
    TickPowMono.wsit_adm ⟨le_rfl, zero_le_one⟩ 0 hu k hm, List.mem_singleton.2 rfl, rfl,
    List.nodup_finRange _, rfl, ?_, rfl⟩
  have h := profile_wsit hform hu k hm
  rw [hus] at h
  exact h

end I6nI2a

/-- **(M7) on the SemiMarkov domain under the power form of the capability** (ruling 112, a
variant of `FindingI6nI2aSM`): for every capability object of the form `SMGACPowForm` (the form
of (S4) with `f` a power, the level below the claims of the level I, plan task 3.8 (d)), no
individual power meets (I4b), (I2a) and (I6n).  The form realises the profiles that the argument
reads (`I6nI2a.sm_real`), so no profile is assumed realised, unlike `FindingI6nI2aSM` and
`FindingI6nI2aSMZero`; (I1a) is not asked.
**Status**: [proved] (`findingI6nI2aSMPow`, 24 December 2026).

The claim has no parameters; inside it, for every capability object `C` and individual power `I`
on the general layer over ℝ, the hypotheses are `SMGACPowForm C` and (I4b) on the domain
(`AxiomI4bSM`).  Its conclusion: (I2a) and (I6n) (`AxiomI2aSM`, `AxiomI6nSM`) do not both
hold. -/
def FindingI6nI2aSMPow : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ), SMGACPowForm C → AxiomI4bSM C I →
    ¬ (AxiomI2aSM C I ∧ AxiomI6nSM C I)

/-- **`FindingI6nI2aSMPow` holds** [proved]: by `I6nI2a.conflict_of_ones` with the relation
`SMIPAt C I` and the profiles of `I6nI2a.sm_real`.

It has no parameters; the result is the claim `FindingI6nI2aSMPow`. -/
theorem findingI6nI2aSMPow : FindingI6nI2aSMPow :=
  fun C I ⟨_, _, hs, _, _, hform⟩ h4 h =>
    I6nI2a.conflict_of_ones (R := SMIPAt C I) h4 h.1.1 h.1.2 h.2
      fun m k y hm hy0 hy1 => I6nI2a.sm_real hs hform m k y hm hy0 hy1

/-- **(M7) on the Tick domain under the power form of the capability** (ruling 112, a variant of
`FindingI6nI2aTick`): for every capability object of the form `TickGACPowForm` (the form of (M4)
with `f` a power), no individual power meets (I4b), (I2a) and (I6n); as `FindingI6nI2aSMPow`,
with the profiles of `I6nI2a.tick_real`.  No profile is assumed realised and (I1a) is not asked.
**Status**: [proved] (`findingI6nI2aTickPow`, 24 December 2026).

The claim has no parameters; inside it, for every capability object `C` and individual power `I`
on the general layer over ℝ, the hypotheses are `TickGACPowForm C` and (I4b) on the Tick domain
(`AxiomI4bTick`).  Its conclusion: (I2a) and (I6n) (`AxiomI2aTick`, `AxiomI6nTick`) do not both
hold. -/
def FindingI6nI2aTickPow : Prop :=
  ∀ (C : GACObject ℝ) (I : IPObject ℝ), TickGACPowForm C → AxiomI4bTick C I →
    ¬ (AxiomI2aTick C I ∧ AxiomI6nTick C I)

/-- **`FindingI6nI2aTickPow` holds** [proved]: by `I6nI2a.conflict_of_ones` with the relation
`TickIPAt C I` and the profiles of `I6nI2a.tick_real`.

It has no parameters; the result is the claim `FindingI6nI2aTickPow`. -/
theorem findingI6nI2aTickPow : FindingI6nI2aTickPow :=
  fun C I ⟨_, _, hs, _, _, hform⟩ h4 h =>
    I6nI2a.conflict_of_ones (R := TickIPAt C I) h4 h.1.1 h.1.2 h.2
      fun m k y hm hy0 hy1 => I6nI2a.tick_real hs hform m k y hm hy0 hy1

end SafeAgents

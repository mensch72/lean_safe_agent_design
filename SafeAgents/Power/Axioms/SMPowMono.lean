import SafeAgents.Power.Axioms.SMIPC01Gadget
import SafeAgents.Power.Axioms.SMPowMonoScale

/-!
# The power form of the inner function from (I6a) and (I6d) on the SemiMarkov domain

The repairs `FindingI6aPowerSMMono` and `FindingI6dPowerSMMono` of `Trial/Power/SMFirstIPPow.lean`
(ruling 112) hold: under the form `SMGACPowForm` (here `FormOn C s a`), the sum form (A-I) with
`f` strictly increasing on `[0, 1]`, and (I6a) or (I6d), `f` is a power on `[0, 1]`
(`SMPowMono.power_of_i6a`, `SMPowMono.power_of_i6d`).  This is steps 2 to 4 of
`notes/phase-a-gac-ip.md`, Section 6, on the profiles with two entries of the timed part.

* The scaling argument (`SMPowMono.power_of_scale`, in `SMPowMonoScale.lean`): if every
  `c ∈ (0, 1)` keeps the strict order of the sums `f x + f y` of the pairs, `f` is a power.
* The gadget (`SMPowMono.gsit`): a sure wait `d₀` from `root` to `mid ()`, then an event of the
  duration `D` that ends in the goal with the probability `q`.  At `mid ()` the targets `goalT`
  and `endT` have the profile `{(q a^D)^s, (a^D)^s}`, every pair (`exists_pair`); at `root` the
  profile is scaled by `(a^d₀)^s`, every `c ∈ (0, 1]` (`capv_root_scale`, `exists_wait`).
* (I6a) on the gadget gives the order kept (`scale_lt_of_i6a`); (I6d), with a third goal whose
  target is `root` itself, the own goal of `root` (`gsitD_ownGoal`), gives it too
  (`scale_lt_of_i6d`).
-/

namespace SafeAgents

namespace SMPowMono

open Set

/-! ### The gadget with one branch and a sure wait before it -/

section Gadget

open SMGadget (Spec St Mv sig world mRoot mGoal mDead pol)

/-- **the target of the goal state**: `goal ()` only.

It has no parameters; the result is the target, a predicate on the states. -/
def goalT : St Unit → Bool
  | .goal _ => true
  | _ => false

/-- **the target of the end**: `goal ()` and `dead ()`.

It has no parameters; the result is the target, a predicate on the states. -/
def endT : St Unit → Bool
  | .goal _ => true
  | .dead _ => true
  | _ => false

/-- **the target of the start**: `root` only.

It has no parameters; the result is the target, a predicate on the states. -/
def rootT : St Unit → Bool := fun y => decide (y = St.root)

/-- **the two targets of the argument for (I6a)**: `goalT` and `endT`.

It has no parameters; the result is the targets of the goals `Fin 2`. -/
def tgA : Fin 2 → St Unit → Bool := ![goalT, endT]

/-- **the three targets of the argument for (I6d)**: `rootT`, `goalT` and `endT`.

It has no parameters; the result is the targets of the goals `Fin 3`. -/
def tgD : Fin 3 → St Unit → Bool := ![rootT, goalT, endT]

/-- **The expectation over the hitting time at `mid b`** of a target that does not contain
`mid b`: the event ends at `goal b` or `dead b` after `s.d b`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `n`: the number of goals
* `tgt`: the targets
* `j`: the goal
* `b`: the branch
* `hm`: `mid b` is not in the target of `j`
* `F`: the function of the hitting time

The result is the expectation, as the sum over the two ends. -/
theorem expect_hitTimeLaw_mid {ι : Type} [Fintype ι] [DecidableEq ι] (s : Spec ι) (n : ℕ)
    (tgt : Fin n → St ι → Bool) (j : Fin n) (b : ι) (hm : tgt j (St.mid b) = false)
    (F : Option ℝ → ℝ) :
    ((SMIPC01.sit s n tgt).hitTimeLaw Mv.human j (St.mid b)).expect F =
      s.q b * F (if tgt j (St.goal b) then some (s.d b) else none) +
        (1 - s.q b) * F (if tgt j (St.dead b) then some (s.d b) else none) := by
  rw [TimedSit.hitTimeLaw, FinDist.expect_map]
  show ((world s).pathLawFrom pol (St.mid b)).expect _ = _
  rw [SMGadget.expect_pathLaw_mid]
  have htg : (SMIPC01.sit s n tgt).target Mv.human j = tgt j := rfl
  simp only [htg, smul_eq_mul]
  congr 2
  · by_cases hg : tgt j (St.goal b) = true
    · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mGoal, world, hm, hg,
        SMGadget.Spec.time]
    · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mGoal, world, hm, hg]
  · by_cases hg : tgt j (St.dead b) = true
    · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mDead, world, hm, hg,
        SMGadget.Spec.time]
    · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mDead, world, hm, hg]

/-- **The expectation over the hitting time at `root`** of a target that contains `root`: the
time 0, surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `n`: the number of goals
* `tgt`: the targets
* `j`: the goal
* `hr`: `root` is in the target of `j`
* `F`: the function of the hitting time

The result is `F (some 0)`. -/
theorem expect_hitTimeLaw_self {ι : Type} [Fintype ι] [DecidableEq ι] {s : Spec ι}
    (hs : s.WF) (n : ℕ) (tgt : Fin n → St ι → Bool) (j : Fin n) (hr : tgt j St.root = true)
    (F : Option ℝ → ℝ) :
    ((SMIPC01.sit s n tgt).hitTimeLaw Mv.human j St.root).expect F = F (some 0) := by
  rw [TimedSit.hitTimeLaw, FinDist.expect_map]
  show ((world s).pathLawFrom pol St.root).expect _ = _
  rw [SMGadget.expect_pathLaw_root]
  have htg : (SMIPC01.sit s n tgt).target Mv.human j = tgt j := rfl
  have h0 : ∀ hist, (world s).hitTimeIn s.time (tgt j) St.root hist = some 0 := by
    intro hist
    simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, hr]
  simp only [htg, smul_eq_mul, h0]
  have : ∑ i, s.p i * (s.q i * F (some 0) + (1 - s.q i) * F (some 0)) =
      ∑ i, s.p i * F (some 0) := Finset.sum_congr rfl fun i _ => by ring
  rw [this, ← Finset.sum_mul, hs.p_sum, one_mul]

/-- **the discount of a hitting time**: `a^k` for a hit at `k`, 0 for no hit.

* `a`: the base

The result is the function of the hitting time. -/
noncomputable def disc (a : ℝ) : Option ℝ → ℝ := fun o => match o with
  | some k => Real.rpow a k
  | none => 0

/-- **the form `SMGACPowForm` with given `s` and `a`**: on every admissible timed situation, at the
start states, `C = (E a^τ)^s` for the hitting time `τ`.

* `C`: the capability object
* `s`: the exponent
* `a`: the base

The result is the proposition. -/
def FormOn (C : GACObject ℝ) (s a : ℝ) : Prop :=
  ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true → σ.capv C h g x = ((σ.hitTimeLaw h g x).expect (disc a)) ^ s

/-- **the gadget of the argument**: the timed gadget of `SMIPC01Gadget.lean` over the single
branch `SMFirstGAC.one d₀ D q`: a sure wait `d₀` from `root` to `mid ()`, then an event of the
duration `D` that ends at `goal ()` with the probability `q`, else at `dead ()`.

* `d₀`: the duration of the wait at `root`
* `D`: the duration of the event at `mid ()`
* `q`: the probability of `goal ()`
* `n`: the number of goals
* `tgt`: the targets

The result is the timed situation. -/
@[reducible] noncomputable def gsit (d₀ D q : ℝ) (n : ℕ) (tgt : Fin n → St Unit → Bool) :
    TimedSit ℝ :=
  SMIPC01.sit (SMFirstGAC.one d₀ D q) n tgt

/-- **The gadget is admissible** when one of its goals has the target `endT`.

* `d₀`: the duration of the wait at `root` (implicit)
* `D`: the duration of the event at `mid ()` (implicit)
* `q`: the probability of `goal ()` (implicit)
* `hd₀`: `0 ≤ d₀`
* `hD`: `0 ≤ D`
* `hq`: `q ∈ [0, 1]`
* `n`: the number of goals (implicit)
* `tgt`: the targets (implicit)
* `j₀`: the goal with the target `endT`
* `hj₀`: `tgt j₀ = endT`

The result is `(gsit d₀ D q n tgt).Adm`. -/
theorem gsit_adm {d₀ D q : ℝ} (hd₀ : 0 ≤ d₀) (hD : 0 ≤ D) (hq : q ∈ Icc (0 : ℝ) 1) {n : ℕ}
    {tgt : Fin n → St Unit → Bool} (j₀ : Fin n) (hj₀ : tgt j₀ = endT) :
    (gsit d₀ D q n tgt).Adm :=
  SMIPC01.sit_adm (SMFirstGAC.one_wf hd₀ hD hq) j₀ fun _ => by rw [hj₀]; exact ⟨rfl, rfl⟩

/-- Every `j` is a goal of the human in the gadget.

* `d₀`: the duration of the wait at `root`
* `D`: the duration of the event at `mid ()`
* `q`: the probability of `goal ()`
* `n`: the number of goals
* `tgt`: the targets
* `j`: the goal

The result is `(gsit d₀ D q n tgt).IsGoal human j`. -/
theorem gsit_isGoal (d₀ D q : ℝ) (n : ℕ) (tgt : Fin n → St Unit → Bool) (j : Fin n) :
    (gsit d₀ D q n tgt).IsGoal Mv.human j :=
  ⟨List.mem_singleton.2 rfl, (List.mem_finRange j : j ∈ List.finRange n)⟩

/-- **The wait at `root` multiplies the discount by `a^d₀`**, for a target that contains neither
`root` nor `mid ()`.

* `a`: the base (implicit)
* `ha0`: `0 < a`
* `d₀`: the duration of the wait at `root`
* `D`: the duration of the event at `mid ()`
* `q`: the probability of `goal ()`
* `n`: the number of goals
* `tgt`: the targets
* `j`: the goal
* `hr`: `root` is not in the target of `j`
* `hm`: `mid ()` is not in the target of `j`

The result is `E_root (disc a) = a ^ d₀ * E_mid (disc a)`. -/
theorem expect_root_eq {a : ℝ} (ha0 : 0 < a) (d₀ D q : ℝ) (n : ℕ)
    (tgt : Fin n → St Unit → Bool) (j : Fin n) (hr : tgt j St.root = false)
    (hm : tgt j (St.mid ()) = false) :
    ((gsit d₀ D q n tgt).hitTimeLaw Mv.human j St.root).expect (disc a) =
      a ^ d₀ * ((gsit d₀ D q n tgt).hitTimeLaw Mv.human j (St.mid ())).expect (disc a) := by
  rw [SMIPC01.expect_hitTimeLaw_root _ n tgt j hr, expect_hitTimeLaw_mid _ n tgt j () hm]
  simp only [Finset.univ_unique, Finset.sum_singleton, hm, Bool.false_eq_true, ↓reduceIte]
  simp only [SMFirstGAC.one, one_mul]
  have hadd : a ^ (d₀ + D) = a ^ d₀ * a ^ D := Real.rpow_add ha0 _ _
  by_cases hg : tgt j (St.goal ()) = true <;> by_cases hd : tgt j (St.dead ()) = true <;>
    simp [hg, hd, disc, hadd] <;> ring

/-- The expected discount at `mid ()` is not negative.

* `a`: the base (implicit)
* `ha0`: `0 < a`
* `d₀`: the duration of the wait at `root` (implicit)
* `D`: the duration of the event at `mid ()` (implicit)
* `q`: the probability of `goal ()` (implicit)
* `hq`: `q ∈ [0, 1]`
* `n`: the number of goals
* `tgt`: the targets
* `j`: the goal
* `hm`: `mid ()` is not in the target of `j`

The result is `0 ≤ E_mid (disc a)`. -/
theorem expect_nonneg_mid {a : ℝ} (ha0 : 0 < a) {d₀ D q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (tgt : Fin n → St Unit → Bool) (j : Fin n) (hm : tgt j (St.mid ()) = false) :
    0 ≤ ((gsit d₀ D q n tgt).hitTimeLaw Mv.human j (St.mid ())).expect (disc a) := by
  rw [expect_hitTimeLaw_mid _ n tgt j () hm]
  have hd : ∀ o, 0 ≤ disc a o := by
    intro o
    rcases o with _ | k
    · exact le_rfl
    · exact (Real.rpow_pos_of_pos ha0 k).le
  exact add_nonneg (mul_nonneg hq.1 (hd _)) (mul_nonneg (sub_nonneg.2 hq.2) (hd _))

/-- **The wait at `root` scales the capability by `(a^d₀)^s`**, under `FormOn C s a`, for a
target that contains neither `root` nor `mid ()`.

* `C`: the capability object (implicit)
* `s`: the exponent (implicit)
* `a`: the base (implicit)
* `hform`: `FormOn C s a`
* `ha0`: `0 < a`
* `d₀`: the duration of the wait at `root` (implicit)
* `D`: the duration of the event at `mid ()` (implicit)
* `q`: the probability of `goal ()` (implicit)
* `hd₀`: `0 ≤ d₀`
* `hD`: `0 ≤ D`
* `hq`: `q ∈ [0, 1]`
* `n`: the number of goals (implicit)
* `tgt`: the targets (implicit)
* `j₀`: the goal with the target `endT`
* `hj₀`: `tgt j₀ = endT`
* `j`: the goal
* `hr`: `root` is not in the target of `j`
* `hm`: `mid ()` is not in the target of `j`

The result is `C(root) = (a ^ d₀) ^ s * C(mid ())`. -/
theorem capv_root_scale {C : GACObject ℝ} {s a : ℝ} (hform : FormOn C s a) (ha0 : 0 < a)
    {d₀ D q : ℝ} (hd₀ : 0 ≤ d₀) (hD : 0 ≤ D) (hq : q ∈ Icc (0 : ℝ) 1) {n : ℕ}
    {tgt : Fin n → St Unit → Bool} (j₀ : Fin n) (hj₀ : tgt j₀ = endT) (j : Fin n)
    (hr : tgt j St.root = false) (hm : tgt j (St.mid ()) = false) :
    (gsit d₀ D q n tgt).capv C Mv.human j St.root =
      (a ^ d₀) ^ s * (gsit d₀ D q n tgt).capv C Mv.human j (St.mid ()) := by
  have hA := gsit_adm hd₀ hD hq j₀ hj₀
  rw [hform _ _ _ _ hA (gsit_isGoal _ _ _ _ _ _) rfl,
    hform _ _ _ _ hA (gsit_isGoal _ _ _ _ _ _) rfl,
    expect_root_eq ha0 _ _ _ _ _ j hr hm,
    Real.mul_rpow (Real.rpow_nonneg ha0.le _) (expect_nonneg_mid ha0 hq _ _ j hm)]

/-- **The capability at `mid ()`** under `FormOn C s a`, for a target that does not contain
`mid ()`.

* `C`: the capability object (implicit)
* `s`: the exponent (implicit)
* `a`: the base (implicit)
* `hform`: `FormOn C s a`
* `d₀`: the duration of the wait at `root` (implicit)
* `D`: the duration of the event at `mid ()` (implicit)
* `q`: the probability of `goal ()` (implicit)
* `hd₀`: `0 ≤ d₀`
* `hD`: `0 ≤ D`
* `hq`: `q ∈ [0, 1]`
* `n`: the number of goals (implicit)
* `tgt`: the targets (implicit)
* `j₀`: the goal with the target `endT`
* `hj₀`: `tgt j₀ = endT`
* `j`: the goal
* `hm`: `mid ()` is not in the target of `j`

The result is the capability, the `s`-th power of the expected discount over the two ends. -/
theorem capv_mid {C : GACObject ℝ} {s a : ℝ} (hform : FormOn C s a) {d₀ D q : ℝ}
    (hd₀ : 0 ≤ d₀) (hD : 0 ≤ D) (hq : q ∈ Icc (0 : ℝ) 1) {n : ℕ}
    {tgt : Fin n → St Unit → Bool} (j₀ : Fin n) (hj₀ : tgt j₀ = endT) (j : Fin n)
    (hm : tgt j (St.mid ()) = false) :
    (gsit d₀ D q n tgt).capv C Mv.human j (St.mid ()) =
      (q * disc a (if tgt j (St.goal ()) then some D else none) +
        (1 - q) * disc a (if tgt j (St.dead ()) then some D else none)) ^ s := by
  rw [hform _ _ _ _ (gsit_adm hd₀ hD hq j₀ hj₀) (gsit_isGoal _ _ _ _ _ _) rfl,
    expect_hitTimeLaw_mid _ n tgt j () hm]
  rfl

/-- **Every pair is realised at `mid ()`**: there are `D ≥ 0` and `q ∈ [0, 1]` with
`(q a^D)^s = x` and `(a^D)^s = y`.

* `s`: the exponent (implicit)
* `a`: the base (implicit)
* `hs`: `0 < s`
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `x`, `y`: the entries (implicit)
* `hxy`: `PairOK x y`

The result is the existence of `D` and `q`. -/
theorem exists_pair {s a : ℝ} (hs : 0 < s) (ha0 : 0 < a) (ha1 : a < 1) {x y : ℝ}
    (hxy : PairOK x y) :
    ∃ D q : ℝ, 0 ≤ D ∧ q ∈ Icc (0 : ℝ) 1 ∧ (q * a ^ D) ^ s = x ∧ (a ^ D) ^ s = y := by
  obtain ⟨hx0, hxy, hy0, hy1⟩ := hxy
  have hs' : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
  have hu0 : 0 < y ^ s⁻¹ := Real.rpow_pos_of_pos hy0 _
  have hu1 : y ^ s⁻¹ ≤ 1 := Real.rpow_le_one hy0.le hy1 hs'
  have haD : a ^ Real.logb a (y ^ s⁻¹) = y ^ s⁻¹ := Real.rpow_logb ha0 ha1.ne hu0
  refine ⟨Real.logb a (y ^ s⁻¹), x ^ s⁻¹ / y ^ s⁻¹, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Real.logb]
    exact div_nonneg_of_nonpos (Real.log_nonpos hu0.le hu1) (Real.log_nonpos ha0.le ha1.le)
  · exact div_nonneg (Real.rpow_nonneg hx0 _) hu0.le
  · exact (div_le_one hu0).2 (Real.rpow_le_rpow hx0 hxy hs')
  · rw [haD, div_mul_cancel₀ _ hu0.ne', Real.rpow_inv_rpow hx0 hs.ne']
  · rw [haD, Real.rpow_inv_rpow hy0.le hs.ne']

/-- **Every factor `c ∈ (0, 1]` is the scaling of a wait**: there is `d₀ ≥ 0` with
`(a^d₀)^s = c`.

* `s`: the exponent (implicit)
* `a`: the base (implicit)
* `hs`: `0 < s`
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `c`: the factor (implicit)
* `hc0`: `0 < c`
* `hc1`: `c ≤ 1`

The result is the existence of `d₀`. -/
theorem exists_wait {s a : ℝ} (hs : 0 < s) (ha0 : 0 < a) (ha1 : a < 1) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) : ∃ d₀ : ℝ, 0 ≤ d₀ ∧ (a ^ d₀) ^ s = c := by
  have hu0 : 0 < c ^ s⁻¹ := Real.rpow_pos_of_pos hc0 _
  have hu1 : c ^ s⁻¹ ≤ 1 := Real.rpow_le_one hc0.le hc1 (inv_nonneg.2 hs.le)
  refine ⟨Real.logb a (c ^ s⁻¹), ?_, ?_⟩
  · rw [Real.logb]
    exact div_nonneg_of_nonpos (Real.log_nonpos hu0.le hu1) (Real.log_nonpos ha0.le ha1.le)
  · rw [Real.rpow_logb ha0 ha1.ne hu0, Real.rpow_inv_rpow hc0.le hs.ne']

end Gadget

/-! ### The scaling keeps the order of the sums -/

section Level

open SMGadget (St Mv)

/-- **The power in the gadget has the sum form**, at every state.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `hsum`: `I` has the sum form with `f` and `F`
* `d₀`: the duration of the wait at `root` (implicit)
* `D`: the duration of the event at `mid ()` (implicit)
* `q`: the probability of `goal ()` (implicit)
* `hd₀`: `0 ≤ d₀`
* `hD`: `0 ≤ D`
* `hq`: `q ∈ [0, 1]`
* `n`: the number of goals (implicit)
* `tgt`: the targets (implicit)
* `j₀`: the goal with the target `endT`
* `hj₀`: `tgt j₀ = endT`
* `x`: the state

The result is `I(x) = F (∑_g f (C_g(x)))`. -/
theorem ipv_gsit {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ}
    (hsum : SMIPSumForm C I f F) {d₀ D q : ℝ} (hd₀ : 0 ≤ d₀) (hD : 0 ≤ D)
    (hq : q ∈ Icc (0 : ℝ) 1) {n : ℕ} {tgt : Fin n → St Unit → Bool} (j₀ : Fin n)
    (hj₀ : tgt j₀ = endT) (x : St Unit) :
    (gsit d₀ D q n tgt).ipv I Mv.human x =
      F (((List.finRange n).map fun g => f ((gsit d₀ D q n tgt).capv C Mv.human g x)).sum) := by
  rw [hsum.2.2.2.2 _ _ ⟨(gsit d₀ D q n tgt).toSemiMarkovSit, Mv.human, x, List.finRange n, tgt,
    fun _ => 1, (gsit_adm hd₀ hD hq j₀ hj₀).1, List.mem_singleton.2 rfl, rfl,
    List.nodup_finRange n, rfl, rfl, rfl⟩]
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
  rfl

/-- **(I6a) keeps the order of the sums of the pairs under every scaling**: in the gadgets
`gsit d₀ D q 2 tgA`, the profile at `mid ()` is `{x, y}` (`exists_pair`) and the wait at `root`
scales it by `c` (`exists_wait`, `capv_root_scale`).

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `s`: the exponent of the form (implicit)
* `a`: the base of the form (implicit)
* `hs`: `0 < s`
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `hform`: `C` has the form `FormOn C s a`
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6a)
* `c`: the factor (implicit)
* `hc0`: `0 < c`
* `hc1`: `c < 1`
* `x`, `y`, `x'`, `y'`: the entries of the two pairs

The result is: for pairs `(x, y)`, `(x', y')`, `f x + f y < f x' + f y'` gives
`f (c x) + f (c y) < f (c x') + f (c y')`. -/
theorem scale_lt_of_i6a {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ} {s a : ℝ}
    (hs : 0 < s) (ha0 : 0 < a) (ha1 : a < 1) (hform : FormOn C s a)
    (hsum : SMIPSumForm C I f F) (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6aSM C I)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ x y x' y', PairOK x y → PairOK x' y' → f x + f y < f x' + f y' →
      f (c * x) + f (c * y) < f (c * x') + f (c * y') := by
  have hf0 := hsum.2.1
  obtain ⟨d₀, hd₀, hc⟩ := exists_wait hs ha0 ha1 hc0 hc1.le
  intro x y x' y' hp hp' hlt
  obtain ⟨D, q, hD, hq, hx, hy⟩ := exists_pair hs ha0 ha1 hp
  obtain ⟨D', q', hD', hq', hx', hy'⟩ := exists_pair hs ha0 ha1 hp'
  have h1 : tgA 1 = endT := rfl
  -- the capabilities at `mid ()` and the scaling at `root`
  have hmid : ∀ {D q : ℝ}, 0 ≤ D → q ∈ Icc (0 : ℝ) 1 →
      (gsit d₀ D q 2 tgA).capv C Mv.human 0 (St.mid ()) = (q * a ^ D) ^ s ∧
      (gsit d₀ D q 2 tgA).capv C Mv.human 1 (St.mid ()) = (a ^ D) ^ s := by
    intro D q hD hq
    refine ⟨?_, ?_⟩
    · rw [capv_mid hform hd₀ hD hq 1 h1 0 rfl]
      simp [tgA, goalT, disc]
    · rw [capv_mid hform hd₀ hD hq 1 h1 1 rfl]
      simp [tgA, endT, disc]
      ring_nf
  have hroot : ∀ {D q : ℝ}, 0 ≤ D → q ∈ Icc (0 : ℝ) 1 → ∀ g : Fin 2,
      (gsit d₀ D q 2 tgA).capv C Mv.human g St.root =
        c * (gsit d₀ D q 2 tgA).capv C Mv.human g (St.mid ()) := by
    intro D q hD hq g
    rw [← hc]
    exact capv_root_scale hform ha0 hd₀ hD hq 1 h1 g (by fin_cases g <;> rfl)
      (by fin_cases g <;> rfl)
  -- the powers
  have hsum2 : ∀ {D q : ℝ}, 0 ≤ D → q ∈ Icc (0 : ℝ) 1 → ∀ z : St Unit,
      (gsit d₀ D q 2 tgA).ipv I Mv.human z =
        F (f ((gsit d₀ D q 2 tgA).capv C Mv.human 0 z) +
          f ((gsit d₀ D q 2 tgA).capv C Mv.human 1 z)) := by
    intro D q hD hq z
    rw [ipv_gsit hsum hd₀ hD hq 1 h1 z]
    simp [List.finRange_succ]
  have hFm := hsum.2.2.2.1
  obtain ⟨hx0, hxy, hy0, hy1⟩ := hp
  obtain ⟨hx0', hxy', hy0', hy1'⟩ := hp'
  have hpos : ∀ u v : ℝ, 0 ≤ u → u ≤ v → 0 < v → v ≤ 1 → f u + f v ∈ Ioi (0 : ℝ) := fun u v hu
      huv hv hv1 => add_pos_of_nonneg_of_pos (f_nonneg hfm hf0 ⟨hu, huv.trans hv1⟩)
        (f_pos hfm hf0 hv hv1)
  have hcm : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → c * u ≤ 1 := fun u hu0 hu1 =>
    (mul_le_of_le_one_left hu0 hc1.le).trans hu1
  have hlt2 := hI6 (gsit d₀ D q 2 tgA).toSemiMarkovSit Mv.human St.root (St.mid ())
    (gsit d₀ D' q' 2 tgA).toSemiMarkovSit Mv.human St.root (St.mid ()) c
    (gsit_adm hd₀ hD hq 1 h1).1 (gsit_adm hd₀ hD' hq' 1 h1).1 (List.mem_singleton.2 rfl)
    (List.mem_singleton.2 rfl) hc0 hc1 (fun g _ => hroot hD hq g) (fun g _ => hroot hD' hq' g)
    (by
      rw [hsum2 hD hq, hsum2 hD' hq', (hmid hD hq).1, (hmid hD hq).2, (hmid hD' hq').1,
        (hmid hD' hq').2, hx, hy, hx', hy']
      exact hFm (hpos x y hx0 hxy hy0 hy1) (hpos x' y' hx0' hxy' hy0' hy1') hlt)
  rw [hsum2 hD hq, hsum2 hD' hq', hroot hD hq 0, hroot hD hq 1, hroot hD' hq' 0,
    hroot hD' hq' 1, (hmid hD hq).1, (hmid hD hq).2, (hmid hD' hq').1, (hmid hD' hq').2, hx, hy,
    hx', hy'] at hlt2
  exact (hFm.lt_iff_lt
    (hpos _ _ (mul_nonneg hc0.le hx0) (mul_le_mul_of_nonneg_left hxy hc0.le) (mul_pos hc0 hy0)
      (hcm y hy0.le hy1))
    (hpos _ _ (mul_nonneg hc0.le hx0') (mul_le_mul_of_nonneg_left hxy' hc0.le)
      (mul_pos hc0 hy0') (hcm y' hy0'.le hy1'))).1 hlt2

/-- **(I6a) with the form and an increasing inner function gives a power**: `power_of_scale`
with `scale_lt_of_i6a`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `s`: the exponent of the form (implicit)
* `a`: the base of the form (implicit)
* `hs`: `0 < s`
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `hform`: `C` has the form `FormOn C s a`
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6a)

The result is some `α` and `ζ > 0` with `f x = α * x ^ ζ` on `[0, 1]`. -/
theorem power_of_i6a {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ} {s a : ℝ}
    (hs : 0 < s) (ha0 : 0 < a) (ha1 : a < 1) (hform : FormOn C s a)
    (hsum : SMIPSumForm C I f F) (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6aSM C I) :
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = α * x ^ ζ :=
  power_of_scale hsum.1 hfm hsum.2.1 fun _ hc0 hc1 =>
    scale_lt_of_i6a hs ha0 ha1 hform hsum hfm hI6 hc0 hc1

/-- **`root` waits `d₀` surely before `mid ()`** in the gadget.

* `d₀`: the duration of the wait at `root`
* `D`: the duration of the event at `mid ()`
* `q`: the probability of `goal ()`
* `n`: the number of goals
* `tgt`: the targets

The result is `WaitsThen root (mid ()) d₀`. -/
theorem gsit_waitsThen (d₀ D q : ℝ) (n : ℕ) (tgt : Fin n → St Unit → Bool) :
    (gsit d₀ D q n tgt).W.toEventGameForm.WaitsThen St.root (St.mid ()) d₀ := by
  refine ⟨rfl, fun _ _ => rfl, fun m hm hsrc => ?_⟩
  obtain ⟨j, rfl | rfl | rfl⟩ := SMGadget.isMove_cases hm
  · refine ⟨rfl, rfl, ?_⟩
    simp [SMGadget.world, SMGadget.mRoot, SMGadget.Spec.time, SMFirstGAC.one]
  · exact absurd hsrc (by simp [SMGadget.mGoal])
  · exact absurd hsrc (by simp [SMGadget.mDead])

/-- **The goal 0 of `tgD` is the own goal of `root`**: its target is `root`, and the others do
not contain `root`.

* `d₀`: the duration of the wait at `root`
* `D`: the duration of the event at `mid ()`
* `q`: the probability of `goal ()`

The result is `OwnGoalAt human root`. -/
theorem gsitD_ownGoal (d₀ D q : ℝ) :
    (gsit d₀ D q 3 tgD).H.OwnGoalAt Mv.human St.root := by
  refine ⟨0, (List.mem_finRange 0 : (0 : Fin 3) ∈ List.finRange 3), rfl, fun g _ hg => ?_⟩
  refine ⟨tgD g, rfl, ?_⟩
  fin_cases g
  · exact absurd rfl hg
  · rfl
  · rfl

/-- **(I6d) keeps the order of the sums of the pairs under every scaling**: in the gadgets
`gsit d₀ D q 3 tgD`, the profile at `mid ()` is `{0, x, y}` and at `root` it is `{1, c x, c y}`,
with the own goal at `root` (`gsitD_ownGoal`) and the sure wait (`gsit_waitsThen`).

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `s`: the exponent of the form (implicit)
* `a`: the base of the form (implicit)
* `hs`: `0 < s`
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `hform`: `C` has the form `FormOn C s a`
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6d)
* `c`: the factor (implicit)
* `hc0`: `0 < c`
* `hc1`: `c < 1`
* `x`, `y`, `x'`, `y'`: the entries of the two pairs

The result is: for pairs `(x, y)`, `(x', y')`, `f x + f y < f x' + f y'` gives
`f (c x) + f (c y) < f (c x') + f (c y')`. -/
theorem scale_lt_of_i6d {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ} {s a : ℝ}
    (hs : 0 < s) (ha0 : 0 < a) (ha1 : a < 1) (hform : FormOn C s a)
    (hsum : SMIPSumForm C I f F) (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6dSM I)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ x y x' y', PairOK x y → PairOK x' y' → f x + f y < f x' + f y' →
      f (c * x) + f (c * y) < f (c * x') + f (c * y') := by
  have hf0 := hsum.2.1
  obtain ⟨d₀, hd₀, hc⟩ := exists_wait hs ha0 ha1 hc0 hc1.le
  intro x y x' y' hp hp' hlt
  obtain ⟨D, q, hD, hq, hx, hy⟩ := exists_pair hs ha0 ha1 hp
  obtain ⟨D', q', hD', hq', hx', hy'⟩ := exists_pair hs ha0 ha1 hp'
  have h2 : tgD 2 = endT := rfl
  have hmid : ∀ {D q : ℝ}, 0 ≤ D → q ∈ Icc (0 : ℝ) 1 →
      (gsit d₀ D q 3 tgD).capv C Mv.human 0 (St.mid ()) = 0 ∧
      (gsit d₀ D q 3 tgD).capv C Mv.human 1 (St.mid ()) = (q * a ^ D) ^ s ∧
      (gsit d₀ D q 3 tgD).capv C Mv.human 2 (St.mid ()) = (a ^ D) ^ s := by
    intro D q hD hq
    refine ⟨?_, ?_, ?_⟩
    · rw [capv_mid hform hd₀ hD hq 2 h2 0 rfl]
      simp [tgD, rootT, disc, Real.zero_rpow hs.ne']
    · rw [capv_mid hform hd₀ hD hq 2 h2 1 rfl]
      simp [tgD, goalT, disc]
    · rw [capv_mid hform hd₀ hD hq 2 h2 2 rfl]
      simp [tgD, endT, disc]
      ring_nf
  have hroot0 : ∀ {D q : ℝ}, 0 ≤ D → q ∈ Icc (0 : ℝ) 1 →
      (gsit d₀ D q 3 tgD).capv C Mv.human 0 St.root = 1 := by
    intro D q hD hq
    rw [hform _ _ _ _ (gsit_adm hd₀ hD hq 2 h2) (gsit_isGoal _ _ _ _ _ _) rfl,
      expect_hitTimeLaw_self (SMFirstGAC.one_wf hd₀ hD hq) 3 tgD 0 rfl]
    simp [disc]
  have hroot : ∀ {D q : ℝ}, 0 ≤ D → q ∈ Icc (0 : ℝ) 1 → ∀ g : Fin 3, g ≠ 0 →
      (gsit d₀ D q 3 tgD).capv C Mv.human g St.root =
        c * (gsit d₀ D q 3 tgD).capv C Mv.human g (St.mid ()) := by
    intro D q hD hq g hg
    rw [← hc]
    refine capv_root_scale hform ha0 hd₀ hD hq 2 h2 g ?_ ?_ <;>
      (fin_cases g <;> first | exact absurd rfl hg | rfl)
  have hsum3 : ∀ {D q : ℝ}, 0 ≤ D → q ∈ Icc (0 : ℝ) 1 → ∀ z : St Unit,
      (gsit d₀ D q 3 tgD).ipv I Mv.human z =
        F (f ((gsit d₀ D q 3 tgD).capv C Mv.human 0 z) +
          (f ((gsit d₀ D q 3 tgD).capv C Mv.human 1 z) +
            f ((gsit d₀ D q 3 tgD).capv C Mv.human 2 z))) := by
    intro D q hD hq z
    rw [ipv_gsit hsum hd₀ hD hq 2 h2 z]
    simp [List.finRange_succ]
  have hFm := hsum.2.2.2.1
  obtain ⟨hx0, hxy, hy0, hy1⟩ := hp
  obtain ⟨hx0', hxy', hy0', hy1'⟩ := hp'
  have hpos : ∀ u v : ℝ, 0 ≤ u → u ≤ v → 0 < v → v ≤ 1 → f u + f v ∈ Ioi (0 : ℝ) := fun u v hu
      huv hv hv1 => add_pos_of_nonneg_of_pos (f_nonneg hfm hf0 ⟨hu, huv.trans hv1⟩)
        (f_pos hfm hf0 hv hv1)
  have hcm : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → c * u ≤ 1 := fun u hu0 hu1 =>
    (mul_le_of_le_one_left hu0 hc1.le).trans hu1
  have hf1 : 0 ≤ f 1 := f_nonneg hfm hf0 ⟨zero_le_one, le_rfl⟩
  have hdom : ∀ {D q : ℝ}, 0 ≤ D → q ∈ Icc (0 : ℝ) 1 →
      semiMarkovDomain ℝ (gsit d₀ D q 3 tgD).W (gsit d₀ D q 3 tgD).H (gsit d₀ D q 3 tgD).π :=
    fun hD hq => ⟨(gsit_adm hd₀ hD hq 2 h2).1.2.1, _, _, _, (gsit_adm hd₀ hD hq 2 h2).1.1,
      (gsit_adm hd₀ hD hq 2 h2).1.2.2⟩
  have hlt2 := hI6 (gsit d₀ D q 3 tgD).W (gsit d₀ D q 3 tgD).H (gsit d₀ D q 3 tgD).π Mv.human
    St.root (St.mid ()) (gsit d₀ D' q' 3 tgD).W (gsit d₀ D' q' 3 tgD).H
    (gsit d₀ D' q' 3 tgD).π Mv.human St.root (St.mid ()) d₀ (hdom hD hq) (hdom hD' hq') hd₀
    (gsit_waitsThen _ _ _ _ _) (gsit_waitsThen _ _ _ _ _) (gsitD_ownGoal _ _ _)
    (gsitD_ownGoal _ _ _) (by
      show (gsit d₀ D q 3 tgD).ipv I Mv.human (St.mid ()) <
        (gsit d₀ D' q' 3 tgD).ipv I Mv.human (St.mid ())
      rw [hsum3 hD hq, hsum3 hD' hq', (hmid hD hq).1, (hmid hD hq).2.1, (hmid hD hq).2.2,
        (hmid hD' hq').1, (hmid hD' hq').2.1, (hmid hD' hq').2.2, hx, hy, hx', hy', hf0,
        zero_add, zero_add]
      exact hFm (hpos x y hx0 hxy hy0 hy1) (hpos x' y' hx0' hxy' hy0' hy1') hlt)
  change (gsit d₀ D q 3 tgD).ipv I Mv.human St.root <
    (gsit d₀ D' q' 3 tgD).ipv I Mv.human St.root at hlt2
  rw [hsum3 hD hq, hsum3 hD' hq', hroot0 hD hq, hroot0 hD' hq', hroot hD hq 1 (by decide),
    hroot hD hq 2 (by decide), hroot hD' hq' 1 (by decide), hroot hD' hq' 2 (by decide),
    (hmid hD hq).2.1, (hmid hD hq).2.2, (hmid hD' hq').2.1, (hmid hD' hq').2.2, hx, hy, hx',
    hy'] at hlt2
  have hA := hpos _ _ (mul_nonneg hc0.le hx0) (mul_le_mul_of_nonneg_left hxy hc0.le)
    (mul_pos hc0 hy0) (hcm y hy0.le hy1)
  have hB := hpos _ _ (mul_nonneg hc0.le hx0') (mul_le_mul_of_nonneg_left hxy' hc0.le)
    (mul_pos hc0 hy0') (hcm y' hy0'.le hy1')
  have := (hFm.lt_iff_lt (show f 1 + (f (c * x) + f (c * y)) ∈ Ioi (0 : ℝ) from
      add_pos_of_nonneg_of_pos hf1 hA)
    (show f 1 + (f (c * x') + f (c * y')) ∈ Ioi (0 : ℝ) from
      add_pos_of_nonneg_of_pos hf1 hB)).1 hlt2
  linarith

/-- **(I6d) with the form and an increasing inner function gives a power**: `power_of_scale`
with `scale_lt_of_i6d`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `s`: the exponent of the form (implicit)
* `a`: the base of the form (implicit)
* `hs`: `0 < s`
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `hform`: `C` has the form `FormOn C s a`
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6d)

The result is some `α` and `ζ > 0` with `f x = α * x ^ ζ` on `[0, 1]`. -/
theorem power_of_i6d {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ} {s a : ℝ}
    (hs : 0 < s) (ha0 : 0 < a) (ha1 : a < 1) (hform : FormOn C s a)
    (hsum : SMIPSumForm C I f F) (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6dSM I) :
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = α * x ^ ζ :=
  power_of_scale hsum.1 hfm hsum.2.1 fun _ hc0 hc1 =>
    scale_lt_of_i6d hs ha0 ha1 hform hsum hfm hI6 hc0 hc1

end Level

end SMPowMono

end SafeAgents

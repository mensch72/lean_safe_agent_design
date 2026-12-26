import SafeAgents.Power.Axioms.SMPowMono
import SafeAgents.Power.Axioms.LevelCEndPow

/-!
# (I6a) with an increasing inner function gives a power under the level C alone (SemiMarkov)

The counterpart of `I6aMono.lean` on the timed part of the SemiMarkov domain. The proved
findings `FindingI6aPowerSMMono`, `FindingI6aPowerSMCDtEndMono` and `FindingI6aPowerSMCFtEndMono`
reach the power form of the capability first (`SMGACPowForm`, from a selection axiom of the
level C and the named hypotheses Q1 for lotteries and Q3) and then scale a profile by a sure
wait. Here the level C alone is used: it gives `C = G (E a^τ)` with `G` continuous and strictly
increasing (`LevelCEndPow.sm_capv_eq`), and that is enough, because (I6a) compares two
arbitrary states of one situation.

* The gadget `psit D₁ r D₂ u`: two branches; the branch of probability 1 gives the profile
  `{G (r a^D₁), G (a^D₁)}` at `root`, and the branch of probability 0 gives the profile
  `{G (u a^D₂), G (a^D₂)}` at its own start state (`capv_psit`).
* Every pair `x ≤ y` in `[0, 1]` with `y > 0` is such a profile (`exists_pair`), so both `{x, y}`
  and `{c x, c y}` are realised in one situation, and (I6a) keeps the order of the sums under
  the scaling by every `c ∈ (0, 1)` (`scale_lt_of_i6a`).
* `SMPowMono.power_of_scale` gives the power (`power_of_i6a`, `power_of_levelC`).

No selection axiom of the level C, no named hypothesis and no hypothesis of realisation is used.
-/

namespace SafeAgents

namespace I6aMonoSM

open Set
open SMGadget (Spec St Mv)
open SMPowMono (PairOK)

/-! ### The gadget with two branches -/

/-- **the target of the goal states**: `goal b` for both branches.

It has no parameters; the result is the target, a predicate on the states. -/
def gT : St Bool → Bool
  | .goal _ => true
  | _ => false

/-- **the target of the ends**: `goal b` and `dead b` for both branches.

It has no parameters; the result is the target, a predicate on the states. -/
def eT : St Bool → Bool
  | .goal _ => true
  | .dead _ => true
  | _ => false

/-- **the two targets of the argument**: `gT` and `eT`.

It has no parameters; the result is the targets of the goals `Fin 2`. -/
def tg2 : Fin 2 → St Bool → Bool := ![gT, eT]

/-- **the specification of the gadget**: no wait at `root`; the branch `true` has the
probability 1, an event of the duration `D₁` and the probability `r` of the goal; the branch
`false` has the probability 0, an event of the duration `D₂` and the probability `u` of the goal.

* `D₁`: the duration of the event of the branch `true`
* `r`: the probability of the goal in the branch `true`
* `D₂`: the duration of the event of the branch `false`
* `u`: the probability of the goal in the branch `false`

The result is the specification, with the branches `Bool`. -/
def pspec (D₁ r D₂ u : ℝ) : Spec Bool where
  d₀ := 0
  p := fun b => bif b then 1 else 0
  d := fun b => bif b then D₁ else D₂
  q := fun b => bif b then r else u

/-- **The specification meets the laws**, for durations that are not negative and probabilities.

* `D₁`, `r`, `D₂`, `u`: the durations and the probabilities of the goal (implicit)
* `hD₁`: `0 ≤ D₁`
* `hr`: `r ∈ [0, 1]`
* `hD₂`: `0 ≤ D₂`
* `hu`: `u ∈ [0, 1]`

The result is `(pspec D₁ r D₂ u).WF`. -/
theorem pspec_wf {D₁ r D₂ u : ℝ} (hD₁ : 0 ≤ D₁) (hr : r ∈ Icc (0 : ℝ) 1) (hD₂ : 0 ≤ D₂)
    (hu : u ∈ Icc (0 : ℝ) 1) : (pspec D₁ r D₂ u).WF where
  d₀_nonneg := le_rfl
  p_nonneg := fun j => by cases j; exacts [le_rfl, zero_le_one]
  p_sum := by rw [Fintype.sum_bool]; exact add_zero 1
  d_nonneg := fun j => by cases j; exacts [hD₂, hD₁]
  q_nonneg := fun j => by cases j; exacts [hu.1, hr.1]
  q_le_one := fun j => by cases j; exacts [hu.2, hr.2]

/-- **the gadget of the argument**: the timed gadget of `SMIPC01Gadget.lean` over `pspec`, with
the two goals `tg2`.

* `D₁`: the duration of the event of the branch `true`
* `r`: the probability of the goal in the branch `true`
* `D₂`: the duration of the event of the branch `false`
* `u`: the probability of the goal in the branch `false`

The result is the timed situation. -/
@[reducible] noncomputable def psit (D₁ r D₂ u : ℝ) : TimedSit ℝ :=
  SMIPC01.sit (pspec D₁ r D₂ u) 2 tg2

/-- **The gadget is admissible**: its second goal has both ends of every branch in its target.

* `D₁`, `r`, `D₂`, `u`: the durations and the probabilities of the goal (implicit)
* `hD₁`: `0 ≤ D₁`
* `hr`: `r ∈ [0, 1]`
* `hD₂`: `0 ≤ D₂`
* `hu`: `u ∈ [0, 1]`

The result is `(psit D₁ r D₂ u).Adm`. -/
theorem psit_adm {D₁ r D₂ u : ℝ} (hD₁ : 0 ≤ D₁) (hr : r ∈ Icc (0 : ℝ) 1) (hD₂ : 0 ≤ D₂)
    (hu : u ∈ Icc (0 : ℝ) 1) : (psit D₁ r D₂ u).Adm :=
  SMIPC01.sit_adm (pspec_wf hD₁ hr hD₂ hu) 1 fun _ => ⟨rfl, rfl⟩

/-- Every `j` is a goal of the human in the gadget.

* `D₁`, `r`, `D₂`, `u`: the durations and the probabilities of the goal
* `j`: the goal

The result is `(psit D₁ r D₂ u).IsGoal human j`. -/
theorem psit_isGoal (D₁ r D₂ u : ℝ) (j : Fin 2) : (psit D₁ r D₂ u).IsGoal Mv.human j :=
  ⟨List.mem_singleton.2 rfl, (List.mem_finRange j : j ∈ List.finRange 2)⟩

/-- **The mean discount of the goal `gT` at `root`**: the branch `true` is sure, and its event
ends in the goal after `D₁` with the probability `r`.

* `a`: the factor per unit of time
* `D₁`, `r`, `D₂`, `u`: the durations and the probabilities of the goal

The result is `smDisc a (psit D₁ r D₂ u) human 0 root = r * a ^ D₁`. -/
theorem disc_root_g (a D₁ r D₂ u : ℝ) :
    LevelCEndPow.smDisc a (psit D₁ r D₂ u) Mv.human 0 St.root = r * a ^ D₁ := by
  show ((psit D₁ r D₂ u).hitTimeLaw Mv.human 0 St.root).expect (SMPowMono.disc a) = _
  rw [SMIPC01.expect_hitTimeLaw_root _ 2 tg2 0 rfl, Fintype.sum_bool]
  show (1 : ℝ) * (r * a ^ ((0 : ℝ) + D₁) + (1 - r) * 0) +
    0 * (u * a ^ ((0 : ℝ) + D₂) + (1 - u) * 0) = _
  simp only [zero_add]
  ring

/-- **The mean discount of the goal `eT` at `root`**: the branch `true` is sure, and its event
ends after `D₁`.

* `a`: the factor per unit of time
* `D₁`, `r`, `D₂`, `u`: the durations and the probabilities of the goal

The result is `smDisc a (psit D₁ r D₂ u) human 1 root = a ^ D₁`. -/
theorem disc_root_e (a D₁ r D₂ u : ℝ) :
    LevelCEndPow.smDisc a (psit D₁ r D₂ u) Mv.human 1 St.root = a ^ D₁ := by
  show ((psit D₁ r D₂ u).hitTimeLaw Mv.human 1 St.root).expect (SMPowMono.disc a) = _
  rw [SMIPC01.expect_hitTimeLaw_root _ 2 tg2 1 rfl, Fintype.sum_bool]
  show (1 : ℝ) * (r * a ^ ((0 : ℝ) + D₁) + (1 - r) * a ^ ((0 : ℝ) + D₁)) +
    0 * (u * a ^ ((0 : ℝ) + D₂) + (1 - u) * a ^ ((0 : ℝ) + D₂)) = _
  simp only [zero_add]
  ring

/-- **The mean discount of the goal `gT` at the start of the branch `false`**: its event ends in
the goal after `D₂` with the probability `u`.

* `a`: the factor per unit of time
* `D₁`, `r`, `D₂`, `u`: the durations and the probabilities of the goal

The result is `smDisc a (psit D₁ r D₂ u) human 0 (mid false) = u * a ^ D₂`. -/
theorem disc_mid_g (a D₁ r D₂ u : ℝ) :
    LevelCEndPow.smDisc a (psit D₁ r D₂ u) Mv.human 0 (St.mid false) = u * a ^ D₂ := by
  show ((psit D₁ r D₂ u).hitTimeLaw Mv.human 0 (St.mid false)).expect (SMPowMono.disc a) = _
  rw [SMPowMono.expect_hitTimeLaw_mid _ 2 tg2 0 false rfl]
  show u * a ^ D₂ + (1 - u) * 0 = _
  ring

/-- **The mean discount of the goal `eT` at the start of the branch `false`**: its event ends
after `D₂`.

* `a`: the factor per unit of time
* `D₁`, `r`, `D₂`, `u`: the durations and the probabilities of the goal

The result is `smDisc a (psit D₁ r D₂ u) human 1 (mid false) = a ^ D₂`. -/
theorem disc_mid_e (a D₁ r D₂ u : ℝ) :
    LevelCEndPow.smDisc a (psit D₁ r D₂ u) Mv.human 1 (St.mid false) = a ^ D₂ := by
  show ((psit D₁ r D₂ u).hitTimeLaw Mv.human 1 (St.mid false)).expect (SMPowMono.disc a) = _
  rw [SMPowMono.expect_hitTimeLaw_mid _ 2 tg2 1 false rfl]
  show u * a ^ D₂ + (1 - u) * a ^ D₂ = _
  ring

/-! ### The capabilities and the power in the gadget -/

/-- **the capability is a function of the mean discount**: on every admissible timed situation,
at the start states, `C = G (E a^τ)` for the hitting time `τ` (`LevelCEndPow.smDisc`). The form
that the level C gives (`LevelCEndPow.sm_capv_eq`); `SMGACPowForm` is the case of a power `G`.

* `C`: the capability object
* `G`: the function of the mean discount
* `a`: the factor per unit of time

The result is the proposition. -/
def FormOn (C : GACObject ℝ) (G : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true → σ.capv C h g x = G (LevelCEndPow.smDisc a σ h g x)

/-- **The capabilities in the gadget** under `FormOn C G a`: at `root` and at the start of the
branch `false`, for both goals.

* `C`: the capability object (implicit)
* `G`: the function of the mean discount (implicit)
* `a`: the factor per unit of time (implicit)
* `hform`: `C` has the form `FormOn C G a`
* `D₁`, `r`, `D₂`, `u`: the durations and the probabilities of the goal (implicit)
* `hA`: the gadget is admissible

The result is the four capabilities: `G (r * a ^ D₁)` and `G (a ^ D₁)` at `root`,
`G (u * a ^ D₂)` and `G (a ^ D₂)` at `mid false`. -/
theorem capv_psit {C : GACObject ℝ} {G : ℝ → ℝ} {a : ℝ} (hform : FormOn C G a)
    {D₁ r D₂ u : ℝ} (hA : (psit D₁ r D₂ u).Adm) :
    (psit D₁ r D₂ u).capv C Mv.human 0 St.root = G (r * a ^ D₁) ∧
      (psit D₁ r D₂ u).capv C Mv.human 1 St.root = G (a ^ D₁) ∧
      (psit D₁ r D₂ u).capv C Mv.human 0 (St.mid false) = G (u * a ^ D₂) ∧
      (psit D₁ r D₂ u).capv C Mv.human 1 (St.mid false) = G (a ^ D₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hform (psit D₁ r D₂ u) Mv.human 0 St.root hA (psit_isGoal _ _ _ _ 0) rfl, disc_root_g]
  · rw [hform (psit D₁ r D₂ u) Mv.human 1 St.root hA (psit_isGoal _ _ _ _ 1) rfl, disc_root_e]
  · rw [hform (psit D₁ r D₂ u) Mv.human 0 (St.mid false) hA (psit_isGoal _ _ _ _ 0) rfl,
      disc_mid_g]
  · rw [hform (psit D₁ r D₂ u) Mv.human 1 (St.mid false) hA (psit_isGoal _ _ _ _ 1) rfl,
      disc_mid_e]

/-- **The power in the gadget has the sum form**, at every state.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `hsum`: `I` has the sum form with `f` and `F`
* `D₁`, `r`, `D₂`, `u`: the durations and the probabilities of the goal (implicit)
* `hA`: the gadget is admissible
* `z`: the state

The result is `I(z) = F (f (C_0(z)) + f (C_1(z)))`. -/
theorem ipv_psit {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ}
    (hsum : SMIPSumForm C I f F) {D₁ r D₂ u : ℝ} (hA : (psit D₁ r D₂ u).Adm) (z : St Bool) :
    (psit D₁ r D₂ u).ipv I Mv.human z =
      F (f ((psit D₁ r D₂ u).capv C Mv.human 0 z) +
        f ((psit D₁ r D₂ u).capv C Mv.human 1 z)) := by
  rw [hsum.2.2.2.2 _ _ ⟨(psit D₁ r D₂ u).toSemiMarkovSit, Mv.human, z, List.finRange 2, tg2,
    fun _ => 1, hA.1, List.mem_singleton.2 rfl, rfl, List.nodup_finRange 2, rfl, rfl, rfl⟩]
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
  simp [List.finRange_succ]

/-! ### The scaling keeps the order of the sums -/

/-- **Every pair is a profile of the gadget**: for an inverse `e` of `G` on `[0, 1]` and a pair
`x ≤ y` with `y > 0`, there are `D ≥ 0` and `q ∈ [0, 1]` with `G (q a^D) = x` and `G (a^D) = y`.

* `G`: the function of the mean discount (implicit)
* `e`: its inverse on `[0, 1]` (implicit)
* `a`: the factor per unit of time (implicit)
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `hem`: `e` is strictly increasing on `[0, 1]`
* `he0`: `e 0 = 0`
* `hge`: `e` maps `[0, 1]` into `[0, 1]` and `G (e t) = t` there
* `x`, `y`: the entries (implicit)
* `hxy`: the pair is admitted (`PairOK x y`)

The result is the existence of `D` and `q`. -/
theorem exists_pair {G e : ℝ → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hem : StrictMonoOn e (Icc 0 1)) (he0 : e 0 = 0)
    (hge : ∀ t ∈ Icc (0 : ℝ) 1, e t ∈ Icc (0 : ℝ) 1 ∧ G (e t) = t) {x y : ℝ}
    (hxy : PairOK x y) :
    ∃ D q : ℝ, 0 ≤ D ∧ q ∈ Icc (0 : ℝ) 1 ∧ G (q * a ^ D) = x ∧ G (a ^ D) = y := by
  obtain ⟨hx0, hxy, hy0, hy1⟩ := hxy
  have hxm : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, hxy.trans hy1⟩
  have hym : y ∈ Icc (0 : ℝ) 1 := ⟨hy0.le, hy1⟩
  have hw0 : 0 < e y := by
    have h := hem ⟨le_rfl, zero_le_one⟩ hym hy0
    rwa [he0] at h
  have hw1 : e y ≤ 1 := (hge y hym).1.2
  have haD : a ^ Real.logb a (e y) = e y := Real.rpow_logb ha0 ha1.ne hw0
  refine ⟨Real.logb a (e y), e x / e y, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Real.logb]
    exact div_nonneg_of_nonpos (Real.log_nonpos hw0.le hw1) (Real.log_nonpos ha0.le ha1.le)
  · exact div_nonneg (hge x hxm).1.1 hw0.le
  · exact (div_le_one hw0).2 (hem.monotoneOn hxm hym hxy)
  · rw [haD, div_mul_cancel₀ _ hw0.ne', (hge x hxm).2]
  · rw [haD, (hge y hym).2]

/-- **(I6a) keeps the order of the sums of the pairs under every scaling**, for a capability that
is a function `G` of the mean discount: the gadget realises `{x, y}` at the start of its branch
`false` and `{c x, c y}` at `root`, and (I6a) compares these two states.

* `x`, `y`, `x'`, `y'`: a number
* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `G`: the function of the mean discount (implicit)
* `e`: its inverse on `[0, 1]` (implicit)
* `a`: the factor per unit of time (implicit)
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `hform`: `C` has the form `FormOn C G a`
* `hem`: `e` is strictly increasing on `[0, 1]`
* `he0`: `e 0 = 0`
* `hge`: `e` maps `[0, 1]` into `[0, 1]` and `G (e t) = t` there
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6a)
* `c`: the factor (implicit)
* `hc0`: `0 < c`
* `hc1`: `c < 1`

The result is: for pairs `(x, y)`, `(x', y')`, `f x + f y < f x' + f y'` gives
`f (c x) + f (c y) < f (c x') + f (c y')`. -/
theorem scale_lt_of_i6a {C : GACObject ℝ} {I : IPObject ℝ} {f F G e : ℝ → ℝ} {a : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hform : FormOn C G a) (hem : StrictMonoOn e (Icc 0 1))
    (he0 : e 0 = 0) (hge : ∀ t ∈ Icc (0 : ℝ) 1, e t ∈ Icc (0 : ℝ) 1 ∧ G (e t) = t)
    (hsum : SMIPSumForm C I f F) (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6aSM C I)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ x y x' y', PairOK x y → PairOK x' y' → f x + f y < f x' + f y' →
      f (c * x) + f (c * y) < f (c * x') + f (c * y') := by
  have hf0 := hsum.2.1
  have hFm := hsum.2.2.2.1
  have hcp : ∀ {s t : ℝ}, PairOK s t → PairOK (c * s) (c * t) := by
    intro s t h
    obtain ⟨hs, hst, ht, ht1⟩ := h
    exact ⟨mul_nonneg hc0.le hs, mul_le_mul_of_nonneg_left hst hc0.le, mul_pos hc0 ht,
      (mul_le_of_le_one_left ht.le hc1.le).trans ht1⟩
  have hpos : ∀ {s t : ℝ}, PairOK s t → f s + f t ∈ Ioi (0 : ℝ) := by
    intro s t h
    obtain ⟨hs, hst, ht, ht1⟩ := h
    exact add_pos_of_nonneg_of_pos (SMPowMono.f_nonneg hfm hf0 ⟨hs, hst.trans ht1⟩)
      (SMPowMono.f_pos hfm hf0 ht ht1)
  intro x y x' y' hp hp' hlt
  obtain ⟨D₂, u, hD₂, hu, hx, hy⟩ := exists_pair ha0 ha1 hem he0 hge hp
  obtain ⟨D₁, r, hD₁, hr, hcx, hcy⟩ := exists_pair ha0 ha1 hem he0 hge (hcp hp)
  obtain ⟨D₂', u', hD₂', hu', hx', hy'⟩ := exists_pair ha0 ha1 hem he0 hge hp'
  obtain ⟨D₁', r', hD₁', hr', hcx', hcy'⟩ := exists_pair ha0 ha1 hem he0 hge (hcp hp')
  have hA := psit_adm hD₁ hr hD₂ hu
  have hA' := psit_adm hD₁' hr' hD₂' hu'
  obtain ⟨hr0, hr1, hm0, hm1⟩ := capv_psit hform hA
  obtain ⟨hr0', hr1', hm0', hm1'⟩ := capv_psit hform hA'
  -- the capabilities at `root` are `c` times those at `mid false`
  have hsc : ∀ g : Fin 2, (psit D₁ r D₂ u).capv C Mv.human g St.root =
      c * (psit D₁ r D₂ u).capv C Mv.human g (St.mid false) :=
    Fin.forall_fin_two.2 ⟨(hr0.trans hcx).trans (congrArg (c * ·) (hm0.trans hx)).symm,
      (hr1.trans hcy).trans (congrArg (c * ·) (hm1.trans hy)).symm⟩
  have hsc' : ∀ g : Fin 2, (psit D₁' r' D₂' u').capv C Mv.human g St.root =
      c * (psit D₁' r' D₂' u').capv C Mv.human g (St.mid false) :=
    Fin.forall_fin_two.2 ⟨(hr0'.trans hcx').trans (congrArg (c * ·) (hm0'.trans hx')).symm,
      (hr1'.trans hcy').trans (congrArg (c * ·) (hm1'.trans hy')).symm⟩
  have hlt2 := hI6 (psit D₁ r D₂ u).toSemiMarkovSit Mv.human St.root (St.mid false)
    (psit D₁' r' D₂' u').toSemiMarkovSit Mv.human St.root (St.mid false) c hA.1 hA'.1
    (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) hc0 hc1 (fun g _ => hsc g)
    (fun g _ => hsc' g)
    (by
      rw [ipv_psit hsum hA, ipv_psit hsum hA', hm0, hm1, hm0', hm1', hx, hy, hx', hy']
      exact hFm (hpos hp) (hpos hp') hlt)
  rw [ipv_psit hsum hA, ipv_psit hsum hA', hr0, hr1, hr0', hr1', hcx, hcy, hcx', hcy'] at hlt2
  exact (hFm.lt_iff_lt (hpos (hcp hp)) (hpos (hcp hp'))).1 hlt2

/-! ### The power -/

/-- **(I6a) with an increasing inner function gives a power, for a capability that is a function
of the mean discount**: `SMPowMono.power_of_scale` with `scale_lt_of_i6a`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `G`: the function of the mean discount (implicit)
* `a`: the factor per unit of time (implicit)
* `hform`: `C` has the form `FormOn C G a`
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `hGc`: `G` is continuous on `[0, 1]`
* `hGm`: `G` is strictly increasing on `[0, 1]`
* `hG0`: `G 0 = 0`
* `hG1`: `G 1 = 1`
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6a)

The result is some `α` and `ζ > 0` with `f x = α * x ^ ζ` on `[0, 1]`. -/
theorem power_of_i6a {C : GACObject ℝ} {I : IPObject ℝ} {f F G : ℝ → ℝ} {a : ℝ}
    (hform : FormOn C G a) (ha0 : 0 < a) (ha1 : a < 1) (hGc : ContinuousOn G (Icc 0 1))
    (hGm : StrictMonoOn G (Icc 0 1)) (hG0 : G 0 = 0) (hG1 : G 1 = 1)
    (hsum : SMIPSumForm C I f F) (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6aSM C I) :
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = α * x ^ ζ := by
  obtain ⟨e, -, hem, he0, -, hge, -⟩ := SMFirstGAC.exists_inv_Icc hGc hGm hG0 hG1
  exact SMPowMono.power_of_scale hsum.1 hfm hsum.2.1 fun _ hc0 hc1 =>
    scale_lt_of_i6a ha0 ha1 hform hem he0 hge hsum hfm hI6 hc0 hc1

/-- **(I6a) with an increasing inner function gives a power, under the level C alone**, on the
timed part of the SemiMarkov domain: with (C1c), (C2a), (C3-t) and (C4-t), (C5a) read at the end
of the event, the sum form (A-I) with `f` strictly increasing on `[0, 1]` and (I6a), the inner
function is a power on `[0, 1]`.  No selection axiom of the level C ((CD-t), (CF-t)), no named
hypothesis (Q1 for lotteries, Q3) and no hypothesis of realisation is used:
`LevelCEndPow.sm_capv_eq` gives the form, and the gadgets realise the profiles.  It contains
`FindingI6aPowerSMCDtEndMono` and `FindingI6aPowerSMCFtEndMono`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a) on the timed part
* `h3`: `C` meets (C3-t) on the timed part
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `h5`: `C` meets (C5a) on the steps read at the end of the event
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6a)

The result is some `α` and `ζ > 0` with `f x = α * x ^ ζ` on `[0, 1]`. -/
theorem power_of_levelC {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ} (h1 : AxiomC1cSM C)
    (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C) (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C)
    (hsum : SMIPSumForm C I f F) (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6aSM C I) :
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = α * x ^ ζ := by
  obtain ⟨a, ha0, ha1, hC⟩ := LevelCEndPow.sm_capv_eq h1 h2 h3 h4 h5
  exact power_of_i6a (G := fun q => SMFirstGAC.lawCap C (SMFirstGAC.mixLaw q 0))
    (fun σ h g x hA hg hx => (hC σ h g x hA hg hx).2) ha0 ha1
    (SMFirstGAC.lawCap_continuousOn h1 h2 h3 h5)
    (fun q hq q' hq' hlt => SMFirstGAC.lawCap_lt h1 h2 h3 h5 le_rfl hq hq' hlt)
    (SMFirstGAC.lawCap_zero h1 h2 0) (SMFirstGAC.lawCap_one_zero h1 h3) hsum hfm hI6

end I6aMonoSM

end SafeAgents

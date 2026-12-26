import SafeAgents.Mind.BeliefPath
import SafeAgents.Models.Discount

/-!
# To keep the old belief when something impossible is perceived

Bayes' rule leaves no belief after a perception that was held impossible.  Two ways out stand side
by side: to fall back on a fixed belief (`resetAt`, in the library), or to keep the old belief
(`keepOld`, here).

* `keepOld` gives a probability always and agrees with Bayes' rule where nothing impossible comes
  (`keepOld_staysProb`, `keepOld_productForm`, `keepOld_pathConsistent`).
* Neither is independent of the order of two perceptions, even where Bayes' rule is
  (`keepOld_not_orderIndependent`, `resetAt_not_orderIndependent`), but they fail in opposite
  cases.  For `keepOld` the order matters only if each perception alone is possible and only the two
  together are not (`keepOld_order`).  For `resetAt` it matters only if one of them is impossible
  already alone (`resetAt_order`).
* So the claim that for `keepOld` the order can also matter where one perception alone is impossible
  is false (`not_OrderMattersIfOneImpossible`).
-/

namespace SafeAgents.Mind

open EventGameForm

variable {S : GameSig} {X K D Ω : Type}

/-- **Keep the old belief after something impossible**: Bayes' rule, but the belief stays as it is
if the perception had probability 0 under it.

The arguments are the model, the policy, the sensor, the belief and the perception; the result is
the new belief.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  perceptions
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq K]`: equality of the scalars can be decided
* `[DecidableEq Ω]`: equality of the perceptions can be decided

The result is this statement. -/
def keepOld [Field K] [DecidableEq K] [DecidableEq Ω] : UpdateRule S X K D Ω :=
  fun G σ see b ω =>
    if (bayesStep G σ see b ω).mass = 0 then b else normalise (bayesStep G σ see b ω)

section Verdicts

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] [DecidableEq Ω]

/-- `keepOld` agrees with Bayes' rule wherever the perception is possible.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  perceptions
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[WaitWF D]`: which laws of waiting times are admissible
* `[DecidableEq Ω]`: equality of the perceptions can be decided

The result is this statement. -/
theorem keepOld_agreesAtPositive : AgreesAtPositive (keepOld : UpdateRule S X K D Ω) := by
  intro G σ see b ω hG hσ hb hm
  rw [keepOld, ite_eq_right hm]
  exact normalise_isPosteriorOf (bayesStep_nonNeg G σ see (moveLaw_nonNeg G σ hG hσ) hb ω)

/-- `keepOld` keeps the product form: new belief times chance of the perception is the joint
weight.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  perceptions
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[WaitWF D]`: which laws of waiting times are admissible
* `[DecidableEq Ω]`: equality of the perceptions can be decided

The result is this statement. -/
theorem keepOld_productForm : ProductForm (keepOld : UpdateRule S X K D Ω) :=
  (productForm_iff_agreesAtPositive _).2 keepOld_agreesAtPositive

/-- `keepOld` always leaves a probability.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  perceptions
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[WaitWF D]`: which laws of waiting times are admissible
* `[DecidableEq Ω]`: equality of the perceptions can be decided

The result is this statement. -/
theorem keepOld_staysProb : StaysProb (keepOld : UpdateRule S X K D Ω) := by
  intro G σ see b ω hG hσ hb
  unfold keepOld
  split_ifs with hm
  · exact hb
  · exact (normalise_isProb (bayesStep_nonNeg G σ see (moveLaw_nonNeg G σ hG hσ) hb.1 ω)).2 hm

section Steps

variable (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)

omit [WaitWF D] in
/-- What follows on an impossible perception is impossible.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  perceptions
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[DecidableEq Ω]`: equality of the perceptions can be decided
* `G`, `σ`, `see`: the model, the policy and the sensor
* `b`: the measure
* `hb`: the hypothesis that it has no negative weights
* `h`: the hypothesis that its mass is 0
* `ω`: the next perception

The result is that the mass stays 0. -/
theorem mass_bayesStep_of_zero {b : FinDist K X} (hb : b.NonNeg) (h : b.mass = 0) (ω : Ω) :
    (bayesStep G σ see b ω).mass = 0 := by
  have h0 : b.toFinsupp = (FinDist.zero : FinDist K X).toFinsupp := by
    rw [← normalise_of_mass_zero hb h, normalise_zero b h, FinDist.toFinsupp_zero]
  rw [← FinDist.mass_toFinsupp, bayesStep_congr G σ see h0 ω, FinDist.mass_toFinsupp]
  simp [bayesStep, FinDist.zero, FinDist.bind, FinDist.filter, FinDist.map, FinDist.mass]

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- To divide by the mass does not change whether the next perception is possible.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  perceptions
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq Ω]`: equality of the perceptions can be decided
* `G`, `σ`, `see`: the model, the policy and the sensor
* `b`: the measure
* `h`: the hypothesis that its mass is not 0
* `ω`: the next perception

The result is the equivalence for mass 0. -/
theorem mass_bayesStep_normalise {b : FinDist K X} (h : b.mass ≠ 0) (ω : Ω) :
    (bayesStep G σ see (normalise b) ω).mass = 0 ↔ (bayesStep G σ see b ω).mass = 0 := by
  rw [normalise, bayesStep_reweight_const, FD.mass_reweight_const]
  simp [h]

variable (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {b : FinDist K X} (hb : b.NonNeg) {ω₁ ω₂ : Ω}
  (hcomm : (bayesStep G σ see (bayesStep G σ see b ω₁) ω₂).toFinsupp
    = (bayesStep G σ see (bayesStep G σ see b ω₂) ω₁).toFinsupp)
include hG hσ hb hcomm

/-- **When the order does not matter for `keepOld`**: always, except if each perception alone is
possible and the two together are not.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  perceptions
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[WaitWF D]`: which laws of waiting times are admissible
* `[DecidableEq Ω]`: equality of the perceptions can be decided
* `G`, `σ`, `see`: the model, the policy and the sensor
* `hG`, `hσ`: the hypotheses that the model is well-formed and the policy is one
* `b`: the belief
* `hb`: the hypothesis that it has no negative weights
* `ω₁`, `ω₂`: the perceptions
* `hcomm`: the hypothesis that their order does not matter for Bayes' rule
* `h`: the hypothesis that the exception does not hold

The result is that both orders give the same belief. -/
theorem keepOld_order (h : (bayesStep G σ see b ω₁).mass = 0 ∨ (bayesStep G σ see b ω₂).mass = 0 ∨
      (bayesStep G σ see (bayesStep G σ see b ω₁) ω₂).mass ≠ 0) :
    ((keepOld : UpdateRule S X K D Ω) G σ see (keepOld G σ see b ω₁) ω₂).toFinsupp
      = ((keepOld : UpdateRule S X K D Ω) G σ see (keepOld G σ see b ω₂) ω₁).toFinsupp := by
  classical
  have hm := moveLaw_nonNeg G σ hG hσ
  have hn := fun ω => bayesStep_nonNeg G σ see hm hb ω
  have hmass : (bayesStep G σ see (bayesStep G σ see b ω₁) ω₂).mass
      = (bayesStep G σ see (bayesStep G σ see b ω₂) ω₁).mass := by
    rw [← FinDist.mass_toFinsupp, hcomm, FinDist.mass_toFinsupp]
  by_cases h₁ : (bayesStep G σ see b ω₁).mass = 0
  · have h12 := mass_bayesStep_of_zero G σ see (hn ω₁) h₁ ω₂
    by_cases h₂ : (bayesStep G σ see b ω₂).mass = 0
    · simp only [keepOld, h₁, h₂, ite_true]
    · have h21 := (mass_bayesStep_normalise G σ see h₂ ω₁).2 (hmass ▸ h12)
      simp only [keepOld, h₁, h₂, ite_true, ite_false, h21]
  · by_cases h₂ : (bayesStep G σ see b ω₂).mass = 0
    · have h21 := mass_bayesStep_of_zero G σ see (hn ω₂) h₂ ω₁
      have h12 := (mass_bayesStep_normalise G σ see h₁ ω₂).2 (hmass.trans h21)
      simp only [keepOld, h₁, h₂, ite_true, ite_false, h12]
    · have h3 := (h.resolve_left h₁).resolve_left h₂
      have h12 := mt (mass_bayesStep_normalise G σ see h₁ ω₂).1 h3
      have h21 := mt (mass_bayesStep_normalise G σ see h₂ ω₁).1 (hmass ▸ h3)
      simp only [keepOld, h₁, h₂, ite_false, h12, h21]
      rw [normalise_bayesStep_normalise G σ see (hn ω₁),
        normalise_bayesStep_normalise G σ see (hn ω₂)]
      exact normalise_congr hcomm

/-- **When the order does not matter for `resetAt`**: if each perception alone is possible.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  perceptions
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[WaitWF D]`: which laws of waiting times are admissible
* `[DecidableEq Ω]`: equality of the perceptions can be decided
* `[DecidableEq K]`: equality of the scalars can be decided
* `G`, `σ`, `see`: the model, the policy and the sensor
* `hG`, `hσ`: the hypotheses that the model is well-formed and the policy is one
* `b`: the belief
* `hb`: the hypothesis that it has no negative weights
* `ω₁`, `ω₂`: the perceptions
* `hcomm`: the hypothesis that their order does not matter for Bayes' rule
* `b₀`: the belief on which the rule falls back
* `h₁`, `h₂`: the hypotheses that each perception alone is possible

The result is that both orders give the same belief. -/
theorem resetAt_order [DecidableEq K] (b₀ : FinDist K X) (h₁ : (bayesStep G σ see b ω₁).mass ≠ 0)
    (h₂ : (bayesStep G σ see b ω₂).mass ≠ 0) :
    ((resetAt b₀ : UpdateRule S X K D Ω) G σ see (resetAt b₀ G σ see b ω₁) ω₂).toFinsupp
      = ((resetAt b₀ : UpdateRule S X K D Ω) G σ see (resetAt b₀ G σ see b ω₂) ω₁).toFinsupp := by
  have hm := moveLaw_nonNeg G σ hG hσ
  have hn := fun ω => bayesStep_nonNeg G σ see hm hb ω
  have hmass : (bayesStep G σ see (bayesStep G σ see b ω₁) ω₂).mass
      = (bayesStep G σ see (bayesStep G σ see b ω₂) ω₁).mass := by
    rw [← FinDist.mass_toFinsupp, hcomm, FinDist.mass_toFinsupp]
  have h12 := mass_bayesStep_normalise G σ see h₁ ω₂
  have h21 := mass_bayesStep_normalise G σ see h₂ ω₁
  by_cases h3 : (bayesStep G σ see (bayesStep G σ see b ω₁) ω₂).mass = 0
  · simp only [resetAt, h₁, h₂, ite_false, h12.2 h3, h21.2 (hmass ▸ h3), ite_true]
  · simp only [resetAt, h₁, h₂, ite_false, mt h12.1 h3, mt h21.1 (hmass ▸ h3)]
    rw [normalise_bayesStep_normalise G σ see (hn ω₁),
      normalise_bayesStep_normalise G σ see (hn ω₂)]
    exact normalise_congr hcomm

end Steps

/-- As long as nothing impossible comes, `keepOld` and `resetAt` do the same.

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  perceptions
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[WaitWF D]`: which laws of waiting times are admissible
* `[DecidableEq Ω]`: equality of the perceptions can be decided
* `[DecidableEq K]`: equality of the scalars can be decided
* `G`, `σ`, `see`: the model, the policy and the sensor
* `hG`, `hσ`: the hypotheses that the model is well-formed and the policy is one
* `x₀`: the first state
* `b₀`: the belief on which `resetAt` falls back
* `o`: the record

The result is that the record is impossible or both rules give the same belief. -/
theorem keepOld_run_eq [DecidableEq K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (x₀ : X) (b₀ : FinDist K X)
    (o : List Ω) : (fwd G σ see (FinDist.pure x₀) o).mass = 0 ∨
      ((keepOld : UpdateRule S X K D Ω).run G σ see (FinDist.pure x₀) o).toFinsupp
        = ((resetAt b₀ : UpdateRule S X K D Ω).run G σ see (FinDist.pure x₀) o).toFinsupp := by
  have hm := moveLaw_nonNeg G σ hG hσ
  have hf := fun o => fwd_nonNeg G σ see hm (FinDist.isProb_pure (K := K) x₀).1 o
  induction o using List.reverseRecOn with
  | nil => exact .inr rfl
  | append_singleton o ω ih =>
    by_cases h0 : (fwd G σ see (FinDist.pure x₀) (o ++ [ω])).mass = 0
    · exact .inl h0
    refine .inr ?_
    have happ : fwd G σ see (FinDist.pure x₀) (o ++ [ω])
        = bayesStep G σ see (fwd G σ see (FinDist.pure x₀) o) ω := by rw [fwd_append]; rfl
    have h1 : (fwd G σ see (FinDist.pure x₀) o).mass ≠ 0 := fun h =>
      h0 (happ ▸ mass_bayesStep_of_zero G σ see (hf o) h ω)
    have hr := (resetAt_run b₀ G σ see hG hσ x₀ o).resolve_left h1
    have hk := ih.resolve_left h1
    have hne : ∀ b : FinDist K X, b.toFinsupp
        = (normalise (fwd G σ see (FinDist.pure x₀) o)).toFinsupp →
        (bayesStep G σ see b ω).mass ≠ 0 := fun b h => by
      rw [← FinDist.mass_toFinsupp, bayesStep_congr G σ see h ω, FinDist.mass_toFinsupp]
      exact mt (mass_bayesStep_normalise G σ see h1 ω).1 (happ ▸ h0)
    simp only [UpdateRule.run, List.foldl_append, List.foldl_cons, List.foldl_nil] at hr hk ⊢
    rw [keepOld, ite_eq_right (hne _ (hk.trans hr)), resetAt, ite_eq_right (hne _ hr)]
    exact normalise_congr (bayesStep_congr G σ see hk ω)

/-- **`keepOld` is right along every play that is possible.**

* `S`, `X`, `K`, `D`, `Ω`: the signature, the states, the scalars, the laws of waiting times and the
  perceptions
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[WaitWF D]`: which laws of waiting times are admissible
* `[DecidableEq Ω]`: equality of the perceptions can be decided

The result is this statement. -/
theorem keepOld_pathConsistent : PathConsistent (keepOld : UpdateRule S X K D Ω) := by
  classical
  intro G σ see x₀ o hG hσ
  have hr := resetAt_pathConsistent (Ω := Ω) (D := D) (FinDist.pure x₀ : FinDist K X) G σ see x₀ o
    hG hσ
  rcases keepOld_run_eq G σ see hG hσ x₀ (FinDist.pure x₀) o with h | h
  · intro x
    have hv : (viewLaw G σ see x₀ o).toFinsupp = (fwd G σ see (FinDist.pure x₀) o).toFinsupp := by
      ext x
      rw [fwd_eq_viewMass G σ see hG hσ, viewLaw_apply]
    have h0 : (fwd G σ see (FinDist.pure x₀) o).toFinsupp = 0 := by
      rw [← normalise_of_mass_zero (fwd_nonNeg G σ see (moveLaw_nonNeg G σ hG hσ)
        (FinDist.isProb_pure (K := K) x₀).1 o) h, normalise_zero _ h]
    rw [hv, h0]; simp [Meas.mass]
  · rwa [h]

end Verdicts

/-! ## Two readings of something that stays as it is -/

namespace Twice

/-- One player, the instrument, shows `true` or `false`. -/
def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Bool
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [true, false]

/-- The model: a state says how many readings are left and what is the case, and the latter never
changes. -/
def lab : EventGameForm sig (ℕ × Bool) ℚ where
  info := fun _ _ => ()
  pre := fun x => match x.1 with
    | 0 => ⟨[]⟩
    | _ + 1 => FinDist.pure ((), x)
  land := fun _ y _ => FinDist.pure (y.1 - 1, y.2)
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := Prod.fst

/-- The instrument shows what is the case, without errors. -/
def shows : StatePolicy sig (ℕ × Bool) ℚ := fun _ y => FinDist.pure y.2

/-- The reading is what is perceived. -/
def reading : Sensor sig (ℕ × Bool) Bool := fun _ _ a _ => a

/-- The belief that holds both cases alike likely, with two readings to come. -/
def even : FinDist ℚ (ℕ × Bool) := ⟨[((2, true), 1 / 2), ((2, false), 1 / 2)]⟩

/-- The model is well-formed. -/
theorem lab_wf : lab.WF where
  pre_nonneg x := by rcases x with ⟨_ | n, i⟩ <;> simp [lab, FinDist.NonNeg, FinDist.pure]
  pre_mass x := by
    rcases x with ⟨_ | n, i⟩ <;>
      simp [lab, EventGameForm.isTerminal, FinDist.mass, FinDist.pure]
  menu_ok x p _ := by simp [EventGameForm.menuAt, sig]
  chance_forced x p _ h := by simp [sig] at h
  land_prob _ _ _ _ _ := FinDist.isProb_pure _
  rank_lt := by
    rintro ⟨x, e, y, a, x'⟩ ⟨h1, -, h2⟩
    rcases x with ⟨_ | n, i⟩
    · obtain ⟨q, hq, -⟩ := h1; exact absurd hq List.not_mem_nil
    · have h3 : y = ((n + 1, i) : ℕ × Bool) :=
        congrArg Prod.snd (FinDist.Charges.of_pure h1)
      rw [FinDist.Charges.of_pure h2]; simp [lab, h3]
  hold_wf _ _ := WaitLaw.none_wf

/-- What the instrument shows is on its menu, with chances that add up to 1. -/
theorem shows_isPolicy : shows.IsPolicyAtDraws lab where
  onMenu _ _ a _ := by change Bool at a; cases a; exacts [.tail _ (.head _), .head _]
  prob _ _ _ _ := FinDist.isProb_pure _

/-- Two different readings together are impossible, in both orders.

* `b`: the belief, one of the two in the examples
* `h`: the hypothesis that it is one of them

The result is that the order does not matter for Bayes' rule. -/
theorem comm (b : FinDist ℚ (ℕ × Bool)) (h : b = even ∨ b = FinDist.pure (2, true)) :
    (bayesStep lab shows reading (bayesStep lab shows reading b true) false).toFinsupp
      = (bayesStep lab shows reading (bayesStep lab shows reading b false) true).toFinsupp := by
  rcases h with rfl | rfl <;> exact (FinDist.equivB_iff _ _).1 (by decide +kernel)

/-- **Only both together are impossible**: `keepOld` believes the first reading, `resetAt` falls
back in both orders. -/
theorem both_impossible :
    (keepOld lab shows reading (keepOld lab shows reading even true) false).weight (1, true) = 1 ∧
      (keepOld lab shows reading (keepOld lab shows reading even false) true).weight (1, true) = 0 ∧
      resetAt even lab shows reading (resetAt even lab shows reading even true) false = even ∧
      resetAt even lab shows reading (resetAt even lab shows reading even false) true = even := by
  exact ⟨by decide +kernel, by decide +kernel, FinDist.ext (by decide +kernel),
    FinDist.ext (by decide +kernel)⟩

/-- **One alone is impossible** for somebody who is sure of `true`: `keepOld` stays sure in both
orders, `resetAt` ends with the fallback if the impossible reading comes last, and is sure of `true`
again if it comes first. -/
theorem one_impossible :
    (keepOld lab shows reading (keepOld lab shows reading (FinDist.pure (2, true)) true)
        false).weight (1, true) = 1 ∧
      (keepOld lab shows reading (keepOld lab shows reading (FinDist.pure (2, true)) false)
        true).weight (1, true) = 1 ∧
      resetAt even lab shows reading (resetAt even lab shows reading (FinDist.pure (2, true)) true)
        false = even ∧
      (resetAt even lab shows reading (resetAt even lab shows reading (FinDist.pure (2, true))
        false) true).weight (1, true) = 1 := by
  exact ⟨by decide +kernel, by decide +kernel, FinDist.ext (by decide +kernel),
    by decide +kernel⟩

end Twice

/-- **For `keepOld` the order of two perceptions can matter** although it does not for Bayes'
rule. -/
theorem keepOld_not_orderIndependent :
    ¬ OrderIndependent (keepOld : UpdateRule Twice.sig (ℕ × Bool) ℚ (WaitLaw ℚ) Bool) := fun h => by
  have := h Twice.lab Twice.shows Twice.reading Twice.even true false Twice.lab_wf
    Twice.shows_isPolicy ((FinDist.nonNegB_iff _).1 (by decide +kernel)) (Twice.comm _ (.inl rfl))
  have h1 := DFunLike.congr_fun this (1, true)
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, Twice.both_impossible.1,
    Twice.both_impossible.2.1] at h1
  exact one_ne_zero h1

/-- **For `resetAt` the order of two perceptions can matter** although it does not for Bayes'
rule. -/
theorem resetAt_not_orderIndependent :
    ¬ OrderIndependent (resetAt Twice.even :
      UpdateRule Twice.sig (ℕ × Bool) ℚ (WaitLaw ℚ) Bool) := fun h => by
  have := h Twice.lab Twice.shows Twice.reading (FinDist.pure (2, true)) true false Twice.lab_wf
    Twice.shows_isPolicy (FinDist.isProb_pure _).1 (Twice.comm _ (.inr rfl))
  have h1 := DFunLike.congr_fun this (1, true)
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, Twice.one_impossible.2.2.1,
    Twice.one_impossible.2.2.2] at h1
  exact absurd h1 (by decide +kernel)

/-- The claim that for `keepOld` the order of two perceptions can matter where one of them is
impossible already alone, while it does not matter for Bayes' rule.  It is false
(`not_OrderMattersIfOneImpossible`). -/
def OrderMattersIfOneImpossible : Prop :=
  ∃ (S : GameSig) (X : Type) (G : EventGameForm S X ℚ) (σ : StatePolicy S X ℚ)
    (see : Sensor S X Bool) (b : FinDist ℚ X), G.WF ∧ σ.IsPolicyAtDraws G ∧ b.IsProb ∧
      (bayesStep G σ see (bayesStep G σ see b true) false).toFinsupp
        = (bayesStep G σ see (bayesStep G σ see b false) true).toFinsupp ∧
      (bayesStep G σ see b false).mass = 0 ∧
      (keepOld G σ see (keepOld G σ see b true) false).toFinsupp
        ≠ (keepOld G σ see (keepOld G σ see b false) true).toFinsupp

/-- Where one perception alone is impossible, the order never matters for `keepOld`, if it does not
matter for Bayes' rule. -/
theorem not_OrderMattersIfOneImpossible : ¬ OrderMattersIfOneImpossible := by
  rintro ⟨S, X, G, σ, see, b, hG, hσ, hb, hcomm, h0, hne⟩
  exact hne (keepOld_order G σ see hG hσ hb.1 hcomm (.inr (.inl h0)))

end SafeAgents.Mind

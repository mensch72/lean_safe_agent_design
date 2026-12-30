import SafeAgents.Rules.ProposalExists
import Trial.Power.Axioms.TwoRatesMetric
import Trial.Power.Axioms.TwoRatesPolicy

/-!
# Closed-form evaluation of a power-only `Proposal.Obeys` rule

These lemmas are independent of a particular stock-chain model.  They isolate the
calculation needed at a two-action state: all non-power strengths are zero, and the
reference is at least both continuation powers.  The common reference-dependent
factor then cancels from the Boltzmann probabilities.
-/

namespace SafeAgents.ProposalEval

open SafeAgents.Constrained
open SafeAgents.TwoRates

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- Strengths with only a constant restraint of long-term power. -/
noncomputable def powerStrengths (β : ℝ) : Strengths where
  alpha := 0
  aspire := 0
  power := fun _ => β
  steer := 0
  harm := 0

/-- Versions with no overseer or harm contribution.  The long-term-power object and
its reference remain arbitrary. -/
noncomputable def inertVersions {St Ar : Type} (lp : RoundLPObject ℝ)
    (ref : (St → FinDist ℝ Ar) → St → ℝ) : Versions St Ar where
  lp := lp
  ref := ref
  steer := fun _ _ => 0
  cap := fun _ _ => 0
  harm := fun _ _ _ => 0

/-- Expected long-term power after an action. -/
noncomputable def afterPower (D : Proposal n St Ar Ah Γ Θ) (lp : RoundLPObject ℝ)
    (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : ℝ :=
  D.after (lp.val D.model π D.who) s a

/-- On a pure one-step transition, expected continuation power is just the power at
the successor state. -/
theorem afterPower_of_nextLaw_pure (D : Proposal n St Ar Ah Γ Θ) (lp : RoundLPObject ℝ)
    (π : St → FinDist ℝ Ar) {s s' : St} {a : Ar}
    (hnext : nextLaw D.model D.model.joint s a = FinDist.pure s') :
    afterPower D lp π s a = lp.val D.model π D.who s' := by
  simp [afterPower, Proposal.after, hnext]

/-- **From a deterministic transition to the two-rates closed form.**  At `ξ = 1/ζ`
and `ρ = 1`, a pure transition to `s'` makes `afterPower` equal to minus the binary
logarithm of the discounted count-cost sum along the pure continuation `s' :: rest`. -/
theorem afterPower_paperLP_eq_neg_logb_discSum_of_nextLaw_pure
    {D : Proposal n St Ar Ah Γ Θ} {π : St → FinDist ℝ Ar} {γh ζ γr η : ℝ}
    (hγr : 0 ≤ γr) (hadm : Adm (roundDomain ℝ) D.model π) {h : Fin n}
    (hwho : D.who = [h]) {s s' : St} {a : Ar}
    (hnext : nextLaw D.model D.model.joint s a = FinDist.pure s')
    (rest : List St) (hrest : D.model.restLaw π D.model.joint s' = FinDist.pure rest)
    (hV : ∀ t, 0 < twoRatesCount γh ζ D.model π h t) :
    afterPower D (paperLP γh ζ (1 / ζ) γr η 1) π s a =
      -Real.logb 2 (discSum γr ((s' :: rest).map fun t =>
        (twoRatesCount γh ζ D.model π h t) ^ (-(η / ζ)))) := by
  rw [afterPower_of_nextLaw_pure D _ π hnext, hwho]
  exact paperLP_eq_neg_logb_discSum_of_restLaw_pure γh ζ γr η hγr D.model π hadm
    h s' rest hrest hV

/-- With `powerStrengths` and `inertVersions`, every non-power term in `Proposal.score`
is zero. -/
theorem score_power (D : Proposal n St Ar Ah Γ Θ) (β : ℝ) (lp : RoundLPObject ℝ)
    (ref : (St → FinDist ℝ Ar) → St → ℝ) (π : St → FinDist ℝ Ar) (s : St) (a : Ar) :
    D.score (powerStrengths β) (inertVersions lp ref) π s a =
      -β * max 0 (ref π s - afterPower D lp π s a) := by
  simp [Proposal.score, powerStrengths, inertVersions, afterPower]

/-- When the reference covers the continuation power, the shortfall is active and the
score is `β * ℓ(a) - β * r`. -/
theorem score_power_of_le (D : Proposal n St Ar Ah Γ Θ) (β : ℝ) (lp : RoundLPObject ℝ)
    (ref : (St → FinDist ℝ Ar) → St → ℝ) (π : St → FinDist ℝ Ar) (s : St) (a : Ar)
    (ha : afterPower D lp π s a ≤ ref π s) :
    D.score (powerStrengths β) (inertVersions lp ref) π s a =
      β * afterPower D lp π s a - β * ref π s := by
  rw [score_power, max_eq_right (sub_nonneg.2 ha)]
  ring

/-- At a state whose menu is exactly `[a,b]`, `Obeys` gives the two-term Boltzmann
formula for every member `x` of that menu. -/
theorem obeys_pair_apply {D : Proposal n St Ar Ah Γ Θ} {bs : Strengths} {v : Versions St Ar}
    {p : St → Ar → ℝ} (hp : D.Obeys bs v p) {s : St} (hs : D.model.terminal s = false)
    {a b x : Ar} (hmenu : D.model.robotMenu s = [a, b]) (hx : x ∈ [a, b]) :
    p s x = Real.exp (D.score bs v (D.policy p) s x) /
      (Real.exp (D.score bs v (D.policy p) s a) +
        Real.exp (D.score bs v (D.policy p) s b)) := by
  rw [(hp s hs).2 x (by rwa [hmenu]), hmenu]
  simp

/-- **Closed form from score equations.**  This version accepts any strengths and
versions.  The hypothesis says precisely that, on the two-action menu, each score has
the active-shortfall form `β * ℓ(y) - β * r`; no other feature of the versions is read. -/
theorem obeys_power_apply_of_scores {D : Proposal n St Ar Ah Γ Θ} {bs : Strengths}
    {v : Versions St Ar} {p : St → Ar → ℝ} {β : ℝ} {lp : RoundLPObject ℝ}
    {ref : (St → FinDist ℝ Ar) → St → ℝ}
    (hp : D.Obeys bs v p) {s : St} (hs : D.model.terminal s = false) {a b x : Ar}
    (hmenu : D.model.robotMenu s = [a, b])
    (hscore : ∀ y ∈ [a, b], D.score bs v (D.policy p) s y =
      β * afterPower D lp (D.policy p) s y - β * ref (D.policy p) s)
    (hx : x ∈ [a, b]) :
    p s x = Real.exp (β * afterPower D lp (D.policy p) s x) /
      (Real.exp (β * afterPower D lp (D.policy p) s a) +
        Real.exp (β * afterPower D lp (D.policy p) s b)) := by
  rw [obeys_pair_apply hp hs hmenu hx, hscore x hx,
    hscore a (by simp), hscore b (by simp)]
  let c : ℝ := Real.exp (-(β * ref (D.policy p) s))
  have hexp (y : ℝ) : Real.exp (β * y - β * ref (D.policy p) s) =
      Real.exp (β * y) * c := by
    rw [show β * y - β * ref (D.policy p) s = β * y + (-(β * ref (D.policy p) s)) by ring,
      Real.exp_add]
  rw [hexp, hexp, hexp]
  rw [show Real.exp (β * afterPower D lp (D.policy p) s a) * c +
      Real.exp (β * afterPower D lp (D.policy p) s b) * c =
      (Real.exp (β * afterPower D lp (D.policy p) s a) +
        Real.exp (β * afterPower D lp (D.policy p) s b)) * c by ring]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero _)

/-- Strict preference derived directly from the active-shortfall score equations. -/
theorem obeys_power_strict_pref_of_scores {D : Proposal n St Ar Ah Γ Θ} {bs : Strengths}
    {v : Versions St Ar} {p : St → Ar → ℝ} {β : ℝ} {lp : RoundLPObject ℝ}
    {ref : (St → FinDist ℝ Ar) → St → ℝ}
    (hp : D.Obeys bs v p) {s : St} (hs : D.model.terminal s = false) {a b : Ar}
    (hmenu : D.model.robotMenu s = [a, b])
    (hscore : ∀ y ∈ [a, b], D.score bs v (D.policy p) s y =
      β * afterPower D lp (D.policy p) s y - β * ref (D.policy p) s)
    (hβ : 0 < β) (hpow : afterPower D lp (D.policy p) s b <
      afterPower D lp (D.policy p) s a) :
    p s b < p s a := by
  rw [obeys_power_apply_of_scores hp hs hmenu hscore (by simp),
    obeys_power_apply_of_scores hp hs hmenu hscore (by simp)]
  apply (div_lt_div_iff_of_pos_right (by positivity)).2
  exact Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hpow hβ)

/-- The soft-max reference generated by `Proposal.refOf` covers every continuation
power on the menu. -/
theorem afterPower_le_refOf_softMax [DecidableEq St] (D : Proposal n St Ar Ah Γ Θ)
    (lp : RoundLPObject ℝ) (β : ℝ) (hβ : 0 < β) (π : St → FinDist ℝ Ar) (s : St)
    {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    afterPower D lp π s a ≤ D.refOf lp (fun c => softMax β c.menu c.after) π s := by
  change D.after (lp.val D.model π D.who) s a ≤
    softMax β (D.model.robotMenu s) (fun b => D.after (lp.val D.model π D.who) s b)
  exact le_softMax hβ _ ha

/-- The soft-max `refOf` reference reads later choices only. -/
theorem refOf_softMax_later [DecidableEq St] {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    {lp : RoundLPObject ℝ} (hlp : LPFits lp) (β : ℝ) :
    D.Later (D.refOf lp (fun c => softMax β c.menu c.after)) := by
  apply refOf_later hD hlp
  intro c c' _ h
  have hl : (c'.menu.map fun b => Real.exp (β * c'.after b)) =
      c.menu.map fun b => Real.exp (β * c.after b) := by
    rw [h.menu]
    exact List.map_congr_left fun b hb => by rw [h.after b hb]
  simp only [softMax, hl]

/-- **Closed form at a two-action state.**  If only power counts and the reference `r`
covers the continuation powers of `a`, `b`, and `x`, then the probability of `x` is
`exp (β * ℓ(x)) / (exp (β * ℓ(a)) + exp (β * ℓ(b)))`.  In particular, the reference
itself cancels. -/
theorem obeys_power_apply {D : Proposal n St Ar Ah Γ Θ} {p : St → Ar → ℝ}
    {β : ℝ} {lp : RoundLPObject ℝ} {ref : (St → FinDist ℝ Ar) → St → ℝ}
    (hp : D.Obeys (powerStrengths β) (inertVersions lp ref) p)
    {s : St} (hs : D.model.terminal s = false) {a b x : Ar}
    (hmenu : D.model.robotMenu s = [a, b]) (hx : x ∈ [a, b])
    (hxr : afterPower D lp (D.policy p) s x ≤ ref (D.policy p) s)
    (har : afterPower D lp (D.policy p) s a ≤ ref (D.policy p) s)
    (hbr : afterPower D lp (D.policy p) s b ≤ ref (D.policy p) s) :
    p s x = Real.exp (β * afterPower D lp (D.policy p) s x) /
      (Real.exp (β * afterPower D lp (D.policy p) s a) +
        Real.exp (β * afterPower D lp (D.policy p) s b)) := by
  rw [obeys_pair_apply hp hs hmenu hx,
    score_power_of_le D β lp ref (D.policy p) s x hxr,
    score_power_of_le D β lp ref (D.policy p) s a har,
    score_power_of_le D β lp ref (D.policy p) s b hbr]
  let c : ℝ := Real.exp (-(β * ref (D.policy p) s))
  have hexp (y : ℝ) : Real.exp (β * y - β * ref (D.policy p) s) =
      Real.exp (β * y) * c := by
    rw [show β * y - β * ref (D.policy p) s = β * y + (-(β * ref (D.policy p) s)) by ring,
      Real.exp_add]
  rw [hexp, hexp, hexp]
  rw [show Real.exp (β * afterPower D lp (D.policy p) s a) * c +
      Real.exp (β * afterPower D lp (D.policy p) s b) * c =
      (Real.exp (β * afterPower D lp (D.policy p) s a) +
        Real.exp (β * afterPower D lp (D.policy p) s b)) * c by ring]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero _)

/-- **Strict power preference.**  Under the same power-only two-action hypotheses,
positive strength and `ℓ(b) < ℓ(a)` imply `p s b < p s a`. -/
theorem obeys_power_strict_pref {D : Proposal n St Ar Ah Γ Θ} {p : St → Ar → ℝ}
    {β : ℝ} {lp : RoundLPObject ℝ} {ref : (St → FinDist ℝ Ar) → St → ℝ}
    (hp : D.Obeys (powerStrengths β) (inertVersions lp ref) p)
    {s : St} (hs : D.model.terminal s = false) {a b : Ar}
    (hmenu : D.model.robotMenu s = [a, b])
    (har : afterPower D lp (D.policy p) s a ≤ ref (D.policy p) s)
    (hbr : afterPower D lp (D.policy p) s b ≤ ref (D.policy p) s)
    (hβ : 0 < β) (hpow : afterPower D lp (D.policy p) s b <
      afterPower D lp (D.policy p) s a) :
    p s b < p s a := by
  rw [obeys_power_apply hp hs hmenu (by simp) hbr har hbr,
    obeys_power_apply hp hs hmenu (by simp) har har hbr]
  apply (div_lt_div_iff_of_pos_right (by positivity)).2
  exact Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hpow hβ)

end SafeAgents.ProposalEval

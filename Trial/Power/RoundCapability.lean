import SafeAgents.Power.Axioms.PaperC
import SafeAgents.Power.Axioms.Realise

/-!
# Which axioms leave exactly the EMPO paper's capability in rounds

By `firstTheoremGAC_uncond` the axioms (C1a) to (C6a) leave the form `C(s) = F (E f(C(s′)))` with
two free functions `f` and `F`. The note `notes/power-axiomatics.md`, Section 2, names three more
axioms that single out `C(s) = γ E C(s′)`. This file proves it, and it needs fewer axioms than the
note asks for.

* `AxiomCF`: **failure scaling.** If everything fails at the start with the chance `1 − p`, whatever
  happens else, the capability is `p` times as high.
* `AxiomCR`: **timing of risk.** It makes no difference whether a risk of failure comes before or
  after a sure step.
* `AxiomCD`: **consistent delay.** The second round of waiting for a sure success costs the same
  factor as the first.
* `AxiomCDs`: **sure step.** A sure step before a state multiplies the capability of this state by a
  fixed factor. If (C2a), (C3), (C6a) and (CF) hold, this is the same as (CR) and (CD) together
  (`sureStep_iff_delays`).

`roundCapability_iff`: **(C2a), (C3), (C6a), (CF) and (CDs) hold if and only if for some `γ` between
0 and 1 the capability is the mean of `γ ^ τ`**, where `τ` is the number of rounds until the goal is
reached (`paperC`). `roundCapability_iff_delays` has (CR) and (CD) in place of (CDs). No axiom says
that the capability is continuous or that it rises if a better state gets more likely. Both follow,
and so do (C1a) and (C4a) (`roundCapability_rest`). `RoundCapabilityNeeded.lean` has for each axiom
a capability that meets all others but not this one, and `RoundCapabilityForms.lean` has chances
that multiply within one step (`AxiomCM`) in place of (CF).

The proof has four steps.

* Let `γ` be the capability if the next state is in the goal for sure. If it is in the goal with the
  chance `q` and all is lost otherwise, the capability is `q γ` by (CF) (`RoundCap.curve`). So each
  law on the numbers `q γ` and 1 is the law of the next capability in some model (`RoundCap.step`).
* By (C6a) what two laws have in common can be replaced by failure without changing whether they are
  equally good (`RoundCap.cancel`).
* So a weight `r` at the number `x` is worth as much as the weight `r x` at 1 and the weight `r (1 −
  x)` at 0, and each law is worth `γ` times its mean (`RoundCap.mean`).
* `γ` is not negative. Otherwise some law from which the goal can be reached would be worth as much
  as failure, against (C2a) (`RoundCap.same_sign`).
-/

namespace SafeAgents

section Axioms

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Axiom (CF), failure scaling**: if with the chance `1 − p` the next state is one from which the
goal is never reached, whatever happens else, the capability is `p` times as high. In a formula: if
some model of the domain has the law `ℓ` of the next capability and the capability `c`, and some
model has the law `p ℓ + (1 − p) δ₀` and the capability `c'`, then `c' = p c`. For `p = 1` this
contains (C4a) (`AxiomCF.law`).

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`: the capability
* `𝒟`: the domain, a class of models in rounds

The result is that proposition. -/
def AxiomCF (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (ℓ : Meas K K) (p c c' : K), 0 ≤ p → p ≤ 1 → GACStep C 𝒟 ℓ c →
    GACStep C 𝒟 (p • ℓ + Finsupp.single 0 (1 - p)) c' → c' = p * c

/-- **Axiom (CR), timing of risk**: a risk of failure that comes one step earlier or later gives the
same capability. First a sure step to a state with the capability `y`, from which with the chance
`p` a state with the capability `x` follows and else failure; or first the risk, which with the
chance `p` leads to a state with the capability `z`, from which a state with the capability `x`
follows for sure.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`: the capability
* `𝒟`: the domain, a class of models in rounds

The result is the proposition that the capabilities `c` and `c'` at the two starts are equal. -/
def AxiomCR (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ x p y z c c' : K, 0 ≤ p → p ≤ 1 →
    GACStep C 𝒟 (Finsupp.single x p + Finsupp.single 0 (1 - p)) y →
    GACStep C 𝒟 (Finsupp.single y 1) c →
    GACStep C 𝒟 (Finsupp.single x 1) z →
    GACStep C 𝒟 (Finsupp.single z p + Finsupp.single 0 (1 - p)) c' → c = c'

/-- **Axiom (CD), consistent delay**: if the next state is in the goal for sure, let the capability
be `a`; if there is one more sure step before, let it be `b`. Then the second step of delay costs
the same factor as the first: `b = a · a`.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`: the capability
* `𝒟`: the domain, a class of models in rounds

The result is that proposition. -/
def AxiomCD (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ a b : K, GACStep C 𝒟 (Finsupp.single 1 1) a → GACStep C 𝒟 (Finsupp.single a 1) b → b = a * a

/-- **Axiom (CDs), sure step**: a sure step before a state multiplies the capability of this state
by a factor `φ` that does not depend on the state or the model. It is the reading in rounds of
(CD-t) (`AxiomCDtSM`).

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`: the capability
* `𝒟`: the domain, a class of models in rounds

The result is that proposition. -/
def AxiomCDs (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∃ φ : K, ∀ x c : K, GACStep C 𝒟 (Finsupp.single x 1) c → c = φ * x

/-- (CF) contains (C4a): with `p = 1` it says that the capability depends only on the law of the
next capability.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the numbers, an ordered field
* `C`: the capability (implicit)
* `𝒟`: the domain, a class of models in rounds (implicit)
* `hF`: `C` meets (CF)

The result is `AxiomC4a C 𝒟`. -/
theorem AxiomCF.law {C : RoundGACObject K} {𝒟 : RoundDomain K} (hF : AxiomCF C 𝒟) :
    AxiomC4a C 𝒟 := by
  intro ℓ c c' h h'
  have := hF ℓ 1 c c' zero_le_one le_rfl h (by simpa using h')
  rw [this, one_mul]

end Axioms

variable {C : RoundGACObject ℝ}

/-- What the first step of the proof needs, on all models in rounds: (C2a), (C3) and (CF).

* `C`: the capability

The result is the conjunction of the three axioms. -/
structure RoundCap (C : RoundGACObject ℝ) : Prop where
  /-- (C2a): the capability is 0 exactly if the goal cannot be reached -/
  reach : AxiomC2a C (roundDomain ℝ)
  /-- (C3): it is 1 in the goal and below 1 elsewhere -/
  goal : AxiomC3 C (roundDomain ℝ)
  /-- (CF): failure scaling -/
  fail : AxiomCF C (roundDomain ℝ)

/-- **The numbers that one step realises**: 1, and `q γ` for each chance `q`, where `γ = gacGap C`
is the capability if the next state is in the goal for sure.

* `C`: the capability

The result is a set of numbers. -/
def stepValues (C : RoundGACObject ℝ) : Set ℝ :=
  {v | v = 1 ∨ ∃ q ∈ Set.Icc (0 : ℝ) 1, v = q * gacGap C}

/-- The law has no negative weights and sits on the numbers `stepValues C`. Its weights need not add
up to 1.

* `C`: the capability
* `ℓ`: the law

The result is that proposition. -/
def Fits (C : RoundGACObject ℝ) (ℓ : Meas ℝ ℝ) : Prop :=
  Meas.NonNeg ℓ ∧ ∀ v ∈ ℓ.support, v ∈ stepValues C

/-- The number 1 is one of these numbers.

* `C`: the capability (implicit)

The result is the membership. -/
theorem one_mem_stepValues : (1 : ℝ) ∈ stepValues C := Or.inl rfl

/-- The number 0 is one of these numbers.

* `C`: the capability (implicit)

The result is the membership. -/
theorem zero_mem_stepValues : (0 : ℝ) ∈ stepValues C :=
  Or.inr ⟨0, Set.left_mem_Icc.2 zero_le_one, (zero_mul _).symm⟩

/-- The capability `γ` one sure step before the goal is one of these numbers.

* `C`: the capability (implicit)

The result is the membership. -/
theorem gap_mem_stepValues : gacGap C ∈ stepValues C :=
  Or.inr ⟨1, Set.right_mem_Icc.2 zero_le_one, (one_mul _).symm⟩

/-- A single weight fits.

* `C`: the capability (implicit)
* `v`, `hv`: the number, one of `stepValues C`
* `w`, `hw`: its weight, which is not negative

The result is `Fits`. -/
theorem Fits.single {v w : ℝ} (hv : v ∈ stepValues C) (hw : 0 ≤ w) :
    Fits C (Finsupp.single v w) :=
  ⟨Finsupp.single_nonneg.2 hw, fun u hu => by
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hu)]
    exact hv⟩

/-- The sum of two laws that fit does so, too.

* `C`: the capability (implicit)
* `ℓ`, `ℓ'`, `h`, `h'`: the two laws, which fit

The result is `Fits`. -/
theorem Fits.add {ℓ ℓ' : Meas ℝ ℝ} (h : Fits C ℓ) (h' : Fits C ℓ') : Fits C (ℓ + ℓ') := by
  classical
  exact ⟨add_nonneg h.1 h'.1, fun v hv => by
    rcases Finset.mem_union.1 (Finsupp.support_add hv) with hv | hv
    · exact h.2 v hv
    · exact h'.2 v hv⟩

/-- A law that fits does so, too, if its weights are multiplied by a number that is not negative.

* `C`: the capability (implicit)
* `ℓ`, `h`: the law, which fits
* `p`, `hp`: the factor

The result is `Fits`. -/
theorem Fits.smul {ℓ : Meas ℝ ℝ} (h : Fits C ℓ) {p : ℝ} (hp : 0 ≤ p) : Fits C (p • ℓ) :=
  ⟨smul_nonneg hp h.1, fun v hv => h.2 v (Finsupp.support_smul hv)⟩

/-- If the next state is in the goal with the chance `q` and all is lost otherwise, the capability
is `q γ`.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `q`, `hq0`, `hq1`: the chance

The result is the equation. -/
theorem RoundCap.curve (H : RoundCap C) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    gacCurve C q = q * gacGap C := by
  refine H.fail (successLaw 1) q _ _ hq0 hq1
    (gacCurve_gacStep H.reach H.goal zero_le_one le_rfl) ?_
  have h := gacCurve_gacStep (C := C) H.reach H.goal hq0 hq1
  have e : q • successLaw 1 + Finsupp.single 0 (1 - q) = successLaw q := by
    simp [successLaw]
  rw [e]
  exact h

/-- The capability one sure step before the goal is below 1.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)

The result is the inequality. -/
theorem RoundCap.gap_lt_one (H : RoundCap C) : gacGap C < 1 := gacGap_lt_one H.goal

/-- **What a law is worth**: the capability at the start of the model `lawModel`, whose first step
has the law `ℓ` of the next capability.

* `C`: the capability
* `ℓ`: the law

The result is a number. -/
noncomputable def lawVal (C : RoundGACObject ℝ) (ℓ : Meas ℝ ℝ) : ℝ :=
  C.val (lawModel ℓ (gacInv C)) unitPolicy 0 (some ()) .root

/-- **Each law that fits is realised**: some model has it as the law of the next capability, and the
capability there is `lawVal C ℓ`.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `ℓ`, `hℓ`, `hm`: the law; it fits, and its weights add up to 1

The result is `GACStep`. -/
theorem RoundCap.step (H : RoundCap C) {ℓ : Meas ℝ ℝ} (hℓ : Fits C ℓ) (hm : Meas.mass ℓ = 1) :
    GACStep C (roundDomain ℝ) ℓ (lawVal C ℓ) := by
  have hP : Meas.IsProb ℓ := ⟨hℓ.1, hm⟩
  refine ⟨1, LawSt, Unit, Unit, Option Unit, lawModel ℓ (gacInv C), unitPolicy, 0, some (), .root,
    lawModel_adm hP _, by simp [lawModel], rfl, rfl, ?_, rfl⟩
  have hst : ((lawModel ℓ (gacInv C)).stepLaw unitPolicy
      ((lawModel ℓ (gacInv C)).cond 0 (some ())) .root).toFinsupp =
      Meas.map (lawLeaf (gacInv C)) ℓ :=
    (RoundForm.stepLaw_pure_toFinsupp (lawModel ℓ (gacInv C)).toRoundForm () _ [()] .root
      rfl).trans (lawModel_trans_root _ _ _ _)
  rw [valueLaw, FinDist.toFinsupp_map, hst, Meas.map_map]
  calc Meas.map (C.val (lawModel ℓ (gacInv C)) unitPolicy 0 (some ()) ∘ lawLeaf (gacInv C)) ℓ
      = Meas.map id ℓ := Finsupp.mapDomain_congr fun v hv => ?_
    _ = ℓ := Finsupp.mapDomain_id
  by_cases h1 : v = 1
  · subst h1
    have hl : lawLeaf (gacInv C) 1 = .win := by simp [lawLeaf]
    simp only [Function.comp, id, hl]
    exact gac_target H.goal (lawModel_adm hP _) (by simp [lawModel]) rfl
  · obtain ⟨q, hq, hvq⟩ := (hℓ.2 v hv).resolve_left h1
    have hl : lawLeaf (gacInv C) v = .br (gacInv C v) := by simp [lawLeaf, h1]
    have hex : ∃ q ∈ Set.Icc (0 : ℝ) 1, gacCurve C q = v := ⟨q, hq, by rw [H.curve hq.1 hq.2, hvq]⟩
    have hinv : gacCurve C (gacInv C v).1 = v := by
      unfold gacInv
      split_ifs
      exact hex.choose_spec.2
    simp only [Function.comp, id, hl]
    rw [GACSim.lawBranch H.reach H.goal H.fail.law hP, hinv]

/-- In each model in which the next capability has the law `ℓ`, the capability is `lawVal C ℓ`.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `ℓ`, `hℓ`, `hm`: the law; it fits, and its weights add up to 1
* `c`, `hc`: the capability in some model with this law

The result is the equation. -/
theorem RoundCap.eq_lawVal (H : RoundCap C) {ℓ : Meas ℝ ℝ} (hℓ : Fits C ℓ)
    (hm : Meas.mass ℓ = 1) {c : ℝ} (hc : GACStep C (roundDomain ℝ) ℓ c) : c = lawVal C ℓ :=
  H.fail.law _ _ _ hc (H.step hℓ hm)

/-- (CF) in terms of `lawVal`: a law mixed with failure is worth `p` times as much.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `ℓ`, `hℓ`, `hm`: the law; it fits, and its weights add up to 1
* `p`, `hp0`, `hp1`: the chance that all does not fail at once

The result is the equation. -/
theorem RoundCap.scale (H : RoundCap C) {ℓ : Meas ℝ ℝ} (hℓ : Fits C ℓ)
    (hm : Meas.mass ℓ = 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    lawVal C (p • ℓ + Finsupp.single 0 (1 - p)) = p * lawVal C ℓ := by
  refine H.fail ℓ p _ _ hp0 hp1 (H.step hℓ hm) (H.step
    ((hℓ.smul hp0).add (Fits.single zero_mem_stepValues (sub_nonneg.2 hp1))) ?_)
  have hs : Meas.mass (p • ℓ) = p * Meas.mass ℓ := by
    unfold Meas.mass
    rw [Finsupp.sum_smul_index fun _ => rfl, Finsupp.mul_sum]
  rw [Meas.mass_add', Meas.mass_single', hs, hm]
  ring

/-- The same for a single number `x` that is reached with the chance `p`.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `x`, `hx`: the number
* `p`, `hp0`, `hp1`: the chance

The result is the equation. -/
theorem RoundCap.scale_single (H : RoundCap C) {x p : ℝ} (hx : x ∈ stepValues C) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    lawVal C (Finsupp.single x p + Finsupp.single 0 (1 - p)) =
      p * lawVal C (Finsupp.single x 1) := by
  have h := H.scale (Fits.single hx zero_le_one) (Meas.mass_single' x 1) hp0 hp1
  rwa [Finsupp.smul_single, smul_eq_mul, mul_one] at h

/-- **What two laws have in common can be exchanged**: whether two laws are equally good does not
change if the same weight `r` moves in both from `x` to `x'`.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `h6`: `C` meets (C6a)
* `μ₁`, `μ₂`, `h₁`, `h₂`: the rest of the two laws
* `r`, `hr`: the weight
* `x`, `x'`, `hx`, `hx'`: the two numbers
* `hm₁`, `hm₂`: the weights of both laws add up to 1

The result is the equivalence. -/
theorem RoundCap.swap (H : RoundCap C) (h6 : AxiomC6a C (roundDomain ℝ))
    {μ₁ μ₂ : Meas ℝ ℝ} {r x x' : ℝ} (hr : 0 < r)
    (h₁ : Fits C μ₁) (h₂ : Fits C μ₂) (hx : x ∈ stepValues C) (hx' : x' ∈ stepValues C)
    (hm₁ : Meas.mass μ₁ + r = 1) (hm₂ : Meas.mass μ₂ + r = 1) :
    (lawVal C (μ₁ + Finsupp.single x r) = lawVal C (μ₂ + Finsupp.single x r) ↔
      lawVal C (μ₁ + Finsupp.single x' r) = lawVal C (μ₂ + Finsupp.single x' r)) := by
  have hs : ∀ {μ : Meas ℝ ℝ} {v : ℝ}, Fits C μ → v ∈ stepValues C → Meas.mass μ + r = 1 →
      GACStep C (roundDomain ℝ) (μ + Finsupp.single v r) (lawVal C (μ + Finsupp.single v r)) :=
    fun hμ hv hm => H.step (hμ.add (Fits.single hv hr.le))
      (by rw [Meas.mass_add', Meas.mass_single', hm])
  have a := h6 μ₁ μ₂ r x x' _ _ _ _ hr (hs h₁ hx hm₁) (hs h₂ hx hm₂) (hs h₁ hx' hm₁)
    (hs h₂ hx' hm₂)
  have b := h6 μ₂ μ₁ r x x' _ _ _ _ hr (hs h₂ hx hm₂) (hs h₁ hx hm₁) (hs h₂ hx' hm₂)
    (hs h₁ hx' hm₁)
  constructor
  · intro h
    exact le_antisymm (not_lt.1 fun hl => absurd h (b.2 hl).ne')
      (not_lt.1 fun hl => absurd h (a.2 hl).ne)
  · intro h
    exact le_antisymm (not_lt.1 fun hl => absurd h (b.1 hl).ne')
      (not_lt.1 fun hl => absurd h (a.1 hl).ne)

/-- **What two laws have in common can be replaced by failure**: `A + R` and `B + R` are equally
good if and only if `A` and `B` are, each with failure in place of `R`.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `h6`: `C` meets (C6a)
* `R`: the common part

The result: this holds for all `A` and `B` that fit, if the weights of each law add up to 1. -/
theorem RoundCap.cancel (H : RoundCap C) (h6 : AxiomC6a C (roundDomain ℝ)) :
    ∀ R : Meas ℝ ℝ, Fits C R → ∀ A B : Meas ℝ ℝ, Fits C A →
    Fits C B → Meas.mass A + Meas.mass R = 1 → Meas.mass B + Meas.mass R = 1 →
    (lawVal C (A + R) = lawVal C (B + R) ↔
      lawVal C (A + Finsupp.single 0 (Meas.mass R)) =
        lawVal C (B + Finsupp.single 0 (Meas.mass R))) := by
  classical
  intro R
  induction R using Finsupp.induction with
  | zero => intro _ A B _ _ _ _; simp [Meas.mass]
  | single_add x r R' hx hr ih =>
    intro hR A B hA hB hmA hmB
    have hxs : x ∈ (Finsupp.single x r + R').support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.1 hx, add_zero]
      exact hr
    have hr0 : 0 < r := by
      have h0 := (Meas.nonNeg_iff _).1 hR.1 x
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.1 hx,
        add_zero] at h0
      exact lt_of_le_of_ne h0 (Ne.symm hr)
    have hne : ∀ v ∈ R'.support, v ≠ x := fun v hv h => hx (h ▸ hv)
    have hR' : Fits C R' := by
      refine ⟨(Meas.nonNeg_iff _).2 fun v => ?_, fun v hv => hR.2 v ?_⟩
      · by_cases hv : v ∈ R'.support
        · have h0 := (Meas.nonNeg_iff _).1 hR.1 v
          rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne (hne v hv), zero_add] at h0
        · rw [Finsupp.notMem_support_iff.1 hv]
      · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne (hne v hv),
          zero_add]
        exact Finsupp.mem_support_iff.1 hv
    have hxV := hR.2 x hxs
    have hm : Meas.mass (Finsupp.single x r + R') = r + Meas.mass R' := by
      rw [Meas.mass_add', Meas.mass_single']
    rw [hm] at hmA hmB ⊢
    have h0 : Fits C (Finsupp.single 0 r) := Fits.single zero_mem_stepValues hr0.le
    have hs := H.swap h6 (μ₁ := A + R') (μ₂ := B + R') (x := x) (x' := 0) hr0 (hA.add hR')
      (hB.add hR') hxV zero_mem_stepValues (by rw [Meas.mass_add']; linarith)
      (by rw [Meas.mass_add']; linarith)
    have hi := ih hR' (A + Finsupp.single 0 r) (B + Finsupp.single 0 r) (hA.add h0) (hB.add h0)
      (by rw [Meas.mass_add', Meas.mass_single']; linarith)
      (by rw [Meas.mass_add', Meas.mass_single']; linarith)
    have e : ∀ D : Meas ℝ ℝ, D + (Finsupp.single x r + R') = D + R' + Finsupp.single x r :=
      fun D => by abel
    have e' : ∀ D : Meas ℝ ℝ, D + R' + Finsupp.single 0 r = D + Finsupp.single 0 r + R' :=
      fun D => by abel
    have e'' : ∀ D : Meas ℝ ℝ, D + Finsupp.single 0 (r + Meas.mass R') =
        D + Finsupp.single 0 r + Finsupp.single 0 (Meas.mass R') :=
      fun D => by rw [Finsupp.single_add, add_assoc]
    rw [e, e, hs, e', e', hi, e'', e'']

/-- By (C2a) the capability is 0 exactly if the next capability is 0 for sure.

* `C`: the capability (implicit)
* `h2`: `C` meets (C2a)
* `ℓ`, `c`, `hc`: the law of the next capability and the capability, in some model

The result is the equivalence. -/
theorem gacStep_eq_zero_iff (h2 : AxiomC2a C (roundDomain ℝ)) {ℓ : Meas ℝ ℝ}
    {c : ℝ} (hc : GACStep C (roundDomain ℝ) ℓ c) : c = 0 ↔ ∀ v ∈ ℓ.support, v = 0 := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, rfl, rfl⟩ := hc
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have key : ∀ x, C.val M π h g x = 0 ↔ (paperC (1 / 2)).val M π h g x = 0 := fun x =>
    (h2 M π h g x hM hg).trans (paperC_axiomC2a hhalf M π h g x hM hg).symm
  have hP := RoundModel.stepLaw_isProb hM.1 hM.2 (hM.1.cond_joint h g hg) hte
  rw [key, paperC_step hM hg hte hta, mul_eq_zero_iff_left hhalf.ne',
    FinDist.expect_eq_zero_iff hP.1 fun a => paperC_nonneg hM hg hhalf.le a]
  constructor
  · intro H v hv
    obtain ⟨y, ⟨w, hw, hw0⟩, rfl⟩ := FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hv)
    exact (key y).2 (H (y, w) hw hw0)
  · intro H p hp hp0
    refine (key p.1).1 (H _ ((FinDist.mem_support_toFinsupp_iff _ (hP.map _).1 _).2
      (FinDist.charges_map_iff.2 ⟨p.1, ⟨p.2, hp, hp0⟩, rfl⟩)))

/-- The same in terms of `lawVal`.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `ℓ`, `hℓ`, `hm`: the law; it fits, and its weights add up to 1

The result is the equivalence. -/
theorem RoundCap.lawVal_eq_zero_iff (H : RoundCap C) {ℓ : Meas ℝ ℝ} (hℓ : Fits C ℓ)
    (hm : Meas.mass ℓ = 1) : lawVal C ℓ = 0 ↔ ∀ v ∈ ℓ.support, v = 0 :=
  gacStep_eq_zero_iff H.reach (H.step hℓ hm)

/-- If a sure step to a state with the capability `x` is worth something positive and one to `y`
something negative, or the other way round, then the lot between them does not have the sign of the
first one. Otherwise it could be mixed with failure so that it is as good as `x` mixed with failure,
and by `RoundCap.cancel` a law that contains `y` would be as good as failure or as a law with the
other sign.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `h6`: `C` meets (C6a)
* `x`, `y`, `hx`, `hy`: the two numbers
* `hop`: the two sure steps have opposite signs

The result is the inequality for the lot with the chance 1/2 for each. -/
theorem RoundCap.no_tie (H : RoundCap C) (h6 : AxiomC6a C (roundDomain ℝ)) {x y : ℝ}
    (hx : x ∈ stepValues C) (hy : y ∈ stepValues C)
    (hop : lawVal C (Finsupp.single x 1) * lawVal C (Finsupp.single y 1) < 0) :
    lawVal C (Finsupp.single x (1 / 2) + Finsupp.single y (1 / 2)) *
      lawVal C (Finsupp.single x 1) ≤ 0 := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  set gx := lawVal C (Finsupp.single x 1) with hgx
  set gy := lawVal C (Finsupp.single y 1) with hgy
  set A : Meas ℝ ℝ := Finsupp.single x (1 / 2) + Finsupp.single y (1 / 2) with hA
  set v := lawVal C A with hv
  have hA1 : Fits C A :=
    (Fits.single hx (by norm_num)).add (Fits.single hy (by norm_num))
  have hAm : Meas.mass A = 1 := by
    rw [hA, Meas.mass_add', Meas.mass_single', Meas.mass_single']; norm_num
  have hx1 : Fits C (Finsupp.single x 1) := Fits.single hx zero_le_one
  have hy0 : y ≠ 0 := by
    intro h
    have : gy = 0 := (H.lawVal_eq_zero_iff (Fits.single hy zero_le_one)
      (Meas.mass_single' y 1)).2 fun v hv => by
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv), h]
    rw [this, mul_zero] at hop
    exact lt_irrefl _ hop
  have hgx0 : gx ≠ 0 := fun h => by rw [h, mul_zero] at hcon; exact lt_irrefl _ hcon
  -- two weights `r`, `r'` with `r v = r' gx`
  obtain ⟨r, r', hr0, hr1, hr0', hr1', hrr⟩ : ∃ r r' : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < r' ∧ r' ≤ 1 ∧
      r * v = r' * gx := by
    have hq : 0 < v / gx := by
      have : v / gx = v * gx / (gx * gx) := by field_simp
      rw [this]
      exact div_pos hcon (mul_self_pos.2 hgx0)
    rcases le_total (v / gx) 1 with h | h
    · exact ⟨1, v / gx, one_pos, le_rfl, hq, h, by field_simp⟩
    · refine ⟨(v / gx)⁻¹, 1, inv_pos.2 hq, inv_le_one_of_one_le₀ h, one_pos, le_rfl, ?_⟩
      have hv0 : v ≠ 0 := fun h => by rw [h, zero_mul] at hcon; exact lt_irrefl _ hcon
      field_simp
  have hT : lawVal C (r • A + Finsupp.single 0 (1 - r)) =
      lawVal C (Finsupp.single x r' + Finsupp.single 0 (1 - r')) := by
    rw [H.scale hA1 hAm hr0.le hr1, H.scale_single hx hr0'.le hr1']
    exact hrr
  have hAr : r • A = Finsupp.single x (r / 2) + Finsupp.single y (r / 2) := by
    rw [hA, smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul]
    ring_nf
  have f0 : ∀ {w : ℝ}, 0 ≤ w → Fits C (Finsupp.single 0 w) := fun h =>
    Fits.single zero_mem_stepValues h
  rw [hAr] at hT
  rcases le_or_gt (r / 2) r' with hc | hc
  · -- take `r/2` of `x` away on both sides
    have hR : Fits C (Finsupp.single x (r / 2)) := Fits.single hx (by positivity)
    have h := (H.cancel h6 (Finsupp.single x (r / 2)) hR
      (Finsupp.single y (r / 2) + Finsupp.single 0 (1 - r))
      (Finsupp.single x (r' - r / 2) + Finsupp.single 0 (1 - r'))
      ((Fits.single hy (by positivity)).add (f0 (sub_nonneg.2 hr1)))
      ((Fits.single hx (sub_nonneg.2 hc)).add (f0 (sub_nonneg.2 hr1')))
      (by simp only [Meas.mass_add', Meas.mass_single']; ring)
      (by simp only [Meas.mass_add', Meas.mass_single']; ring)).1 (by
        have e₁ : Finsupp.single y (r / 2) + Finsupp.single 0 (1 - r) + Finsupp.single x (r / 2) =
            Finsupp.single x (r / 2) + Finsupp.single y (r / 2) +
              Finsupp.single (0 : ℝ) (1 - r) := by abel
        have e₂ : Finsupp.single x (r' - r / 2) + Finsupp.single 0 (1 - r') +
            Finsupp.single x (r / 2) =
            Finsupp.single x r' + Finsupp.single (0 : ℝ) (1 - r') := by
          rw [add_right_comm, ← Finsupp.single_add, sub_add_cancel]
        rw [e₁, e₂]
        exact hT)
    rw [Meas.mass_single', add_assoc, add_assoc, ← Finsupp.single_add, ← Finsupp.single_add,
      show 1 - r + r / 2 = 1 - r / 2 by ring, show 1 - r' + r / 2 = 1 - (r' - r / 2) by ring,
      H.scale_single hy (by positivity) (by linarith),
      H.scale_single hx (sub_nonneg.2 hc) (by linarith), ← hgx, ← hgy] at h
    have h1 : r / 2 * (gx * gy) = (r' - r / 2) * (gx * gx) := by
      calc r / 2 * (gx * gy) = r / 2 * gy * gx := by ring
        _ = (r' - r / 2) * gx * gx := by rw [h]
        _ = _ := by ring
    have h2 : r / 2 * (gx * gy) < 0 := mul_neg_of_pos_of_neg (by positivity) hop
    have h3 : 0 ≤ (r' - r / 2) * (gx * gx) :=
      mul_nonneg (sub_nonneg.2 hc) (mul_self_nonneg _)
    linarith
  · -- take all of `x` away on the right
    have hR : Fits C (Finsupp.single x r') := Fits.single hx hr0'.le
    have hA' : Fits C (Finsupp.single x (r / 2 - r') + Finsupp.single y (r / 2) +
        Finsupp.single 0 (1 - r)) :=
      ((Fits.single hx (sub_nonneg.2 hc.le)).add (Fits.single hy (by positivity))).add
        (f0 (sub_nonneg.2 hr1))
    have h := (H.cancel h6 (Finsupp.single x r') hR
      (Finsupp.single x (r / 2 - r') + Finsupp.single y (r / 2) + Finsupp.single 0 (1 - r))
      (Finsupp.single 0 (1 - r')) hA' (f0 (sub_nonneg.2 hr1'))
      (by simp only [Meas.mass_add', Meas.mass_single']; ring)
      (by simp only [Meas.mass_single']; ring)).1 (by
        have e₁ : Finsupp.single x (r / 2 - r') + Finsupp.single y (r / 2) +
            Finsupp.single 0 (1 - r) + Finsupp.single x r' =
            Finsupp.single x (r / 2) + Finsupp.single y (r / 2) +
              Finsupp.single (0 : ℝ) (1 - r) := by
          have e : (Finsupp.single x (r / 2) : ℝ →₀ ℝ) =
              Finsupp.single x (r / 2 - r') + Finsupp.single x r' := by
            rw [← Finsupp.single_add, sub_add_cancel]
          rw [e]
          abel
        rw [e₁, add_comm (Finsupp.single 0 (1 - r'))]
        exact hT)
    rw [Meas.mass_single', ← Finsupp.single_add, sub_add_cancel] at h
    have hz : lawVal C (Finsupp.single 0 1) = 0 :=
      (H.lawVal_eq_zero_iff (f0 zero_le_one) (Meas.mass_single' 0 1)).2 fun v hv =>
        Finset.mem_singleton.1 (Finsupp.support_single_subset hv)
    rw [hz] at h
    have hfit := hA'.add (f0 hr0'.le)
    refine hy0 ((H.lawVal_eq_zero_iff hfit
      (by simp only [Meas.mass_add', Meas.mass_single']; ring)).1 h y ?_)
    rw [Finsupp.mem_support_iff]
    refine ne_of_gt (lt_of_lt_of_le (half_pos hr0) ?_)
    have hle : Finsupp.single y (r / 2) ≤ Finsupp.single x (r / 2 - r') +
        Finsupp.single y (r / 2) + Finsupp.single 0 (1 - r) + Finsupp.single 0 r' := by
      have a₁ : (0 : ℝ →₀ ℝ) ≤ Finsupp.single x (r / 2 - r') :=
        Finsupp.single_nonneg.2 (sub_nonneg.2 hc.le)
      have a₂ : (0 : ℝ →₀ ℝ) ≤ Finsupp.single 0 (1 - r) :=
        Finsupp.single_nonneg.2 (sub_nonneg.2 hr1)
      have a₃ : (0 : ℝ →₀ ℝ) ≤ Finsupp.single 0 r' := Finsupp.single_nonneg.2 hr0'.le
      calc Finsupp.single y (r / 2) = 0 + Finsupp.single y (r / 2) + 0 + 0 := by simp
        _ ≤ _ := add_le_add (add_le_add (add_le_add a₁ le_rfl) a₂) a₃
    have := hle y
    rwa [Finsupp.single_eq_same] at this

/-- **All sure steps have the same sign**, or are worth 0.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `h6`: `C` meets (C6a)
* `x`, `y`, `hx`, `hy`: the capabilities after the two sure steps

The result: the product is not negative. -/
theorem RoundCap.same_sign (H : RoundCap C) (h6 : AxiomC6a C (roundDomain ℝ)) {x y : ℝ}
    (hx : x ∈ stepValues C) (hy : y ∈ stepValues C) :
    0 ≤ lawVal C (Finsupp.single x 1) * lawVal C (Finsupp.single y 1) := by
  by_contra hcon
  rw [not_le] at hcon
  have h₁ := H.no_tie h6 hx hy hcon
  have h₂ := H.no_tie h6 hy hx (by rwa [mul_comm])
  rw [add_comm (Finsupp.single y (1 / 2))] at h₂
  set v := lawVal C (Finsupp.single x (1 / 2) + Finsupp.single y (1 / 2)) with hv
  set gx := lawVal C (Finsupp.single x 1) with hgx
  set gy := lawVal C (Finsupp.single y 1) with hgy
  have hv0 : v = 0 := by
    by_contra hne
    have hs := mul_self_pos.2 hne
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h₁ h₂]
  have hgx0 : gx ≠ 0 := fun h => by rw [h, zero_mul] at hcon; exact lt_irrefl _ hcon
  have hall := (H.lawVal_eq_zero_iff
    ((Fits.single hx (by norm_num)).add (Fits.single hy (by norm_num)))
    (by simp only [Meas.mass_add', Meas.mass_single']; norm_num)).1 hv0
  have hx0 : x = 0 := by
    refine hall x ?_
    rw [Finsupp.mem_support_iff]
    have : (1 / 2 : ℝ) ≤ (Finsupp.single x (1 / 2) + Finsupp.single y (1 / 2) : ℝ →₀ ℝ) x := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
      exact le_add_of_nonneg_right ((Finsupp.single_nonneg.2 (by norm_num :
        (0 : ℝ) ≤ 1 / 2)) x)
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) this)
  refine hgx0 ((H.lawVal_eq_zero_iff (Fits.single hx zero_le_one) (Meas.mass_single' x 1)).2
    fun v hv => ?_)
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv), hx0]

/-- The capability one sure step before the goal is not 0.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)

The result is the inequality. -/
theorem RoundCap.gap_ne_zero (H : RoundCap C) : gacGap C ≠ 0 := by
  intro h0
  have h := (gacStep_eq_zero_iff H.reach
    (gacCurve_gacStep H.reach H.goal zero_le_one le_rfl)).1 h0 1 (by
      rw [Finsupp.mem_support_iff]; simp [successLaw])
  exact one_ne_zero h

/-- A sure step into the goal is worth `γ`.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)

The result is the equation. -/
theorem RoundCap.lawVal_one (H : RoundCap C) : lawVal C (Finsupp.single 1 1) = gacGap C := by
  refine (H.eq_lawVal (Fits.single one_mem_stepValues zero_le_one) (Meas.mass_single' 1 1) ?_).symm
  have h := gacCurve_gacStep (C := C) H.reach H.goal zero_le_one le_rfl
  rwa [show successLaw 1 = Finsupp.single (1 : ℝ) (1 : ℝ) by simp [successLaw]] at h

/-- The capability `γ` one sure step before the goal is positive, if two sure steps are worth `γ ·
γ`.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `h6`: `C` meets (C6a)
* `hs`: what two sure steps are worth

The result is the inequality. -/
theorem RoundCap.gap_pos (H : RoundCap C) (h6 : AxiomC6a C (roundDomain ℝ))
    (hs : lawVal C (Finsupp.single (gacGap C) 1) = gacGap C * gacGap C) : 0 < gacGap C := by
  refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) (Ne.symm H.gap_ne_zero)
  have h := H.same_sign h6 (one_mem_stepValues (C := C)) (gap_mem_stepValues (C := C))
  rw [H.lawVal_one, hs] at h
  have : gacGap C * (gacGap C * gacGap C) < 0 :=
    mul_neg_of_neg_of_pos hneg (mul_pos_of_neg_of_neg hneg hneg)
  linarith

/-- The numbers `stepValues C` lie between 0 and 1.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `hpos`: `γ` is positive
* `v`, `hv`: one of the numbers

The result is the pair of inequalities. -/
theorem RoundCap.bounds (H : RoundCap C) (hpos : 0 < gacGap C) {v : ℝ} (hv : v ∈ stepValues C) :
    0 ≤ v ∧ v ≤ 1 := by
  rcases hv with rfl | ⟨q, hq, rfl⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨mul_nonneg hq.1 hpos.le, by
      nlinarith [hq.1, hq.2, H.gap_lt_one]⟩

/-- The value of a law that has the weights `a` at 1 and `b` at 0 and in addition the part `μ`, if
the value `ψ x` of a sure step before each number `x` is known. The proof takes the numbers of `μ`
one by one: the weight `r` at `x` is as good as the weight `r ψ x / γ` at 1 and the rest of `r` at
0.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `h6`: `C` meets (C6a)
* `hpos`: `γ`, the capability one sure step before the goal, is positive
* `ψ`, `hs`: `ψ x` is the capability one sure step before a state with the capability `x`
* `hψ`: it lies between 0 and `γ`
* `μ`: the other part of the law

The result: the law is worth `γ a` plus the mean of `ψ` under `μ`, for all `a` and `b` such that the
weights add up to 1. -/
theorem RoundCap.mean_aux (H : RoundCap C) (h6 : AxiomC6a C (roundDomain ℝ)) (hpos : 0 < gacGap C)
    {ψ : ℝ → ℝ} (hs : ∀ x ∈ stepValues C, lawVal C (Finsupp.single x 1) = ψ x)
    (hψ : ∀ x ∈ stepValues C, 0 ≤ ψ x ∧ ψ x ≤ gacGap C) :
    ∀ μ : Meas ℝ ℝ, Fits C μ → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b + Meas.mass μ = 1 →
      lawVal C (μ + (Finsupp.single 1 a + Finsupp.single 0 b)) =
        gacGap C * a + Meas.expect μ ψ := by
  classical
  intro μ
  have f1 : ∀ {w : ℝ}, 0 ≤ w → Fits C (Finsupp.single 1 w) := fun h =>
    Fits.single one_mem_stepValues h
  have f0 : ∀ {w : ℝ}, 0 ≤ w → Fits C (Finsupp.single 0 w) := fun h =>
    Fits.single zero_mem_stepValues h
  induction μ using Finsupp.induction with
  | zero =>
    intro _ a b ha hb hm
    have hm' : a + b = 1 := by simpa [Meas.mass] using hm
    have hb' : b = 1 - a := by linarith
    rw [zero_add, hb', H.scale_single one_mem_stepValues ha (by linarith), H.lawVal_one]
    simp [Meas.expect, mul_comm]
  | single_add x r R' hx hr ih =>
    intro hμ a b ha hb hm
    have hxs : x ∈ (Finsupp.single x r + R').support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.1 hx, add_zero]
      exact hr
    have hr0 : 0 < r := by
      have h0 := (Meas.nonNeg_iff _).1 hμ.1 x
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.1 hx,
        add_zero] at h0
      exact lt_of_le_of_ne h0 (Ne.symm hr)
    have hne : ∀ v ∈ R'.support, v ≠ x := fun v hv h => hx (h ▸ hv)
    have hR' : Fits C R' := by
      refine ⟨(Meas.nonNeg_iff _).2 fun v => ?_, fun v hv => hμ.2 v ?_⟩
      · by_cases hv : v ∈ R'.support
        · have h0 := (Meas.nonNeg_iff _).1 hμ.1 v
          rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne (hne v hv), zero_add] at h0
        · rw [Finsupp.notMem_support_iff.1 hv]
      · rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne (hne v hv),
          zero_add]
        exact Finsupp.mem_support_iff.1 hv
    have hxV := hμ.2 x hxs
    obtain ⟨hψ0, hψ1⟩ := hψ x hxV
    set t := ψ x / gacGap C with ht
    have hx0 : 0 ≤ t := div_nonneg hψ0 hpos.le
    have hx1 : t ≤ 1 := (div_le_one hpos).2 hψ1
    have hxt : ψ x = gacGap C * t := by rw [ht, mul_div_cancel₀ _ hpos.ne']
    rw [Meas.mass_add', Meas.mass_single'] at hm
    have hR0 : 0 ≤ Meas.mass R' := Finsupp.sum_nonneg fun v _ => (Meas.nonNeg_iff _).1 hR'.1 v
    have hr1 : r ≤ 1 := by linarith
    have hrx : 0 ≤ r * t := mul_nonneg hr0.le hx0
    have hrx' : 0 ≤ r * (1 - t) := mul_nonneg hr0.le (sub_nonneg.2 hx1)
    have hrx1 : r * t ≤ 1 := by nlinarith
    -- the atom at `x` is worth as much as `r t` at 1 and `r (1 - t)` at 0
    have hR : Fits C (R' + (Finsupp.single 1 a + Finsupp.single 0 b)) :=
      hR'.add ((f1 ha).add (f0 hb))
    have hRm : Meas.mass (R' + (Finsupp.single 1 a + Finsupp.single 0 b)) = 1 - r := by
      simp only [Meas.mass_add', Meas.mass_single']; linarith
    have hc := (H.cancel h6 _ hR (Finsupp.single x r)
      (Finsupp.single 1 (r * t) + Finsupp.single 0 (r * (1 - t))) (Fits.single hxV hr0.le)
      ((f1 hrx).add (f0 hrx')) (by rw [hRm, Meas.mass_single']; ring)
      (by rw [hRm]; simp only [Meas.mass_add', Meas.mass_single']; ring)).2 (by
        rw [hRm, H.scale_single hxV hr0.le hr1, hs x hxV, hxt, add_assoc, ← Finsupp.single_add,
          show r * (1 - t) + (1 - r) = 1 - r * t by ring,
          H.scale_single one_mem_stepValues hrx hrx1, H.lawVal_one]
        ring)
    have hi := ih hR' (a + r * t) (b + r * (1 - t)) (add_nonneg ha hrx) (add_nonneg hb hrx')
      (by linarith)
    have e₁ : Finsupp.single x r + R' + (Finsupp.single 1 a + Finsupp.single 0 b) =
        Finsupp.single x r + (R' + (Finsupp.single 1 a + Finsupp.single (0 : ℝ) b)) := by abel
    have e₂ : Finsupp.single 1 (r * t) + Finsupp.single 0 (r * (1 - t)) +
        (R' + (Finsupp.single 1 a + Finsupp.single 0 b)) =
        R' + (Finsupp.single 1 (a + r * t) + Finsupp.single (0 : ℝ) (b + r * (1 - t))) := by
      rw [Finsupp.single_add, Finsupp.single_add]
      abel
    rw [e₁, hc, e₂, hi, Meas.expect_add]
    have e₃ : Meas.expect (Finsupp.single x r : Meas ℝ ℝ) ψ = r * ψ x := by
      simp [Meas.expect, Finsupp.sum_single_index]
    rw [e₃, hxt]
    ring

/-- **Each law is worth the mean of what its numbers are worth for sure.**

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `h6`: `C` meets (C6a)
* `hpos`: `γ`, the capability one sure step before the goal, is positive
* `ψ`, `hs`: `ψ x` is the capability one sure step before a state with the capability `x`
* `hψ`: it lies between 0 and `γ`
* `ℓ`, `hℓ`, `hm`: the law; it fits, and its weights add up to 1

The result is the equation. For `ψ x = γ x` it says that each law is worth `γ` times its mean. -/
theorem RoundCap.mean (H : RoundCap C) (h6 : AxiomC6a C (roundDomain ℝ)) (hpos : 0 < gacGap C)
    {ψ : ℝ → ℝ} (hs : ∀ x ∈ stepValues C, lawVal C (Finsupp.single x 1) = ψ x)
    (hψ : ∀ x ∈ stepValues C, 0 ≤ ψ x ∧ ψ x ≤ gacGap C) {ℓ : Meas ℝ ℝ}
    (hℓ : Fits C ℓ) (hm : Meas.mass ℓ = 1) : lawVal C ℓ = Meas.expect ℓ ψ := by
  have h := H.mean_aux h6 hpos hs hψ ℓ hℓ 0 0 le_rfl le_rfl (by linarith)
  simpa using h

/-- **The capability is the mean of `γ ^ τ`** at each state of each model, by induction over the
number of rounds that are left.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `h6`: `C` meets (C6a)
* `hpos`: `γ` is positive
* `hs`: a sure step multiplies by `γ`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `M`, `π`, `hM`: the model and the robot's policy, an admissible pair
* `h`, `g`, `hg`: the human and one of their goals
* `s`: the state

The result is the equation, and that the capability is one of the numbers `stepValues C`. -/
theorem RoundCap.eq_paperC (H : RoundCap C) (h6 : AxiomC6a C (roundDomain ℝ)) (hpos : 0 < gacGap C)
    (hs : ∀ x ∈ stepValues C, lawVal C (Finsupp.single x 1) = gacGap C * x) {n : ℕ}
    {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) (s : St) :
    C.val M π h g s = (paperC (gacGap C)).val M π h g s ∧ C.val M π h g s ∈ stepValues C := by
  suffices HH : ∀ k s, M.rank s = k → C.val M π h g s = (paperC (gacGap C)).val M π h g s ∧
      C.val M π h g s ∈ stepValues C from HH _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk
  cases hta : M.target g s
  · cases hte : M.terminal s
    · have hP := RoundModel.stepLaw_isProb hM.1 hM.2 (hM.1.cond_joint h g hg) hte
      have hnext : ∀ y, (M.stepLaw π (M.cond h g) s).Charges y →
          C.val M π h g y = (paperC (gacGap C)).val M π h g y ∧ C.val M π h g y ∈ stepValues C :=
        fun y hy => ih _ (hk ▸ RoundModel.stepLaw_rank_lt hM.1 hM.2 (hM.1.cond_joint h g hg) hte
          hy) y rfl
      set ℓ := valueLaw (M.stepLaw π (M.cond h g) s) (C.val M π h g) with hℓ
      have hℓP : Meas.IsProb ℓ := valueLaw_isProb hM hg hte _
      have hfit : Fits C ℓ := ⟨hℓP.1, fun v hv => by
        obtain ⟨y, hy, rfl⟩ := FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hv)
        exact (hnext y hy).2⟩
      have hval : C.val M π h g s = gacGap C * Meas.expect ℓ fun x => x := by
        have hm := H.mean h6 hpos hs (fun x hx => by
          have hb := H.bounds hpos hx
          exact ⟨mul_nonneg hpos.le hb.1, mul_le_of_le_one_right hpos.le hb.2⟩) hfit hℓP.2
        rw [show Meas.expect ℓ (fun x => gacGap C * x) = gacGap C * Meas.expect ℓ fun x => x by
          simp only [Meas.expect, smul_eq_mul, Finsupp.mul_sum, mul_left_comm]] at hm
        rw [← hm]
        exact H.eq_lawVal hfit hℓP.2
          ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, rfl, rfl⟩
      have hE : Meas.expect ℓ (fun x => x) =
          (M.stepLaw π (M.cond h g) s).expect (C.val M π h g) := by
        rw [hℓ, valueLaw, FinDist.toFinsupp_map, Meas.expect_map, FinDist.expect_toFinsupp]
      have hE' : (M.stepLaw π (M.cond h g) s).expect (C.val M π h g) =
          (M.stepLaw π (M.cond h g) s).expect ((paperC (gacGap C)).val M π h g) :=
        FinDist.expect_congr _ _ _ fun p hp hp0 => (hnext p.1 ⟨p.2, hp, hp0⟩).1
      have hb : ∀ p ∈ (M.stepLaw π (M.cond h g) s).entries, p.2 ≠ 0 →
          0 ≤ C.val M π h g p.1 ∧ C.val M π h g p.1 ≤ 1 := fun p hp hp0 =>
        H.bounds hpos (hnext p.1 ⟨p.2, hp, hp0⟩).2
      refine ⟨by rw [hval, hE, hE', ← paperC_step hM hg hte hta], ?_⟩
      rw [hval, hE, hE']
      refine Or.inr ⟨_, ⟨?_, ?_⟩, mul_comm _ _⟩
      · exact FinDist.le_expect_of_isProb hP fun y => paperC_nonneg hM hg hpos.le y
      · exact FinDist.expect_le_of_isProb hP fun y =>
          paperC_le_one hM hg hpos.le H.gap_lt_one.le y
    · rw [gac_terminal H.reach hM hg hte hta, paperC_terminal hte hta]
      exact ⟨rfl, zero_mem_stepValues⟩
  · rw [gac_target H.goal hM hg hta, paperC_target hM hg hta]
    exact ⟨rfl, one_mem_stepValues⟩

section Agree

variable {K : Type} [Field K] [LinearOrder K]

/-- Two capabilities agree on the domain: they give the same number for each admissible pair of a
model and a policy, each human, each goal of this human and each state.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain, a class of models in rounds

The result is that proposition. -/
def CapAgree (C C' : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (g : Γ) (s : St), Adm 𝒟 M πr → g ∈ M.goals h →
    C.val M πr h g s = C'.val M πr h g s

variable {C C' : RoundGACObject K} {𝒟 : RoundDomain K}

/-- Capabilities that agree have the same steps.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain, a class of models in rounds (implicit)
* `H`: they agree on the domain
* `ℓ`, `c`, `hc`: the law of the next capability and the capability, in some model

The result is `GACStep` for `C'`. -/
theorem CapAgree.gacStep (H : CapAgree C C' 𝒟) {ℓ : Meas K K} {c : K} (hc : GACStep C 𝒟 ℓ c) :
    GACStep C' 𝒟 ℓ c := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, rfl, rfl⟩ := hc
  have e : C'.val M π h g = C.val M π h g := funext fun x => (H M π h g x hM hg).symm
  exact ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, by rw [e], by rw [e]⟩

/-- Whether a capability meets (C2a) depends only on its values in the domain.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain, a class of models in rounds (implicit)
* `H`: they agree on the domain
* `h`: `C'` meets (C2a)

`C` meets (C2a). -/
theorem CapAgree.axiomC2a (H : CapAgree C C' 𝒟) (h : AxiomC2a C' 𝒟) : AxiomC2a C 𝒟 :=
  fun M π i g s hM hg => by rw [H M π i g s hM hg]; exact h M π i g s hM hg

/-- Whether a capability meets (C3) depends only on its values in the domain.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain, a class of models in rounds (implicit)
* `H`: they agree on the domain
* `h`: `C'` meets (C3)

`C` meets (C3). -/
theorem CapAgree.axiomC3 (H : CapAgree C C' 𝒟) (h : AxiomC3 C' 𝒟) : AxiomC3 C 𝒟 :=
  fun M π i g s hM hg => by rw [H M π i g s hM hg]; exact h M π i g s hM hg

/-- Whether a capability meets (C6a) depends only on its values in the domain.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain, a class of models in rounds (implicit)
* `H`: they agree on the domain
* `h`: `C'` meets (C6a)

`C` meets (C6a). -/
theorem CapAgree.axiomC6a (H : CapAgree C C' 𝒟) (h : AxiomC6a C' 𝒟) : AxiomC6a C 𝒟 :=
  fun μ₁ μ₂ p x x' c₁ c₂ c₁' c₂' hp h₁ h₂ h₁' h₂' =>
    h μ₁ μ₂ p x x' c₁ c₂ c₁' c₂' hp (H.gacStep h₁) (H.gacStep h₂) (H.gacStep h₁') (H.gacStep h₂')

/-- Whether a capability meets (CF) depends only on its values in the domain.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain, a class of models in rounds (implicit)
* `H`: they agree on the domain
* `h`: `C'` meets (CF)

`C` meets (CF). -/
theorem CapAgree.axiomCF (H : CapAgree C C' 𝒟) (h : AxiomCF C' 𝒟) : AxiomCF C 𝒟 :=
  fun ℓ p c c' hp0 hp1 h₁ h₂ => h ℓ p c c' hp0 hp1 (H.gacStep h₁) (H.gacStep h₂)

/-- Whether a capability meets (CR) depends only on its values in the domain.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain, a class of models in rounds (implicit)
* `H`: they agree on the domain
* `h`: `C'` meets (CR)

`C` meets (CR). -/
theorem CapAgree.axiomCR (H : CapAgree C C' 𝒟) (h : AxiomCR C' 𝒟) : AxiomCR C 𝒟 :=
  fun x p y z c c' hp0 hp1 h₁ h₂ h₃ h₄ => h x p y z c c' hp0 hp1 (H.gacStep h₁) (H.gacStep h₂)
    (H.gacStep h₃) (H.gacStep h₄)

/-- Whether a capability meets (CD) depends only on its values in the domain.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain, a class of models in rounds (implicit)
* `H`: they agree on the domain
* `h`: `C'` meets (CD)

`C` meets (CD). -/
theorem CapAgree.axiomCD (H : CapAgree C C' 𝒟) (h : AxiomCD C' 𝒟) : AxiomCD C 𝒟 :=
  fun a b h₁ h₂ => h a b (H.gacStep h₁) (H.gacStep h₂)

/-- Whether a capability meets (CDs) depends only on its values in the domain.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain, a class of models in rounds (implicit)
* `H`: they agree on the domain
* `h`: `C'` meets (CDs)

`C` meets (CDs). -/
theorem CapAgree.axiomCDs (H : CapAgree C C' 𝒟) (h : AxiomCDs C' 𝒟) : AxiomCDs C 𝒟 := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun x c hc => hφ x c (H.gacStep hc)⟩

/-- Whether a capability meets (C1a) depends only on its values in the domain.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain, a class of models in rounds (implicit)
* `H`: they agree on the domain
* `h`: `C'` meets (C1a)

`C` meets (C1a). -/
theorem CapAgree.axiomC1a (H : CapAgree C C' 𝒟) (h : AxiomC1a C' 𝒟) : AxiomC1a C 𝒟 :=
  fun M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hM₁ hM₂ hg₁ hg₂ ht hl => by
    rw [H M₁ π₁ h₁ g₁ s hM₁ hg₁, H M₂ π₂ h₂ g₂ s hM₂ hg₂]
    exact h M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hM₁ hM₂ hg₁ hg₂ ht hl

/-- Whether a capability meets (C4a) depends only on its values in the domain.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain, a class of models in rounds (implicit)
* `H`: they agree on the domain
* `h`: `C'` meets (C4a)

`C` meets (C4a). -/
theorem CapAgree.axiomC4a (H : CapAgree C C' 𝒟) (h : AxiomC4a C' 𝒟) : AxiomC4a C 𝒟 :=
  fun ℓ c c' h₁ h₂ => h ℓ c c' (H.gacStep h₁) (H.gacStep h₂)

/-- Whether a capability meets (C5a) depends only on its values in the domain.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain, a class of models in rounds (implicit)
* `H`: they agree on the domain
* `h`: `C'` meets (C5a)

`C` meets (C5a). -/
theorem CapAgree.axiomC5a (H : CapAgree C C' 𝒟) (h : AxiomC5a C' 𝒟) : AxiomC5a C 𝒟 := by
  refine ⟨fun ℓ ℓ' c c' h₁ h₂ hr => h.1 ℓ ℓ' c c' (H.gacStep h₁) (H.gacStep h₂) hr,
    fun ℓ c h₁ ε hε => ?_⟩
  obtain ⟨δ, hδ, hh⟩ := h.2 ℓ c (H.gacStep h₁) ε hε
  exact ⟨δ, hδ, fun ℓ' c' h₂ hn => hh ℓ' c' (H.gacStep h₂) hn⟩

end Agree

section Paper

variable {γ : ℝ}

/-- The EMPO paper's capability if the next one is `x` with the chance `p` and 0 otherwise.

* `γ`, `h0`, `h1`: the factor per round, between 0 and 1
* `x`, `p`: the number and its chance
* `c`, `hc`: the capability in some model with this law

The result is `c = γ (p x)`. -/
theorem paperC_mix (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {x p c : ℝ}
    (hc : GACStep (paperC γ) (roundDomain ℝ) (Finsupp.single x p + Finsupp.single 0 (1 - p)) c) :
    c = γ * (p * x) := by
  rw [(paperC_gacStep h0 h1 hc).1, Meas.expect_id_add_single, mul_zero, add_zero]
  simp [Meas.expect, Finsupp.sum_single_index]

/-- The EMPO paper's capability if the next one is `x` for sure.

* `γ`, `h0`, `h1`: the factor per round, between 0 and 1
* `x`: the next capability (implicit)
* `c`, `hc`: the capability in some model with this law

The result is `c = γ x`. -/
theorem paperC_sure (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {x c : ℝ}
    (hc : GACStep (paperC γ) (roundDomain ℝ) (Finsupp.single x 1) c) : c = γ * x := by
  rw [(paperC_gacStep h0 h1 hc).1]
  simp [Meas.expect, Finsupp.sum_single_index]

/-- The EMPO paper's capability meets (CF), also with the factor 0 or 1.

* `γ`, `h0`, `h1`: the factor per round, between 0 and 1

The result is the axiom. -/
theorem paperC_axiomCF (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : AxiomCF (paperC γ) (roundDomain ℝ) := by
  intro ℓ p c c' _ _ hc hc'
  rw [(paperC_gacStep h0 h1 hc).1, (paperC_gacStep h0 h1 hc').1, Meas.expect_add,
    Meas.expect_smul]
  simp only [Meas.expect, smul_eq_mul, mul_zero, Finsupp.sum_single_index, add_zero]
  ring

/-- The EMPO paper's capability meets (CDs), also with the factor 0 or 1.

* `γ`, `h0`, `h1`: the factor per round, between 0 and 1

The result is the axiom. -/
theorem paperC_axiomCDs (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : AxiomCDs (paperC γ) (roundDomain ℝ) :=
  ⟨γ, fun _ _ hc => paperC_sure h0 h1 hc⟩

/-- The EMPO paper's capability meets (CR), also with the factor 0 or 1.

* `γ`, `h0`, `h1`: the factor per round, between 0 and 1

The result is the axiom. -/
theorem paperC_axiomCR (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : AxiomCR (paperC γ) (roundDomain ℝ) := by
  intro x p y z c c' _ _ hy hc hz hc'
  rw [paperC_sure h0 h1 hc, paperC_mix h0 h1 hc', paperC_mix h0 h1 hy, paperC_sure h0 h1 hz]
  ring

/-- The EMPO paper's capability meets (CD), also with the factor 0 or 1.

* `γ`, `h0`, `h1`: the factor per round, between 0 and 1

The result is the axiom. -/
theorem paperC_axiomCD (h0 : 0 ≤ γ) (h1 : γ ≤ 1) : AxiomCD (paperC γ) (roundDomain ℝ) := by
  intro a b ha hb
  rw [paperC_sure h0 h1 hb, paperC_sure h0 h1 ha]
  ring

end Paper

/-- **Five axioms leave exactly the EMPO paper's capability in rounds**: (C2a), the capability is 0
exactly if the goal cannot be reached; (C3), it is 1 in the goal and below 1 elsewhere; (C6a), what
two laws have in common does not matter for which is better; (CF), failure scaling; and (CDs), a
sure step costs a fixed factor. No axiom on continuity or on better chances is needed.

* `C`: the capability

The result: the axioms hold if and only if there is a number `γ` between 0 and 1 such that `C` is
the mean of `γ ^ τ` on all models in rounds. -/
theorem roundCapability_iff (C : RoundGACObject ℝ) :
    (AxiomC2a C (roundDomain ℝ) ∧ AxiomC3 C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧
      AxiomCF C (roundDomain ℝ) ∧ AxiomCDs C (roundDomain ℝ)) ↔
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ CapAgree C (paperC γ) (roundDomain ℝ) := by
  constructor
  · rintro ⟨h2, h3, h6, hF, φ, hφ⟩
    have H : RoundCap C := ⟨h2, h3, hF⟩
    have hval : ∀ x ∈ stepValues C, lawVal C (Finsupp.single x 1) = φ * x := fun x hx =>
      hφ x _ (H.step (Fits.single hx zero_le_one) (Meas.mass_single' x 1))
    have hφγ : φ = gacGap C := by
      have := hval 1 one_mem_stepValues
      rw [H.lawVal_one, mul_one] at this
      exact this.symm
    rw [hφγ] at hval
    have hpos := H.gap_pos h6 (hval _ gap_mem_stepValues)
    exact ⟨gacGap C, hpos, H.gap_lt_one, fun M π h g s hM hg =>
      (H.eq_paperC h6 hpos hval hM hg s).1⟩
  · rintro ⟨γ, h0, h1, H⟩
    exact ⟨H.axiomC2a (paperC_axiomC2a h0), H.axiomC3 (paperC_axiomC3 h0.le h1),
      H.axiomC6a (paperC_axiomC6a h0 h1.le), H.axiomCF (paperC_axiomCF h0.le h1.le),
      H.axiomCDs (paperC_axiomCDs h0.le h1.le)⟩

/-- **The same with (CR) and (CD) in place of (CDs)**: a risk may come before or after a sure step,
and the second round of delay costs the same factor as the first.

* `C`: the capability

The result: the six axioms hold if and only if there is a number `γ` between 0 and 1 such that `C`
is the mean of `γ ^ τ` on all models in rounds. -/
theorem roundCapability_iff_delays (C : RoundGACObject ℝ) :
    (AxiomC2a C (roundDomain ℝ) ∧ AxiomC3 C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧
      AxiomCF C (roundDomain ℝ) ∧ AxiomCR C (roundDomain ℝ) ∧ AxiomCD C (roundDomain ℝ)) ↔
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ CapAgree C (paperC γ) (roundDomain ℝ) := by
  constructor
  · rintro ⟨h2, h3, h6, hF, hR, hD⟩
    have H : RoundCap C := ⟨h2, h3, hF⟩
    have hst : ∀ {x : ℝ}, x ∈ stepValues C →
        GACStep C (roundDomain ℝ) (Finsupp.single x 1) (lawVal C (Finsupp.single x 1)) :=
      fun hx => H.step (Fits.single hx zero_le_one) (Meas.mass_single' _ 1)
    have hmix : ∀ {x p : ℝ}, x ∈ stepValues C → 0 ≤ p → p ≤ 1 →
        GACStep C (roundDomain ℝ) (Finsupp.single x p + Finsupp.single 0 (1 - p))
          (p * lawVal C (Finsupp.single x 1)) := fun hx hp0 hp1 => by
      rw [← H.scale_single hx hp0 hp1]
      exact H.step ((Fits.single hx hp0).add (Fits.single zero_mem_stepValues (sub_nonneg.2 hp1)))
        (by rw [Meas.mass_add', Meas.mass_single', Meas.mass_single']; ring)
    have h1 : GACStep C (roundDomain ℝ) (Finsupp.single 1 1) (gacGap C) := by
      have := hst (one_mem_stepValues (C := C))
      rwa [H.lawVal_one] at this
    have hγ : lawVal C (Finsupp.single (gacGap C) 1) = gacGap C * gacGap C :=
      hD _ _ h1 (hst gap_mem_stepValues)
    have hval : ∀ x ∈ stepValues C, lawVal C (Finsupp.single x 1) = gacGap C * x := by
      rintro x (rfl | ⟨q, hq, rfl⟩)
      · rw [H.lawVal_one, mul_one]
      · have hy := hmix (one_mem_stepValues (C := C)) hq.1 hq.2
        rw [H.lawVal_one] at hy
        have := hR 1 q _ _ _ _ hq.1 hq.2 hy (hst (Or.inr ⟨q, hq, rfl⟩)) h1
          (hmix gap_mem_stepValues hq.1 hq.2)
        rw [this, hγ]
        ring
    have hpos := H.gap_pos h6 hγ
    exact ⟨gacGap C, hpos, H.gap_lt_one, fun M π h g s hM hg =>
      (H.eq_paperC h6 hpos hval hM hg s).1⟩
  · rintro ⟨γ, h0, h1, H⟩
    exact ⟨H.axiomC2a (paperC_axiomC2a h0), H.axiomC3 (paperC_axiomC3 h0.le h1),
      H.axiomC6a (paperC_axiomC6a h0 h1.le), H.axiomCF (paperC_axiomCF h0.le h1.le),
      H.axiomCR (paperC_axiomCR h0.le h1.le), H.axiomCD (paperC_axiomCD h0.le h1.le)⟩

/-- With the other four axioms, (CDs) says the same as (CR) and (CD) together.

* `C`: the capability (implicit)
* `h2`, `h3`, `h6`, `hF`: `C` meets (C2a), (C3), (C6a) and (CF)

The result is the equivalence. -/
theorem sureStep_iff_delays {C : RoundGACObject ℝ} (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h6 : AxiomC6a C (roundDomain ℝ))
    (hF : AxiomCF C (roundDomain ℝ)) :
    AxiomCDs C (roundDomain ℝ) ↔ AxiomCR C (roundDomain ℝ) ∧ AxiomCD C (roundDomain ℝ) := by
  constructor
  · intro h
    exact ((roundCapability_iff_delays C).2
      ((roundCapability_iff C).1 ⟨h2, h3, h6, hF, h⟩)).2.2.2.2
  · rintro ⟨hR, hD⟩
    exact ((roundCapability_iff C).2
      ((roundCapability_iff_delays C).1 ⟨h2, h3, h6, hF, hR, hD⟩)).2.2.2.2

/-- **The other axioms follow**: (C1a), the capability depends only on the law of what will happen;
(C4a), only on the law of the next capability; and (C5a), it is continuous in this law and rises if
the chance of a better state grows at the cost of a worse one.

* `C`: the capability (implicit)
* `h2`, `h3`, `h6`, `hF`, `hS`: `C` meets (C2a), (C3), (C6a), (CF) and (CDs)

The result is the conjunction of the three axioms. -/
theorem roundCapability_rest {C : RoundGACObject ℝ} (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h6 : AxiomC6a C (roundDomain ℝ))
    (hF : AxiomCF C (roundDomain ℝ)) (hS : AxiomCDs C (roundDomain ℝ)) :
    AxiomC1a C (roundDomain ℝ) ∧ AxiomC4a C (roundDomain ℝ) ∧ AxiomC5a C (roundDomain ℝ) := by
  obtain ⟨γ, h0, h1, H⟩ := (roundCapability_iff C).1 ⟨h2, h3, h6, hF, hS⟩
  exact ⟨H.axiomC1a (paperC_axiomC1a γ), H.axiomC4a (paperC_axiomC4a h0.le h1.le),
    H.axiomC5a (paperC_axiomC5a h0 h1.le)⟩

end SafeAgents

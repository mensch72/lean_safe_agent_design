import Trial.Power.Axioms.Parallel

/-!
# Formula (2) for relevant humans from its two forms: the last step of the proof

This file proves the last step of the necessity theorem on the general layer,
`ipPaperFormGenRel_of_forms`: the sum form with a power as inner function and `λ log₂ (· / α)` as
outer function above `α` gives formula (2) for relevant humans.

**Status of the claims it serves** (25 December 2026). `FirstTheoremIPZRel`
(`Trial/Power/Axioms/Parallel.lean`) and its first repair `FirstTheoremIPZRelRec` are proved, but
they hold emptily: no individual power meets their hypotheses together (`firstTheoremIPZRel`,
`firstTheoremIPZRelRec`, `FindingIPZRelEmpty`, `FindingIPZRelRecEmpty`;
`FirstIPVerdictZEmpty.lean`). The repair with content, `FirstTheoremIPZFaithful`
(`FirstIPVerdictZFaithful.lean`), is proved as `firstTheoremIPZFaithful`
(`FirstIPVerdictZMain.lean`). No named hypothesis remains: Q1 to Q3 are theorems
(`SafeAgents/Axiomatics/ClassicalProofs*.lean`).

The steps before the last one, as they were planned for `coverageDomain` with `C = paperGAC
(RuleFamily.paper dr (Discount.ofRate ω))` and the `f` and `F` of `IPSeparableGen`; the proof of
`firstTheoremIPZFaithful` follows them on `coverageExactDomain`:

1. the capabilities of carried goals lie in `[0, 1]`, and a relevant human has a goal of
   capability 1 at the state (hypotheses `hC` and `hge` below);
2. the outer function: for every `X ≥ f 1` and `k ≥ 1`, a member of `coverageDomain` with a
   relevant human whose sum is `X`, a static member with `k` goals at its state, and their
   parallel evolution in `coverageDomain` with the sum `k X` (`parA_static_cap_of_carrier'`), so
   that (I7-Sr) gives `F (k X) = F X + F (k f 1)`; then `logOuter_of_multipliers`
   (`SafeAgents/Axiomatics/Steps.lean`) with `additiveOuter_holds`.  For part (a) a static
   member must also be decided at once (`DecidedAtOnceFor`);
3. the inner function: for part (a), a member decided at once with the profile `{1, p}`
   (`parSG_gac_decided`), so that (I7-Zr) and step 2 give `f (p y) f 1 = f p · f y`, then
   `power_of_mul` (`SafeAgents/Power/Axioms/SMPowMonoScale.lean`); for part (b), waits of every
   duration with (I6-D), which keep the order of sums under every factor `e^(−ω d)`, then
   `power_of_scale` (the same file).

On the SemiMarkov domain steps 2 and 3 are `logForm_of_static` and `power_of_i6d`.
-/

namespace SafeAgents

/-- **Formula (2) for relevant humans from the two forms** [proved]: if individual power is `F`
of the sum of `f` of the capabilities (`IPSumFormGen`), `f x = α x^ζ` on `[0, 1]`, `F X = λ log₂
(X / α)` for `X ≥ α`, the capabilities of carried goals lie in `[0, 1]` and the sum of their
powers `ζ` is at least 1 for a relevant human, then `I_h(x) = λ log₂ ∑_g C_h^g(x)^ζ` for
relevant humans.

* `C`: the capability object on the general layer (implicit)
* `I`: the individual power object on the general layer (implicit)
* `𝒟`: the domain on the general layer (implicit)
* `f`, `F`: the inner and the outer function of the sum form (implicit)
* `lam`, `ζ`, `α`: the factor `λ`, the exponent and the value `f 1` (implicit)
* `hlam`, `hζ`, `hα`: `0 < λ`, `0 < ζ`, `0 < α`
* `hsum`: the sum form `IPSumFormGen C I 𝒟 f F`
* `hf`: `f x = α x^ζ` on `[0, 1]`
* `hF`: `F X = λ log₂ (X / α)` for `X ≥ α`
* `hC`: on `𝒟` the capability of every carried goal lies in `[0, 1]`
* `hge`: on `𝒟`, for a human relevant at the state, the sum of `C^ζ` over its goals is at least 1

The result is `IPPaperFormGenRel C I 𝒟 0`. -/
theorem ipPaperFormGenRel_of_forms {C : GACObject ℝ} {I : IPObject ℝ} {𝒟 : GenDomain ℝ}
    {f F : ℝ → ℝ} {lam ζ α : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ) (hα : 0 < α)
    (hsum : IPSumFormGen C I 𝒟 f F)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = α * x ^ ζ)
    (hF : ∀ X : ℝ, α ≤ X → F X = lam * Real.logb 2 (X / α))
    (hC : ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ)
      (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ) (x : X),
      𝒟 W H π → (H.goals h).carrier g → C.val W H π h g x ∈ Set.Icc (0 : ℝ) 1)
    (hge : ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ)
      (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (x : X)
      (gl : List Γ), 𝒟 W H π → h ∈ H.relevant x → gl.Nodup →
      (∀ g, (H.goals h).carrier g ↔ g ∈ gl) →
      1 ≤ (gl.map fun g => C.val W H π h g x ^ ζ).sum) :
    IPPaperFormGenRel C I 𝒟 0 := by
  refine ⟨lam, ζ, hlam, hζ, fun W H π h x gl hD hrel hnd hgl => ?_⟩
  have e : (gl.map fun g => f (C.val W H π h g x)).sum
      = α * (gl.map fun g => C.val W H π h g x ^ ζ).sum := by
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun g hg => hf _ (hC W H π h g x hD ((hgl g).2 hg))
  rw [hsum W H π h x gl hD hnd hgl, e,
    hF _ (le_mul_of_one_le_right hα.le (hge W H π h x gl hD hrel hnd hgl)),
    mul_div_cancel_left₀ _ hα.ne']

end SafeAgents

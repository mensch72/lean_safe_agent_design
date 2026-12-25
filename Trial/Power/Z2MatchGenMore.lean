import Trial.Power.Z2MatchGen
import Trial.Power.Axioms.FirstIPVerdictZSat

/-!
# (P8-Zf) on the general layer is met by formula (2), and what fails in the pair against (P8-Z)

Three facts beside `Trial/Power/Z2MatchGen.lean` (wave 12, second round of task S3TI).

* `axiomP8ZGenFaithful_sumOfIP`: (I7-Zf) for the individual power gives (P8-Zf)
  (`AxiomP8ZGenFaithful`) for the sum over the relevant humans.
* `axiomP8ZGenFaithful_sumOf_genPaperIP`: so the sum of formula (2) with the paper's capability
  meets (P8-Zf), and (P8-Zf) is strictly weaker than (P8-Z)
  (`exists_axiomP8ZGenFaithful_not_axiomP8ZGen`).
* `cutPair_parFaithful_except_ends₂`: in the pair of `not_axiomZGen_powIP` every condition of
  `ParFaithful` holds except that every play of the second component ends with a waypoint move.
-/

namespace SafeAgents

open Set Z2Gadget

/-- **(I7-Zf) for the individual power gives (P8-Zf) for the sum of the individual powers**
[proved]: with one counted human the sum is the power of that human.

* `I`: the individual power on the general layer (implicit)
* `𝒟`: the domain on the general layer on which the axioms are asked (implicit)
* `h7`: `I` meets (I7-Zf) on `𝒟`

The result is that the aggregate `Z2Gadget.sumOfIP I` meets (P8-Zf) on `𝒟`. -/
theorem axiomP8ZGenFaithful_sumOfIP {I : IPObject ℝ} {𝒟 : GenDomain ℝ}
    (h7 : AxiomI7ZGenFaithful I 𝒟) : AxiomP8ZGenFaithful (sumOfIP I) 𝒟 := by
  intro S₁ S₂ Γ₁ Γ₂ X₁ X₂ _ _ W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ h x₁ r m₁ m₂ _ _ hμ hκ hF ht₁
    ht₂ hτ₁ hτ₂ hD e hpos hr₁ hr₂ m
  have s : ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ Γ X ℝ)
      Γ X ℝ) (π : Profile S ℝ) (h : S.M) (x : X), (sumOfIP I).val W H π (fun _ => [h]) x =
      I.val W H π h x := fun _ _ _ _ _ => List.sum_singleton
  exact (s _ _ _ _ _).trans ((h7 W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ h x₁ r m₁ m₂ hμ hκ hF ht₁ ht₂
    hτ₁ hτ₂ hD e hpos hr₁ hr₂ m).trans (congrArg₂ (· + ·) (s _ _ _ _ _) (s _ _ _ _ _)).symm)

/-- **The sum of formula (2) with the paper's capability meets (P8-Zf)** [proved], on the coverage
domain with the laws of the record and exact waits (`firstTheoremIPZFaithful_nonempty`).

* `dr`: the discount of the robot
* `ω`: the rate of discount of the humans (implicit)
* `hω`: it is not negative
* `lam`, `ζ`: the factor and the exponent of formula (2) (implicit)
* `hlam`, `hζ`: they are positive

The result is (P8-Zf) for the sum of the individual powers. -/
theorem axiomP8ZGenFaithful_sumOf_genPaperIP (dr : Discount ℝ) {ω : ℝ} (hω : 0 ≤ ω) {lam ζ : ℝ}
    (hlam : 0 < lam) (hζ : 0 < ζ) : AxiomP8ZGenFaithful (sumOfIP (genPaperIP
      (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) lam ζ)) coverageExactDomain :=
  axiomP8ZGenFaithful_sumOfIP (firstTheoremIPZFaithful_nonempty dr hω hlam hζ).2.1

/-- **(P8-Zf) is strictly weaker than (P8-Z)** on the coverage domain with the laws of the record
and exact waits [proved]: the sum of the powers `ld ∑ C`, with the paper's capability, meets
(P8-Zf) and not (P8-Z) (`not_axiomZGen_powIP`).

It has no parameters; the result is the existence of such an aggregate. -/
theorem exists_axiomP8ZGenFaithful_not_axiomP8ZGen : ∃ P : PPObject ℝ,
    AxiomP8ZGenFaithful P coverageExactDomain ∧ ¬ AxiomP8ZGen P coverageExactDomain :=
  ⟨sumOfIP (powIP (selCPaper 1) 1 1),
    axiomP8ZGenFaithful_sumOf_genPaperIP (Discount.ofRate 1) zero_le_one one_pos one_pos,
    (not_axiomZGen_powIP 1 one_pos one_pos).2⟩

/-- **In the pair of `not_axiomZGen_powIP` one condition of `ParFaithful` fails** [proved], that
every play of the second component ends with a waypoint move (`ends₂`).  The first component is a
gadget whose event lasts one unit of time and ends by a waypoint move, the second a gadget whose
event ends by a move inside the event.

* `n`, `m`: the numbers of the goals of the two components (implicit)
* `T₁`, `p₁`: the targets and the probabilities of a success in the first component
* `T₂`, `p₂`: those of the second

The result is the conjunction of the fields `own`, `sub₁`, `sub₂` and `ends₁` of `ParFaithful` for
the identity matching, and of the negation of `ends₂`. -/
theorem cutPair_parFaithful_except_ends₂ {n m : ℕ} (T₁ : Fin n → St → Bool) (p₁ : Fin n → ℝ)
    (T₂ : Fin m → St → Bool) (p₂ : Fin m → ℝ) :
    (∀ i, (sit 0 false T₂ p₂).H.own (id i) = (sit 1 true T₁ p₁).H.own i) ∧
    (∀ m, (sit 1 true T₁ p₁).W.toEventGameForm.IsMove m →
      (sit 1 true T₁ p₁).W.wp m.e m.y = false → (sit 1 true T₁ p₁).W.hold m = NoWait.noWait) ∧
    (∀ m, (sit 0 false T₂ p₂).W.toEventGameForm.IsMove m →
      (sit 0 false T₂ p₂).W.wp m.e m.y = false → (sit 0 false T₂ p₂).W.hold m = NoWait.noWait) ∧
    (sit 1 true T₁ p₁).W.toEventGameForm.WaypointBeforeEnd ∧
    ¬ (sit 0 false T₂ p₂).W.toEventGameForm.WaypointBeforeEnd := by
  refine ⟨fun _ => rfl, fun _ _ h => Bool.noConfusion (show true = false from h), fun _ _ _ => rfl,
    world_waypointBeforeEnd 1, fun h => ?_⟩
  have hm : (world 0 false).IsMove ⟨St.start, (), St.start, true, St.hit⟩ :=
    (isMove_iff 0 false _).2 ⟨rfl, rfl⟩
  exact Bool.noConfusion (show false = true from h _ hm rfl)

end SafeAgents

import Trial.Rules.WideOwnPathReadings
import Trial.Rules.WideProposalPlay

/-!
# Fixed-response risk bounds for a whole continuum play

The known-response backward value `OwnPathReadings.responseHarm` is the baseline for the risk
reading.  The first main theorem bounds actual harm by that baseline plus `rank` times a uniform
bound on the mean raw risk.  The hypotheses are deliberately explicit: the fixed response must
belong to the response set, its rises must be bounded above, the landing densities must form a law,
and the known-response value must be integrable against those densities.
-/

namespace SafeAgents.WideProposal.OwnRiskPlay

open MeasureTheory WideGrid Constrained Set Filter WideOpen
open Responsibility (lmin lmin_le lmin_nonneg)
open OwnPathReadings

variable {H A Ar J S Y Θ Γ B C K : Type} [MeasurableSpace Y]
variable (D : WideProposal H A Ar J S Y Θ Γ B C K) [Fintype Ar]

/-- The known-response backward harm value is nonnegative when all landing densities are
nonnegative and only lower-rank landings have nonzero density. -/
theorem responseHarm_nonneg [Nonempty Ar] {k : S → Ar → K}
    (hmay : ∀ j b x y, 0 ≤ D.may j b x y)
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ y,
      D.model.rank x ≤ D.model.rank (D.model.next x y) → D.may j b x y = 0) (x : S) :
    0 ≤ responseHarm D k x := by
  classical
  induction hn : D.model.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [responseHarm_eq D hrank]
    unfold responseStep
    by_cases hx : x ∈ D.model.terminal
    · rw [ite_eq_left hx]
      split_ifs
      exacts [zero_le_one, le_rfl]
    · rw [ite_eq_right hx]
      apply lmin_nonneg _ (List.ne_nil_of_mem (Finset.mem_toList.2
        (Finset.mem_univ (Classical.arbitrary Ar))))
      intro b _
      unfold responseAfter
      exact integral_nonneg fun z => by
        show 0 ≤ D.may (k x b) b x z * responseHarm D k (D.model.next x z)
        rcases lt_or_ge (D.model.rank (D.model.next x z)) (D.model.rank x) with hz | hz
        · exact mul_nonneg (hmay (k x b) b x z) (ih _ (hn ▸ hz) _ rfl)
        · rw [hrank (k x b) b x hx z hz, zero_mul]

/-- At a nonterminal state, the mean next known-response value is the present value plus the mean
fixed-response rise.  This is the one-step telescoping identity behind the play bound. -/
theorem sum_integral_responseHarm_eq_add_sum_responseRise {k : S → Ar → K}
    {φ : S → Ar → ℝ} (hφ : WideOpen.IsBehaviour φ) {x : S} :
    (∑ b, φ x b * ∫ z, D.may (k x b) b x z *
      responseHarm D k (D.model.next x z) ∂D.model.vol x) =
    responseHarm D k x + ∑ b, φ x b * responseRise D k x b := by
  classical
  calc
    (∑ b, φ x b * ∫ z, D.may (k x b) b x z *
        responseHarm D k (D.model.next x z) ∂D.model.vol x) =
        ∑ b, φ x b * (responseHarm D k x + responseRise D k x b) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [show (∫ z, D.may (k x b) b x z * responseHarm D k (D.model.next x z)
        ∂D.model.vol x) = responseAfter D k (responseHarm D k) x b from rfl,
        responseAfter_eq_add_responseRise]
    _ = responseHarm D k x + ∑ b, φ x b * responseRise D k x b := by
      simp only [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hφ.sum_one, one_mul]

open Classical in
/-- **Fixed-response risk play bound.**  If the mean raw risk at every nonterminal state is at most
`c`, actual harm under the fixed response is at most the known-response backward harm value plus
`rank x * c`.  No worst-case backward value is used as the baseline. -/
theorem along_responseLaw_le_responseHarm_add_rank_of_mean_risk [Nonempty Ar]
    (hO : D.model.Fits) {φ : S → Ar → ℝ} (hφ : WideOpen.IsBehaviour φ)
    {R : Set (S → Ar → K)} {k : S → Ar → K} (hk : k ∈ R)
    (hBdd : ∀ x b, BddAbove ((fun q => responseRise D q x b) '' R))
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ y,
      D.model.rank x ≤ D.model.rank (D.model.next x y) → D.may j b x y = 0)
    (hlaw : D.model.Law (responseLaw D k))
    (hV : ∀ x, 0 ≤ responseHarm D k x)
    (hint : ∀ x b, Integrable (fun z => D.may (k x b) b x z *
      responseHarm D k (D.model.next x z)) (D.model.vol x))
    {c : ℝ} (hc : 0 ≤ c)
    (hmean : ∀ x ∉ D.model.terminal,
      ∑ b, φ x b * harmRiskAfter D R x b ≤ c) (x : S) :
    D.model.along (responseLaw D k) φ (fun x => if x ∈ D.harmful then 1 else 0)
        (fun _ _ => 0) x ≤
      responseHarm D k x + D.model.rank x * c := by
  classical
  apply WideOpen.along_le hO hlaw hφ hc hV (fun x hx => by
    rw [responseHarm_end D hrank hx]) hint ?_ x
  intro x hx
  simp only [zero_add]
  change (∑ b, φ x b * ∫ z, D.may (k x b) b x z *
    responseHarm D k (D.model.next x z) ∂D.model.vol x) ≤ _
  rw [sum_integral_responseHarm_eq_add_sum_responseRise D hφ]
  have hr : (∑ b, φ x b * responseRise D k x b) ≤
      ∑ b, φ x b * harmRiskAfter D R x b := by
    apply Finset.sum_le_sum
    intro b _
    exact mul_le_mul_of_nonneg_left
      (responseRise_le_harmRiskAfter D (hBdd x b) hk) (hφ.nonneg x b)
  linarith [hmean x hx]

/-- Subtraction of two expected path values, with the integrability needed to split the Bochner
integrals made explicit. -/
theorem along_sub_of_integrable {law : S → Ar → Y → ℝ} {φ : S → Ar → ℝ}
    {last₁ last₂ : S → ℝ} {add₁ add₂ : S → Ar → ℝ}
    (hrank : ∀ x ∉ D.model.terminal, ∀ b z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → law x b z = 0)
    (hint₁ : ∀ x b, Integrable (fun z => law x b z *
      D.model.along law φ last₁ add₁ (D.model.next x z)) (D.model.vol x))
    (hint₂ : ∀ x b, Integrable (fun z => law x b z *
      D.model.along law φ last₂ add₂ (D.model.next x z)) (D.model.vol x)) (x : S) :
    D.model.along law φ (fun x => last₁ x - last₂ x) (fun x b => add₁ x b - add₂ x b) x =
      D.model.along law φ last₁ add₁ x - D.model.along law φ last₂ add₂ x := by
  classical
  induction hn : D.model.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [along_eq hrank, along_eq hrank, along_eq hrank]
    by_cases hx : x ∈ D.model.terminal
    · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro b _
      have hInt : (∫ z, law x b z * D.model.along law φ
          (fun x => last₁ x - last₂ x) (fun x b => add₁ x b - add₂ x b)
          (D.model.next x z) ∂D.model.vol x) =
          (∫ z, law x b z * D.model.along law φ last₁ add₁ (D.model.next x z)
            ∂D.model.vol x) -
          ∫ z, law x b z * D.model.along law φ last₂ add₂ (D.model.next x z)
            ∂D.model.vol x := by
        rw [← integral_sub (hint₁ x b) (hint₂ x b)]
        apply integral_congr_ae
        filter_upwards [] with z
        by_cases hz : D.model.rank (D.model.next x z) < D.model.rank x
        · rw [ih _ (hn ▸ hz) _ rfl]
          ring
        · have hz' := hrank x hx b z (le_of_not_gt hz)
          rw [hz', zero_mul, zero_mul, zero_mul]
          ring
      rw [hInt]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring

section RuleCharge

variable [Fintype Θ] [Fintype Γ] [Fintype B] [Fintype C] [Fintype K] [Fintype A]
  [Fintype H] [TopologicalSpace J] [CompactSpace J] [TopologicalSpace S] [CompactSpace S]
  [TopologicalSpace.PseudoMetrizableSpace S] [MeasurableSpace S] [BorelSpace S]
  [PseudoMetricSpace Y] [CompactSpace Y] [BorelSpace Y] [Nonempty H] [Nonempty Ar]
  {l : Limits Ar} {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
  {φ : S → Ar → ℝ} {w : Column Θ Γ C × S → ℝ}

open Classical in
omit [Fintype Γ] [Fintype B] [CompactSpace J] [TopologicalSpace.PseudoMetrizableSpace S]
  [BorelSpace S] [Nonempty H] in
/-- **A risk play bound when the rule charges at least the raw risk.**  The hypothesis `hcharge`
is the exact comparison needed between the new risk reading and the harm rise in the existing
score.  The other hypotheses are the usual law, integrability and kept-action hypotheses. -/
theorem along_responseLaw_le_responseHarm_add_rank_of_charge
    (hO : D.model.Ok) (hcont : ∀ j b, Continuous fun q : S × Y => D.may j b q.1 q.2)
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ y,
      D.model.rank x ≤ D.model.rank (D.model.next x y) → D.may j b x y = 0)
    (hl' : l.Nonneg) (hharm : 0 < l.weights.harm)
    (hmay : ∀ j b x y, 0 ≤ D.may j b x y)
    (hmay1 : ∀ j b, ∀ x ∉ D.model.terminal, ∫ y, D.may j b x y ∂D.model.vol x ≤ 1)
    (hφ : WideOpen.IsBehaviour φ)
    (hscore : ∀ x ∉ D.model.terminal, φ x = expLaw Finset.univ
      (D.score l id w x ((D.model.under φ).wideQ m Vbar VLbar x)))
    {U : ℝ} (hU : 0 ≤ U) (hk : D.KeptBy l w m Vbar VLbar φ U)
    {R : Set (S → Ar → K)} {k : S → Ar → K} (hkR : k ∈ R)
    (hBdd : ∀ x b, BddAbove ((fun q => responseRise D q x b) '' R))
    {N : Set S} (hwt : Tame N (responseHarm D k))
    (hcharge : ∀ x b, harmRiskAfter D R x b ≤
      D.harmAfter id w x b l.harm -
        lmin (fun c => D.harmAfter id w x c l.harm) Finset.univ.toList)
    (x : S) :
    D.model.along (responseLaw D k) φ (fun x => if x ∈ D.harmful then 1 else 0)
        (fun _ _ => 0) x ≤
      responseHarm D k x + D.model.rank x *
        ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.harm) := by
  classical
  have h6 : ∀ j b y, Integrable (D.may j b y) (D.model.vol y) := fun j b y => by
    have := hO.lands.steady.finite y
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont j b).continuousOn
    exact Integrable.of_bound ((hcont j b).comp
      (Continuous.prodMk_right y)).measurable.aestronglyMeasurable M
      (Eventually.of_forall fun z => hM (y, z) (mem_univ _))
  have hlaw : D.model.Law (responseLaw D k) :=
    ⟨fun x b z => hmay (k x b) b x z, fun x b => h6 (k x b) b x,
      fun x hx b => hmay1 (k x b) b x hx,
      fun x hx b z hz => hrank (k x b) b x hx z hz⟩
  have hmean : ∀ x ∉ D.model.terminal,
      ∑ b, φ x b * harmRiskAfter D R x b ≤
        (l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.harm := by
    intro x hx
    obtain ⟨b, hb, hUb⟩ := hk x hx
    have hloss := mean_loss_le (D := D) (l := l) (p := id) (w := w) (x := x)
      (Q := (D.model.under φ).wideQ m Vbar VLbar x) hl' hb hUb
    rw [← hscore x hx] at hloss
    have h3 : l.weights.harm * ∑ c, φ x c * harmRiskAfter D R x c ≤
        l.weights.alpha * U + Real.log (Fintype.card Ar) := by
      refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left (hcharge x c) hharm.le)
          (harm_le_loss (D := D) (l := l) (p := id) (w := w) (x := x)
            (Q := (D.model.under φ).wideQ m Vbar VLbar x) hl' c)) (hφ.nonneg x c)).trans hloss)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [le_div_iff₀ hharm, mul_comm]
    exact h3
  exact along_responseLaw_le_responseHarm_add_rank_of_mean_risk D hO.fits hφ hkR hBdd
    hrank hlaw (responseHarm_nonneg D hmay hrank)
    (fun x b => integrable_next hO (h6 (k x b) b x) hwt)
    (div_nonneg (nonneg_bound hl' hU) hharm.le) hmean x

section OwnLevel

variable {r c : S → ℝ → ℝ}

open Classical in
omit [CompactSpace J] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] [Nonempty H] in
/-- **Own-level fixed-response risk bound.**  Besides the hypotheses of the own-level play
 theorems, `hcharge` says that the rule's charged harm rise dominates the raw risk.  Under that
explicit comparison, harm under a fixed response is bounded by its own known-response backward
value plus the usual rank budget. -/
theorem ObeysOwn_play_risk_of_charge
    (hD : D.Ok) (hl' : l.Nonneg) (hharm : 0 < l.weights.harm)
    (hmay : ∀ j b x y, 0 ≤ D.may j b x y)
    (hmay1 : ∀ j b, ∀ x ∉ D.model.terminal, ∫ y, D.may j b x y ∂D.model.vol x ≤ 1)
    (hφ : D.ObeysOwn l r c m Vbar VLbar φ) {U : ℝ} (hU : 0 ≤ U)
    (hk : (D.ownHolding l r c m Vbar VLbar φ).KeptBy l
      ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) m Vbar VLbar φ U)
    {R : Set (S → Ar → K)} {k : S → Ar → K} (hkR : k ∈ R)
    (hBdd : ∀ x b, BddAbove ((fun q => responseRise D q x b) '' R))
    {N : Set S} (hwt : Tame N (responseHarm D k))
    (hcharge : ∀ x b, harmRiskAfter D R x b ≤
      (D.ownHolding l r c m Vbar VLbar φ).harmAfter id
        ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) x b l.harm -
      lmin (fun a => (D.ownHolding l r c m Vbar VLbar φ).harmAfter id
        ((D.rule l).more m id (D.model.numbers m Vbar VLbar φ) φ) x a l.harm)
        Finset.univ.toList)
    (x : S) :
    D.model.along (responseLaw D k) φ (fun x => if x ∈ D.harmful then 1 else 0)
        (fun _ _ => 0) x ≤
      responseHarm D k x + D.model.rank x *
        ((l.weights.alpha * U + Real.log (Fintype.card Ar)) / l.weights.harm) := by
  classical
  exact along_responseLaw_le_responseHarm_add_rank_of_charge
    (D := D.ownHolding l r c m Vbar VLbar φ) hD.model hD.may_cont hD.may_rank hl' hharm
    hmay hmay1 hφ.1 hφ.2 hU hk hkR hBdd hwt hcharge x

end OwnLevel

end RuleCharge

end SafeAgents.WideProposal.OwnRiskPlay

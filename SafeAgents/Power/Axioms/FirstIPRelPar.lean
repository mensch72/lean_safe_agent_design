import SafeAgents.Power.Axioms.Parallel
import SafeAgents.Models.Domains.Parallel.SemiMarkovProductProof

/-!
# The parallel product of two members of the coverage domain

The parallel evolution of two members of `coverageDomain`, with the product record and the
product profile, is a member of `coverageDomain` (`coverageDomain_par`), for a matching of the
movers and event times of both components.  No condition on the own movers is needed here; the laws
of the record of the product (`HumanModel.par_wf`) need own movers matched with own movers.
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ : Type}

/-- **The product of two policies is a policy** of the product signature.

* `S₁`, `S₂`: the signatures of the two components (implicit)
* `κ`: the matching of the product signature (implicit)
* `π₁`, `π₂`: the two profiles over ℝ (implicit)
* `h₁`, `h₂`: they are policies

The result is `(Profile.par S₁ S₂ κ π₁ π₂).IsPolicy`. -/
theorem Profile.par_isPolicy {κ : S₂.M → S₁.M} {π₁ : Profile S₁ ℝ} {π₂ : Profile S₂ ℝ}
    (h₁ : π₁.IsPolicy) (h₂ : π₂.IsPolicy) : (Profile.par S₁ S₂ κ π₁ π₂).IsPolicy where
  onMenu := by
    rintro (e | e) b a ha
    · obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map_of_mem (h₁.onMenu e b.1 a' ha')
    · obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map_of_mem (h₂.onMenu e b.2 a' ha')
  prob := by
    rintro (e | e) b hb
    · exact (h₁.prob e b.1 fun h => hb (by simp [GameSig.par, h])).map _
    · exact (h₂.prob e b.2 fun h => hb (by simp [GameSig.par, h])).map _

variable [DecidableEq X₁] [DecidableEq X₂]

/-- **The parallel product of two well-formed world models is well formed**, for a matching of the
movers and event times of both components.

* `S₁`, `S₂`, `X₁`, `X₂`: the signatures and the states of the two components (implicit)
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared
* `W₁`, `W₂`: the two world models over ℝ (implicit)
* `μ`, `κ`: the matching (implicit)
* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the two components (implicit)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `he₁`, `he₂`: the event times of the two components (`EventTimes`)
* `h₁`, `h₂`: the two world models are well formed

The result is `(W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).WF`. -/
theorem WorldModel.par_wf {W₁ : WorldModel S₁ X₁ ℝ} {W₂ : WorldModel S₂ X₂ ℝ} {μ : S₁.M → S₂.M}
    {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ} (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (he₁ : W₁.toEventGameForm.EventTimes t₁ τ₁)
    (he₂ : W₂.toEventGameForm.EventTimes t₂ τ₂) (h₁ : W₁.WF) (h₂ : W₂.WF) :
    (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).WF where
  form := EventGameForm.parA_wf (hμ := hμ) (hm := hm) (hfix := fun _ hd => WaitLaw.fixed_wf hd)
    (hnone := WaitLaw.none_wf) (hG₁ := h₁.form) (hG₂ := h₂.form) (he₁ := he₁) (he₂ := he₂)
  importance_nonneg := by
    intro p hp
    change p ∈ (((W₁.importance.prod W₂.importance).map fun p => (p.1, p.2, _)).entries) at hp
    simp only [FinDist.prod, FinDist.bind, FinDist.map, List.mem_map, List.mem_flatMap] at hp
    obtain ⟨q, ⟨q₁, hq₁, q₂, ⟨q₃, hq₃, rfl⟩, rfl⟩, rfl⟩ := hp
    exact mul_nonneg (h₁.importance_nonneg _ hq₁) (h₂.importance_nonneg _ hq₃)

/-- **The coverage domain is closed under the parallel product** with the product record and the
product profile, for a matching of the movers and event times of both components.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`: the signatures, the goal labels and the states of the two
  components (implicit)
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared
* `W₁`, `H₁`, `π₁`; `W₂`, `H₂`, `π₂`: the two triples (implicit)
* `μ`, `κ`: the matching (implicit)
* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the two components (implicit)
* `hμ`, `hm`, `he₁`, `he₂`: as in `WorldModel.par_wf`
* `h₁`, `h₂`: the two triples are members of `coverageDomain`

The result is that the product lies in `coverageDomain`. -/
theorem coverageDomain_par {W₁ : WorldModel S₁ X₁ ℝ}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ ℝ) Γ₁ X₁ ℝ} {π₁ : Profile S₁ ℝ}
    {W₂ : WorldModel S₂ X₂ ℝ} {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ ℝ) Γ₂ X₂ ℝ}
    {π₂ : Profile S₂ ℝ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ}
    (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hm : W₂.toEventGameForm.ParMatched μ κ)
    (he₁ : W₁.toEventGameForm.EventTimes t₁ τ₁) (he₂ : W₂.toEventGameForm.EventTimes t₂ τ₂)
    (h₁ : coverageDomain W₁ H₁ π₁) (h₂ : coverageDomain W₂ H₂ π₂) :
    coverageDomain (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂)
      (Profile.par S₁ S₂ κ π₁ π₂) := by
  obtain ⟨hW₁, hπ₁, hl₁, hr₁, hc₁⟩ := h₁
  obtain ⟨hW₂, hπ₂, hl₂, hr₂, hc₂⟩ := h₂
  refine ⟨WorldModel.par_wf hμ hm he₁ he₂ hW₁ hW₂, Profile.par_isPolicy hπ₁ hπ₂, fun h => ?_,
    fun h g hg => ?_, fun x h hh => ?_⟩
  · obtain ⟨gl₁, hn₁, hgl₁⟩ := hl₁ h
    obtain ⟨gl₂, hn₂, hgl₂⟩ := hl₂ (μ h)
    exact ⟨gl₁.product gl₂, hn₁.product hn₂, fun g =>
      (and_congr (hgl₁ g.1) (hgl₂ g.2)).trans List.pair_mem_product.symm⟩
  · obtain ⟨⟨u₁, e₁⟩, a₁⟩ := hr₁ h g.1 hg.1
    obtain ⟨⟨u₂, e₂⟩, a₂⟩ := hr₂ (μ h) g.2 hg.2
    refine ⟨⟨fun x => u₁ x.1 && u₂ x.2.1, ?_⟩, ?_⟩
    · show (Meaning.par ((H₁.goals h).meaning g.1) ((H₂.goals (μ h)).meaning g.2)) = _
      rw [e₁, e₂]
      rfl
    · show ((H₁.goals h).aims g.1).zip ((H₂.goals (μ h)).aims g.2) = [g]
      rw [a₁, a₂]
      rfl
  · obtain ⟨hh₁, hh₂⟩ := List.mem_filter.1 hh
    obtain ⟨g₁, u₁, c₁, e₁, m₁⟩ := hc₁ x.1 h hh₁
    obtain ⟨g₂, u₂, c₂, e₂, m₂⟩ := hc₂ x.2.1 (μ h) (of_decide_eq_true hh₂)
    refine ⟨(g₁, g₂), fun x => u₁ x.1 && u₂ x.2.1, ⟨c₁, c₂⟩, ?_, by simp [m₁, m₂]⟩
    show (Meaning.par ((H₁.goals h).meaning g₁) ((H₂.goals (μ h)).meaning g₂)) = _
    rw [e₁, e₂]
    rfl

end SafeAgents

import SafeAgents.Power.Axioms.SMFirstTEv
import SafeAgents.Power.Axioms.SMEvChainPlay
import SafeAgents.Power.Axioms.SMParJunk
import Trial.Power.SMLevels

/-!
# Trial: A claim on which sequences of present power a model with durations can realise is false

Step Y9 of `notes/phase-a-g-semimarkov.md`, Section 6. The claims `SMFirstTheoremTEvSC` and
`SMFirstTheoremTEv` of `Trial/Power/SMLevels.lean` follow from one statement about the domain,
`SMEvRealisationClaim`: under the hypotheses of `SMFirstTheoremPOne`, every list of a play
(`EvValid`) is realised with one counted human, together with its shifts by the values `c₀ ld j`
of static components (`SMEvRealisation`, `SafeAgents/Power/Axioms/SMFirstTEv.lean`). The proofs
(`smFirstTheoremTEv_of_realisation`, `smFirstTheoremTEvSC_of_realisation`) use no form of the
level P: (P3a), (P4a), (P5-SC), (T7-w) and (T8-SC) are not used, and (P1a), (P2a), (P8-S) enter
only through the claim.

The claim is false (`not_smEvRealisationClaim`, under Q1 and Q3 alone); its repair
`SMEvRealisationFresh` (`SafeAgents/Power/Axioms/SMFirstTEvFresh.lean`), with the race products
read at their fresh pairs of start states, is proved (`SMEvChain.smEvRealisationFresh`,
`SafeAgents/Power/Axioms/SMEvChainReal.lean`), and the two claims of the level T per event are
proved from it in `SafeAgents/Power/Axioms/SMFirstTEvClaim.lean`.
-/

namespace SafeAgents

/-- **The realisation per event on the SemiMarkov domain** (step Y9). **Status**: [false]
(`not_smEvRealisationClaim`): the last clause asks the race product `σ₁.par σ₂ μ κ` to be
admissible, with weak coverage at every state of `parStart`, the phases `pend₁` and `pend₂`
included. With `σ₂` static, a state `(x₁, x₂, pend₁ p)` with a draw `p` that `x₁` does not charge
has no move, so weak coverage there asks `x₁` to lie in a target of the counted human. For the
objects of `not_smEvRealisationClaim` no target holds at a start state of negative aggregate, so
such a state charges every draw, also a draw whose event time lies before its own time, which an
admissible model excludes. The repair `SMEvRealisationFresh`
(`SafeAgents/Power/Axioms/SMFirstTEvFresh.lean`) reads the race product at its fresh pairs of
start states; it is proved from the same hypotheses (`SMEvChain.smEvRealisationFresh`,
`SafeAgents/Power/Axioms/SMEvChainReal.lean`) with chains of events of prescribed durations and
values, and gives the same forms per event (`smTEv_forms_of_realisationFresh`).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C`, individual power object `I` and
aggregate `P` over ℝ, the hypotheses are those of `SMFirstTheoremPOne`.

The result is that proposition: under them, `SMEvRealisation P`. -/
def SMEvRealisationClaim : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I → AxiomI7SSM I →
    AxiomP1aSM I P → AxiomP2aSM I P → AxiomP8SSM P →
    SMEvRealisation P

/-- **The first theorem of the level T per event, from the realisation**: `SMEvRealisationClaim`
gives `SMFirstTheoremTEv` (`smTEv_forms_of_realisation`).

* `hR`: the claim `SMEvRealisationClaim`

The result is the claim `SMFirstTheoremTEv`. -/
theorem smFirstTheoremTEv_of_realisation (hR : SMEvRealisationClaim) : SMFirstTheoremTEv :=
  fun hQ1 hQL hAO C I P _ h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 _ _ _ hT1 hT0 hTM hT2
    hT3 hT5 hT6 _ hT8 =>
  smTEv_forms_of_realisation hQ1 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT8
    (hR hQ1 hQL hAO C I P h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8)

/-- **The first theorem of the level T per event with (T8-SC), from the realisation**:
`SMEvRealisationClaim` gives `SMFirstTheoremTEvSC`; (T8-SC) is not used.

* `hR`: the claim `SMEvRealisationClaim`

The result is the claim `SMFirstTheoremTEvSC`. -/
theorem smFirstTheoremTEvSC_of_realisation (hR : SMEvRealisationClaim) : SMFirstTheoremTEvSC :=
  fun hQ1 hQL hAO C I P T h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8 hP3 hP4 hP5 hT1 hT0 hTM
    hT2 hT3 hT5 hT6 hT7 hT8 _ =>
  smFirstTheoremTEv_of_realisation hR hQ1 hQL hAO C I P T h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1
    hP2 hP8 hP3 hP4 hP5 hT1 hT0 hTM hT2 hT3 hT5 hT6 hT7 hT8

/-- **`SMEvRealisationClaim` is false** (ruling 112) [proved]: under Q1 for sequences and for
lotteries and Q3, the objects `levelCEndGAC 1`, `smLdSumIP (levelCEndGAC 1) 1` and
`smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1` meet the hypotheses, and the list
`[(−1, 1), (−1, 1), (−1, 1)]` with `j = 1` is not realised. Along the play of the first
component the start states `s₀, s₁, s₂` have the aggregate `−1`, so no goal of the counted human
holds at `s₂` (`SemiMarkovSit.ppv_nonneg_of_target`); weak coverage of the race product at the
states `(s₂, x₂, pend₁ p)` then makes `s₂` charge every draw `p`
(`TimedSit.charges_of_parAdm`), the draw that ends the event at `s₁` among them, whose event time
is the time of `s₁`; but no draw has an event time before the time of its source, and `s₂` comes
one unit after `s₁`.

* `hQ1`, `hQL`, `hAO`: Q1 for sequences and for lotteries, Q3

The result is `¬ SMEvRealisationClaim`. -/
theorem not_smEvRealisationClaim (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter) : ¬ SMEvRealisationClaim := by
  intro hR
  obtain ⟨i1, i2, i3, i4, -⟩ := smLdSumIP_axiomsI (ω := 1) (lam := 1) zero_le_one one_pos
  obtain ⟨p1, p2, -, -⟩ :=
    smWLogSumPP_axiomsP (I := smLdSumIP (levelCEndGAC 1) 1) (κ := 1) (ξ := 1) one_pos one_pos
  obtain ⟨c₀, -, hc⟩ := hR hQ1 hQL hAO (levelCEndGAC 1) (smLdSumIP (levelCEndGAC 1) 1)
    (smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1) (levelCEndGAC_axiomC1cSM 1)
    (levelCEndGAC_axiomC2aSM zero_le_one) (levelCEndGAC_axiomC3tSM one_pos)
    (levelCEndGAC_axiomC4tSMEnd zero_le_one) (levelCEndGAC_axiomC5aSMEnd zero_le_one) i1 i2 i3
    i4 (smLdSumIP_axiomI7S zero_le_one) p1 p2
    (smWLogSumPP_axiomP8S (smLdSumIP_axiomI7S zero_le_one))
  have hps : EvValid [((-1 : ℝ), (1 : ℝ)), (-1, 1), (-1, 1)] :=
    evValid_cons zero_le_one (evValid_cons zero_le_one (evValid_single _))
  obtain ⟨σ₁, σ₂, μ, κ, h, x₁, x₂, hist, hSP, hU₁, -, hh, -, -, hR₁, -, hR₃⟩ :=
    hc _ 1 hps le_rfl
  obtain ⟨hA₁, -, -, hplay, hpairs⟩ := hR₁
  have hh' : h ∈ σ₁.humans := by rw [hh]; exact List.mem_singleton_self _
  set l := parHist₁ hist with hl
  have hsub : ∀ m ∈ l.filter (fun m => σ₁.W.wp m.e m.y),
      m ∈ l ∧ σ₁.W.wp m.e m.y = true := fun m hm => by simpa using List.mem_filter.1 hm
  simp only [EventGameForm.startSeq] at hpairs
  rcases hf : l.filter (fun m => σ₁.W.wp m.e m.y) with _ | ⟨m₁, _ | ⟨m₂, _ | ⟨m₃, rest⟩⟩⟩
  · rw [hf] at hpairs
    simp [eventPairs] at hpairs
  · rw [hf] at hpairs
    simp [eventPairs] at hpairs
  · rw [hf] at hpairs
    simp only [List.map_cons, List.map_nil, eventPairs] at hpairs
    obtain ⟨-, h₂⟩ := List.cons.inj hpairs
    obtain ⟨h₃, h₄⟩ := List.cons.inj h₂
    obtain ⟨h₅, -⟩ := List.cons.inj h₄
    obtain ⟨-, hd₂⟩ := Prod.mk.inj h₃
    obtain ⟨hv₂, -⟩ := Prod.mk.inj h₅
    obtain ⟨hm₁, hw₁⟩ := hsub m₁ (by rw [hf]; exact List.mem_cons_self ..)
    have hmove₁ := SMEvChain.isMove_of_mem x₁ l hplay.2.1 m₁ hm₁
    have hland := hA₁.2.events.land_time m₁ hmove₁ hw₁
    have hs₂ : σ₁.start m₂.dst = true :=
      SMEvChain.start_of_mem_startSeq hA₁.1.1.starts hplay.2.1 hplay.1
        (by simp only [EventGameForm.startSeq, hf]; simp)
    have hu : ∀ g, (σ₁.H.goals h).carrier g → σ₁.target h g m₂.dst = false := by
      intro g hg
      by_contra ht
      have := SemiMarkovSit.ppv_nonneg_of_target (ω := 1) (lam := 1) (κ := 1) (ξ := 1)
        zero_le_one zero_le_one zero_le_one zero_le_one hA₁.1 hU₁ hh hs₂ hg
        (by simpa using ht)
      linarith
    have hch := TimedSit.charges_of_parAdm σ₁ σ₂ μ κ hR₃.1 hSP.2.2.2.1 hh' x₂ hu (m₁.e, m₁.y)
    have hpast := hA₁.2.events.not_past m₂.dst _ hch
    simp only at hpast
    linarith
  · have := congrArg List.length hpairs
    rw [length_eventPairs, hf] at this
    simp at this

end SafeAgents

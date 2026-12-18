import SafeAgents.Power.Axioms.SMExistsLEv
import SafeAgents.Power.Axioms.SMSuffP4Plain

/-!
# The hypotheses of the six first theorems of the level L per event are met together

One family of objects meets every hypothesis on the objects of `SMFirstTheoremLEv` and of its
five variants (`SafeAgents/Power/Axioms/SMFirstLEvClaim.lean`), so none of the six claims is
vacuous:

* `C = levelCEndGAC 1`, `I = smLdSumIP C 1`, `P = smWLogSumPP I 1 1` (`exists_axiomsPSum`);
* `T = smEvTP P 1 (1/2) 1`, the third form of Proposition 5 per event with the durations read
  from the holds (`SafeAgents/Power/Axioms/SMExistsTEv.lean`), with (T8-S) and (T8-SC)
  (`SafeAgents/Power/Axioms/SMExistsTPar.lean`);
* `L = smEvLP T 1 1`, the third form of Proposition 6 per event
  (`SafeAgents/Power/Axioms/SMExistsLEv.lean`).

`exists_axiomsLEvAll` gives all of the hypotheses at once, (T8-SC), (L-RA) and (L-T4)
included; the six theorems below take the hypotheses of each claim in its order. The object `L`
has the third form (`smEvLP_thirdForm`), as the conclusions of the claims require.
-/

namespace SafeAgents

/-- **All the hypotheses on the objects of the six claims are met together**: by
`levelCEndGAC 1`, `smLdSumIP (levelCEndGAC 1) 1`, `smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1`,
`smEvTP P 1 (1/2) 1` and `smEvLP T 1 1`.

It has no parameters; the result is the existence of `C`, `I`, `P`, `T` and `L` that meet the
level C, (I1a) to (I4b), (I7-S), (P1a), (P2a), (P8-S), (P3a), (P4a), (P5-SC), (T1-w), (T0-w),
(T-merge), (T2-w), (T3-w), (T5-w) to (T7-w), (T8-S), (T8-SC) and (T4a) per event, and (L1a),
(L2a), (L3c), (L4a), (L4-SC), (L5-S), (L-RA) and (L-T4) per event, and the third form of
Proposition 6 per event. -/
theorem exists_axiomsLEvAll : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ)
    (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP3aSM I P ∧ AxiomP4aSM I P ∧
    AxiomP5SCSM P ∧
    AxiomT1wEv P T ∧ AxiomT0wEv P T ∧ AxiomTMergeEv P T ∧ AxiomT2wEv P T ∧ AxiomT3wEv P T ∧
    AxiomT5wEv P T ∧ AxiomT6wEv P T ∧ AxiomT7wEv P T ∧ AxiomT8SEv T ∧ AxiomT8SCEv T ∧
    AxiomT4aEv P T ∧
    AxiomL1aEv T L ∧ AxiomL2aEv T L ∧ AxiomL3cEv T L ∧ AxiomL4aEv T L ∧ AxiomL4SCEv L ∧
    AxiomL5SEv L ∧ AxiomLRAEv T L ∧ AxiomLT4Ev T L ∧ SMLPThirdFormEv T L := by
  obtain ⟨i1, i2, i3, i4, -⟩ := smLdSumIP_axiomsI (ω := 1) (lam := 1) zero_le_one one_pos
  obtain ⟨p1, p2, p3, -⟩ :=
    smWLogSumPP_axiomsP (I := smLdSumIP (levelCEndGAC 1) 1) (κ := 1) (ξ := 1) one_pos one_pos
  obtain ⟨t1, t0, tm, t2, t3, t5, t6, t7, t4⟩ :=
    smEvTP_axioms (P := smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1) (lam := 1)
      (γ := 1 / 2) (η := 1) one_pos (by norm_num) (by norm_num) one_pos
  obtain ⟨l1, l2, l3, l4, lra, lt4⟩ :=
    smEvLP_axioms (T := smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1) 1 (1 / 2) 1)
      (lam := 1) (ρ := 1) one_pos one_pos
  exact ⟨levelCEndGAC 1, smLdSumIP (levelCEndGAC 1) 1,
    smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1,
    smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1) 1 (1 / 2) 1,
    smEvLP (smEvTP (smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1) 1 (1 / 2) 1) 1 1,
    levelCEndGAC_axiomC1cSM 1, levelCEndGAC_axiomC2aSM zero_le_one,
    levelCEndGAC_axiomC3tSM one_pos, levelCEndGAC_axiomC4tSMEnd zero_le_one,
    levelCEndGAC_axiomC5aSMEnd zero_le_one, i1, i2, i3, i4, smLdSumIP_axiomI7S zero_le_one, p1,
    p2, smWLogSumPP_axiomP8S (smLdSumIP_axiomI7S zero_le_one), p3,
    smWLogSumPP_axiomP4aSM one_pos, smWLogSumPP_axiomP5SC zero_le_one, t1, t0, tm, t2, t3, t5,
    t6, t7, smEvTP_axiomT8S zero_le_one (by norm_num) (by norm_num),
    smEvTP_axiomT8SC zero_le_one (by norm_num) (by norm_num), t4, l1, l2, l3, l4,
    smEvLP_axiomL4SC zero_le_one (by norm_num) (by norm_num),
    smEvLP_axiomL5S zero_le_one (by norm_num) (by norm_num), lra, lt4,
    smEvLP_thirdForm one_pos one_pos⟩

/-- **The hypotheses on the objects of `SMFirstTheoremLEv` are met together**
(`exists_axiomsLEvAll`).

It has no parameters; the result is the existence of `C`, `I`, `P`, `T` and `L` that meet the
hypotheses of `SMFirstTheoremLEv` after the named ones, in its order. -/
theorem exists_axiomsLEv : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ)
    (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP3aSM I P ∧ AxiomP4aSM I P ∧
    AxiomP5SCSM P ∧
    AxiomT1wEv P T ∧ AxiomT0wEv P T ∧ AxiomTMergeEv P T ∧ AxiomT2wEv P T ∧ AxiomT3wEv P T ∧
    AxiomT5wEv P T ∧ AxiomT6wEv P T ∧ AxiomT7wEv P T ∧ AxiomT8SEv T ∧ AxiomT4aEv P T ∧
    AxiomL1aEv T L ∧ AxiomL2aEv T L ∧ AxiomL3cEv T L ∧ AxiomL4aEv T L ∧ AxiomL4SCEv L ∧
    AxiomL5SEv L := by
  obtain ⟨C, I, P, T, L, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t0,
    tm, t2, t3, t5, t6, t7, t8, -, t4, l1, l2, l3, l4, l4s, l5, -, -, -⟩ := exists_axiomsLEvAll
  exact ⟨C, I, P, T, L, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t0,
    tm, t2, t3, t5, t6, t7, t8, t4, l1, l2, l3, l4, l4s, l5⟩

/-- **The hypotheses on the objects of `SMFirstTheoremLEvRA` are met together**
(`exists_axiomsLEvAll`).

It has no parameters; the result is the existence of `C`, `I`, `P`, `T` and `L` that meet the
hypotheses of `SMFirstTheoremLEvRA` after the named ones, in its order. -/
theorem exists_axiomsLEvRA : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ)
    (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP3aSM I P ∧ AxiomP4aSM I P ∧
    AxiomP5SCSM P ∧
    AxiomT1wEv P T ∧ AxiomT0wEv P T ∧ AxiomTMergeEv P T ∧ AxiomT2wEv P T ∧ AxiomT3wEv P T ∧
    AxiomT5wEv P T ∧ AxiomT6wEv P T ∧ AxiomT7wEv P T ∧ AxiomT8SEv T ∧ AxiomT4aEv P T ∧
    AxiomL1aEv T L ∧ AxiomL2aEv T L ∧ AxiomL3cEv T L ∧ AxiomL4aEv T L ∧ AxiomL4SCEv L ∧
    AxiomL5SEv L ∧ AxiomLRAEv T L := by
  obtain ⟨C, I, P, T, L, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t0,
    tm, t2, t3, t5, t6, t7, t8, -, t4, l1, l2, l3, l4, l4s, l5, lra, -, -⟩ := exists_axiomsLEvAll
  exact ⟨C, I, P, T, L, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t0,
    tm, t2, t3, t5, t6, t7, t8, t4, l1, l2, l3, l4, l4s, l5, lra⟩

/-- **The hypotheses on the objects of `SMFirstTheoremLEvT4` are met together**
(`exists_axiomsLEvAll`).

It has no parameters; the result is the existence of `C`, `I`, `P`, `T` and `L` that meet the
hypotheses of `SMFirstTheoremLEvT4` after the named ones, in its order. -/
theorem exists_axiomsLEvT4 : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ)
    (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP3aSM I P ∧ AxiomP4aSM I P ∧
    AxiomP5SCSM P ∧
    AxiomT1wEv P T ∧ AxiomT0wEv P T ∧ AxiomTMergeEv P T ∧ AxiomT2wEv P T ∧ AxiomT3wEv P T ∧
    AxiomT5wEv P T ∧ AxiomT6wEv P T ∧ AxiomT7wEv P T ∧ AxiomT8SEv T ∧ AxiomT4aEv P T ∧
    AxiomL1aEv T L ∧ AxiomL2aEv T L ∧ AxiomL3cEv T L ∧ AxiomL4aEv T L ∧ AxiomL4SCEv L ∧
    AxiomL5SEv L ∧ AxiomLT4Ev T L := by
  obtain ⟨C, I, P, T, L, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t0,
    tm, t2, t3, t5, t6, t7, t8, -, t4, l1, l2, l3, l4, l4s, l5, -, lt4, -⟩ := exists_axiomsLEvAll
  exact ⟨C, I, P, T, L, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t0,
    tm, t2, t3, t5, t6, t7, t8, t4, l1, l2, l3, l4, l4s, l5, lt4⟩

/-- **The hypotheses on the objects of `SMFirstTheoremLEvSC` are met together**
(`exists_axiomsLEvAll`).

It has no parameters; the result is the existence of `C`, `I`, `P`, `T` and `L` that meet the
hypotheses of `SMFirstTheoremLEvSC` after the named ones, in its order. -/
theorem exists_axiomsLEvSC : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ)
    (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP3aSM I P ∧ AxiomP4aSM I P ∧
    AxiomP5SCSM P ∧
    AxiomT1wEv P T ∧ AxiomT0wEv P T ∧ AxiomTMergeEv P T ∧ AxiomT2wEv P T ∧ AxiomT3wEv P T ∧
    AxiomT5wEv P T ∧ AxiomT6wEv P T ∧ AxiomT7wEv P T ∧ AxiomT8SEv T ∧ AxiomT8SCEv T ∧
    AxiomT4aEv P T ∧
    AxiomL1aEv T L ∧ AxiomL2aEv T L ∧ AxiomL3cEv T L ∧ AxiomL4aEv T L ∧ AxiomL4SCEv L ∧
    AxiomL5SEv L := by
  obtain ⟨C, I, P, T, L, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t0,
    tm, t2, t3, t5, t6, t7, t8, t8c, t4, l1, l2, l3, l4, l4s, l5, -, -, -⟩ := exists_axiomsLEvAll
  exact ⟨C, I, P, T, L, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t0,
    tm, t2, t3, t5, t6, t7, t8, t8c, t4, l1, l2, l3, l4, l4s, l5⟩

/-- **The hypotheses on the objects of `SMFirstTheoremLEvSCRA` are met together**
(`exists_axiomsLEvAll`).

It has no parameters; the result is the existence of `C`, `I`, `P`, `T` and `L` that meet the
hypotheses of `SMFirstTheoremLEvSCRA` after the named ones, in its order. -/
theorem exists_axiomsLEvSCRA : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ)
    (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP3aSM I P ∧ AxiomP4aSM I P ∧
    AxiomP5SCSM P ∧
    AxiomT1wEv P T ∧ AxiomT0wEv P T ∧ AxiomTMergeEv P T ∧ AxiomT2wEv P T ∧ AxiomT3wEv P T ∧
    AxiomT5wEv P T ∧ AxiomT6wEv P T ∧ AxiomT7wEv P T ∧ AxiomT8SEv T ∧ AxiomT8SCEv T ∧
    AxiomT4aEv P T ∧
    AxiomL1aEv T L ∧ AxiomL2aEv T L ∧ AxiomL3cEv T L ∧ AxiomL4aEv T L ∧ AxiomL4SCEv L ∧
    AxiomL5SEv L ∧ AxiomLRAEv T L := by
  obtain ⟨C, I, P, T, L, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t0,
    tm, t2, t3, t5, t6, t7, t8, t8c, t4, l1, l2, l3, l4, l4s, l5, lra, -, -⟩ :=
    exists_axiomsLEvAll
  exact ⟨C, I, P, T, L, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t0,
    tm, t2, t3, t5, t6, t7, t8, t8c, t4, l1, l2, l3, l4, l4s, l5, lra⟩

/-- **The hypotheses on the objects of `SMFirstTheoremLEvSCT4` are met together**
(`exists_axiomsLEvAll`).

It has no parameters; the result is the existence of `C`, `I`, `P`, `T` and `L` that meet the
hypotheses of `SMFirstTheoremLEvSCT4` after the named ones, in its order. -/
theorem exists_axiomsLEvSCT4 : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ)
    (T : TPObject ℝ) (L : LPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP3aSM I P ∧ AxiomP4aSM I P ∧
    AxiomP5SCSM P ∧
    AxiomT1wEv P T ∧ AxiomT0wEv P T ∧ AxiomTMergeEv P T ∧ AxiomT2wEv P T ∧ AxiomT3wEv P T ∧
    AxiomT5wEv P T ∧ AxiomT6wEv P T ∧ AxiomT7wEv P T ∧ AxiomT8SEv T ∧ AxiomT8SCEv T ∧
    AxiomT4aEv P T ∧
    AxiomL1aEv T L ∧ AxiomL2aEv T L ∧ AxiomL3cEv T L ∧ AxiomL4aEv T L ∧ AxiomL4SCEv L ∧
    AxiomL5SEv L ∧ AxiomLT4Ev T L := by
  obtain ⟨C, I, P, T, L, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t0,
    tm, t2, t3, t5, t6, t7, t8, t8c, t4, l1, l2, l3, l4, l4s, l5, -, lt4, -⟩ :=
    exists_axiomsLEvAll
  exact ⟨C, I, P, T, L, c1, c2, c3, c4, c5, i1, i2, i3, i4, i7, p1, p2, p8, p3, p4, p5, t1, t0,
    tm, t2, t3, t5, t6, t7, t8, t8c, t4, l1, l2, l3, l4, l4s, l5, lt4⟩

end SafeAgents

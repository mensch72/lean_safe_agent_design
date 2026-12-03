import Responsibility.Results.NoPContIZP
import Responsibility.Results.PastWeightedCont
import Responsibility.Results.Interior
import Responsibility.Results.SweepLoc

/-!
# Round 4 (agent C): (LocPos), (PCont⁺), (PContReach) for the interiors 6^o, 6^l

* (LocPos), (PCont⁺) pass to the label interior (`RF.labelInterior_LocPos`,
  `RF.labelInterior_PContPos`): the label sets range over the same finite family for a tree and
  its subtree (they are sets of labels of the signature), and a finite minimum of functions
  continuous at a point is continuous there.  Variant 6 has both (`odrsuw_LocPos`,
  `odrsuw_PContPos`).
* (PContReach) fails for both interiors on the zero-reach tree of `odrsuw_not_PContReach`: every
  supergroup (every fictitious group) of `{i}` there is either `{i}` or the pair, and the pair
  too is charged `1` at `u2` for `p > 0` (the member `U1` of the information set is reachable and
  the pair cannot avoid its risk there), while at `p = 0` the interior gives `0`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Sig} {O : Type}

/-! ### Finite minima -/

theorem Finset.inf'_abs_sub_lt {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → K) {δ : K}
    (h : ∀ i ∈ s, |f i - g i| < δ) : |s.inf' hs f - s.inf' hs g| < δ := by
  obtain ⟨i, hi, hgi⟩ := Finset.exists_mem_eq_inf' hs g
  obtain ⟨j, hj, hfj⟩ := Finset.exists_mem_eq_inf' hs f
  have h1 : s.inf' hs f ≤ f i := Finset.inf'_le f hi
  have h2 : s.inf' hs g ≤ g j := Finset.inf'_le g hj
  have hi' := abs_lt.1 (h i hi)
  have hj' := abs_lt.1 (h j hj)
  rw [abs_lt]
  constructor <;> linarith

namespace RF

variable (R : RF ℚ)

theorem labelInterior_LocPos (hR : R.LocPos) : R.labelInterior.LocPos := by
  intro I O _ S ag T hT hpos ε _ G p y hy hyG hc1
  exact R.labelInterior_Rf_eq_of ag G ε ε (T := T) (T' := p.subtree) (p := p) (p' := .here)
    fun M hM => hR S (agFict ag M) T hT hpos ε {none} p y hy
      ((agFict_mem_iff ag M y).2 (hM (mem_labelsOf.2 hyG))) hc1

theorem labelInterior_PContPos (hR : R.PContPos) : R.labelInterior.PContPos := by
  intro I O _ S ag T hT hpos ε _ G p δ hδ
  classical
  set F := S.ys.toFinset.powerset with hF
  have hne : F.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  have hη : ∀ N ∈ F, ∃ η : ℚ, 0 < η ∧ ∀ (T' : GTree S O ℚ) (h : T.SameShape T'), T'.WF → T'.PosProb →
      h.dist < η →
      |R.Rb S (agFict ag (labelsOf ag G ∪ N)) T' ε {none} (h.transport p) -
          R.Rb S (agFict ag (labelsOf ag G ∪ N)) T ε {none} p| < δ ∧
        |R.Rf S (agFict ag (labelsOf ag G ∪ N)) T' ε {none} (h.transport p) -
          R.Rf S (agFict ag (labelsOf ag G ∪ N)) T ε {none} p| < δ :=
    fun N _ => hR S (agFict ag (labelsOf ag G ∪ N)) T hT hpos ε {none} p δ hδ
  choose! ηf hηf using hη
  refine ⟨F.inf' hne ηf, (Finset.lt_inf'_iff hne).2 fun N hN => (hηf N hN).1, ?_⟩
  intro T' h hT' hpos' hd
  have hd' : ∀ N ∈ F, h.dist < ηf N := fun N hN => hd.trans_le (Finset.inf'_le ηf hN)
  refine ⟨?_, ?_⟩
  · exact Finset.inf'_abs_sub_lt F hne _ _ fun N hN => ((hηf N hN).2 T' h hT' hpos' (hd' N hN)).1
  · exact Finset.inf'_abs_sub_lt F hne _ _ fun N hN => ((hηf N hN).2 T' h hT' hpos' (hd' N hN)).2

end RF

/-- **6^l has (LocPos)** -/
theorem odrsuw_l_LocPos : (odrsuw_l (K := ℚ)).LocPos := RF.labelInterior_LocPos _ odrsuw_LocPos
/-- **6^l has (PCont⁺)** -/
theorem odrsuw_l_PContPos : (odrsuw_l (K := ℚ)).PContPos := RF.labelInterior_PContPos _ odrsuw_PContPos

/-! ### (PContReach) on the zero-reach tree -/

namespace Examples.ZeroReach

open Examples

/-- the risk term of action `1` at `U1` for the pair -/
theorem term_U1_pair :
    (pmin fun σ : Profile Sg => like ag {0, 1} MinProb.ε (Function.update σ (some 0) 1)
        Sg.defaultProfile (U1 : GTree Sg (Fin 6) ℚ) (Res.default (U1 : GTree Sg (Fin 6) ℚ))) -
      (pmin fun σ : Profile Sg => like ag {0, 1} MinProb.ε σ Sg.defaultProfile (U1 : GTree Sg (Fin 6) ℚ) (Res.default (U1 : GTree Sg (Fin 6) ℚ))) =
      1 := by
  decide +kernel

/-- the pair is charged `1` at `u2` for every `p > 0` -/
theorem one_le_Rf_odrsuw_pair (p : ℚ) (hp : 0 < p) :
    1 ≤ (odrsuw (ownerInfos ℚ)).Rf Sg ag (T p) MinProb.ε {0, 1} (vu2 p) := by
  show 1 ≤ Rf_odrsuw ownerInfo ag {0, 1} MinProb.ε (T p) (vu2 p)
  have hl : (vu2 p).subtree.label? = some (some 0) := rfl
  rw [Rf_odrsuw_eq_lmax ownerInfo ag {0, 1} MinProb.ε (vu2 p) hl]
  refine le_trans ?_ (le_lmax (rho_odrsuw_Dec ownerInfo ag {0, 1} MinProb.ε (vu2 p) (some 0))
    (Ix.mem_elems _ (1 : Fin 2)))
  refine le_trans ?_ (le_pmax_rmax
    (fun τ r => riskZ_odrsuw_Dec ownerInfo ag {0, 1} MinProb.ε τ r (vu2 p) (some 0) 1)
    Sg.defaultProfile (Res.default (T p)))
  have hmem : (Path.cons (.chn none) .here : Path (T p)) ∈
      ((ownerInfo : InfoModel (Fin 2) Sg (Fin 6) ℚ).cls (T p) ag {0, 1} (vu2 p)).filter
      fun q => Path.reachable ag {0, 1} Sg.defaultProfile (Res.default (T p)) q := by
    refine List.mem_filter.2 ⟨(ownerInfo_mem_cls ag {0, 1} hl _).2 rfl, ?_⟩
    show (decide (0 < pv p none) && true) = true
    simp [pv, hp]
  refine le_trans (le_of_eq ?_) (le_lmax _ hmem)
  exact term_U1_pair.symm

theorem all_mem (y : Sg.Y) : ag y ∈ ({0, 1} : Finset (Fin 2)) := by
  rcases y with _ | y <;> simp [ag]

/-- every supergroup of `{i}` is `{i}` or the pair, as far as membership goes -/
theorem own_cases (H : Finset (Fin 2)) :
    (∀ y, ag y ∈ G ∪ H ↔ ag y ∈ G) ∨ (∀ y, ag y ∈ G ∪ H ↔ ag y ∈ ({0, 1} : Finset (Fin 2))) := by
  by_cases h1 : (1 : Fin 2) ∈ H
  · refine Or.inr fun y => iff_of_true ?_ (all_mem y)
    rcases y with _ | y
    · exact Finset.mem_union_right _ h1
    · exact Finset.mem_union_left _ (by simp [ag, G])
  · refine Or.inl fun y => ?_
    rcases y with _ | y
    · simp [ag, G, h1]
    · simp [ag, G]

theorem fict_cases (M : Finset Sg.Y) (hM : labelsOf ag G ⊆ M) :
    (∀ y, agFict ag M y ∈ ({none} : Finset (Option (Fin 2))) ↔ ag y ∈ G) ∨
      (∀ y, agFict ag M y ∈ ({none} : Finset (Option (Fin 2))) ↔ ag y ∈ ({0, 1} : Finset (Fin 2))) := by
  have hs : some 0 ∈ M := hM (mem_labelsOf.2 (by simp [ag, G]))
  by_cases hn : (none : Sg.Y) ∈ M
  · refine Or.inr fun y => iff_of_true ((agFict_mem_iff ag M y).2 ?_) (all_mem y)
    rcases y with _ | y
    · exact hn
    · rwa [Fin.fin_one_eq_zero y]
  · refine Or.inl fun y => ?_
    rw [agFict_mem_iff]
    rcases y with _ | y
    · simp [ag, G, hn]
    · rw [Fin.fin_one_eq_zero y]; simp [ag, G, hs]

end Examples.ZeroReach

open Examples Examples.ZeroReach in
/-- **6^o fails (PContReach)** -/
theorem odrsuw_o_not_PContReach : ¬ (odrsuw_o (K := ℚ)).PContReach := fun hR => by
  refine not_PContReach_of_values (odrsuw_o (K := ℚ)) hR 1 one_pos (fun p hp0 hp1 => ?_) ?_
  · refine (odrsuw (ownerInfos ℚ)).le_interior_Rf ag (T p) MinProb.ε fun H _ => ?_
    rcases own_cases H with h | h
    · rw [(odrsuw_ownOnly Sg ag ag (T p) MinProb.ε (G ∪ H) G h (vu2 p)).2]
      exact odrsuw_zeroReach_lower p hp0 hp1
    · rw [(odrsuw_ownOnly Sg ag ag (T p) MinProb.ε (G ∪ H) {0, 1} h (vu2 p)).2]
      exact one_le_Rf_odrsuw_pair p hp0
  · have := (odrsuw (ownerInfos ℚ)).interior_Rf_le ag (T (0 : ℚ)) MinProb.ε (G := G) (Finset.empty_subset _)
      (vu2 (0 : ℚ))
    rw [Finset.union_empty, odrsuw_zeroReach_zero] at this
    exact this

open Examples Examples.ZeroReach in
/-- **6^l fails (PContReach)** -/
theorem odrsuw_l_not_PContReach : ¬ (odrsuw_l (K := ℚ)).PContReach := fun hR => by
  refine not_PContReach_of_values (odrsuw_l (K := ℚ)) hR 1 one_pos (fun p hp0 hp1 => ?_) ?_
  · refine (odrsuw (ownerInfos ℚ)).le_labelInterior_Rf ag (T p) MinProb.ε fun M hM => ?_
    rcases fict_cases M hM with h | h
    · rw [(odrsuw_ownOnly Sg (agFict ag M) ag (T p) MinProb.ε {none} G h (vu2 p)).2]
      exact odrsuw_zeroReach_lower p hp0 hp1
    · rw [(odrsuw_ownOnly Sg (agFict ag M) ag (T p) MinProb.ε {none} {0, 1} h (vu2 p)).2]
      exact one_le_Rf_odrsuw_pair p hp0
  · have := (odrsuw (ownerInfos ℚ)).labelInterior_Rf_le ag (T (0 : ℚ)) MinProb.ε (G := G) subset_rfl (vu2 (0 : ℚ))
    rw [(odrsuw_ownOnly Sg (agFict ag (labelsOf ag G)) ag (T (0 : ℚ)) MinProb.ε {none} G
      (fun y => by rw [agFict_mem_iff, mem_labelsOf]) (vu2 (0 : ℚ))).2, odrsuw_zeroReach_zero] at this
    exact this

end Responsibility

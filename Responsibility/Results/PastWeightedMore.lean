import Responsibility.Results.PastWeightedSEQ
import Responsibility.Results.WeightedInv
import Responsibility.Results.WeightedAgree

/-!
# PLW and PLW.t: further axioms

* (CAM), (OPR), (MAR): the evaluated nodes have complete information, where the memberships are
  crisp and PLW is eodpsuw (`Rf_eodksuw_eq_Rf_eodpsuw_of_cls`); so these follow from eodpsuw's
  (`eodpsuw_CAM`, `eodpsuw_t_CAM`, `eodpsuw_OPR`, `eodpsuw_MAR`, `Results/WeightedInv.lean`).
* (ISTout), (ICPs), (INA), (INP), (BIL), (MBF), (Reindex) for PLW.t by the closure lemmas of
  `Results/WeightedInv.lean`; (Reindex) for PLW by `ReachSpecE`.
* `eodksuw_ne_eodpsuw_noChanceSplit`: crisp memberships are *not* implied by the absence of
  chance-split information sets (`GTree.noChanceSplit`, under which eodpsuw is odrsuw): the (AMF)
  example has none, and PLW gives `1/4` where eodpsuw gives `1`.
* `fuzzyMax_const`, `riskZ_eodksuw_Dec_eq_mul`: if all own pasts with a nonempty cell have the same
  shortfall `Δ` (as for an individual with perfect recall), the term is `m_v · Δ` with
  `m_v = max_h m(ζ, h)` (PAST_WEIGHTING.md §1, remark 3).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

section cls
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  {T : GTree S O K}

/-- a position alone in its class has crisp memberships -/
theorem crispAt_of_cls_single {p : Path T}
    (hc : ∀ q ∈ (ownerInfo : InfoModel I S O K).cls T ag G p, q = p) : CrispAt ownerInfo ag G p :=
  crispAt_of_single ownerInfo ag G p.prob
    (fun τ h r => cell_single_of_cls_single ownerInfo ag G p hc τ h r)
    fun τ h r q hq => by rw [hc q ((mem_cellE ownerInfo ag G).1 hq).1]

theorem Rf_eodksuw_eq_Rf_eodpsuw_of_cls {p : Path T}
    (hc : ∀ q ∈ (ownerInfo : InfoModel I S O K).cls T ag G p, q = p) :
    Rf_eodksuw ownerInfo ag G ε T p = Rf_eodpsuw ownerInfo ag G ε T p :=
  Rf_eodksuw_eq_of_crisp ownerInfo ag G ε (crispAt_of_cls_single ag G hc)

end cls

/-- at a position alone in its class, PLW.t is eodpsuw.t -/
theorem eodksuw_t_Rf_eq_eodpsuw_t_of_cls {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) {p : Path T}
    (hc : ∀ q ∈ (ownerInfo : InfoModel I S O K).cls T ag G p, q = p) :
    (eodksuw_t K).Rf S ag T ε G p = (eodpsuw_t K).Rf S ag T ε G p :=
  Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T G⟩ rfl fun M _ =>
    Rf_eodksuw_eq_Rf_eodpsuw_of_cls (agFict ag M) {none} ε (fun q hq => hc q hq)

/-- **PLW satisfies (CAM)** -/
theorem eodksuw_CAM : (eodksuw (ownerInfos K)).CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  have hqlab : q.subtree.label? = some none := by rw [hq]; rfl
  have hblab : (h.back CAM.bk q).subtree.label? = some y := by rw [hb]; rfl
  have e1 := Rf_eodksuw_eq_Rf_eodpsuw_of_cls (CAM.ag' ag y) G ε (CAM.cls_new (y := y) ag G h q hloc hqlab)
  have e2 := Rf_eodksuw_eq_Rf_eodpsuw_of_cls ag G ε (ownerInfo_cls_single ag G hblab hc1.le)
  have h6 := eodpsuw_CAM S ι ag y hT hT' h ε G q hlab hloc hy hc1
  change Rf_eodksuw ownerInfo (CAM.ag' ag y) G ε T' q ≤ Rf_eodksuw ownerInfo ag G ε T (h.back CAM.bk q)
  rw [e1, e2]
  exact h6

/-- **PLW.t satisfies (CAM)** -/
theorem eodksuw_t_CAM : (eodksuw_t K).CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  have hqlab : q.subtree.label? = some none := by rw [hq]; rfl
  have hblab : (h.back CAM.bk q).subtree.label? = some y := by rw [hb]; rfl
  rw [eodksuw_t_Rf_eq_eodpsuw_t_of_cls _ T' ε G (CAM.cls_new (y := y) ag G h q hloc hqlab),
    eodksuw_t_Rf_eq_eodpsuw_t_of_cls ag T ε G (ownerInfo_cls_single ag G hblab hc1.le)]
  exact eodpsuw_t_CAM S ι ag y hT hT' h ε G q hlab hloc hy hc1

open Examples in
theorem eodksuw_eq_eodpsuw_minProb (p q : K) :
    (eodksuw (ownerInfos K)).Rf MinProb.Sg MinProb.ag (MinProb.TK p q) MinProb.ε MinProb.G (MinProb.v1K p q) =
        (eodpsuw (ownerInfos K)).Rf MinProb.Sg MinProb.ag (MinProb.TK p q) MinProb.ε MinProb.G
          (MinProb.v1K p q) ∧
      (eodksuw (ownerInfos K)).Rb MinProb.Sg MinProb.ag (MinProb.TK p q) MinProb.ε MinProb.G (MinProb.v5K p q) =
        (eodpsuw (ownerInfos K)).Rb MinProb.Sg MinProb.ag (MinProb.TK p q) MinProb.ε MinProb.G
          (MinProb.v5K p q) := by
  have h1 : (MinProb.TK p q).countLabel (0 : MinProb.Sg.Y) = 1 := rfl
  refine ⟨?_, eodksuw_eq_eodpsuw_of_ci _ _ _ _ _ (fun y _ => by fin_cases y; exact h1.le) _⟩
  show Rf_eodksuw ownerInfo MinProb.ag MinProb.G MinProb.ε (MinProb.TK p q) (MinProb.v1K p q) =
    Rf_eodpsuw ownerInfo MinProb.ag MinProb.G MinProb.ε (MinProb.TK p q) (MinProb.v1K p q)
  exact Rf_eodksuw_eq_Rf_eodpsuw_of_cls MinProb.ag MinProb.G MinProb.ε
    (ownerInfo_cls_single MinProb.ag MinProb.G (p := MinProb.v1K p q) (y := (0 : MinProb.Sg.Y)) rfl h1.le)

open Examples in
/-- PLW satisfies (OPR) -/
theorem eodksuw_OPR : (eodksuw (ownerInfos K)).OPR := by
  intro p q p' q' hp hpq hq1 hc
  rw [(eodksuw_eq_eodpsuw_minProb p q).1, (eodksuw_eq_eodpsuw_minProb p q).2, (eodksuw_eq_eodpsuw_minProb p' q').1,
    (eodksuw_eq_eodpsuw_minProb p' q').2]
  exact eodpsuw_OPR p q p' q' hp hpq hq1 hc

open Examples in
/-- PLW satisfies (MAR) -/
theorem eodksuw_MAR : (eodksuw (ownerInfos K)).MAR := by
  intro p hp0 hp1
  have hci : ∀ y, Multiple.ag y ∈ Multiple.G → (Multiple.TK p).countLabel y ≤ 1 := by
    intro y _
    fin_cases y <;> simp [Multiple.TK, Multiple.TK, GTree.countLabel, positionsWithLabel, Ix.elems, List.finRange] <;>
      first | exact ⟨rfl, rfl⟩ | exact Nat.le_of_eq rfl
  rw [eodksuw_eq_eodpsuw_of_ci _ _ _ _ _ hci, eodksuw_eq_eodpsuw_of_ci _ _ _ _ _ hci]
  exact eodpsuw_MAR p hp0 hp1

theorem eodksuw_t_OPR : (eodksuw_t K).OPR := (RF.atomClosure_OPR_iff _ eodksuw_ownOnly (eodksuw_tame _)).2 eodksuw_OPR
theorem eodksuw_t_MAR : (eodksuw_t K).MAR := (RF.atomClosure_MAR_iff _ eodksuw_ownOnly (eodksuw_tame _)).2 eodksuw_MAR

theorem eodksuw_rfNotMem (IM : (InfoModels K)) : (eodksuw IM).RfNotMem :=
  fun _ ag _ ε _ G p h => Rf_eodksuw_eq_zero_of_not_mem (IM _ _) ag G ε p h

/-- PLW satisfies (Reindex) -/
theorem eodksuw_Reindex : (eodksuw (ownerInfos K)).Reindex := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  have hs := Ctx.simSpecIM Reindex.bk h hT (UniqM.false T) (UniqM.false T') (fun _ _ => trivial)
    (fun _ h => h) (Reindex.localSpec (K := K) ag G ε (Occ · T')).toLocalSpecIM
  exact ⟨fun _ => (Reindex.reachSpecE ag G ε).Rb_eodksuw_eq h hT (fun _ _ => trivial) hs
      (fun _ _ => trivial) q',
    fun hd => (Reindex.reachSpecE ag G ε).Rf_eodksuw_eq h hT (fun _ _ => trivial) hs
      (fun _ _ => trivial) q' hd⟩

theorem eodksuw_ISTout : (eodksuw (ownerInfos K)).ISTout := RF.IST_ISTout _ eodksuw_IST
theorem eodksuw_t_ISTout : (eodksuw_t K).ISTout := RF.atomClosure_ISTout _ eodksuw_ISTout
theorem eodksuw_t_ICPs : (eodksuw_t K).ICPs := RF.atomClosure_ICPs _ eodksuw_ICPs
theorem eodksuw_t_INA : (eodksuw_t K).INA := RF.atomClosure_INA _ eodksuw_INA
theorem eodksuw_t_INP : (eodksuw_t K).INP := RF.atomClosure_INP _ eodksuw_INP
theorem eodksuw_t_BIL : (eodksuw_t K).BIL := RF.atomClosure_BIL _ (eodksuw_BIL _)
theorem eodksuw_t_MBF : (eodksuw_t K).MBF :=
  RF.atomClosure_MBF _ (eodksuw_tame _) (eodksuw_rfNotMem _) (eodksuw_MBF _)
theorem eodksuw_t_Reindex : (eodksuw_t K).Reindex := RF.atomClosure_Reindex _ eodksuw_Reindex

/-! ### No chance split does not give crisp memberships -/

open Examples.PastW in
theorem amfT_noChanceSplit : (amfT (1/4 : ℚ)).noChanceSplit = true := by decide +kernel

open Examples.PastW in
/-- on a tree without chance-split information sets PLW can differ from eodpsuw -/
theorem eodksuw_ne_eodpsuw_noChanceSplit :
    (amfT (1/4 : ℚ)).noChanceSplit = true ∧
      (eodksuw (ownerInfos ℚ)).Rf Sg1 ag1 (amfT (1/4 : ℚ)) ε G1 (pq1 _) = 1/4 ∧
      (eodpsuw (ownerInfos ℚ)).Rf Sg1 ag1 (amfT (1/4 : ℚ)) ε G1 (pq1 _) = 1 :=
  ⟨amfT_noChanceSplit, amf_Rf_eodksuw_q1, amf_Rf_eodpsuw_q1⟩

/-! ### Constant shortfalls: `Δ̃ = m_v · Δ` -/

/-- the largest membership in a list of pairs (`0` for the empty list) -/
def fstMax (l : List (K × K)) : K := l.foldr (fun x m => max x.1 m) 0

theorem fzStep_const (l : List (ℚ × ℚ)) (d : ℚ) (hd0 : 0 ≤ d) (hm : ∀ x ∈ l, 0 ≤ x.1)
    (hd : ∀ x ∈ l, 0 < x.1 → x.2 = d) (t : ℝ) (ht : 0 < t) :
    fzStep l t = if t ≤ ((fstMax l : ℚ) : ℝ) then (d : ℝ) else 0 := by
  induction l with
  | nil =>
    simp only [fzStep_nil, fstMax, List.foldr_nil, Rat.cast_zero]
    rw [ite_eq_right (not_le.2 ht)]
  | cons x l ih =>
    rw [fzStep_cons, ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
      (fun y hy => hd y (List.mem_cons_of_mem _ hy))]
    have hd0' : (0 : ℝ) ≤ d := by exact_mod_cast hd0
    show max _ _ = if t ≤ ((max x.1 (fstMax l) : ℚ) : ℝ) then (d : ℝ) else 0
    rw [Rat.cast_max]
    rcases (hm x List.mem_cons_self).eq_or_lt with h0 | hpos
    · have : ¬ t ≤ (x.1 : ℝ) := by rw [← h0]; push_cast; exact not_le.2 ht
      rw [ite_eq_right this]
      by_cases h2 : t ≤ ((fstMax l : ℚ) : ℝ)
      · rw [ite_eq_left h2, ite_eq_left (le_max_of_le_right h2), max_eq_right hd0']
      · rw [ite_eq_right h2, ite_eq_right (by
          rw [le_max_iff]; exact fun h => h.elim this h2), max_self]
    · rw [hd x List.mem_cons_self hpos]
      by_cases h1 : t ≤ (x.1 : ℝ) <;> by_cases h2 : t ≤ ((fstMax l : ℚ) : ℝ)
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (le_max_of_le_left h1), max_self]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (le_max_of_le_left h1), max_eq_left hd0']
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (le_max_of_le_right h2), max_eq_right hd0']
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by
          rw [le_max_iff]; exact fun h => h.elim h1 h2), max_self]

theorem fstMax_mem (l : List (K × K)) (hm : ∀ x ∈ l, 0 ≤ x.1 ∧ x.1 ≤ 1) :
    0 ≤ fstMax l ∧ fstMax l ≤ 1 := by
  induction l with
  | nil => exact ⟨le_rfl, zero_le_one⟩
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih fun y hy => hm y (List.mem_cons_of_mem _ hy)
    exact ⟨le_max_of_le_right h1, max_le (hm x List.mem_cons_self).2 h2⟩

theorem le_fstMax_mem {l : List (K × K)} {x : K × K} (hx : x ∈ l) : x.1 ≤ fstMax l := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem fstMax_le_all {l : List (K × K)} {c : K} (h0 : 0 ≤ c) (h : ∀ x ∈ l, x.1 ≤ c) :
    fstMax l ≤ c := by
  induction l with
  | nil => exact h0
  | cons y l ih =>
    exact max_le (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem fstMax_nonneg (l : List (K × K)) : 0 ≤ fstMax l := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => exact ih.trans (le_max_right _ _)

theorem fstMax_congr_mem {l l' : List (K × K)} (h : ∀ x, x ∈ l ↔ x ∈ l') : fstMax l = fstMax l' :=
  le_antisymm (fstMax_le_all (fstMax_nonneg _) fun x hx => le_fstMax_mem ((h x).1 hx))
    (fstMax_le_all (fstMax_nonneg _) fun x hx => le_fstMax_mem ((h x).2 hx))

theorem sndMax_const {L : List (K × K)} {d : K} (hd0 : 0 ≤ d) (hne : L ≠ [])
    (h : ∀ x ∈ L, x.2 = d) : sndMax L = d := by
  refine le_antisymm (sndMax_le_all hd0 fun x hx => (h x hx).le) ?_
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil L hne
  exact (h x hx).symm.le.trans (le_sndMax_mem hx)

theorem max_foldr_max (a b : K) : ∀ r : List K, max a (r.foldr max b) = r.foldr max (max a b)
  | [] => rfl
  | c :: r => by
    show max a (max c (r.foldr max b)) = max c (r.foldr max (max a b))
    rw [← max_foldr_max a b r, max_left_comm]

/-- the layer-cake sum of a function that is constant `d` above the start: the length of the
covered interval times `d` -/
theorem fzLayer_const (F : K → K) (d : K) : ∀ (prev : K) (ms : List K), ms.Pairwise (· ≤ ·) →
    (∀ a ∈ ms, prev ≤ a) → (∀ a ∈ ms, prev < a → F a = d) →
    fzLayer F prev ms = (ms.foldr max prev - prev) * d
  | prev, [], _, _, _ => by simp [fzLayer]
  | prev, a :: r, hs, hp, hF => by
    rw [List.pairwise_cons] at hs
    have ha : prev ≤ a := hp a List.mem_cons_self
    have ih := fzLayer_const F d a r hs.2 hs.1
      (fun b hb hab => hF b (List.mem_cons_of_mem _ hb) (ha.trans_lt hab))
    show (a - prev) * F a + fzLayer F a r = (max a (r.foldr max prev) - prev) * d
    rw [ih, max_foldr_max, max_eq_left ha]
    rcases ha.lt_or_eq with h | h
    · rw [hF a List.mem_cons_self h]; ring
    · rw [h]; ring

/-- **constant values**: the fuzzy maximum is the largest membership times the value (over every
ordered field, by the layer-cake sum `fzLayer`) -/
theorem fuzzyMax_const (l : List (K × K)) (d : K) (hd0 : 0 ≤ d)
    (hm : ∀ x ∈ l, 0 ≤ x.1 ∧ x.1 ≤ 1) (hd : ∀ x ∈ l, 0 < x.1 → x.2 = d)
    (_hd' : ∀ x ∈ l, 0 ≤ x.2) : fuzzyMax l = fstMax l * d := by
  rw [fuzzyMax_eq_fzLayer (fun x hx => (hm x hx).1)]
  have hA : ∀ x, x ∈ l.insertionSort fstLe ↔ x ∈ l := fun x => List.mem_insertionSort fstLe
  rw [fzLayer_const _ d 0 _ ?_ ?_ ?_, sub_zero]
  · congr 1
    rw [List.foldr_map]
    exact fstMax_congr_mem hA
  · exact List.pairwise_map.2 (List.pairwise_insertionSort fstLe l)
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    exact (hm x ((hA x).1 hx)).1
  · intro a ha hpos
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    unfold fzThr
    refine sndMax_const hd0 (List.ne_nil_of_mem (List.mem_filter.2 ⟨(hA x).1 hx, by simp⟩)) ?_
    intro y hy
    obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
    exact hd y hy1 (lt_of_lt_of_le hpos (by simpa using hy2))

/-- **`Δ̃ = m_v · Δ`**: if all own pasts with a nonempty cell have the same shortfall, PLW's term
is eodpsuw's term times the largest membership -/
theorem riskZ_eodksuw_Dec_eq_mul {I : Type} [DecidableEq I] (IM : InfoModel I S O ℚ) (ag : OwnerMap S I)
    (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O ℚ} (τ : Profile S) (r : Res T)
    (p : Path T) (y : S.Y) (a : S.Act y)
    (hconst : ∀ h h' : Profile S, cellE IM ag G T τ h r p ≠ [] → cellE IM ag G T τ h' r p ≠ [] →
      shortW IM ag G ε T τ h r p y a = shortW IM ag G ε T τ h' r p y a) :
    riskZ_eodksuw_Dec IM ag G ε T τ r p y a =
      fstMax (S.allProfiles.map fun h => (membW IM ag G T τ h r p, shortW IM ag G ε T τ h r p y a)) *
        riskZ_eodpsuw_Dec IM ag G ε T τ r p y a := by
  by_cases hne : ∃ h₀, cellE IM ag G T τ h₀ r p ≠ []
  · obtain ⟨h₀, hh₀⟩ := hne
    have hΔ : riskZ_eodpsuw_Dec IM ag G ε T τ r p y a = shortW IM ag G ε T τ h₀ r p y a := by
      unfold riskZ_eodpsuw_Dec
      have hmem : h₀ ∈ pastsE IM ag G T τ r p := (mem_pastsE IM ag G).2 hh₀
      obtain ⟨h₁, hh₁, he⟩ := exists_lmax_eq (fun h => (pmin fun σ =>
        cellLike IM ag G ε T τ h r p (Function.update σ y a)) -
          (pmin fun σ => cellLike IM ag G ε T τ h r p σ)) (List.ne_nil_of_mem hmem)
      rw [he]
      exact hconst h₁ h₀ ((mem_pastsE IM ag G).1 hh₁) hh₀
    rw [hΔ]
    unfold riskZ_eodksuw_Dec
    refine fuzzyMax_const _ _ (shortW_nonneg IM ag G ε τ h₀ r p y a) (fun x hx => ?_) (fun x hx hpos => ?_)
      (fun x hx => ?_)
    · obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx
      exact ⟨membW_nonneg IM ag G τ h r p, membW_le_one IM ag G τ h r p⟩
    · obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx
      refine hconst h h₀ (fun e => ?_) hh₀
      simp [membW, cellMass, e] at hpos
    · obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx
      exact shortW_nonneg IM ag G ε τ h r p y a
  · push Not at hne
    have h0 : riskZ_eodksuw_Dec IM ag G ε T τ r p y a = 0 := riskZ_eodksuw_Dec_eq_zero IM ag G ε τ r p y a fun h => by
      unfold shortW
      rw [pmin_congr fun σ => cellLike_eq_zero_of_nil IM ag G ε (hne h) _,
        pmin_congr fun σ => cellLike_eq_zero_of_nil IM ag G ε (hne h) σ]
      simp
    have h1 : riskZ_eodpsuw_Dec IM ag G ε T τ r p y a = 0 := by
      unfold riskZ_eodpsuw_Dec
      have : pastsE IM ag G T τ r p = [] := List.eq_nil_iff_forall_not_mem.2 fun h hh =>
        (mem_pastsE IM ag G).1 hh (hne h)
      rw [this]
      rfl
    rw [h0, h1, mul_zero]

end Responsibility

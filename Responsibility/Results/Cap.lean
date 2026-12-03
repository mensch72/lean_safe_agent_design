import Responsibility.Results.PastWeightedMore
import Responsibility.Results.PLWfail
import Responsibility.Results.PastWeightedAMF
import Responsibility.Results.AtomInst_odrsuw_t

/-!
# The capped atom closures odrsuw.tv, eodpsuw.tv, PLW.tv

`R.cap = min(R, 1)` (`RF.cap`, `Results/JFR.lean`).  This file settles the axiom profiles of
`odrsuw_tv = min(odrsuw.t, 1)`, `eodpsuw_tv = min(eodpsuw.t, 1)` and `eodksuw_tv = min(PLW.t, 1)`.

**What the cap keeps.**  Every axiom that is an equality between two values, an inequality
between two values, a value `0` or a value `1` survives a monotone pointwise map `f` with
`f 0 = 0`, `f 1 = 1` (`RF.map_*`, here and in `Results/JFR.lean`).  Besides: (NRV) (the cap is
positive where its argument is), (PContJ), (PCont⁺), (PContReach) (the cap is 1-Lipschitz),
(CALb) (its prescribed value lies in `[0, 1]`, `RF.wlike_mem_Icc`), (JFR) (with (GSM) and (MFR)
the pair has at least `1`), (OPR) (with (Norm) every starting value of (OPR) is below `1`,
`RF.OPR_lt_one`) and (MAR) (with (CALb⁰) and (SEQ) the values are `1 − p < 1 = min(2 − p, 1)`).

**What the cap breaks.**  (SEQ): the cap keeps (CALb⁰), and (CALb⁰) with (SEQ) forces `2p` in
the repeated risk (`RF.CALb0_SEQ_twoStage`), i.e. `3/2` at `p = 3/4` (`RF.cap_not_SEQ`).
(GA): in Rock throwing each thrower has `1` and the pair is capped to `1`
(`RF.cap_not_GA_of_throw`).  A failure of the base transfers whenever the witness has a value
below `1` on the side that must not be exceeded (`RF.le_of_cap_le`, `RF.cap_AMF_inst`, …); so
the witnesses of (IZP), (ICT), (FCS), (PContJ), (PContReach), (AMF), (AMFn), (PAM) transfer, while
odrsuw.t's (PAMn) witness (`1 → 3/2`) and the (IZP′) witnesses of odrsuw.t, eodpsuw.t (`≤ 1`
against `≥ 5/4`) do not.  (IGC), (NSR), (OwnOnly), (GPA) fail by the impossibility theorems.

**odrsuw.t itself** gains here: (IST) for sure-thing chance/ambiguity nodes and outsiders
(`odrsuw_t_ISTout`, from `odrsuw_IST`), (IAT), (FIU), (NRV), (CAM), (AMFn), (AMFfn), (OPR), (MAR); it
fails (PContReach) (`odrsuw_t_not_PContReach`, the witness of `odrsuw_t_not_PContJ`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

variable (R : RF K) (f : K → K)

/-! ### Further pointwise-map lemmas -/

theorem map_IATchn (h : R.IATchn) : (R.map f).IATchn := R.map_InvariantUnder f h
theorem map_IAT (h : R.IAT) : (R.map f).IAT := ⟨R.map_IATchn f h.1, R.map_IATdec f h.2⟩
theorem map_Reindex (h : R.Reindex) : (R.map f).Reindex := R.map_InvariantUnder f h
theorem map_ICPs (h : R.ICPs) : (R.map f).ICPs := R.map_InvariantUnder f h
theorem map_INA (h : R.INA) : (R.map f).INA := R.map_InvariantUnder f h
theorem map_INP (h : R.INP) : (R.map f).INP := R.map_InvariantUnder f h
theorem map_IST (h : R.IST) : (R.map f).IST := R.map_InvariantUnder f h
theorem map_ISTout (h : R.ISTout) : (R.map f).ISTout := R.map_InvariantUnder f h
theorem map_ISTna (h : R.ISTna) : (R.map f).ISTna := R.map_InvariantUnder f h
theorem map_IZP (h : R.IZP) : (R.map f).IZP := R.map_InvariantUnder f h
theorem map_IZP' (h : R.IZP') : (R.map f).IZP' := R.map_InvariantUnder f h
theorem map_IZPn (h : R.IZPn) : (R.map f).IZPn := R.map_InvariantUnder f h
theorem map_IOA (h : R.IOA) : (R.map f).IOA := R.map_InvariantUnder f h

/-- (ISTout) implies (ISTna) -/
theorem ISTna_of_ISTout (h : R.ISTout) : R.ISTna := by
  intro I O _ S ag T T' hT hT' d ε _ G hc q
  exact h S ag hT hT' d ε G (fun l hl y hy => by rw [hc l hl] at hy; cases hy) q

theorem map_ICT (h : R.ICT) : (R.map f).ICT := by
  intro I O _ S ι κ ag T T' hT hT' d ε _ G hc ha q
  obtain ⟨h1, h2⟩ := h S ι κ ag hT hT' d ε G hc ha q
  exact ⟨fun ho => congrArg f (h1 ho), fun hd => congrArg f (h2 hd)⟩

theorem map_OwnOnly (h : R.OwnOnly) : (R.map f).OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' hG p
  obtain ⟨h1, h2⟩ := h S ag ag' T ε G G' hG p
  exact ⟨congrArg f h1, congrArg f h2⟩

theorem map_FCS (h : R.FCS) : (R.map f).FCS := by
  intro I O _ S ag T hT ε _ G p
  exact congrArg f (h S ag T hT ε G p)

theorem map_LocPos (h : R.LocPos) : (R.map f).LocPos := by
  intro I O _ S ag T hT hP ε _ G p y hy hG hc
  exact congrArg f (h S ag T hT hP ε G p y hy hG hc)

theorem map_AMFn (hf : Monotone f) (h : R.AMFn) : (R.map f).AMFn := by
  intro I O _ S ag T T' hT hT' d ε _ G hn q hq
  exact hf (h S ag hT hT' d ε G hn q hq)

theorem map_AMFf (hf : Monotone f) (h : R.AMFf) : (R.map f).AMFf := by
  intro I O _ S ag T T' hT hT' d ε _ G q y hy hl
  exact hf (h S ag hT hT' d ε G q y hy hl)

theorem map_AMFfn (hf : Monotone f) (h : R.AMFfn) : (R.map f).AMFfn := by
  intro I O _ S ag T T' hT hT' d ε _ G hn q y hy hl
  exact hf (h S ag hT hT' d ε G hn q y hy hl)

theorem map_PAMci (hf : Monotone f) (h : R.PAMci) : (R.map f).PAMci := by
  intro I O _ S ι ag y T T' hT hT' d ε _ G q h1 h2 h3 h4 h5 r hr
  exact hf (h S ι ag y hT hT' d ε G q h1 h2 h3 h4 h5 r hr)

theorem map_NSRrob (h0 : f 0 = 0) (h : R.NSRrob) : (R.map f).NSRrob := by
  intro I O _ S ag T hT ε _ G hc σ hs q hq hfq
  show f (R.Rb S ag T ε G q) = 0
  rw [h S ag T hT ε G hc σ hs q hq hfq, h0]

theorem map_NSRrob' (h0 : f 0 = 0) (h : R.NSRrob') : (R.map f).NSRrob' := by
  intro I O _ S ag T hT ε _ G hc σ hs q hq hfq
  show f (R.Rb S ag T ε G q) = 0
  rw [h S ag T hT ε G hc σ hs q hq hfq, h0]

theorem map_NSRmin (h0 : f 0 = 0) (h : R.NSRmin) : (R.map f).NSRmin := by
  intro I O _ S ag T hT ε _ G hc σ hs q hq hfq
  show f (R.Rb S ag T ε G q) = 0
  rw [h S ag T hT ε G hc σ hs q hq hfq, h0]

theorem map_NRV (hpos : ∀ x, 0 < x → 0 < f x) (h : R.NRV) : (R.map f).NRV := by
  intro I O _ S ag T hT ε _ hnu hc q hq
  obtain ⟨G, hG, h0⟩ := h S ag T hT ε hnu hc q hq
  exact ⟨G, hG, hpos _ h0⟩

section lipschitz
variable {f}
variable (hL : ∀ a b : K, |f a - f b| ≤ |a - b|)
include hL

theorem map_PContJ (h : R.PContJ) : (R.map f).PContJ := by
  intro I O _ S ag T hT ε _ G p δ hδ
  obtain ⟨η, hη, H⟩ := h S ag T hT ε G p δ hδ
  refine ⟨η, hη, fun T' h' hT' hd => ?_⟩
  obtain ⟨h1, h2⟩ := H T' h' hT' hd
  exact ⟨(hL _ _).trans_lt h1, (hL _ _).trans_lt h2⟩

theorem map_PContPos (h : R.PContPos) : (R.map f).PContPos := by
  intro I O _ S ag T hT hP ε _ G p δ hδ
  obtain ⟨η, hη, H⟩ := h S ag T hT hP ε G p δ hδ
  refine ⟨η, hη, fun T' h' hT' hP' hd => ?_⟩
  obtain ⟨h1, h2⟩ := H T' h' hT' hP' hd
  exact ⟨(hL _ _).trans_lt h1, (hL _ _).trans_lt h2⟩

theorem map_PContReach (h : R.PContReach) : (R.map f).PContReach := by
  intro I O _ S ag T hT ε _ G p hp δ hδ
  obtain ⟨η, hη, H⟩ := h S ag T hT ε G p hp δ hδ
  refine ⟨η, hη, fun T' h' hT' hd => ?_⟩
  obtain ⟨h1, h2⟩ := H T' h' hT' hd
  exact ⟨(hL _ _).trans_lt h1, (hL _ _).trans_lt h2⟩

end lipschitz

/-! ### Arithmetic of the cap -/

theorem cap_lip (a b : K) : |min a 1 - min b 1| ≤ |a - b| := by
  have := abs_min_sub_min_le_max a 1 b 1
  simpa using this

theorem cap_pos (x : K) (h : 0 < x) : 0 < min x 1 := lt_min h one_pos

theorem eq_zero_of_cap (x : K) (h : min x 1 = 0) : x = 0 := by
  rcases min_choice x 1 with e | e
  · rw [e] at h; exact h
  · rw [e] at h; norm_num at h

/-- a value capped below `1` -/
theorem cap_lt_cap {a b : K} (hab : a < b) (ha : a < 1) : min a 1 < min b 1 := by
  rw [min_eq_left ha.le]
  exact lt_min hab ha

/-- an inequality between capped values whose right side is below `1` holds uncapped -/
theorem le_of_cap_le {a b : K} (hb : b < 1) (h : min a 1 ≤ min b 1) : a ≤ b := by
  rw [min_eq_left hb.le] at h
  by_contra hc
  have := lt_min (not_le.1 hc) hb
  linarith

/-- an equality between capped values one of which is below `1` holds uncapped -/
theorem eq_of_cap_eq {a b : K} (hab : a < 1 ∨ b < 1) (h : min a 1 = min b 1) : a = b := by
  rcases hab with ha | hb
  · rw [min_eq_left ha.le] at h
    have hb : b < 1 := by
      by_contra hc; rw [min_eq_right (not_lt.1 hc)] at h; linarith
    rwa [min_eq_left hb.le] at h
  · rw [min_eq_left hb.le] at h
    have ha : a < 1 := by
      by_contra hc; rw [min_eq_right (not_lt.1 hc)] at h; linarith
    rwa [min_eq_left ha.le] at h

theorem cap_eq_of_eq {x v : K} (h : x = v) (hv : v ≤ 1) : min x 1 = v := by
  rw [h, min_eq_left hv]

/-! ### The cap: transfers -/

theorem cap_IATchn (h : R.IATchn) : R.cap.IATchn := R.map_IATchn _ h
theorem cap_IAT (h : R.IAT) : R.cap.IAT := R.map_IAT _ h
theorem cap_Reindex (h : R.Reindex) : R.cap.Reindex := R.map_Reindex _ h
theorem cap_ICPs (h : R.ICPs) : R.cap.ICPs := R.map_ICPs _ h
theorem cap_INA (h : R.INA) : R.cap.INA := R.map_INA _ h
theorem cap_INP (h : R.INP) : R.cap.INP := R.map_INP _ h
theorem cap_ISTout (h : R.ISTout) : R.cap.ISTout := R.map_ISTout _ h
theorem cap_ISTna (h : R.ISTout) : R.cap.ISTna := R.cap.ISTna_of_ISTout (R.cap_ISTout h)
theorem cap_ICT (h : R.ICT) : R.cap.ICT := R.map_ICT _ h
theorem cap_FIU (h : R.FIU) : R.cap.FIU := R.map_FIU _ h
theorem cap_BIL (h : R.BIL) : R.cap.BIL := R.map_BIL _ h
theorem cap_CAM (h : R.CAM) : R.cap.CAM := R.map_CAM _ cap_mono h
theorem cap_MBF (h : R.MBF) : R.cap.MBF := R.map_MBF _ cap_mono h
theorem cap_AMFn (h : R.AMFn) : R.cap.AMFn := R.map_AMFn _ cap_mono h
theorem cap_AMFfn (h : R.AMFfn) : R.cap.AMFfn := R.map_AMFfn _ cap_mono h
theorem cap_NSRrob (h : R.NSRrob) : R.cap.NSRrob := R.map_NSRrob _ cap_zero h
theorem cap_NSRrob' (h : R.NSRrob') : R.cap.NSRrob' := R.map_NSRrob' _ cap_zero h
theorem cap_NRV (h : R.NRV) : R.cap.NRV := R.map_NRV _ cap_pos h
theorem cap_PContJ (h : R.PContJ) : R.cap.PContJ := R.map_PContJ cap_lip h
theorem cap_PContPos (h : R.PContPos) : R.cap.PContPos := R.map_PContPos cap_lip h
theorem cap_PContReach (h : R.PContReach) : R.cap.PContReach := R.map_PContReach cap_lip h

/-! ### (NUR), (NSRmin) back from the cap (the cap is `0` only where its argument is) -/

theorem NUR_of_cap (h : R.cap.NUR) : R.NUR := fun S ag T hT ε _ G => by
  obtain ⟨σ, hσ⟩ := h S ag T hT ε G
  exact ⟨σ, fun q hq hf => eq_zero_of_cap _ (hσ q hq hf)⟩

theorem NSRmin_of_cap (h : R.cap.NSRmin) : R.NSRmin := by
  intro I O _ S ag T hT ε _ G hc σ hs q hq hfq
  exact eq_zero_of_cap _ (h S ag T hT ε G hc σ hs q hq hfq)

/-! ### (CALb): the prescribed value lies in `[0, 1]` -/

/-- the likelihood of the event in a world lies in `[0, 1]` -/
theorem wlike_mem_Icc {S : Sig} {O : Type} (ε : Event O) [DecidablePred ε] (w : Profile S) :
    ∀ (t : GTree S O K), t.WF → ∀ r : Res t, 0 ≤ wlike ε w t r ∧ wlike ε w t r ≤ 1
  | .outcome o, _, _ => by
      simp only [wlike]
      split_ifs <;> norm_num
  | .decision y child, ht, r => by
      simp only [wlike]
      exact wlike_mem_Icc ε w (child (w y)) (ht.decision _) _
  | .ambiguity _ child, ht, (i, r) => by
      simp only [wlike]
      exact wlike_mem_Icc ε w (child i) (ht.ambiguity i) _
  | .chance ι p child, ht, r => by
      obtain ⟨hp, hs, hc⟩ := ht.chance
      simp only [wlike]
      refine ⟨List.sum_nonneg fun x hx => ?_, ?_⟩
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact mul_nonneg (hp i) (wlike_mem_Icc ε w (child i) (hc i) _).1
      · rw [← hs]
        refine List.sum_le_sum fun i _ => ?_
        have := wlike_mem_Icc ε w (child i) (hc i) (r i)
        nlinarith [hp i]

theorem lmin_nonneg'' {α : Type} {f : α → K} {l : List α} (h : ∀ a ∈ l, 0 ≤ f a) :
    0 ≤ lmin f l := by
  cases l with
  | nil => exact le_rfl
  | cons a l => exact lmin_nonneg f (List.cons_ne_nil a l) h

theorem cap_CALb (h : R.CALb) : R.cap.CALb := by
  intro I O _ S ag y child ε _ G hwf hy hno a q hq
  show min (R.Rb S ag (.decision y child) ε G (.cons (.dec a) q)) 1 = _
  rw [h S ag y child ε G hwf hy hno a q hq]
  refine min_eq_left (pmax_le fun τ => rmax_le fun r => ?_)
  have h1 := (wlike_mem_Icc ε τ (child a) (hwf.decision a) (r a)).2
  have h2 : 0 ≤ lmin (fun b => wlike ε τ (child b) (r b)) (S.act y).elems :=
    lmin_nonneg'' fun b _ => (wlike_mem_Icc ε τ (child b) (hwf.decision b) (r b)).1
  linarith

theorem cap_CALb0 (h : R.CALb) : R.cap.CALb0 := R.cap.CALb_CALb0 (R.cap_CALb h)

/-! ### (JFR), (OPR), (MAR) -/

open Examples in
/-- with (GSM) and (MFR) the pair in Rock throwing has at least `1`, so the cap has (JFR) -/
theorem cap_JFR_of (hG : R.GSM) (hM : R.MFR) : R.cap.JFR := R.cap_JFR (by
  have := (hG Throw.Sg Throw.ag Throw.TK Throw.wfK Throw.ε Throw.Gi Throw.Gij (by decide) Throw.v6K).1
  rw [RF.MFR] at hM
  rw [hM] at this
  exact this)

open Examples in
/-- with (Norm), every starting value of (OPR) other than `(p, q) = (0, 1)` is below `1` -/
theorem OPR_lt_one (R : RF ℚ) (hN : R.Norm) (hO : R.OPR) (p q : ℚ) (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    (hne : p ≠ 0 ∨ q ≠ 1) :
    R.Rf MinProb.Sg MinProb.ag (MinProb.T p q) MinProb.ε MinProb.G (MinProb.v1 p q) < 1 ∧
      R.Rb MinProb.Sg MinProb.ag (MinProb.T p q) MinProb.ε MinProb.G (MinProb.v5 p q) < 1 := by
  obtain ⟨hNf, hNb, -⟩ := hN
  -- from `(p, 1)` with `p > 0` to `(0, 1)`
  have step1 : ∀ p : ℚ, 0 < p → p < 1 →
      R.Rf MinProb.Sg MinProb.ag (MinProb.T p 1) MinProb.ε MinProb.G (MinProb.v1 p 1) < 1 ∧
        R.Rb MinProb.Sg MinProb.ag (MinProb.T p 1) MinProb.ε MinProb.G (MinProb.v5 p 1) < 1 := by
    intro p hp0 hp1
    obtain ⟨h1, h2⟩ := hO p 1 0 1 hp0.le hp1 le_rfl (Or.inr ⟨le_rfl, hp0, rfl⟩)
    rw [hNf] at h1
    rw [hNb] at h2
    exact ⟨h1, h2⟩
  rcases eq_or_lt_of_le hq with rfl | hq1
  · have hp0 : 0 < p := lt_of_le_of_ne hp (fun h => hne.elim (fun h' => h' h.symm) (fun h' => h' rfl))
    exact step1 p hp0 hpq
  · obtain ⟨h1, h2⟩ := hO p q p 1 hp hpq hq (Or.inl ⟨hq1, le_rfl, rfl⟩)
    rcases eq_or_lt_of_le hp with rfl | hp0
    · rw [hNf] at h1
      rw [hNb] at h2
      exact ⟨h1, h2⟩
    · obtain ⟨g1, g2⟩ := step1 p hp0 (hpq.trans hq1)
      exact ⟨h1.trans g1, h2.trans g2⟩

open Examples in
theorem cap_OPR (R : RF ℚ) (hN : R.Norm) (hO : R.OPR) : R.cap.OPR := by
  intro p q p' q' hp hpq hq1 hc
  obtain ⟨h1, h2⟩ := hO p q p' q' hp hpq hq1 hc
  have hne : p ≠ 0 ∨ q ≠ 1 := by
    rcases hc with ⟨h, h', -⟩ | ⟨h', h, -⟩
    · right; intro e; rw [e] at h; linarith
    · left; intro e; rw [e] at h; linarith
  obtain ⟨l1, l2⟩ := R.OPR_lt_one hN hO p q hp hpq hq1 hne
  exact ⟨cap_lt_cap h1 l1, cap_lt_cap h2 l2⟩

open Examples in
/-- (CALb⁰) and (SEQ) give `1 − p` and `2 − p` in Fig. 1(d); capped, `1 − p < 1` -/
theorem cap_MAR (R : RF K) (hC : R.CALb0) (hS : R.SEQ) : R.cap.MAR := by
  intro p hp0 hp1
  obtain ⟨h6, h5⟩ := R.CALb0_SEQ_multiple hC hS p hp0 hp1
  show min _ 1 < min _ 1
  rw [h6, h5]
  exact cap_lt_cap (by linarith) (by linarith)

/-! ### The cap: failures -/

open Examples.TwoStage in
/-- **The cap breaks (SEQ)**: with (CALb⁰), (SEQ) forces `2p = 3/2` in the repeated risk with
`p = 3/4`, above every capped value -/
theorem cap_not_SEQ (R : RF K) (hC : R.cap.CALb0) : ¬ R.cap.SEQ := by
  intro hS
  obtain ⟨-, -, h3⟩ := R.cap.CALb0_SEQ_twoStage hC hS (3 / 4) (by norm_num) (by norm_num)
  have hle : R.cap.Rb Sg ag (T (3 / 4 : K)) ε G (h2 (3 / 4)) ≤ 1 := min_le_right _ _
  rw [h3] at hle
  norm_num at hle

open Examples in
/-- **The cap breaks (GA)** as soon as both throwers in Rock throwing have at least `1` -/
theorem cap_not_GA_of_throw (hi : 1 ≤ R.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gi Throw.v6K)
    (hj : 1 ≤ R.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gj Throw.v6K) : ¬ R.cap.GA := by
  intro h
  have e := (h Throw.Sg Throw.ag Throw.TK Throw.wfK Throw.ε Throw.Gi Throw.Gj (by decide) Throw.v6K).1
  have hu : R.cap.Rb Throw.Sg Throw.ag Throw.TK Throw.ε (Throw.Gi ∪ Throw.Gj) Throw.v6K ≤ 1 :=
    min_le_right _ _
  have e1 : R.cap.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gi Throw.v6K = 1 := min_eq_right hi
  have e2 : R.cap.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gj Throw.v6K = 1 := min_eq_right hj
  rw [e, e1, e2] at hu
  norm_num at hu

open Examples Examples.ZeroReach in
/-- the jump of `odrsuw_t_not_PContJ`/`eodpsuw_t_not_PContReach` survives the cap (`1` for `p > 0`,
`0` at `p = 0`) -/
theorem cap_not_PContReach_of (R : RF ℚ)
    (hL : ∀ p : ℚ, 0 < p → p < 1 → 1 ≤ R.Rf Sg ag (T p) MinProb.ε G (vu2 p))
    (h0 : R.Rf Sg ag (T (0 : ℚ)) MinProb.ε G (vu2 (0 : ℚ)) ≤ 0) : ¬ R.cap.PContReach := fun hR =>
  not_PContReach_of_values R.cap hR 1 one_pos (fun p hp0 hp1 => le_min (hL p hp0 hp1) le_rfl)
    ((min_le_left _ _).trans h0)

theorem cap_not_PContJ_of_not_PContReach (h : ¬ R.cap.PContReach) : ¬ R.cap.PContJ := fun hP =>
  h (R.cap.PContReach_of_PContJ hP)

/-- a failure of (AMF) whose old value is below `1` is a failure of the cap's (AMF) -/
theorem cap_AMF_inst (hR : R.cap.AMF) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    {T T' : GTree S O K} (hT : T.WF) (hT' : T'.WF) (h : Ctx (SigHom.id S) Responsibility.AMF T T')
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T') (hq : q.subtree.isDecision = true)
    (hlt : R.Rf S ag T ε G (h.back AMF.bk q) < 1) :
    R.Rf S ag T' ε G q ≤ R.Rf S ag T ε G (h.back AMF.bk q) :=
  le_of_cap_le hlt (hR S ag hT hT' h ε G q hq)

/-- the same for (AMFf) -/
theorem cap_AMFf_inst (hR : R.cap.AMFf) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    {T T' : GTree S O K} (hT : T.WF) (hT' : T'.WF) (h : Ctx (SigHom.id S) Responsibility.AMF T T')
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T') (y : S.Y)
    (hy : q.subtree.label? = some y) (hl : ∀ l ∈ h.locals, l.1.countLabel y = 0)
    (hlt : R.Rf S ag T ε G (h.back AMF.bk q) < 1) :
    R.Rf S ag T' ε G q ≤ R.Rf S ag T ε G (h.back AMF.bk q) :=
  le_of_cap_le hlt (hR S ag hT hT' h ε G q y hy hl)

/-- the same for (PAM) -/
theorem cap_PAM_inst (hR : R.cap.PAM) {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix)
    (ag : OwnerMap S I) (y : S.Y) {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (hT : T.WF)
    (hT' : T'.WF) (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T') (ε : Event O)
    [DecidablePred ε] (G : Group I) (q : Path T')
    (h1 : h.locals.map (fun l => l.2.2.label) = [y]) (h2 : h.localPositions = [q])
    (h3 : ag y ∈ G) (h4 : T.countLabel y = 1) (r : Path q.subtree)
    (hr : r.subtree.isOutcome = true)
    (hlt : R.Rb S ag T ε G (h.back CAM.bk (q.append r)) < 1) :
    R.Rb _ (fun z : Option S.Y => z.elim (ag y) ag) T' ε G (q.append r) ≤
      R.Rb S ag T ε G (h.back CAM.bk (q.append r)) :=
  le_of_cap_le hlt (hR S ι ag y hT hT' h ε G q h1 h2 h3 h4 r hr)

/-- an (IZP′) instance of the cap with a value below `1` is an instance of the base -/
theorem cap_IZP'_inst (hR : R.cap.IZP') {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    {T T' : GTree S O K} (hT : T.WF) (hT' : T'.WF) (h : Ctx (SigHom.id S) Responsibility.IZP T T')
    (ε : Event O) [DecidablePred ε] (G : Group I)
    (hc : ∀ l ∈ h.locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 → T'.countLabel y = 0)
    (q : Path T') (hq : q.subtree.isOutcome = true)
    (hlt : R.Rb S ag T' ε G q < 1 ∨ R.Rb S ag T ε G (h.back IZP.bk q) < 1) :
    R.Rb S ag T' ε G q = R.Rb S ag T ε G (h.back IZP.bk q) :=
  eq_of_cap_eq hlt ((hR S ag hT hT' h ε G hc q).1 hq)

end RF

/-! ### odrsuw.t: new entries -/

/-- (IST) for sure-thing chance/ambiguity nodes and outsiders, from variant 6's (IST) -/
theorem odrsuw_t_ISTout : (odrsuw_t K).ISTout := RF.atomClosure_ISTout _ (RF.IST_ISTout _ odrsuw_IST)
theorem odrsuw_t_ISTna : (odrsuw_t K).ISTna := RF.ISTna_of_ISTout _ odrsuw_t_ISTout
theorem odrsuw_t_IAT : (odrsuw_t K).IAT := ⟨odrsuw_t_IATchn, odrsuw_t_IATdec⟩

/-- odrsuw.t satisfies (FIU): every fictitious group's value is the same at positions with one
label (`Rf_odrsuw_ownerInfo_congr`), as for eodpsuw.t -/
theorem odrsuw_t_FIU : (odrsuw_t K).FIU := by
  intro I O _ S ag T _ ε _ i y p q hp hq _
  exact Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T {i}⟩ rfl fun M _ =>
    Rf_odrsuw_ownerInfo_congr (agFict ag M) {none} ε hp hq

/-- odrsuw.t satisfies (NRV): it lies above odrsuw.g -/
theorem odrsuw_t_NRV : (odrsuw_t K).NRV := by
  intro I O _ S ag T hT ε _ hnu hε q hq
  obtain ⟨G, hG, hpos⟩ := odrsuw_g_NRV S ag T hT ε hnu hε q hq
  exact ⟨G, hG, hpos.trans_le (odrsuw_g_le_odrsuw_t S ag T ε G q).1⟩

theorem odrsuw_t_AMFn : (odrsuw_t K).AMFn := (odrsuw (ownerInfos K)).atomClosure_AMFn odrsuw_AMF
theorem odrsuw_t_AMFfn : (odrsuw_t K).AMFfn :=
  (odrsuw (ownerInfos K)).atomClosure_AMFfn ((odrsuw (ownerInfos K)).AMFf_of_AMF odrsuw_AMF)

open Examples in
/-- variant 6 satisfies (OPR): Fig. 1(c) has complete information, where eodpsuw is variant 6 -/
theorem odrsuw_OPR : (odrsuw (ownerInfos K)).OPR := by
  have hci : ∀ p q : K, ∀ y, MinProb.ag y ∈ MinProb.G → (MinProb.TK p q).countLabel y ≤ 1 := by
    intro p q y _
    fin_cases y
    simp [MinProb.TK, GTree.countLabel, positionsWithLabel, Ix.elems, List.finRange]
    exact ⟨rfl, rfl⟩
  intro p q p' q' hp hpq hq1 hc
  have hp' : 0 ≤ p' ∧ p' ≤ 1 ∧ 0 ≤ q' ∧ q' ≤ 1 := by
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hT := MinProb.wf_of p q hp (by linarith) (by linarith) hq1
  have hT' := MinProb.wf_of p' q' hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2
  obtain ⟨h1, h2⟩ := eodpsuw_OPR p q p' q' hp hpq hq1 hc
  rw [(eodpsuw_eq_odrsuw_of_ci _ _ _ hT _ _ (hci p q) _).2, (eodpsuw_eq_odrsuw_of_ci _ _ _ hT' _ _ (hci p' q') _).2]
    at h1
  rw [(eodpsuw_eq_odrsuw_of_ci _ _ _ hT _ _ (hci p q) _).1, (eodpsuw_eq_odrsuw_of_ci _ _ _ hT' _ _ (hci p' q') _).1]
    at h2
  exact ⟨h1, h2⟩

theorem odrsuw_t_OPR : (odrsuw_t K).OPR := (RF.atomClosure_OPR_iff _ odrsuw_ownOnly (odrsuw_tame _)).2 odrsuw_OPR
theorem odrsuw_t_MAR : (odrsuw_t K).MAR := RF.CALb0_SEQ_MAR _ odrsuw_t_CALb0 odrsuw_t_SEQ

open Examples Examples.ZeroReach in
/-- odrsuw.t fails (PContReach), on the witness of `odrsuw_t_not_PContJ` (the evaluated node has
probability `1` at `p = 0`) -/
theorem odrsuw_t_not_PContReach : ¬ (odrsuw_t ℚ).PContReach := fun hR =>
  not_PContReach_of_values (odrsuw_t ℚ) hR 1 one_pos
    (fun p hp0 hp1 => (odrsuw_t_Rf_eq (vu2 p)).symm ▸ odrsuw_zeroReach_lower p hp0 hp1)
    ((odrsuw_t_Rf_eq (vu2 (0 : ℚ))).trans odrsuw_zeroReach_zero).le

/-- odrsuw.t satisfies (CAM): the proof of `eodpsuw_t_CAM` with variant 6 in place of eodpsuw -/
theorem odrsuw_t_CAM : (odrsuw_t K).CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  have hqlab : q.subtree.label? = some none := by rw [hq]; rfl
  have hci : ∀ q' : Path T', q'.subtree.label? = some none → q' = q := fun q' hq' =>
    CAM.cls_new (y := y) ag G h q hloc hqlab q' ((ownerInfo_mem_cls _ G hqlab q').2 hq')
  show (odrsuw (ownerInfos K)).atomClosure.Rf (S.addLabel ι) (fun z : Option S.Y => z.elim (ag y) ag) T' ε G q ≤
    (odrsuw (ownerInfos K)).atomClosure.Rf S ag T ε G (h.back CAM.bk q)
  refine RF.atomClosure_Rf_le (odrsuw (ownerInfos K)) (S := S.addLabel ι)
    (fun z : Option S.Y => z.elim (ag y) ag) T' ε (G := G) (p := q) fun M' hM' => ?_
  by_cases hnone : (none : Option S.Y) ∈ M'
  · obtain ⟨M, hM, hyM, hMag⟩ : ∃ M ∈ atomSets ag T G, y ∈ M ∧ ∀ z ∈ M, ag z = ag y :=
      ⟨atomOf ag T G y, atomOf_mem_atomSets y, self_mem_atomOf (mem_labelsOf.2 hy),
        fun z hz => ag_eq_of_mem_atomOf' ag T hy hz⟩
    obtain ⟨M₂, hM₂⟩ : ∃ M₂ : Finset (Option S.Y), ∀ z, z ∈ M₂ ↔ z.elim True (· ∈ M) := by
      refine ⟨insert none (M.map ⟨some, Option.some_injective _⟩), fun z => ?_⟩
      cases z with
      | none => simp
      | some w => simp
    -- below `q`, the atom of `y` lies in `M'`
    have hsub : ∀ z, Occ z q.subtree →
        agFict (fun z : Option S.Y => z.elim (ag y) ag) M₂ z ∈ ({none} : Finset (Option I)) →
        agFict (fun z : Option S.Y => z.elim (ag y) ag) M' z ∈ ({none} : Finset (Option I)) := by
      intro z hz hz2
      rw [agFict_mem_iff] at hz2 ⊢
      cases z with
      | none => exact hnone
      | some w =>
        have hwM : w ∈ M := by simpa using (hM₂ (some w)).1 hz2
        have hag : ag w = ag y := hMag w hwM
        rcases GTree.mem_decLabels_label hqlab (let ⟨q', hq'⟩ := hz; GTree.mem_decLabels_of_label q' hq') with
          hzn | hpair
        · cases hzn
        · have hpair' := GTree.nestPairs_subtree q hpair
          exact ((mem_atomSets.1 hM').2 _ hpair' (by simp [hag])).1 hnone
    have hle := Rf_odrsuw_le_of_below (agFict (fun z : Option S.Y => z.elim (ag y) ag) M') {none}
      (agFict (fun z : Option S.Y => z.elim (ag y) ag) M₂) {none} ε hT' q hqlab hci
      ((agFict_mem_iff _ _ _).2 hnone) ((agFict_mem_iff _ _ _).2 ((hM₂ none).2 trivial)) hsub
    have hown := (odrsuw_ownOnly _ (agFict (fun z : Option S.Y => z.elim (ag y) ag) M₂)
      (fun z : Option S.Y => z.elim (agFict ag M y) (agFict ag M))
      T' ε {none} {none} (fun z => by
        rw [agFict_mem_iff, hM₂]
        cases z with
        | none => simp [agFict, hyM]
        | some w => simp [agFict]) q).2
    have hcam := odrsuw_CAM S ι (agFict ag M) y hT hT' h ε {none} q hlab hloc
      ((agFict_mem_iff _ _ _).2 hyM) hc1
    have hcl := (odrsuw (ownerInfos K)).le_atomClosure_Rf ag T ε hM (h.back CAM.bk q)
    exact hle.trans (hown.trans_le (hcam.trans hcl))
  · have h0 : (odrsuw (ownerInfos K)).Rf _ (agFict (fun z : Option S.Y => z.elim (ag y) ag) M') T' ε
        {none} q = 0 :=
      odrsuw_rfNotMem _ _ _ T' ε {none} q fun z hz hzM => by
        rw [hqlab] at hz
        cases hz
        exact hnone ((agFict_mem_iff _ _ _).1 hzM)
    rw [h0]
    exact (Rf_odrsuw_nonneg ownerInfo (agFict ag ∅) {none} ε _).trans
      ((odrsuw (ownerInfos K)).le_atomClosure_Rf ag T ε (empty_mem_atomSets ag T G) _)


namespace Examples.Throw
/-- odrsuw.t charges the first thrower `1` -/
theorem odrsuw_t_throw_j : (odrsuw_t ℚ).Rb Sg ag T ε Gj v6 = 1 := by decide +kernel
end Examples.Throw

/-! ## odrsuw.tv = `odrsuw_tv` (the entries not in `Results/JFR.lean`) -/

theorem odrsuw_tv_IATchn : (odrsuw_tv K).IATchn := (odrsuw_t K).cap_IATchn odrsuw_t_IATchn
theorem odrsuw_tv_IAT : (odrsuw_tv K).IAT := (odrsuw_t K).cap_IAT odrsuw_t_IAT
theorem odrsuw_tv_ICPs : (odrsuw_tv K).ICPs := (odrsuw_t K).cap_ICPs odrsuw_t_ICPs
theorem odrsuw_tv_INA : (odrsuw_tv K).INA := (odrsuw_t K).cap_INA odrsuw_t_INA
theorem odrsuw_tv_INP : (odrsuw_tv K).INP := (odrsuw_t K).cap_INP odrsuw_t_INP
theorem odrsuw_tv_ISTout : (odrsuw_tv K).ISTout := (odrsuw_t K).cap_ISTout odrsuw_t_ISTout
theorem odrsuw_tv_ISTna : (odrsuw_tv K).ISTna := (odrsuw_t K).cap_ISTna odrsuw_t_ISTout
theorem odrsuw_tv_FIU : (odrsuw_tv K).FIU := (odrsuw_t K).cap_FIU odrsuw_t_FIU
theorem odrsuw_tv_BIL : (odrsuw_tv K).BIL := (odrsuw_t K).cap_BIL odrsuw_t_BIL
theorem odrsuw_tv_MBF : (odrsuw_tv K).MBF := (odrsuw_t K).cap_MBF odrsuw_t_MBF
theorem odrsuw_tv_CAM : (odrsuw_tv K).CAM := (odrsuw_t K).cap_CAM odrsuw_t_CAM
theorem odrsuw_tv_AMFn : (odrsuw_tv K).AMFn := (odrsuw_t K).cap_AMFn odrsuw_t_AMFn
theorem odrsuw_tv_AMFfn : (odrsuw_tv K).AMFfn := (odrsuw_t K).cap_AMFfn odrsuw_t_AMFfn
theorem odrsuw_tv_NRV : (odrsuw_tv K).NRV := (odrsuw_t K).cap_NRV odrsuw_t_NRV
theorem odrsuw_tv_NSRrob : (odrsuw_tv K).NSRrob := (odrsuw_t K).cap_NSRrob ((odrsuw_t K).NSRdom_NSRrob odrsuw_t_NSRdom)
theorem odrsuw_tv_NSRrob' : (odrsuw_tv K).NSRrob' := (odrsuw_t K).cap_NSRrob' ((odrsuw_t K).NSRdom_NSRrob' odrsuw_t_NSRdom)
theorem odrsuw_tv_PContPos : (odrsuw_tv K).PContPos := (odrsuw_t K).cap_PContPos odrsuw_t_PContPos
theorem odrsuw_tv_CALb : (odrsuw_tv K).CALb := (odrsuw_t K).cap_CALb odrsuw_t_CALb
theorem odrsuw_tv_CALb0 : (odrsuw_tv K).CALb0 := (odrsuw_t K).cap_CALb0 odrsuw_t_CALb
theorem odrsuw_tv_OPR : (odrsuw_tv ℚ).OPR := (odrsuw_t ℚ).cap_OPR odrsuw_t_Norm odrsuw_t_OPR
theorem odrsuw_tv_MAR : (odrsuw_tv K).MAR := (odrsuw_t K).cap_MAR odrsuw_t_CALb0 odrsuw_t_SEQ

/-- **odrsuw.tv fails (SEQ)** -/
theorem odrsuw_tv_not_SEQ : ¬ (odrsuw_tv K).SEQ := (odrsuw_t K).cap_not_SEQ odrsuw_tv_CALb0

theorem odrsuw_tv_not_OwnOnly : ¬ (odrsuw_tv ℚ).OwnOnly := fun h => odrsuw_tv_not_IGC (by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact h S _ ag T ε G G (fun y => (own_iff_merge ag G hi hi' y).symm) p)

theorem odrsuw_tv_not_GPA : ¬ (odrsuw_tv ℚ).GPA := Interior.not_GPA_of_UFR odrsuw_tv_UFR

open Examples in
theorem odrsuw_tv_not_GA : ¬ (odrsuw_tv ℚ).GA :=
  (odrsuw_t ℚ).cap_not_GA_of_throw (le_of_eq (show (odrsuw_t ℚ).Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gi
    Throw.v6K = 1 from odrsuw_t_MFR).symm) (le_of_eq Throw.odrsuw_t_throw_j.symm)

open Examples.FCSfail' in
theorem odrsuw_tv_not_FCS : ¬ (odrsuw_tv ℚ).FCS := not_FCS_of_values _
  (RF.cap_eq_of_eq ((eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T wf (by decide) ε {()} .here).2.symm.trans
    eodpsuw_t_eps) le_rfl)
  (RF.cap_eq_of_eq ((eodpsuw_t_eq_odrsuw_t_of_noChance Sg ag T wf (by decide) (fun o => ¬ ε o) {()}
    .here).2.symm.trans eodpsuw_t_compl) zero_le_one)

open Examples.IZPatom in
theorem odrsuw_tv_not_IZP : ¬ (odrsuw_tv ℚ).IZP :=
  not_IZP_of_values _ (RF.cap_eq_of_eq odrsuw_t_1 (by norm_num)) (RF.cap_eq_of_eq odrsuw_t_U (by norm_num))

open Examples.ICTfail in
/-- odrsuw.tv fails (ICT): odrsuw.t's witness has the values `3/4` and `1/2` -/
theorem odrsuw_tv_not_ICT : ¬ (odrsuw_tv ℚ).ICT := by
  intro hax
  have h1 : min ((odrsuw_t ℚ).Rf Sg Examples.IATfail.ag T' ε {()} c0) 1 =
      min ((odrsuw_t ℚ).Rf Sg Examples.IATfail.ag T ε {()} (h.back ICTdec.bk c0)) 1 :=
    (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag wf wf' h ε {()} count
      admissible c0).2 rfl
  rw [Rf_odrsuw_t_T', Rf_odrsuw_t_T] at h1
  norm_num at h1

open Examples Examples.ZeroReach in
theorem odrsuw_tv_not_PContReach : ¬ (odrsuw_tv ℚ).PContReach :=
  (odrsuw_t ℚ).cap_not_PContReach_of (fun p hp0 hp1 => (odrsuw_t_Rf_eq (vu2 p)).symm ▸ odrsuw_zeroReach_lower p hp0 hp1)
    ((odrsuw_t_Rf_eq (vu2 (0 : ℚ))).trans odrsuw_zeroReach_zero).le

theorem odrsuw_tv_not_PContJ : ¬ (odrsuw_tv ℚ).PContJ :=
  (odrsuw_t ℚ).cap_not_PContJ_of_not_PContReach odrsuw_tv_not_PContReach

/-! ## eodpsuw.tv = `eodpsuw_tv` -/

/-- `min(eodpsuw.t, 1)` -/
abbrev eodpsuw_tv (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K := (eodpsuw_t K).cap

theorem eodpsuw_tv_chain : (eodpsuw_tv ℚ).Chain := (eodpsuw_t ℚ).map_Chain _ RF.cap_one eodpsuw_t_chain
theorem eodpsuw_tv_GSM : (eodpsuw_tv K).GSM := (eodpsuw_t K).map_GSM _ RF.cap_mono eodpsuw_t_GSM
theorem eodpsuw_tv_IGCminus : (eodpsuw_tv K).IGCminus := (eodpsuw_t K).map_IGCminus _ eodpsuw_t_IGCminus
theorem eodpsuw_tv_ASM : (eodpsuw_tv K).ASM := (eodpsuw_t K).map_ASM _ RF.cap_mono eodpsuw_t_ASM
theorem eodpsuw_tv_IND : (eodpsuw_tv K).IND := (eodpsuw_t K).map_IND _ eodpsuw_t_IND
theorem eodpsuw_tv_NSRdom : (eodpsuw_tv K).NSRdom := (eodpsuw_t K).map_NSRdom _ RF.cap_zero eodpsuw_t_NSRdom
theorem eodpsuw_tv_NSRrob : (eodpsuw_tv K).NSRrob := (eodpsuw_t K).cap_NSRrob ((eodpsuw_t K).NSRdom_NSRrob eodpsuw_t_NSRdom)
theorem eodpsuw_tv_NSRrob' : (eodpsuw_tv K).NSRrob' := (eodpsuw_t K).cap_NSRrob' ((eodpsuw_t K).NSRdom_NSRrob' eodpsuw_t_NSRdom)
/-- eodpsuw.tv has (JFR): the pair's `2` is capped to `1` -/
theorem eodpsuw_tv_JFR : (eodpsuw_tv ℚ).JFR := (eodpsuw_t ℚ).cap_JFR_of eodpsuw_t_GSM eodpsuw_t_MFR
theorem eodpsuw_tv_Norm : (eodpsuw_tv ℚ).Norm := (eodpsuw_t ℚ).map_Norm RF.cap_zero RF.cap_one eodpsuw_t_Norm
theorem eodpsuw_tv_NWT : (eodpsuw_tv ℚ).NWT := (eodpsuw_t ℚ).map_NWT RF.cap_one eodpsuw_t_NWT
theorem eodpsuw_tv_NUT : (eodpsuw_tv ℚ).NUT := (eodpsuw_t ℚ).map_NUT RF.cap_one eodpsuw_t_NUT
theorem eodpsuw_tv_NFT : (eodpsuw_tv ℚ).NFT := (eodpsuw_t ℚ).map_NFT RF.cap_one eodpsuw_t_NFT
theorem eodpsuw_tv_NUD : (eodpsuw_tv ℚ).NUD := (eodpsuw_t ℚ).map_NUD RF.cap_one eodpsuw_t_NUD
theorem eodpsuw_tv_UFR : (eodpsuw_tv ℚ).UFR := (eodpsuw_t ℚ).map_UFR RF.cap_one eodpsuw_t_UFR
theorem eodpsuw_tv_MFR : (eodpsuw_tv ℚ).MFR := (eodpsuw_t ℚ).map_MFR RF.cap_one eodpsuw_t_MFR
theorem eodpsuw_tv_CFR : (eodpsuw_tv ℚ).CFR := (eodpsuw_t ℚ).map_CFR RF.cap_one eodpsuw_t_CFR
theorem eodpsuw_tv_OPR : (eodpsuw_tv ℚ).OPR := (eodpsuw_t ℚ).cap_OPR eodpsuw_t_Norm eodpsuw_t_OPR
theorem eodpsuw_tv_MAR : (eodpsuw_tv K).MAR := (eodpsuw_t K).cap_MAR eodpsuw_t_CALb0 eodpsuw_t_SEQ
theorem eodpsuw_tv_CALb : (eodpsuw_tv K).CALb := (eodpsuw_t K).cap_CALb eodpsuw_t_CALb
theorem eodpsuw_tv_CALb0 : (eodpsuw_tv K).CALb0 := (eodpsuw_t K).cap_CALb0 eodpsuw_t_CALb
theorem eodpsuw_tv_Reindex : (eodpsuw_tv K).Reindex := (eodpsuw_t K).cap_Reindex eodpsuw_t_Reindex
theorem eodpsuw_tv_ICPs : (eodpsuw_tv K).ICPs := (eodpsuw_t K).cap_ICPs eodpsuw_t_ICPs
theorem eodpsuw_tv_INA : (eodpsuw_tv K).INA := (eodpsuw_t K).cap_INA eodpsuw_t_INA
theorem eodpsuw_tv_INP : (eodpsuw_tv K).INP := (eodpsuw_t K).cap_INP eodpsuw_t_INP
theorem eodpsuw_tv_IATchn : (eodpsuw_tv K).IATchn := (eodpsuw_t K).cap_IATchn eodpsuw_t_IATchn
theorem eodpsuw_tv_IAT : (eodpsuw_tv K).IAT := (eodpsuw_t K).cap_IAT eodpsuw_t_IAT
theorem eodpsuw_tv_ICT : (eodpsuw_tv K).ICT := (eodpsuw_t K).cap_ICT eodpsuw_t_ICT
theorem eodpsuw_tv_ISTout : (eodpsuw_tv K).ISTout := (eodpsuw_t K).cap_ISTout eodpsuw_t_ISTout
theorem eodpsuw_tv_ISTna : (eodpsuw_tv K).ISTna := (eodpsuw_t K).cap_ISTna eodpsuw_t_ISTout
theorem eodpsuw_tv_BIL : (eodpsuw_tv K).BIL := (eodpsuw_t K).cap_BIL eodpsuw_t_BIL
theorem eodpsuw_tv_MBF : (eodpsuw_tv K).MBF := (eodpsuw_t K).cap_MBF eodpsuw_t_MBF
theorem eodpsuw_tv_CAM : (eodpsuw_tv K).CAM := (eodpsuw_t K).cap_CAM eodpsuw_t_CAM
theorem eodpsuw_tv_FIU : (eodpsuw_tv K).FIU := (eodpsuw_t K).cap_FIU eodpsuw_t_FIU
theorem eodpsuw_tv_NRV : (eodpsuw_tv K).NRV := (eodpsuw_t K).cap_NRV eodpsuw_t_NRV
theorem eodpsuw_tv_AMFn : (eodpsuw_tv K).AMFn :=
  (eodpsuw_t K).cap_AMFn ((eodpsuw (ownerInfos K)).atomClosure_AMFn eodpsuw_AMF)
theorem eodpsuw_tv_AMFfn : (eodpsuw_tv K).AMFfn := (eodpsuw_t K).cap_AMFfn eodpsuw_t_AMFfn
theorem eodpsuw_tv_PContPos : (eodpsuw_tv K).PContPos := (eodpsuw_t K).cap_PContPos eodpsuw_t_PContPos

/-- **eodpsuw.tv fails (SEQ)** -/
theorem eodpsuw_tv_not_SEQ : ¬ (eodpsuw_tv K).SEQ := (eodpsuw_t K).cap_not_SEQ eodpsuw_tv_CALb0

theorem eodpsuw_tv_not_IGC : ¬ (eodpsuw_tv ℚ).IGC := fun h =>
  no_chain_GSM_IGC_NSRdom (eodpsuw_tv ℚ) eodpsuw_tv_chain eodpsuw_tv_GSM h eodpsuw_tv_NSRdom

theorem eodpsuw_tv_not_NSR : ¬ (eodpsuw_tv ℚ).NSR := fun h => by
  obtain ⟨hO, hRel, hI, hCFR, hA, hL, hIOAci⟩ := eodpsuw_tv_chain
  exact no_GSM_NSR (eodpsuw_tv ℚ) hO hRel hI hCFR hA hL hIOAci eodpsuw_tv_GSM h

theorem eodpsuw_tv_not_NSRmin : ¬ (eodpsuw_tv ℚ).NSRmin := fun h => eodpsuw_t_not_NSRmin ((eodpsuw_t ℚ).NSRmin_of_cap h)
theorem eodpsuw_tv_not_NUR : ¬ (eodpsuw_tv ℚ).NUR := fun h => eodpsuw_t_not_NUR ((eodpsuw_t ℚ).NUR_of_cap h)

theorem eodpsuw_tv_not_OwnOnly : ¬ (eodpsuw_tv ℚ).OwnOnly := fun h => eodpsuw_tv_not_IGC (by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact h S _ ag T ε G G (fun y => (own_iff_merge ag G hi hi' y).symm) p)

theorem eodpsuw_tv_not_GPA : ¬ (eodpsuw_tv ℚ).GPA := Interior.not_GPA_of_UFR eodpsuw_tv_UFR

open Examples in
theorem eodpsuw_t_throw_j : (eodpsuw_t ℚ).Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gj Throw.v6K = 1 :=
  (eodpsuw_t_eq_odrsuw_t_of_noChance Throw.Sg Throw.ag Throw.TK Throw.wfK (by decide) Throw.ε Throw.Gj
    Throw.v6K).1.trans Throw.odrsuw_t_throw_j

open Examples in
theorem eodpsuw_tv_not_GA : ¬ (eodpsuw_tv ℚ).GA :=
  (eodpsuw_t ℚ).cap_not_GA_of_throw (le_of_eq (show (eodpsuw_t ℚ).Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gi
    Throw.v6K = 1 from eodpsuw_t_MFR).symm) (le_of_eq eodpsuw_t_throw_j.symm)

open Examples.FCSfail' in
theorem eodpsuw_tv_not_FCS : ¬ (eodpsuw_tv ℚ).FCS :=
  not_FCS_of_values _ (RF.cap_eq_of_eq eodpsuw_t_eps le_rfl) (RF.cap_eq_of_eq eodpsuw_t_compl zero_le_one)

open Examples.IZPatom in
theorem eodpsuw_tv_not_IZP : ¬ (eodpsuw_tv ℚ).IZP :=
  not_IZP_of_values _ (RF.cap_eq_of_eq eodpsuw_t_1 (by norm_num)) (RF.cap_eq_of_eq eodpsuw_t_U (by norm_num))

open Examples Examples.ZeroReach in
theorem eodpsuw_tv_not_PContReach : ¬ (eodpsuw_tv ℚ).PContReach :=
  (eodpsuw_t ℚ).cap_not_PContReach_of
    (fun p hp _ => (RF.atomClosure_Rf_card _ eodpsuw_ownOnly (eodpsuw_tame _) ag (T p) MinProb.ε
      labels_card (vu2 p)).symm ▸ one_le_Rf_eodpsuw_zeroReach p hp)
    ((RF.atomClosure_Rf_card _ eodpsuw_ownOnly (eodpsuw_tame _) ag (T (0 : ℚ)) MinProb.ε labels_card
      (vu2 (0 : ℚ))).trans Rf_eodpsuw_zeroReach_zero).le

theorem eodpsuw_tv_not_PContJ : ¬ (eodpsuw_tv ℚ).PContJ :=
  (eodpsuw_t ℚ).cap_not_PContJ_of_not_PContReach eodpsuw_tv_not_PContReach

/-! ## PLW.tv = `eodksuw_tv` -/

/-- `min(PLW.t, 1)` -/
abbrev eodksuw_tv (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K := (eodksuw_t K).cap

theorem eodksuw_tv_chain : (eodksuw_tv ℚ).Chain := (eodksuw_t ℚ).map_Chain _ RF.cap_one eodksuw_t_chain
theorem eodksuw_tv_GSM : (eodksuw_tv K).GSM := (eodksuw_t K).map_GSM _ RF.cap_mono eodksuw_t_GSM
theorem eodksuw_tv_IGCminus : (eodksuw_tv K).IGCminus := (eodksuw_t K).map_IGCminus _ eodksuw_t_IGCminus
theorem eodksuw_tv_ASM : (eodksuw_tv K).ASM := (eodksuw_t K).map_ASM _ RF.cap_mono eodksuw_t_ASM
theorem eodksuw_tv_IND : (eodksuw_tv K).IND := (eodksuw_t K).map_IND _ eodksuw_t_IND
theorem eodksuw_tv_NSRdom : (eodksuw_tv K).NSRdom := (eodksuw_t K).map_NSRdom _ RF.cap_zero eodksuw_t_NSRdom
theorem eodksuw_tv_NSRrob : (eodksuw_tv K).NSRrob := (eodksuw_t K).cap_NSRrob ((eodksuw_t K).NSRdom_NSRrob eodksuw_t_NSRdom)
theorem eodksuw_tv_NSRrob' : (eodksuw_tv K).NSRrob' := (eodksuw_t K).cap_NSRrob' ((eodksuw_t K).NSRdom_NSRrob' eodksuw_t_NSRdom)
/-- PLW.tv has (JFR) -/
theorem eodksuw_tv_JFR : (eodksuw_tv ℚ).JFR := (eodksuw_t ℚ).cap_JFR_of eodksuw_t_GSM eodksuw_t_MFR
theorem eodksuw_tv_Norm : (eodksuw_tv ℚ).Norm := (eodksuw_t ℚ).map_Norm RF.cap_zero RF.cap_one eodksuw_t_Norm
theorem eodksuw_tv_NWT : (eodksuw_tv ℚ).NWT := (eodksuw_t ℚ).map_NWT RF.cap_one eodksuw_t_NWT
theorem eodksuw_tv_NUT : (eodksuw_tv ℚ).NUT := (eodksuw_t ℚ).map_NUT RF.cap_one eodksuw_t_NUT
theorem eodksuw_tv_NFT : (eodksuw_tv ℚ).NFT := (eodksuw_t ℚ).map_NFT RF.cap_one eodksuw_t_NFT
theorem eodksuw_tv_NUD : (eodksuw_tv ℚ).NUD := (eodksuw_t ℚ).map_NUD RF.cap_one eodksuw_t_NUD
theorem eodksuw_tv_UFR : (eodksuw_tv ℚ).UFR := (eodksuw_t ℚ).map_UFR RF.cap_one eodksuw_t_UFR
theorem eodksuw_tv_MFR : (eodksuw_tv ℚ).MFR := (eodksuw_t ℚ).map_MFR RF.cap_one eodksuw_t_MFR
theorem eodksuw_tv_CFR : (eodksuw_tv ℚ).CFR := (eodksuw_t ℚ).map_CFR RF.cap_one eodksuw_t_CFR
theorem eodksuw_tv_OPR : (eodksuw_tv ℚ).OPR := (eodksuw_t ℚ).cap_OPR eodksuw_t_Norm eodksuw_t_OPR
theorem eodksuw_tv_MAR : (eodksuw_tv K).MAR := (eodksuw_t K).cap_MAR eodksuw_t_CALb0 eodksuw_t_SEQ
theorem eodksuw_tv_CALb : (eodksuw_tv K).CALb := (eodksuw_t K).cap_CALb eodksuw_t_CALb
theorem eodksuw_tv_CALb0 : (eodksuw_tv K).CALb0 := (eodksuw_t K).cap_CALb0 eodksuw_t_CALb
theorem eodksuw_tv_Reindex : (eodksuw_tv K).Reindex := (eodksuw_t K).cap_Reindex eodksuw_t_Reindex
theorem eodksuw_tv_ICPs : (eodksuw_tv K).ICPs := (eodksuw_t K).cap_ICPs eodksuw_t_ICPs
theorem eodksuw_tv_INA : (eodksuw_tv K).INA := (eodksuw_t K).cap_INA eodksuw_t_INA
theorem eodksuw_tv_INP : (eodksuw_tv K).INP := (eodksuw_t K).cap_INP eodksuw_t_INP
theorem eodksuw_tv_IATchn : (eodksuw_tv K).IATchn := (eodksuw_t K).cap_IATchn eodksuw_t_IATchn
theorem eodksuw_tv_IAT : (eodksuw_tv K).IAT := (eodksuw_t K).cap_IAT eodksuw_t_IAT
theorem eodksuw_tv_ICT : (eodksuw_tv K).ICT := (eodksuw_t K).cap_ICT eodksuw_t_ICT
theorem eodksuw_tv_ISTout : (eodksuw_tv K).ISTout := (eodksuw_t K).cap_ISTout eodksuw_t_ISTout
theorem eodksuw_tv_ISTna : (eodksuw_tv K).ISTna := (eodksuw_t K).cap_ISTna eodksuw_t_ISTout
theorem eodksuw_tv_BIL : (eodksuw_tv K).BIL := (eodksuw_t K).cap_BIL eodksuw_t_BIL
theorem eodksuw_tv_MBF : (eodksuw_tv K).MBF := (eodksuw_t K).cap_MBF eodksuw_t_MBF
theorem eodksuw_tv_CAM : (eodksuw_tv K).CAM := (eodksuw_t K).cap_CAM eodksuw_t_CAM
theorem eodksuw_tv_FIU : (eodksuw_tv K).FIU := (eodksuw_t K).cap_FIU eodksuw_t_FIU
theorem eodksuw_tv_NRV : (eodksuw_tv ℚ).NRV := (eodksuw_t ℚ).cap_NRV eodksuw_t_NRV
theorem eodksuw_tv_AMFfn : (eodksuw_tv K).AMFfn := (eodksuw_t K).cap_AMFfn eodksuw_t_AMFfn
theorem eodksuw_tv_PContPos : (eodksuw_tv ℚ).PContPos := (eodksuw_t ℚ).cap_PContPos eodksuw_t_PContPos
/-- PLW.tv keeps (PContReach): the cap is 1-Lipschitz -/
theorem eodksuw_tv_PContReach : (eodksuw_tv ℚ).PContReach := (eodksuw_t ℚ).cap_PContReach eodksuw_t_PContReach

/-- **PLW.tv fails (SEQ)** -/
theorem eodksuw_tv_not_SEQ : ¬ (eodksuw_tv K).SEQ := (eodksuw_t K).cap_not_SEQ eodksuw_tv_CALb0

theorem eodksuw_tv_not_IGC : ¬ (eodksuw_tv ℚ).IGC := fun h =>
  no_chain_GSM_IGC_NSRdom (eodksuw_tv ℚ) eodksuw_tv_chain eodksuw_tv_GSM h eodksuw_tv_NSRdom

theorem eodksuw_tv_not_NSR : ¬ (eodksuw_tv ℚ).NSR := fun h => by
  obtain ⟨hO, hRel, hI, hCFR, hA, hL, hIOAci⟩ := eodksuw_tv_chain
  exact no_GSM_NSR (eodksuw_tv ℚ) hO hRel hI hCFR hA hL hIOAci eodksuw_tv_GSM h

theorem eodksuw_tv_not_NSRmin : ¬ (eodksuw_tv ℚ).NSRmin := fun h => eodksuw_t_not_NSRmin ((eodksuw_t ℚ).NSRmin_of_cap h)
theorem eodksuw_tv_not_NUR : ¬ (eodksuw_tv ℚ).NUR := fun h => eodksuw_t_not_NUR ((eodksuw_t ℚ).NUR_of_cap h)

theorem eodksuw_tv_not_OwnOnly : ¬ (eodksuw_tv ℚ).OwnOnly := fun h => eodksuw_tv_not_IGC (by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact h S _ ag T ε G G (fun y => (own_iff_merge ag G hi hi' y).symm) p)

theorem eodksuw_tv_not_GPA : ¬ (eodksuw_tv ℚ).GPA := Interior.not_GPA_of_UFR eodksuw_tv_UFR

open Examples in
theorem eodksuw_tv_not_GA : ¬ (eodksuw_tv ℚ).GA :=
  (eodksuw_t ℚ).cap_not_GA_of_throw (le_of_eq (show (eodksuw_t ℚ).Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gi
    Throw.v6K = 1 from eodksuw_t_MFR).symm)
    (le_of_eq ((eodksuw_t_eq_eodpsuw_t_of_noChance Throw.Sg Throw.ag Throw.TK Throw.wfK (by decide) Throw.ε
      Throw.Gj Throw.v6K).1.trans eodpsuw_t_throw_j).symm)

open Examples.FCSfail' in
theorem eodksuw_tv_not_FCS : ¬ (eodksuw_tv ℚ).FCS := not_FCS_of_values _
  (RF.cap_eq_of_eq ((eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) ε {()} .here).2.trans
    eodpsuw_t_eps) le_rfl)
  (RF.cap_eq_of_eq ((eodksuw_t_eq_eodpsuw_t_of_noChance Sg ag T wf (by decide) (fun o => ¬ ε o) {()}
    .here).2.trans eodpsuw_t_compl) zero_le_one)

open Examples.PastW in
/-- PLW.tv fails (AMF): PLW.t's witness goes from `1/4` to `1` -/
theorem eodksuw_tv_not_AMF : ¬ (eodksuw_tv ℚ).AMF := by
  intro h
  have := (eodksuw_t ℚ).cap_AMF_inst h Sg1 ag1 wf_amfT wf_amfT' (amfH _) ε G1 (pq2' _) rfl
    (by rw [back_amfH, amf_Rf_eodksuw_t_q2]; norm_num)
  rw [back_amfH, amf_Rf_eodksuw_t_q2', amf_Rf_eodksuw_t_q2] at this
  norm_num at this

open Examples.PastW in
/-- PLW.tv fails (AMFn), on the same instance -/
theorem eodksuw_tv_not_AMFn : ¬ (eodksuw_tv ℚ).AMFn := by
  intro h
  have e := h Sg1 ag1 wf_amfT wf_amfT' (amfH _) ε G1 condAMFn (pq2' _) rfl
  have := RF.le_of_cap_le (by rw [back_amfH, amf_Rf_eodksuw_t_q2]; norm_num) e
  rw [back_amfH, amf_Rf_eodksuw_t_q2', amf_Rf_eodksuw_t_q2] at this
  norm_num at this

open Examples.PastW in
/-- PLW.tv fails (PAM): PLW.t's witness goes from `1/4` to `1` -/
theorem eodksuw_tv_not_PAM : ¬ (eodksuw_tv ℚ).PAM := by
  intro hR
  have e := (eodksuw_t ℚ).cap_PAM_inst hR Sg2 (.fin 0) ag2 1 wf_pamT wf_pamT' (pamH _) ε Finset.univ .here
    rfl rfl (Finset.mem_univ _) (by decide +kernel) (po3 _) (Path.followTo_isOutcome _ _)
    (by rw [pam_Rb_eodksuw_t_before]; norm_num)
  rw [pam_Rb_eodksuw_t_after, pam_Rb_eodksuw_t_before] at e
  norm_num at e

end Responsibility

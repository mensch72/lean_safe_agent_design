import Responsibility.Results.NoPContIZP
import Responsibility.Results.WeightedAgree

set_option linter.unusedSectionVars false

/-!
# The (PContJ)/(IZP) trade-off with the hypotheses that eodpsuw.t has

`no_PContJ_IZP_Loc_Norm` (`Results/NoPContIZP.lean`) assumes (NSR), the unrestricted (IZP),
(AMF) and the full (IST); eodpsuw.t (`eodpsuw_t`) fails all four (`eodpsuw_t_not_NSR`, `eodpsuw_t_not_IZP` in
`Results/WeightedFail.lean`, `eodpsuw_t_not_AMF` in `Results/WeightedInvAMF.lean`, and the decision-node form of (IST), p✗).  The
proof uses each of them only in a special case:

* (NSR) at a tree all of whose outcomes are safe (`ZeroReach.D`): there the domination
  condition of (NSR) version (b) holds trivially (every likelihood vanishes), so (NSRdom)
  suffices (`ZeroReach.domSafe_D`);
* (IST) only for chance and ambiguity nodes with one successor: `RF.ISTna` (implied by
  (IST) and by (ISTout) of `Results/WeightedInv.lean`, whose condition is vacuous for these
  nodes; eodpsuw.t has (ISTout), `eodpsuw_t_ISTout`);
* (IZP) only for deletions that remove no nesting between two labels of one agent:
  `RF.IZPn`.  This is exactly what the atom closure needs: `RF.atomClosure_IZPn` (the closure
  of a function with (IZP) has (IZPn)); eodpsuw.t's two (IZP) failures in the prototype, and
  the Lean witness `eodpsuw_t_not_IZP`, are deletions that split an atom.  In the proof the deleted
  branch contains a node of the remaining information set (so (IZP′) does not apply), but no
  nesting of one agent's labels.
* (AMF) only for a removal that removes no nesting between two labels of one agent:
  `RF.AMFn`, with `RF.atomClosure_AMFn` (the closure of a function with (AMF) has (AMFn);
  eodpsuw has (AMF), `eodpsuw_AMF` in `Results/WeightedInv.lean`; eodpsuw.t's failure
  `eodpsuw_t_not_AMF` is a removal that splits an atom);
* (Loc) only at the lone node behind a chance branch of probability `p ∈ (0, 1)`, i.e. on a
  tree with positive probabilities: `RF.LocPos`.

**Results.**
* `no_PContJ_IZPn_loneNode`: no function has (PContJ), (IZPn), (IOAci), (FIU), (AMFn), (ISTna),
  (MBF), (NSRdom) and the lone-node value (H3) `c ≤ R_f(U1)` in `L p` for `p ∈ (0, 1)`,
  `c > 0`.
* `no_PContJ_IZPn_LocPos_Norm`: the same with (H3) derived from (LocPos), (Norm), (Reindex),
  (Anon), (ULI).
* `eodpsuw_t_zeroReach_sharp`: eodpsuw.t has the lone-node value with `c = 1` (symbolic in `p`), and
  its values at `u2` before and after the deletion are both `0` (the (IZPn) instance of the
  proof holds); with `eodpsuw_t_IOAci`, `eodpsuw_t_NSRdom`, `eodpsuw_t_Norm`, `eodpsuw_t_Anon`, `eodpsuw_t_ULI`
  (`Results/Weighted.lean`), `eodpsuw_t_FIU` (`Results/ICT.lean`), `eodpsuw_t_ISTout`, `eodpsuw_t_MBF`,
  `eodpsuw_t_Reindex` (`Results/WeightedInv.lean`), `RF.atomClosure_AMFn` (with `eodpsuw_AMF`) and
  `RF.atomClosure_IZPn` (from (IZP) of eodpsuw, prototype p✓) this places eodpsuw.t on the (IZP)
  side of the trade-off.  (LocPos) for eodpsuw.t is prototype evidence only (no failure in
  2,822 instances: a complete-information node of the group in a tree with positive
  probabilities against the root of its subtree, odrsuw, odrsuw.t, eodpsuw, eodpsuw.t).  So
  eodpsuw.t fails (PContJ) at vanishing branches, and by the theorem every function with its
  other axioms must.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

/-- (IZPn) (IZP) for deletions that remove no nesting between two labels of one agent: the
pairs of nested labels with one owner are the same before and after -/
def IZPn : Prop :=
  R.InvariantUnder Responsibility.IZP IZP.bk fun _ _ _ S ag _ T T' _ =>
    ∀ pr : S.Y × S.Y, ag pr.1 = ag pr.2 → (pr ∈ T.nestPairs ↔ pr ∈ T'.nestPairs)

theorem IZPn_of_IZP (h : R.IZP) : R.IZPn := by
  intro I O _ S ag T T' hT hT' d ε _ G _ q
  exact h S ag hT hT' d ε G trivial q

/-- (ISTna) (IST) for chance and ambiguity nodes with one successor -/
def ISTna : Prop :=
  R.InvariantUnder Responsibility.IST IST.bk fun _ _ _ _ _ _ _ _ h =>
    ∀ l ∈ h.locals, l.2.2.label? = none

theorem ISTna_of_IST (h : R.IST) : R.ISTna := by
  intro I O _ S ag T T' hT hT' d ε _ G hc q
  exact h S ag hT hT' d ε G (fun l hl y hy => by rw [hc l hl] at hy; cases hy) q

/-- (LocPos) locality on trees with positive probabilities -/
def LocPos : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF → T.PosProb →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) (y : S.Y),
    p.subtree.label? = some y → ag y ∈ G → T.countLabel y = 1 →
      R.Rf S ag T ε G p = R.Rf S ag p.subtree ε G .here

/-- (AMFn) (AMF) for removals that remove no nesting between two labels of one agent -/
def AMFn : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' : GTree S O K}, T.WF → T'.WF →
    ∀ (h : Ctx (SigHom.id S) Responsibility.AMF T T') (ε : Event O) [DecidablePred ε]
    (G : Group I), (∀ pr : S.Y × S.Y, ag pr.1 = ag pr.2 → (pr ∈ T.nestPairs ↔ pr ∈ T'.nestPairs)) →
    ∀ q : Path T', q.subtree.isDecision = true →
    R.Rf S ag T' ε G q ≤ R.Rf S ag T ε G (h.back AMF.bk q)

theorem AMFn_of_AMF (h : R.AMF) : R.AMFn :=
  fun S ag _ _ hT hT' d ε _ G _ q hq => h S ag hT hT' d ε G q hq

theorem LocPos_of_Loc (h : R.Loc) : R.LocPos :=
  fun S ag T hT _ ε _ G p y hy hG hc => h S ag T hT ε G p y hy hG hc

/-- the atom closure of a function with (IZP) has (IZPn): the unions of atoms are the same
before and after such a deletion -/
theorem atomClosure_IZPn (hR : R.IZP) : R.atomClosure.IZPn := by
  intro I O _ S ag T T' hT hT' d ε _ G hc q
  have hA : atomSets ag T' G = atomSets ag T G := by
    unfold atomSets
    refine Finset.filter_congr fun M _ => ?_
    constructor
    · intro h pr hpr he
      exact h pr ((hc pr he).1 hpr) he
    · intro h pr hpr he
      exact h pr ((hc pr he).2 hpr) he
  have e := fun M => hR S (agFict ag M) hT hT' d ε {none} trivial q
  refine ⟨fun ho => ?_, fun hd => ?_⟩
  · exact Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T' G⟩ hA fun M _ => (e M).1 ho
  · exact Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T' G⟩ hA fun M _ => (e M).2 hd

/-- the atom closure of a function with (AMF) has (AMFn) -/
theorem atomClosure_AMFn (hR : R.AMF) : R.atomClosure.AMFn := by
  intro I O _ S ag T T' hT hT' d ε _ G hc q hq
  have hA : atomSets ag T' G = atomSets ag T G := by
    unfold atomSets
    refine Finset.filter_congr fun M _ => ?_
    constructor
    · intro h pr hpr he
      exact h pr ((hc pr he).1 hpr) he
    · intro h pr hpr he
      exact h pr ((hc pr he).2 hpr) he
  refine Finset.sup'_le ⟨∅, empty_mem_atomSets ag T' G⟩ _ fun M hM => ?_
  refine (hR S (agFict ag M) hT hT' d ε {none} q hq).trans ?_
  exact Finset.le_sup' (fun M => R.Rf S (agFict ag M) T ε {none} (d.back AMF.bk q)) (hA ▸ hM)

end RF

namespace Examples.ZeroReach

/-! ### (H4) with (NSRdom) and (IZPn) -/

theorem condIZPn : ∀ pr : Sg.Y × Sg.Y, ag pr.1 = ag pr.2 →
    (pr ∈ (T (0 : K)).nestPairs ↔ pr ∈ (D : GTree Sg (Fin 6) K).nestPairs) := by
  have e1 : (T (0 : K)).nestPairs = (T (0 : ℚ)).nestPairs := rfl
  have e2 : (D : GTree Sg (Fin 6) K).nestPairs = (D : GTree Sg (Fin 6) ℚ).nestPairs := rfl
  rw [e1, e2]
  decide +kernel

/-- every likelihood in the deleted tree vanishes, so the domination condition holds -/
theorem likeAt_D (H : Finset (Fin 2)) (σ τ : Profile Sg) (r : Res (D : GTree Sg (Fin 6) K)) (x : Path (D : GTree Sg (Fin 6) K)) :
    likeAt ag H MinProb.ε σ τ D r x = 0 :=
  like_eq_zero_of_safe ag H MinProb.ε σ τ x.subtree (r.restrict x) fun q hq _ hev =>
    safe (x.append q) (by rw [Path.subtree_append]; exact hq) ((Path.inEvent_append MinProb.ε x q).2 hev)

theorem domSafe_D (σ : Profile Sg) (q : Path (D : GTree Sg (Fin 6) K)) : DomSafe ag D MinProb.ε G σ q := by
  refine ⟨fun q' hq' _ => safe q' hq', fun H _ _ x _ y _ _ τ r => ?_⟩
  congr 1
  funext σ'
  rw [likeAt_D, likeAt_D]

theorem Rf_T0_le_zero_dom (R : RF K) (hZ : R.IZPn) (hM : R.MBF) (hN : R.NSRdom) :
    R.Rf Sg ag (T 0) MinProb.ε G (vu2 0) ≤ 0 := by
  have e := (hZ Sg ag wfT0 wfD dIZP MinProb.ε G condIZPn vu2D).2 rfl
  rw [back_vu2D] at e
  rw [← e]
  obtain ⟨σ, q, hq, hf, hle⟩ := hM Sg ag D wfD MinProb.ε G vu2D rfl
  refine hle.trans (le_of_eq ?_)
  refine hN Sg ag D wfD MinProb.ε G complete σ _ (by rw [Path.subtree_append]; exact hq) ?_
    (domSafe_D σ _)
  rw [Path.follows_append]
  exact (Bool.and_eq_true _ _).mpr ⟨follows_vu2D σ, hf⟩

/-! ### (H3) with (ISTna) -/

theorem condISTna (p : K) : ∀ l ∈ (dIST p).locals, l.2.2.label? = none := by
  rw [locals_dIST]
  simp [IST.label?]

theorem nestV (p : K) : (V p).nestPairs = [] := rfl
theorem nestV' (p : K) : (V' p).nestPairs = [] := rfl

theorem condAMFn (p : K) : ∀ pr : Sg.Y × Sg.Y, ag pr.1 = ag pr.2 →
    (pr ∈ (V p).nestPairs ↔ pr ∈ (V' p).nestPairs) := by
  intro pr _
  rw [nestV, nestV']

theorem Rf_T_ge' (R : RF K) (hIOAci : R.IOAci) (hF : R.FIU) (hA : R.AMFn) (hS : R.ISTna) (c : K)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (L p) MinProb.ε G (vU1L p))
    (p : K) (hp0 : 0 < p) (hp1 : p < 1) : c ≤ R.Rf Sg ag (T p) MinProb.ε G (vu2 p) := by
  have h0 : 0 ≤ p := hp0.le
  have h1 : p ≤ 1 := hp1.le
  have e1 := (hIOAci Sg ag (wfT p h0 h1) (wfV p h0 h1) (dIOAci p) MinProb.ε G (condIOAci p) (vu2V p)).2 rfl
  rw [back_vu2V] at e1
  have e2 := hF Sg ag (V p) (wfV p h0 h1) MinProb.ε 0 (some 0) (vu2V p) (vU1V p) rfl rfl rfl
  have e3 := hA Sg ag (wfV p h0 h1) (wfV' p h0 h1) (dAMF p) MinProb.ε G (condAMFn p) (vU1V' p) rfl
  rw [back_vU1V'] at e3
  have e4 := (hS Sg ag (wfV' p h0 h1) (wfL p h0 h1) (dIST p) MinProb.ε G (condISTna p) (vU1L p)).2 rfl
  rw [back_vU1L] at e4
  calc c ≤ R.Rf Sg ag (L p) MinProb.ε G (vU1L p) := hL p hp0 hp1
    _ = R.Rf Sg ag (V' p) MinProb.ε G (vU1V' p) := e4
    _ ≤ R.Rf Sg ag (V p) MinProb.ε G (vU1V p) := e3
    _ = R.Rf Sg ag (V p) MinProb.ε G (vu2V p) := e2.symm
    _ = R.Rf Sg ag (T p) MinProb.ε G (vu2 p) := e1

/-! ### The lone-node value from (LocPos) and (Norm) -/

theorem posL (p : K) (hp0 : 0 < p) (hp1 : p < 1) : (L p).PosProb := by
  have h2 : 0 < 1 - p := by linarith
  show (L p).posB = true
  simp [L, GTree.posB, Ix.elems, List.finRange_succ, pv, hp0, h2, U1]

theorem lone_of_LocPos (R : RF K) (hLoc : R.LocPos) (c : K) (hU : c ≤ R.Rf Sg ag U1 MinProb.ε G .here)
    (p : K) (hp0 : 0 < p) (hp1 : p < 1) : c ≤ R.Rf Sg ag (L p) MinProb.ε G (vU1L p) := by
  rw [hLoc Sg ag (L p) (wfL p hp0.le hp1.le) (posL p hp0 hp1) MinProb.ε G (vU1L p) (some 0) rfl
    (by decide) (countL_i p)]
  exact hU

open Cumulation.NormDet in
theorem cond2n : ∀ pr : MinProb.Sg.Y × MinProb.Sg.Y, MinProb.ag pr.1 = MinProb.ag pr.2 →
    (pr ∈ (T1 (K := K)).nestPairs ↔ pr ∈ (T2 (K := K)).nestPairs) := by
  have e1 : (T1 (K := K)).nestPairs = (T1 (K := ℚ)).nestPairs := rfl
  have e2 : (T2 (K := K)).nestPairs = (T2 (K := ℚ)).nestPairs := rfl
  rw [e1, e2]
  decide +kernel

open Cumulation.NormDet in
theorem cond3na : ∀ l ∈ (h3 (K := K)).locals, l.2.2.label? = none := by
  intro l hl
  have : h3.locals =
      [⟨_, _, IST.chn (fun i => ![(1 : K) - 0, 0] (e0 (some i))) (GTree.outcome (S := MinProb.Sg) 2)⟩,
        ⟨_, _, IST.chn (fun i => ![(1 : K) - 1, 1] (e1 (some i))) (GTree.outcome (S := MinProb.Sg) 5)⟩] := rfl
  rw [this] at hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> rfl

open Cumulation.NormDet in
/-- (Norm) carried to `U1` with (Reindex), (IZPn), (ISTna), (Anon), (ULI) -/
theorem Rf_U1_of_Norm' (R : RF K) (hN : R.Norm) (hRe : R.Reindex) (hZ : R.IZPn) (hS : R.ISTna)
    (hAn : R.Anon) (hU : R.ULI) : R.Rf Sg ag U1 MinProb.ε G .here = 1 := by
  have e1 : R.Rf MinProb.Sg MinProb.ag T1 MinProb.ε MinProb.G .here =
      R.Rf MinProb.Sg MinProb.ag (MinProb.TK 0 1) MinProb.ε MinProb.G .here :=
    (hRe MinProb.Sg MinProb.ag wf0 wf1 h1 MinProb.ε MinProb.G trivial .here).2 rfl
  have e2 : R.Rf MinProb.Sg MinProb.ag T2 MinProb.ε MinProb.G .here =
      R.Rf MinProb.Sg MinProb.ag T1 MinProb.ε MinProb.G .here :=
    (hZ MinProb.Sg MinProb.ag wf1 wf2 h2 MinProb.ε MinProb.G cond2n .here).2 rfl
  have e3 : R.Rf MinProb.Sg MinProb.ag T3 MinProb.ε MinProb.G .here =
      R.Rf MinProb.Sg MinProb.ag T2 MinProb.ε MinProb.G .here :=
    (hS MinProb.Sg MinProb.ag wf2 wf3 h3 MinProb.ε MinProb.G cond3na .here).2 rfl
  have e4 := (hAn MinProb.Sg MinProb.ag T3 wf3 MinProb.ε MinProb.G f f_inj .here).2
  rw [image_G] at e4
  have e5 : R.Rf Sg ag (T3.relabel φ5) MinProb.ε G .here =
      R.Rf MinProb.Sg (f ∘ MinProb.ag) T3 MinProb.ε G .here :=
    (hU MinProb.Sg (.opt (.fin 0)) (f ∘ MinProb.ag) ag (fun _ => rfl) T3 wf3 MinProb.ε G .here).2
  rw [R.Rf_cast ag MinProb.ε G T3_relabel .here, Path.cast_here] at e5
  exact e5.trans (e4.trans (e3.trans (e2.trans (e1.trans hN.1))))

end Examples.ZeroReach

open Examples Examples.ZeroReach in
/-- **The trade-off, with eodpsuw.t's axioms.**  No responsibility function has (PContJ),
(IZPn), (IOAci), (FIU), (AMFn), (ISTna), (MBF), (NSRdom) and the lone-node value (H3): a decision
node behind a chance branch of probability `p ∈ (0, 1)`, with one surely harmful and one surely
safe action, carries forward responsibility at least `c > 0`. -/
theorem no_PContJ_IZPn_loneNode (R : RF K) (hP : R.PContJ) (hZ : R.IZPn) (hIOAci : R.IOAci) (hF : R.FIU)
    (hA : R.AMFn) (hS : R.ISTna) (hM : R.MBF) (hN : R.NSRdom) (c : K) (hc : 0 < c)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (L p) MinProb.ε G (vU1L p)) : False :=
  no_PContJ_IZP_of_values R hP c hc (Rf_T_ge' R hIOAci hF hA hS c hL) (Rf_T0_le_zero_dom R hZ hM hN)

open Examples Examples.ZeroReach in
/-- **The headline, with eodpsuw.t's axioms.**  No responsibility function satisfies (PContJ),
(IZPn), (IOAci), (FIU), (AMFn), (ISTna), (MBF), (NSRdom), (LocPos), (Norm), (Reindex), (Anon)
and (ULI). -/
theorem no_PContJ_IZPn_LocPos_Norm (R : RF K) (hP : R.PContJ) (hZ : R.IZPn) (hIOAci : R.IOAci)
    (hF : R.FIU) (hA : R.AMFn) (hS : R.ISTna) (hM : R.MBF) (hN : R.NSRdom) (hLoc : R.LocPos)
    (hNorm : R.Norm) (hRe : R.Reindex) (hAn : R.Anon) (hU : R.ULI) : False :=
  no_PContJ_IZPn_loneNode R hP hZ hIOAci hF hA hS hM hN 1 one_pos
    (lone_of_LocPos R hLoc 1 (Rf_U1_of_Norm' R hNorm hRe hZ hS hAn hU).ge)

/-- the strengthening: the old headline follows -/
theorem no_PContJ_IZP_Loc_Norm' (R : RF K) (hP : R.PContJ) (hZ : R.IZP) (hIOAci : R.IOAci) (hF : R.FIU)
    (hA : R.AMF) (hS : R.IST) (hM : R.MBF) (hN : R.NSR) (hLoc : R.Loc) (hNorm : R.Norm)
    (hRe : R.Reindex) (hAn : R.Anon) (hU : R.ULI) : False :=
  no_PContJ_IZPn_LocPos_Norm R hP (R.IZPn_of_IZP hZ) hIOAci hF (R.AMFn_of_AMF hA) (R.ISTna_of_IST hS) hM
    (R.NSR_NSRdom hN) (R.LocPos_of_Loc hLoc) hNorm hRe hAn hU

/-! ### eodpsuw.t on the zero-reach tree -/

namespace Examples.ZeroReach

theorem ncsL (p : K) : (L p).noChanceSplit = true := rfl

/-- the lone-node value of eodpsuw.t: `1` for every `p ∈ (0, 1)` (one label, so eodpsuw.t is
eodpsuw; no chance split, so eodpsuw is odrsuw) -/
theorem one_le_eodpsuw_t_L (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 ≤ (eodpsuw_t ℚ).Rf Sg ag (L p) MinProb.ε G (vU1L p) := by
  unfold eodpsuw_t
  rw [RF.atomClosure_Rf_card _ eodpsuw_ownOnly (eodpsuw_tame _) ag (L p) MinProb.ε labels_card (vU1L p),
    (eodpsuw_eq_odrsuw_of_noChanceSplit Sg ag (L p) (wfL p hp0.le hp1.le) (ncsL p) MinProb.ε G _).2]
  exact one_le_Rf_odrsuw_L p hp0

theorem eodpsuw_t_zeroReach_zero : (eodpsuw_t ℚ).Rf Sg ag (T 0) MinProb.ε G (vu2 0) = 0 := by decide +kernel
theorem eodpsuw_t_zeroReach_D : (eodpsuw_t ℚ).Rf Sg ag D MinProb.ε G vu2D = 0 := by decide +kernel

end Examples.ZeroReach

open Examples Examples.ZeroReach in
/-- **Sharpness for eodpsuw.t**: it has the lone-node value with `c = 1`, the (IZPn) instance of
the proof (the values at `u2` before and after the deletion agree), (IOAci), (NSRdom), (Norm),
(Anon), (ULI); its (FIU), (ISTout) ⇒ (ISTna), (MBF), (Reindex) are in `Results/ICT.lean` and
`Results/WeightedInv.lean`; (AMFn) follows from (AMF) of eodpsuw (`eodpsuw_AMF`) and (IZPn) from
(IZP) of eodpsuw (prototype) by the closure lemmas -/
theorem eodpsuw_t_zeroReach_sharp :
    (∀ p : ℚ, 0 < p → p < 1 → 1 ≤ (eodpsuw_t ℚ).Rf Sg ag (L p) MinProb.ε G (vU1L p)) ∧
      (eodpsuw_t ℚ).Rf Sg ag (T 0) MinProb.ε G (vu2 0) = (eodpsuw_t ℚ).Rf Sg ag D MinProb.ε G vu2D ∧
      (eodpsuw_t ℚ).IOAci ∧ (eodpsuw_t ℚ).NSRdom ∧ (eodpsuw_t ℚ).Norm ∧ (eodpsuw_t ℚ).Anon ∧ (eodpsuw_t ℚ).ULI ∧
      ((eodpsuw (ownerInfos ℚ)).IZP → (eodpsuw_t ℚ).IZPn) ∧ ((eodpsuw (ownerInfos ℚ)).AMF → (eodpsuw_t ℚ).AMFn) :=
  ⟨one_le_eodpsuw_t_L, eodpsuw_t_zeroReach_zero.trans eodpsuw_t_zeroReach_D.symm, eodpsuw_t_IOAci, eodpsuw_t_NSRdom,
    eodpsuw_t_Norm, eodpsuw_t_Anon, eodpsuw_t_ULI, fun h => RF.atomClosure_IZPn _ h, fun h => RF.atomClosure_AMFn _ h⟩

end Responsibility

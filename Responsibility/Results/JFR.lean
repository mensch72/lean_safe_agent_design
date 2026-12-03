import Responsibility.Results.Atom_odrspuw
import Responsibility.Results.B6nrv
import Responsibility.Results.Interior
import Responsibility.Results.ClosureInstances

/-!
# (JFR) joint factual responsibility

(JFR): in Rock throwing (Fig. 1(b): `j` throws or not, then `i`, not seeing `j`'s choice,
throws or not; the window breaks iff someone threw), at the outcome where both threw, the pair
`{i, j}` has backward responsibility exactly `1`.  With (GSM) and (MFR) the pair has at least
`1` (`JFR_iff_le`), so the axiom says "at most `1`": the pair broke one window, and its two
throws should not be counted twice.

odrsuw.t (`odrsuw_t`) has the chain, (GSM), (IGC⁻), (ASM), (IND) and (NSR) version (b) but charges
the pair `2` (`odrsuw_t_not_JFR`); odrspuw.t (`odrspuw_t`) has (JFR) and all of these except (IND)
(`odrspuw_t_chain_GSM_IGCminus_ASM_NSRdom_JFR`, `odrspuw_t_not_IND`).

**No impossibility.**  Every one of these axioms, and the eight example axioms, is of one of
four kinds: an equality between two values ((IND), (IGC⁻), (IOAci), (IATdec), (OCon), (Relabel),
(Anon), (ULI)), an inequality between two values ((GSM), (ASM)), a value `0` ((NSR) version
(b), part of (Norm)), or a value `1` ((CFR), (MFR), (UFR), (NWT), …).  All four kinds survive
the pointwise application of a monotone map `f : ℚ → ℚ` with `f 0 = 0` and `f 1 = 1`
(`RF.map`, `RF.map_IND`, …).  The cap `x ↦ min x 1` is such a map and sends odrsuw.t's `2` to
`1`.  So `odrsuw_t.cap = min(odrsuw.t, 1)` has the chain, (GSM), (IGC⁻), (ASM), (IND), (NSR)
version (b), the eight example axioms and (JFR)
(`odrsuw_tv_chain_GSM_IGCminus_ASM_IND_NSRdom_JFR`).

The witness is degenerate (no group is ever charged more than `1`; Hesitation I gives
`1` after passing twice instead of odrsuw.t's `2 − p`), but it settles the question: no
impossibility theorem can derive a contradiction from (JFR) with these axioms, because none
of them forces a value above `1` anywhere.  An impossibility would need an axiom that forces
values above `1` (an additivity or a strict-monotonicity axiom such as (MAR) or (GSA) in the
`≥` direction), or one that is not preserved by monotone maps.

**A non-degenerate candidate (prototype only, `prototype/lp_jfr.py`).**  The maximum of
odrspuw.t over the (IND) class of the tree (all splittings of its (IND) normal form; forward
part that of odrspuw.t) lies between odrspuw.t and odrsuw.t, keeps odrsuw.t's sums (Hesitation
I: `2 − p`; the `odrspuw_not_IND` witness: `3/2` before and after the merger), gives the pair in
Rock throwing `1` (its class is the tree itself), and showed no failure of (GSM), (IND), (IOAci),
(IAT), (CAM), (PAM), (AMF), (MBF), (NRV), (FIU), (IGC⁻), (ASM), (NSR) (b) or the example
axioms with (JFR), (MAR), (OPR) on 800 random and targeted trees.  odrspuw.t on the normal
form instead fails (IAT): pulling an ambiguity node before the inner node destroys the (IND)
redex.  The integer program (same script) is feasible also with the lower bound `R ≥` odrspuw.t
on all 1048 trees of its family.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

open Examples

variable (R : RF K)

/-- (JFR) joint factual responsibility: in Rock throwing, both threw, the pair `{i, j}` has
backward responsibility `1` -/
def JFR {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) : Prop :=
  R.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gij Throw.v6K = 1

/-- with (GSM) and (MFR), (JFR) says that the pair has at most `1` -/
theorem JFR_iff_le (hG : R.GSM) (hM : R.MFR) :
    R.JFR ↔ R.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gij Throw.v6K ≤ 1 := by
  have h1 : 1 ≤ R.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gij Throw.v6K := by
    have := (hG Throw.Sg Throw.ag Throw.TK Throw.wfK Throw.ε Throw.Gi Throw.Gij
      (by decide) Throw.v6K).1
    rw [RF.MFR] at hM
    rw [hM] at this
    exact this
  exact ⟨fun h => h.le, fun h => le_antisymm h h1⟩

/-! ### Pointwise maps -/

/-- apply `f` to every value -/
def map {K : Type} (R : RF K) (f : K → K) : RF K where
  Rb S ag T ε _ G p := f (R.Rb S ag T ε G p)
  Rf S ag T ε _ G p := f (R.Rf S ag T ε G p)

/-- the cap at `1` -/
abbrev cap {K : Type} [Field K] [LinearOrder K] (R : RF K) : RF K := R.map fun x => min x 1

variable (f : K → K)

theorem map_InvariantUnder {L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type}
    {bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t}
    {cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop}
    (h : R.InvariantUnder L bk cond) : (R.map f).InvariantUnder L bk cond := by
  intro I O _ S ag T T' hT hT' d ε _ G hc q
  obtain ⟨h1, h2⟩ := h S ag hT hT' d ε G hc q
  exact ⟨fun ho => congrArg f (h1 ho), fun hd => congrArg f (h2 hd)⟩

theorem map_IOAci (h : R.IOAci) : (R.map f).IOAci := R.map_InvariantUnder f h

theorem map_IATdec (h : R.IATdec) : (R.map f).IATdec := by
  intro I O _ S ι κ ag T T' hT hT' d ε _ G hc q
  obtain ⟨h1, h2⟩ := h S ι κ ag hT hT' d ε G hc q
  exact ⟨fun ho => congrArg f (h1 ho), fun hd => congrArg f (h2 hd)⟩

theorem map_IND (h : R.IND) : (R.map f).IND := by
  intro I O _ S y' ι ag T T' hT hT' d ε _ G hag c1 c2 c3 c4 c5 q
  obtain ⟨h1, h2⟩ := h S y' ι ag hT hT' d ε G hag c1 c2 c3 c4 c5 q
  exact ⟨fun ho => congrArg f (h1 ho), fun hd hn => congrArg f (h2 hd hn)⟩

theorem map_Anon (h : R.Anon) : (R.map f).Anon := by
  intro I I' O _ _ S ag T hT ε _ G g hg p
  obtain ⟨h1, h2⟩ := h S ag T hT ε G g hg p
  exact ⟨congrArg f h1, congrArg f h2⟩

theorem map_Relabel (h : R.Relabel) : (R.map f).Relabel := by
  intro I O _ S S' φ hφ ag ag' hag T hT ε _ G q
  obtain ⟨h1, h2⟩ := h S S' φ hφ ag ag' hag T hT ε G q
  exact ⟨congrArg f h1, congrArg f h2⟩

theorem map_OCon (h : R.OCon) : (R.map f).OCon := by
  intro I O O' _ S ag T hT ε _ ε' _ g hg G q
  obtain ⟨h1, h2⟩ := h S ag T hT ε ε' g hg G q
  exact ⟨congrArg f h1, congrArg f h2⟩

theorem map_ULI (h : R.ULI) : (R.map f).ULI := by
  intro I O _ S ι ag ag' hag T hT ε _ G q
  obtain ⟨h1, h2⟩ := h S ι ag ag' hag T hT ε G q
  exact ⟨congrArg f h1, congrArg f h2⟩

theorem map_IGCminus (h : R.IGCminus) : (R.map f).IGCminus := by
  intro I O _ S ag T hT ε _ G i i' hi hi' hn p
  obtain ⟨h1, h2⟩ := h S ag T hT ε G i i' hi hi' hn p
  exact ⟨congrArg f h1, congrArg f h2⟩

theorem map_IGC (h : R.IGC) : (R.map f).IGC := by
  intro I O _ S ag T hT ε _ G i i' hi hi' p
  obtain ⟨h1, h2⟩ := h S ag T hT ε G i i' hi hi' p
  exact ⟨congrArg f h1, congrArg f h2⟩

theorem map_GSM (hf : Monotone f) (h : R.GSM) : (R.map f).GSM := by
  intro I O _ S ag T hT ε _ G G' hGG p
  obtain ⟨h1, h2⟩ := h S ag T hT ε G G' hGG p
  exact ⟨hf h1, hf h2⟩

theorem map_ASM (hf : Monotone f) (h : R.ASM) : (R.map f).ASM := by
  intro I O _ S ag T hT ε _ G i i' hi hi' p
  obtain ⟨h1, h2⟩ := h S ag T hT ε G i i' hi hi' p
  exact ⟨hf h1, hf h2⟩

theorem map_NSRdom (h0 : f 0 = 0) (h : R.NSRdom) : (R.map f).NSRdom := by
  intro I O _ S ag T hT ε _ G hc σ q hq hfq hd
  show f (R.Rb S ag T ε G q) = 0
  rw [h S ag T hT ε G hc σ q hq hfq hd, h0]

theorem map_NSR (h0 : f 0 = 0) (h : R.NSR) : (R.map f).NSR := by
  intro I O _ S ag T hT ε _ G hc σ hs q hq hfq
  show f (R.Rb S ag T ε G q) = 0
  rw [h S ag T hT ε G hc σ hs q hq hfq, h0]

/-! Further axioms that every monotone map with `f 0 = 0` keeps (not needed for the main
theorem; they show that an impossibility with (JFR) must use an axiom outside this class). -/

theorem map_FIU (h : R.FIU) : (R.map f).FIU := by
  intro I O _ S ag T hT ε _ i y p q hp hq hi
  exact congrArg f (h S ag T hT ε i y p q hp hq hi)

theorem map_BIL (h : R.BIL) : (R.map f).BIL := by
  intro I O _ S ag T hT ε _ G p q hp hq hd
  exact congrArg f (h S ag T hT ε G p q hp hq hd)

theorem map_CAM (hf : Monotone f) (h : R.CAM) : (R.map f).CAM := by
  intro I O _ S ι ag y T T' hT hT' d ε _ G q h1 h2 h3 h4
  exact hf (h S ι ag y hT hT' d ε G q h1 h2 h3 h4)

theorem map_PAM (hf : Monotone f) (h : R.PAM) : (R.map f).PAM := by
  intro I O _ S ι ag y T T' hT hT' d ε _ G q h1 h2 h3 h4 r hr
  exact hf (h S ι ag y hT hT' d ε G q h1 h2 h3 h4 r hr)

theorem map_AMF (hf : Monotone f) (h : R.AMF) : (R.map f).AMF := by
  intro I O _ S ag T T' hT hT' d ε _ G q hq
  exact hf (h S ag hT hT' d ε G q hq)

theorem map_MBF (hf : Monotone f) (h : R.MBF) : (R.map f).MBF := by
  intro I O _ S ag T hT ε _ G p hp
  obtain ⟨σ, q, h1, h2, h3⟩ := h S ag T hT ε G p hp
  exact ⟨σ, q, h1, h2, hf h3⟩

theorem map_NUR (h0 : f 0 = 0) (h : R.NUR) : (R.map f).NUR := by
  intro I O _ S ag T hT ε _ G
  obtain ⟨σ, hσ⟩ := h S ag T hT ε G
  exact ⟨σ, fun q hq hfq => by show f _ = 0; rw [hσ q hq hfq, h0]⟩

section examples
variable {f}
variable (h0 : f 0 = 0) (h1 : f 1 = 1)
include h1

theorem map_CFR (h : R.CFR) : (R.map f).CFR := by
  show f _ = 1
  rw [show R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v4K = 1 from h, h1]
theorem map_UFR (h : R.UFR) : (R.map f).UFR := by
  show f _ = 1
  rw [show R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v6K = 1 from h, h1]
theorem map_MFR (h : R.MFR) : (R.map f).MFR := by
  show f _ = 1
  rw [show R.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gi Throw.v6K = 1 from h, h1]
theorem map_NWT (h : R.NWT) : (R.map f).NWT := by
  show f _ = 1
  rw [show R.Rf Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v2K = 1 from h, h1]
theorem map_NUT (h : R.NUT) : (R.map f).NUT := by
  show f _ = 1
  rw [show R.Rf Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v1K = 1 from h, h1]
theorem map_NFT (h : R.NFT) : (R.map f).NFT := by
  show f _ = 1
  rw [show R.Rf Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gi Throw.v1K = 1 from h, h1]
theorem map_NUD (h : R.NUD) : (R.map f).NUD := by
  show f _ = 1
  rw [show R.Rf Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gi Throw.v2K = 1 from h, h1]
theorem map_JFR (h : R.JFR) : (R.map f).JFR := by
  show f _ = 1
  rw [show R.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gij Throw.v6K = 1 from h, h1]

include h0 in
theorem map_Norm (h : R.Norm) : (R.map f).Norm := by
  obtain ⟨ha, hb, hc⟩ := h
  exact ⟨by show f _ = 1; rw [ha, h1], by show f _ = 1; rw [hb, h1],
    by show f _ = 0; rw [hc, h0]⟩

end examples

theorem map_Chain (hf1 : f 1 = 1) (h : R.Chain) : (R.map f).Chain := by
  obtain ⟨hO, hRel, hI, hC, hA, hU, hIOAci⟩ := h
  exact ⟨R.map_OCon f hO, R.map_Relabel f hRel, R.map_IATdec f hI, R.map_CFR hf1 hC,
    R.map_Anon f hA, R.map_ULI f hU, R.map_IOAci f hIOAci⟩

/-! ### The cap -/

theorem cap_mono : Monotone fun x : K => min x 1 := fun _ _ h => min_le_min_right 1 h
theorem cap_zero : (fun x : K => min x 1) 0 = 0 := by norm_num
theorem cap_one : (fun x : K => min x 1) 1 = 1 := by norm_num

/-- the cap gives (JFR) as soon as the pair has at least `1` -/
theorem cap_JFR (h : 1 ≤ R.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gij Throw.v6K) :
    R.cap.JFR :=
  min_eq_right h

end RF

/-! ### odrsuw.t and odrspuw.t -/

/-- odrsuw.t charges the pair `2`, so it fails (JFR) -/
theorem odrsuw_t_not_JFR : ¬ (odrsuw_t ℚ).JFR := by
  intro h
  have h2 := Examples.Throw.odrsuw_t_throw_pair
  rw [RF.JFR] at h
  rw [h] at h2
  norm_num at h2

/-- odrspuw.t has (JFR) -/
theorem odrspuw_t_JFR : (odrspuw_t ℚ).JFR := Examples.Throw.odrspuw_t_throw_pair

/-- odrspuw.t: (JFR) with the chain, (GSM), (IGC⁻), (ASM), (NSR) version (b), but not (IND)
(`odrspuw_t_not_IND`) -/
theorem odrspuw_t_chain_GSM_IGCminus_ASM_NSRdom_JFR :
    (odrspuw_t ℚ).Chain ∧ (odrspuw_t ℚ).GSM ∧ (odrspuw_t ℚ).IGCminus ∧ (odrspuw_t ℚ).ASM ∧ (odrspuw_t ℚ).NSRdom ∧ (odrspuw_t ℚ).JFR :=
  ⟨odrspuw_t_chain, odrspuw_t_GSM, odrspuw_t_IGCminus, odrspuw_t_ASM, odrspuw_t_NSRdom, odrspuw_t_JFR⟩

/-! ### The capped odrsuw.t: (JFR) with (IND) -/

/-- `min(odrsuw.t, 1)` -/
abbrev odrsuw_tv (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K :=
  (odrsuw_t K).cap

theorem odrsuw_tv_chain : (odrsuw_tv ℚ).Chain := (odrsuw_t ℚ).map_Chain (fun x : ℚ => min x 1) RF.cap_one odrsuw_t_chain
theorem odrsuw_tv_GSM : (odrsuw_tv K).GSM := (odrsuw_t K).map_GSM (fun x : K => min x 1) RF.cap_mono odrsuw_t_GSM
theorem odrsuw_tv_IGCminus : (odrsuw_tv K).IGCminus := (odrsuw_t K).map_IGCminus (fun x : K => min x 1) odrsuw_t_IGCminus
theorem odrsuw_tv_ASM : (odrsuw_tv K).ASM := (odrsuw_t K).map_ASM (fun x : K => min x 1) RF.cap_mono odrsuw_t_ASM
theorem odrsuw_tv_IND : (odrsuw_tv K).IND := (odrsuw_t K).map_IND (fun x : K => min x 1) odrsuw_t_IND
theorem odrsuw_tv_NSRdom : (odrsuw_tv K).NSRdom := (odrsuw_t K).map_NSRdom (fun x : K => min x 1) RF.cap_zero odrsuw_t_NSRdom
theorem odrsuw_tv_JFR : (odrsuw_tv ℚ).JFR :=
  (odrsuw_t ℚ).cap_JFR (by rw [Examples.Throw.odrsuw_t_throw_pair]; norm_num)

theorem odrsuw_tv_Norm : (odrsuw_tv ℚ).Norm := (odrsuw_t ℚ).map_Norm RF.cap_zero RF.cap_one odrsuw_t_Norm
theorem odrsuw_tv_NWT : (odrsuw_tv ℚ).NWT := (odrsuw_t ℚ).map_NWT RF.cap_one odrsuw_t_NWT
theorem odrsuw_tv_NUT : (odrsuw_tv ℚ).NUT := (odrsuw_t ℚ).map_NUT RF.cap_one odrsuw_t_NUT
theorem odrsuw_tv_NFT : (odrsuw_tv ℚ).NFT := (odrsuw_t ℚ).map_NFT RF.cap_one odrsuw_t_NFT
theorem odrsuw_tv_NUD : (odrsuw_tv ℚ).NUD := (odrsuw_t ℚ).map_NUD RF.cap_one odrsuw_t_NUD
theorem odrsuw_tv_UFR : (odrsuw_tv ℚ).UFR := (odrsuw_t ℚ).map_UFR RF.cap_one odrsuw_t_UFR
theorem odrsuw_tv_MFR : (odrsuw_tv ℚ).MFR := (odrsuw_t ℚ).map_MFR RF.cap_one odrsuw_t_MFR
theorem odrsuw_tv_CFR : (odrsuw_tv ℚ).CFR := (odrsuw_t ℚ).map_CFR RF.cap_one odrsuw_t_CFR

-- `odrsuw_tv_chain_GSM_IGCminus_ASM_IND_NSRdom_JFR`: stated over every ordered field in `Results/ClaimsK.lean`

/-- … and the eight example axioms -/
theorem odrsuw_tv_examples :
    (odrsuw_tv ℚ).Norm ∧ (odrsuw_tv ℚ).NWT ∧ (odrsuw_tv ℚ).NUT ∧ (odrsuw_tv ℚ).NFT ∧ (odrsuw_tv ℚ).NUD ∧ (odrsuw_tv ℚ).UFR ∧
      (odrsuw_tv ℚ).MFR ∧ (odrsuw_tv ℚ).CFR :=
  ⟨odrsuw_tv_Norm, odrsuw_tv_NWT, odrsuw_tv_NUT, odrsuw_tv_NFT, odrsuw_tv_NUD, odrsuw_tv_UFR,
    odrsuw_tv_MFR, odrsuw_tv_CFR⟩

/-! ### Failures of the capped odrsuw.t (added at integration) -/

/-- `min(odrsuw.t, 1)` fails (IGC), by `no_chain_GSM_IGC_NSRdom` -/
theorem odrsuw_tv_not_IGC : ¬ (odrsuw_tv ℚ).IGC := fun h =>
  no_chain_GSM_IGC_NSRdom (odrsuw_tv ℚ) odrsuw_tv_chain odrsuw_tv_GSM h odrsuw_tv_NSRdom

/-- `min(odrsuw.t, 1)` fails (NSR), by `no_GSM_NSR` -/
theorem odrsuw_tv_not_NSR : ¬ (odrsuw_tv ℚ).NSR := fun h => by
  obtain ⟨hO, hRel, hI, hCFR, hA, hL, hIOAci⟩ := odrsuw_tv_chain
  exact no_GSM_NSR (odrsuw_tv ℚ) hO hRel hI hCFR hA hL hIOAci odrsuw_tv_GSM h

/-- `min(odrsuw.t, 1)` fails (NUR): the cap is `0` only where odrsuw.t is -/
theorem odrsuw_tv_not_NUR : ¬ (odrsuw_tv ℚ).NUR := fun h => odrsuw_t_not_NUR fun S ag T hT ε _ G => by
  obtain ⟨σ, hσ⟩ := h S ag T hT ε G
  refine ⟨σ, fun q hq hf => ?_⟩
  have h0 : min ((odrsuw_t ℚ).Rb S ag T ε G q) 1 = 0 := hσ q hq hf
  rcases min_choice ((odrsuw_t ℚ).Rb S ag T ε G q) 1 with e | e
  · rw [e] at h0; exact h0
  · rw [e] at h0; norm_num at h0

open NSRweak in
/-- `min(odrsuw.t, 1)` fails (NSR) version (c), on the witness of `odrsuw_g_not_NSRmin` -/
theorem odrsuw_tv_not_NSRmin : ¬ (odrsuw_tv ℚ).NSRmin := fun h => by
  have hz : min ((odrsuw_t ℚ).Rb Ex3.Sg Ex3.ag Ex3.T Ex3.ε Ex3.G Ex3.q) 1 = 0 :=
    h Ex3.Sg Ex3.ag Ex3.T Ex3.wf Ex3.ε Ex3.G Ex3.complete Ex3.σ Ex3.minSafe Ex3.q rfl Ex3.follows
  have h1 := Ex3.one_le_Rb_odrsuw_g.trans (odrsuw_g_le_odrsuw_t Ex3.Sg Ex3.ag Ex3.T Ex3.ε Ex3.G Ex3.q).1
  rw [min_eq_right h1] at hz
  norm_num at hz

/-! ### (JFR) for the other variants (added at integration, kernel computations)

The pair's value at `v6` is `1` for variants 0, 1, 2, the closure of 2, 6h, odrsuw.ck and
odrsuw.xky, and `2` for variants 3–8, the closures of 3–5 and the interiors of 6. -/

section values
open Examples.Throw

theorem clbodm_JFR : (clbodm ℚ).JFR := by unfold RF.JFR; decide +kernel
theorem lbods_JFR : (lbods ℚ).JFR := by unfold RF.JFR; decide +kernel
theorem quwods_JFR : (quwods (ownerInfos ℚ)).JFR := by unfold RF.JFR; decide +kernel
theorem quwods_g_JFR : (quwods (ownerInfos ℚ)).closure.JFR := by unfold RF.JFR; decide +kernel
theorem odrspuw_JFR : (odrspuw (ownerInfos ℚ)).JFR := by unfold RF.JFR; decide +kernel
theorem odrsuw_ck_JFR : (odrsuw_ck (K := ℚ)).JFR := by unfold RF.JFR; decide +kernel
theorem odrsuw_xky_JFR : (odrsuw_xky ℚ).JFR := by unfold RF.JFR; decide +kernel

theorem odquws_not_JFR : ¬ (odquws (ownerInfos ℚ)).JFR := by unfold RF.JFR; decide +kernel
theorem odquwns_not_JFR : ¬ (odquwns (ownerInfos ℚ)).JFR := by unfold RF.JFR; decide +kernel
theorem odqsuw_not_JFR : ¬ (odqsuw (ownerInfos ℚ)).JFR := by unfold RF.JFR; decide +kernel
theorem odrsuw_not_JFR : ¬ (odrsuw (ownerInfos ℚ)).JFR := by unfold RF.JFR; decide +kernel
theorem odrsuw_g_not_JFR : ¬ (odrsuw_g (ownerInfos ℚ)).JFR := by unfold RF.JFR; decide +kernel
theorem odrsuw_i_not_JFR : ¬ (odrsuw_i ℚ).JFR := by unfold RF.JFR; decide +kernel
theorem odquws_g_not_JFR : ¬ (odquws (ownerInfos ℚ)).closure.JFR := by unfold RF.JFR; decide +kernel
theorem odquwns_g_not_JFR : ¬ (odquwns (ownerInfos ℚ)).closure.JFR := by unfold RF.JFR; decide +kernel
theorem odqsuw_g_not_JFR : ¬ (odqsuw (ownerInfos ℚ)).closure.JFR := by unfold RF.JFR; decide +kernel
theorem odrsuw_o_not_JFR : ¬ (odrsuw_o (K := ℚ)).JFR := by unfold RF.JFR; decide +kernel
theorem odrsuw_l_not_JFR : ¬ (odrsuw_l (K := ℚ)).JFR := by unfold RF.JFR; decide +kernel

end values

end Responsibility

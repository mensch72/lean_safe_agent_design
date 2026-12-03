import Responsibility.Results.AtomMax
import Responsibility.Results.NRV
import Responsibility.Results.IOA_odrsuw
import Responsibility.Results.NURizp_odrsuw

/-!
# B6, the (NRV) form: the chain, (GSM), (IGC⁻), (IND), (NUR) and (NRV) are consistent

With full (IGC) the chain, (GSM), (IND), (NUR) and (NRV) are inconsistent
(`no_GSM_IGC_IND_NUR_NRV`, `Results/GSMlimit.lean`); with (UFR) in place of (NRV) the
impossibility needs full (IGC) (odrsuw.ck, `odrsuw_ck_chain_GSM_IGCminus_IND_NUR_UFR`,
`Results/AtomMax.lean`).  odrsuw.ck fails (NRV) (`odrsuw_ck_not_NRV` below, on
`Examples.ClimateAgent`).  This file shows that the (NRV) form fails with (IGC⁻) as well.

**A necessary condition.**  (NRV) and (GSM) give a group containing all agents a positive
value at every harmful outcome of a tree without ambiguity and chance whose event is not
certain; (NUR) for that group gives a profile with value `0` at its outcome, which is
therefore harmless, and by (GSM) all its subgroups have value `0` there.  So such a tree needs
a *clean* harmless outcome.  odrsuw.ck has none in some trees (`prototype/b6_nrv.py`, `t13`):
the correction of variant 6 picks, for an atom that cannot avoid risk, the plan with the
least variant-6 value, which can be a plan that makes harm certain.

**The witness `odrsuw_xky`** (three steps):
1. `odrsuw_x`: variant 6, cut to `0` for a group whose unavoidable variant-6 responsibility is
   positive (`RF.gate`; a group that can keep itself free of variant-6 responsibility keeps
   its variant-6 values, the others are charged nothing).  (NUR) by construction
   (`RF.gate_self_NUR`), and the invariance axioms transfer like those of the (NUR)
   correction.
2. `odrsuw_xk`: its atom maximum (`RF.atomMax`, as for odrsuw.ck): the chain, (GSM), (IGC⁻),
   (IND), (NUR), (UFR).
3. `odrsuw_xky`: the clean-safe augmentation.  A group with a *clean safe* strategy (all possible
   outcomes harmless and free of `odrsuw_xk`-responsibility; `odrsuw_xkw_clean_iff`) is charged `1` at
   every harmful outcome reached with positive probability (`RF.evPos`):
   `odrsuw_xky_b = max(odrsuw_xk_b, [clean safe] · 1_ε · [positive probability])`.  (NUR): play the
   clean safe strategy, or `odrsuw_xk`'s plan if there is none.  (GSM): a clean safe strategy
   extends to every larger group, the new atoms playing their `odrsuw_x`-free plans
   (`odrsuw_xkw_clean_mono`, the argument of `RF.atomMax_NUR`).  (IGC⁻), (Anon), (IND), (IOAci),
   (IATdec), (IsoInv): the clean-safe condition is the vanishing of an unavoidable
   responsibility and transfers like the correction (`RF.gate_*`, `RF.supB_*`, `RF.evInd_*`,
   `RF.evPos_*`, with the back maps keeping outcomes and positive probability).

**(NRV)** (`odrsuw_xky_NRV`): in a tree without ambiguity and chance whose event is not certain the
group of all agents has a clean safe strategy (`odrsuw_xkw_clean_all`).  The atoms that can keep
themselves free of variant-6 responsibility play such plans; such a plan never dooms a still
avoidable harm, since variant 6 charges at least `1` below an action after which harm is
certain at a node from which a harmless outcome is still reachable (`one_le_Rb_odrsuw_of_doom`: in
the scenario in which the others steer towards the harmless outcome the action raises the
least attainable likelihood from `0` to `1`).  The other atoms walk to a harmless outcome
(`exists_walk`), and the profile of the walk (`Path.toProfile`) allows only that outcome
(`Path.eq_of_follows_all`).  So the group of all agents is charged `1` at every harmful
outcome.

**Results.**
* `odrsuw_xky_chain_GSM_IGCminus_IND_NUR_NRV_UFR`: the chain, (GSM), (IGC⁻), (IND), (NUR), (NRV)
  and (UFR) hold for `odrsuw_xky`; `odrsuw_xky_chain_GSM_IGCminus_IND_NUR_NRV_paradigmatic` adds (MFR),
  (Norm), (NWT), (NUT), (NFT), (NUD) (kernel computations).  (OPR) and (MAR) are open, as for
  variant 6.
* `odrsuw_ck_not_NRV`: odrsuw.ck has a total void in `Examples.ClimateAgent`; `odrsuw_xky_v10`:
  `odrsuw_xky` charges the pair `1` there and each member `0`.

`odrsuw_xky` is a consistency witness, not a proposed measure: its group behaviour is degenerate
(single atoms only, as for odrsuw.ck), it charges nothing to a group that cannot keep itself
free of variant-6 responsibility (Climate: `0`), and the augmentation is a `0`/`1` indicator.
Prototype evidence (function `7mzq` in `prototype/b6_nrv.py`; the integer program with (IGC⁻)
in the ancestor reading in `prototype/lp_b6nrv.py`): findings in their docstrings.
-/

set_option linter.unusedSectionVars false

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {S : Sig} {O : Type}

/-! ### Outcomes along the back maps -/

section outc
variable {S' : Sig} {O' : Type}

/-- the outcome at the root of a tree -/
def GTree.out? : GTree S O K → Option O
  | .outcome o => some o
  | _ => none

theorem Path.outcome?_eq_out? {t : GTree S O K} (p : Path t) : p.outcome? = p.subtree.out? := by
  unfold Path.outcome?
  generalize p.subtree = u
  cases u <;> rfl

theorem GTree.out?_relabel (φ : SigHom S S') (t : GTree S O K) : (t.relabel φ).out? = t.out? := by
  cases t <;> rfl

theorem TIso.out?_eq {φ : SigHom S S'} {g : O → O'} :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (_ : TIso φ g t t'), t'.out? = t.out?.map g
  | _, _, .outcome _ => rfl
  | _, _, .decision _ _ => rfl
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance _ _ _ => rfl

theorem TIso.inEvent_back {φ : SigHom S S'} {g : O → O'} {T : GTree S O K} {T' : GTree S' O' K}
    (h : TIso φ g T T') (ε : Event O) [DecidablePred ε] (ε' : Event O') [DecidablePred ε']
    (hε : ∀ o, ε' (g o) ↔ ε o) (q : Path T') : q.inEvent ε' ↔ (h.back q).inEvent ε := by
  unfold Path.inEvent
  rw [Path.outcome?_eq_out?, Path.outcome?_eq_out?, (h.atPos q).out?_eq]
  constructor
  · rintro ⟨o', ho', he⟩
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 ho'
    exact ⟨o, ho, (hε o).1 he⟩
  · rintro ⟨o, ho, he⟩
    exact ⟨g o, by rw [ho]; rfl, (hε o).2 he⟩

variable {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type}
  (bk : ∀ {t : GTree S O K} {t' : GTree S' O K}, L t t' → Path t' → Path t)
  (hloc : ∀ {t : GTree S O K} {t' : GTree S' O K} (l : L t t') (q' : Path t'),
    (bk l q').outcome? = q'.outcome?)
include hloc

/-- a derivation whose local rewrites keep the outcomes keeps them -/
theorem Ctx.back_outcome? :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T') (q' : Path T'),
      (h.back bk q').outcome? = q'.outcome?
  | _, _, .outcome _, .here => rfl
  | _, _, .here l, q' => hloc l q'
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ hc, .cons (.dec b) q' => Ctx.back_outcome? (hc b) q'
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ hc, .cons (.amb i) q' => Ctx.back_outcome? (hc i) q'
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ hc, .cons (.chn i) q' => Ctx.back_outcome? (hc i) q'

theorem Ctx.inEvent_back (ε : Event O) [DecidablePred ε] {T : GTree S O K} {T' : GTree S' O K}
    (h : Ctx φ L T T') (q' : Path T') : (h.back bk q').inEvent ε ↔ q'.inEvent ε := by
  unfold Path.inEvent
  rw [Ctx.back_outcome? bk hloc h q']

end outc

theorem IOA.bk_outcome? {t t' : GTree S O K} (l : IOA t t') (q' : Path t') :
    (IOA.bk l q').outcome? = q'.outcome? := by
  cases l; cases q' with
  | here => rfl
  | cons s q => cases s; rfl

theorem IATdec.bk_outcome? {ι κ : Ix} {t t' : GTree (S.addLabel (.opt ι)) O K} (l : IATdec ι κ t t')
    (q' : Path t') : (IATdec.bk l q').outcome? = q'.outcome? := by
  cases l; cases q' with
  | here => rfl
  | cons s q =>
    cases s with
    | amb k =>
      cases q with
      | here => rfl
      | cons s q =>
        cases s with
        | dec a => cases a <;> rfl

theorem Path.outcome?_relabelBack {S' : Sig} (φ : SigHom S S') {t : GTree S O K}
    (q : Path (t.relabel φ)) : (q.relabelBack φ).outcome? = q.outcome? := by
  rw [Path.outcome?_eq_out?, Path.outcome?_eq_out?, Path.subtree_relabelBack φ q,
    GTree.out?_relabel]

theorem IND.bk_outcome? {y' : S.Y} {ι : Ix} {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t')
    (q' : Path t') : (IND.bk l q').outcome? = q'.outcome? := by
  cases l with
  | merge child' other =>
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | dec j =>
        cases j with
        | inl c => exact Path.outcome?_relabelBack _ q
        | inr i => exact Path.outcome?_relabelBack _ q

/-! ### Positions reached with positive probability -/

/-- every chance step on the path has positive probability -/
def Path.posProb {K : Type} [Field K] [LinearOrder K] : {t : GTree S O K} → Path t → Bool
  | _, .here => true
  | .decision _ _, .cons (.dec _) q => q.posProb
  | .ambiguity _ _, .cons (.amb _) q => q.posProb
  | .chance _ p _, .cons (.chn i) q => decide (0 < p i) && q.posProb

theorem Path.posProb_of_noUncertainty :
    ∀ {t : GTree S O K}, t.noUncertainty = true → ∀ q : Path t, q.posProb = true
  | _, _, .here => rfl
  | .decision _ _, h, .cons (.dec a) q =>
      Path.posProb_of_noUncertainty (GTree.noUncertainty_decision h a) q
  | .ambiguity _ _, h, .cons (.amb _) _ => by simp [GTree.noUncertainty] at h
  | .chance _ _ _, h, .cons (.chn _) _ => by simp [GTree.noUncertainty] at h

section posprob
variable {S' : Sig} {O' : Type}

theorem Path.posProb_relabelBack (φ : SigHom S S') :
    ∀ {t : GTree S O K} (q : Path (t.relabel φ)), (q.relabelBack φ).posProb = q.posProb
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision _ _, .cons (.dec _) q => Path.posProb_relabelBack φ q
  | .ambiguity _ _, .cons (.amb _) q => Path.posProb_relabelBack φ q
  | .chance _ _ _, .cons (.chn _) q => by
      exact congrArg (fun x => decide _ && x) (Path.posProb_relabelBack φ q)

theorem TIso.posProb_back {φ : SigHom S S'} {g : O → O'} :
    ∀ {t : GTree S O K} {t' : GTree S' O' K} (h : TIso φ g t t') (q : Path t'),
      (h.back q).posProb = q.posProb
  | _, _, .outcome _, .here => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec b) q => TIso.posProb_back (h b) q
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ h, .cons (.amb i) q => TIso.posProb_back (h i) q
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ h, .cons (.chn i) q => by
      exact congrArg (fun x => decide _ && x) (TIso.posProb_back (h i) q)

variable {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type}
  (bk : ∀ {t : GTree S O K} {t' : GTree S' O K}, L t t' → Path t' → Path t)
  (hloc : ∀ {t : GTree S O K} {t' : GTree S' O K} (l : L t t') (q' : Path t'),
    (bk l q').posProb = q'.posProb)
include hloc

theorem Ctx.back_posProb :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T') (q' : Path T'),
      (h.back bk q').posProb = q'.posProb
  | _, _, .outcome _, .here => rfl
  | _, _, .here l, q' => hloc l q'
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ hc, .cons (.dec b) q' => Ctx.back_posProb (hc b) q'
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ hc, .cons (.amb i) q' => Ctx.back_posProb (hc i) q'
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ hc, .cons (.chn i) q' => by
      exact congrArg (fun x => decide _ && x) (Ctx.back_posProb (hc i) q')

end posprob

theorem IOA.bk_posProb {t t' : GTree S O K} (l : IOA t t') (q' : Path t') :
    (IOA.bk l q').posProb = q'.posProb := by
  cases l; cases q' with
  | here => rfl
  | cons s q => cases s; rfl

theorem IATdec.bk_posProb {ι κ : Ix} {t t' : GTree (S.addLabel (.opt ι)) O K} (l : IATdec ι κ t t')
    (q' : Path t') : (IATdec.bk l q').posProb = q'.posProb := by
  cases l; cases q' with
  | here => rfl
  | cons s q =>
    cases s with
    | amb k =>
      cases q with
      | here => rfl
      | cons s q =>
        cases s with
        | dec a => cases a <;> rfl

theorem IND.bk_posProb {y' : S.Y} {ι : Ix} {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t')
    (q' : Path t') : (IND.bk l q').posProb = q'.posProb := by
  cases l with
  | merge child' other =>
    cases q' with
    | here => rfl
    | cons s q =>
      cases s with
      | dec j =>
        cases j with
        | inl c => exact Path.posProb_relabelBack _ q
        | inr i => exact Path.posProb_relabelBack _ q

/-! ### Three combinators -/

namespace RF

/-- the event indicator at outcome positions (backward), `0` forward -/
def evInd (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K where
  Rb _ _ _ ε _ _ p := if p.inEvent ε then 1 else 0
  Rf _ _ _ _ _ _ _ := 0

/-- the indicator of the event at outcome positions reached with positive probability -/
def evPos (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K where
  Rb _ _ _ ε _ _ p := if p.inEvent ε ∧ p.posProb = true then 1 else 0
  Rf _ _ _ _ _ _ _ := 0

/-- `R` with its backward part cut to `0` unless `C` has no unavoidable responsibility -/
def gate {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R C : RF K) : RF K where
  Rb S ag T ε _ G p := if C.unavoidable ag T ε G = 0 then R.Rb S ag T ε G p else 0
  Rf S ag T ε _ G p := R.Rf S ag T ε G p

/-- the maximum of the backward parts, with the forward part of `R` -/
def supB {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R R' : RF K) : RF K where
  Rb S ag T ε _ G p := max (R.Rb S ag T ε G p) (R'.Rb S ag T ε G p)
  Rf S ag T ε _ G p := R.Rf S ag T ε G p

section basic
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
  [DecidablePred ε] (G : Group I) (p : Path T)

theorem evInd_Rb : (evInd K).Rb S ag T ε G p = if p.inEvent ε then 1 else 0 := rfl

theorem evPos_Rb : (evPos K).Rb S ag T ε G p = if p.inEvent ε ∧ p.posProb = true then 1 else 0 := rfl

theorem gate_Rb (R C : RF K) : (R.gate C).Rb S ag T ε G p =
    if C.unavoidable ag T ε G = 0 then R.Rb S ag T ε G p else 0 := rfl

theorem gate_Rf (R C : RF K) : (R.gate C).Rf S ag T ε G p = R.Rf S ag T ε G p := rfl

theorem supB_Rb (R R' : RF K) : (R.supB R').Rb S ag T ε G p =
    max (R.Rb S ag T ε G p) (R'.Rb S ag T ε G p) := rfl

theorem supB_Rf (R R' : RF K) : (R.supB R').Rf S ag T ε G p = R.Rf S ag T ε G p := rfl

theorem evInd_Rb_nonneg : 0 ≤ (evInd K).Rb S ag T ε G p := by
  rw [evInd_Rb]; split_ifs <;> norm_num

theorem evInd_Rb_le_one : (evInd K).Rb S ag T ε G p ≤ 1 := by
  rw [evInd_Rb]; split_ifs <;> norm_num

end basic

/-! #### Renaming agents and merging members -/

theorem evInd_OwnOnly : (evInd K).OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' _ p; exact ⟨rfl, rfl⟩

theorem supB_OwnOnly {R R' : RF K} (hR : R.OwnOnly) (hR' : R'.OwnOnly) : (R.supB R').OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' hm p
  exact ⟨by rw [supB_Rb, supB_Rb, (hR S ag ag' T ε G G' hm p).1, (hR' S ag ag' T ε G G' hm p).1],
    (hR S ag ag' T ε G G' hm p).2⟩

theorem gate_OwnOnly {R C : RF K} (hR : R.OwnOnly) (hC : C.OwnOnly) : (R.gate C).OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' hm p
  exact ⟨by rw [gate_Rb, gate_Rb, (hR S ag ag' T ε G G' hm p).1,
      C.unavoidable_congr hC ag ag' T ε G G' hm], (hR S ag ag' T ε G G' hm p).2⟩

theorem supB_IGCminus {R R' : RF K} (hR : R.IGCminus) (hR' : R'.IGCminus) :
    (R.supB R').IGCminus := by
  intro I O _ S ag T hT ε _ G i i' hi hi' hn p
  exact ⟨by rw [supB_Rb, supB_Rb, (hR S ag T hT ε G i i' hi hi' hn p).1,
    (hR' S ag T hT ε G i i' hi hi' hn p).1], (hR S ag T hT ε G i i' hi hi' hn p).2⟩

theorem evInd_IGCminus : (evInd K).IGCminus := by
  intro I O _ S ag T _ ε _ G i i' _ _ _ p; exact ⟨rfl, rfl⟩

theorem gate_IGCminus {R C : RF K} (hR : R.IGCminus) (hC : C.IGCminus) : (R.gate C).IGCminus := by
  intro I O _ S ag T hT ε _ G i i' hi hi' hn p
  have hm := mem_replace_iff ag G hi hi'
  have hu : C.unavoidable (fun y => if ag y = i' then i else ag y) T ε G =
      C.unavoidable ag T ε G := by
    unfold unavoidable
    congr 1
    funext σ
    rw [← possibleOutcomes_congr ag (fun y => if ag y = i' then i else ag y) G G hm T σ]
    exact lmax_congr _ fun q _ => (hC S ag T hT ε G i i' hi hi' hn q).1
  exact ⟨by rw [gate_Rb, gate_Rb, hu, (hR S ag T hT ε G i i' hi hi' hn p).1],
    (hR S ag T hT ε G i i' hi hi' hn p).2⟩

theorem supB_Anon {R R' : RF K} (hR : R.Anon) (hR' : R'.Anon) : (R.supB R').Anon := by
  intro I I' O _ _ S ag T hT ε _ G f hf p
  exact ⟨by rw [supB_Rb, supB_Rb, (hR S ag T hT ε G f hf p).1, (hR' S ag T hT ε G f hf p).1],
    (hR S ag T hT ε G f hf p).2⟩

theorem evInd_Anon : (evInd K).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f _ p; exact ⟨rfl, rfl⟩

theorem gate_Anon {R C : RF K} (hR : R.Anon) (hC : C.Anon) : (R.gate C).Anon := by
  intro I I' O _ _ S ag T hT ε _ G f hf p
  have hm : ∀ y, (f ∘ ag) y ∈ G.image f ↔ ag y ∈ G := fun y =>
    ⟨fun h => by
      obtain ⟨b, hb, hfb⟩ := Finset.mem_image.mp h
      exact hf hfb ▸ hb,
     fun h => Finset.mem_image_of_mem f h⟩
  have hu : C.unavoidable (f ∘ ag) T ε (G.image f) = C.unavoidable ag T ε G := by
    unfold unavoidable
    congr 1
    funext σ
    rw [possibleOutcomes_congr (f ∘ ag) ag (G.image f) G hm T σ]
    exact lmax_congr _ fun q _ => (hC S ag T hT ε G f hf q).1
  exact ⟨by rw [gate_Rb, gate_Rb, hu, (hR S ag T hT ε G f hf p).1], (hR S ag T hT ε G f hf p).2⟩

/-! #### Local rewrites -/

theorem evInd_InvariantUnder (L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type)
    (bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t)
    (cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop)
    (hloc : ∀ {S : Sig} {O : Type} {t t' : GTree S O K} (l : L t t') (q' : Path t'),
      (bk l q').outcome? = q'.outcome?) :
    (evInd K).InvariantUnder L bk cond := by
  intro I O _ S ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evInd_Rb, evInd_Rb]
  exact if_congr (Ctx.inEvent_back bk hloc ε h q).symm rfl rfl

theorem supB_InvariantUnder {R R' : RF K} (L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type)
    (bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t)
    (cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop)
    (hR : R.InvariantUnder L bk cond) (hR' : R'.InvariantUnder L bk cond) :
    (R.supB R').InvariantUnder L bk cond := by
  intro I O _ S ag T T' hT hT' h ε _ G hc q
  exact ⟨fun hq => by rw [supB_Rb, supB_Rb, (hR S ag hT hT' h ε G hc q).1 hq,
    (hR' S ag hT hT' h ε G hc q).1 hq], fun hq => (hR S ag hT hT' h ε G hc q).2 hq⟩

theorem gate_InvariantUnder {R C : RF K} (L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type)
    (bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t)
    (cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop)
    (hR : R.InvariantUnder L bk cond) (hC : C.InvariantUnder L bk cond)
    (hc : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I)
      {T T' : GTree S O K}, T.WF → T'.WF → ∀ (h : Ctx (SigHom.id S) L T T'),
      cond I O S ag G T T' h → OutcomeCorr ag ag G (h.back bk)) :
    (R.gate C).InvariantUnder L bk cond := by
  intro I O _ S ag T T' hT hT' h ε _ G hcond q
  have hu : C.unavoidable ag T' ε G = C.unavoidable ag T ε G :=
    C.unavoidable_eq_of_corr ε (hc S ag G hT hT' h hcond)
      fun q' hq' => (hC S ag hT hT' h ε G hcond q').1 hq'
  exact ⟨fun hq => by rw [gate_Rb, gate_Rb, hu, (hR S ag hT hT' h ε G hcond q).1 hq],
    fun hq => (hR S ag hT hT' h ε G hcond q).2 hq⟩

theorem evInd_IOAci : (evInd K).IOAci := by
  intro I O _ S ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evInd_Rb, evInd_Rb]
  exact if_congr (Ctx.inEvent_back IOA.bk (fun l q' => IOA.bk_outcome? l q') ε h q).symm rfl rfl

theorem supB_IOAci {R R' : RF K} (hR : R.IOAci) (hR' : R'.IOAci) : (R.supB R').IOAci :=
  supB_InvariantUnder _ _ _ hR hR'

theorem gate_IOAci {R C : RF K} (hR : R.IOAci) (hC : C.IOAci) : (R.gate C).IOAci :=
  gate_InvariantUnder _ _ _ hR hC fun _S ag G _ _ _ _ h hcond =>
    Ctx.outcomeCorr (IOA.followSpec ag G) (fun _ => rfl) h (fun x hx => (hcond x hx).1)
      (fun _ _ _ => rfl) id (fun _ => rfl)

theorem evInd_IATdec : (evInd K).IATdec := by
  intro I O _ S ι κ ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evInd_Rb, evInd_Rb]
  have e := Ctx.inEvent_back (IATdec.bk (ι := ι) (κ := κ)) (fun l q' => IATdec.bk_outcome? l q') ε h q
  exact if_congr e.symm rfl rfl

theorem supB_IATdec {R R' : RF K} (hR : R.IATdec) (hR' : R'.IATdec) : (R.supB R').IATdec := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G hc q
  exact ⟨fun hq => by rw [supB_Rb, supB_Rb, (hR S ι κ ag hT hT' h ε G hc q).1 hq,
    (hR' S ι κ ag hT hT' h ε G hc q).1 hq], fun hq => (hR S ι κ ag hT hT' h ε G hc q).2 hq⟩

theorem gate_IATdec {R C : RF K} (hR : R.IATdec) (hC : C.IATdec) : (R.gate C).IATdec := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G hc q
  have hu : C.unavoidable ag T' ε G = C.unavoidable ag T ε G :=
    C.unavoidable_eq_of_corr ε
      (Ctx.outcomeCorr (IATdec.followSpec ag G) (fun _ => rfl) h (fun _ _ => trivial)
        (fun _ _ _ => rfl) id (fun _ => rfl))
      fun q' hq' => (hC S ι κ ag hT hT' h ε G hc q').1 hq'
  exact ⟨fun hq => by rw [gate_Rb, gate_Rb, hu, (hR S ι κ ag hT hT' h ε G hc q).1 hq],
    fun hq => (hR S ι κ ag hT hT' h ε G hc q).2 hq⟩

theorem evInd_IND : (evInd K).IND := by
  intro I O _ S y' ι ag T T' _ _ h ε _ G _ _ _ _ _ _ q
  refine ⟨fun _ => ?_, fun _ _ => rfl⟩
  rw [evInd_Rb, evInd_Rb]
  have e := Ctx.inEvent_back (IND.bk (y' := y') (ι := ι)) (fun l q' => IND.bk_outcome? l q') ε h q
  exact if_congr e.symm rfl rfl

theorem supB_IND {R R' : RF K} (hR : R.IND) (hR' : R'.IND) : (R.supB R').IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hy c1 c2 c3 c4 c5 q
  exact ⟨fun hq => by rw [supB_Rb, supB_Rb, (hR S y' ι ag hT hT' h ε G hy c1 c2 c3 c4 c5 q).1 hq,
    (hR' S y' ι ag hT hT' h ε G hy c1 c2 c3 c4 c5 q).1 hq],
    fun hq hl => (hR S y' ι ag hT hT' h ε G hy c1 c2 c3 c4 c5 q).2 hq hl⟩

theorem gate_IND {R C : RF K} (hR : R.IND) (hC : C.IND) : (R.gate C).IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hy hc1 hc2 hc3 hc4 hc5 q
  have hΦ : ∀ σ', ProfileAgrees (IND.φ y' ι) (IND.Φ y' ι) σ' T' := fun σ' z hz =>
    IND.Φ_of_ne σ' (fun e => (occ_iff_countLabel_ne_zero _ _).1 (e ▸ hz) hc4)
      (fun e => (occ_iff_countLabel_ne_zero _ _).1 (e ▸ hz) hc5)
  have hu : C.unavoidable (IND.ag' ag) T' ε G = C.unavoidable ag T ε G :=
    C.unavoidable_eq_of_corr ε
      (Ctx.outcomeCorr (IND.followSpec ag G hy) (IND.hag ag) h (fun _ _ => trivial) hΦ
        (IND.Ψ y' ι) (fun σ => IND.Φ_Ψ σ))
      fun q' hq' => (hC S y' ι ag hT hT' h ε G hy hc1 hc2 hc3 hc4 hc5 q').1 hq'
  exact ⟨fun hq => by
      rw [gate_Rb, gate_Rb, (hR S y' ι ag hT hT' h ε G hy hc1 hc2 hc3 hc4 hc5 q).1 hq]
      exact congrArg (fun x => if x = 0 then R.Rb _ ag T ε G (h.back IND.bk q) else 0) hu,
    fun hq hl => (hR S y' ι ag hT hT' h ε G hy hc1 hc2 hc3 hc4 hc5 q).2 hq hl⟩

/-! #### Tree isomorphisms -/

theorem evInd_IsoInv : (evInd K).IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  refine ⟨?_, rfl⟩
  rw [evInd_Rb, evInd_Rb]
  have e := h.inEvent_back ε ε' hε q
  exact if_congr e rfl rfl

theorem supB_IsoInv {R R' : RF K} (hR : R.IsoInv) (hR' : R'.IsoInv) : (R.supB R').IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  exact ⟨by rw [supB_Rb, supB_Rb, (hR S S' φ hf g ag ag' hag h hT ε ε' hε G q).1,
    (hR' S S' φ hf g ag ag' hag h hT ε ε' hε G q).1], (hR S S' φ hf g ag ag' hag h hT ε ε' hε G q).2⟩

theorem gate_IsoInv {R C : RF K} (hR : R.IsoInv) (hC : C.IsoInv) : (R.gate C).IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  refine ⟨?_, (hR S S' φ hf g ag ag' hag h hT ε ε' hε G q).2⟩
  rw [gate_Rb, gate_Rb, (hR S S' φ hf g ag ag' hag h hT ε ε' hε G q).1,
    C.unavoidable_eq_of_iso hf hag h ε ε' G fun q' => (hC S S' φ hf g ag ag' hag h hT ε ε' hε G q').1]

/-! #### The positive-probability indicator -/

theorem evPos_IGCminus : (evPos K).IGCminus := by
  intro I O _ S ag T _ ε _ G i i' _ _ _ p; exact ⟨rfl, rfl⟩

theorem evPos_Anon : (evPos K).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f _ p; exact ⟨rfl, rfl⟩

theorem evPos_IOAci : (evPos K).IOAci := by
  intro I O _ S ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evPos_Rb, evPos_Rb]
  exact if_congr (and_congr (Ctx.inEvent_back IOA.bk (fun l q' => IOA.bk_outcome? l q') ε h q).symm
    (by rw [Ctx.back_posProb IOA.bk (fun l q' => IOA.bk_posProb l q') h q])) rfl rfl

theorem evPos_IATdec : (evPos K).IATdec := by
  intro I O _ S ι κ ag T T' _ _ h ε _ G _ q
  refine ⟨fun _ => ?_, fun _ => rfl⟩
  rw [evPos_Rb, evPos_Rb]
  exact if_congr (and_congr
    (Ctx.inEvent_back (IATdec.bk (ι := ι) (κ := κ)) (fun l q' => IATdec.bk_outcome? l q') ε h q).symm
    (by rw [Ctx.back_posProb (IATdec.bk (ι := ι) (κ := κ)) (fun l q' => IATdec.bk_posProb l q') h q]))
    rfl rfl

theorem evPos_IND : (evPos K).IND := by
  intro I O _ S y' ι ag T T' _ _ h ε _ G _ _ _ _ _ _ q
  refine ⟨fun _ => ?_, fun _ _ => rfl⟩
  rw [evPos_Rb, evPos_Rb]
  exact if_congr (and_congr
    (Ctx.inEvent_back (IND.bk (y' := y') (ι := ι)) (fun l q' => IND.bk_outcome? l q') ε h q).symm
    (by rw [Ctx.back_posProb (IND.bk (y' := y') (ι := ι)) (fun l q' => IND.bk_posProb l q') h q]))
    rfl rfl

theorem evPos_IsoInv : (evPos K).IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  refine ⟨?_, rfl⟩
  rw [evPos_Rb, evPos_Rb]
  exact if_congr (and_congr (h.inEvent_back ε ε' hε q) (by rw [h.posProb_back q])) rfl rfl

end RF

namespace RF

/-- the gate of a nonnegative function by itself has (NUR): if nothing is unavoidable, a
strategy attaining the unavoidable responsibility is charged nothing; otherwise nothing is
charged at all -/
theorem gate_self_NUR (R : RF K) (hn : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
    0 ≤ R.Rb S ag T ε G p) : (R.gate R).NUR := by
  intro I O _ S ag T _ ε _ G
  by_cases hu : R.unavoidable ag T ε G = 0
  · obtain ⟨σ, hσ⟩ := exists_pmin_eq fun σ : Profile S =>
      lmax (fun q => R.Rb S ag T ε G q) (possibleOutcomes ag G T σ)
    refine ⟨σ, fun q hq hf => ?_⟩
    have h1 : R.Rb S ag T ε G q ≤ R.unavoidable ag T ε G := by
      unfold unavoidable
      rw [hσ]
      exact le_lmax _ (mem_possibleOutcomes hq hf)
    rw [hu] at h1
    simp only [gate_Rb, hu, ↓reduceIte]
    exact le_antisymm h1 (hn S ag T ε G q)
  · exact ⟨S.defaultProfile, fun q _ _ => by simp [gate_Rb, hu]⟩

end RF

/-! ### The gated variant 6 and its atom maximum -/

/-- variant 6, cut to `0` for groups that cannot keep themselves free of variant-6
responsibility (positive unavoidable responsibility) -/
abbrev odrsuw_x (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K := (odrsuw (ownerInfos K)).gate (odrsuw (ownerInfos K))

theorem odrsuw_x_Rb {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (odrsuw_x K).Rb S ag T ε G p = if (odrsuw (ownerInfos K)).unavoidable ag T ε G = 0 then
      (odrsuw (ownerInfos K)).Rb S ag T ε G p else 0 := rfl

theorem odrsuw_x_ownOnly : (odrsuw_x K).OwnOnly := RF.gate_OwnOnly odrsuw_ownOnly odrsuw_ownOnly

theorem odrsuw_x_occOnly : (odrsuw_x K).OccOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' hm p
  have e6 := odrsuw_occOnly S ag ag' T ε G G' hm p
  have hm' : ∀ y : (S.restrict T.decLabels).Y,
      (ag ∘ Subtype.val) y ∈ G ↔ (ag' ∘ Subtype.val) y ∈ G' := fun y => hm y.1 y.2
  have hc := RF.unavoidable_congr (odrsuw (ownerInfos K)) odrsuw_ownOnly _ _
    (T.restrictTo T.decLabels fun _ hz => hz) ε G G' hm'
  refine ⟨?_, e6.2⟩
  rw [odrsuw_x_Rb, odrsuw_x_Rb, e6.1, odrsuw_unavoidable_restrict S ag T ε G,
    odrsuw_unavoidable_restrict S ag' T ε G', hc]

theorem odrsuw_x_Rb_nonneg {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) : 0 ≤ (odrsuw_x K).Rb S ag T ε G p := by
  rw [odrsuw_x_Rb]
  split_ifs
  · exact (odrsuw_tame (ownerInfos K)).Rb_nonneg S ag T ε G p
  · exact le_rfl

theorem odrsuw_x_le_odrsuw {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (odrsuw_x K).Rb S ag T ε G p ≤ (odrsuw (ownerInfos K)).Rb S ag T ε G p := by
  rw [odrsuw_x_Rb]
  split_ifs
  · exact le_rfl
  · exact (odrsuw_tame (ownerInfos K)).Rb_nonneg S ag T ε G p

theorem odrsuw_x_tame : (odrsuw_x K).Tame where
  Rb_nonneg S ag T ε _ G p := odrsuw_x_Rb_nonneg S ag T ε G p
  Rf_nonneg S ag T ε _ G p := (odrsuw_tame (ownerInfos K)).Rf_nonneg S ag T ε G p
  Rb_empty S ag T ε _ p := le_antisymm
    ((odrsuw_x_le_odrsuw S ag T ε ∅ p).trans_eq ((odrsuw_tame (ownerInfos K)).Rb_empty S ag T ε p))
    (odrsuw_x_Rb_nonneg S ag T ε ∅ p)
  Rf_empty S ag T ε _ p := (odrsuw_tame (ownerInfos K)).Rf_empty S ag T ε p

theorem odrsuw_x_NUR : (odrsuw_x K).NUR :=
  RF.gate_self_NUR _ fun S ag T ε _ G p => (odrsuw_tame (ownerInfos K)).Rb_nonneg S ag T ε G p

theorem odrsuw_x_UFR : (odrsuw_x ℚ).UFR := by
  unfold RF.UFR
  rw [odrsuw_x_Rb, Shoot.unavoidable_odrsuw]
  exact odrsuw_UFR

theorem odrsuw_x_CFR : (odrsuw_x ℚ).CFR := by
  unfold RF.CFR
  rw [odrsuw_x_Rb, Shoot.unavoidable_odrsuw]
  exact odrsuw_CFR

/-- the atom maximum of the gated variant 6 -/
def odrsuw_xk (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K := (odrsuw_x K).atomMax

theorem odrsuw_xk_IsoInv : (odrsuw_xk K).IsoInv :=
  RF.atomMax_IsoInv _ (RF.gate_IsoInv odrsuw_IsoInv odrsuw_IsoInv)

theorem odrsuw_xk_chain : (odrsuw_xk ℚ).Chain :=
  ⟨odrsuw_xk_IsoInv.OCon, odrsuw_xk_IsoInv.Relabel,
    RF.atomMax_IATdec _ (RF.gate_IATdec odrsuw_IATdec odrsuw_IATdec),
    (RF.atomMax_CFR_iff _ odrsuw_x_ownOnly odrsuw_x_tame).2 odrsuw_x_CFR,
    RF.atomMax_Anon _ odrsuw_x_ownOnly, odrsuw_xk_IsoInv.ULI,
    RF.atomMax_IOAci _ (RF.gate_IOAci odrsuw_IOAci odrsuw_IOAci)⟩

theorem odrsuw_xk_GSM : (odrsuw_xk K).GSM := RF.atomMax_GSM _
theorem odrsuw_xk_IGCminus : (odrsuw_xk K).IGCminus := RF.atomMax_IGCminus _ odrsuw_x_ownOnly
theorem odrsuw_xk_IND : (odrsuw_xk K).IND := RF.atomMax_IND _ odrsuw_x_occOnly (RF.gate_IND odrsuw_IND odrsuw_IND)
theorem odrsuw_xk_NUR : (odrsuw_xk K).NUR := RF.atomMax_NUR _ odrsuw_x_NUR
theorem odrsuw_xk_UFR : (odrsuw_xk ℚ).UFR := (RF.atomMax_UFR_iff _ odrsuw_x_ownOnly odrsuw_x_tame).2 odrsuw_x_UFR
theorem odrsuw_xk_Anon : (odrsuw_xk K).Anon := RF.atomMax_Anon _ odrsuw_x_ownOnly
theorem odrsuw_xk_IOAci : (odrsuw_xk K).IOAci := RF.atomMax_IOAci _ (RF.gate_IOAci odrsuw_IOAci odrsuw_IOAci)
theorem odrsuw_xk_IATdec : (odrsuw_xk K).IATdec := RF.atomMax_IATdec _ (RF.gate_IATdec odrsuw_IATdec odrsuw_IATdec)

theorem odrsuw_xk_Rb_nonneg {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T) : 0 ≤ (odrsuw_xk K).Rb S ag T ε G q :=
  (odrsuw_x_Rb_nonneg S (agFict ag ∅) T ε {none} q).trans
    (RF.le_atomMax_Rb _ ag T ε empty_mem_atomFam q)

/-! ### The clean-safe augmentation -/

namespace RF

/-- for a nonnegative function, the unavoidable responsibility vanishes iff some strategy
is charged nothing at any of its possible outcomes -/
theorem unavoidable_eq_zero_iff (R : RF K) {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I)
    (hn : ∀ p : Path T, 0 ≤ R.Rb S ag T ε G p) :
    R.unavoidable ag T ε G = 0 ↔ ∃ σ : Profile S, ∀ q : Path T, q.subtree.isOutcome = true →
      q.follows ag G σ = true → R.Rb S ag T ε G q = 0 := by
  constructor
  · intro hu
    obtain ⟨σ, hσ⟩ := exists_pmin_eq fun σ : Profile S =>
      lmax (fun q => R.Rb S ag T ε G q) (possibleOutcomes ag G T σ)
    refine ⟨σ, fun q hq hf => le_antisymm ?_ (hn q)⟩
    have h1 : R.Rb S ag T ε G q ≤ R.unavoidable ag T ε G := by
      unfold unavoidable
      rw [hσ]
      exact le_lmax _ (mem_possibleOutcomes hq hf)
    rwa [hu] at h1
  · rintro ⟨σ, hσ⟩
    refine le_antisymm ?_ (le_pmin fun σ => lmax_nonneg' _ fun q _ => hn q)
    refine (pmin_le _ σ).trans (lmax_le' _ le_rfl fun q hq => ?_)
    obtain ⟨h1, h2⟩ := mem_possibleOutcomes_iff.1 hq
    exact (hσ q h1 h2).le

end RF

/-- the atom of a label lies among its owner's labels -/
theorem ag_eq_of_mem_atomOf {I : Type} [DecidableEq I] {ag : OwnerMap S I} {T : GTree S O K}
    {G : Group I} {y z : S.Y} (hy : y ∈ labelsOf ag G) (hz : z ∈ atomOf ag T G y) :
    ag z = ag y := by
  have hM : (labelsOf ag G).filter (fun w => ag w = ag y) ∈ atomSets ag T G := by
    refine mem_atomSets.2 ⟨Finset.filter_subset _ _, fun pr _ he => ?_⟩
    simp only [Finset.mem_filter, mem_labelsOf]
    rw [he]
  have := atomOf_subset hM (Finset.mem_filter.2 ⟨hy, rfl⟩) hz
  exact (Finset.mem_filter.1 this).2

/-- `odrsuw_xk` together with the event indicator -/
abbrev odrsuw_xkw (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K := (odrsuw_xk K).supB (RF.evInd K)

/-- the clean-safe augmentation of `odrsuw_xk`: a group that has a strategy all of whose possible
outcomes are harmless and free of `odrsuw_xk`-responsibility (a *clean safe* strategy) is charged
`1` at every harmful outcome -/
def odrsuw_xky (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K := (odrsuw_xk K).supB ((RF.evPos K).gate (odrsuw_xkw K))

section q
variable {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
  [DecidablePred ε] (G : Group I) (p : Path T)

theorem odrsuw_xky_Rb : (odrsuw_xky K).Rb S ag T ε G p = max ((odrsuw_xk K).Rb S ag T ε G p)
    (if (odrsuw_xkw K).unavoidable ag T ε G = 0 then (if p.inEvent ε ∧ p.posProb = true then 1 else 0)
      else 0) := rfl

theorem odrsuw_xky_Rf : (odrsuw_xky K).Rf S ag T ε G p = (odrsuw_xk K).Rf S ag T ε G p := rfl

theorem odrsuw_xkw_Rb_nonneg : 0 ≤ (odrsuw_xkw K).Rb S ag T ε G p :=
  (odrsuw_xk_Rb_nonneg S ag T ε G p).trans (le_max_left _ _)

theorem odrsuw_xky_Rb_nonneg : 0 ≤ (odrsuw_xky K).Rb S ag T ε G p :=
  (odrsuw_xk_Rb_nonneg S ag T ε G p).trans (le_max_left _ _)

/-- the group has a clean safe strategy -/
theorem odrsuw_xkw_clean_iff : (odrsuw_xkw K).unavoidable ag T ε G = 0 ↔ ∃ σ : Profile S, ∀ q : Path T,
    q.subtree.isOutcome = true → q.follows ag G σ = true →
      (odrsuw_xk K).Rb S ag T ε G q = 0 ∧ ¬ q.inEvent ε := by
  rw [RF.unavoidable_eq_zero_iff _ ag T ε G (odrsuw_xkw_Rb_nonneg S ag T ε G)]
  refine exists_congr fun σ => forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [RF.supB_Rb, RF.evInd_Rb]
  constructor
  · intro h
    have h1 := odrsuw_xk_Rb_nonneg S ag T ε G q
    refine ⟨le_antisymm (h ▸ le_max_left _ _) h1, fun he => ?_⟩
    have h2 := le_max_right ((odrsuw_xk K).Rb S ag T ε G q) (if q.inEvent ε then (1 : K) else 0)
    rw [h, ite_eq_left he] at h2
    norm_num at h2
  · rintro ⟨h1, h2⟩
    rw [h1, ite_eq_right h2, max_self]

end q

/-- a clean safe strategy of a group extends to every larger group: the new atoms play their
`odrsuw_x`-free plans -/
theorem odrsuw_xkw_clean_mono {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (hT : T.WF) (ε : Event O) [DecidablePred ε] {G G' : Group I} (hG : G ⊆ G')
    (hu : (odrsuw_xkw K).unavoidable ag T ε G = 0) : (odrsuw_xkw K).unavoidable ag T ε G' = 0 := by
  obtain ⟨σ, hσ⟩ := (odrsuw_xkw_clean_iff S ag T ε G).1 hu
  let σA : Finset S.Y → Profile S := fun A => Classical.choose (odrsuw_x_NUR S (agFict ag A) T hT ε {none})
  have hσA : ∀ A (q : Path T), q.subtree.isOutcome = true →
      q.follows (agFict ag A) {none} (σA A) = true → (odrsuw_x K).Rb S (agFict ag A) T ε {none} q = 0 :=
    fun A => Classical.choose_spec (odrsuw_x_NUR S (agFict ag A) T hT ε {none})
  let σ' : Profile S := fun y => if ag y ∈ G then σ y else σA (atomOf ag T G' y) y
  refine (odrsuw_xkw_clean_iff S ag T ε G').2 ⟨σ', fun q hq hf => ?_⟩
  have hfG : q.follows ag G σ = true := by
    have h1 := Path.follows_mono_mem ag ag (G := G') (H := G) (fun y hy => hG hy) σ' q hf
    rwa [Path.follows_congr_prof ag G σ' σ (fun y hy => by simp [σ', hy])] at h1
  obtain ⟨hZ, hE⟩ := hσ q hq hfG
  refine ⟨le_antisymm (RF.atomMax_Rb_le _ ag T ε fun M hM => ?_) (odrsuw_xk_Rb_nonneg S ag T ε G' q), hE⟩
  rcases mem_atomFam.1 hM with rfl | ⟨y, hy, rfl⟩
  · exact (RF.le_atomMax_Rb _ ag T ε empty_mem_atomFam q).trans hZ.le
  · by_cases hyG : ag y ∈ G
    · have hyL : y ∈ labelsOf ag G := mem_labelsOf.2 hyG
      rw [atomOf_mono hG hyL]
      exact (RF.le_atomMax_Rb _ ag T ε (mem_atomFam.2 (Or.inr ⟨y, hyL, rfl⟩)) q).trans hZ.le
    · refine (hσA _ q hq ?_).le
      have h1 := Path.follows_mono_mem ag (agFict ag (atomOf ag T G' y)) (G := G') (H := {none})
        (fun z hz => mem_labelsOf.1 (atomOf_subset_labelsOf y ((agFict_mem_iff ag _ z).1 hz))) σ' q hf
      rw [Path.follows_congr_prof (agFict ag (atomOf ag T G' y)) {none} σ' _ (fun z hz => ?_)] at h1
      · exact h1
      · have hzM := (agFict_mem_iff ag _ z).1 hz
        have hzG : ag z ∉ G := by rw [ag_eq_of_mem_atomOf hy hzM]; exact hyG
        simp only [σ', hzG, ite_false]
        rw [atomOf_eq_of_mem hy hzM]

theorem odrsuw_xky_GSM : (odrsuw_xky K).GSM := by
  intro I O _ S ag T hT ε _ G G' hG p
  refine ⟨?_, (odrsuw_xk_GSM S ag T hT ε G G' hG p).2⟩
  rw [odrsuw_xky_Rb, odrsuw_xky_Rb]
  refine max_le_max (odrsuw_xk_GSM S ag T hT ε G G' hG p).1 ?_
  by_cases hu : (odrsuw_xkw K).unavoidable ag T ε G = 0
  · rw [ite_eq_left hu, ite_eq_left (odrsuw_xkw_clean_mono S ag T hT ε hG hu)]
  · rw [ite_eq_right hu]
    split_ifs <;> norm_num

theorem odrsuw_xky_NUR : (odrsuw_xky K).NUR := by
  intro I O _ S ag T hT ε _ G
  by_cases hu : (odrsuw_xkw K).unavoidable ag T ε G = 0
  · obtain ⟨σ, hσ⟩ := (odrsuw_xkw_clean_iff S ag T ε G).1 hu
    refine ⟨σ, fun q hq hf => ?_⟩
    obtain ⟨h1, h2⟩ := hσ q hq hf
    rw [odrsuw_xky_Rb, h1, ite_eq_left hu, ite_eq_right (fun h => h2 h.1), max_self]
  · obtain ⟨σ, hσ⟩ := odrsuw_xk_NUR S ag T hT ε G
    exact ⟨σ, fun q hq hf => by rw [odrsuw_xky_Rb, hσ q hq hf, ite_eq_right hu, max_self]⟩

theorem odrsuw_xky_IsoInv : (odrsuw_xky K).IsoInv :=
  RF.supB_IsoInv odrsuw_xk_IsoInv (RF.gate_IsoInv RF.evPos_IsoInv (RF.supB_IsoInv odrsuw_xk_IsoInv RF.evInd_IsoInv))

theorem odrsuw_xky_IGCminus : (odrsuw_xky K).IGCminus :=
  RF.supB_IGCminus odrsuw_xk_IGCminus
    (RF.gate_IGCminus RF.evPos_IGCminus (RF.supB_IGCminus odrsuw_xk_IGCminus RF.evInd_IGCminus))

theorem odrsuw_xky_IND : (odrsuw_xky K).IND :=
  RF.supB_IND odrsuw_xk_IND (RF.gate_IND RF.evPos_IND (RF.supB_IND odrsuw_xk_IND RF.evInd_IND))

theorem odrsuw_xky_Anon : (odrsuw_xky K).Anon :=
  RF.supB_Anon odrsuw_xk_Anon (RF.gate_Anon RF.evPos_Anon (RF.supB_Anon odrsuw_xk_Anon RF.evInd_Anon))

theorem odrsuw_xky_IOAci : (odrsuw_xky K).IOAci :=
  RF.supB_IOAci odrsuw_xk_IOAci (RF.gate_IOAci RF.evPos_IOAci (RF.supB_IOAci odrsuw_xk_IOAci RF.evInd_IOAci))

theorem odrsuw_xky_IATdec : (odrsuw_xky K).IATdec :=
  RF.supB_IATdec odrsuw_xk_IATdec (RF.gate_IATdec RF.evPos_IATdec (RF.supB_IATdec odrsuw_xk_IATdec RF.evInd_IATdec))

theorem odrsuw_xky_le_one_of_ev {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) :
    (if (odrsuw_xkw K).unavoidable ag T ε G = 0 then (if p.inEvent ε ∧ p.posProb = true then (1 : K) else 0)
      else 0) ≤ 1 := by
  split_ifs <;> norm_num

theorem odrsuw_xky_eq_of_not_inEvent {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T)
    (hp : ¬ p.inEvent ε) : (odrsuw_xky K).Rb S ag T ε G p = (odrsuw_xk K).Rb S ag T ε G p := by
  have := odrsuw_xk_Rb_nonneg S ag T ε G p
  have h0 : (if p.inEvent ε ∧ p.posProb = true then (1 : K) else 0) = 0 := ite_eq_right (fun h => hp h.1)
  rw [odrsuw_xky_Rb, h0]
  split_ifs <;> exact max_eq_left this

theorem odrsuw_xky_CFR : (odrsuw_xky ℚ).CFR := by
  have h4 : ¬ Examples.Shoot.v4.inEvent Examples.Shoot.ε := by decide
  unfold RF.CFR
  rw [odrsuw_xky_eq_of_not_inEvent _ _ _ _ _ _ h4]
  exact odrsuw_xk_chain.2.2.2.1

theorem odrsuw_xky_UFR : (odrsuw_xky ℚ).UFR := by
  unfold RF.UFR
  rw [odrsuw_xky_Rb]
  have h6 : (odrsuw_xk ℚ).Rb _ Examples.Shoot.ag Examples.Shoot.T Examples.Shoot.ε Examples.Shoot.G
    Examples.Shoot.v6 = 1 := odrsuw_xk_UFR
  rw [h6]
  exact max_eq_left (odrsuw_xky_le_one_of_ev _ _ _ _ _ _)

theorem odrsuw_xky_chain : (odrsuw_xky ℚ).Chain :=
  ⟨odrsuw_xky_IsoInv.OCon, odrsuw_xky_IsoInv.Relabel, odrsuw_xky_IATdec, odrsuw_xky_CFR, odrsuw_xky_Anon, odrsuw_xky_IsoInv.ULI,
    odrsuw_xky_IOAci⟩

/-! ### Variant 6 charges dooming a still avoidable harm

In a tree without ambiguity and chance, a group that at a node from which a harmless outcome
is still reachable takes an action after which harm is certain is charged at least `1` by
variant 6, at every outcome below: in the scenario in which the others steer towards the
harmless outcome, the action raises the least attainable likelihood of harm from `0` to `1`. -/

section doom
variable {J : Type} [DecidableEq J] (b : S.Y → J) (H : Finset J) (ε : Event O) [DecidablePred ε]

theorem GTree.noUncertainty_of_step {t : GTree S O K} (h : t.noUncertainty = true) (s : Step t) :
    s.target.noUncertainty = true := Step.target_noUncertainty h s

/-- the likelihood of a certain event without uncertainty nodes is `1` -/
theorem like_eq_one_of_certain (σ τ : Profile S) :
    ∀ (t : GTree S O K), t.noUncertainty = true → t.certain ε = true → ∀ r : Res t,
      like b H ε σ τ t r = 1
  | .outcome o, _, hc, _ => by
      simp only [GTree.certain, decide_eq_true_eq] at hc
      simp [like, hc]
  | .decision y child, hnu, hc, r => by
      simp only [GTree.certain, List.all_eq_true] at hc
      simp only [like]
      exact like_eq_one_of_certain σ τ (child _) (GTree.noUncertainty_decision hnu _)
        (hc _ (Ix.mem_elems _ _)) (r _)
  | .ambiguity _ _, hnu, _, _ => by simp [GTree.noUncertainty] at hnu
  | .chance _ _ _, hnu, _, _ => by simp [GTree.noUncertainty] at hnu

/-- committing the group to an action after which harm is certain gives likelihood `1` -/
theorem like_update_of_certain (σ τ : Profile S) {t : GTree S O K} (s : Step t) {y : S.Y}
    {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) (hy : b y ∈ H) (hnu : s.target.noUncertainty = true)
    (hc : s.target.certain ε = true) (r : Res t) :
    like b H ε (Function.update σ y a) τ t r = 1 := by
  cases s with
  | dec a' =>
    rename_i y' child
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs
    obtain ⟨rfl, hh⟩ := hs
    cases hh
    simp only [like]
    rw [ite_eq_left hy, Function.update_self]
    exact like_eq_one_of_certain b H ε _ τ (child a') hnu hc (r a')
  | amb i => simp [Step.actAt] at hs
  | chn i => simp [Step.actAt] at hs

/-- the profile of a path through `p` restricted to the subtree at `p` -/
theorem like_toProfile_append (G : Finset J) (c₀ : Profile S) :
    ∀ {t : GTree S O K}, t.WF → ∀ (p : Path t) (h₀ : Path p.subtree) (r : Res p.subtree),
      like b G ε ((p.append h₀).toProfile c₀) ((p.append h₀).toProfile c₀) p.subtree r =
        like b G ε (h₀.toProfile c₀) (h₀.toProfile c₀) p.subtree r
  | _, _, .here, _, _ => rfl
  | .decision y child, ht, .cons (.dec a) p, h₀, r => by
      show like b G ε (Function.update ((p.append h₀).toProfile c₀) y a)
        (Function.update ((p.append h₀).toProfile c₀) y a) p.subtree r = _
      have hz : p.subtree.countLabel y = 0 := by
        by_contra hne
        exact (occ_iff_countLabel_ne_zero _ _).1
          (Occ.of_path p ((occ_iff_countLabel_ne_zero _ _).2 hne)) (ht.countLabel_child a)
      rw [like_update_of_countLabel_eq_zero b G ε _ _ y a _ hz r]
      exact like_toProfile_append G c₀ (ht.decision a) p h₀ r
  | .ambiguity _ _, ht, .cons (.amb i) p, h₀, r =>
      like_toProfile_append G c₀ (ht.ambiguity i) p h₀ r
  | .chance _ _ _, ht, .cons (.chn i) p, h₀, r =>
      like_toProfile_append G c₀ (ht.chance.2.2 i) p h₀ r

/-- a node on a path is reachable when the others play the path -/
theorem reachable_toProfile_append (c₀ : Profile S) :
    ∀ {t : GTree S O K}, t.WF → t.noUncertainty = true → ∀ (p : Path t) (h₀ : Path p.subtree)
      (r : Res t), Path.reachable b H ((p.append h₀).toProfile c₀) r p = true
  | _, _, _, .here, _, _ => rfl
  | .decision y child, ht, hnu, .cons (.dec a) p, h₀, r => by
      show ((decide (b y ∈ H) || decide (Function.update ((p.append h₀).toProfile c₀) y a y = a)) &&
        Path.reachable b H (Function.update ((p.append h₀).toProfile c₀) y a) (r a) p) = true
      rw [Function.update_self, Path.reachable_congr_labels b H (τ' := (p.append h₀).toProfile c₀)
        (fun z hz => Function.update_of_ne (fun e => by
          subst e
          exact (occ_iff_countLabel_ne_zero _ _).1 hz (ht.countLabel_child a)) _ _) (r a) p]
      simp only [decide_true, Bool.or_true, Bool.true_and]
      exact reachable_toProfile_append c₀ (ht.decision a) (GTree.noUncertainty_decision hnu a) p h₀ (r a)
  | .ambiguity _ _, _, hnu, .cons (.amb _) _, _, _ => by simp [GTree.noUncertainty] at hnu
  | .chance _ _ _, _, hnu, .cons (.chn _) _, _, _ => by simp [GTree.noUncertainty] at hnu

theorem isGdec_of_label {t : GTree S O K} {y : S.Y} (h : t.label? = some y) (hy : b y ∈ H) :
    t.isGdec b H = true := by
  cases t with
  | decision y' _ =>
    simp only [GTree.label?, Option.some.injEq] at h
    subst h
    simp [GTree.isGdec, hy]
  | outcome _ => simp [GTree.label?] at h
  | ambiguity _ _ => simp [GTree.label?] at h
  | chance _ _ _ => simp [GTree.label?] at h

/-- variant 6 charges at least `1` below an action that dooms a still avoidable harm -/
theorem one_le_Rb_odrsuw_of_doom {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
    (p : Path T) (hp : p.subtree.certain ε = false) (s : Step p.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) (hy : b y ∈ H) (hc : s.target.certain ε = true)
    (w : Path s.target) : 1 ≤ Rb_odrsuw ownerInfo b H ε T (p.append (.cons s w)) := by
  obtain ⟨h₀, o, ho, hno⟩ := exists_outcome_not_of_certain_eq_false ε p.subtree hp
  set τ : Profile S := (p.append h₀).toProfile S.defaultProfile with hτ
  have hnu_p : p.subtree.noUncertainty = true := Path.subtree_noUncertainty hnu p
  have hwf_p : p.subtree.WF := hT.subtree p
  let r : Res T := Res.default T
  -- the commitment term
  have h1 : 1 ≤ pmin fun σ => likeAt b H ε (Function.update σ y a) τ T r p := by
    refine le_pmin fun σ => ?_
    unfold likeAt
    rw [like_update_of_certain b H ε σ τ s hs hy (Step.target_noUncertainty hnu_p s) hc]
  -- the optimum in the scenario `τ` is `0`
  have h2 : (pmin fun σ => likeAt b H ε σ τ T r p) ≤ 0 := by
    refine (pmin_le _ τ).trans (le_of_eq ?_)
    unfold likeAt
    rw [like_combine, combine_self, hτ, like_toProfile_append b ε ∅ _ hT p h₀,
      like_toProfile b ε _ hwf_p hnu_p h₀ o ho, ite_eq_right hno]
  -- `p` is a reachable member of its class
  have hmem : p ∈ ((ownerInfo (I := J) (S := S) (O := O)).cls T b H p).filter
      fun q => Path.reachable b H τ r q :=
    List.mem_filter.2 ⟨ownerInfo.self_mem T b H p,
      reachable_toProfile_append b H _ hT hnu p h₀ r⟩
  have h3 : 1 ≤ riskZ_odrsuw ownerInfo b H ε T τ r p s := by
    rw [riskZ_odrsuw_eq_dec ownerInfo b H ε τ r p s hs]
    unfold riskZ_odrsuw_Dec
    refine le_trans ?_ (le_lmax _ hmem)
    linarith
  have hG : p.subtree.isGdec b H = true := isGdec_of_label b H (Step.label_of_actAt s hs) hy
  unfold Rb_odrsuw
  refine le_trans ?_ (le_pmax _ τ)
  refine le_trans ?_ (le_rmax _ r)
  exact h3.trans (le_pathSum_of_mem b H _ (fun q s _ => riskZ_odrsuw_nonneg ownerInfo b H ε τ r q s) _
    (Path.mem_prefixes_append_cons p s w) hG)

end doom

/-! ### Walks, profiles of paths, uniqueness -/

section walk
variable {J : Type} [DecidableEq J] (b : S.Y → J) (H : Finset J) (ε : Event O) [DecidablePred ε]

/-- a path follows its own profile -/
theorem Path.follows_toProfile (c₀ : Profile S) :
    ∀ {t : GTree S O K}, t.WF → ∀ h : Path t, h.follows b H (h.toProfile c₀) = true
  | _, _, .here => rfl
  | .decision y child, ht, .cons (.dec a) h => by
      show ((!decide (b y ∈ H) || decide (a = Function.update (h.toProfile c₀) y a y)) &&
        h.follows b H (Function.update (h.toProfile c₀) y a)) = true
      have ih : h.follows b H (h.toProfile c₀) = true := Path.follows_toProfile c₀ (ht.decision a) h
      rw [Function.update_self, Path.follows_congr_occ b H (σ' := h.toProfile c₀)
        (fun z hz => Function.update_of_ne (fun e => by
          subst e
          exact (occ_iff_countLabel_ne_zero _ _).1 hz (ht.countLabel_child a)) _ _) h, ih]
      simp
  | .ambiguity _ _, ht, .cons (.amb i) h => Path.follows_toProfile c₀ (ht.ambiguity i) h
  | .chance _ _ _, ht, .cons (.chn i) h => Path.follows_toProfile c₀ (ht.chance.2.2 i) h

/-- the profile of a path that follows `c₀` at the labels of a group agrees with `c₀` there -/
theorem Path.toProfile_agree (c₀ : Profile S) :
    ∀ {t : GTree S O K} (h : Path t), h.follows b H c₀ = true → ∀ z, b z ∈ H →
      h.toProfile c₀ z = c₀ z
  | _, .here, _, _, _ => rfl
  | .decision y child, .cons (.dec a) h, hf, z, hz => by
      obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hf
      show Function.update (h.toProfile c₀) y a z = c₀ z
      by_cases e : z = y
      · subst e
        rw [Function.update_self]
        simpa [hz] using h1
      · rw [Function.update_of_ne e]
        exact Path.toProfile_agree c₀ h h2 z hz
  | .ambiguity _ _, .cons (.amb _) h, hf, z, hz => Path.toProfile_agree c₀ h hf z hz
  | .chance _ _ _, .cons (.chn _) h, hf, z, hz => Path.toProfile_agree c₀ h hf z hz

/-- without uncertainty nodes, a plan of a group owning every label allows one outcome -/
theorem Path.eq_of_follows_all (π : Profile S) (hall : ∀ y, b y ∈ H) :
    ∀ {t : GTree S O K}, t.noUncertainty = true → ∀ q₁ q₂ : Path t, q₁.subtree.isOutcome = true →
      q₂.subtree.isOutcome = true → q₁.follows b H π = true → q₂.follows b H π = true → q₁ = q₂
  | .outcome _, _, .here, .here, _, _, _, _ => rfl
  | .decision _ _, _, .here, _, h1, _, _, _ => by simp [GTree.isOutcome] at h1
  | .decision _ _, _, .cons _ _, .here, _, h2, _, _ => by simp [GTree.isOutcome] at h2
  | .decision y child, hnu, .cons (.dec a₁) q₁, .cons (.dec a₂) q₂, h1, h2, f1, f2 => by
      obtain ⟨e1, f1'⟩ := (Bool.and_eq_true _ _).mp f1
      obtain ⟨e2, f2'⟩ := (Bool.and_eq_true _ _).mp f2
      have ha₁ : a₁ = π y := by simpa [hall y] using e1
      have ha₂ : a₂ = π y := by simpa [hall y] using e2
      subst ha₁; subst ha₂
      rw [Path.eq_of_follows_all π hall (GTree.noUncertainty_decision hnu _) q₁ q₂ h1 h2 f1' f2']
  | .ambiguity _ _, hnu, _, _, _, _, _, _ => by simp [GTree.noUncertainty] at hnu
  | .chance _ _ _, hnu, _, _, _, _, _, _ => by simp [GTree.noUncertainty] at hnu

/-- `follows` across a decision step given by its label and action -/
theorem Path.follows_cons_actAt (σ : Profile S) {t : GTree S O K} (s : Step t) {y : S.Y}
    {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) (w : Path s.target) :
    (Path.cons s w).follows b H σ = ((!decide (b y ∈ H) || decide (a = σ y)) && w.follows b H σ) := by
  cases s with
  | dec a' =>
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs
    obtain ⟨rfl, hh⟩ := hs
    cases hh
    rfl
  | amb i => simp [Step.actAt] at hs
  | chn i => simp [Step.actAt] at hs

/-- a walk to a harmless outcome that follows `ρ` at the group's labels, provided `ρ` never
dooms a still avoidable harm -/
theorem exists_walk (ρ : Profile S) :
    ∀ (t : GTree S O K), t.noUncertainty = true → t.certain ε = false →
      (∀ p : Path t, p.follows b H ρ = true → p.subtree.certain ε = false →
        ∀ (s : Step p.subtree) (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → b y ∈ H →
          a = ρ y → s.target.certain ε = false) →
      ∃ h : Path t, h.subtree.isOutcome = true ∧ h.follows b H ρ = true ∧ ¬ h.inEvent ε
  | .outcome o, _, hc, _ => by
      refine ⟨.here, rfl, rfl, ?_⟩
      rintro ⟨o', ho, he⟩
      simp only [Path.outcome?, Path.subtree_here, Option.some.injEq] at ho
      subst ho
      simp [GTree.certain, he] at hc
  | .decision y child, hnu, hc, hd => by
      have step : ∀ a : S.Act y, (b y ∈ H → a = ρ y) → (child a).certain ε = false →
          ∃ h : Path (GTree.decision y child), h.subtree.isOutcome = true ∧
            h.follows b H ρ = true ∧ ¬ h.inEvent ε := by
        intro a ha hca
        have hd' : ∀ p : Path (child a), p.follows b H ρ = true → p.subtree.certain ε = false →
            ∀ (s : Step p.subtree) (y' : S.Y) (a' : S.Act y'), s.actAt = some ⟨y', a'⟩ →
              b y' ∈ H → a' = ρ y' → s.target.certain ε = false := by
          intro p hp hpc s y' a' hs hy' ha'
          refine hd (.cons (.dec a) p) ?_ hpc s y' a' hs hy' ha'
          show ((!decide (b y ∈ H) || decide (a = ρ y)) && p.follows b H ρ) = true
          rw [hp]
          by_cases hy : b y ∈ H
          · simp [ha hy]
          · simp [hy]
        obtain ⟨h, h1, h2, h3⟩ := exists_walk ρ (child a) (GTree.noUncertainty_decision hnu a) hca hd'
        refine ⟨.cons (.dec a) h, h1, ?_, h3⟩
        show ((!decide (b y ∈ H) || decide (a = ρ y)) && h.follows b H ρ) = true
        rw [h2]
        by_cases hy : b y ∈ H
        · simp [ha hy]
        · simp [hy]
      by_cases hy : b y ∈ H
      · exact step (ρ y) (fun _ => rfl)
          (hd .here rfl hc (.dec (ρ y)) y (ρ y) rfl hy rfl)
      · simp only [GTree.certain, List.all_eq_false] at hc
        obtain ⟨a, -, ha⟩ := hc
        exact step a (fun h => absurd h hy) (by simpa using ha)
  | .ambiguity _ _, hnu, _, _ => by simp [GTree.noUncertainty] at hnu
  | .chance _ _ _, hnu, _, _ => by simp [GTree.noUncertainty] at hnu

end walk

/-! ### (NRV) -/

/-- in a tree without ambiguity and chance whose event is not certain, the group of all agents
has a clean safe strategy: the atoms that can keep themselves free of variant-6
responsibility play such plans, which never doom a still avoidable harm, and the others walk
to a harmless outcome -/
theorem odrsuw_xkw_clean_all {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (hT : T.WF) (ε : Event O) [DecidablePred ε] (hnu : T.noUncertainty = true)
    (hc : T.certain ε = false) : (odrsuw_xkw K).unavoidable ag T ε (allAgents ag S) = 0 := by
  set N := allAgents ag S with hN
  have hex : ∀ A : Finset S.Y, ∃ σ : Profile S, ∀ q : Path T, q.subtree.isOutcome = true →
      q.follows (agFict ag A) {none} σ = true →
        (odrsuw (ownerInfos K)).Rb S (agFict ag A) T ε {none} q ≤
          (odrsuw (ownerInfos K)).unavoidable (agFict ag A) T ε {none} := fun A => by
    obtain ⟨σ, hσ⟩ := exists_pmin_eq fun σ : Profile S =>
      lmax (fun q => (odrsuw (ownerInfos K)).Rb S (agFict ag A) T ε {none} q)
        (possibleOutcomes (agFict ag A) {none} T σ)
    exact ⟨σ, fun q hq hf => by
      unfold RF.unavoidable
      rw [hσ]
      exact le_lmax _ (mem_possibleOutcomes hq hf)⟩
  let σA : Finset S.Y → Profile S := fun A => Classical.choose (hex A)
  have hσA : ∀ A (q : Path T), q.subtree.isOutcome = true →
      q.follows (agFict ag A) {none} (σA A) = true →
        (odrsuw (ownerInfos K)).Rb S (agFict ag A) T ε {none} q ≤
          (odrsuw (ownerInfos K)).unavoidable (agFict ag A) T ε {none} :=
    fun A => Classical.choose_spec (hex A)
  let ρ : Profile S := fun y => σA (atomOf ag T N y) y
  let bP : S.Y → Bool := fun y =>
    decide ((odrsuw (ownerInfos K)).unavoidable (agFict ag (atomOf ag T N y)) T ε {none} = 0)
  have hbP : ∀ y, bP y ∈ ({true} : Finset Bool) ↔
      (odrsuw (ownerInfos K)).unavoidable (agFict ag (atomOf ag T N y)) T ε {none} = 0 := fun y => by
    simp [bP]
  have hyN : ∀ y, y ∈ labelsOf ag N := fun y => mem_labelsOf.2 (mem_allAgents ag y)
  -- on an atom, `ρ` is the atom's plan and `bP` is constant
  have hρ : ∀ y z, z ∈ atomOf ag T N y → ρ z = σA (atomOf ag T N y) z := fun y z hz => by
    show σA (atomOf ag T N z) z = _
    rw [atomOf_eq_of_mem (hyN y) hz]
  have hbPc : ∀ y z, z ∈ atomOf ag T N y → (bP z ∈ ({true} : Finset Bool) ↔
      bP y ∈ ({true} : Finset Bool)) := fun y z hz => by
    rw [hbP, hbP, atomOf_eq_of_mem (hyN y) hz]
  -- following `ρ` at the open atoms follows each open atom's plan
  have hfolA : ∀ y {q : Path T}, bP y ∈ ({true} : Finset Bool) → q.follows bP {true} ρ = true →
      q.follows (agFict ag (atomOf ag T N y)) {none} (σA (atomOf ag T N y)) = true := by
    intro y q hy hq
    have h1 := Path.follows_mono_mem bP (agFict ag (atomOf ag T N y)) (G := {true}) (H := {none})
      (fun z hz => (hbPc y z ((agFict_mem_iff ag _ z).1 hz)).2 hy) ρ q hq
    rwa [Path.follows_congr_prof (agFict ag (atomOf ag T N y)) {none} ρ _
      (fun z hz => hρ y z ((agFict_mem_iff ag _ z).1 hz))] at h1
  -- `ρ` never dooms a still avoidable harm at an open atom
  have hd : ∀ p : Path T, p.follows bP {true} ρ = true → p.subtree.certain ε = false →
      ∀ (s : Step p.subtree) (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ →
        bP y ∈ ({true} : Finset Bool) → a = ρ y → s.target.certain ε = false := by
    intro p hp hpc s y a hs hy ha
    by_contra hcert
    rw [Bool.not_eq_false] at hcert
    obtain ⟨w, hw, hwf⟩ := exists_outcome_follows bP {true} ρ s.target
    have hqf : (p.append (.cons s w)).follows bP {true} ρ = true := by
      rw [Path.follows_append, hp, Path.follows_cons_actAt bP {true} ρ s hs w, hwf]
      simp [ha]
    have hout : (p.append (.cons s w)).subtree.isOutcome = true := by
      rw [Path.subtree_append]; exact hw
    have hle := hσA _ _ hout (hfolA y hy hqf)
    rw [(hbP y).1 hy] at hle
    have hge := one_le_Rb_odrsuw_of_doom (agFict ag (atomOf ag T N y)) {none} ε hT hnu p hpc s hs
      ((agFict_mem_iff ag _ y).2 (self_mem_atomOf (hyN y))) hcert w
    have := hge.trans hle
    norm_num at this
  obtain ⟨h, hho, hhf, hhe⟩ := exists_walk bP {true} ε ρ T hnu hc hd
  refine (odrsuw_xkw_clean_iff S ag T ε N).2 ⟨h.toProfile ρ, fun q hq hf => ?_⟩
  have hπh : h.follows ag N (h.toProfile ρ) = true := Path.follows_toProfile ag N ρ hT h
  have hqh : q = h := Path.eq_of_follows_all ag N _ (fun y => mem_allAgents ag y) hnu q h hq hho hf hπh
  subst hqh
  refine ⟨le_antisymm (RF.atomMax_Rb_le _ ag T ε fun M hM => ?_) (odrsuw_xk_Rb_nonneg S ag T ε N q), hhe⟩
  rcases mem_atomFam.1 hM with rfl | ⟨y, -, rfl⟩
  · refine (odrsuw_x_le_odrsuw S _ T ε {none} q).trans (le_of_eq ?_)
    rw [(odrsuw_ownOnly S (agFict ag ∅) ag T ε {none} ∅ (fun y => by simp [agFict]) q).1]
    exact (odrsuw_tame (ownerInfos K)).Rb_empty S ag T ε q
  · by_cases ho : bP y ∈ ({true} : Finset Bool)
    · refine (odrsuw_x_le_odrsuw S _ T ε {none} q).trans ((hσA _ q hq ?_).trans (le_of_eq ((hbP y).1 ho)))
      have h1 := Path.follows_mono_mem ag (agFict ag (atomOf ag T N y)) (G := N) (H := {none})
        (fun z _ => mem_allAgents ag z) _ q hf
      rw [Path.follows_congr_prof (agFict ag (atomOf ag T N y)) {none} _ (σA (atomOf ag T N y))
        (fun z hz => ?_)] at h1
      · exact h1
      · have hzM := (agFict_mem_iff ag _ z).1 hz
        rw [Path.toProfile_agree bP {true} ρ q hhf z ((hbPc y z hzM).2 ho), hρ y z hzM]
    · rw [odrsuw_x_Rb, ite_eq_right (fun e => ho ((hbP y).2 e))]

theorem odrsuw_xky_NRV : (odrsuw_xky K).NRV := by
  intro I O _ S ag T hT ε _ hnu hc q hq
  refine ⟨allAgents ag S, allAgents_nonempty ag ε hnu hc q hq, ?_⟩
  rw [odrsuw_xky_Rb, ite_eq_left (odrsuw_xkw_clean_all S ag T hT ε hnu hc),
    ite_eq_left ⟨hq, Path.posProb_of_noUncertainty hnu q⟩]
  exact lt_of_lt_of_le one_pos (le_max_right _ _)

-- `odrsuw_xky_chain_GSM_IGCminus_IND_NUR_NRV_UFR` (B6, (NRV) form): stated over every ordered field
-- in `Results/ClaimsK.lean` (its (CFR) and (UFR) are cast from `ℚ`)

/-! ### Consequences (added at integration) -/

/-- `odrsuw_xky` fails (IGC), by `no_GSM_IGC_IND_NUR_NRV` -/
theorem odrsuw_xky_not_IGC : ¬ (odrsuw_xky ℚ).IGC := fun h => by
  obtain ⟨hO, hRel, hI, hC, hA, hL, hIOAci⟩ := odrsuw_xky_chain
  exact no_GSM_IGC_IND_NUR_NRV (odrsuw_xky ℚ) hO hRel hI hC hA hL hIOAci odrsuw_xky_GSM h odrsuw_xky_IND odrsuw_xky_NUR
    odrsuw_xky_NRV

/-- `odrsuw_xky` fails (NSR), by `no_GSM_NSR` -/
theorem odrsuw_xky_not_NSR : ¬ (odrsuw_xky ℚ).NSR := fun h => by
  obtain ⟨hO, hRel, hI, hC, hA, hL, hIOAci⟩ := odrsuw_xky_chain
  exact no_GSM_NSR (odrsuw_xky ℚ) hO hRel hI hC hA hL hIOAci odrsuw_xky_GSM h

/-- `odrsuw_xk` lies below odrsuw.t -/
theorem odrsuw_xk_le_odrsuw_t {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T) :
    (odrsuw_xk K).Rb S ag T ε G q ≤ (odrsuw_t K).Rb S ag T ε G q :=
  RF.atomMax_Rb_le _ ag T ε fun M hM => (odrsuw_x_le_odrsuw S (agFict ag M) T ε {none} q).trans
    (RF.le_atomClosure_Rb _ ag T ε (atomFam_subset_atomSets hM) q)

/-- `odrsuw_xky` has (NSR) version (b): at a harmless outcome it is `odrsuw_xk`, below odrsuw.t -/
theorem odrsuw_xky_NSRdom : (odrsuw_xky K).NSRdom := by
  intro I O _ S ag T hT ε _ G hc σ q hq hf hd
  rw [odrsuw_xky_eq_of_not_inEvent S ag T ε G q (hd.1 q hq hf)]
  exact le_antisymm ((odrsuw_xk_le_odrsuw_t S ag T ε G q).trans
    (odrsuw_t_NSRdom S ag T hT ε G hc σ q hq hf hd).le) (odrsuw_xk_Rb_nonneg S ag T ε G q)

/-! ### The paradigmatic values -/

theorem odrsuw_xky_MFR : (odrsuw_xky ℚ).MFR := by unfold RF.MFR; decide +kernel
theorem odrsuw_xky_NWT : (odrsuw_xky ℚ).NWT := by unfold RF.NWT; decide +kernel
theorem odrsuw_xky_NUT : (odrsuw_xky ℚ).NUT := by unfold RF.NUT; decide +kernel
theorem odrsuw_xky_NFT : (odrsuw_xky ℚ).NFT := by unfold RF.NFT; decide +kernel
theorem odrsuw_xky_NUD : (odrsuw_xky ℚ).NUD := by unfold RF.NUD; decide +kernel
theorem odrsuw_xky_Norm : (odrsuw_xky ℚ).Norm := by unfold RF.Norm; decide +kernel

/-- with the paradigmatic values (OPR) and (MAR) are not settled: they are open for variant 6
itself -/
theorem odrsuw_xky_chain_GSM_IGCminus_IND_NUR_NRV_paradigmatic :
    (odrsuw_xky ℚ).Chain ∧ (odrsuw_xky ℚ).GSM ∧ (odrsuw_xky ℚ).IGCminus ∧ (odrsuw_xky ℚ).IND ∧ (odrsuw_xky ℚ).NUR ∧ (odrsuw_xky ℚ).NRV ∧
      (odrsuw_xky ℚ).UFR ∧ (odrsuw_xky ℚ).MFR ∧ (odrsuw_xky ℚ).Norm ∧ (odrsuw_xky ℚ).NWT ∧ (odrsuw_xky ℚ).NUT ∧ (odrsuw_xky ℚ).NFT ∧ (odrsuw_xky ℚ).NUD :=
  ⟨odrsuw_xky_chain, odrsuw_xky_GSM, odrsuw_xky_IGCminus, odrsuw_xky_IND, odrsuw_xky_NUR, odrsuw_xky_NRV, odrsuw_xky_UFR, odrsuw_xky_MFR,
    odrsuw_xky_Norm, odrsuw_xky_NWT, odrsuw_xky_NUT, odrsuw_xky_NFT, odrsuw_xky_NUD⟩

/-! ### The (NRV) witness of `odrsuw_ck`

`Examples.ClimateAgent`: `j` chooses, `i` chooses without seeing `j`'s choice, harm iff the two
choices differ.  Variant 6 charges every group at every outcome (each member takes a risk on
what it cannot see), so the correction of `odrsuw_ck` leaves a total void at the harmful outcome
`v10`.  `odrsuw_xky` charges the pair, which could have coordinated, `1` there and the members
`0`. -/

section climateAgent
open Examples.ClimateAgent

theorem odrsuw_ck_v10_void : ∀ G : Finset (Fin 2), odrsuw_ck.Rb Sg ag (T (K := ℚ)) ε G v10 = 0 := by decide +kernel

/-- `odrsuw_ck` (odrsuw.ck) fails (NRV) -/
theorem odrsuw_ck_not_NRV : ¬ (odrsuw_ck (K := ℚ)).NRV := by
  intro h
  obtain ⟨G, -, hpos⟩ := h Sg ag T wf ε (by decide) (by decide) v10 ⟨10, rfl, by decide⟩
  rw [odrsuw_ck_v10_void G] at hpos
  exact lt_irrefl _ hpos

theorem odrsuw_xky_v10 : (odrsuw_xky ℚ).Rb Sg ag T ε Gij v10 = 1 ∧ (odrsuw_xky ℚ).Rb Sg ag T ε Gi v10 = 0 ∧
    (odrsuw_xky ℚ).Rb Sg ag T ε Gj v10 = 0 ∧ (odrsuw_xky ℚ).Rb Sg ag T ε Gij v9 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

end climateAgent

end Responsibility

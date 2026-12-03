import Responsibility.Results.ClaimsDDiffusion
import Responsibility.Results.Cap

/-!
# Round 12 claims: diffusion needs a pair bound; additivity arithmetic; the map class

`paper_v2/CLAIMS.md` §11.

* **Diffusion without a pair bound is false** (§2.3.1, A1, H2, S4).  `GA_diffusion` needs
  (DetBound), `GA_diffusion_simul` an explicit bound `R_b({i, j}) ≤ 1`.  Neither can be dropped:
  the cardinality function `RFcard` (`R_b = R_f = |G|` everywhere) has (OCon), (Relabel),
  (IATdec), (UFR), (Anon), (ULI), (IOAci), (IGC), (IND), (GA) and the example values (CFR),
  (MFR), (NWT), (NUT), and charges the second key holder `1` in both two-key trees
  (`diffusion_needs_DetBound`, `diffusion_simul_needs_pair_bound`).  It fails (DetBound) and
  (JFR) (the pair gets `2`).  So some bound on the pair is necessary for diffusion; which
  catalogue axioms supply one is the content of the three diffusion theorems.
* **Additivity divides or multiplies** (H2): for (GA), the value of a union of pairwise disjoint
  groups is the sum of their values (`GA_biUnion`); so either the union is charged at most `1`
  and some member group gets at most `1/n` (`GA_divide`), or every member gets at least `1` and
  the union at least `n` (`GA_multiply`).
* **The map class** (L2): one predicate `RF.MapClass` for the axioms kept by every monotone map
  `f` with `f 0 = 0`, `f 1 = 1` (`RF.MapClass.map`); (NRV) is kept when `f` is positive on
  positive values (`RF.MapClass.map_NRV`).
-/

namespace Responsibility

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### The cardinality function -/

/-- `R_b = R_f = |G|` on every tree and at every position -/
def RFcard : RF K where
  Rb _ _ _ _ _ G _ := (G.card : K)
  Rf _ _ _ _ _ G _ := (G.card : K)

theorem RFcard_invariantUnder {L : ∀ {S : Sig} {O : Type}, GTree S O K → GTree S O K → Type}
    {bk : ∀ {S : Sig} {O : Type} {t t' : GTree S O K}, L t t' → Path t' → Path t}
    {cond : ∀ (I O : Type) [DecidableEq I] (S : Sig), (S.Y → I) → Finset I →
      ∀ (T T' : GTree S O K), Ctx (SigHom.id S) L T T' → Prop} :
    (RFcard (K := K)).InvariantUnder L bk cond := by
  repeat intro
  exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem RFcard_OCon : (RFcard (K := K)).OCon := by
  repeat intro
  exact ⟨rfl, rfl⟩
theorem RFcard_Relabel : (RFcard (K := K)).Relabel := by
  repeat intro
  exact ⟨rfl, rfl⟩
theorem RFcard_IATdec : (RFcard (K := K)).IATdec := by
  repeat intro
  exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem RFcard_IOAci : (RFcard (K := K)).IOAci := by
  repeat intro
  exact ⟨fun _ => rfl, fun _ => rfl⟩
theorem RFcard_ULI : (RFcard (K := K)).ULI := by
  repeat intro
  exact ⟨rfl, rfl⟩
theorem RFcard_IGC : (RFcard (K := K)).IGC := by
  repeat intro
  exact ⟨rfl, rfl⟩
theorem RFcard_IND : (RFcard (K := K)).IND := by
  repeat intro
  exact ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem RFcard_Anon : (RFcard (K := K)).Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  show ((G.image f).card : K) = G.card ∧ ((G.image f).card : K) = G.card
  rw [Finset.card_image_of_injective G hf]
  exact ⟨rfl, rfl⟩

theorem RFcard_GA : (RFcard (K := K)).GA := by
  intro I O _ S ag T _ ε _ G G' hd p
  show ((G ∪ G').card : K) = G.card + G'.card ∧ ((G ∪ G').card : K) = G.card + G'.card
  rw [Finset.card_union_of_disjoint hd]
  push_cast
  exact ⟨rfl, rfl⟩

theorem RFcard_UFR : (RFcard (K := K)).UFR := by
  show ((Examples.Shoot.G).card : K) = 1
  exact_mod_cast (by decide : (Examples.Shoot.G).card = 1)
theorem RFcard_CFR : (RFcard (K := K)).CFR := by
  show ((Examples.Shoot.G).card : K) = 1
  exact_mod_cast (by decide : (Examples.Shoot.G).card = 1)
theorem RFcard_MFR : (RFcard (K := K)).MFR := by
  show ((Examples.Throw.Gi).card : K) = 1
  exact_mod_cast (by decide : (Examples.Throw.Gi).card = 1)
theorem RFcard_NWT : (RFcard (K := K)).NWT := by
  show ((Examples.Shoot.G).card : K) = 1
  exact_mod_cast (by decide : (Examples.Shoot.G).card = 1)
theorem RFcard_NUT : (RFcard (K := K)).NUT := by
  show ((Examples.Shoot.G).card : K) = 1
  exact_mod_cast (by decide : (Examples.Shoot.G).card = 1)

/-- the pair in Rock throwing gets `2`: (JFR) fails -/
theorem RFcard_not_JFR : ¬ (RFcard (K := K)).JFR := by
  intro h
  have : ((Examples.Throw.Gij).card : K) = 1 := h
  rw [show (Examples.Throw.Gij).card = 2 by decide] at this
  norm_num at this

/-- a single deterministic decision with a two-agent group gets `2`: (DetBound) fails -/
theorem RFcard_not_DetBound : ¬ (RFcard (K := K)).DetBound := by
  intro h
  have := h Examples.Throw.Sg Examples.Throw.ag 0 ![.outcome (3 : Fin 7), .outcome 4]
    (fun a => by fin_cases a <;> rfl) Examples.Throw.ε Finset.univ 0
  have e : ((RFcard (K := K)).Rb Examples.Throw.Sg Examples.Throw.ag
      (.decision 0 ![.outcome (3 : Fin 7), .outcome 4]) Examples.Throw.ε
      (Finset.univ : Finset (Fin 2)) (.cons (.dec 0) .here)) = 2 := by
    show ((Finset.univ : Finset (Fin 2)).card : K) = 2
    simp
  rw [e] at this
  norm_num at this

open GSMlimit RF.ShootIAT in
/-- **Sequential two keys: (DetBound) cannot be dropped from `GA_diffusion`.**  A function with
every other hypothesis charges the decisive second key holder `1` -/
theorem diffusion_needs_DetBound : ∃ R : RF K, R.OCon ∧ R.Relabel ∧ R.IATdec ∧ R.UFR ∧ R.Anon ∧
    R.ULI ∧ R.IOAci ∧ R.IGC ∧ R.IND ∧ R.GA ∧ R.Rb S'' ag'' V ε' {true} o2 = 1 :=
  ⟨RFcard, RFcard_OCon, RFcard_Relabel, RFcard_IATdec, RFcard_UFR, RFcard_Anon, RFcard_ULI,
    RFcard_IOAci, RFcard_IGC, RFcard_IND, RFcard_GA, by show (({true} : Finset Bool).card : K) = 1; simp⟩

open TwoKeys GSMlimit RF.ShootIAT in
/-- **Simultaneous two keys: the pair bound cannot be dropped from `GA_diffusion_simul`** -/
theorem diffusion_simul_needs_pair_bound : ∃ R : RF K, R.OCon ∧ R.Relabel ∧ R.IATdec ∧ R.UFR ∧
    R.Anon ∧ R.ULI ∧ R.IOAci ∧ R.GA ∧ R.IGC ∧ R.IND ∧ R.Rb S'' ag'' KT ε' {true} k6 = 1 :=
  ⟨RFcard, RFcard_OCon, RFcard_Relabel, RFcard_IATdec, RFcard_UFR, RFcard_Anon, RFcard_ULI,
    RFcard_IOAci, RFcard_GA, RFcard_IGC, RFcard_IND,
    by show (({true} : Finset Bool).card : K) = 1; simp⟩

/-! ### Additivity: divide or multiply (H2) -/

section additivity
variable (R : RF K) (hGA : R.GA) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
  (T : GTree S O K) (hT : T.WF) (ε : Event O) [DecidablePred ε]
include hGA hT

theorem GA_empty (p : Path T) : R.Rb S ag T ε ∅ p = 0 := by
  have := (hGA S ag T hT ε ∅ ∅ (Finset.disjoint_empty_left _) p).1
  rw [Finset.empty_union] at this
  linarith

/-- (GA) over a finite family of pairwise disjoint groups -/
theorem GA_biUnion {κ : Type} [DecidableEq κ] (Gs : κ → Finset I) (p : Path T) :
    ∀ ι : Finset κ, (ι : Set κ).PairwiseDisjoint Gs →
      R.Rb S ag T ε (ι.biUnion Gs) p = ∑ k ∈ ι, R.Rb S ag T ε (Gs k) p := by
  intro ι
  induction ι using Finset.induction_on with
  | empty => intro _; simpa using GA_empty R hGA S ag T hT ε p
  | insert a ι ha ih =>
    intro hd
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hd' : (ι : Set κ).PairwiseDisjoint Gs :=
      hd.subset (by simp [Set.subset_insert])
    have hdisj : Disjoint (Gs a) (ι.biUnion Gs) := by
      rw [Finset.disjoint_biUnion_right]
      intro k hk
      exact hd (by simp) (by simp [hk]) (fun h => ha (h ▸ hk))
    rw [(hGA S ag T hT ε _ _ hdisj p).1, ih hd']

/-- **divide**: if the union of `n` disjoint instances is charged at most `1`, some instance gets
at most `1/n` -/
theorem GA_divide {κ : Type} [DecidableEq κ] (Gs : κ → Finset I) (p : Path T) (ι : Finset κ)
    (hne : ι.Nonempty) (hd : (ι : Set κ).PairwiseDisjoint Gs)
    (h1 : R.Rb S ag T ε (ι.biUnion Gs) p ≤ 1) :
    ∃ k ∈ ι, R.Rb S ag T ε (Gs k) p * ι.card ≤ 1 := by
  rw [GA_biUnion R hGA S ag T hT ε Gs p ι hd] at h1
  by_contra hc
  push Not at hc
  have : (ι.card : K) * 1 < ∑ k ∈ ι, R.Rb S ag T ε (Gs k) p * ι.card := by
    have := Finset.sum_lt_sum_of_nonempty hne (fun k hk => hc k hk)
    simpa [mul_comm] using this
  rw [← Finset.sum_mul] at this
  have hc0 : (0 : K) < ι.card := by exact_mod_cast hne.card_pos
  nlinarith

/-- **multiply**: if every one of `n` disjoint instances is charged at least `1`, the union is
charged at least `n` -/
theorem GA_multiply {κ : Type} [DecidableEq κ] (Gs : κ → Finset I) (p : Path T) (ι : Finset κ)
    (hd : (ι : Set κ).PairwiseDisjoint Gs) (h1 : ∀ k ∈ ι, 1 ≤ R.Rb S ag T ε (Gs k) p) :
    (ι.card : K) ≤ R.Rb S ag T ε (ι.biUnion Gs) p := by
  rw [GA_biUnion R hGA S ag T hT ε Gs p ι hd]
  have := Finset.sum_le_sum h1
  simpa using this

/-- the dichotomy of the hook section: for `n ≥ 2` disjoint instances, an additive measure
either gives some instance at most `1/n < 1` or charges the union more than once -/
theorem GA_divide_or_multiply {κ : Type} [DecidableEq κ] (Gs : κ → Finset I) (p : Path T)
    (ι : Finset κ) (hn : 2 ≤ ι.card) (hd : (ι : Set κ).PairwiseDisjoint Gs) :
    (∃ k ∈ ι, R.Rb S ag T ε (Gs k) p * ι.card ≤ 1) ∨ 1 < R.Rb S ag T ε (ι.biUnion Gs) p := by
  by_cases h : R.Rb S ag T ε (ι.biUnion Gs) p ≤ 1
  · exact Or.inl (GA_divide R hGA S ag T hT ε Gs p ι (Finset.card_pos.1 (by omega)) hd h)
  · exact Or.inr (lt_of_not_ge h)

end additivity

/-! ### The class kept by monotone maps fixing `0` and `1` (L2) -/

namespace RF

/-- the axioms that every monotone map `f` with `f 0 = 0`, `f 1 = 1` keeps: the hypotheses of
the group impossibilities and of their consistency witnesses except (NRV), the invariance and
monotonicity axioms and the paradigmatic values.  A list of separate axioms, not their
conjunction (no function has them all: the impossibilities) -/
def mapClass : List (RF K → Prop) :=
  [RF.Chain,
    RF.GSM,
    RF.IGC,
    RF.IGCminus,
    RF.ASM,
    RF.IND,
    RF.NSR,
    RF.NSRdom,
    RF.NSRrob,
    RF.NSRrob',
    RF.NSRmin,
    RF.NUR,
    RF.OwnOnly,
    RF.FIU,
    RF.BIL,
    RF.CAM,
    RF.PAM,
    RF.PAMci,
    RF.AMF,
    RF.AMFn,
    RF.AMFf,
    RF.AMFfn,
    RF.MBF,
    RF.IAT,
    RF.Reindex,
    RF.ICPs,
    RF.INA,
    RF.INP,
    RF.IST,
    RF.ISTout,
    RF.IZP,
    RF.IZP',
    RF.IZPn,
    RF.IOA,
    RF.ICT,
    RF.FCS,
    RF.LocPos,
    RF.Norm,
    RF.NWT,
    RF.NUT,
    RF.NFT,
    RF.NUD,
    RF.UFR,
    RF.MFR,
    RF.JFR]

variable {f : K → K}

/-- **every monotone map fixing `0` and `1` keeps every axiom of the class**, each on its own -/
theorem mapClass_kept (hf : Monotone f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    ∀ A ∈ mapClass, ∀ R : RF K, A R → A (R.map f) := by
  simp only [mapClass, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨fun R h => R.map_Chain f h1 h,
    fun R h => R.map_GSM f hf h,
    fun R h => R.map_IGC f h,
    fun R h => R.map_IGCminus f h,
    fun R h => R.map_ASM f hf h,
    fun R h => R.map_IND f h,
    fun R h => R.map_NSR f h0 h,
    fun R h => R.map_NSRdom f h0 h,
    fun R h => R.map_NSRrob f h0 h,
    fun R h => R.map_NSRrob' f h0 h,
    fun R h => R.map_NSRmin f h0 h,
    fun R h => R.map_NUR f h0 h,
    fun R h => R.map_OwnOnly f h,
    fun R h => R.map_FIU f h,
    fun R h => R.map_BIL f h,
    fun R h => R.map_CAM f hf h,
    fun R h => R.map_PAM f hf h,
    fun R h => R.map_PAMci f hf h,
    fun R h => R.map_AMF f hf h,
    fun R h => R.map_AMFn f hf h,
    fun R h => R.map_AMFf f hf h,
    fun R h => R.map_AMFfn f hf h,
    fun R h => R.map_MBF f hf h,
    fun R h => R.map_IAT f h,
    fun R h => R.map_Reindex f h,
    fun R h => R.map_ICPs f h,
    fun R h => R.map_INA f h,
    fun R h => R.map_INP f h,
    fun R h => R.map_IST f h,
    fun R h => R.map_ISTout f h,
    fun R h => R.map_IZP f h,
    fun R h => R.map_IZP' f h,
    fun R h => R.map_IZPn f h,
    fun R h => R.map_IOA f h,
    fun R h => R.map_ICT f h,
    fun R h => R.map_FCS f h,
    fun R h => R.map_LocPos f h,
    fun R h => R.map_Norm h0 h1 h,
    fun R h => R.map_NWT h1 h,
    fun R h => R.map_NUT h1 h,
    fun R h => R.map_NFT h1 h,
    fun R h => R.map_NUD h1 h,
    fun R h => R.map_UFR h1 h,
    fun R h => R.map_MFR h1 h,
    fun R h => R.map_JFR h1 h⟩

/-- (NRV) is kept when `f` is in addition positive on positive values -/
theorem map_NRV_of_pos (R : RF K) (hpos : ∀ x, 0 < x → 0 < f x) (h : R.NRV) : (R.map f).NRV :=
  R.map_NRV f hpos h

end RF

end Responsibility

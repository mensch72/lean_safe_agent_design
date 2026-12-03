import Responsibility.Results.CastCtx3
import Responsibility.Axioms.Paradigmatic
import Responsibility.Results.JFR

/-!
# The example axioms are pulled back along an order embedding

The trees of Fig. 1 are defined for every scalar field (`Shoot.TK`, `Throw.TK`, `MinProb.TK p q`,
`Multiple.TK p`); the instances over `K` and over `L` have the same shape, with probabilities
mapped by `φ` (`Shoot.shape`, …).  So the axioms prescribing values on them, (Norm), (NWT),
(NUT), (NFT), (NUD), (UFR), (MFR), (CFR), (OPR), (MAR) and (JFR), are pulled back along a
strictly monotone ring hom.
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

namespace GTree.SameShape

variable {S : Sig} {O : Type}

/-- shapes of two-element successor vectors -/
def sh2 {a b : GTree S O K} {a' b' : GTree S O L} (ha : a.SameShape a') (hb : b.SameShape b') :
    ∀ i : Fin 2, (![a, b] i).SameShape (![a', b'] i)
  | ⟨0, _⟩ => ha
  | ⟨1, _⟩ => hb

theorem sh2_isMap {φ : K → L} {a b : GTree S O K} {a' b' : GTree S O L} {ha : a.SameShape a'}
    {hb : b.SameShape b'} (h₁ : ha.IsMap φ) (h₂ : hb.IsMap φ) : ∀ i, (sh2 ha hb i).IsMap φ
  | ⟨0, _⟩ => h₁
  | ⟨1, _⟩ => h₂

end GTree.SameShape

namespace Examples

def Shoot.shape : (Shoot.TK (K := K)).SameShape (Shoot.TK (K := L)) :=
  .ambiguity _ (sh2 (.decision 0 (sh2 (.outcome 3) (.outcome 4)))
    (.decision 0 (sh2 (.outcome 5) (.outcome 6))))

theorem Shoot.shape_isMap (φ : K → L) : (Shoot.shape (K := K) (L := L)).IsMap φ :=
  sh2_isMap (sh2_isMap trivial trivial) (sh2_isMap trivial trivial)

def Throw.shape : (Throw.TK (K := K)).SameShape (Throw.TK (K := L)) :=
  .decision 0 (sh2 (.decision 1 (sh2 (.outcome 3) (.outcome 4)))
    (.decision 1 (sh2 (.outcome 5) (.outcome 6))))

theorem Throw.shape_isMap (φ : K → L) : (Throw.shape (K := K) (L := L)).IsMap φ :=
  sh2_isMap (sh2_isMap trivial trivial) (sh2_isMap trivial trivial)

def MinProb.shape (p q : K) (p' q' : L) : (MinProb.TK p q).SameShape (MinProb.TK p' q') :=
  .decision 0 (sh2 (.chance (.fin 1) _ _ (sh2 (.outcome 2) (.outcome 3)))
    (.chance (.fin 1) _ _ (sh2 (.outcome 4) (.outcome 5))))

theorem MinProb.shape_isMap (φ : K →+* L) {p q : K} {p' q' : L} (hp : p' = φ p) (hq : q' = φ q) :
    (MinProb.shape p q p' q').IsMap φ :=
  sh2_isMap ⟨fun i => by fin_cases i <;> simp [hp], sh2_isMap trivial trivial⟩
    ⟨fun i => by fin_cases i <;> simp [hq], sh2_isMap trivial trivial⟩

def Multiple.shape (p : K) (p' : L) : (Multiple.TK p).SameShape (Multiple.TK p') :=
  .decision 0 (sh2 (.outcome 3)
    (.chance (.fin 1) _ _ (sh2 (.decision 1 (sh2 (.outcome 4) (.outcome 5))) (.outcome 6))))

theorem Multiple.shape_isMap (φ : K →+* L) {p : K} {p' : L} (hp : p' = φ p) :
    (Multiple.shape p p').IsMap φ :=
  sh2_isMap trivial ⟨fun i => by fin_cases i <;> simp [hp], sh2_isMap (sh2_isMap trivial trivial) trivial⟩

end Examples

open Examples

namespace RF.IsCast

variable {φ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast φ R') (hφ : StrictMono φ)
include hc hφ

theorem eq_one {x : K} {y : L} (e : y = φ x) (h : y = 1) : x = 1 :=
  hφ.injective (e.symm.trans (h.trans (map_one φ).symm))

theorem eq_zero {x : K} {y : L} (e : y = φ x) (h : y = 0) : x = 0 :=
  hφ.injective (e.symm.trans (h.trans (map_zero φ).symm))

theorem nwt (h : R'.NWT) : R.NWT :=
  hc.eq_one hφ (hc _ _ _ _ Shoot.shape (Shoot.shape_isMap φ) _ _ Shoot.v2K).2 h
theorem nut (h : R'.NUT) : R.NUT :=
  hc.eq_one hφ (hc _ _ _ _ Shoot.shape (Shoot.shape_isMap φ) _ _ Shoot.v1K).2 h
theorem ufr (h : R'.UFR) : R.UFR :=
  hc.eq_one hφ (hc _ _ _ _ Shoot.shape (Shoot.shape_isMap φ) _ _ Shoot.v6K).1 h
theorem cfr (h : R'.CFR) : R.CFR :=
  hc.eq_one hφ (hc _ _ _ _ Shoot.shape (Shoot.shape_isMap φ) _ _ Shoot.v4K).1 h
theorem nft (h : R'.NFT) : R.NFT :=
  hc.eq_one hφ (hc _ _ _ _ Throw.shape (Throw.shape_isMap φ) _ _ Throw.v1K).2 h
theorem nud (h : R'.NUD) : R.NUD :=
  hc.eq_one hφ (hc _ _ _ _ Throw.shape (Throw.shape_isMap φ) _ _ Throw.v2K).2 h
theorem mfr (h : R'.MFR) : R.MFR :=
  hc.eq_one hφ (hc _ _ _ _ Throw.shape (Throw.shape_isMap φ) _ _ Throw.v6K).1 h
theorem jfr (h : R'.JFR) : R.JFR :=
  hc.eq_one hφ (hc _ _ _ _ Throw.shape (Throw.shape_isMap φ) _ _ Throw.v6K).1 h

theorem norm (h : R'.Norm) : R.Norm := by
  have hs := hc MinProb.Sg MinProb.ag _ _ (MinProb.shape 0 1 0 1)
    (MinProb.shape_isMap φ (map_zero φ).symm (map_one φ).symm) MinProb.ε MinProb.G
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨hc.eq_one hφ (hs (MinProb.v1K 0 1)).2 h1, hc.eq_one hφ (hs (MinProb.v5K 0 1)).1 h2,
    hc.eq_zero hφ (hs (MinProb.v2K 0 1)).1 h3⟩

theorem opr (h : R'.OPR) : R.OPR := by
  intro p q p' q' h0 hpq hq1 hor
  have hs := hc MinProb.Sg MinProb.ag _ _ (MinProb.shape p q (φ p) (φ q)) (MinProb.shape_isMap φ rfl rfl) MinProb.ε MinProb.G
  have hs' := hc MinProb.Sg MinProb.ag _ _ (MinProb.shape p' q' (φ p') (φ q')) (MinProb.shape_isMap φ rfl rfl) MinProb.ε MinProb.G
  have h' := h (φ p) (φ q) (φ p') (φ q') (by simpa using hφ.monotone h0) (hφ hpq)
    (by simpa using hφ.monotone hq1) (by
      rcases hor with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact .inl ⟨hφ a, by simpa using hφ.monotone b, by rw [c]⟩
      · exact .inr ⟨by simpa using hφ.monotone a, hφ b, by rw [c]⟩)
  have a1 := (hs (MinProb.v1K p q)).2
  have a2 := (hs' (MinProb.v1K p' q')).2
  have b1 := (hs (MinProb.v5K p q)).1
  have b2 := (hs' (MinProb.v5K p' q')).1
  exact ⟨hφ.lt_iff_lt.1 (a1 ▸ a2 ▸ h'.1), hφ.lt_iff_lt.1 (b1 ▸ b2 ▸ h'.2)⟩

theorem mar (h : R'.MAR) : R.MAR := by
  intro p h0 h1
  have hs := hc Multiple.Sg Multiple.ag _ _ (Multiple.shape p (φ p)) (Multiple.shape_isMap φ rfl) Multiple.ε Multiple.G
  have h' := h (φ p) (by simpa using hφ h0) (by simpa using hφ.monotone h1)
  have a1 := (hs (Multiple.v6K p)).1
  have a2 := (hs (Multiple.v5K p)).1
  exact hφ.lt_iff_lt.1 (a1 ▸ a2 ▸ h')

theorem not_nwt (h : ¬ R.NWT) : ¬ R'.NWT := fun h' => h (hc.nwt hφ h')
theorem not_nut (h : ¬ R.NUT) : ¬ R'.NUT := fun h' => h (hc.nut hφ h')
theorem not_ufr (h : ¬ R.UFR) : ¬ R'.UFR := fun h' => h (hc.ufr hφ h')
theorem not_cfr (h : ¬ R.CFR) : ¬ R'.CFR := fun h' => h (hc.cfr hφ h')
theorem not_nft (h : ¬ R.NFT) : ¬ R'.NFT := fun h' => h (hc.nft hφ h')
theorem not_nud (h : ¬ R.NUD) : ¬ R'.NUD := fun h' => h (hc.nud hφ h')
theorem not_mfr (h : ¬ R.MFR) : ¬ R'.MFR := fun h' => h (hc.mfr hφ h')
theorem not_jfr (h : ¬ R.JFR) : ¬ R'.JFR := fun h' => h (hc.jfr hφ h')
theorem not_norm (h : ¬ R.Norm) : ¬ R'.Norm := fun h' => h (hc.norm hφ h')
theorem not_opr (h : ¬ R.OPR) : ¬ R'.OPR := fun h' => h (hc.opr hφ h')
theorem not_mar (h : ¬ R.MAR) : ¬ R'.MAR := fun h' => h (hc.mar hφ h')

end RF.IsCast

/-! ### Positive example axioms carried forward along a cast (used by `LiftK`) -/

theorem castQ_strictMono : StrictMono (Rat.castHom K) := Rat.cast_strictMono
theorem castQ_monotone : Monotone (Rat.castHom K) := castQ_strictMono.monotone

/-! ### The example axioms carried forward along a cast -/

namespace RF.IsCast

open Examples

variable {K' L : Type} [Field K'] [LinearOrder K'] [IsStrictOrderedRing K'] [Field L] [LinearOrder L]
  [IsStrictOrderedRing L] {ψ : K' →+* L} {R : RF K'} {R' : RF L} (hc : R.IsCast ψ R')
include hc

theorem one_of {x : K'} {y : L} (e : y = ψ x) (h : x = 1) : y = 1 := by rw [e, h, map_one]
theorem zero_of {x : K'} {y : L} (e : y = ψ x) (h : x = 0) : y = 0 := by rw [e, h, map_zero]

theorem nwt_pos (h : R.NWT) : R'.NWT :=
  hc.one_of (hc _ _ _ _ Shoot.shape (Shoot.shape_isMap ψ) _ _ Shoot.v2K).2 h
theorem nut_pos (h : R.NUT) : R'.NUT :=
  hc.one_of (hc _ _ _ _ Shoot.shape (Shoot.shape_isMap ψ) _ _ Shoot.v1K).2 h
theorem ufr_pos (h : R.UFR) : R'.UFR :=
  hc.one_of (hc _ _ _ _ Shoot.shape (Shoot.shape_isMap ψ) _ _ Shoot.v6K).1 h
theorem cfr_pos (h : R.CFR) : R'.CFR :=
  hc.one_of (hc _ _ _ _ Shoot.shape (Shoot.shape_isMap ψ) _ _ Shoot.v4K).1 h
theorem nft_pos (h : R.NFT) : R'.NFT :=
  hc.one_of (hc _ _ _ _ Throw.shape (Throw.shape_isMap ψ) _ _ Throw.v1K).2 h
theorem nud_pos (h : R.NUD) : R'.NUD :=
  hc.one_of (hc _ _ _ _ Throw.shape (Throw.shape_isMap ψ) _ _ Throw.v2K).2 h
theorem mfr_pos (h : R.MFR) : R'.MFR :=
  hc.one_of (hc _ _ _ _ Throw.shape (Throw.shape_isMap ψ) _ _ Throw.v6K).1 h
theorem jfr_pos (h : R.JFR) : R'.JFR :=
  hc.one_of (hc _ _ _ _ Throw.shape (Throw.shape_isMap ψ) _ _ Throw.v6K).1 h

theorem norm_pos (h : R.Norm) : R'.Norm := by
  have hs := hc MinProb.Sg MinProb.ag _ _ (MinProb.shape 0 1 0 1)
    (MinProb.shape_isMap ψ (map_zero ψ).symm (map_one ψ).symm) MinProb.ε MinProb.G
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨hc.one_of (hs (MinProb.v1K 0 1)).2 h1, hc.one_of (hs (MinProb.v5K 0 1)).1 h2,
    hc.zero_of (hs (MinProb.v2K 0 1)).1 h3⟩

end RF.IsCast

end Responsibility

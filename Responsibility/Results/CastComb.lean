import Responsibility.Results.CastWeighted
import Responsibility.Results.JFR
import Responsibility.Results.NURcorrect

/-!
# Combinators of responsibility functions preserve cast transport

Pointwise maps commuting with `φ` (`RF.IsCast.map`, the cap `RF.IsCast.cap`), the maximum of the
backward parts (`supB`), the event indicators (`evInd`, `evPos`), the unavoidable responsibility
and the (NUR) correction (`nurCorrect`), the gate (`gate`), the atom maximum (`atomMax`) and the
interiors (`interior`, `labelInterior`) all carry `IsCast`.
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {S : Sig} {O : Type} {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

namespace GTree.SameShape

theorem all_transport : ∀ {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t'),
    Path.all t' = (Path.all t).map h.transport
  | _, _, .outcome _ => rfl
  | _, _, @SameShape.decision _ _ _ _ y child child' h => by
      have e := fun a => all_transport (h a)
      simp only [Path.all, List.map_cons, List.map_flatMap, e]
      congr 1
      exact List.flatMap_congr fun a _ => by refine map_map_eq _ _ _ _ ?_ _; intro x; rfl
  | _, _, @SameShape.ambiguity _ _ _ _ ι child child' h => by
      have e := fun i => all_transport (h i)
      simp only [Path.all, List.map_cons, List.map_flatMap, e]
      congr 1
      exact List.flatMap_congr fun a _ => by refine map_map_eq _ _ _ _ ?_ _; intro x; rfl
  | _, _, @SameShape.chance _ _ _ _ ι p p' child child' h => by
      have e := fun i => all_transport (h i)
      simp only [Path.all, List.map_cons, List.map_flatMap, e]
      congr 1
      exact List.flatMap_congr fun a _ => by refine map_map_eq _ _ _ _ ?_ _; intro x; rfl

theorem possibleOutcomes_transport {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') (σ : Profile S) :
    possibleOutcomes ag G t' σ = (possibleOutcomes ag G t σ).map h.transport := by
  unfold possibleOutcomes
  rw [h.all_transport, List.filter_map]
  congr 1
  refine List.filter_congr fun q _ => ?_
  simp only [Function.comp_apply, h.isOutcome_transport, follows_transport]

theorem posProb_isMap {φ : K → L} (hpos : ∀ x, 0 < φ x ↔ 0 < x) :
    ∀ {t : GTree S O K} {t' : GTree S O L} {h : t.SameShape t'}, h.IsMap φ → ∀ q : Path t,
      (h.transport q).posProb = q.posProb
  | _, _, .outcome _, _, .here => rfl
  | _, _, .decision _ _, _, .here => rfl
  | _, _, .ambiguity _ _, _, .here => rfl
  | _, _, .chance _ _ _ _, _, .here => rfl
  | _, _, .decision _ _, hm, .cons (.dec a) q => posProb_isMap hpos (hm a) q
  | _, _, .ambiguity _ _, hm, .cons (.amb i) q => posProb_isMap hpos (hm i) q
  | _, _, @SameShape.chance _ _ _ _ _ p p' _ _ h, hm, .cons (.chn i) q => by
      show (decide (0 < p' i) && ((h i).transport q).posProb) = (decide (0 < p i) && q.posProb)
      rw [hm.1 i, decide_eq_decide.2 (hpos (p i))]
      exact congrArg _ (posProb_isMap hpos (hm.2 i) q)

theorem atomFam_eq {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {t : GTree S O K}
    {t' : GTree S O L} (h : t.SameShape t') : atomFam ag t' G = atomFam ag t G := by
  unfold atomFam atomOf
  rw [h.atomSets_eq ag G]

end GTree.SameShape

namespace RF.IsCast

variable {φ : K →+* L} {R C : RF K} {R' C' : RF L}

theorem map {f : K → K} {g : L → L} (hf : ∀ x, φ (f x) = g (φ x)) (hc : R.IsCast φ R') :
    (R.map f).IsCast φ (R'.map g) := fun S ag T T' h hm ε _ G p => by
  obtain ⟨h1, h2⟩ := hc S ag T T' h hm ε G p
  exact ⟨by show g _ = φ (f _); rw [h1, hf], by show g _ = φ (f _); rw [h2, hf]⟩

theorem cap (hφ : Monotone φ) (hc : R.IsCast φ R') : R.cap.IsCast φ R'.cap :=
  hc.map fun x => by rw [hφ.map_min, map_one]

theorem supB (hφ : Monotone φ) (hc : R.IsCast φ R') (hc' : C.IsCast φ C') :
    (R.supB C).IsCast φ (R'.supB C') := fun S ag T T' h hm ε _ G p => by
  refine ⟨?_, (hc S ag T T' h hm ε G p).2⟩
  show max _ _ = φ (max _ _)
  rw [hφ.map_max, (hc S ag T T' h hm ε G p).1, (hc' S ag T T' h hm ε G p).1]

theorem evInd : (RF.evInd K).IsCast φ (RF.evInd L) := fun S ag T T' h hm ε _ G p => by
  refine ⟨?_, (map_zero φ).symm⟩
  show (if (h.transport p).inEvent ε then (1 : L) else 0) = φ (if p.inEvent ε then 1 else 0)
  by_cases he : p.inEvent ε
  · rw [if_pos ((h.inEvent_transport ε p).2 he), if_pos he, map_one]
  · rw [if_neg (fun h' => he ((h.inEvent_transport ε p).1 h')), if_neg he, map_zero]

theorem evPos (hφ : StrictMono φ) : (RF.evPos K).IsCast φ (RF.evPos L) :=
  fun S ag T T' h hm ε _ G p => by
  refine ⟨?_, (map_zero φ).symm⟩
  show (if (h.transport p).inEvent ε ∧ (h.transport p).posProb = true then (1 : L) else 0) =
    φ (if p.inEvent ε ∧ p.posProb = true then 1 else 0)
  rw [posProb_isMap (pos_iff_of_strictMono φ hφ) hm p]
  by_cases he : p.inEvent ε ∧ p.posProb = true
  · rw [if_pos ⟨(h.inEvent_transport ε p).2 he.1, he.2⟩, if_pos he, map_one]
  · rw [if_neg (fun h' => he ⟨(h.inEvent_transport ε p).1 h'.1, h'.2⟩), if_neg he, map_zero]

theorem unavoidable (hφ : Monotone φ) (hc : R.IsCast φ R') {I O : Type} [DecidableEq I] (S : Sig)
    (ag : OwnerMap S I) {T : GTree S O K} {T' : GTree S O L} (h : T.SameShape T') (hm : h.IsMap φ)
    (ε : Event O) [DecidablePred ε] (G : Group I) :
    R'.unavoidable ag T' ε G = φ (R.unavoidable ag T ε G) := by
  unfold RF.unavoidable
  rw [← pmin_map hφ (map_zero φ)]
  refine pmin_congr fun σ => ?_
  rw [h.possibleOutcomes_transport ag G σ, lmax_map', ← lmax_map_mono hφ (map_zero φ)]
  exact lmax_congr _ fun q _ => (hc S ag T T' h hm ε G q).1

theorem nurCorrect (hφ : Monotone φ) (hc : R.IsCast φ R') :
    R.nurCorrect.IsCast φ R'.nurCorrect := fun S ag T T' h hm ε _ G p => by
  refine ⟨?_, (hc S ag T T' h hm ε G p).2⟩
  show max (_ - _) 0 = φ (max (_ - _) 0)
  rw [hφ.map_max, map_sub, map_zero, (hc S ag T T' h hm ε G p).1,
    hc.unavoidable hφ S ag h hm ε G]

theorem gate (hφ : StrictMono φ) (hc : R.IsCast φ R') (hc' : C.IsCast φ C') :
    (R.gate C).IsCast φ (R'.gate C') := fun S ag T T' h hm ε _ G p => by
  refine ⟨?_, (hc S ag T T' h hm ε G p).2⟩
  show (if C'.unavoidable ag T' ε G = 0 then R'.Rb S ag T' ε G _ else 0) =
    φ (if C.unavoidable ag T ε G = 0 then R.Rb S ag T ε G p else 0)
  rw [hc'.unavoidable hφ.monotone S ag h hm ε G]
  by_cases hu : C.unavoidable ag T ε G = 0
  · rw [if_pos (by rw [hu, map_zero]), if_pos hu, (hc S ag T T' h hm ε G p).1]
  · rw [if_neg (fun e => hu (hφ.injective (e.trans (map_zero φ).symm))), if_neg hu, map_zero]

theorem atomMax (hφ : Monotone φ) (hc : R.IsCast φ R') : R.atomMax.IsCast φ R'.atomMax := by
  intro I O _ S ag T T' h hm ε _ G p
  constructor
  · show (atomFam ag T' G).sup' ⟨∅, empty_mem_atomFam⟩ (fun M => R'.Rb S (agFict ag M) T' ε {none} _) =
      φ ((atomFam ag T G).sup' ⟨∅, empty_mem_atomFam⟩ fun M => R.Rb S (agFict ag M) T ε {none} p)
    refine (Finset.sup'_congr _ (h.atomFam_eq ag G) fun M _ =>
      (hc S (agFict ag M) T T' h hm ε {none} p).1).trans (comp_sup' hφ _ _ _).symm
  · show (atomFam ag T' G).sup' ⟨∅, empty_mem_atomFam⟩ (fun M => R'.Rf S (agFict ag M) T' ε {none} _) =
      φ ((atomFam ag T G).sup' ⟨∅, empty_mem_atomFam⟩ fun M => R.Rf S (agFict ag M) T ε {none} p)
    refine (Finset.sup'_congr _ (h.atomFam_eq ag G) fun M _ =>
      (hc S (agFict ag M) T T' h hm ε {none} p).2).trans (comp_sup' hφ _ _ _).symm

theorem comp_inf' {ι : Type*} (hφ : Monotone φ) (s : Finset ι) (H : s.Nonempty) (f : ι → K) :
    φ (s.inf' H f) = s.inf' H fun i => φ (f i) :=
  Finset.comp_inf'_eq_inf'_comp H φ fun x y => hφ.map_inf x y

theorem interior (hφ : Monotone φ) (hc : R.IsCast φ R') : R.interior.IsCast φ R'.interior := by
  intro I O _ S ag T T' h hm ε _ G p
  constructor
  · show (allAgents ag S).powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
        (fun H => R'.Rb S ag T' ε (G ∪ H) _) =
      φ ((allAgents ag S).powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
        fun H => R.Rb S ag T ε (G ∪ H) p)
    exact (Finset.inf'_congr _ rfl fun H _ => (hc S ag T T' h hm ε (G ∪ H) p).1).trans
      (comp_inf' hφ _ _ _).symm
  · show (allAgents ag S).powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
        (fun H => R'.Rf S ag T' ε (G ∪ H) _) =
      φ ((allAgents ag S).powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
        fun H => R.Rf S ag T ε (G ∪ H) p)
    exact (Finset.inf'_congr _ rfl fun H _ => (hc S ag T T' h hm ε (G ∪ H) p).2).trans
      (comp_inf' hφ _ _ _).symm

theorem labelInterior (hφ : Monotone φ) (hc : R.IsCast φ R') :
    R.labelInterior.IsCast φ R'.labelInterior := by
  intro I O _ S ag T T' h hm ε _ G p
  constructor
  · show S.ys.toFinset.powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
        (fun N => R'.Rb S (agFict ag (labelsOf ag G ∪ N)) T' ε {none} _) =
      φ (S.ys.toFinset.powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
        fun N => R.Rb S (agFict ag (labelsOf ag G ∪ N)) T ε {none} p)
    exact (Finset.inf'_congr _ rfl fun N _ =>
      (hc S (agFict ag (labelsOf ag G ∪ N)) T T' h hm ε {none} p).1).trans (comp_inf' hφ _ _ _).symm
  · show S.ys.toFinset.powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
        (fun N => R'.Rf S (agFict ag (labelsOf ag G ∪ N)) T' ε {none} _) =
      φ (S.ys.toFinset.powerset.inf' ⟨∅, Finset.empty_mem_powerset _⟩
        fun N => R.Rf S (agFict ag (labelsOf ag G ∪ N)) T ε {none} p)
    exact (Finset.inf'_congr _ rfl fun N _ =>
      (hc S (agFict ag (labelsOf ag G ∪ N)) T T' h hm ε {none} p).2).trans (comp_inf' hφ _ _ _).symm

end RF.IsCast

end Responsibility

import Responsibility.Results.CastWeighted
import Responsibility.Results.PastWeightedCont

/-!
# The continuity axioms are pulled back along an order embedding into an Archimedean field

For `hc : R.IsCast φ R'` with `φ : K →+* L` strictly monotone and `L` Archimedean, (PContJ),
(PCont), (PCont⁺) and (PContReach) of `R'` imply those of `R` (`RF.IsCast.pcontJ`, …).  A
perturbation `T'` of `T` over `K` maps to a perturbation `T'.mapP φ` of `T.mapP φ` at distance
`φ (dist)` (`GTree.SameShape.dist_mapBoth`), and every positive tolerance in `L` lies above the
image of a positive rational.  So every rational failure of continuity is a failure over every
Archimedean ordered field, in particular over `ℝ`.
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {S : Sig} {O : Type} {K L : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

open GTree.SameShape

namespace GTree.SameShape

/-- a perturbation, mapped -/
def mapBoth (φ : K → L) : {t t' : GTree S O K} → t.SameShape t' → (t.mapP φ).SameShape (t'.mapP φ)
  | _, _, .outcome o => .outcome o
  | _, _, .decision y h => .decision y fun a => mapBoth φ (h a)
  | _, _, .ambiguity ι h => .ambiguity ι fun i => mapBoth φ (h i)
  | _, _, .chance ι p p' h => .chance ι (fun i => φ (p i)) (fun i => φ (p' i)) fun i => mapBoth φ (h i)

variable {φ : K →+* L}

theorem transport_mapBoth (φ : K → L) : ∀ {t t' : GTree S O K} (h : t.SameShape t') (q : Path t),
    (mapBoth φ h).transport ((ofMapP φ t).transport q) = (ofMapP φ t').transport (h.transport q)
  | _, _, .outcome _, .here => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .chance _ _ _ _, .here => rfl
  | _, _, .decision _ h, .cons (.dec a) q => congrArg (Path.cons _) (transport_mapBoth φ (h a) q)
  | _, _, .ambiguity _ h, .cons (.amb i) q => congrArg (Path.cons _) (transport_mapBoth φ (h i) q)
  | _, _, .chance _ _ _ h, .cons (.chn i) q => congrArg (Path.cons _) (transport_mapBoth φ (h i) q)

theorem dist_mapBoth (hφ : StrictMono φ) : ∀ {t t' : GTree S O K} (h : t.SameShape t'),
    (mapBoth φ h).dist = φ h.dist
  | _, _, .outcome _ => (map_zero φ).symm
  | _, _, .decision _ h => by
      show lmax (fun a => (mapBoth φ (h a)).dist) _ = φ (lmax (fun a => (h a).dist) _)
      rw [← lmax_map_mono hφ.monotone (map_zero φ)]
      exact lmax_congr _ fun a _ => dist_mapBoth hφ (h a)
  | _, _, .ambiguity _ h => by
      show lmax (fun i => (mapBoth φ (h i)).dist) _ = φ (lmax (fun i => (h i).dist) _)
      rw [← lmax_map_mono hφ.monotone (map_zero φ)]
      exact lmax_congr _ fun i _ => dist_mapBoth hφ (h i)
  | _, _, .chance _ p p' h => by
      show max (lmax (fun i => |φ (p i) - φ (p' i)|) _) (lmax (fun i => (mapBoth φ (h i)).dist) _) =
        φ (max (lmax (fun i => |p i - p' i|) _) (lmax (fun i => (h i).dist) _))
      rw [hφ.monotone.map_max, ← lmax_map_mono hφ.monotone (map_zero φ),
        ← lmax_map_mono hφ.monotone (map_zero φ)]
      congr 1
      · exact lmax_congr _ fun i _ => by rw [← map_sub, abs_map_of_strictMono φ hφ]
      · exact lmax_congr _ fun i _ => dist_mapBoth hφ (h i)

theorem nodesChanged_mapBoth (hφ : StrictMono φ) : ∀ {t t' : GTree S O K} (h : t.SameShape t'),
    (mapBoth φ h).nodesChanged = h.nodesChanged
  | _, _, .outcome _ => rfl
  | _, _, .decision _ h => by
      simp only [nodesChanged, mapBoth, fun a => nodesChanged_mapBoth hφ (h a)]
  | _, _, .ambiguity _ h => by
      simp only [nodesChanged, mapBoth, fun i => nodesChanged_mapBoth hφ (h i)]
  | _, _, .chance _ p p' h => by
      simp only [nodesChanged, mapBoth, fun i => nodesChanged_mapBoth hφ (h i), hφ.injective.eq_iff]

theorem IsMap.posProb (hφ : StrictMono φ) :
    ∀ {t : GTree S O K} {t' : GTree S O L} {h : t.SameShape t'}, h.IsMap φ → t.PosProb → t'.PosProb
  | _, _, .outcome _, _, _ => rfl
  | _, _, .decision _ h, hm, ht => by
      simp only [GTree.PosProb, GTree.posB, List.all_eq_true] at ht ⊢
      exact fun a ha => IsMap.posProb hφ (hm a) (ht a ha)
  | _, _, .ambiguity _ h, hm, ht => by
      simp only [GTree.PosProb, GTree.posB, List.all_eq_true] at ht ⊢
      exact fun a ha => IsMap.posProb hφ (hm a) (ht a ha)
  | _, _, @SameShape.chance _ _ _ _ _ p p' _ _ h, hm, ht => by
      simp only [GTree.PosProb, GTree.posB, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at ht ⊢
      refine ⟨fun i hi => ?_, fun i hi => IsMap.posProb hφ (hm.2 i) (ht.2 i hi)⟩
      rw [hm.1 i]
      exact (pos_iff_of_strictMono φ hφ _).2 (ht.1 i hi)

end GTree.SameShape

/-- below every positive element of an Archimedean field lies the image of a positive scalar -/
theorem exists_pos_map_lt [Archimedean L] (φ : K →+* L) {η : L} (hη : 0 < η) :
    ∃ e : K, 0 < e ∧ φ e < η := by
  obtain ⟨q, hq0, hq⟩ := exists_rat_btwn hη
  refine ⟨(q : K), by exact_mod_cast hq0, ?_⟩
  rw [map_ratCast]
  exact hq

namespace RF.IsCast

variable {φ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast φ R') (hφ : StrictMono φ)
include hc hφ

/-- the two estimates of a perturbation, pulled back -/
theorem pull_estimates {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' : GTree S O K}
    (hT : T.WF) (hT' : T'.WF) (h : T.SameShape T') (ε : Event O) [DecidablePred ε] (G : Group I)
    (p : Path T) (δ : K)
    (H : |R'.Rb S ag (T'.mapP φ) ε G ((mapBoth φ h).transport ((ofMapP φ T).transport p)) -
        R'.Rb S ag (T.mapP φ) ε G ((ofMapP φ T).transport p)| < φ δ ∧
      |R'.Rf S ag (T'.mapP φ) ε G ((mapBoth φ h).transport ((ofMapP φ T).transport p)) -
        R'.Rf S ag (T.mapP φ) ε G ((ofMapP φ T).transport p)| < φ δ) :
    |R.Rb S ag T' ε G (h.transport p) - R.Rb S ag T ε G p| < δ ∧
      |R.Rf S ag T' ε G (h.transport p) - R.Rf S ag T ε G p| < δ := by
  rw [transport_mapBoth, hc.rb hφ _ _ hT', hc.rb hφ _ _ hT, hc.rf hφ _ _ hT', hc.rf hφ _ _ hT,
    ← map_sub, ← map_sub, ← abs_map_of_strictMono φ hφ, ← abs_map_of_strictMono φ hφ] at H
  exact ⟨hφ.lt_iff_lt.1 H.1, hφ.lt_iff_lt.1 H.2⟩

variable [Archimedean L]

theorem pcontJ (h : R'.PContJ) : R.PContJ := by
  intro I O _ S ag T hT ε _ G p δ hδ
  obtain ⟨η', hη', H⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G ((ofMapP φ T).transport p) (φ δ)
    ((pos_iff_of_strictMono φ hφ δ).2 hδ)
  obtain ⟨η, hη, hηlt⟩ := exists_pos_map_lt φ hη'
  refine ⟨η, hη, fun T' h' hT' hd => hc.pull_estimates hφ S ag hT hT' h' ε G p δ ?_⟩
  exact H (T'.mapP φ) (mapBoth φ h') (wf hφ hT')
    (by rw [dist_mapBoth hφ]; exact (hφ.lt_iff_lt.2 hd).trans hηlt)

theorem pcont (h : R'.PCont) : R.PCont := by
  intro I O _ S ag T hT ε _ G p δ hδ
  obtain ⟨η', hη', H⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G ((ofMapP φ T).transport p) (φ δ)
    ((pos_iff_of_strictMono φ hφ δ).2 hδ)
  obtain ⟨η, hη, hηlt⟩ := exists_pos_map_lt φ hη'
  refine ⟨η, hη, fun T' h' hT' hn hd => hc.pull_estimates hφ S ag hT hT' h' ε G p δ ?_⟩
  exact H (T'.mapP φ) (mapBoth φ h') (wf hφ hT') (by rw [nodesChanged_mapBoth hφ]; exact hn)
    (by rw [dist_mapBoth hφ]; exact (hφ.lt_iff_lt.2 hd).trans hηlt)

theorem pcontPos (h : R'.PContPos) : R.PContPos := by
  intro I O _ S ag T hT hP ε _ G p δ hδ
  obtain ⟨η', hη', H⟩ := h S ag (T.mapP φ) (wf hφ hT) ((ofMapP_isMap φ T).posProb hφ hP) ε G
    ((ofMapP φ T).transport p) (φ δ) ((pos_iff_of_strictMono φ hφ δ).2 hδ)
  obtain ⟨η, hη, hηlt⟩ := exists_pos_map_lt φ hη'
  refine ⟨η, hη, fun T' h' hT' hP' hd => hc.pull_estimates hφ S ag hT hT' h' ε G p δ ?_⟩
  exact H (T'.mapP φ) (mapBoth φ h') (wf hφ hT') ((ofMapP_isMap φ T').posProb hφ hP')
    (by rw [dist_mapBoth hφ]; exact (hφ.lt_iff_lt.2 hd).trans hηlt)

theorem pcontReach (h : R'.PContReach) : R.PContReach := by
  intro I O _ S ag T hT ε _ G p hp δ hδ
  obtain ⟨η', hη', H⟩ := h S ag (T.mapP φ) (wf hφ hT) ε G ((ofMapP φ T).transport p)
    (by rw [prob_isMap (ofMapP_isMap φ T)]; exact (pos_iff_of_strictMono φ hφ _).2 hp) (φ δ)
    ((pos_iff_of_strictMono φ hφ δ).2 hδ)
  obtain ⟨η, hη, hηlt⟩ := exists_pos_map_lt φ hη'
  refine ⟨η, hη, fun T' h' hT' hd => hc.pull_estimates hφ S ag hT hT' h' ε G p δ ?_⟩
  exact H (T'.mapP φ) (mapBoth φ h') (wf hφ hT')
    (by rw [dist_mapBoth hφ]; exact (hφ.lt_iff_lt.2 hd).trans hηlt)

theorem not_pcontJ (h : ¬ R.PContJ) : ¬ R'.PContJ := fun h' => h (hc.pcontJ hφ h')
theorem not_pcont (h : ¬ R.PCont) : ¬ R'.PCont := fun h' => h (hc.pcont hφ h')
theorem not_pcontPos (h : ¬ R.PContPos) : ¬ R'.PContPos := fun h' => h (hc.pcontPos hφ h')
theorem not_pcontReach (h : ¬ R.PContReach) : ¬ R'.PContReach := fun h' => h (hc.pcontReach hφ h')

end RF.IsCast

end Responsibility

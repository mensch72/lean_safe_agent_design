import Responsibility.Results.SweepHH
import Responsibility.Results.NSRweak
import Responsibility.Results.CalbSeq

/-!
# Round 4 (agent C): (NSRrob′), (NSRrob) for the closure 2^c

`RF.closure_NSRrob'`: the (GSM) closure of a nonnegative function with (NSR) that vanishes for
groups owning no decision node has (NSRrob′).  Under the hypothesis of (a′) every subgroup
that contains a member owning a node has a safe part (that member's part is safe by itself,
and following the subgroup's part implies following the member's), so (NSR) clears it; every
other subgroup owns no node.  quwods (variant 2) has (NSR) (`quwods_NSR`), so 2^c has (NSRrob′)
and hence (NSRrob).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace RF

variable (R : RF ℚ)

theorem closure_NSRrob' (hN : R.NSR)
    (hz : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ) (ε : Event O)
      [DecidablePred ε] (H : Group I), (∀ z ∈ T.decLabels, ag z ∉ H) → ∀ q : Path T,
        R.Rb S ag T ε H q = 0)
    (hnn : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ) (ε : Event O)
      [DecidablePred ε] (H : Group I) (q : Path T), 0 ≤ R.Rb S ag T ε H q) :
    R.closure.NSRrob' := by
  intro I O _ S ag T hT ε _ G hci σ hσ q hq hf
  apply le_antisymm
  · refine R.closure_Rb_le ag T ε fun H hH => ?_
    by_cases hown : ∃ i ∈ H, ∃ (x : Path T) (y : S.Y), x.subtree.label? = some y ∧ ag y = i
    · obtain ⟨i, hiH, hx⟩ := hown
      have hsi := hσ.2 i (hH hiH) hx
      have hsH : SafeFor ag T ε H σ :=
        fun q' hq' hf' => hsi q' hq' (Path.follows_anti ag (Finset.singleton_subset_iff.2 hiH) σ q' hf')
      exact (hN S ag T hT ε H (fun y hy => hci y (hH hy)) σ hsH q hq
        (Path.follows_anti ag hH σ q hf)).le
    · push Not at hown
      refine (hz S ag T ε H (fun z hz' hzH => ?_) q).le
      obtain ⟨x, hx⟩ := GTree.exists_path_of_mem_decLabels hz'
      exact hown _ hzH x z hx rfl
  · exact (hnn S ag T ε ∅ q).trans (R.le_closure_Rb ag T ε (Finset.empty_subset G) q)

end RF

/-- **2^c has (NSRrob′)** -/
theorem quwods_g_NSRrob' : (quwods (ownerInfos ℚ)).closure.NSRrob' :=
  RF.closure_NSRrob' _ quwods_NSR
    (fun _ ag _ _ _ H h q => pathSum_eq_zero_of_noG ag H h _ q)
    (fun _ ag _ ε _ H q => pathSum_nonneg ag H _ (fun q s _ => dmu_nonneg ownerInfo ag H ε q s) q)

/-- **2^c has (NSRrob)** -/
theorem quwods_g_NSRrob : (quwods (ownerInfos ℚ)).closure.NSRrob := RF.NSRrob'_NSRrob _ quwods_g_NSRrob'

end Responsibility

import Responsibility.Results.LabelClosure
import Responsibility.Results.NSRweak
import Responsibility.Results.RecallDom

/-!
# Round 4 (agent C): variant 8 (odrsuw.i) fails (MAR)

In Fig. 1(d) with `p = 1` the fictitious group owning only the first node (the second node a
stranger's) is charged `1` at the outcome behind the probability-`0` branch (`v₆`): in the
scenario in which the stranger passes, passing at the first node raises the least attainable
probability from `0` to `1`.  The label closure therefore gives `1` at `v₆` and `1` at `v₅`
(`max(2 − p, 1)`), and (MAR) asks for a strict increase.  (The prototype's p✓ was a search
gap; for `0 < p < 1` the values are `1 < 2 − p`.)
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open Examples.Multiple in
theorem odrsuw_i_multiple_v6 : (odrsuw_i ℚ).Rb Sg ag (T 1) ε G (v6 1) = 1 := by decide +kernel
open Examples.Multiple in
theorem odrsuw_i_multiple_v5 : (odrsuw_i ℚ).Rb Sg ag (T 1) ε G (v5 1) = 1 := by decide +kernel

/-- **variant 8 fails (MAR)** -/
theorem odrsuw_i_not_MAR : ¬ (odrsuw_i ℚ).MAR := by
  intro h
  have := h 1 (by norm_num) le_rfl
  rw [odrsuw_i_multiple_v6, odrsuw_i_multiple_v5] at this
  exact lt_irrefl _ this

open Examples RF.ShootIAT GSMlimit NSRweak in
/-- in the hand-over tree with `j` merged into `i` the single agent's plan "go, then safe" is
safe by itself, but the fictitious group owning only the first node is charged `1` at
"go, safe" (the second node is a stranger's who may choose badly) -/
theorem odrsuw_i_merged_o1 : (odrsuw_i ℚ).Rb S'' NSRweak.agM V ε' {false} o1 = 1 := by decide +kernel

open Examples RF.ShootIAT GSMlimit NSRweak in
/-- **variant 8 fails (NSRrob)** (version (a); the prototype's p✗ is confirmed) -/
theorem odrsuw_i_not_NSRrob : ¬ (odrsuw_i ℚ).NSRrob := by
  intro h
  have hsafe : SafeFor NSRweak.agM (V (K := ℚ)) ε' {false} σV := by
    unfold SafeFor
    exact Path.forall_of_all (by decide +kernel)
  have := h S'' NSRweak.agM V wfV ε' {false} (fun y _ => complete y (Finset.mem_univ _)) σV
    ⟨hsafe, fun i hi => by rw [Finset.mem_singleton.1 hi]; exact hsafe⟩ o1 rfl (by decide +kernel)
  rw [odrsuw_i_merged_o1] at this
  norm_num at this

open Examples RF.ShootIAT GSMlimit NSRweak in
/-- **variant 8 fails (DomZeroCI)**: the same plan minimises the merged agent's probability of
harm at the root in every scenario -/
theorem odrsuw_i_not_DomZeroCI : ¬ (odrsuw_i ℚ).DomZeroCI := by
  intro h
  have := h S'' NSRweak.agM V wfV ε' {false} (fun y _ => complete y (Finset.mem_univ _)) σV
    (fun H hH hne => by
      rw [(Finset.Nonempty.subset_singleton_iff hne).1 hH]
      exact rootDom_of_check (by decide +kernel)) o1 rfl (by decide +kernel)
  rw [odrsuw_i_merged_o1] at this
  norm_num at this

end Responsibility

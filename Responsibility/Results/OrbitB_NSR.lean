import Responsibility.Results.NSRweak
import Responsibility.Results.Variant_odrspuw
import Responsibility.Results.RecallDom

/-!
# Variants 10 and 10h fail the weak forms of (NSR) (agent B, round 4)

`no_chain_GSM_IGC_NSRrob'` (`Results/NSRweak.lean`) needs the chain of (DI) and (CFR) only to
charge the shooter `1` at "go, safe" of the hand-over tree `GSMlimit.V`.  Variant 6 does that by
itself (`Rb_odrsuw_V`), and variants 10 and 10h lie above variants 6 and 6h and have (GSM) and (IGC).
So both fail (NSRrob′), (NSRdom) (version (b)) and (NSRmin) (version (c)).  (DomZero-pgr) fails for
10h on the coin witness of `Results/RecallDom.lean` (variant 6h is `1` there).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitB

open Examples RF.ShootIAT GSMlimit NSRweak

theorem Rb_odrsuw_V : (odrsuw (ownerInfos ℚ)).Rb S'' ag'' V ε' {false} o1 = 1 := by decide +kernel
theorem Rb_odrspuw_V : (odrspuw (ownerInfos ℚ)).Rb S'' ag'' V ε' {false} o1 = 1 := by decide +kernel

/-- (GSM), (IGC) and a value `≥ 1` for the shooter at "go, safe" are inconsistent with (NSRrob′) -/
theorem not_NSRrob'_of (R : RF ℚ) (hG : R.GSM) (hIGC : R.IGC)
    (e4 : 1 ≤ R.Rb S'' ag'' V ε' {false} o1) : ¬ R.NSRrob' := by
  intro hN
  have e5 : 1 ≤ R.Rb S'' ag'' V ε' Finset.univ o1 :=
    e4.trans (hG S'' ag'' V wfV ε' {false} Finset.univ (Finset.subset_univ _) o1).1
  have e6 : 1 ≤ R.Rb S'' NSRweak.agM V ε' Finset.univ o1 := by
    have := (hIGC S'' ag'' V wfV ε' Finset.univ false true (Finset.mem_univ _)
      (Finset.mem_univ _) o1).1
    rw [show NSRweak.agM = fun y => if ag'' y = true then false else ag'' y from rfl, this]
    exact e5
  have e7 : R.Rb S'' NSRweak.agM V ε' Finset.univ o1 = 0 :=
    hN S'' NSRweak.agM V wfV ε' Finset.univ (fun y _ => complete y (Finset.mem_univ _)) σV
      σV_robSafe'_merged o1 rfl (by decide +kernel)
  rw [e7] at e6
  norm_num at e6

theorem odrsuw_h_not_NSRrob' : ¬ (odrsuw_h ℚ).NSRrob' :=
  not_NSRrob'_of (odrsuw_h ℚ) (odrsuw_h_GSM hasMax) (odrsuw_h_IGC hasMax)
    (le_of_eq_of_le Rb_odrsuw_V.symm (odrsuw_below_odrsuw_h (Config.mk S'' ag'' V ε' {false} o1 false)))
theorem odrsuw_h_not_NSRdom : ¬ (odrsuw_h ℚ).NSRdom := fun h => odrsuw_h_not_NSRrob' ((odrsuw_h ℚ).NSRdom_NSRrob' h)
theorem odrsuw_h_not_NSRmin' : ¬ (odrsuw_h ℚ).NSRmin := fun h => odrsuw_h_not_NSRrob' ((odrsuw_h ℚ).NSRmin_NSRrob' h)

theorem odrspuw_h_not_NSRrob' : ¬ (odrspuw_h ℚ).NSRrob' :=
  not_NSRrob'_of (odrspuw_h ℚ) odrspuw_h_axioms.2.1 odrspuw_h_axioms.2.2.1
    (le_of_eq_of_le Rb_odrspuw_V.symm (odrspuw_below_odrspuw_h (Config.mk S'' ag'' V ε' {false} o1 false)))
theorem odrspuw_h_not_NSRdom : ¬ (odrspuw_h ℚ).NSRdom := fun h => odrspuw_h_not_NSRrob' ((odrspuw_h ℚ).NSRdom_NSRrob' h)
theorem odrspuw_h_not_NSRmin : ¬ (odrspuw_h ℚ).NSRmin := fun h => odrspuw_h_not_NSRrob' ((odrspuw_h ℚ).NSRmin_NSRrob' h)

open Examples.DomCoin in
theorem odrspuw_h_not_DomZeroPGR : ¬ (odrspuw_h ℚ).DomZeroPGR := by
  intro h
  have := h Sg ag T wf ε G pgr σ (fun H hH hne => by
    rw [(Finset.Nonempty.subset_singleton_iff hne).1 hH]; exact dom) o o_outcome o_follows
  have h6 : (odrspuw (ownerInfos ℚ)).Rb Sg ag T ε G o = 1 := by decide +kernel
  have h1 := odrspuw_below_odrspuw_h (Config.mk Sg ag T ε G o false)
  change (odrspuw (ownerInfos ℚ)).Rb _ _ _ _ _ _ ≤ (odrspuw_h ℚ).Rb _ _ _ _ _ _ at h1
  rw [h6, this] at h1
  norm_num at h1

end OrbitB

end Responsibility

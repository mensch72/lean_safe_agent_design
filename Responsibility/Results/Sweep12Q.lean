import Responsibility.Results.Sweep12P
import Responsibility.Results.RecallJFR
import Responsibility.Results.CalbSeq

/-!
# Sweep, round 3: odrsuw.xky (7zq), (JFRci), (JFRpgr), (BIL)

* odrsuw.z lies below odrsuw.t (`odrsuw_xk_le_odrsuw_t`: the gate lowers variant 6, the single atoms are
  unions of atoms), so odrsuw.xky, the maximum of odrsuw.z and an indicator `≤ 1`, keeps the bound
  `1` of (JFRci) and (JFRpgr).
* (BIL) and (CALb⁰) fail (`Examples.BILgate`): the agent has a clean safe action, so the gate is open; after
  the fair coin the harmful outcome gets the indicator `1`, the harmless one only the risk `1/2`
  (same decisions, different luck).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem odrsuw_xky_le_one_of {I O : Type} [DecidableEq I] {S : Sig} {ag : OwnerMap S I} {T : GTree S O K}
    {ε : Event O} [DecidablePred ε] {G : Group I} {q : Path T}
    (h : (odrsuw_t K).Rb S ag T ε G q ≤ 1) : (odrsuw_xky K).Rb S ag T ε G q ≤ 1 := by
  rw [odrsuw_xky_Rb]
  exact max_le ((odrsuw_xk_le_odrsuw_t S ag T ε G q).trans h) (odrsuw_xky_le_one_of_ev S ag T ε G q)

theorem odrsuw_xky_JFRci : (odrsuw_xky K).JFRci := fun S ag T hT ε _ G hc q hq h3 =>
  odrsuw_xky_le_one_of (odrsuw_t_JFRci S ag T hT ε G hc q hq h3)

theorem odrsuw_xky_JFRpgr : (odrsuw_xky K).JFRpgr := fun S ag T hT ε _ G h1 h2 q hq =>
  odrsuw_xky_le_one_of (odrsuw_t_JFRpgr S ag T hT ε G h1 h2 q hq)

namespace Examples.BILgate

abbrev Sg : Sig := { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 1 }
def ag : Sg.Y → Unit := fun _ => ()
/-- a safe outcome or a fair coin between harm (`1`) and no harm (`2`) -/
def T : GTree Sg (Fin 3) ℚ := .decision 0 ![.outcome 0, .chance (.fin 1) ![1/2, 1/2] ![.outcome 1, .outcome 2]]
def ε (o : Fin 3) : Prop := o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))
def a : Path T := .cons (.dec 1) (.cons (.chn 0) .here)
def b : Path T := .cons (.dec 1) (.cons (.chn 1) .here)
theorem wf : T.WF := by decide +kernel
/-- the two lotteries -/
def ch : Sg.Act 0 → GTree Sg (Fin 3) ℚ := ![.outcome 0, .chance (.fin 1) ![1/2, 1/2] ![.outcome 1, .outcome 2]]
theorem T_eq : T = .decision 0 ch := rfl
theorem lot : ∀ c, (ch c).isLottery = true := by decide

end Examples.BILgate

open Examples.BILgate in
theorem odrsuw_xky_not_BIL : ¬ (odrsuw_xky ℚ).BIL := by
  intro h
  have e := h Sg ag T wf ε {()} a b rfl rfl rfl
  revert e
  decide +kernel

open Examples.BILgate in
/-- (CALb⁰) fails as well: the harmful outcome of the coin gets `1`, (CALb⁰) asks `1/2 − 0` -/
theorem odrsuw_xky_not_CALb0 : ¬ (odrsuw_xky ℚ).CALb0 := by
  intro h
  have e := h Sg ag 0 ch ε {()} wf lot (Finset.mem_singleton_self _) 1 (.cons (.chn 0) .here) rfl
  revert e
  decide +kernel

end Responsibility

import Responsibility.Results.RecallDom
import Responsibility.Results.AtomMax
import Responsibility.Results.NoPContAMF

/-!
# odrsuw.ck (7mn) fails (DomZeroPGR)

The (NUR) correction of odrsuw.ck subtracts the *unavoidable* responsibility, the least over the
group's strategies of the largest variant-6 value at the strategy's possible outcomes.  A
root-dominant plan need not attain this least value: variant 6 charges an action with its largest
shortfall over the reachable members of the information set, while root-dominance weighs the
members by their probabilities.

`Examples.DomWeight`: one agent with one information set of two nodes behind a chance node,
`m1` with probability `9/10` (`x` safe, `y` harmful with probability `1/5`) and `m2` with `1/10`
(`x` harmful, `y` safe).  `x` is root-dominant (likelihood `1/10` against `9/50`), and perfect group
recall holds (no earlier decision of the group).  Variant 6 charges `x` with its shortfall `1` at
`m2` and `y` with `1/5` at `m1`, so the unavoidable responsibility is `1/5` and odrsuw.ck charges
"`m2`, `x`" with `4/5`: **7mn DomZeroPGR ✗** `odrsuw_ck_not_DomZeroPGR`.  (Under complete information
the member is unique and the two notions agree: `odrsuw_ck` keeps (DomZeroCI).)
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace Examples.DomWeight

abbrev Sg : Sig := { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 1 := fun _ => 0
def G : Finset (Fin 1) := {0}

def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- `m1`: `x` safe, `y` a lottery with harm `1/5` -/
def m1 : GTree Sg Bool ℚ :=
  .decision 0 ![.outcome false, .chance (.fin 1) ![1/5, 4/5] ![.outcome true, .outcome false]]
/-- `m2`: `x` harmful, `y` safe -/
def m2 : GTree Sg Bool ℚ := .decision 0 ![.outcome true, .outcome false]
def T : GTree Sg Bool ℚ := .chance (.fin 1) ![9/10, 1/10] ![m1, m2]

/-- the plan `x` -/
def σ : Profile Sg := fun _ => 0

/-- "`m2`, `x`" -/
def o : Path T := .cons (.chn 1) (.cons (.dec 0) .here)

theorem wf : T.WF := by decide +kernel
theorem pgr : T.PerfectGroupRecall ag G := GTree.perfectGroupRecall_of_pgrB (by decide +kernel)
theorem dom : RootDom ag ε T G σ := rootDom_of_check (by decide +kernel)
theorem o_outcome : o.subtree.isOutcome = true := rfl
theorem o_follows : o.follows ag G σ = true := by decide +kernel

theorem Rb_odrsuw_o : Rb_odrsuw ownerInfo ag G ε T o = 1 := by decide +kernel
theorem Rb_odrsuw_ck_o : (odrsuw_ck (K := ℚ)).Rb Sg ag T ε G o = 4 / 5 := by decide +kernel

end Examples.DomWeight

open Examples.DomWeight in
/-- **odrsuw.ck fails (DomZero-pgr)** -/
theorem odrsuw_ck_not_DomZeroPGR : ¬ (odrsuw_ck (K := ℚ)).DomZeroPGR := by
  intro h
  have := h Sg ag T wf ε G pgr σ (fun H hH hne => by
    rw [(Finset.Nonempty.subset_singleton_iff hne).1 hH]; exact dom) o o_outcome o_follows
  rw [Rb_odrsuw_ck_o] at this
  norm_num at this

/-!
# odrsuw.ck (7mn) fails (IZPn)

The unavoidable responsibility of the correction takes the largest variant-6 value over *all*
possible outcomes of a strategy, those behind probability-`0` branches included, and variant 6
charges a step behind such a branch with the shortfall of its information set at the reachable
members.  `Examples.IZPunav`: one agent; after a chance node, with probability `1`, the node `m`
of label `u` (`x` safe, `y` to an ambiguity node over two nodes of label `v` with opposite
harmful actions), with probability `0` a copy of `u` whose actions both lead to nodes of label
`v`.  Before the removal of the probability-`0` branch every strategy has a possible outcome
with a `v`-step, charged `1` in the scenario where its action is the harmful one, so the
unavoidable responsibility is `1` and "`y`, first possibility, harmful" is charged `0`; after the
removal the plan `x` has the single outcome "safe", charged `0`, and the same outcome is charged
`1`.  The removal keeps the nesting of `u` above `v`, so (IZPn) applies:
**7mn IZPn ✗** `odrsuw_ck_not_IZPn`.
-/

namespace Examples.IZPunav

/-- labels `0` (`u`) and `1` (`v`), two actions each; one agent -/
abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 1 := fun _ => 0
def G : Finset (Fin 1) := {0}

def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

def v1 : GTree Sg Bool ℚ := .decision 1 ![.outcome true, .outcome false]
def v2 : GTree Sg Bool ℚ := .decision 1 ![.outcome false, .outcome true]
/-- the reached copy of `u` -/
def mP : GTree Sg Bool ℚ := .decision 0 ![.outcome false, .ambiguity (.fin 1) ![v1, v2]]
def w : GTree Sg Bool ℚ := .decision 1 ![.outcome false, .outcome false]
/-- the copy of `u` behind the probability-`0` branch -/
def mZ : GTree Sg Bool ℚ := .decision 0 ![w, w]

def pz : (Ix.opt (Ix.fin 0)).T → ℚ := fun j => j.elim 0 fun _ => 1
def cz : (Ix.opt (Ix.fin 0)).T → GTree Sg Bool ℚ := fun j => j.elim mZ fun _ => mP

def T : GTree Sg Bool ℚ := .chance (.opt (.fin 0)) pz cz
def T' : GTree Sg Bool ℚ := .chance (.fin 0) (fun i => pz (some i)) fun i => cz (some i)

def h : Ctx (SigHom.id Sg) Responsibility.IZP T T' := .here (IZP.zero (.fin 0) pz cz rfl)

theorem wfT : T.WF := by decide +kernel
theorem wfT' : T'.WF := by decide +kernel

/-- "`y`, first possibility, harmful" -/
def o : Path T' := .cons (.chn 0) (.cons (.dec 1) (.cons (.amb 0) (.cons (.dec 0) .here)))
def ob : Path T := .cons (.chn (some 0)) (.cons (.dec 1) (.cons (.amb 0) (.cons (.dec 0) .here)))

theorem back_o : h.back IZP.bk o = ob := rfl

theorem condn : ∀ pr : Sg.Y × Sg.Y, ag pr.1 = ag pr.2 → (pr ∈ T.nestPairs ↔ pr ∈ T'.nestPairs) := by
  decide +kernel

theorem mn_after : (odrsuw_ck (K := ℚ)).Rb Sg ag T' ε G o = 1 := by decide +kernel
theorem mn_before : (odrsuw_ck (K := ℚ)).Rb Sg ag T ε G ob = 0 := by decide +kernel

end Examples.IZPunav

open Examples.IZPunav in
/-- **odrsuw.ck fails (IZPn)** -/
theorem odrsuw_ck_not_IZPn : ¬ (odrsuw_ck (K := ℚ)).IZPn := by
  intro hR
  have e := (hR Sg ag wfT wfT' h ε G condn o).1 rfl
  rw [back_o, mn_after, mn_before] at e
  norm_num at e

end Responsibility

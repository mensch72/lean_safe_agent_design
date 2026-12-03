import Responsibility.Results.NSRweak
import Responsibility.Results.ClosureInstances

/-!
# 2^c fails (NSRdom)

`Examples.NSRdom_quwods_g`: the group `{i, k}` and an outsider `j`.  `i` chooses `a`, a fair coin between
a safe outcome and `i`'s second node, or `b`, a lottery with harm `1/4`.  At the second node `i`
chooses `u` or `w`; after either, `j` (one information set over both nodes) chooses `α` or `β`, and
one of `j`'s choices hands over to a node of `k` (fix: safe, no fix: harm), the other ends safely,
`u` and `w` exposing `k` on opposite choices of `j`.  The plan "`a`, `u`, fix, fix" is safe, and it
meets the domination condition at "`a`, safe": at the root `a` attains the least likelihood of
harm (`0`, since for every behaviour of `j` and `k` one of `u`, `w` avoids the exposed node),
against `1/4` for `b`; no other node of the group lies on the path.  Yet the closure of quwods
(variant 2) charges `{i, k}` with `1/4` there: **2^c NSRdom ✗** `quwods_g_not_NSRdom` (variant 2
itself gives `0`).
-/

namespace Responsibility

namespace Examples.NSRdom_quwods_g

abbrev Sg : Sig := { Y := Fin 5, ys := [0, 1, 2, 3, 4], mem_ys := by decide, act := fun _ => .fin 1 }
def ag : Sg.Y → Fin 3 := ![0, 0, 2, 1, 1]
def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))
def G : Finset (Fin 3) := {0, 1}
def Z : GTree Sg Bool ℚ :=
  .decision 1 ![.decision 2 ![.decision 3 ![.outcome false, .outcome true], .outcome false],
    .decision 2 ![.outcome false, .decision 4 ![.outcome false, .outcome true]]]
def T : GTree Sg Bool ℚ :=
  .decision 0 ![.chance (.fin 1) ![1/2, 1/2] ![Z, .outcome false],
    .chance (.fin 1) ![1/4, 3/4] ![.outcome true, .outcome false]]
def σ : Profile Sg := fun _ => 0
def o : Path T := .cons (.dec 0) (.cons (.chn 1) .here)

theorem wf : T.WF := by decide +kernel
theorem ci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1 := by decide +kernel

theorem domSafe : DomSafe ag T ε G σ o := by
  refine ⟨?_, fun H hH _ x hx y hlab hyH τ r => ?_⟩
  · unfold SafeFor
    exact Path.forall_of_all (by decide +kernel)
  · have key : ∀ H ∈ G.powerset, ∀ x ∈ o.prefixes, ∀ y, x.1.subtree.label? = some y → ag y ∈ H →
        (Sg.allProfiles.all fun τ => T.allRes.all fun r =>
          decide ((pmin fun σ' => likeAt ag H ε (Function.update σ' y (σ y)) τ T r x.1) =
            pmin fun σ' => likeAt ag H ε σ' τ T r x.1)) = true := by
      decide +kernel
    have := key H (Finset.mem_powerset.2 hH) x hx y hlab hyH
    simp only [List.all_eq_true, decide_eq_true_eq] at this
    exact this τ (Sg.mem_allProfiles τ) r (T.mem_allRes r)

theorem val : (quwods (ownerInfos ℚ)).closure.Rb Sg ag T ε G o = 1 / 4 := by decide +kernel

end Examples.NSRdom_quwods_g

open Examples.NSRdom_quwods_g in
/-- **2^c fails (NSRdom)** -/
theorem quwods_g_not_NSRdom : ¬ (quwods (ownerInfos ℚ)).closure.NSRdom := by
  intro h
  have := h Sg ag T wf ε G ci σ o rfl (by decide +kernel) domSafe
  rw [val] at this
  norm_num at this

end Responsibility

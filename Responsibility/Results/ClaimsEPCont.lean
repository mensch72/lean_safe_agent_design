import Responsibility.Results.NoPContAMF
import Responsibility.Results.GapsA3
import Responsibility.Results.ICT
import Responsibility.Results.WeightedInv
import Responsibility.Results.WeightedFail
import Responsibility.Results.CastWeighted
import Responsibility.Results.CastExamples

/-!
# (PContJ) for a class of measures; keeping the unreachable case costs (IZP)
(`paper_v2/CLAIMS.md`, S5, S7, D17)

**S5.**  The class of measures "that judge an agent only by the situations it could actually be
in" is made precise as `RF.ZeroBlind`: (IZPn) (a branch of probability zero may be deleted,
as long as no nesting of one agent's labels is removed) together with the further axioms of
`no_PContJ_IZPn_LocPos_Norm`: (IOAci), (FIU), (AMFn), (ISTna), (MBF), (NSRdom), (LocPos), (Norm),
(Reindex), (Anon), (ULI).  Every member fails (PContJ) (`ZeroBlind.not_PContJ`), and eodpsuw.t is
a member (`eodpsuw_t_ZeroBlind`), so `eodpsuw_t_not_PContJ'` re-derives its (PContJ) failure from the
class.

**S7.**  In the residual-jump tree `ZeroReach.T p` (the example of the paper's paragraph on
(PContJ): the agent cannot tell `u2`, where both actions are safe, from `U1`, reached only
through a chance branch of probability `p`), a measure *keeps counting the unreachable case*
if its value at `u2` stays positive at `p = 0`.  Then it fails (IZPn), hence (IZP), as soon as
it has (MBF) and (NSRdom) (`keepCount_not_IZPn`): deleting the branch of probability `0`
leaves a tree all of whose outcomes are safe.  A continuous measure with a uniform positive
value for `p ∈ (0, 1)` keeps counting (`PContJ_keepCount`), so it fails (IZPn)
(`PContJ_not_IZPn`).

**D17.**  (NSRdom) clears a *safe* plan that is optimal in every scenario.  The converse of
(NSRdom) fails for eodpsuw.t: an unsafe plan in a tree where the harm cannot be avoided gets `0`
at every outcome it allows (`eodpsuw_t_zero_not_DomSafe`).  A safe plan alone does not guarantee
`0` either (`eodpsuw_t_not_NSR`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

/-- the class of measures that ignore branches of probability zero (in the form (IZPn)) and
have the further axioms of `no_PContJ_IZPn_LocPos_Norm` -/
structure ZeroBlind (R : RF K) : Prop where
  IZPn : R.IZPn
  IOAci : R.IOAci
  FIU : R.FIU
  AMFn : R.AMFn
  ISTna : R.ISTna
  MBF : R.MBF
  NSRdom : R.NSRdom
  LocPos : R.LocPos
  Norm : R.Norm
  Reindex : R.Reindex
  Anon : R.Anon
  ULI : R.ULI

/-- **(S5)** every measure of the class fails (PContJ) -/
theorem ZeroBlind.not_PContJ {R : RF K} (h : R.ZeroBlind) : ¬ R.PContJ := fun hP =>
  no_PContJ_IZPn_LocPos_Norm R hP h.IZPn h.IOAci h.FIU h.AMFn h.ISTna h.MBF h.NSRdom h.LocPos
    h.Norm h.Reindex h.Anon h.ULI

end RF

/-- **(S5)** eodpsuw.t belongs to the class -/
theorem eodpsuw_t_ZeroBlind : (eodpsuw_t K).ZeroBlind where
  IZPn := eodpsuw_t_IZPn
  IOAci := eodpsuw_t_IOAci
  FIU := eodpsuw_t_FIU
  AMFn := RF.atomClosure_AMFn _ eodpsuw_AMF
  ISTna := (eodpsuw_t K).ISTna_of_ISTout eodpsuw_t_ISTout
  MBF := eodpsuw_t_MBF
  NSRdom := eodpsuw_t_NSRdom
  LocPos := eodpsuw_t_LocPos
  Norm := RF.IsCast.norm_pos (eodpsuw_t_isCast (Rat.castHom K) castQ_strictMono) eodpsuw_t_Norm
  Reindex := eodpsuw_t_Reindex
  Anon := eodpsuw_t_Anon
  ULI := eodpsuw_t_ULI

/-- eodpsuw.t fails (PContJ), as a member of the class -/
theorem eodpsuw_t_not_PContJ' : ¬ (eodpsuw_t K).PContJ := eodpsuw_t_ZeroBlind.not_PContJ

open Examples Examples.ZeroReach in
/-- **(S7)** a measure with (MBF) and (NSRdom) that keeps counting the unreachable case (a
positive value at `u2` of `T 0`) fails (IZPn) -/
theorem keepCount_not_IZPn (R : RF K) (hM : R.MBF) (hN : R.NSRdom)
    (hk : 0 < R.Rf Sg ag (T (0 : K)) MinProb.ε G (vu2 (0 : K))) : ¬ R.IZPn := fun hZ =>
  absurd (Rf_T0_le_zero_dom R hZ hM hN) (not_le.2 hk)

/-- (S7) the same for the unrestricted (IZP) -/
theorem keepCount_not_IZP (R : RF K) (hM : R.MBF) (hN : R.NSRdom)
    (hk : 0 < R.Rf Examples.ZeroReach.Sg Examples.ZeroReach.ag (Examples.ZeroReach.T 0)
      Examples.MinProb.ε Examples.ZeroReach.G (Examples.ZeroReach.vu2 0)) : ¬ R.IZP :=
  fun hZ => keepCount_not_IZPn R hM hN hk (R.IZPn_of_IZP hZ)

open Examples Examples.ZeroReach in
/-- (S7) a continuous measure with a uniform positive value at `u2` for `p ∈ (0, 1)` keeps
counting the unreachable case at `p = 0` -/
theorem PContJ_keepCount (R : RF K) (hP : R.PContJ) (c : K) (hc : 0 < c)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (T p) MinProb.ε G (vu2 p)) :
    0 < R.Rf Sg ag (T (0 : K)) MinProb.ε G (vu2 (0 : K)) :=
  (half_pos hc).trans (PContJ_pos R hP c hc hL)

open Examples Examples.ZeroReach in
/-- **(S7)** so a continuous measure with (MBF) and (NSRdom) that charges the harmful case for
`p ∈ (0, 1)` fails (IZPn) -/
theorem PContJ_not_IZPn (R : RF K) (hP : R.PContJ) (hM : R.MBF) (hN : R.NSRdom) (c : K)
    (hc : 0 < c) (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (T p) MinProb.ε G (vu2 p)) :
    ¬ R.IZPn :=
  keepCount_not_IZPn R hM hN (PContJ_keepCount R hP c hc hL)

/-! ### (D17) the converse of (NSRdom) -/

namespace Examples.NSRconv

abbrev Sg : Sig := { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 1 }
def ag : Sg.Y → Fin 1 := fun _ => 0
def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- a fair coin decides the harm, whatever the agent does -/
def C : GTree Sg Bool ℚ := .chance (.fin 1) ![1 / 2, 1 / 2] ![.outcome true, .outcome false]
def T : GTree Sg Bool ℚ := .decision 0 ![C, C]

theorem wf : T.WF := by decide +kernel

/-- the plan: action `0` -/
def σ0 : Profile Sg := fun _ => 0

/-- the harmful outcome after action `0` -/
def xh : Path T := .cons (.dec 0) (.cons (.chn 0) .here)

theorem vals : ∀ x : Path T, x.subtree.isOutcome = true → (eodpsuw_t ℚ).Rb Sg ag T ε Finset.univ x = 0 :=
  Path.forall_of_all (by decide +kernel)

theorem follows_xh : xh.follows ag Finset.univ σ0 = true := by decide +kernel

theorem not_safe : ¬ SafeFor ag T ε Finset.univ σ0 := fun h =>
  h xh rfl follows_xh (by decide +kernel)

end Examples.NSRconv

open Examples.NSRconv in
/-- **(D17)** the converse of (NSRdom) fails for eodpsuw.t: under complete information a plan
can get `0` at every outcome it allows without meeting (NSRdom)'s hypothesis (it is not even
safe: the harm is left to chance whatever the agent does) -/
theorem eodpsuw_t_zero_not_DomSafe :
    (∀ y, ag y ∈ (Finset.univ : Finset (Fin 1)) → T.countLabel y ≤ 1) ∧
    (∀ x : Path T, x.subtree.isOutcome = true → x.follows ag Finset.univ σ0 = true →
      (eodpsuw_t ℚ).Rb Sg ag T ε Finset.univ x = 0) ∧
    ¬ DomSafe ag T ε Finset.univ σ0 xh :=
  ⟨by decide +kernel, fun x hx _ => vals x hx, fun h => not_safe h.1⟩

end Responsibility

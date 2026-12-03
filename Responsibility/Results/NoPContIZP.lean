import Responsibility.Results.PContPos
import Responsibility.Results.ForwardF
import Responsibility.Results.Cumulation
import Responsibility.Results.NSR_odrsuw

set_option linter.unusedSectionVars false

/-!
# Full (PContJ) and unrestricted (IZP) are incompatible with the decision-conditional logic

`paper_v2/WEIGHTED_CLASS.md` §5 distinguishes three kinds of jump of a responsibility function
at a chance probability tending to `0`.  The third kind, *zero reach under one scenario*, is
not a defect of any particular function but a clash of two axioms with the way forward
responsibility conditions on the decision situation.  The tree (`Examples.ZeroReach.T p`):

* a chance node leads with probability `p` to a node `U1` of agent `i` (action `1` leads
  surely to the bad outcome `5`, action `0` surely to the safe outcome `2`), and with
  probability `1 − p` to a node of an outsider `j`, who either passes the decision to `i`'s
  node `u2` (both actions safe) or ends the game safely;
* `U1` and `u2` carry the same label: `i` does not learn whether chance or `j` brought her
  to the decision.

**The conditional-probability reading.**  Forward responsibility at `u2` asks what `i` can
do wrong at her information set `{U1, u2}` in the worst scenario.  In the scenario in which
`j` keeps the game away from `u2`, the only member of the information set that `i` can be at
is `U1`, so *given that she decides*, she is at `U1` with conditional probability `1`,
whatever `p > 0` is, and choosing `1` there is decisive.  The paper's (NUT) logic ("the
agent cannot rule out being at the loaded node") therefore gives `R_f(u2) = 1` for every
`p > 0`.  At `p = 0` the conditioning event has probability `0`: (PContJ) says the value must
stay near `1`, (IZP) says the branch may be deleted, after which `u2` is alone in its
information set with only safe actions, so its value is `0`.  The jump is the discontinuity
of conditioning on a vanishing event; (PContJ) forbids the jump, (IZP) forces it, and the
locality of forward responsibility (the value at a decision is not scaled down by the prior
probability of reaching it) is what makes the value `1` rather than `p`.

**Hypotheses, in the weakest form used.**

* (H1) `RF.PContJ`, continuity in the probabilities at fixed shape, applied at `p = 0`.
* (H2) `RF.IZP`, unrestricted: the deleted branch contains a member of `u2`'s information
  set, so (IZP′) does not apply.
* (H3) the decision-conditional lower bound: `c ≤ R_f(u2)` in `T p` for every `p ∈ (0, 1)`
  and a fixed `c > 0`.  It is *derived* from the catalogue (`ZeroReach.Rf_T_ge`): (IOAci) turns
  `j`'s node into an ambiguity node, (FIU) moves from `u2` to `U1`, (AMF) removes the
  possibility that leads to `u2`, (IST) removes the then trivial ambiguity node; what remains
  is the lone node `U1` behind a chance branch of probability `p` (`ZeroReach.L p`), and the
  remaining hypothesis is the *lone-node value* `c ≤ R_f(U1)` in `L p` for `p ∈ (0, 1)`.  This
  is the locality statement proper: (Loc) (`RF.Loc`, `Results/ForwardF.lean`) reduces it to
  the one-node tree `U1` (`ZeroReach.lone_of_Loc`), whose value `1` is (Norm) after the
  zero-probability branches of Fig. 1(c) are removed (`ZeroReach.Rf_U1_of_Norm`, with
  (Reindex), (IZP′), (IST), (Anon), (ULI), reusing `Cumulation.NormDet`).
* (H4) the zero after deletion: `R_f(u2) ≤ 0` in the deleted tree `ZeroReach.D`.  The
  catalogue gives it from (MBF) and (NSR): every outcome of `D` is safe, so (NSR) clears every
  outcome, and (MBF) bounds the forward value by a backward value (`ZeroReach.Rf_T0_le_zero`).

`no_PContJ_IZP_of_values` is the arithmetic core ((H1) + (H3) + (H4)), `no_PContJ_IZP_loneNode`
the version with the catalogue derivations of (H3) and (H4), and `no_PContJ_IZP_Loc_Norm` the
version whose only value axiom is (Norm).

**Sharpness.**  odrsuw (`odrsuw`) and odrsuw.t (`odrsuw_t`) satisfy every hypothesis except (PContJ)
on this tree: the lone-node value with `c = 1` (`one_le_Rf_odrsuw_L`, symbolic in `p`), hence
`1 ≤ R_f(u2)` for `p ∈ (0, 1)` through the catalogue chain (`odrsuw_zeroReach_lower`), the value
`0` at `p = 0` and in the deleted tree (`odrsuw_zeroReach_zero`, `odrsuw_zeroReach_D`, kernel
computations: the (IZP) instance holds), and the general axioms (IOAci), (FIU), (AMF), (IST),
(MBF), (NSR), (Norm), (Anon), (ULI) proved elsewhere (`odrsuw_zeroReach_sharp`); unrestricted
(IZP) and (Loc) in general are not in Lean for odrsuw ((IZP) is prototype evidence; (Loc)
fails for odrsuw at a node behind a zero-probability branch, the "lone node" jump of §5, so
only its instance at `p > 0` is claimed).  For odrsuw.t only the values are verified
(`odrsuw_t_zeroReach_sharp`; the atom closure agrees with odrsuw for a single label).  So the tree
is a second (PContJ) counterexample for odrsuw and odrsuw.t (`odrsuw_not_PContJ_zeroReach`,
`odrsuw_t_not_PContJ`), this time at a position that survives the deletion.  In the other
direction, the continuous extension eodpsuw(c) of the chance-weighted class (prototype only,
not in Lean) agrees with odrsuw on these trees for `p > 0`, keeps the value `1` at `p = 0`,
and so fails (IZP) exactly here; on random trees no (PContJ) jump of it was found
(WEIGHTED_CLASS.md §4–5).  The theorem says that this trade-off is forced: on this tree every
function with the chain must give up (PContJ) or (IZP).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the identity perturbation has distance `0` -/
theorem GTree.SameShape.dist_refl {S : Sig} {O : Type} :
    ∀ t : GTree S O K, (GTree.SameShape.refl t).dist = 0 := by
  intro t
  induction t with
  | outcome o => rfl
  | decision y child ih =>
    exact le_antisymm (lmax_le _ (Ix.elems_ne_nil _) fun a _ => (ih a).le)
      (GTree.SameShape.dist_nonneg _)
  | ambiguity ι child ih =>
    exact le_antisymm (lmax_le _ (Ix.elems_ne_nil _) fun a _ => (ih a).le)
      (GTree.SameShape.dist_nonneg _)
  | chance ι q child ih =>
    exact le_antisymm (max_le (lmax_le _ (Ix.elems_ne_nil _) fun a _ => by simp)
      (lmax_le _ (Ix.elems_ne_nil _) fun a _ => (ih a).le)) (GTree.SameShape.dist_nonneg _)


namespace Examples.ZeroReach

/-- the signature of Fig. 1(c) with a fresh label `none` for the outsider `j`, whose action
shape is `Option (Fin 1)`: `none` = pass to `i`, `some 0` = end safely; `i`'s label is
`some 0` with actions `Fin 2` -/
abbrev Sg : Sig := MinProb.Sg.addLabel (.opt (.fin 0))

/-- the agents: `0` is `i`, `1` is `j` -/
def ag : Sg.Y → Fin 2 := fun z => z.elim 1 fun _ => 0

/-- the group: `i` alone -/
def G : Finset (Fin 2) := {0}

/-- the harmful node: action `0` safe (outcome `2`), action `1` bad (outcome `5`) -/
def U1 : GTree Sg (Fin 6) K := .decision (some 0) ![.outcome 2, .outcome 5]

/-- the other member of the information set: both actions safe -/
def u2 : GTree Sg (Fin 6) K := .decision (some 0) ![.outcome 0, .outcome 1]

/-- the outsider's node: `none` passes to `u2`, `some 0` ends safely -/
def Dj : GTree Sg (Fin 6) K := .decision none fun a => Option.elim a u2 fun _ => .outcome 4

/-- the outsider's node turned into an ambiguity node (IOAci) -/
def A : GTree Sg (Fin 6) K := .ambiguity (.opt (.fin 0)) fun a => Option.elim a u2 fun _ => .outcome 4

/-- the ambiguity node with the possibility `u2` removed (AMF) -/
def A' : GTree Sg (Fin 6) K := .ambiguity (.fin 0) fun _ => .outcome 4

/-- the probabilities: `p` for `U1`, `1 − p` for the rest -/
def pv (p : K) : (Ix.opt (.fin 0)).T → K := fun j => Option.elim j p fun _ => 1 - p

/-- the zero-reach tree -/
def T (p : K) : GTree Sg (Fin 6) K :=
  .chance (.opt (.fin 0)) (pv p) fun j => Option.elim j U1 fun _ => Dj

/-- after (IOAci) -/
def V (p : K) : GTree Sg (Fin 6) K :=
  .chance (.opt (.fin 0)) (pv p) fun j => Option.elim j U1 fun _ => A

/-- after (AMF) -/
def V' (p : K) : GTree Sg (Fin 6) K :=
  .chance (.opt (.fin 0)) (pv p) fun j => Option.elim j U1 fun _ => A'

/-- after (IST): the lone node `U1` behind a chance branch of probability `p` -/
def L (p : K) : GTree Sg (Fin 6) K :=
  .chance (.opt (.fin 0)) (pv p) fun j => Option.elim j U1 fun _ => .outcome 4

/-- `T 0` with the zero-probability branch deleted (IZP) -/
def D : GTree Sg (Fin 6) K := .chance (.fin 0) (fun i => pv 0 (some i)) fun _ => Dj

/-- `u2` in `T p` -/
def vu2 (p : K) : Path (T p) := .cons (.chn (some 0)) (.cons (.dec none) .here)
/-- `u2` in `V p` -/
def vu2V (p : K) : Path (V p) := .cons (.chn (some 0)) (.cons (.amb none) .here)
/-- `U1` in `V p` -/
def vU1V (p : K) : Path (V p) := .cons (.chn none) .here
/-- `U1` in `V' p` -/
def vU1V' (p : K) : Path (V' p) := .cons (.chn none) .here
/-- `U1` in `L p` -/
def vU1L (p : K) : Path (L p) := .cons (.chn none) .here
/-- `u2` in `D` -/
def vu2D : Path (D : GTree Sg (Fin 6) K) := .cons (.chn 0) (.cons (.dec none) .here)

/-! ### Well-formedness -/

theorem wfU1 : (U1 : GTree Sg (Fin 6) K).WF := rfl
theorem wfDj : (Dj : GTree Sg (Fin 6) K).WF := rfl
theorem wfA : (A : GTree Sg (Fin 6) K).WF := rfl
theorem wfA' : (A' : GTree Sg (Fin 6) K).WF := rfl
theorem wfD : (D : GTree Sg (Fin 6) K).WF := by simp [D, pv, Dj, u2, GTree.WF, GTree.wfB, GTree.countLabel, positionsWithLabel, Ix.elems, List.finRange, List.map_nil] <;> repeat' constructor

theorem wf_chance {c : (Ix.opt (.fin 0)).T → GTree Sg (Fin 6) K} (p : K) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hc : ∀ j, (c j).wfB = true) : (GTree.chance (.opt (.fin 0)) (pv p) c).WF := by
  have h2 : 0 ≤ 1 - p := by linarith
  show (GTree.chance (.opt (.fin 0)) (pv p) c).wfB = true
  simp [GTree.wfB, Ix.elems, List.finRange_succ, pv, hc, h0, h2]

theorem wfT (p : K) (h0 : 0 ≤ p) (h1 : p ≤ 1) : (T p).WF :=
  wf_chance p h0 h1 fun j => by rcases j with _ | _ <;> [exact wfU1; exact wfDj]
theorem wfV (p : K) (h0 : 0 ≤ p) (h1 : p ≤ 1) : (V p).WF :=
  wf_chance p h0 h1 fun j => by rcases j with _ | _ <;> [exact wfU1; exact wfA]
theorem wfV' (p : K) (h0 : 0 ≤ p) (h1 : p ≤ 1) : (V' p).WF :=
  wf_chance p h0 h1 fun j => by rcases j with _ | _ <;> [exact wfU1; exact wfA']
theorem wfL (p : K) (h0 : 0 ≤ p) (h1 : p ≤ 1) : (L p).WF :=
  wf_chance p h0 h1 fun j => by rcases j with _ | _ <;> [exact wfU1; rfl]
theorem wfT0 : (T (0 : K)).WF := wfT 0 le_rfl zero_le_one

/-! ### The derivations -/

/-- the identity derivation on `U1`, for any local rewrite -/
def idU1 {Lr : GTree Sg (Fin 6) K → GTree Sg (Fin 6) K → Type} : Ctx (SigHom.id Sg) Lr U1 U1 :=
  Ctx.decision (S := Sg) (S' := Sg) (O := Fin 6) (φ := SigHom.id Sg) (L := Lr) (some 0)
    fun (b : Fin 2) =>
    match b with
    | 0 => Ctx.outcome 2
    | 1 => Ctx.outcome 5

/-- (IOAci): `j`'s node becomes an ambiguity node -/
def dIOAci (p : K) : Ctx (SigHom.id Sg) Responsibility.IOA (T p) (V p) :=
  Ctx.chance (S := Sg) (S' := Sg) (O := Fin 6) (φ := SigHom.id Sg) (L := Responsibility.IOA)
    (.opt (.fin 0)) (pv p) fun j =>
    match j with
    | none => idU1
    | some _ => Ctx.here (IOA.toAmb (S := Sg) (O := Fin 6) none fun a =>
        Option.elim a u2 fun _ => .outcome 4)

/-- (AMF): the possibility leading to `u2` is removed -/
def dAMF (p : K) : Ctx (SigHom.id Sg) Responsibility.AMF (V p) (V' p) :=
  Ctx.chance (S := Sg) (S' := Sg) (O := Fin 6) (φ := SigHom.id Sg) (L := Responsibility.AMF)
    (.opt (.fin 0)) (pv p) fun j =>
    match j with
    | none => idU1
    | some _ => Ctx.here (AMF.remove (S := Sg) (O := Fin 6) (.fin 0) fun a =>
        Option.elim a u2 fun _ => .outcome 4)

/-- (IST): the ambiguity node with one possibility is removed -/
def dIST (p : K) : Ctx (SigHom.id Sg) Responsibility.IST (V' p) (L p) :=
  Ctx.chance (S := Sg) (S' := Sg) (O := Fin 6) (φ := SigHom.id Sg) (L := Responsibility.IST)
    (.opt (.fin 0)) (pv p) fun j =>
    match j with
    | none => idU1
    | some _ => Ctx.here (IST.amb (GTree.outcome (S := Sg) 4))

/-- (IZP): the branch of probability `0` of `T 0` is deleted -/
def dIZP : Ctx (SigHom.id Sg) Responsibility.IZP (T (0 : K)) D :=
  Ctx.here (IZP.zero (.fin 0) (pv 0) (fun j => Option.elim j U1 fun _ => Dj) rfl)

theorem back_vu2V (p : K) : (dIOAci p).back IOA.bk (vu2V p) = vu2 p := rfl
theorem back_vU1V' (p : K) : (dAMF p).back AMF.bk (vU1V' p) = vU1V p := rfl
theorem back_vU1L (p : K) : (dIST p).back IST.bk (vU1L p) = vU1V' p := rfl
theorem back_vu2D : (dIZP (K := K)).back IZP.bk vu2D = vu2 0 := rfl

theorem locals_dIOAci (p : K) : (dIOAci p).locals = [⟨Dj, A, IOA.toAmb (S := Sg) (O := Fin 6) none
    fun a => Option.elim a u2 fun _ => .outcome 4⟩] := rfl
theorem locals_dIST (p : K) : (dIST p).locals = [⟨A', .outcome 4, IST.amb (GTree.outcome (S := Sg) 4)⟩] :=
  rfl

theorem countT_none (p : K) : (T p).countLabel none = 1 := rfl
theorem countV_none (p : K) : (V p).countLabel none = 0 := rfl
theorem countL_i (p : K) : (L p).countLabel (some 0) = 1 := rfl

theorem condIOAci (p : K) : ∀ l ∈ (dIOAci p).locals,
    ag l.2.2.label ∉ G ∧ (T p).countLabel l.2.2.label = 1 ∧ (V p).countLabel l.2.2.label = 0 := by
  rw [locals_dIOAci]
  simp only [List.mem_singleton, forall_eq]
  exact ⟨(by decide : (1 : Fin 2) ∉ G), countT_none p, countV_none p⟩

theorem condIST (p : K) : ∀ l ∈ (dIST p).locals, ∀ y ∈ l.2.2.label?, (L p).countLabel y = 0 := by
  rw [locals_dIST]
  simp [IST.label?]

/-! ### (H3) from the catalogue: (IOAci), (FIU), (AMF), (IST) reduce `u2` to the lone node -/

/-- the decision-conditional lower bound: if the lone node `U1` behind a chance branch of
probability `p ∈ (0, 1)` carries forward responsibility at least `c`, so does `u2` in the
zero-reach tree `T p`, for every responsibility function with (IOAci), (FIU), (AMF), (IST) -/
theorem Rf_T_ge (R : RF K) (hIOAci : R.IOAci) (hF : R.FIU) (hA : R.AMF) (hS : R.IST) (c : K)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (L p) MinProb.ε G (vU1L p))
    (p : K) (hp0 : 0 < p) (hp1 : p < 1) : c ≤ R.Rf Sg ag (T p) MinProb.ε G (vu2 p) := by
  have h0 : 0 ≤ p := hp0.le
  have h1 : p ≤ 1 := hp1.le
  have e1 := (hIOAci Sg ag (wfT p h0 h1) (wfV p h0 h1) (dIOAci p) MinProb.ε G (condIOAci p) (vu2V p)).2 rfl
  rw [back_vu2V] at e1
  have e2 := hF Sg ag (V p) (wfV p h0 h1) MinProb.ε 0 (some 0) (vu2V p) (vU1V p) rfl rfl rfl
  have e3 := hA Sg ag (wfV p h0 h1) (wfV' p h0 h1) (dAMF p) MinProb.ε G (vU1V' p) rfl
  rw [back_vU1V'] at e3
  have e4 := (hS Sg ag (wfV' p h0 h1) (wfL p h0 h1) (dIST p) MinProb.ε G (condIST p) (vU1L p)).2 rfl
  rw [back_vU1L] at e4
  calc c ≤ R.Rf Sg ag (L p) MinProb.ε G (vU1L p) := hL p hp0 hp1
    _ = R.Rf Sg ag (V' p) MinProb.ε G (vU1V' p) := e4
    _ ≤ R.Rf Sg ag (V p) MinProb.ε G (vU1V p) := e3
    _ = R.Rf Sg ag (V p) MinProb.ε G (vu2V p) := e2.symm
    _ = R.Rf Sg ag (T p) MinProb.ε G (vu2 p) := e1

/-- (Loc) reduces the lone-node value to the one-node tree `U1` -/
theorem lone_of_Loc (R : RF K) (hLoc : R.Loc) (c : K) (hU : c ≤ R.Rf Sg ag U1 MinProb.ε G .here)
    (p : K) (hp0 : 0 < p) (hp1 : p < 1) : c ≤ R.Rf Sg ag (L p) MinProb.ε G (vU1L p) := by
  rw [hLoc Sg ag (L p) (wfL p hp0.le hp1.le) MinProb.ε G (vU1L p) (some 0) rfl (by decide) (countL_i p)]
  exact hU

/-! ### The one-node value from (Norm) -/

/-- the agent `()` of Fig. 1(c) becomes `i` -/
def f : Unit → Fin 2 := fun _ => 0

theorem f_inj : Function.Injective f := fun a b _ => Subsingleton.elim a b

theorem image_G : MinProb.G.image f = G := by decide

open Cumulation.NormDet in
theorem hc5' : ∀ b : Fin 2, ((![GTree.outcome 2, GTree.outcome 5] (φ5.actBack (y := 0) b) :
    GTree MinProb.Sg (Fin 6) K).relabel φ5) = ![GTree.outcome 2, GTree.outcome 5] b := by
  intro b; fin_cases b <;> rfl

open Cumulation.NormDet in
theorem T3_relabel : (T3 (K := K)).relabel φ5 = U1 := congrArg (GTree.decision (S := Sg) (some 0)) (funext hc5')

open Cumulation.NormDet in
/-- (Norm) carried to `U1`: (Reindex), (IZP′), (IST) remove the zero-probability branches of
Fig. 1(c) with `p = 0`, `q = 1` (`Cumulation.NormDet`), (Anon) renames the agent, (ULI) adds
the outsider's label -/
theorem Rf_U1_of_Norm (R : RF K) (hN : R.Norm) (hRe : R.Reindex) (hZ : R.IZP') (hS : R.IST)
    (hAn : R.Anon) (hU : R.ULI) : R.Rf Sg ag U1 MinProb.ε G .here = 1 := by
  have e1 : R.Rf MinProb.Sg MinProb.ag T1 MinProb.ε MinProb.G .here =
      R.Rf MinProb.Sg MinProb.ag (MinProb.TK 0 1) MinProb.ε MinProb.G .here :=
    (hRe MinProb.Sg MinProb.ag wf0 wf1 h1 MinProb.ε MinProb.G trivial .here).2 rfl
  have e2 : R.Rf MinProb.Sg MinProb.ag T2 MinProb.ε MinProb.G .here =
      R.Rf MinProb.Sg MinProb.ag T1 MinProb.ε MinProb.G .here :=
    (hZ MinProb.Sg MinProb.ag wf1 wf2 h2 MinProb.ε MinProb.G cond2 .here).2 rfl
  have e3 : R.Rf MinProb.Sg MinProb.ag T3 MinProb.ε MinProb.G .here =
      R.Rf MinProb.Sg MinProb.ag T2 MinProb.ε MinProb.G .here :=
    (hS MinProb.Sg MinProb.ag wf2 wf3 h3 MinProb.ε MinProb.G cond3 .here).2 rfl
  have e4 := (hAn MinProb.Sg MinProb.ag T3 wf3 MinProb.ε MinProb.G f f_inj .here).2
  rw [image_G] at e4
  have e5 : R.Rf Sg ag (T3.relabel φ5) MinProb.ε G .here =
      R.Rf MinProb.Sg (f ∘ MinProb.ag) T3 MinProb.ε G .here :=
    (hU MinProb.Sg (.opt (.fin 0)) (f ∘ MinProb.ag) ag (fun _ => rfl) T3 wf3 MinProb.ε G .here).2
  rw [R.Rf_cast ag MinProb.ε G T3_relabel .here, Path.cast_here] at e5
  exact e5.trans (e4.trans (e3.trans (e2.trans (e1.trans hN.1))))

/-! ### (H4) from the catalogue: (IZP), (MBF), (NSR) -/

theorem complete : ∀ y, ag y ∈ G → (D : GTree Sg (Fin 6) K).countLabel y ≤ 1 := by
  intro y hy
  rcases y with _ | k
  · exact absurd hy (by decide)
  · fin_cases k; exact Nat.le_of_ble_eq_true rfl

theorem safe : ∀ q : Path (D : GTree Sg (Fin 6) K), q.subtree.isOutcome = true → ¬ q.inEvent MinProb.ε := by
  have h : (Path.all (D : GTree Sg (Fin 6) K)).all (fun q => !q.subtree.isOutcome || !decide (q.inEvent MinProb.ε)) =
      true := rfl
  intro q hq hev
  have := List.all_eq_true.1 h q (Path.mem_all q)
  simp [hq, hev] at this

theorem follows_vu2D (σ : Profile Sg) : (vu2D (K := K)).follows ag G σ = true := by
  show ((!decide (ag none ∈ G) || decide ((none : Option (Fin 1)) = σ none)) && true) = true
  simp [ag, G]

/-- after the deletion, `u2` is alone in its information set and every outcome is safe:
(NSR) clears every outcome and (MBF) bounds the forward value by one of them -/
theorem Rf_T0_le_zero (R : RF K) (hZ : R.IZP) (hM : R.MBF) (hN : R.NSR) :
    R.Rf Sg ag (T 0) MinProb.ε G (vu2 0) ≤ 0 := by
  have e := (hZ Sg ag wfT0 wfD dIZP MinProb.ε G trivial vu2D).2 rfl
  rw [back_vu2D] at e
  rw [← e]
  obtain ⟨σ, q, hq, hf, hle⟩ := hM Sg ag D wfD MinProb.ε G vu2D rfl
  refine hle.trans (le_of_eq ?_)
  refine hN Sg ag D wfD MinProb.ε G complete σ (fun q' hq' _ => safe q' hq') _
    (by rw [Path.subtree_append]; exact hq) ?_
  rw [Path.follows_append]
  exact (Bool.and_eq_true _ _).mpr ⟨follows_vu2D σ, hf⟩

/-! ### (H1): continuity at `p = 0` -/

/-- the trees `T 0` and `T p` have the same shape -/
def shape (p : K) : (T (0 : K)).SameShape (T p) :=
  .chance (.opt (.fin 0)) (pv 0) (pv p) fun _ => GTree.SameShape.refl _

theorem transport_shape (p : K) : (shape p).transport (vu2 0) = vu2 p := rfl

theorem dist_refl_U1 : (GTree.SameShape.refl (U1 : GTree Sg (Fin 6) K)).dist = 0 := GTree.SameShape.dist_refl _
theorem dist_refl_Dj : (GTree.SameShape.refl (Dj : GTree Sg (Fin 6) K)).dist = 0 := GTree.SameShape.dist_refl _

theorem dist_shape (p : K) (h0 : 0 ≤ p) : (shape p).dist ≤ p := by
  show max (lmax (fun j => |pv 0 j - pv p j|) (Ix.opt (.fin 0)).elems)
    (lmax (fun j : (Ix.opt (.fin 0)).T =>
      (GTree.SameShape.refl ((fun k => Option.elim k U1 fun _ => Dj) j)).dist)
      (Ix.opt (.fin 0)).elems) ≤ p
  refine max_le (lmax_le _ (Ix.elems_ne_nil (.opt (.fin 0))) fun j _ => ?_)
    (lmax_le _ (Ix.elems_ne_nil (.opt (.fin 0))) fun j _ => ?_)
  · rcases j with _ | _
    · show |(0 : K) - p| ≤ p
      rw [zero_sub, abs_neg, abs_of_nonneg h0]
    · show |(1 - 0 : K) - (1 - p)| ≤ p
      rw [sub_zero, sub_sub_cancel, abs_of_nonneg h0]
  · rcases j with _ | _
    · exact (le_of_eq dist_refl_U1).trans h0
    · exact (le_of_eq dist_refl_Dj).trans h0

/-- (PContJ) carries a uniform positive lower bound for `p ∈ (0, 1)` to `p = 0` -/
theorem PContJ_pos (R : RF K) (hP : R.PContJ) (c : K) (hc : 0 < c)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (T p) MinProb.ε G (vu2 p)) :
    c / 2 < R.Rf Sg ag (T 0) MinProb.ε G (vu2 0) := by
  obtain ⟨η, hη, hη'⟩ := hP Sg ag (T 0) wfT0 MinProb.ε G (vu2 0) (c / 2) (by linarith)
  set p : K := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hd : (shape p).dist < η :=
    (dist_shape p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (T p) (shape p) (wfT p hp0.le hp1.le) hd).2
  rw [transport_shape] at h2
  have h3 := hL p hp0 hp1
  have h4 := (abs_lt.1 h2).2
  linarith

end Examples.ZeroReach

/-- (IZP) implies its restriction (IZP′) -/
theorem RF.IZP'_of_IZP (R : RF K) (h : R.IZP) : R.IZP' := by
  intro I O _ S ag T T' hT hT' d ε _ G _ q
  exact h S ag hT hT' d ε G trivial q

open Examples Examples.ZeroReach in
/-- **The arithmetic core.**  No responsibility function with (PContJ) has, in the zero-reach
tree, a uniform positive lower bound `c ≤ R_f(u2)` for `p ∈ (0, 1)` together with
`R_f(u2) ≤ 0` at `p = 0`. -/
theorem no_PContJ_IZP_of_values (R : RF K) (hP : R.PContJ) (c : K) (hc : 0 < c)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (T p) MinProb.ε G (vu2 p))
    (h0 : R.Rf Sg ag (T 0) MinProb.ε G (vu2 0) ≤ 0) : False := by
  have := PContJ_pos R hP c hc hL
  linarith

open Examples Examples.ZeroReach in
/-- **(PContJ), (IZP) and the decision-conditional logic are jointly inconsistent.**  Full
(PContJ) (H1), unrestricted (IZP) (H2), the catalogue axioms (IOAci), (FIU), (AMF), (IST), (MBF),
(NSR), and the lone-node value (H3): a decision node behind a chance branch of probability
`p ∈ (0, 1)`, with one surely harmful and one surely safe action, carries forward
responsibility at least `c > 0` whatever `p` is. -/
theorem no_PContJ_IZP_loneNode (R : RF K) (hP : R.PContJ) (hZ : R.IZP) (hIOAci : R.IOAci) (hF : R.FIU)
    (hA : R.AMF) (hS : R.IST) (hM : R.MBF) (hN : R.NSR) (c : K) (hc : 0 < c)
    (hL : ∀ p : K, 0 < p → p < 1 → c ≤ R.Rf Sg ag (L p) MinProb.ε G (vU1L p)) : False :=
  no_PContJ_IZP_of_values R hP c hc (Rf_T_ge R hIOAci hF hA hS c hL) (Rf_T0_le_zero R hZ hM hN)

open Examples Examples.ZeroReach in
/-- **The headline.**  No responsibility function satisfies (PContJ), (IZP), (IOAci), (FIU),
(AMF), (IST), (MBF), (NSR), (Loc), (Norm), (Reindex), (Anon) and (ULI): the lone-node value
is (Norm)'s value `1`, moved to the one-node tree by (Reindex), (IZP′), (IST), (Anon), (ULI)
and to the node behind the chance branch by (Loc). -/
theorem no_PContJ_IZP_Loc_Norm (R : RF K) (hP : R.PContJ) (hZ : R.IZP) (hIOAci : R.IOAci) (hF : R.FIU)
    (hA : R.AMF) (hS : R.IST) (hM : R.MBF) (hN : R.NSR) (hLoc : R.Loc) (hNorm : R.Norm)
    (hRe : R.Reindex) (hAn : R.Anon) (hU : R.ULI) : False :=
  no_PContJ_IZP_loneNode R hP hZ hIOAci hF hA hS hM hN 1 one_pos
    (lone_of_Loc R hLoc 1 (Rf_U1_of_Norm R hNorm hRe (R.IZP'_of_IZP hZ) hS hAn hU).ge)

/-! ### Sharpness: odrsuw and odrsuw.t on the zero-reach tree -/

namespace Examples.ZeroReach

/-- the risk term of action `1` at `U1`, which does not involve `p` -/
theorem term_U1 :
    (pmin fun σ : Profile Sg => like ag G MinProb.ε (Function.update σ (some 0) 1)
        Sg.defaultProfile (U1 : GTree Sg (Fin 6) ℚ) (Res.default (U1 : GTree Sg (Fin 6) ℚ))) -
      (pmin fun σ : Profile Sg => like ag G MinProb.ε σ Sg.defaultProfile (U1 : GTree Sg (Fin 6) ℚ) (Res.default (U1 : GTree Sg (Fin 6) ℚ))) = 1 := by
  decide +kernel

/-- the lone-node value of odrsuw: `1` for every `p > 0` (the node is reachable, and its
term is the likelihood difference at the node itself, whatever `p` is) -/
theorem one_le_Rf_odrsuw_L (p : ℚ) (hp : 0 < p) :
    1 ≤ (odrsuw (ownerInfos ℚ)).Rf Sg ag (L p) MinProb.ε G (vU1L p) := by
  show 1 ≤ Rf_odrsuw ownerInfo ag G MinProb.ε (L p) (vU1L p)
  have hl : (vU1L p).subtree.label? = some (some 0) := rfl
  rw [Rf_odrsuw_eq_lmax ownerInfo ag G MinProb.ε (vU1L p) hl]
  refine le_trans ?_ (le_lmax (rho_odrsuw_Dec ownerInfo ag G MinProb.ε (vU1L p) (some 0))
    (Ix.mem_elems _ (1 : Fin 2)))
  refine le_trans ?_ (le_pmax_rmax
    (fun τ r => riskZ_odrsuw_Dec ownerInfo ag G MinProb.ε τ r (vU1L p) (some 0) 1)
    Sg.defaultProfile (Res.default (L p)))
  have hmem : vU1L p ∈ ((ownerInfo : InfoModel (Fin 2) Sg (Fin 6) ℚ).cls (L p) ag G (vU1L p)).filter
      fun q => Path.reachable ag G Sg.defaultProfile (Res.default (L p)) q := by
    refine List.mem_filter.2 ⟨InfoModel.self_mem _ _ _ _ _, ?_⟩
    show (decide (0 < pv p none) && true) = true
    simp [pv, hp]
  refine le_trans (le_of_eq ?_) (le_lmax _ hmem)
  exact term_U1.symm

/-- odrsuw's value at `u2` for `p ∈ (0, 1)`, through the catalogue chain -/
theorem odrsuw_zeroReach_lower (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    1 ≤ (odrsuw (ownerInfos ℚ)).Rf Sg ag (T p) MinProb.ε G (vu2 p) :=
  Rf_T_ge (odrsuw (ownerInfos ℚ)) odrsuw_IOAci odrsuw_FIU odrsuw_AMF odrsuw_IST 1 (fun p hp _ => one_le_Rf_odrsuw_L p hp)
    p hp0 hp1

/-- odrsuw's value at `u2` for `p = 0` -/
theorem odrsuw_zeroReach_zero : (odrsuw (ownerInfos ℚ)).Rf Sg ag (T 0) MinProb.ε G (vu2 0) = 0 := by
  decide +kernel

/-- odrsuw's value at `u2` after the deletion: the (IZP) instance holds -/
theorem odrsuw_zeroReach_D : (odrsuw (ownerInfos ℚ)).Rf Sg ag D MinProb.ε G vu2D = 0 := by
  decide +kernel

/-- `i` owns one label, so odrsuw.t agrees with odrsuw for the group `{i}` -/
theorem labels_card : (labelsOf ag G).card ≤ 1 := by decide

theorem odrsuw_t_Rf_eq {t : GTree Sg (Fin 6) K} (q : Path t) :
    (odrsuw_t K).Rf Sg ag t MinProb.ε G q = (odrsuw (ownerInfos K)).Rf Sg ag t MinProb.ε G q :=
  RF.atomClosure_Rf_card _ odrsuw_ownOnly (odrsuw_tame _) ag t MinProb.ε labels_card q

end Examples.ZeroReach

open Examples Examples.ZeroReach in
/-- odrsuw fails (PContJ) in the zero-reach tree: the jump from `0` to at least `1` at `u2`,
a position that survives the deletion of the vanishing branch -/
theorem odrsuw_not_PContJ_zeroReach : ¬ (odrsuw (ownerInfos ℚ)).PContJ := fun hP =>
  no_PContJ_IZP_of_values (odrsuw (ownerInfos ℚ)) hP 1 one_pos odrsuw_zeroReach_lower odrsuw_zeroReach_zero.le

open Examples Examples.ZeroReach in
/-- so does odrsuw.t -/
theorem odrsuw_t_not_PContJ : ¬ (odrsuw_t ℚ).PContJ := fun hP =>
  no_PContJ_IZP_of_values (odrsuw_t ℚ) hP 1 one_pos
    (fun p hp0 hp1 => (odrsuw_t_Rf_eq (vu2 p)).symm ▸ odrsuw_zeroReach_lower p hp0 hp1)
    ((odrsuw_t_Rf_eq (vu2 0)).trans odrsuw_zeroReach_zero).le

open Examples Examples.ZeroReach in
/-- **Sharpness.**  odrsuw has every hypothesis of `no_PContJ_IZP_loneNode` except (PContJ):
the general axioms (IOAci), (FIU), (AMF), (IST), (MBF), (NSR), the lone-node value with `c = 1`,
and the (IZP) instance of the proof (the values at `u2` before and after the deletion are
both `0`). -/
theorem odrsuw_zeroReach_sharp :
    (odrsuw (ownerInfos ℚ)).IOAci ∧ (odrsuw (ownerInfos ℚ)).FIU ∧ (odrsuw (ownerInfos ℚ)).AMF ∧ (odrsuw (ownerInfos ℚ)).IST ∧
      (odrsuw (ownerInfos ℚ)).MBF ∧ (odrsuw (ownerInfos ℚ)).NSR ∧
      (∀ p : ℚ, 0 < p → p < 1 → 1 ≤ (odrsuw (ownerInfos ℚ)).Rf Sg ag (L p) MinProb.ε G (vU1L p)) ∧
      (odrsuw (ownerInfos ℚ)).Rf Sg ag (T 0) MinProb.ε G (vu2 0) =
        (odrsuw (ownerInfos ℚ)).Rf Sg ag D MinProb.ε G vu2D ∧
      ¬ (odrsuw (ownerInfos ℚ)).PContJ :=
  ⟨odrsuw_IOAci, odrsuw_FIU, odrsuw_AMF, odrsuw_IST, odrsuw_MBF _, odrsuw_NSR, fun p hp _ => one_le_Rf_odrsuw_L p hp,
    odrsuw_zeroReach_zero.trans odrsuw_zeroReach_D.symm, odrsuw_not_PContJ_zeroReach⟩

open Examples Examples.ZeroReach in
/-- odrsuw.t: (IOAci), the lone-node value with `c = 1`, the (IZP) instance, and no (PContJ) -/
theorem odrsuw_t_zeroReach_sharp :
    (odrsuw_t ℚ).IOAci ∧ (∀ p : ℚ, 0 < p → p < 1 → 1 ≤ (odrsuw_t ℚ).Rf Sg ag (L p) MinProb.ε G (vU1L p)) ∧
      (odrsuw_t ℚ).Rf Sg ag (T 0) MinProb.ε G (vu2 0) = (odrsuw_t ℚ).Rf Sg ag D MinProb.ε G vu2D ∧ ¬ (odrsuw_t ℚ).PContJ :=
  ⟨odrsuw_t_IOAci, fun p hp _ => (odrsuw_t_Rf_eq (vU1L p)).symm ▸ one_le_Rf_odrsuw_L p hp,
    (odrsuw_t_Rf_eq (vu2 0)).trans (odrsuw_zeroReach_zero.trans
      (odrsuw_zeroReach_D.symm.trans (odrsuw_t_Rf_eq vu2D).symm)), odrsuw_t_not_PContJ⟩

end Responsibility

import Responsibility.Results.NSR_odrsuw
import Responsibility.Results.Logic

/-!
# (GSM) and (NSR) are incompatible with the load-and-shoot axioms

No responsibility function satisfies (GSM) and (NSR) together with (CFR) and the invariance
axioms that connect the load-and-shoot situation with a two-agent situation in which the
second agent can defuse the risk:

* (CFR) gives `R_b = 1` for the shooter at "not loaded, shot" in the load-and-shoot tree;
* (OCon), (Relabel) and the decision part of (IAT) move this value to the tree `U` in which
  the shooter decides before the ambiguity node (`Results/Logic.lean`);
* (Anon) and (ULI) present `U` with a second agent `j` and a label for `j` in the signature;
* (IOAci) read backwards turns the ambiguity node into a decision node of `j`: in the tree `V`,
  `i` either stops (safe) or hands over to `j`, who chooses safely or badly — the (GSM)
  counterexample — and `R_b({i}) = 1` at the outcome `o1` where `i` handed over and `j` chose
  safely;
* (GSM) then gives `R_b({i, j}) ≥ 1` at `o1`;
* but the pair has the safe strategy "hand over, choose safely", of which `o1` is the only
  possible outcome, so (NSR) gives `R_b({i, j}) = 0` at `o1`.

Variant 6 satisfies every hypothesis except (GSM), variant 7 every hypothesis except (NSR);
so neither of the two can be added to the other's axioms (`no_GSM_NSR_sharp` in
`Results/Separation.lean`, with (OCon) and (Relabel) from `Results/OCon.lean` and
`Results/RelabelInv.lean`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace GSMlimit

open Examples RF.ShootIAT

/-- the signature with a second label (`none`, two actions) for the agent `j` -/
abbrev S'' : Sig := S'.addLabel (.fin 1)

/-- the inclusion of the signatures -/
abbrev φ₂ : SigHom S' S'' := S'.addLabelHom (.fin 1)

/-- the agents: `false` is the shooter `i` (owning the old label), `true` is `j` -/
def ag'' : S''.Y → Bool := fun z => z.elim true fun _ => false

/-- `U` presented over the larger signature -/
def W {K : Type} : GTree S'' Bool K := UK.relabel φ₂

/-- the successors of `j`'s node: `0` is safe, `1` is bad -/
def innerV {K : Type} : Fin 2 → GTree S'' Bool K := fun k => (RF.ShootIAT.innerK k).relabel φ₂

/-- the decision node of `j` -/
def J {K : Type} : GTree S'' Bool K := .decision (none : S''.Y) innerV

/-- the two-agent tree: `i` hands over (`none`) or stops (`some 0`) -/
def V {K : Type} : GTree S'' Bool K := .decision (some none) fun a => Option.elim a J fun k => (otherK k).relabel φ₂

/-- turning `j`'s node into an ambiguity node yields `W` -/
def hV {K : Type} : Ctx (SigHom.id S'') (Responsibility.IOA (K := K)) V W :=
  Ctx.decision (S := S'') (S' := S'') (O := Bool) (φ := SigHom.id S'') (L := Responsibility.IOA)
    (some none) fun b =>
    match b with
    | none => Ctx.here (IOA.toAmb (S := S'') (O := Bool) (none : S''.Y) innerV)
    | some _ => Ctx.outcome false

/-- "shot, not loaded" in `U` -/
def u {K : Type} : Path (UK (K := K)) := .cons (.dec none) (.cons (.amb 0) .here)
/-- the same position in `W` -/
def w1 {K : Type} : Path (W (K := K)) := .cons (.dec none) (.cons (.amb 0) .here)
/-- "`i` handed over, `j` chose safely" in `V` -/
def o1 {K : Type} : Path (V (K := K)) := .cons (.dec none) (.cons (.dec 0) .here)

/-- the safe strategy of the pair: hand over, choose safely -/
def σV : Profile S'' := fun z => match z with
  | none => (0 : Fin 2)
  | some none => (none : Option (Fin 1))
  | some (some x) => x.elim0

theorem wfV : (V (K := K)).WF := rfl
theorem wfW : (W (K := K)).WF := rfl
theorem back_w1 : (hV (K := K)).back IOA.bk w1 = o1 := rfl
theorem relabelBack_w1 : (w1 (K := K)).relabelBack φ₂ = u := rfl
theorem image_G : Shoot.G.image (fun _ : Unit => false) = {false} := by decide
theorem locals_hV : (hV (K := K)).locals = [⟨J, .ambiguity (.fin 1) innerV,
    IOA.toAmb (S := S'') (O := Bool) (none : S''.Y) innerV⟩] := rfl
theorem cond : ∀ l ∈ (hV (K := K)).locals, ag'' l.2.2.label ∉ ({false} : Finset Bool) ∧
    (V (K := K)).countLabel l.2.2.label = 1 ∧ (W (K := K)).countLabel l.2.2.label = 0 := by
  rw [locals_hV]
  intro l hl
  rw [List.mem_singleton] at hl
  subst hl
  exact ⟨of_decide_eq_true rfl, rfl, rfl⟩
theorem complete : ∀ y, ag'' y ∈ (Finset.univ : Finset Bool) → (V (K := K)).countLabel y ≤ 1 := by
  intro y _
  rcases y with _ | _ | x
  · exact Nat.le_of_ble_eq_true rfl
  · exact Nat.le_of_ble_eq_true rfl
  · exact x.elim0
theorem σV_safe : ∀ q : Path (V (K := K)), q.subtree.isOutcome = true →
    q.follows ag'' Finset.univ σV = true → ¬ q.inEvent ε' :=
  Path.forall_of_all (of_decide_eq_true rfl)
theorem o1_follows : (o1 (K := K)).follows ag'' Finset.univ σV = true := rfl

end GSMlimit

open Examples RF.ShootIAT GSMlimit in
/-- the load-and-shoot chain: (CFR), moved to `U`, to two agents, to the signature with a
label for `j`, and through (IOAci) backwards to the tree `V`: the shooter alone is charged `1`
at the outcome where `j` chose safely -/
theorem shooter_one (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hC : R.CFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) : R.Rb S'' ag'' V ε' {false} o1 = 1 := by
  have e1 : R.Rb S' ag' UK ε' Shoot.G u = 1 :=
    (toU R hO hRel hI Shoot.v4K (.cons (.amb 0) (.cons (.dec 1) .here))
      (.cons (.amb 0) (.cons (.dec none) .here)) (.cons (.amb 0) (.cons (.dec none) .here)) u
      rfl rfl cast4K rfl rfl).symm.trans hC
  have e2 : R.Rb S' ((fun _ : Unit => false) ∘ ag') UK ε' {false} u = 1 := by
    have := (hA S' ag' UK wfUK ε' Shoot.G (fun _ : Unit => false) (fun _ _ _ => rfl) u).1
    rw [image_G] at this
    exact this.trans e1
  have e3 : R.Rb S'' ag'' W ε' {false} w1 = 1 := by
    have := (hL S' (.fin 1) ((fun _ : Unit => false) ∘ ag') ag'' (fun _ => rfl) UK wfUK ε'
      {false} w1).1
    rw [relabelBack_w1] at this
    exact this.trans e2
  have := (hIOAci S'' ag'' wfV wfW hV ε' {false} GSMlimit.cond w1).1 rfl
  rw [back_w1] at this
  exact this.symm.trans e3

open Examples RF.ShootIAT GSMlimit in
/-- no responsibility function satisfies (OCon), (Relabel), (IATdec), (CFR), (Anon), (ULI),
(IOAci), (GSM) and (NSR) together -/
theorem no_GSM_NSR (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hC : R.CFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM) (hN : R.NSR) : False := by
  have e4 := shooter_one R hO hRel hI hC hA hL hIOAci
  -- (GSM): the pair is responsible as well
  have e5 : 1 ≤ R.Rb S'' ag'' V ε' Finset.univ o1 :=
    e4.symm.le.trans (hG S'' ag'' V wfV ε' {false} Finset.univ (Finset.subset_univ _) o1).1
  -- (NSR): but the pair played a safe strategy
  have e6 : R.Rb S'' ag'' V ε' Finset.univ o1 = 0 :=
    hN S'' ag'' V wfV ε' Finset.univ complete σV σV_safe o1 rfl o1_follows
  rw [e6] at e5
  norm_num at e5

/-- the two axioms separate variants 6 and 7 (the remaining hypotheses of `no_GSM_NSR`, among
them (OCon) and (Relabel), are added in `no_GSM_NSR_sharp`, `Results/Separation.lean`) -/
theorem odrsuw_odrsuw_g_separate :
    ((odrsuw (ownerInfos ℚ)).NSR ∧ ¬ (odrsuw (ownerInfos ℚ)).GSM) ∧ ((odrsuw_g (ownerInfos ℚ)).GSM ∧ ¬ (odrsuw_g (ownerInfos ℚ)).NSR) :=
  ⟨⟨odrsuw_NSR, odrsuw_not_GSM⟩, ⟨odrsuw_g_GSM (ownerInfos ℚ), odrsuw_g_not_NSR⟩⟩

/-! ### (GSM), (IGC) and (IND) against (NUR) and (NRV)

(IGC) merges `j` into `i`, so the pair's value at `o1` (at least `1` by (GSM)) is also the
value when `i` owns both nodes; (IND) merges the two nested nodes into one node with the
actions stop, (go, safe), (go, bad), where (go, safe) now carries at least `1`.  Swapping the
two safe actions (Relabel) gives stop at least `1` as well, and (NRV) with (GSM) gives the
bad action a positive value: every strategy of the pair has an outcome with positive
responsibility, contradicting (NUR). -/

namespace GSMlimit

open Examples RF.ShootIAT

/-- the hand-over tree in the format of (IND): outer label `none` (`none` = go, `some 0` =
stop), inner label `some 0` (`0` = safe, `1` = bad); both nodes are owned by `false` -/
abbrev SgH : Sig := INDfail.Sg₁
abbrev SgH' : Sig := INDfail.Sg₂
def agH : SgH.Y → Bool := fun _ => false
/-- the agent assignment of the merged tree, as (IND) produces it -/
def agH' : SgH'.Y → Bool := fun z => z.elim (agH none) agH
def childH {K : Type} : Fin 2 → GTree SgH Bool K := ![.outcome false, .outcome true]
def otherH {K : Type} : Fin 1 → GTree SgH Bool K := fun _ => .outcome false
abbrev TH {K : Type} : GTree SgH Bool K := .decision none fun a => Option.elim a (.decision (some 0) childH) otherH
abbrev TH' {K : Type} : GTree SgH' Bool K := .decision none fun j => Sum.elim
  (fun c => (childH c).relabel (SgH.addLabelHom _)) (fun i => (otherH i).relabel (SgH.addLabelHom _)) j

def lH {K : Type} : IND (S := INDfail.Sg) (K := K) 0 (.fin 0) TH TH' := @IND.merge INDfail.Sg Bool _ 0 (Ix.fin 0) childH otherH
def hH {K : Type} : Ctx (SgH.addLabelHom _) (IND (S := INDfail.Sg) (K := K) 0 (.fin 0)) TH TH' := .here lH

/-- "go, then safe" in `TH`, and the three outcomes of the merged tree -/
def vH {K : Type} : Path (TH (K := K)) := .cons (.dec none) (.cons (.dec 0) .here)
def v {K : Type} : Path (TH' (K := K)) := .cons (.dec (Sum.inl (0 : Fin 2))) .here
def vbad {K : Type} : Path (TH' (K := K)) := .cons (.dec (Sum.inl (1 : Fin 2))) .here
def vstop {K : Type} : Path (TH' (K := K)) := .cons (.dec (Sum.inr (0 : Fin 1))) .here

theorem wfTH : (TH (K := K)).WF := rfl
theorem wfTH' : (TH' (K := K)).WF := rfl
theorem cH1 : (TH (K := K)).countLabel none = 1 := rfl
theorem cH2 : (TH (K := K)).countLabel (some 0) = 1 := rfl
theorem cH3 : (TH' (K := K)).countLabel none = 1 := rfl
theorem cH4 : (TH' (K := K)).countLabel (some none) = 0 := rfl
theorem cH5 : (TH' (K := K)).countLabel (some (some 0)) = 0 := rfl
theorem vH_back : (hH (K := K)).back IND.bk v = vH := rfl

/-- the relabelling from the two-agent signature: the shooter's label becomes the outer label
of the (IND) format, `j`'s label the inner one -/
def φH : SigHom S'' SgH where
  f := fun y => match y with
    | none => some 0
    | some _ => none
  e := fun y => match y with
    | none => Equiv.refl _
    | some none => Equiv.refl _
    | some (some x) => x.elim0

theorem φH_bij : Function.Bijective φH.f := by
  constructor
  · intro a b h
    rcases a with _ | _ | x
    · rcases b with _ | _ | y
      · rfl
      · exact absurd h (by decide)
      · exact y.elim0
    · rcases b with _ | _ | y
      · exact absurd h (by decide)
      · rfl
      · exact y.elim0
    · exact x.elim0
  · intro z
    rcases z with _ | ⟨i⟩
    · exact ⟨some none, rfl⟩
    · exact ⟨none, by fin_cases i; rfl⟩

theorem hagφ : ∀ y, agH (φH.f y) = (fun y => if ag'' y = true then false else ag'' y) y := by
  intro y
  rcases y with _ | _ | x
  · rfl
  · rfl
  · exact x.elim0

/-- the inner node after relabelling -/
theorem hcJ : ∀ b, (innerV (K := K) b).relabel φH = childH b := by
  intro b; fin_cases b <;> rfl

theorem hcV (a : Option (Fin 1)) :
    (Option.elim (φH.actBack (y := some none) a) (J (K := K)) (fun k => (otherK k).relabel φ₂)).relabel φH =
      Option.elim a (GTree.decision (some 0) childH) otherH := by
  cases a with
  | none =>
    show GTree.decision (S := SgH) (O := Bool) (some 0)
      (fun b => (innerV (φH.actBack (y := none) b)).relabel φH) = GTree.decision (some 0) childH
    exact congrArg _ (funext fun b => hcJ b)
  | some k => rfl

theorem hVφ : (V (K := K)).relabel φH = TH := congrArg _ (funext hcV)

def qφ {K : Type} : Path ((V (K := K)).relabel φH) := .cons (.dec none) (.cons (.dec (0 : Fin 2)) .here)
theorem qφ_back : (qφ (K := K)).relabelBack φH = o1 := rfl
theorem qφ_cast : (qφ (K := K)).cast hVφ = vH := by
  have h1 := Path.cast_cons_dec (hcV (K := K)) (hVφ (K := K)) none (Path.cons (.dec (0 : Fin 2)) .here)
  have h2 := Path.cast_cons_dec (hcJ (K := K)) (hcV (K := K) none) (0 : Fin 2) .here
  refine h1.trans ?_
  show Path.cons (t := TH (K := K)) (.dec none) ((Path.cons (.dec (0 : Fin 2)) .here).cast (hcV (K := K) none)) =
    Path.cons (t := TH (K := K)) (.dec none) (Path.cons (.dec (0 : Fin 2)) .here)
  exact congrArg (Path.cons (t := TH (K := K)) (.dec none)) h2

/-- swapping the two safe actions of the merged node -/
def ψ : SigHom SgH' SgH' where
  f := id
  e := fun y => match y with
    | none => Equiv.swap (Sum.inl (0 : Fin 2)) (Sum.inr (0 : Fin 1))
    | some _ => Equiv.refl _

theorem ψ_bij : Function.Bijective ψ.f := Function.bijective_id

theorem hcψ (b : Fin 2 ⊕ Fin 1) :
    (Sum.elim (fun c => (childH (K := K) c).relabel (SgH.addLabelHom _))
      (fun i => (otherH i).relabel (SgH.addLabelHom _)) (ψ.actBack (y := none) b)).relabel ψ =
    Sum.elim (fun c => (childH c).relabel (SgH.addLabelHom _))
      (fun i => (otherH i).relabel (SgH.addLabelHom _)) b := by
  rcases b with ⟨i⟩ | ⟨k⟩
  · fin_cases i <;> rfl
  · fin_cases k; rfl

theorem hTψ : (TH' (K := K)).relabel ψ = TH' := congrArg _ (funext hcψ)

def qψ {K : Type} : Path ((TH' (K := K)).relabel ψ) := .cons (.dec (Sum.inl (0 : Fin 2))) .here
theorem qψ_back : (qψ (K := K)).relabelBack ψ = vstop := rfl
theorem qψ_cast : (qψ (K := K)).cast hTψ = v := Path.cast_cons_dec hcψ hTψ (Sum.inl 0) .here

theorem nu : (TH' (K := K)).noUncertainty = true := rfl
theorem cert : (TH' (K := K)).certain ε' = false := rfl

end GSMlimit

open Examples RF.ShootIAT GSMlimit in
/-- The forced value of (GSM)+(IGC)+(IND): in the one-node tree `TH'` of a single agent with
the actions (go, safe) (`Sum.inl 0`, position `v`), (go, bad) (`Sum.inl 1`) and stop
(`Sum.inr 0`, position `vstop`), both risk-free actions carry backward responsibility at
least `1` for every responsibility function with the chain, (GSM), (IGC) and (IND): the pair's
value at the safe outcome of the (GSM) counterexample survives merging the agents and merging
the nested nodes, and the two safe actions are symmetric. -/
theorem one_node_two_safe (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec)
    (hC : R.CFR) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM) (hIGC : R.IGC)
    (hIND : R.IND) :
    1 ≤ R.Rb SgH' agH' TH' ε' Finset.univ v ∧ 1 ≤ R.Rb SgH' agH' TH' ε' Finset.univ vstop := by
  have e4 := shooter_one R hO hRel hI hC hA hL hIOAci
  -- (GSM)
  have e5 : 1 ≤ R.Rb S'' ag'' V ε' Finset.univ o1 :=
    e4.symm.le.trans (hG S'' ag'' V wfV ε' {false} Finset.univ (Finset.subset_univ _) o1).1
  -- (IGC): `j` is replaced by `i`
  have e6 : 1 ≤ R.Rb S'' (fun y => if ag'' y = true then false else ag'' y) V ε' Finset.univ o1 := by
    rw [(hIGC S'' ag'' V wfV ε' Finset.univ false true (Finset.mem_univ _) (Finset.mem_univ _) o1).1]
    exact e5
  -- (Relabel): the tree in the format of (IND)
  have e7 : 1 ≤ R.Rb SgH agH TH ε' Finset.univ vH := by
    have := (hRel S'' SgH φH φH_bij _ agH hagφ V wfV ε' Finset.univ qφ).1
    rw [qφ_back, R.Rb_cast agH ε' Finset.univ hVφ qφ, qφ_cast] at this
    rw [this]
    exact e6
  -- (IND): the two nodes of the same agent are merged
  have e8 : 1 ≤ R.Rb SgH' agH' TH' ε' Finset.univ v := by
    have := (hIND INDfail.Sg 0 (.fin 0) agH wfTH wfTH' hH ε' Finset.univ rfl cH1 cH2 cH3 cH4 cH5 v).1 rfl
    rw [vH_back] at this
    show 1 ≤ R.Rb SgH' (fun z : Option SgH.Y => z.elim (agH none) agH) TH' ε' Finset.univ v
    rw [this]
    exact e7
  -- the other safe action carries the same responsibility (symmetry of the two safe actions)
  have e9 : 1 ≤ R.Rb SgH' agH' TH' ε' Finset.univ vstop := by
    have := (hRel SgH' SgH' ψ ψ_bij agH' agH' (fun _ => rfl) TH' wfTH' ε' Finset.univ qψ).1
    rw [qψ_back, R.Rb_cast agH' ε' Finset.univ hTψ qψ, qψ_cast] at this
    rw [← this]
    exact e8
  exact ⟨e8, e9⟩

namespace GSMlimit

open Examples RF.ShootIAT

/-! ### The bad outcome: "shot, loaded" transported the same way -/

/-- "shot, loaded" in `U` and in `W`, and "`i` handed over, `j` chose badly" in `V` -/
def u2 {K : Type} : Path (UK (K := K)) := .cons (.dec none) (.cons (.amb 1) .here)
def w2 {K : Type} : Path (W (K := K)) := .cons (.dec none) (.cons (.amb 1) .here)
def o2 {K : Type} : Path (V (K := K)) := .cons (.dec none) (.cons (.dec 1) .here)
theorem back_w2 : (hV (K := K)).back IOA.bk w2 = o2 := rfl
theorem relabelBack_w2 : (w2 (K := K)).relabelBack φ₂ = u2 := rfl

def qφ2 {K : Type} : Path ((V (K := K)).relabel φH) := .cons (.dec none) (.cons (.dec (1 : Fin 2)) .here)
theorem qφ2_back : (qφ2 (K := K)).relabelBack φH = o2 := rfl
/-- "go, then bad" in `TH` -/
def vH2 {K : Type} : Path (TH (K := K)) := .cons (.dec none) (.cons (.dec 1) .here)
theorem qφ2_cast : (qφ2 (K := K)).cast hVφ = vH2 := by
  have h1 := Path.cast_cons_dec (hcV (K := K)) (hVφ (K := K)) none (Path.cons (.dec (1 : Fin 2)) .here)
  have h2 := Path.cast_cons_dec (hcJ (K := K)) (hcV (K := K) none) (1 : Fin 2) .here
  refine h1.trans ?_
  show Path.cons (t := TH (K := K)) (.dec none) ((Path.cons (.dec (1 : Fin 2)) .here).cast (hcV (K := K) none)) =
    Path.cons (t := TH (K := K)) (.dec none) (Path.cons (.dec (1 : Fin 2)) .here)
  exact congrArg (Path.cons (t := TH (K := K)) (.dec none)) h2
theorem vH2_back : (hH (K := K)).back IND.bk vbad = vH2 := rfl

end GSMlimit

open Examples RF.ShootIAT GSMlimit in
/-- the load-and-shoot chain for the bad outcome: (UFR), moved to `U`, to two agents, through
(IOAci) backwards to `V`: the shooter alone is charged `1` where `j` chose badly -/
theorem shooter_bad (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hU : R.UFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) : R.Rb S'' ag'' V ε' {false} o2 = 1 := by
  have e1 : R.Rb S' ag' UK ε' Shoot.G u2 = 1 :=
    (toU R hO hRel hI Shoot.v6K (.cons (.amb 1) (.cons (.dec 1) .here))
      (.cons (.amb 1) (.cons (.dec none) .here)) (.cons (.amb 1) (.cons (.dec none) .here)) u2
      rfl rfl cast6K rfl rfl).symm.trans hU
  have e2 : R.Rb S' ((fun _ : Unit => false) ∘ ag') UK ε' {false} u2 = 1 := by
    have := (hA S' ag' UK wfUK ε' Shoot.G (fun _ : Unit => false) (fun _ _ _ => rfl) u2).1
    rw [image_G] at this
    exact this.trans e1
  have e3 : R.Rb S'' ag'' W ε' {false} w2 = 1 := by
    have := (hL S' (.fin 1) ((fun _ : Unit => false) ∘ ag') ag'' (fun _ => rfl) UK wfUK ε'
      {false} w2).1
    rw [relabelBack_w2] at this
    exact this.trans e2
  have := (hIOAci S'' ag'' wfV wfW hV ε' {false} GSMlimit.cond w2).1 rfl
  rw [back_w2] at this
  exact this.symm.trans e3

open Examples RF.ShootIAT GSMlimit in
/-- the bad action of the one-node tree carries at least `1` as well: (UFR) through (GSM),
(IGC) and (IND), with no need for (NRV) or (PAM) -/
theorem one_node_bad (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec) (hU : R.UFR)
    (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM) (hIGC : R.IGC) (hIND : R.IND) :
    1 ≤ R.Rb SgH' agH' TH' ε' Finset.univ vbad := by
  have e4 := shooter_bad R hO hRel hI hU hA hL hIOAci
  have e5 : 1 ≤ R.Rb S'' ag'' V ε' Finset.univ o2 :=
    e4.symm.le.trans (hG S'' ag'' V wfV ε' {false} Finset.univ (Finset.subset_univ _) o2).1
  have e6 : 1 ≤ R.Rb S'' (fun y => if ag'' y = true then false else ag'' y) V ε' Finset.univ o2 := by
    rw [(hIGC S'' ag'' V wfV ε' Finset.univ false true (Finset.mem_univ _) (Finset.mem_univ _) o2).1]
    exact e5
  have e7 : 1 ≤ R.Rb SgH agH TH ε' Finset.univ vH2 := by
    have := (hRel S'' SgH φH φH_bij _ agH hagφ V wfV ε' Finset.univ qφ2).1
    rw [qφ2_back, R.Rb_cast agH ε' Finset.univ hVφ qφ2, qφ2_cast] at this
    rw [this]
    exact e6
  have := (hIND INDfail.Sg 0 (.fin 0) agH wfTH wfTH' hH ε' Finset.univ rfl cH1 cH2 cH3 cH4 cH5 vbad).1 rfl
  rw [vH2_back] at this
  show 1 ≤ R.Rb SgH' (fun z : Option SgH.Y => z.elim (agH none) agH) TH' ε' Finset.univ vbad
  rw [this]
  exact e7

open Examples RF.ShootIAT GSMlimit in
/-- (GSM), (IGC) and (IND) cannot be combined with (NUR), given the load-and-shoot chain with
both (CFR) and (UFR): every action of the single agent of the one-node tree is charged -/
theorem no_GSM_IGC_IND_UFR_NUR (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec)
    (hC : R.CFR) (hU : R.UFR) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM)
    (hIGC : R.IGC) (hIND : R.IND) (hN : R.NUR) : False := by
  obtain ⟨e8, e9⟩ := one_node_two_safe R hO hRel hI hC hA hL hIOAci hG hIGC hIND
  have e10 := one_node_bad R hO hRel hI hU hA hL hIOAci hG hIGC hIND
  obtain ⟨σ, hσ⟩ := hN SgH' agH' TH' wfTH' ε' Finset.univ
  rcases hs : σ none with ⟨i⟩ | ⟨k⟩
  · fin_cases i
    · have hs' : σ none = Sum.inl (0 : Fin 2) := by rw [hs]; rfl
      have h0 := hσ v rfl (by
        show ((!decide (agH' none ∈ Finset.univ) || decide (Sum.inl (0 : Fin 2) = σ none)) && true) = true
        rw [hs']; simp)
      rw [h0] at e8
      norm_num at e8
    · have hs' : σ none = Sum.inl (1 : Fin 2) := by rw [hs]; rfl
      have h0 := hσ vbad rfl (by
        show ((!decide (agH' none ∈ Finset.univ) || decide (Sum.inl (1 : Fin 2) = σ none)) && true) = true
        rw [hs']; simp)
      rw [h0] at e10
      norm_num at e10
  · fin_cases k
    have hs' : σ none = Sum.inr (0 : Fin 1) := by rw [hs]; rfl
    have h0 := hσ vstop rfl (by
      show ((!decide (agH' none ∈ Finset.univ) || decide (Sum.inr (0 : Fin 1) = σ none)) && true) = true
      rw [hs']; simp)
    rw [h0] at e9
    norm_num at e9

open Examples RF.ShootIAT GSMlimit in
/-- (GSM), (IGC) and (IND) cannot be combined with (NUR) and (NRV) (given the load-and-shoot
chain (OCon), (Relabel), (IATdec), (CFR), (Anon), (ULI), (IOAci)) -/
theorem no_GSM_IGC_IND_NUR_NRV (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec)
    (hC : R.CFR) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM) (hIGC : R.IGC)
    (hIND : R.IND) (hN : R.NUR) (hNRV : R.NRV) : False := by
  obtain ⟨e8, e9⟩ := one_node_two_safe R hO hRel hI hC hA hL hIOAci hG hIGC hIND
  -- the bad action: (NRV) and (GSM)
  have e10 : 0 < R.Rb SgH' agH' TH' ε' Finset.univ vbad := by
    obtain ⟨G, -, hpos⟩ := hNRV SgH' agH' TH' wfTH' ε' nu cert vbad ⟨true, rfl, rfl⟩
    exact hpos.trans_le (hG SgH' agH' TH' wfTH' ε' G Finset.univ (Finset.subset_univ _) vbad).1
  -- (NUR): some strategy of the pair carries no responsibility at any of its outcomes
  obtain ⟨σ, hσ⟩ := hN SgH' agH' TH' wfTH' ε' Finset.univ
  rcases hs : σ none with ⟨i⟩ | ⟨k⟩
  · fin_cases i
    · have hs' : σ none = Sum.inl (0 : Fin 2) := by rw [hs]; rfl
      have h0 := hσ v rfl (by
        show ((!decide (agH' none ∈ Finset.univ) || decide (Sum.inl (0 : Fin 2) = σ none)) && true) = true
        rw [hs']; simp)
      rw [h0] at e8
      norm_num at e8
    · have hs' : σ none = Sum.inl (1 : Fin 2) := by rw [hs]; rfl
      have h0 := hσ vbad rfl (by
        show ((!decide (agH' none ∈ Finset.univ) || decide (Sum.inl (1 : Fin 2) = σ none)) && true) = true
        rw [hs']; simp)
      rw [h0] at e10
      exact lt_irrefl _ e10
  · fin_cases k
    have hs' : σ none = Sum.inr (0 : Fin 1) := by rw [hs]; rfl
    have h0 := hσ vstop rfl (by
      show ((!decide (agH' none ∈ Finset.univ) || decide (Sum.inr (0 : Fin 1) = σ none)) && true) = true
      rw [hs']; simp)
    rw [h0] at e9
    norm_num at e9

/-! ### (NUR) without (NRV)

The bad action of the merged one-node tree inherits its value from the two-action tree
{(go, safe), (go, bad)} by (PAM): removing stop does not increase the responsibility at the
remaining outcomes.  If that two-action tree charges its bad action at least `1` (the
normalisation of the one-node tree, which follows from (Norm) together with (ICPs), (IZP′) and
(Relabel) — not formalised here, hence a hypothesis), then with the two forced values of
`one_node_two_safe` every action of the single agent is charged, and (NUR) fails: (NRV) is
not needed. -/

namespace GSMlimit

/-- the bijection singling out stop (`Sum.inr 0`) as the action to remove -/
def eStop : SgH'.Act none ≃ (Ix.opt (.fin 1)).T :=
  ((Equiv.refl (Fin 2)).sumCongr finOneEquiv).trans (Equiv.optionEquivSumPUnit (Fin 2)).symm

/-- the children of the merged node, as a function -/
def childH' {K : Type} : SgH'.Act none → GTree SgH' Bool K := fun j => Sum.elim
  (fun c => (childH c).relabel (SgH.addLabelHom _)) (fun i => (otherH i).relabel (SgH.addLabelHom _)) j

/-- the two-action tree: the merged node without stop -/
abbrev TH'' {K : Type} : GTree (SgH'.addLabel (.fin 1)) Bool K :=
  .decision none fun i => (childH' (eStop.symm (some i))).relabel (SgH'.addLabelHom (.fin 1))

def lStop {K : Type} : CAM (K := K) (.fin 1) TH' TH'' := CAM.remove (S := SgH') none eStop childH'
def hStop {K : Type} : Ctx (SgH'.addLabelHom (.fin 1)) (CAM (K := K) (.fin 1)) TH' TH'' := .here lStop

/-- the agent assignment of the two-action tree, as (PAM) produces it -/
def agH'' : (SgH'.addLabel (.fin 1)).Y → Bool := fun z : Option SgH'.Y => z.elim (agH' none) agH'

/-- the bad action of the two-action tree -/
def rbad {K : Type} : Path (Path.here : Path (TH'' (K := K))).subtree := .cons (.dec (1 : Fin 2)) .here

theorem wfTH'' : (TH'' (K := K)).WF := rfl

theorem back_rbad : (hStop (K := K)).back CAM.bk ((Path.here : Path TH'').append rbad) = vbad := rfl

end GSMlimit

open Examples RF.ShootIAT GSMlimit in
/-- (GSM), (IGC), (IND) and (PAM) cannot be combined with (NUR), given the chain and the
normalisation of the two-action one-node tree (its bad action is charged at least `1`) -/
theorem no_GSM_IGC_IND_PAM_NUR (R : RF K) (hO : R.OCon) (hRel : R.Relabel) (hI : R.IATdec)
    (hC : R.CFR) (hA : R.Anon) (hL : R.ULI) (hIOAci : R.IOAci) (hG : R.GSM) (hIGC : R.IGC)
    (hIND : R.IND) (hP : R.PAM) (hN : R.NUR)
    (hbad : 1 ≤ R.Rb _ agH'' TH'' ε' Finset.univ ((Path.here : Path TH'').append rbad)) : False := by
  obtain ⟨e8, e9⟩ := one_node_two_safe R hO hRel hI hC hA hL hIOAci hG hIGC hIND
  -- (PAM): the bad action keeps its value when stop is removed
  have e10 : 1 ≤ R.Rb SgH' agH' TH' ε' Finset.univ vbad := by
    have := hP SgH' (.fin 1) agH' none wfTH' wfTH'' hStop ε' Finset.univ Path.here rfl rfl
      (Finset.mem_univ _) cH3 rbad rfl
    rw [back_rbad] at this
    exact hbad.trans this
  -- (NUR): some strategy of the agent carries no responsibility at any of its outcomes
  obtain ⟨σ, hσ⟩ := hN SgH' agH' TH' wfTH' ε' Finset.univ
  rcases hs : σ none with ⟨i⟩ | ⟨k⟩
  · fin_cases i
    · have hs' : σ none = Sum.inl (0 : Fin 2) := by rw [hs]; rfl
      have h0 := hσ v rfl (by
        show ((!decide (agH' none ∈ Finset.univ) || decide (Sum.inl (0 : Fin 2) = σ none)) && true) = true
        rw [hs']; simp)
      rw [h0] at e8
      norm_num at e8
    · have hs' : σ none = Sum.inl (1 : Fin 2) := by rw [hs]; rfl
      have h0 := hσ vbad rfl (by
        show ((!decide (agH' none ∈ Finset.univ) || decide (Sum.inl (1 : Fin 2) = σ none)) && true) = true
        rw [hs']; simp)
      rw [h0] at e10
      norm_num at e10
  · fin_cases k
    have hs' : σ none = Sum.inr (0 : Fin 1) := by rw [hs]; rfl
    have h0 := hσ vstop rfl (by
      show ((!decide (agH' none ∈ Finset.univ) || decide (Sum.inr (0 : Fin 1) = σ none)) && true) = true
      rw [hs']; simp)
    rw [h0] at e9
    norm_num at e9

end Responsibility

import Trial.Power.Axioms.FirstIPVerdictZFaithful
import Trial.Power.Axioms.FirstIPVerdictZEmpty

/-!
# Trial: The delay axiom for individual power may be asked only for relevant humans

The laws of the record (`HumanModel.WF`) make the conditioned policy `H.cond h a` a policy only for
humans that are relevant somewhere.  For another mover it may charge an action outside the menu,
whose landing the laws of the form do not bind.  The capability is then a recursion that stops at
the rank of the state, and it can be larger before a sure wait than after it.  The general form of
the separable claim (`IPSumFormGen`) and (I6-D) (`AxiomI6D`) both speak of every mover, so they
contradict each other (`FindingI6DGenEmpty`), already on `coverageExactDomain`.  Hence (I6-Dr),
`AxiomI6DGenRel`, in `FirstTheoremIPZFaithful`.

The instance (namespace `IPZJunk`): chance leads from `wait` to `root` in no time; at `root` the
human's menu has the one action `true`, which leads to `hit`; the action `false`, outside the
menu, leads back to `root`.  The human is relevant nowhere, and its conditioned policy gives `true`
the weight `α` and `false` the weight `β`.  The capability of the goal `hit` is `α (1 + β)` at
`root` and `α (1 + β + β² + β³)` at `wait`, for the rank 4 of `wait`.
-/

namespace SafeAgents

open Set

namespace IPZJunk

/-- **The states of the instance**.

The result is the type of the states; its constructors are below. -/
inductive St : Type
  /-- the waiting state -/
  | wait
  /-- the state of the human's event -/
  | root
  /-- the terminal state -/
  | hit
  deriving DecidableEq

/-- the signature: the human `false` and chance `true`, an event type of each, and the menu `true`
at every event; the action `false` is on no menu.

It has no parameters; the result is the signature. -/
abbrev sig : GameSig where
  M := Bool
  E := Bool
  B := Unit
  A := Bool
  kind := fun i => if i then Kind.chance else Kind.player
  owner := fun e => e
  menu := fun _ _ => [true]

/-- the world model: from `wait` to `root` by chance, from `root` to `hit` by the human's action
`true`; the action `false`, outside the menu, leads from `root` to `root`; no move takes time.

It has no parameters; the result is the world model over ℝ. -/
noncomputable def world : WorldModel sig St ℝ where
  info := fun _ _ => ()
  pre := fun
    | .wait => FinDist.pure (true, .wait)
    | .root => FinDist.pure (false, .root)
    | .hit => FinDist.zero
  land := fun _ y a => match y with
    | .wait => FinDist.pure .root
    | _ => FinDist.pure (if a then .hit else .root)
  hold := fun _ => WaitLaw.fixed 0
  wp := fun _ _ => true
  rank := fun
    | .wait => 4
    | .root => 1
    | .hit => 0
  importance := FinDist.zero

/-- the record: nobody is relevant; every mover has the goals `true`, the state `wait`, and `false`,
the state `hit`; the conditioned policy gives the action `true` the weight `α` and `false` the
weight `β`.

* `α`, `β`: the two weights

The result is the record over ℝ. -/
def record (α β : ℝ) : HumanModel sig (GoalSet Bool Bool St ℝ) Bool St ℝ where
  own := fun _ => false
  relevant := fun _ => []
  goals := fun _ => GoalSet.listed [true, false]
    (fun g x => decide (x = if g then .wait else .hit)) fun _ => 1
  cond := fun _ _ _ _ => ⟨[(true, α), (false, β)]⟩
  joint := fun _ _ => FinDist.pure true
  weight := fun _ => 1

/-- the own policy: the action `true`.

It has no parameters; the result is the profile over ℝ. -/
def prof : Profile sig ℝ := fun _ _ => FinDist.pure true

/-- Every move goes from `wait` to `root` or from `root` to `hit`.

* `m`: the move (implicit)
* `hm`: `m` is a move of `world`

The result is that alternative. -/
theorem isMove_cases {m : Move sig St} (hm : world.IsMove m) :
    m = ⟨.wait, true, .wait, true, .root⟩ ∨ m = ⟨.root, false, .root, true, .hit⟩ := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, hmenu, hland⟩ := hm
  have ha : a = true := List.mem_singleton.1 hmenu
  subst ha
  cases src with
  | wait =>
    have h := FinDist.Charges.of_pure hpre
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hd : dst = .root := FinDist.Charges.of_pure hland
    subst hd
    exact Or.inl rfl
  | root =>
    have h := FinDist.Charges.of_pure hpre
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hd : dst = .hit := FinDist.Charges.of_pure hland
    subst hd
    exact Or.inr rfl
  | hit =>
    obtain ⟨w, hw, -⟩ := hpre
    simp [world, FinDist.zero] at hw

/-- The instance is a member of `coverageExactDomain`, for all weights.

* `α`, `β`: the weights of the conditioned policy

The result is its membership. -/
theorem mem (α β : ℝ) : coverageExactDomain world (record α β) prof := by
  refine ⟨⟨⟨⟨?_, by intro q hq; simp [world, FinDist.zero] at hq⟩, ⟨?_, ?_⟩,
    fun _ => ⟨[true, false], by simp, fun _ => Iff.rfl⟩, fun _ _ _ => ⟨⟨_, rfl⟩, rfl⟩,
    fun _ _ h => absurd h List.not_mem_nil⟩, ?_⟩, ?_⟩
  · exact
      { pre_nonneg := by
          intro x q hq
          cases x <;> simp [world, FinDist.pure, FinDist.zero] at hq
          all_goals (rw [hq]; norm_num)
        pre_mass := by
          intro x
          cases x <;>
            simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.pure, FinDist.zero]
        menu_ok := by intro x q _; simp [EventGameForm.menuAt]
        chance_forced := by intro x q _ _; simp [EventGameForm.menuAt]
        land_prob := by
          intro x q _ a _
          rcases q with ⟨e, y⟩
          cases y <;> exact FinDist.isProb_pure _
        rank_lt := by
          intro m hm
          rcases isMove_cases hm with rfl | rfl <;> simp [world]
        hold_wf := fun _ _ => WaitLaw.fixed_wf le_rfl }
  · intro _ _ a ha
    exact List.mem_singleton.2 (FinDist.Charges.of_pure ha)
  · exact fun _ _ _ => FinDist.isProb_pure _
  · exact
      { own_player := fun _ h => absurd h Bool.false_ne_true
        relevant_nodup := fun _ => List.nodup_nil
        relevant_believed := fun _ _ h => absurd h List.not_mem_nil
        joint_isPolicy := ⟨fun _ _ _ a ha => List.mem_singleton.2 (FinDist.Charges.of_pure ha),
          fun _ _ _ _ _ => FinDist.isProb_pure _⟩
        cond_isPolicy := fun _ _ h => absurd h List.not_mem_nil }
  · intro m _ ps hps q hq
    have h : ps = [WaitPiece.fixed _] := FinDist.Charges.of_pure hps
    subst h
    rw [List.mem_singleton.1 hq]
    trivial

/-- the state policy under which the instance is evaluated: chance plays `true`, the human `true`
with the weight `α` and `false` with the weight `β`.

* `α`, `β`: the two weights

The result is the state policy. -/
def pol (α β : ℝ) : StatePolicy sig St ℝ := fun e _ =>
  if e then FinDist.pure true else ⟨[(true, α), (false, β)]⟩

/-- the one-step operator of the capability of the target `g` on the instance, without discounting.

* `α`, `β`: the weights of the conditioned policy
* `g`: the target
* `v`: the values one step later
* The last argument is the state, by cases.

The result is the value at the state. -/
def step (α β : ℝ) (g : St → Bool) (v : St → ℝ) : St → ℝ
  | .wait => if g .root then 1 else v .root
  | .root => α * (if g .hit then 1 else v .hit) + β * (if g .root then 1 else v .root)
  | .hit => 0

/-- **The capability on the instance is the iterate of `step`** with as many steps as the rank of
the state plus 1.

* `dr`, `ω`: the discount of the robot and the rate of the humans
* `α`, `β`: the weights of the conditioned policy
* `a`: the goal
* `x`: the state

The result is the capability at `x`. -/
theorem cap_eq (dr : Discount ℝ) (ω α β : ℝ) (a : Bool) (x : St) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val world (record α β) prof false a x
      = if decide (x = if a then .wait else .hit) then 1 else
        rankRec (fun x v => step α β (fun x => decide (x = if a then .wait else .hit)) v x) 0
          (world.rank x + 1) x := by
  set g : St → Bool := fun x => decide (x = if a then .wait else .hit) with hg
  refine (congrFun (paperGAC_eq_gac dr (Discount.ofRate ω) world (record α β) prof false a (tg := g)
    rfl rfl) x).trans ?_
  have hpol : (record α β).aimed world.toEventGameForm prof false a = pol α β := by
    funext e y
    cases e <;> rfl
  rw [hpol]
  show (if g x then 1 else _) = _
  have hstep : linStep (world.toEventGameForm.linConst (pol α β)
      (fun m => world.toEventGameForm.weight (Discount.ofRate ω).weight m •
        if world.toEventGameForm.hit g m then (1 : ℝ) else 0) fun _ => 0)
      (world.toEventGameForm.linKernel (pol α β) fun m =>
        world.toEventGameForm.weight (Discount.ofRate ω).weight m *
          if world.toEventGameForm.hit g m then 0 else 1).toKern
      = fun x v => step α β g v x := by
    have hw : ∀ m, world.toEventGameForm.weight (Discount.ofRate ω).weight m = 1 := fun m => by
      show (WaitLaw.fixed 0 : WaitLaw ℝ).discount ω (expFactor ω) = 1
      rw [WaitLaw.discount_fixed, expFactor_zero]
    have hhit : ∀ m, world.toEventGameForm.hit g m = g m.dst := fun m => rfl
    funext x v
    show world.toEventGameForm.linConst _ _ _ x + Meas.expect (FinDist.toFinsupp _) v = _
    rw [FinDist.expect_toFinsupp]
    simp only [EventGameForm.linConst, EventGameForm.linKernel, hw, hhit, one_mul, one_smul]
    cases x
    · simp [EventGameForm.moveLaw, world, pol, step, FinDist.pure, FinDist.bind, FinDist.map,
        FinDist.expect, FinDist.reweight, EventGameForm.isTerminal]
      split_ifs <;> simp
    · simp [EventGameForm.moveLaw, world, pol, step, FinDist.pure, FinDist.bind, FinDist.map,
        FinDist.expect, FinDist.reweight, EventGameForm.isTerminal]
      split_ifs <;> simp
      ring
    · simp [EventGameForm.moveLaw, world, step, FinDist.zero, FinDist.bind, FinDist.map,
        FinDist.expect, FinDist.reweight, EventGameForm.isTerminal]
  rw [← hstep]
  rfl

/-- The capabilities on the instance: of the goal `true` (the state `wait`) 0 at `root` and 1 at
`wait`, of the goal `false` (the state `hit`) `α + β α` at `root` and
`α + β (α + β (α + β α))` at `wait`.

* `dr`, `ω`: the discount of the robot and the rate of the humans
* `α`, `β`: the weights of the conditioned policy

The result is the conjunction of the four values. -/
theorem cap_values (dr : Discount ℝ) (ω α β : ℝ) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val world (record α β) prof false true
        .root = 0 ∧
      (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val world (record α β) prof false true
        .wait = 1 ∧
      (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val world (record α β) prof false false
        .root = α + β * α ∧
      (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val world (record α β) prof false false
        .wait = α + β * (α + β * (α + β * α)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [cap_eq] <;> simp [rankRec, step, world]

end IPZJunk

open IPZJunk in
/-- **The separable form for the paper's capability excludes (I6-D)** on `coverageExactDomain`,
hence on every larger domain [proved]: `AxiomI6D` and `IPSumFormGen` speak of every mover, and the
laws of the record leave the conditioned policies of movers that are relevant nowhere free.

The instance: `IPZJunk.world` with the weights `(1/4, 1)` and `(3/4, 0)`.  At `root` the sums are
`f (1/2) < f (3/4)`, at `wait` they are `f 1 + f 1 > f 1 + f (3/4)`; the wait takes no time.

* `dr`: the robot's discount
* `ω`: the rate of the humans (any real number)
* `I`: the individual power on the general layer
* `hs`: the separable form of `I` for the paper's capability on `coverageExactDomain`

The result is that (I6-D) fails for `I` on `coverageExactDomain`. -/
theorem FindingI6DGenEmpty (dr : Discount ℝ) (ω : ℝ) (I : IPObject ℝ)
    (hs : IPSeparableGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
      coverageExactDomain) : ¬ AxiomI6D I coverageExactDomain := by
  obtain ⟨f, F, -, hf, hf0, -, hF, hsum⟩ := hs
  intro hD
  have hval : ∀ α β x, I.val world (record α β) prof false x
      = F (f ((paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val world (record α β) prof false
          true x) + f ((paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val world (record α β)
          prof false false x)) := by
    intro α β x
    refine (hsum world (record α β) prof false x [true, false] (mem α β) (by simp)
      fun _ => Iff.rfl).trans (congrArg F ?_)
    simp
  have hwait : world.toEventGameForm.WaitsThen .wait .root 0 :=
    { not_terminal := rfl
      chance := by
        intro q hq
        have h : q = (true, .wait) := FinDist.Charges.of_pure hq
        subst h
        rfl
      lands := by
        intro m hm hs
        rcases isMove_cases hm with rfl | rfl
        · exact ⟨rfl, rfl, rfl⟩
        · exact absurd hs (by simp) }
  have hown : ∀ α β, (record α β).OwnGoalAt false St.wait := fun α β =>
    ⟨true, by simp [record, GoalSet.listed], by simp [record, GoalSet.listed], fun g _ hne => by
      cases g
      · exact ⟨_, rfl, by simp⟩
      · exact absurd rfl hne⟩
  obtain ⟨r1, w1, r2, w2⟩ := cap_values dr ω (1 / 4) 1
  obtain ⟨r1', w1', r2', w2'⟩ := cap_values dr ω (3 / 4) 0
  have hm : ∀ {x y : ℝ}, 0 ≤ x → x < y → y ≤ 1 → f x < f y := fun h0 h1 h2 =>
    hf ⟨h0, h1.le.trans h2⟩ ⟨h0.trans h1.le, h2⟩ h1
  have p1 : 0 < f (1 / 2) := hf0 ▸ hm le_rfl (by norm_num) (by norm_num)
  have p2 : f (1 / 2) < f (3 / 4) := hm (by norm_num) (by norm_num) (by norm_num)
  have p3 : f (3 / 4) < f 1 := hm (by norm_num) (by norm_num) le_rfl
  have e1 : (1 / 4 + 1 * (1 / 4) : ℝ) = 1 / 2 := by norm_num
  have e2 : (1 / 4 + 1 * (1 / 4 + 1 * (1 / 4 + 1 * (1 / 4))) : ℝ) = 1 := by norm_num
  have h := hD world (record (1 / 4) 1) prof false .wait .root world (record (3 / 4) 0) prof false
    .wait .root 0 (mem _ _) (mem _ _) le_rfl hwait hwait (hown _ _) (hown _ _) (by
      rw [hval, hval, r1, r2, r1', r2', e1, hf0, zero_add, zero_add, zero_mul, add_zero]
      exact hF (mem_Ioi.2 p1) (mem_Ioi.2 (p1.trans p2)) p2)
  rw [hval, hval, w1, w2, w1', w2', e2, zero_mul, add_zero] at h
  exact absurd h (hF (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith)).asymm

/-- **(I6-D) passes to a smaller domain**.

* `I`: the individual power (implicit)
* `𝒟`, `𝒟'`: the two domains (implicit)
* `h𝒟`: `𝒟'` is part of `𝒟`
* `h`: (I6-D) on `𝒟`

The result is (I6-D) on `𝒟'`. -/
theorem AxiomI6D.anti {I : IPObject ℝ} {𝒟 𝒟' : GenDomain ℝ}
    (h𝒟 : ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ)
      (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ), 𝒟' W H π → 𝒟 W H π)
    (h : AxiomI6D I 𝒟) : AxiomI6D I 𝒟' :=
  fun W H π i x₁ x₂ _ _ _ _ W' H' π' i' x₁' x₂' d hD hD' =>
    h W H π i x₁ x₂ W' H' π' i' x₁' x₂' d (h𝒟 W H π hD) (h𝒟 W' H' π' hD')

/-- **The separable form for the paper's capability excludes (I6-D)** on `coverageDomain` too
[proved], from `FindingI6DGenEmpty`.

* `dr`: the robot's discount
* `ω`: the rate of the humans (any real number)
* `I`: the individual power on the general layer
* `hs`: the separable form of `I` for the paper's capability on `coverageDomain`

The result is that (I6-D) fails for `I` on `coverageDomain`. -/
theorem FindingI6DGenCoverageEmpty (dr : Discount ℝ) (ω : ℝ) (I : IPObject ℝ)
    (hs : IPSeparableGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I coverageDomain) :
    ¬ AxiomI6D I coverageDomain := fun h =>
  FindingI6DGenEmpty dr ω I (hs.anti fun _ _ _ hD => hD.1.1) (h.anti fun _ _ _ hD => hD.1.1)

end SafeAgents

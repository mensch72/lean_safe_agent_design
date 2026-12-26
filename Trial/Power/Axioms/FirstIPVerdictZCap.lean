import Trial.Power.Axioms.FirstIPVerdictZRec

/-!
# Trial: Without laws for the policies assumed of the humans a capability can be any number

`coverageDomain` asks nothing of the conditioned policy `H.cond` of the record, and a `FinDist` is
a weighted list with any weights.  So the capability of a goal, the weighted sum of the first hits
under `H.cond`, can be any real number: `coverageDomain_cap_any`, with a model of one human, two
states, one event and one action, whose conditioned policy is the action with the weight `c`.  In
particular "the capabilities of carried goals lie in `[0, 1]`" (`hC` for short, a step on the way to
formula (2)) fails on `coverageDomain` (`not_coverageDomain_cap_mem`).

The laws of the record do not suffice for `hC`: a cut clock of the finite family of waiting times
stores its survival probability as a number of its own, and with a wrong number its discount weight
exceeds 1.  So `hC` fails on `coverageRecDomain` too (`not_coverageRecDomain_cap_mem`); it holds
with exact waits (`coverageExactDomain`, `paperGAC_mem_Icc`).
-/

namespace SafeAgents

namespace IPZCap

/-- the signature: one player (the human), one event type, one information state, one action.

It has no parameters; the result is the signature. -/
abbrev sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind := fun _ => Kind.player
  owner := fun _ => ()
  menu := fun _ _ => [()]

/-- the world model: at the state `false` the human's event comes, waits by the law `l` and lands
at the terminal state `true`.

* `l`: the law of the waiting time

The result is the world model over ℝ. -/
noncomputable def world (l : WaitLaw ℝ) : WorldModel sig Bool ℝ where
  info := fun _ _ => ()
  pre := fun
    | false => FinDist.pure ((), false)
    | true => FinDist.zero
  land := fun _ _ _ => FinDist.pure true
  hold := fun _ => l
  wp := fun _ _ => true
  rank := fun
    | false => 1
    | true => 0
  importance := FinDist.zero

/-- the record of the human: it is relevant at both states; its goals are `true`, every state
(coverage at the state `false` asks for it), and `false`, the end state `true`; while the human
aims at anything, it takes its one action **with the weight `c`**.

* `c`: the weight of the one action under the conditioned policy, any real number

The result is the record over ℝ. -/
def record (c : ℝ) : HumanModel sig (GoalSet Bool Bool Bool ℝ) Bool Bool ℝ where
  own := fun _ => false
  relevant := fun _ => [()]
  goals := fun _ => GoalSet.listed [true, false] (fun g x => g || x) fun _ => 1
  cond := fun _ _ _ _ => ⟨[((), c)]⟩
  joint := fun _ _ => FinDist.pure ()
  weight := fun _ => 1

variable {l : WaitLaw ℝ}

/-- the own policy: the one action.

It has no parameters; the result is the profile over ℝ. -/
def prof : Profile sig ℝ := fun _ _ => FinDist.pure ()

/-- Every move of the model goes from `false` to `true`.

* `l`: the law of the waiting time (implicit)
* `m`: the move (implicit)
* `hm`: `m` is a move of `world l`

The result is `m.src = false ∧ m.dst = true`. -/
theorem isMove {m : Move sig Bool} (hm : (world l).IsMove m) : m.src = false ∧ m.dst = true := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, -, hland⟩ := hm
  refine ⟨?_, FinDist.Charges.of_pure hland⟩
  cases src with
  | false => rfl
  | true =>
    obtain ⟨w, hw, -⟩ := hpre
    simp [world, FinDist.zero] at hw

/-- The model is a member of `coverageDomain`, for every weight `c`.

* `l`: the law of the waiting time (implicit)
* `hl`: it is well formed
* `c`: the weight of the action under the conditioned policy

The result is the membership of `(world l, record c, prof)`. -/
theorem mem (hl : l.WF) (c : ℝ) : coverageDomain (world l) (record c) prof := by
  refine ⟨⟨?_, by intro p hp; simp [world, FinDist.zero] at hp⟩,
    ⟨fun _ _ _ _ => List.mem_singleton.2 rfl, fun _ _ _ => FinDist.isProb_pure _⟩,
    fun _ => ⟨[true, false], by simp, fun _ => Iff.rfl⟩, fun _ _ _ => ⟨⟨_, rfl⟩, rfl⟩,
    fun _ _ _ => ⟨true, _, List.mem_cons_self, rfl, rfl⟩⟩
  exact
    { pre_nonneg := by
        intro x q hq
        cases x <;> simp [world, FinDist.pure, FinDist.zero] at hq
        rw [hq]
        norm_num
      pre_mass := by
        intro x
        cases x <;>
          simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.pure, FinDist.zero]
      menu_ok := by intro x q _; simp [EventGameForm.menuAt]
      chance_forced := by intro x q _ h; simp at h
      land_prob := fun _ _ _ _ _ => FinDist.isProb_pure _
      rank_lt := by
        intro m hm
        obtain ⟨h1, h2⟩ := isMove hm
        simp [world, h1, h2]
      hold_wf := fun _ _ => hl }

/-- With the weight `c = 1` the model is a member of `coverageRecDomain`.

* `l`: the law of the waiting time (implicit)
* `hl`: it is well formed

The result is the membership of `(world l, record 1, prof)`. -/
theorem mem_rec (hl : l.WF) : coverageRecDomain (world l) (record 1) prof :=
  ⟨mem hl 1,
    { own_player := fun _ h => absurd h Bool.false_ne_true
      relevant_nodup := fun _ => List.nodup_singleton _
      relevant_believed := fun _ _ _ => rfl
      joint_isPolicy := ⟨fun _ _ _ _ _ => List.mem_singleton.2 rfl,
        fun _ _ _ _ _ => FinDist.isProb_pure _⟩
      cond_isPolicy := fun _ _ _ _ _ _ _ => ⟨fun _ _ _ _ _ => List.mem_singleton.2 rfl,
        fun _ _ _ _ _ => FinDist.isProb_pure _⟩ }⟩

/-- **The capability of the goal `false` at the state `false`** is the weight `c` times the discount
weight of the wait, for the paper's family of rules.

* `dr`: the discount of the robot
* `ω`: the rate of the humans
* `l`: the law of the waiting time (implicit)
* `hl`: it is well formed
* `c`: the weight of the action under the conditioned policy

The result is that the capability is `c` times `l.discount ω (expFactor ω)`. -/
theorem cap_eq (dr : Discount ℝ) (ω : ℝ) (hl : l.WF) (c : ℝ) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (world l) (record c) prof () false
      false = c * l.discount ω (expFactor ω) := by
  have hR : (world l).toEventGameForm.RankLaw := (mem hl c).1.form.rank_lt
  have hσ : StatePolicy.OnMenu (fun _ _ => ⟨[((), c)]⟩ : StatePolicy sig Bool ℝ)
      (world l).toEventGameForm := fun _ _ _ _ => List.mem_singleton.2 rfl
  show (world l).toEventGameForm.gac _ (fun _ _ => ⟨[((), c)]⟩) (fun x => false || x) (fun _ => 0)
    false = _
  rw [EventGameForm.gac_eq_paper _ hR _ _ hσ _ _ fun _ _ => rfl]
  have hT : (world l).toEventGameForm.isTerminal false = false := rfl
  have hw : ((RuleFamily.paper dr (Discount.ofRate ω)) (world l)).weight (world l).toEventGameForm
      (some ()) ⟨false, (), false, (), true⟩ = l.discount ω (expFactor ω) := rfl
  have hL : (world l).toEventGameForm.moveLaw (fun _ _ => ⟨[((), c)]⟩) false
      = ⟨[(⟨false, (), false, (), true⟩, c)]⟩ := by
    simp [EventGameForm.moveLaw, world, FinDist.pure, FinDist.bind, FinDist.map]
  rw [EventGameForm.stepAt, EventGameForm.moveLawAt, hL, hT, FinDist.expect_map,
    FinDist.expect_reweight]
  simp [FinDist.expect, hw, EventGameForm.gac]

end IPZCap

/-- **On `coverageDomain` every real number is the capability of a goal of a relevant human**
[proved]: for every `c` there is a member with a human relevant at a state and a goal of that
human whose capability `paperGAC` there is `c`, for the paper's family of rules.  So capabilities
outside `[0, 1]`, for instance 2 and `−1`, occur.

* `dr`: the discount of the robot
* `ω`: the rate of the humans
* `c`: any real number

The result is that member, with its human, goal and state. -/
theorem coverageDomain_cap_any (dr : Discount ℝ) (ω c : ℝ) :
    ∃ (S : GameSig) (Γ X : Type) (W : WorldModel S X ℝ)
      (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ) (x : X),
      coverageDomain W H π ∧ h ∈ H.relevant x ∧ (H.goals h).carrier g ∧
        (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x = c :=
  ⟨IPZCap.sig, Bool, Bool, IPZCap.world (WaitLaw.fixed 0), IPZCap.record c, IPZCap.prof, (), false,
    false, IPZCap.mem (WaitLaw.fixed_wf le_rfl) c, List.mem_singleton.2 rfl,
    List.mem_cons_of_mem _ (List.mem_singleton.2 rfl), by
      rw [IPZCap.cap_eq dr ω (WaitLaw.fixed_wf le_rfl), WaitLaw.discount_fixed, expFactor_zero,
        mul_one]⟩

/-- **The capabilities of carried goals of relevant humans do not lie in `[0, 1]` on
`coverageDomain`** [proved], from `coverageDomain_cap_any` with `c = 2`.  So a proof of
formula (2) on `coverageDomain` cannot go through capabilities in `[0, 1]`.

* `dr`: the discount of the robot
* `ω`: the rate of the humans

The result is the negation of `C_h^g(x) ∈ [0, 1]` for all members, relevant humans and goals. -/
theorem not_coverageDomain_cap_mem (dr : Discount ℝ) (ω : ℝ) :
    ¬ ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ)
      (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ) (x : X),
      coverageDomain W H π → h ∈ H.relevant x → (H.goals h).carrier g →
        (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x
          ∈ Set.Icc (0 : ℝ) 1 := by
  intro hall
  obtain ⟨S, Γ, X, W, H, π, h, g, x, hD, hh, hg, hc⟩ := coverageDomain_cap_any dr ω 2
  have := hall W H π h g x hD hh hg
  rw [hc] at this
  exact absurd this.2 (by norm_num)

/-- **The capabilities of carried goals of relevant humans do not lie in `[0, 1]` on
`coverageRecDomain`** either [proved], for every rate `ω > 0`: the model of this file with proper
policies and, as its wait, the cut clock of the rate `Λ = 2ω / (1 − e^(−ω))`, cut at 1, with the
stored survival probability `1/2` (well formed, since `WaitPiece.WF` asks only a number in `(0, 1)`)
has a discount weight above 1 (`WaitPiece.discount_cut_le_one_iff`).

* `dr`: the discount of the robot
* `ω`: the rate of the humans (implicit)
* `hω`: `0 < ω`

The result is the negation of `C_h^g(x) ∈ [0, 1]` for all members, relevant humans and goals. -/
theorem not_coverageRecDomain_cap_mem (dr : Discount ℝ) {ω : ℝ} (hω : 0 < ω) :
    ¬ ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ)
      (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ) (x : X),
      coverageRecDomain W H π → h ∈ H.relevant x → (H.goals h).carrier g →
        (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val W H π h g x
          ∈ Set.Icc (0 : ℝ) 1 := by
  intro hall
  have hq : 0 < 1 - expFactor ω 1 := by
    unfold expFactor
    exact sub_pos.2 (exp_neg_lt_one (by linarith))
  set q : WaitPiece ℝ := WaitPiece.cut (2 * ω / (1 - expFactor ω 1)) 1 (1 / 2) with hqdef
  have hqw : q.WF := ⟨div_pos (by linarith) hq, one_pos, by norm_num, by norm_num⟩
  have hl : WaitLaw.WF (FinDist.pure [q]) := by
    refine ⟨FinDist.isProb_pure _, fun ps hps r hr => ?_⟩
    have := FinDist.Charges.of_pure hps
    subst this
    rw [List.mem_singleton.1 hr]
    exact hqw
  have h := (hall (IPZCap.world (FinDist.pure [q])) (IPZCap.record 1) IPZCap.prof () false false
    (IPZCap.mem_rec hl) (List.mem_singleton.2 rfl)
    (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))).2
  rw [IPZCap.cap_eq dr ω hl, one_mul] at h
  have hd : WaitLaw.discount ω (expFactor ω) (FinDist.pure [q]) = q.discount ω (expFactor ω) := by
    simp [WaitLaw.discount, WaitLaw.weightOf]
  rw [hd, WaitPiece.discount_cut_le_one_iff hω.le hqw] at h
  have : 2 * ω / (1 - expFactor ω 1) * (1 / 2) * (1 - expFactor ω 1) = ω := by
    field_simp
  rw [this] at h
  linarith

end SafeAgents

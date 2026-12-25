import Trial.Power.Axioms.Parallel

/-!
# On `coverageDomain` every real number is a capability

`coverageDomain` asks nothing of the conditioned policy `H.cond` of the record, and a `FinDist` is
a weighted list with any weights.  So the capability of a goal, the weighted sum of the first hits
under `H.cond`, can be any real number: `coverageDomain_cap_any`, with a model of one human, two
states, one event and one action, whose conditioned policy is the action with the weight `c`.  In
particular the hypothesis `hC` of `ipPaperFormGenRel_of_forms` (capabilities in `[0, 1]`) fails on
`coverageDomain` (`not_coverageDomain_cap_mem`); it holds where the record satisfies its laws.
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

/-- the world model: at the state `false` the human's event comes, takes no time and lands at the
terminal state `true`.

It has no parameters; the result is the world model over ℝ. -/
noncomputable def world : WorldModel sig Bool ℝ where
  info := fun _ _ => ()
  pre := fun
    | false => FinDist.pure ((), false)
    | true => FinDist.zero
  land := fun _ _ _ => FinDist.pure true
  hold := fun _ => WaitLaw.fixed 0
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

/-- the own policy: the one action.

It has no parameters; the result is the profile over ℝ. -/
def prof : Profile sig ℝ := fun _ _ => FinDist.pure ()

/-- Every move of the model goes from `false` to `true`.

* `m`: the move (implicit)
* `hm`: `m` is a move of `world`

The result is `m.src = false ∧ m.dst = true`. -/
theorem isMove {m : Move sig Bool} (hm : world.IsMove m) : m.src = false ∧ m.dst = true := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, -, hland⟩ := hm
  refine ⟨?_, FinDist.Charges.of_pure hland⟩
  cases src with
  | false => rfl
  | true =>
    obtain ⟨w, hw, -⟩ := hpre
    simp [world, FinDist.zero] at hw

/-- The model is a member of `coverageDomain`, for every weight `c`.

* `c`: the weight of the action under the conditioned policy

The result is the membership of `(world, record c, prof)`. -/
theorem mem (c : ℝ) : coverageDomain world (record c) prof := by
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
      hold_wf := fun _ _ => WaitLaw.fixed_wf le_rfl }

/-- **The capability of the goal `false` at the state `false` is the weight `c`**, for the paper's
family of rules.

* `dr`: the discount of the robot
* `ω`: the rate of the humans
* `c`: the weight of the action under the conditioned policy

The result is that the capability is `c`. -/
theorem cap_eq (dr : Discount ℝ) (ω c : ℝ) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val world (record c) prof () false false
      = c := by
  have hR : world.toEventGameForm.RankLaw := (mem c).1.form.rank_lt
  have hσ : StatePolicy.OnMenu (fun _ _ => ⟨[((), c)]⟩ : StatePolicy sig Bool ℝ)
      world.toEventGameForm := fun _ _ _ _ => List.mem_singleton.2 rfl
  show world.toEventGameForm.gac _ (fun _ _ => ⟨[((), c)]⟩) (fun x => false || x) (fun _ => 0)
    false = _
  rw [EventGameForm.gac_eq_paper _ hR _ _ hσ _ _ fun _ _ => rfl]
  have hT : world.toEventGameForm.isTerminal false = false := rfl
  have hw : ((RuleFamily.paper dr (Discount.ofRate ω)) world).weight world.toEventGameForm
      (some ()) ⟨false, (), false, (), true⟩ = 1 := by
    show (WaitLaw.fixed 0 : WaitLaw ℝ).discount ω (expFactor ω) = 1
    rw [WaitLaw.discount_fixed, expFactor_zero]
  have hL : world.toEventGameForm.moveLaw (fun _ _ => ⟨[((), c)]⟩) false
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
  ⟨IPZCap.sig, Bool, Bool, IPZCap.world, IPZCap.record c, IPZCap.prof, (), false, false,
    IPZCap.mem c, List.mem_singleton.2 rfl, List.mem_cons_of_mem _ (List.mem_singleton.2 rfl),
    IPZCap.cap_eq dr ω c⟩

/-- **The capabilities of carried goals of relevant humans do not lie in `[0, 1]` on
`coverageDomain`** [proved], from `coverageDomain_cap_any` with `c = 2`.  So the hypothesis `hC` of
`ipPaperFormGenRel_of_forms` cannot be met on `coverageDomain`.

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

end SafeAgents

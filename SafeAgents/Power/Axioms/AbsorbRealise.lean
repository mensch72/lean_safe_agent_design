import SafeAgents.Power.Axioms.Realise

/-!
# Step U16, level C: the absorbing part of the Round domain and the whole Round domain

Step U16 of `notes/phase-a-ip-findings.md`, Section 7, at the level C. The realisations R1 to R3
and the lemmas V1 to V5 are not restated on the part of the Round domain with absorbing goals
(`absorbingDomain ℝ`): a capability on a domain closed under four operations is carried to the
whole Round domain, where they hold, and it agrees there with the capability on the models of
the domain. The level I follows in `SafeAgents/Power/Axioms/AbsorbIP.lean`.

* **The model with an absorbing goal** `RoundModel.absorbModel M h g`: the states of the goal `g`
  of the human `h` are terminal; the human `h` has the goals `some ()` (the goal `g`) and `none`
  (all states), every other human the goal `none`. Its goals are absorbing
  (`RoundModel.absorbModel_goalsAbsorbing`), it lies in the Round domain if `M` does
  (`RoundModel.absorbModel_wf`), it has the step law of `M` (`RoundModel.absorbModel_stepLaw`)
  and from every state the probability of reaching `g` under the believed behaviour of `g`
  (`RoundModel.absorbModel_reachProb`).
* **The closed domains** `AbsorbClosed 𝒟`: a part of the Round domain that contains the models
  with an absorbing goal, R3 (`profileModel`), the products of two models R3 and the models with
  a goal of the empty set added; the Round domain (`absorbClosed_round`) and its part with
  absorbing goals (`absorbClosed_absorbing`) are closed.
* **The extension** `absorbExt C`: the capability of `g` in `M` is that of `some ()` in
  `M.absorbModel h g`. If `C` satisfies (C2a), (C3), (C4a) or (C5a) on a closed domain, then
  `absorbExt C` satisfies it on the Round domain (`absorbExt_axiomC2a` to `absorbExt_axiomC5a`),
  since every recursion step of `absorbExt C` is one of `C` on the domain (`absorbExt_gacStep`);
  with (C2a), (C3) and (C4a) on the domain, `absorbExt C` agrees with `C` on its models
  (`absorbExt_val_eq`, by induction on the rank) and so has the same profiles
  (`absorbExt_capProfile`).
* **Products of R3** (for (I7-S) at the level I): R3 is one-shot at its root
  (`absorb_profileModel_oneShotAt`); in the product of R3 with R3 for values 1 only, a pair goal
  has at the pair of roots the capability of its first goal (`absorb_prod_val`, by `GACSim`,
  with the marginal `absorb_toFinsupp_map_fst_prod`).

**Status**: proved in Lean, with the standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace SafeAgents

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **The model with the goal `g` of the human `h` made absorbing**: the form of `M` with the
states of `g` terminal (`terminal s || target g s`); the human `h` has the goals `some ()`, the
set of `g`, under the believed behaviour of `g` in `M`, and `none`, the set of all states, under
the joint law of `M`; every other human has the goal `none` only. Menus, transitions, ranks, the
joint law and the weight are those of `M`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars of the model (implicit)
* `M`: the model
* `h`: the human whose goal is made absorbing
* `g`: the goal of `h`

The result is a model with the goal labels `Option Unit`. -/
def absorbModel (M : RoundModel n St Ar Ah Γ K) (h : Fin n) (g : Γ) :
    RoundModel n St Ar Ah (Option Unit) K where
  terminal s := M.terminal s || M.target g s
  robotMenu := M.robotMenu
  humanMenu := M.humanMenu
  trans := M.trans
  rank := M.rank
  goals i := if i = h then [some (), none] else [none]
  target g' s := match g' with
    | some _ => M.target g s
    | none => true
  cond _ g' := match g' with
    | some _ => M.cond h g
    | none => M.joint
  joint := M.joint
  weight := M.weight

/-- **A joint law of `M` is a joint law of `M.absorbModel h g`**: the states not terminal in the
new model are not terminal in `M`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model
* `h`: the human
* `g`: the goal of `h` made absorbing
* `ν`: the joint law of the humans, per state (implicit)
* `hν`: `ν` is a joint law of the form of `M`

The result is that `ν` is a joint law of the form of `M.absorbModel h g`. -/
theorem absorbModel_isJoint [Semiring K] [PartialOrder K] (M : RoundModel n St Ar Ah Γ K)
    (h : Fin n) (g : Γ) {ν : St → FinDist K (List Ah)} (hν : M.toRoundForm.IsJoint ν) :
    (M.absorbModel h g).toRoundForm.IsJoint ν := fun s hs =>
  hν s (Bool.or_eq_false_iff.1 hs).1

/-- **The model with an absorbing goal lies in the Round domain** if `M` does and `g` is a goal
of `h`: the laws of the form hold at fewer states, the goal lists have no repetition, the
believed behaviours are joint laws, and the goal `none` covers every state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `M`: the model (implicit)
* `hM`: `M` lies in the Round domain
* `h`: the human (implicit)
* `g`: the goal made absorbing (implicit)
* `hg`: `g` is a goal of `h` in `M`

The result is `(M.absorbModel h g).WF`. -/
theorem absorbModel_wf [Semiring K] [PartialOrder K] {M : RoundModel n St Ar Ah Γ K}
    (hM : M.WF) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) : (M.absorbModel h g).WF := by
  refine ⟨⟨fun s hs => hM.form.robotMenu_ok s (Bool.or_eq_false_iff.1 hs).1,
    fun s hs => hM.form.humanMenu_ok s (Bool.or_eq_false_iff.1 hs).1,
    fun s hs => hM.form.trans_prob s (Bool.or_eq_false_iff.1 hs).1,
    fun s hs => hM.form.rank_lt s (Bool.or_eq_false_iff.1 hs).1⟩, fun i => ?_,
    fun i g' hg' => ?_, absorbModel_isJoint M h g hM.joint_joint, fun i s => ?_⟩
  · by_cases hi : i = h <;> simp [absorbModel, hi]
  · cases g' with
    | some _ => exact absorbModel_isJoint M h g (hM.cond_joint h g hg)
    | none => exact absorbModel_isJoint M h g hM.joint_joint
  · exact ⟨none, by by_cases hi : i = h <;> simp [absorbModel, hi], rfl⟩

/-- **The goals of the model with an absorbing goal are absorbing**: the states of `some ()` are
terminal, and `none` contains every state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars of the model (implicit)
* `[Zero K]`: the 0 that "charged" refers to
* `M`: the model
* `h`: the human
* `g`: the goal of `h` made absorbing

The result is `(M.absorbModel h g).GoalsAbsorbing`. -/
theorem absorbModel_goalsAbsorbing [Zero K] (M : RoundModel n St Ar Ah Γ K) (h : Fin n) (g : Γ) :
    (M.absorbModel h g).GoalsAbsorbing := by
  intro i g' _ s hs hte _ _ _ _ _ _
  cases g' with
  | some _ =>
    simp only [absorbModel] at hs hte
    simp [hs] at hte
  | none => rfl

/-- **The label `some ()` is a goal of `h`** in the model with an absorbing goal.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars of the model (implicit)
* `M`: the model
* `h`: the human
* `g`: the goal of `h` made absorbing

The result is `some () ∈ (M.absorbModel h g).goals h`. -/
theorem absorbModel_mem_goals (M : RoundModel n St Ar Ah Γ K) (h : Fin n) (g : Γ) :
    some () ∈ (M.absorbModel h g).goals h := by
  simp [absorbModel]

/-- **The model with an absorbing goal has the step law of `M`** (the form of a step does not
read the terminal states).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars of the model (implicit)
* `[Mul K]`: the products of weights
* `M`: the model
* `h`: the human
* `g`: the goal of `h` made absorbing
* `π`: the robot's policy
* `ν`: the joint law of the humans, per state
* `s`: the state

The result is `(M.absorbModel h g).stepLaw π ν s = M.stepLaw π ν s`. -/
theorem absorbModel_stepLaw [Mul K] (M : RoundModel n St Ar Ah Γ K) (h : Fin n) (g : Γ)
    (π : St → FinDist K Ar) (ν : St → FinDist K (List Ah)) (s : St) :
    (M.absorbModel h g).stepLaw π ν s = M.stepLaw π ν s := rfl

/-- **The probability of reaching `g` is the same in the model with `g` absorbing**, under the
believed behaviour of `g`, from every state: by induction on the rank, at a state outside `g`
and not terminal both are the expectation over the same step law, and at a state of `g` both
are 1 (the laws of the trajectories are probabilities).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the
  humans' actions, the goal labels and the scalars of the model (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[Nontrivial K]`: the weights form a
  non-trivial ordered semiring
* `M`: the model (implicit)
* `hM`: `M` lies in the Round domain
* `π`: the robot's policy (implicit)
* `hπ`: `π` is a policy on the robot's menus
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of `h` in `M`
* `s`: the state

The result is the equation of the two probabilities of reaching `g` from `s`. -/
theorem absorbModel_reachProb [Semiring K] [PartialOrder K] [IsOrderedRing K] [Nontrivial K]
    {M : RoundModel n St Ar Ah Γ K} (hM : M.WF) {π : St → FinDist K Ar}
    (hπ : IsPolicy M.robotMenu π) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) (s : St) :
    (M.absorbModel h g).reachProb π (M.cond h g) (M.target g) s =
      M.reachProb π (M.cond h g) (M.target g) s := by
  have hM' := absorbModel_wf hM hg
  have hν := hM.cond_joint h g hg
  have hν' := absorbModel_isJoint M h g hν
  suffices H : ∀ k s, M.rank s = k → (M.absorbModel h g).reachProb π (M.cond h g)
      (M.target g) s = M.reachProb π (M.cond h g) (M.target g) s from H _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk
  cases hta : M.target g s
  · cases hte : M.terminal s
    · have hte' : (M.absorbModel h g).terminal s = false := by
        simp [absorbModel, hte, hta]
      rw [RoundForm.reachProb, RoundForm.reachProb,
        trajExpect_restLaw_step hM' hπ hν' hte', trajExpect_restLaw_step hM hπ hν hte,
        absorbModel_stepLaw]
      refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
      have hy := stepLaw_rank_lt hM hπ hν hte ⟨p.2, hp, hp0⟩
      have := ih _ (hk ▸ hy) p.1 rfl
      simp only [RoundForm.reachProb] at this
      simp only [List.any_cons, hta, Bool.false_or]
      exact this
    · have hte' : (M.absorbModel h g).terminal s = true := by
        simp [absorbModel, hte]
      rw [RoundForm.reachProb_terminal _ _ _ _ hte', RoundForm.reachProb_terminal _ _ _ _ hte]
  · rw [RoundForm.reachProb, RoundForm.reachProb]
    simp only [List.any_cons, hta, Bool.true_or, ↓reduceIte]
    rw [← FinDist.mass_eq_expect, ← FinDist.mass_eq_expect,
      (trajRestLaw_isProb hM' hπ hν' s).2, (trajRestLaw_isProb hM hπ hν s).2]

end RoundModel

/-! ### The closed domains -/

/-- **A part of the Round domain closed under the operations of the transfer**: it lies in the
Round domain and contains the model with an absorbing goal (`RoundModel.absorbModel`) of every
model of the Round domain, every model R3 (`profileModel`), every product of two models R3 with
the same probabilities, and each of its models with a goal of the empty set added under the
model's joint law.

* `𝒟`: the domain, a class of models of the Round domain over ℝ

The result is that proposition, a structure of five fields. -/
structure AbsorbClosed (𝒟 : RoundDomain ℝ) : Prop where
  /-- the domain lies in the Round domain -/
  wf : SubDomain 𝒟 (roundDomain ℝ)
  /-- it contains `M.absorbModel h g` for every model `M` of the Round domain and goal `g` of
  `h` in `M` -/
  absorbModel : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ), M.WF →
    ∀ (h : Fin n) (g : Γ), g ∈ M.goals h → 𝒟 (M.absorbModel h g)
  /-- it contains every model R3 -/
  profile : ∀ (vs : List ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1), 𝒟 (profileModel vs qOf)
  /-- it contains each of its models with a goal of the empty set added to a human, under the
  model's joint law -/
  addGoal : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ), 𝒟 M →
    ∀ h : Fin n, 𝒟 (M.addGoal h (fun _ => false) M.joint)
  /-- it contains the product of two models R3 with the same choice of probabilities -/
  prod : ∀ (vs vs' : List ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1),
    𝒟 ((profileModel vs qOf).prod (profileModel vs' qOf))

/-! ### The extension of a capability to the Round domain -/

/-- **The extension of a capability to the whole Round domain**: the capability of the goal `g`
of `h` at `s` in `M` is the capability of the goal `some ()` at `s` in the model with `g`
absorbing, `M.absorbModel h g`. If `C` is given on a closed domain only, this reads `C` on that
domain only (`AbsorbClosed.absorbModel`).

* `C`: the capability object (level C) on the Round domain over ℝ

The result is the capability object `C'` with `C'(M, π, h, g, s) = C(M.absorbModel h g, π, h,
some (), s)`. -/
def absorbExt (C : RoundGACObject ℝ) : RoundGACObject ℝ where
  val M π h g s := C.val (M.absorbModel h g) π h (some ()) s

section Ext

variable {C : RoundGACObject ℝ} {𝒟 : RoundDomain ℝ}

/-- **The pair of the model with an absorbing goal and the policy is admissible in a closed
domain** if the pair of the model and the policy is admissible in the Round domain.

* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of `h` in `M`

The result is `Adm 𝒟 (M.absorbModel h g) π`. -/
theorem absorbExt_adm (hD : AbsorbClosed 𝒟) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M π)
    {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) : Adm 𝒟 (M.absorbModel h g) π :=
  ⟨hD.absorbModel M hM.1 h g hg, hM.2⟩

/-- **A recursion step of the extension is one of `C` on the closed domain**: the state is
outside the goal and not terminal in `M`, so also in `M.absorbModel h g`, which has the same step
law and believed behaviour.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `ℓ`: the law of the capability at the next state (implicit)
* `c`: the capability (implicit)
* `hc`: `GACStep (absorbExt C) (roundDomain ℝ) ℓ c`

The result is `GACStep C 𝒟 ℓ c`. -/
theorem absorbExt_gacStep (hD : AbsorbClosed 𝒟) {ℓ : Meas ℝ ℝ} {c : ℝ}
    (hc : GACStep (absorbExt C) (roundDomain ℝ) ℓ c) : GACStep C 𝒟 ℓ c := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, hℓ, rfl⟩ := hc
  exact ⟨n, St, Ar, Ah, Option Unit, M.absorbModel h g, π, h, some (), s, absorbExt_adm hD hM hg,
    M.absorbModel_mem_goals h g, hta, by simp [RoundModel.absorbModel, hte, hta], hℓ, rfl⟩

/-- **(C3) carries to the extension**: the goal `some ()` of `M.absorbModel h g` is the set of
`g`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h3`: (C3) for `C` on `𝒟`

The result is `AxiomC3 (absorbExt C) (roundDomain ℝ)`. -/
theorem absorbExt_axiomC3 (hD : AbsorbClosed 𝒟) (h3 : AxiomC3 C 𝒟) :
    AxiomC3 (absorbExt C) (roundDomain ℝ) := fun M π h g s hM hg =>
  h3 (M.absorbModel h g) π h (some ()) s (absorbExt_adm hD hM hg) (M.absorbModel_mem_goals h g)

/-- **(C2a) carries to the extension**: the probability of reaching the goal is the same in
`M.absorbModel h g` (`RoundModel.absorbModel_reachProb`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`

The result is `AxiomC2a (absorbExt C) (roundDomain ℝ)`. -/
theorem absorbExt_axiomC2a (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) :
    AxiomC2a (absorbExt C) (roundDomain ℝ) := fun M π h g s hM hg => by
  have := h2 (M.absorbModel h g) π h (some ()) s (absorbExt_adm hD hM hg)
    (M.absorbModel_mem_goals h g)
  rw [show (absorbExt C).val M π h g s = C.val (M.absorbModel h g) π h (some ()) s from rfl,
    this]
  exact Iff.of_eq (congrArg (fun x => ¬ 0 < x) (RoundModel.absorbModel_reachProb hM.1 hM.2 hg s))

/-- **(C4a) carries to the extension** (`absorbExt_gacStep`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h4`: (C4a) for `C` on `𝒟`

The result is `AxiomC4a (absorbExt C) (roundDomain ℝ)`. -/
theorem absorbExt_axiomC4a (hD : AbsorbClosed 𝒟) (h4 : AxiomC4a C 𝒟) :
    AxiomC4a (absorbExt C) (roundDomain ℝ) := fun ℓ c c' hc hc' =>
  h4 ℓ c c' (absorbExt_gacStep hD hc) (absorbExt_gacStep hD hc')

/-- **(C5a) carries to the extension** (`absorbExt_gacStep`, in both parts).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h5`: (C5a) for `C` on `𝒟`

The result is `AxiomC5a (absorbExt C) (roundDomain ℝ)`. -/
theorem absorbExt_axiomC5a (hD : AbsorbClosed 𝒟) (h5 : AxiomC5a C 𝒟) :
    AxiomC5a (absorbExt C) (roundDomain ℝ) :=
  ⟨fun ℓ ℓ' c c' hc hc' hr => h5.1 ℓ ℓ' c c' (absorbExt_gacStep hD hc)
      (absorbExt_gacStep hD hc') hr,
    fun ℓ c hc ε hε => by
      obtain ⟨δ, hδ, H⟩ := h5.2 ℓ c (absorbExt_gacStep hD hc) ε hε
      exact ⟨δ, hδ, fun ℓ' c' hc' hn => H ℓ' c' (absorbExt_gacStep hD hc') hn⟩⟩

/-- **On the models of the closed domain the extension is `C`**: by induction on the rank; at a
state of `g` both are 1 ((C3)), at a terminal state outside `g` both are 0 ((C2a)), and at the
other states both are recursion steps with the same law of the next capability ((C4a)), since
`M` and `M.absorbModel h g` lie in the domain and have the same step law.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of `𝒟`
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of `h` in `M`
* `s`: the state

The result is `(absorbExt C).val M π h g s = C.val M π h g s`. -/
theorem absorbExt_val_eq (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {π : St → FinDist ℝ Ar} (hM : Adm 𝒟 M π) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h)
    (s : St) : (absorbExt C).val M π h g s = C.val M π h g s := by
  have hMr : Adm (roundDomain ℝ) M π := ⟨hD.wf M hM.1, hM.2⟩
  have hA := absorbExt_adm hD hMr hg
  have hg' := M.absorbModel_mem_goals h g
  suffices H : ∀ k s, M.rank s = k → (absorbExt C).val M π h g s = C.val M π h g s from
    H _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk
  show C.val (M.absorbModel h g) π h (some ()) s = C.val M π h g s
  cases hta : M.target g s
  · cases hte : M.terminal s
    · have hte' : (M.absorbModel h g).terminal s = false := by
        simp [RoundModel.absorbModel, hte, hta]
      have hℓ : valueLaw ((M.absorbModel h g).stepLaw π ((M.absorbModel h g).cond h (some ())) s)
          (C.val (M.absorbModel h g) π h (some ())) =
          valueLaw (M.stepLaw π (M.cond h g) s) (C.val M π h g) := by
        simp only [valueLaw, FinDist.toFinsupp_map]
        rw [show (M.absorbModel h g).stepLaw π ((M.absorbModel h g).cond h (some ())) s =
          M.stepLaw π (M.cond h g) s from rfl]
        unfold Meas.map
        refine Finsupp.mapDomain_congr fun y hy => ?_
        have hc := FinDist.charges_of_mem_support hy
        exact ih _ (hk ▸ RoundModel.stepLaw_rank_lt hMr.1 hM.2 (hMr.1.cond_joint h g hg) hte hc)
          y rfl
      exact h4 _ _ _ ⟨n, St, Ar, Ah, Option Unit, M.absorbModel h g, π, h, some (), s, hA, hg',
        hta, hte', hℓ, rfl⟩ ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, rfl, rfl⟩
    · have hte' : (M.absorbModel h g).terminal s = true := by
        simp [RoundModel.absorbModel, hte]
      rw [(h2 _ π h _ s hA hg').2 (by
          rw [RoundForm.reachProb_terminal _ _ _ _ hte']
          simp [RoundModel.absorbModel, hta]),
        (h2 M π h g s hM hg).2 (by rw [RoundForm.reachProb_terminal _ _ _ _ hte, hta]; simp)]
  · rw [(h3 _ π h _ s hA hg').1 (by simpa [RoundModel.absorbModel] using hta),
      (h3 M π h g s hM hg).1 hta]

/-- **On the models of the closed domain the extension has the profiles of `C`**
(`absorbExt_val_eq`, goal by goal).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of `𝒟`
* `h`: the human
* `s`: the state

The result is `capProfile (absorbExt C) M π h s = capProfile C M π h s`. -/
theorem absorbExt_capProfile (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {π : St → FinDist ℝ Ar} (hM : Adm 𝒟 M π) (h : Fin n) (s : St) :
    capProfile (absorbExt C) M π h s = capProfile C M π h s := by
  rw [capProfile, capProfile, List.map_congr_left fun g hg => absorbExt_val_eq hD h2 h3 h4 hM hg s]

end Ext

/-! ### The Round domain and its part with absorbing goals are closed -/

/-- **The goals of R3 are absorbing**: its only state that is not terminal, the root, lies in the
goal `none` and in the goals `some i` with `vs[i] = 1`, which contain every state.

* `vs`: the list of the values of R3
* `qOf`: the probability chosen for each value

The result is `(profileModel vs qOf).GoalsAbsorbing`. -/
theorem absorb_profileModel_goalsAbsorbing (vs : List ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    (profileModel vs qOf).GoalsAbsorbing := by
  rintro _ (_ | i) _ (_ | _ | _) hs hte _ _ _ _ _ _
  · rfl
  · rfl
  · rfl
  · simp only [profileModel] at hs ⊢
    by_cases h1 : vs[i.1] = 1
    · simp [h1]
    · simp [h1] at hs
  all_goals simp [profileModel] at hte

/-- **A goal of the empty set keeps the goals absorbing**: the new goal contains no state, and
the old goals keep their sets and the form.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `hM`: the goals of `M` are absorbing
* `h`: the human who gets the new goal

The result is `(M.addGoal h (fun _ => false) M.joint).GoalsAbsorbing`. -/
theorem absorb_addGoal_goalsAbsorbing {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.GoalsAbsorbing) (h : Fin n) :
    (M.addGoal h (fun _ => false) M.joint).GoalsAbsorbing := by
  intro i g hg s hs hte ar har as has s' hs'
  cases g with
  | none => simp [RoundModel.addGoal] at hs
  | some g =>
    have hg' : g ∈ M.goals i := by
      simp only [RoundModel.addGoal, List.mem_append, List.mem_map] at hg
      rcases hg with ⟨g', hg', hgg⟩ | hg
      · cases hgg
        exact hg'
      · split_ifs at hg <;> simp at hg
    exact hM i g hg' s hs hte ar har as has s' hs'

/-- **The product of two models with absorbing goals has absorbing goals**: at a pair of states
in a pair goal, not terminal, each component is in its goal and not terminal, and the charged
next pairs have charged components (`FinDist.Charges.of_prod`).

* `n`: the number of humans of both models (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two models (implicit)
* `M₁`, `M₂`: the two models (implicit)
* `h₁`, `h₂`: the goals of `M₁` and of `M₂` are absorbing

The result is `(M₁.prod M₂).GoalsAbsorbing`. -/
theorem absorb_prod_goalsAbsorbing {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ} {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ}
    (h₁ : M₁.GoalsAbsorbing) (h₂ : M₂.GoalsAbsorbing) : (M₁.prod M₂).GoalsAbsorbing := by
  rintro i ⟨g₁, g₂⟩ hg s hs hte ar har as has s' hs'
  obtain ⟨hg₁, hg₂⟩ := List.pair_mem_product.1 hg
  obtain ⟨ht₁, ht₂⟩ := Bool.and_eq_true_iff.1 hs
  obtain ⟨he₁, he₂⟩ := Bool.or_eq_false_iff.1 hte
  obtain ⟨ha₁, ha₂⟩ := List.pair_mem_product.1 har
  obtain ⟨hj₁, hj₂⟩ := M₁.prod_jointAction M₂ has
  obtain ⟨hc₁, hc₂⟩ := FinDist.Charges.of_prod hs'
  exact Bool.and_eq_true_iff.2 ⟨h₁ i g₁ hg₁ s.1 ht₁ he₁ ar.1 ha₁ _ hj₁ s'.1 hc₁,
    h₂ i g₂ hg₂ s.2 ht₂ he₂ ar.2 ha₂ _ hj₂ s'.2 hc₂⟩

/-- **The Round domain is closed** (`RoundModel.absorbModel_wf`, `profileModel_wf`,
`RoundModel.addGoal_wf`, `RoundModel.prod_wf`).

It has no parameters; the result is `AbsorbClosed (roundDomain ℝ)`. -/
theorem absorbClosed_round : AbsorbClosed (roundDomain ℝ) where
  wf _ _ _ _ _ _ hM := hM
  absorbModel _ hM _ _ hg := RoundModel.absorbModel_wf hM hg
  profile vs qOf := profileModel_wf vs qOf
  addGoal M hM h := M.addGoal_wf hM h _ hM.joint_joint
  prod vs vs' qOf := RoundModel.prod_wf _ _ (profileModel_wf vs qOf) (profileModel_wf vs' qOf)

/-- **The part of the Round domain with absorbing goals is closed**: as `absorbClosed_round`,
with `RoundModel.absorbModel_goalsAbsorbing`, `absorb_profileModel_goalsAbsorbing`,
`absorb_addGoal_goalsAbsorbing` and `absorb_prod_goalsAbsorbing`.

It has no parameters; the result is `AbsorbClosed (absorbingDomain ℝ)`. -/
theorem absorbClosed_absorbing : AbsorbClosed (absorbingDomain ℝ) where
  wf _ _ _ _ _ _ hM := hM.1
  absorbModel M hM h g hg := ⟨RoundModel.absorbModel_wf hM hg, M.absorbModel_goalsAbsorbing h g⟩
  profile vs qOf := ⟨profileModel_wf vs qOf, absorb_profileModel_goalsAbsorbing vs qOf⟩
  addGoal M hM h := ⟨M.addGoal_wf hM.1 h _ hM.1.joint_joint,
    absorb_addGoal_goalsAbsorbing hM.2 h⟩
  prod vs vs' qOf := ⟨RoundModel.prod_wf _ _ (profileModel_wf vs qOf) (profileModel_wf vs' qOf),
    absorb_prod_goalsAbsorbing (absorb_profileModel_goalsAbsorbing vs qOf)
      (absorb_profileModel_goalsAbsorbing vs' qOf)⟩

/-! ### Products of R3 -/

/-- **From the root, R3 moves to terminal states**: every state that a transition from the root
charges is `lose` or a `win i`.

* `vs`: the list of the values of R3
* `qOf`: the probability chosen for each value
* `ar`: the robot's action
* `as`: the humans' joint action
* `y`: the next state (implicit)
* `hy`: the transition from the root under `ar` and `as` charges `y`

The result is `(profileModel vs qOf).terminal y = true`. -/
theorem absorb_profileModel_trans_root (vs : List ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) (ar : Unit)
    (as : List (Option (Fin vs.length))) {y : ProfSt vs.length}
    (hy : ((profileModel vs qOf).trans .root ar as).Charges y) :
    (profileModel vs qOf).terminal y = true := by
  cases y with
  | root =>
    exfalso
    obtain ⟨w, hw, -⟩ := hy
    rcases as with _ | ⟨_ | i, _ | ⟨a, l⟩⟩ <;> simp [profileModel, FinDist.pure] at hw
  | lose => rfl
  | win i => rfl

/-- **The only state of R3 that is not terminal is the root.**

* `vs`: the list of the values of R3 (implicit)
* `qOf`: the probability chosen for each value (implicit)
* `x`: the state (implicit)
* `hx`: `x` is not terminal

The result is `x = .root`. -/
theorem absorb_profileModel_root {vs : List ℝ} {qOf : ℝ → Set.Icc (0 : ℝ) 1}
    {x : ProfSt vs.length} (hx : (profileModel vs qOf).terminal x = false) : x = .root := by
  cases x <;> simp_all [profileModel]

/-- **R3 is one-shot at its root**: the rank is a horizon (1 at the root, 0 at the terminal
states), and it is 1 at the root.

* `vs`: the list of the values of R3
* `qOf`: the probability chosen for each value

The result is `OneShotAt (profileModel vs qOf) .root`. -/
theorem absorb_profileModel_oneShotAt (vs : List ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    OneShotAt (profileModel vs qOf) .root := by
  refine ⟨(profileModel vs qOf).rank, ⟨fun x => ?_, fun x hs ar _ as _ y hy => ?_⟩, rfl⟩
  · cases x <;> simp [profileModel]
  · cases x with
    | root =>
      have := absorb_profileModel_trans_root vs qOf ar as hy
      cases y <;> simp_all [profileModel]
    | lose => simp [profileModel] at hs
    | win i => simp [profileModel] at hs

/-- **The product of the robot's policies is a policy** on the robot's menus of the product of
two models R3, which offer the one pair `((), ())`.

* `vs`, `vs'`: the lists of the values of the two models R3
* `qOf`: the probability chosen for each value

The result is that `prodPolicy unitPolicy unitPolicy` is a policy on the robot's menus of the
product of `profileModel vs qOf` and `profileModel vs' qOf`. -/
theorem absorb_profileModel_prod_isPolicy (vs vs' : List ℝ) (qOf : ℝ → Set.Icc (0 : ℝ) 1) :
    IsPolicy ((profileModel vs qOf).prod (profileModel vs' qOf)).robotMenu
      (RoundModel.prodPolicy (unitPolicy (K := ℝ)) (unitPolicy (K := ℝ))) := by
  intro x
  refine ⟨fun a _ => ?_, fun _ => (FinDist.isProb_pure _).prod (FinDist.isProb_pure _)⟩
  obtain ⟨⟨⟩, ⟨⟩⟩ := a
  exact List.pair_mem_product.2 ⟨List.mem_singleton.2 rfl, List.mem_singleton.2 rfl⟩

/-- **The first marginal of a product law**: the image under `Prod.fst` of the denotation of
`d.prod e` is the denotation of `d` if `e` has the total mass 1.

* `α`, `β`: the points of the two laws (implicit)
* `d`: the first law
* `e`: the second law
* `he`: `e` has the total mass 1

The result is `Meas.map Prod.fst (d.prod e).toFinsupp = d.toFinsupp`. -/
theorem absorb_toFinsupp_map_fst_prod {α β : Type} (d : FinDist ℝ α) (e : FinDist ℝ β)
    (he : e.mass = 1) : Meas.map Prod.fst (d.prod e).toFinsupp = d.toFinsupp := by
  rw [← FinDist.toFinsupp_map]
  have h1 : (d.prod e).map Prod.fst = d.bind fun a => e.map fun _ => a := by
    simp [FinDist.prod, FinDist.bind, FinDist.map, List.map_flatMap, List.map_map,
      Function.comp_def]
  have h2 : d = d.bind FinDist.pure := by
    cases d
    simp [FinDist.bind, FinDist.pure]
  rw [h1]
  conv_rhs => rw [h2]
  refine FinDist.toFinsupp_bind_congr _ fun a _ => ?_
  rw [FinDist.toFinsupp_map, FinDist.toFinsupp_pure, Meas.map_eq_bind, Meas.bind_eq_expect]
  have : Meas.expect e.toFinsupp (fun _ => (Meas.pure a : Meas ℝ α)) =
      Meas.mass e.toFinsupp • (Meas.pure a : Meas ℝ α) := by
    simp only [Meas.expect, Meas.mass, Finsupp.sum, Finset.sum_smul]
  rw [this, FinDist.mass_toFinsupp, he, one_smul]

section Prod

variable {C : RoundGACObject ℝ}

/-- **In the product of R3 with R3 for the values `1ʲ`, a pair goal has at the pair of roots the
capability of its first goal**: every goal of the second component contains every state, so the
pair goal is the first goal on the first component; `GACSim` with the first projection, on the
pairs whose components are both terminal or both not, where the step law of the product has the
first marginal of the first component (`RoundModel.prod_stepLaw`,
`absorb_toFinsupp_map_fst_prod`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `vs`: the list of the values of the first model R3
* `j`: the number of the values 1 of the second model R3
* `qOf`: the probability chosen for each value
* `g₁`: the goal of the first component (implicit)
* `hg₁`: `g₁` is a goal of the human `0` in the first model
* `g₂`: the goal of the second component (implicit)
* `hg₂`: `g₂` is a goal of the human `0` in the second model

The result is the equation of the capability of `(g₁, g₂)` at `(root, root)` in the product and
that of `g₁` at the root of the first model. -/
theorem absorb_prod_val (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (vs : List ℝ) (j : ℕ) (qOf : ℝ → Set.Icc (0 : ℝ) 1)
    {g₁ : Option (Fin vs.length)} (hg₁ : g₁ ∈ (profileModel vs qOf).goals 0)
    {g₂ : Option (Fin (List.replicate j (1 : ℝ)).length)}
    (hg₂ : g₂ ∈ (profileModel (List.replicate j 1) qOf).goals 0) :
    C.val ((profileModel vs qOf).prod (profileModel (List.replicate j 1) qOf))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (g₁, g₂) (.root, .root) =
    C.val (profileModel vs qOf) unitPolicy 0 g₁ .root := by
  have hA₁ := profileModel_adm vs qOf
  have hA₂ := profileModel_adm (List.replicate j 1) qOf
  have hAP : Adm (roundDomain ℝ)
      ((profileModel vs qOf).prod (profileModel (List.replicate j 1) qOf))
      (RoundModel.prodPolicy unitPolicy unitPolicy) :=
    ⟨RoundModel.prod_wf _ _ hA₁.1 hA₂.1, absorb_profileModel_prod_isPolicy _ _ _⟩
  have ht₂ : ∀ y, (profileModel (List.replicate j 1) qOf).target g₂ y = true := by
    intro y
    cases g₂ with
    | none => rfl
    | some i => simp [profileModel]
  refine (GACSim h2 h3 h4 hAP hA₁ (List.pair_mem_product.2 ⟨hg₁, hg₂⟩) hg₁
    (fun x => (profileModel vs qOf).terminal x.1 =
      (profileModel (List.replicate j 1) qOf).terminal x.2) Prod.fst
    (fun x hx => ?_) (fun x _ => ?_) (fun x _ hte _ => ?_) (fun x _ hte _ y hy => ?_)
    (.root, .root) rfl).symm
  · show _ = ((profileModel vs qOf).terminal x.1 || _)
    rw [← hx, Bool.or_self]
  · show _ = ((profileModel vs qOf).target g₁ x.1 && _)
    rw [ht₂, Bool.and_true]
  · obtain ⟨-, hte₂⟩ := Bool.or_eq_false_iff.1 hte
    have hν₂ := hA₂.1.cond_joint 0 g₂ hg₂
    rw [show ((profileModel vs qOf).prod (profileModel (List.replicate j 1) qOf)).cond 0 (g₁, g₂)
        = RoundModel.prodJointLaw ((profileModel vs qOf).cond 0 g₁)
          ((profileModel (List.replicate j 1) qOf).cond 0 g₂) from rfl,
      RoundModel.prod_stepLaw _ _ _ _ (hA₁.1.cond_joint 0 g₁ hg₁) hν₂ x hte,
      absorb_toFinsupp_map_fst_prod _ _ (RoundModel.stepLaw_isProb hA₂.1 hA₂.2 hν₂ hte₂).2]
  · obtain ⟨hte₁, hte₂⟩ := Bool.or_eq_false_iff.1 hte
    obtain ⟨x₁, x₂⟩ := x
    obtain rfl := absorb_profileModel_root hte₁
    obtain rfl := absorb_profileModel_root hte₂
    obtain ⟨ar, -, hy₁⟩ := FinDist.Charges.of_bind hy
    obtain ⟨as, -, hy₂⟩ := FinDist.Charges.of_bind hy₁
    obtain ⟨hc₁, hc₂⟩ := FinDist.Charges.of_prod hy₂
    show _ = _
    rw [absorb_profileModel_trans_root _ _ _ _ hc₁, absorb_profileModel_trans_root _ _ _ _ hc₂]

end Prod

end SafeAgents

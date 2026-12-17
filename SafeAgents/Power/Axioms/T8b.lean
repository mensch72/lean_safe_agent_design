import SafeAgents.Power.Axioms.Findings

/-!
# (T8b) and the forms of Proposition 5: the false claim, its repairs, and (T8b-h), (L5b-h)

Step W18 of `notes/phase-a-ptl-findings.md` (Sections 4.3 and 7) and ruling 110.

`FindingT8bForms`, moved from `Trial/Power/Axioms/Findings.lean` as a claim, is false
(`not_findingT8bForms`): (P8a) makes `P` additive only at pairs of models with a common time
horizon, while (T8b) asks `T` to add at every pair of terminal states. The counter-model of
Section 4.3: `t8bP` (0 on models with a horizon, 1 on the others), `t8bT` (`discSum (1/2)` of its
sequence, the first form of Proposition 5), the chain `t8bChain` without a horizon and the static
model `staticCountsModel (1)`.

Beside it, the two repaired claims of Section 4.3, proved: (a) `FindingT8bFormsCIP`, with (C2a),
(C3w), (I1a) and (P1a) added (a terminal state has the capability profile of a static model,
`t8bAt`, where (P8a) applies); (b) `FindingT8bFormsPAdd`, with (P8a) replaced by the additivity of
`P` at every pair of terminal states (`PPAddsTerminal`).

The verdicts on the readings (T8b-h) and (L5b-h) of ruling 110 (`AxiomT8bh`, `AxiomL5bh`): with
(P8a), every form of Proposition 5 meets (T8b-h) (`FindingT8bhForms`); with (T8b-h), every form of
Proposition 6 meets (L5b-h) (`FindingL5bhForms`), and with (T8b) every form meets (L5b)
(`FindingL5bForms`). The paper's objects are checked in `Trial/Power/Axioms/PaperT8b.lean`.
-/

namespace SafeAgents

/-! ### The counter-model of Section 4.3 -/

/-- **The states of the chain `N`** (`t8bChain`) of `notes/phase-a-ptl-findings.md`,
Section 4.3: `a`, `b` and the terminal state `t`.

The result is the type of the three states; its constructors are below. -/
inductive T8bSt : Type
  /-- the start state, which moves to `b` or to `t` -/
  | a
  /-- the middle state, which moves to `t` -/
  | b
  /-- the terminal state -/
  | t
  deriving DecidableEq

open Classical in
/-- **The aggregate of the counter-model**: `P = 0` on the models that have a time horizon
(`RoundForm.HasHorizon`) and `P = 1` on the others, at every state, for every policy and list of
counted humans (classical choice decides the condition).

It has no parameters; the result is an object of present aggregate power on the Round domain
over ℝ. -/
noncomputable def t8bP : RoundPPObject ℝ :=
  ⟨fun M _ _ _ => if ∃ T, M.HasHorizon T then 0 else 1⟩

/-- **The trajectory-specific power of the counter-model**: `T = ∑_u (1/2)^u P(s_u)` along the
trajectory, with `P = t8bP` (`discSum` of `ppSeq`), the first form of Proposition 5 with `λ = 1`
and `γ_r = 1/2`.

It has no parameters; the result is an object of trajectory-specific power on the Round domain
over ℝ. -/
noncomputable def t8bT : RoundTPObject ℝ :=
  ⟨fun M πr who s rest => discSum (1 / 2) (ppSeq t8bP M πr who s rest)⟩

/-- **The chain `N` of Section 4.3**: one human, the single action `()` for the robot and for the
human; `a` moves to `b` or to `t` with probability `1/2` each, `b` moves to `t`, `t` is terminal;
the ranks are 2, 1, 0; the one goal `()` is the set of all states; every believed behaviour is the
point mass on `[()]`; the weight is the counting measure.  The plays from `a` have one or two
steps, so `N` has no time horizon (`t8bChain_noHorizon`).

It has no parameters; the result is a model of the Round domain over ℝ with one human. -/
noncomputable def t8bChain : RoundModel 1 T8bSt Unit Unit Unit ℝ where
  terminal x := match x with
    | .t => true
    | _ => false
  robotMenu _ := [()]
  humanMenu _ _ := [()]
  trans x _ _ := match x with
    | .a => ⟨[(.b, 1 / 2), (.t, 1 / 2)]⟩
    | .b => FinDist.pure .t
    | .t => FinDist.zero
  rank x := match x with
    | .a => 2
    | .b => 1
    | .t => 0
  goals _ := [()]
  target _ _ := true
  cond _ _ _ := FinDist.pure [()]
  joint _ := FinDist.pure [()]
  weight := countingWeight [.a, .b, .t]

/-- **The chain `N` lies in the Round domain**: the menus are `[()]`, the step from `a` is a
probability with two points, the step from `b` the point mass at `t`, each lowers the rank, every
believed behaviour is a joint law, and the goal of all states gives coverage (G1).

It has no parameters; the result is `t8bChain.WF`. -/
theorem t8bChain_wf : t8bChain.WF := by
  have hj : t8bChain.toRoundForm.IsJoint fun _ => FinDist.pure [()] :=
    t8bChain.toRoundForm.isJoint_pure_singleton (a := fun _ => ())
      fun _ _ => List.mem_singleton.2 rfl
  refine ⟨⟨fun _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩,
    fun _ _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩, ?_, ?_⟩,
    fun _ => List.nodup_singleton _, fun _ _ _ => hj, hj,
    fun _ _ => ⟨(), List.mem_singleton.2 rfl, rfl⟩⟩
  · rintro (_ | _ | _) hs ar _ as _
    · refine ⟨fun e he => ?_, by norm_num [FinDist.mass, t8bChain]⟩
      simp only [t8bChain, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> norm_num
    · exact FinDist.isProb_pure _
    · simp [t8bChain] at hs
  · rintro (_ | _ | _) hs ar _ as _ y hy
    · obtain ⟨w, hw, -⟩ := hy
      simp only [t8bChain, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [t8bChain]
    · obtain rfl := FinDist.Charges.of_pure hy
      simp [t8bChain]
    · simp [t8bChain] at hs

/-- **The chain `N` has no time horizon**: a horizon `T` would give `T(t) = 0`, `T(b) = 1` and
`T(a) = T(t) + 1 = T(b) + 1`.

It has no parameters; the result is `¬ ∃ T, t8bChain.HasHorizon T`. -/
theorem t8bChain_noHorizon : ¬ ∃ T, t8bChain.HasHorizon T := by
  rintro ⟨T, hT⟩
  have ht : T .t = 0 := (hT.terminal_iff .t).1 rfl
  have hj : ∀ s, t8bChain.JointAction s [()] := fun s =>
    t8bChain.toRoundForm.jointAction_singleton s (List.mem_singleton.2 rfl)
  have hb := hT.step .b rfl () (List.mem_singleton.2 rfl) _ (hj .b) .t
    ⟨1, by simp [t8bChain, FinDist.pure], one_ne_zero⟩
  have ha₁ := hT.step .a rfl () (List.mem_singleton.2 rfl) _ (hj .a) .t
    ⟨1 / 2, by simp [t8bChain], by norm_num⟩
  have ha₂ := hT.step .a rfl () (List.mem_singleton.2 rfl) _ (hj .a) .b
    ⟨1 / 2, by simp [t8bChain], by norm_num⟩
  omega

/-- The static model with one goal, `staticCountsModel (1)`, has the time horizon 0.

It has no parameters; the result is that `fun _ => 0` is a horizon of it. -/
private theorem t8b_static_hasHorizon :
    (staticCountsModel ℝ (fun _ : Fin 1 => 1)).HasHorizon fun _ => 0 :=
  ⟨fun _ => by simp [staticCountsModel], fun _ hs => by simp [staticCountsModel] at hs⟩

/-- The product of the chain `N` with `staticCountsModel (1)` has the time horizon 0: every
state of the product is terminal, since every state of the static model is.

It has no parameters; the result is that `fun _ => 0` is a horizon of the product. -/
private theorem t8b_prod_hasHorizon :
    (t8bChain.prod (staticCountsModel ℝ (fun _ : Fin 1 => 1))).HasHorizon fun _ => 0 :=
  ⟨fun _ => by simp [RoundModel.prod, staticCountsModel],
    fun _ hs => by simp [RoundModel.prod, staticCountsModel] at hs⟩

/-- **The aggregate of the counter-model meets (P8a)**: `SameHorizon` gives horizons of both
components, hence of the product (`RoundModel.prod_hasHorizon`), so all three values are 0.

It has no parameters; the result is `AxiomP8a t8bP (roundDomain ℝ)`. -/
theorem t8bP_axiomP8a : AxiomP8a t8bP (roundDomain ℝ) := by
  intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ _ _ _ ⟨T₁, T₂, h₁, h₂, _⟩
  have hp : ∃ T, (M₁.prod M₂).HasHorizon T := ⟨_, RoundModel.prod_hasHorizon M₁ M₂ h₁ h₂⟩
  simp only [t8bP, ite_eq_left hp, ite_eq_left (⟨T₁, h₁⟩ : ∃ T, M₁.HasHorizon T),
    ite_eq_left (⟨T₂, h₂⟩ : ∃ T, M₂.HasHorizon T), add_zero]

/-- **The trajectory-specific power of the counter-model has the first form of Proposition 5**,
with `λ = 1` and `γ_r = 1/2`, by its definition.

It has no parameters; the result is `TPFirstForm t8bP t8bT (roundDomain ℝ)`. -/
theorem t8bT_first : TPFirstForm t8bP t8bT (roundDomain ℝ) := by
  refine ⟨1, 1 / 2, one_pos, by norm_num, by norm_num, ?_⟩
  rintro xs v ⟨n, St, Ar, Ah, Γ, M, πr, who, s, rest, -, -, -, -, rfl, rfl⟩
  show _ = 1 * _
  rw [one_mul]
  rfl

/-! ### The claim, false -/

/-- **(T8b) does not separate the forms of Proposition 5** [false as stated: disproved in Lean,
`not_findingT8bForms`; (P8a) gives the additivity of `P` only at pairs with a common horizon;
`notes/phase-a-ptl-findings.md`, Section 4.3; ruling 110].  On a trajectory of one state each
form is a multiple of `P`, so where `P` adds at pairs of terminal states (as (P8a) gives), every
form satisfies (T8b).  (T8b) fixes the outer transform only at the values that `P` takes at
terminal states, a discrete set for one human: the transform is left free elsewhere.

The claim has no parameters; inside it, `P` is the object of present aggregate power and `T` the
object of trajectory-specific aggregate power on the Round domain, and the hypotheses are (P8a)
and one of the three forms of Proposition 5 for `T` against `P`, on the Round domain over ℝ.
Its conclusion is (T8b) for `T`. -/
def FindingT8bForms : Prop :=
    ∀ (P : RoundPPObject ℝ) (T : RoundTPObject ℝ), AxiomP8a P (roundDomain ℝ) →
      (TPFirstForm P T (roundDomain ℝ) ∨ TPSecondForm P T (roundDomain ℝ) ∨
        TPThirdForm P T (roundDomain ℝ)) → AxiomT8b T (roundDomain ℝ)

/-- **`FindingT8bForms` is false** (ruling 110; the counter-model of
`notes/phase-a-ptl-findings.md`, Section 4.3): `t8bP` meets (P8a) (`t8bP_axiomP8a`) and `t8bT`
has the first form of Proposition 5 (`t8bT_first`), but (T8b) fails at the pair of terminal
states `(t, ())` of `t8bChain` and `staticCountsModel (1)`: the product has the horizon 0, so
`T = P = 0` there, while `t8bChain` has no horizon (`t8bChain_noHorizon`), so the sum of the two
values is `1 + 0`.

The theorem has no parameters; the result is `¬ FindingT8bForms`. -/
theorem not_findingT8bForms : ¬ FindingT8bForms := by
  intro h
  have hS := staticCountsModel_wf (K := ℝ) (ks := fun _ : Fin 1 => 1) fun _ => Nat.one_pos
  have hA₁ : Adm (roundDomain ℝ) t8bChain unitPolicy :=
    ⟨t8bChain_wf, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hA₂ : Adm (roundDomain ℝ) (staticCountsModel ℝ (fun _ : Fin 1 => 1)) unitPolicy :=
    ⟨hS, unitPolicy_isPolicy _ fun _ => rfl⟩
  have e := h t8bP t8bT t8bP_axiomP8a (Or.inl t8bT_first) t8bChain unitPolicy
    (staticCountsModel ℝ (fun _ : Fin 1 => 1)) unitPolicy .t () hA₁ hA₂
    (RoundModel.prod_wf _ _ t8bChain_wf hS) rfl rfl
  simp only [t8bT, ppSeq, List.map, discSum, List.mapIdx_cons, List.mapIdx_nil, pow_zero,
    one_mul, List.sum_cons, List.sum_nil, add_zero, t8bP,
    ite_eq_left (⟨_, t8b_prod_hasHorizon⟩ : ∃ T, _), ite_eq_right t8bChain_noHorizon,
    ite_eq_left (⟨_, t8b_static_hasHorizon⟩ : ∃ T, _)] at e
  norm_num at e

/-! ### The repaired claims (a) and (b) of Section 4.3 -/

/-- **`P` adds at every pair of terminal states** (the hypothesis of the repair (b) of
`notes/phase-a-ptl-findings.md`, Section 4.3, ruling 110; the analogue of (T8b) for `P`): for two
admissible models with one human, who is counted, and the product in the domain, at terminal
`s₁`, `s₂`: `P_{M₁×M₂}(s₁, s₂) = P_{M₁}(s₁) + P_{M₂}(s₂)`, with no condition on the horizons.

* `P`: the object of present aggregate power on the Round domain over ℝ
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def PPAddsTerminal (P : RoundPPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∀ {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel 1 St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
    (M₂ : RoundModel 1 St₂ Ar₂ Ah₂ Γ₂ ℝ) (π₂ : St₂ → FinDist ℝ Ar₂) (s₁ : St₁) (s₂ : St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → 𝒟 (M₁.prod M₂) →
    M₁.terminal s₁ = true → M₂.terminal s₂ = true →
    P.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [0] (s₁, s₂)
      = P.val M₁ π₁ [0] s₁ + P.val M₂ π₂ [0] s₂

/-- **On a trajectory of one state each form of Proposition 5 is a multiple of `P`**: `λ x`,
`−λη x` and `λη x` for the first, second and third form (`discSum γ [x] = x`,
`ld 2^(−ηx) = −ηx`).

* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific power (implicit)
* `𝒟`: the domain (implicit)
* `hF`: `T` has one of the three forms of Proposition 5 against `P` on `𝒟`

The result is a constant `c` with `v = c x` for every realised one-entry sequence `[x]` with the
value `v` (`TPAt`). -/
theorem t8b_forms_single {P : RoundPPObject ℝ} {T : RoundTPObject ℝ} {𝒟 : RoundDomain ℝ}
    (hF : TPFirstForm P T 𝒟 ∨ TPSecondForm P T 𝒟 ∨ TPThirdForm P T 𝒟) :
    ∃ c : ℝ, ∀ x v, TPAt P T 𝒟 [x] v → v = c * x := by
  have h2 : ∀ y : ℝ, Real.logb 2 ((2 : ℝ) ^ y) = y := fun y =>
    Real.logb_rpow (by norm_num) (by norm_num)
  rcases hF with ⟨lam, γ, -, -, -, h⟩ | ⟨lam, γ, η, -, -, -, -, h⟩ | ⟨lam, γ, η, -, -, -, -, h⟩
  · exact ⟨lam, fun x v hv => by rw [h _ _ hv]; simp [discSum]⟩
  · exact ⟨-(lam * η), fun x v hv => by rw [h _ _ hv]; simp [discSum, h2]; ring⟩
  · exact ⟨lam * η, fun x v hv => by rw [h _ _ hv]; simp [discSum, h2]; ring⟩

/-- **The one-state trajectory at a terminal state is realised**: with the one human counted,
`(s, [])` is a play, so the sequence `[P(s)]` is realised with the value `T(s, [])`.

* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific power (implicit)
* `𝒟`: the domain (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
  (implicit)
* `M`: the model with one human
* `π`: the robot's policy
* `s`: the state
* `hA`: `(M, π)` is an admissible pair of `𝒟`
* `ht`: `s` is terminal

The result is `TPAt P T 𝒟 [P(s)] (T(s, []))`, with the human `0` counted. -/
theorem t8b_tpAt_terminal {P : RoundPPObject ℝ} {T : RoundTPObject ℝ} {𝒟 : RoundDomain ℝ}
    {St Ar Ah Γ : Type} (M : RoundModel 1 St Ar Ah Γ ℝ) (π : St → FinDist ℝ Ar) (s : St)
    (hA : Adm 𝒟 M π) (ht : M.terminal s = true) :
    TPAt P T 𝒟 [P.val M π [0] s] (T.val M π [0] s []) :=
  ⟨1, St, Ar, Ah, Γ, M, π, [0], s, [], hA, List.nodup_singleton _, List.cons_ne_nil _ _, ht,
    rfl, rfl⟩

/-- **The repaired claim (b) of Section 4.3** (ruling 110; proved): where `P` adds at every
pair of terminal states (`PPAddsTerminal`), every form of Proposition 5 satisfies (T8b).  The
step of the docstring of `FindingT8bForms`: on a trajectory of one state each form is `c P`
(`t8b_forms_single`), and the plays `(s₁, s₂), []` of the product are realised (the product
policy is a policy, `RoundModel.prodPolicy_isPolicy`).

* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed
  hypotheses after it are `PPAddsTerminal P` and one of the three forms of Proposition 5 for `T`
  against `P`, on the Round domain over ℝ

The result is (T8b) for `T`. -/
theorem FindingT8bFormsPAdd :
    ∀ (P : RoundPPObject ℝ) (T : RoundTPObject ℝ), PPAddsTerminal P (roundDomain ℝ) →
      (TPFirstForm P T (roundDomain ℝ) ∨ TPSecondForm P T (roundDomain ℝ) ∨
        TPThirdForm P T (roundDomain ℝ)) → AxiomT8b T (roundDomain ℝ) := by
  intro P T hadd hF
  obtain ⟨c, hc⟩ := t8b_forms_single hF
  intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD ht₁ ht₂
  have hA : Adm (roundDomain ℝ) (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) :=
    ⟨hD, RoundModel.prodPolicy_isPolicy hA₁.2 hA₂.2⟩
  have ht : (M₁.prod M₂).terminal (s₁, s₂) = true := by simp [RoundModel.prod, ht₁]
  rw [hc _ _ (t8b_tpAt_terminal _ _ _ hA ht), hc _ _ (t8b_tpAt_terminal _ _ _ hA₁ ht₁),
    hc _ _ (t8b_tpAt_terminal _ _ _ hA₂ ht₂), hadd M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD ht₁ ht₂]
  ring

/-- **The static model at a state**: one state `()`, terminal, with the goal labels of `M` and,
for each label, the goal that contains `()` exactly when the goal of `M` contains `s`; the menus
are `[()]`, every believed behaviour the point mass.  At `()` it has the capability profile of
`M` at a terminal `s` (under (C2a) and (C3w)), and every two such models have the common horizon
0.

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`, `K`: the states, the robot's and the humans' actions, the goal labels
  and the scalars of `M` (implicit)
* `[One K]`: the weight 1 of the point masses and of the state
* `M`: the model
* `s`: the state of `M` whose goals are copied

The result is a model of the Round domain on the single state `()`, with the goal labels of
`M`. -/
def t8bAt {n : ℕ} {St Ar Ah Γ K : Type} [One K] (M : RoundModel n St Ar Ah Γ K) (s : St) :
    RoundModel n Unit Unit Unit Γ K where
  terminal _ := true
  robotMenu _ := [()]
  humanMenu _ _ := [()]
  trans _ _ _ := FinDist.zero
  rank _ := 0
  goals := M.goals
  target g _ := M.target g s
  cond _ _ _ := FinDist.pure (List.replicate n ())
  joint _ := FinDist.pure (List.replicate n ())
  weight := ⟨[((), 1)]⟩

/-- **The static model at a state lies in the Round domain** if `M` does: its labels are those
of `M`, coverage (G1) is that of `M` at `s`, and every other law is about states that are not
terminal, of which it has none.

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`, `K`: as in `t8bAt` (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the weights
* `M`: the model (implicit)
* `hM`: `M` satisfies the laws of the Round domain
* `s`: the state

The result is `(t8bAt M s).WF`. -/
theorem t8bAt_wf {n : ℕ} {St Ar Ah Γ K : Type} [Semiring K] [PartialOrder K]
    {M : RoundModel n St Ar Ah Γ K} (hM : M.WF) (s : St) : (t8bAt M s).WF where
  form := ⟨fun _ hs => by simp [t8bAt] at hs, fun _ hs => by simp [t8bAt] at hs,
    fun _ hs => by simp [t8bAt] at hs, fun _ hs => by simp [t8bAt] at hs⟩
  goals_nodup := hM.goals_nodup
  cond_joint := fun _ _ _ _ hs => by simp [t8bAt] at hs
  joint_joint := fun _ hs => by simp [t8bAt] at hs
  coverage := fun h _ => hM.coverage h s

/-- The static model at a state has the time horizon 0.

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`, `K`: as in `t8bAt` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `s`: the state

The result is that `fun _ => 0` is a horizon of `t8bAt M s`. -/
theorem t8bAt_hasHorizon {n : ℕ} {St Ar Ah Γ K : Type} [Semiring K]
    (M : RoundModel n St Ar Ah Γ K) (s : St) : (t8bAt M s).HasHorizon fun _ => 0 :=
  ⟨fun _ => by simp [t8bAt], fun _ hs => by simp [t8bAt] at hs⟩

/-- **At a terminal state the capability is 1 in the goal and 0 outside it**, by (C3w) and
(C2a): from a terminal state the goal is reached with probability 1 or 0
(`RoundForm.reachProb_terminal`).

* `C`: the object of the capability (implicit)
* `𝒟`: the domain (implicit)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3w) for `C` on `𝒟`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `s`: the state (implicit)
* `hA`: `(M, π)` is an admissible pair of `𝒟`
* `hg`: `g` is a goal of `h`
* `hs`: `s` is terminal

The result is `C_h^g(s) = if s ∈ g then 1 else 0`. -/
theorem t8b_cap_terminal {C : RoundGACObject ℝ} {𝒟 : RoundDomain ℝ}
    (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3w C 𝒟) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} {h : Fin n} {g : Γ} {s : St}
    (hA : Adm 𝒟 M π) (hg : g ∈ M.goals h) (hs : M.terminal s = true) :
    C.val M π h g s = if M.target g s then 1 else 0 := by
  cases ht : M.target g s
  · refine (h2 M π h g s hA hg).2 ?_
    rw [RoundForm.reachProb_terminal _ _ _ _ hs, ht]
    simp
  · exact (h3 M π h g s hA hg).1 ht

/-- **At terminal states with the same list of goal memberships, `P` agrees**: the capability
profiles agree (`t8b_cap_terminal`), so by (I1a) the individual powers and by (P1a) the
aggregates, with the one human counted.

* `C`, `I`, `P`: the objects of the capability, individual power and present aggregate power
  (implicit)
* `𝒟`: the domain (implicit)
* `h2`, `h3`: (C2a) and (C3w) for `C` on `𝒟`
* `hI1`: (I1a) for `C`, `I` on `𝒟`
* `hP1`: (P1a) for `I`, `P` on `𝒟`
* `St`, `Ar`, `Ah`, `Γ`, `St'`, `Ar'`, `Ah'`, `Γ'`: the types of the two models (implicit)
* `M`, `M'`: the two models with one human (implicit)
* `π`, `π'`: their robot's policies (implicit)
* `s`, `s'`: a state of each (implicit)
* `hA`, `hA'`: the two pairs are admissible pairs of `𝒟`
* `hs`, `hs'`: `s` and `s'` are terminal
* `he`: the lists of the memberships of `s` and `s'` in the goals of the human `0` are equal

The result is `P_M(s) = P_{M'}(s')`. -/
theorem t8b_pp_eq {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ}
    {𝒟 : RoundDomain ℝ} (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3w C 𝒟) (hI1 : AxiomI1a C I 𝒟)
    (hP1 : AxiomP1a I P 𝒟) {St Ar Ah Γ St' Ar' Ah' Γ' : Type}
    {M : RoundModel 1 St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} {s : St}
    {M' : RoundModel 1 St' Ar' Ah' Γ' ℝ} {π' : St' → FinDist ℝ Ar'} {s' : St'}
    (hA : Adm 𝒟 M π) (hA' : Adm 𝒟 M' π') (hs : M.terminal s = true)
    (hs' : M'.terminal s' = true)
    (he : (M.goals 0).map (fun g => M.target g s) = (M'.goals 0).map (fun g => M'.target g s')) :
    P.val M π [0] s = P.val M' π' [0] s' := by
  have hc : ∀ {St Ar Ah Γ : Type} {M : RoundModel 1 St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
      {s : St}, Adm 𝒟 M π → M.terminal s = true →
      capProfile C M π 0 s = (((M.goals 0).map fun g => M.target g s).map
        fun b => if b then (1 : ℝ) else 0 : List ℝ) := by
    intro St Ar Ah Γ M π s hA hs
    unfold capProfile
    rw [List.map_map]
    exact congrArg _ (List.map_congr_left fun g hg => t8b_cap_terminal h2 h3 hA hg hs)
  have hI : I.val M π 0 s = I.val M' π' 0 s' :=
    hI1 _ _ _ ⟨1, St, Ar, Ah, Γ, M, π, 0, s, hA, rfl, rfl⟩
      ⟨1, St', Ar', Ah', Γ', M', π', 0, s', hA', by rw [hc hA hs, hc hA' hs', he], rfl⟩
  exact hP1 _ _ _ ⟨1, St, Ar, Ah, Γ, M, π, [0], s, hA, List.nodup_singleton _,
    List.cons_ne_nil _ _, rfl, rfl⟩ ⟨1, St', Ar', Ah', Γ', M', π', [0], s', hA',
    List.nodup_singleton _, List.cons_ne_nil _ _, by simp [ipProfile, hI], rfl⟩

/-- **(C2a), (C3w), (I1a), (P1a) and (P8a) make `P` add at every pair of terminal states**
(the step of the repair (a) of Section 4.3): at terminal `s₁`, `s₂` the product has the
memberships of `t8bAt M₁ s₁ × t8bAt M₂ s₂` at `((), ())`, and each `Mᵢ` those of `t8bAt Mᵢ sᵢ`;
the static models share the horizon 0, so (P8a) applies to them, and `t8b_pp_eq` carries it
over.

* `C`, `I`, `P`: the objects of the capability, individual power and present aggregate power
  (implicit)
* `h2`, `h3`: (C2a) and (C3w) for `C` on the Round domain over ℝ
* `hI1`: (I1a) for `C`, `I`
* `hP1`: (P1a) for `I`, `P`
* `hP8`: (P8a) for `P`

The result is `PPAddsTerminal P (roundDomain ℝ)`. -/
theorem t8b_ppAddsTerminal {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ}
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3w C (roundDomain ℝ))
    (hI1 : AxiomI1a C I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hP8 : AxiomP8a P (roundDomain ℝ)) : PPAddsTerminal P (roundDomain ℝ) := by
  intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD ht₁ ht₂
  have hS₁ : Adm (roundDomain ℝ) (t8bAt M₁ s₁) unitPolicy :=
    ⟨t8bAt_wf hA₁.1 s₁, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hS₂ : Adm (roundDomain ℝ) (t8bAt M₂ s₂) unitPolicy :=
    ⟨t8bAt_wf hA₂.1 s₂, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hS : Adm (roundDomain ℝ) ((t8bAt M₁ s₁).prod (t8bAt M₂ s₂))
      (RoundModel.prodPolicy unitPolicy unitPolicy) :=
    ⟨RoundModel.prod_wf _ _ hS₁.1 hS₂.1, RoundModel.prodPolicy_isPolicy hS₁.2 hS₂.2⟩
  have hA : Adm (roundDomain ℝ) (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) :=
    ⟨hD, RoundModel.prodPolicy_isPolicy hA₁.2 hA₂.2⟩
  have ht : (M₁.prod M₂).terminal (s₁, s₂) = true := by simp [RoundModel.prod, ht₁]
  rw [t8b_pp_eq h2 h3 hI1 hP1 hA hS ht rfl rfl,
    hP8 _ _ _ _ () () hS₁ hS₂ hS.1 ⟨_, _, t8bAt_hasHorizon _ _, t8bAt_hasHorizon _ _, rfl⟩,
    t8b_pp_eq h2 h3 hI1 hP1 hS₁ hA₁ rfl ht₁ rfl, t8b_pp_eq h2 h3 hI1 hP1 hS₂ hA₂ rfl ht₂ rfl]

/-- **The repaired claim (a) of Section 4.3** (ruling 110; proved): with (C2a), (C3w), (I1a)
and (P1a) added to the hypotheses of `FindingT8bForms`, every form of Proposition 5 satisfies
(T8b).  At a terminal state the capability profile is that of a static model, where (P8a)
applies (`t8b_ppAddsTerminal`); then `FindingT8bFormsPAdd`.

* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed
  hypotheses after it are (C2a), (C3w), (I1a), (P1a), (P8a) and one of the three forms of
  Proposition 5 for `T` against `P`, on the Round domain over ℝ

The result is (T8b) for `T`. -/
theorem FindingT8bFormsCIP :
    ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
      AxiomC2a C (roundDomain ℝ) → AxiomC3w C (roundDomain ℝ) → AxiomI1a C I (roundDomain ℝ) →
      AxiomP1a I P (roundDomain ℝ) → AxiomP8a P (roundDomain ℝ) →
      (TPFirstForm P T (roundDomain ℝ) ∨ TPSecondForm P T (roundDomain ℝ) ∨
        TPThirdForm P T (roundDomain ℝ)) → AxiomT8b T (roundDomain ℝ) :=
  fun _ _ P T h2 h3 hI1 hP1 hP8 hF =>
    FindingT8bFormsPAdd P T (t8b_ppAddsTerminal h2 h3 hI1 hP1 hP8) hF

/-! ### The readings with a common horizon (ruling 110): verdicts -/

/-- **(T8b) implies (T8b-h)**: (T8b-h) adds the hypothesis `SameHorizon`.

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `T`: the object of trajectory-specific power (implicit)
* `𝒟`: the domain (implicit)
* `h`: (T8b) for `T` on `𝒟`

The result is (T8b-h) for `T` on `𝒟`. -/
theorem axiomT8bh_of_axiomT8b {K : Type} [Field K] [LinearOrder K] {T : RoundTPObject K}
    {𝒟 : RoundDomain K} (h : AxiomT8b T 𝒟) : AxiomT8bh T 𝒟 :=
  fun M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD _ ht₁ ht₂ => h M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD ht₁ ht₂

/-- **(L5b) implies (L5b-h)**: (L5b-h) adds the hypothesis `SameHorizon`.

* `K`: the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `L`: the object of long-term power (implicit)
* `𝒟`: the domain (implicit)
* `h`: (L5b) for `L` on `𝒟`

The result is (L5b-h) for `L` on `𝒟`. -/
theorem axiomL5bh_of_axiomL5b {K : Type} [Field K] [LinearOrder K] {L : RoundLPObject K}
    {𝒟 : RoundDomain K} (h : AxiomL5b L 𝒟) : AxiomL5bh L 𝒟 :=
  fun M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD _ ht₁ ht₂ => h M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD ht₁ ht₂

/-- **With (P8a), every form of Proposition 5 meets (T8b-h)** (ruling 110; proved): at a pair of
terminal states with a common horizon (P8a) makes `P` add, and on a trajectory of one state each
form is `c P` (`t8b_forms_single`).  So (T8b-h) separates none of the three forms; the
counter-model of `not_findingT8bForms` meets (T8b-h) and fails (T8b).

* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed
  hypotheses after it are (P8a) and one of the three forms of Proposition 5 for `T` against `P`,
  on the Round domain over ℝ

The result is (T8b-h) for `T`. -/
theorem FindingT8bhForms :
    ∀ (P : RoundPPObject ℝ) (T : RoundTPObject ℝ), AxiomP8a P (roundDomain ℝ) →
      (TPFirstForm P T (roundDomain ℝ) ∨ TPSecondForm P T (roundDomain ℝ) ∨
        TPThirdForm P T (roundDomain ℝ)) → AxiomT8bh T (roundDomain ℝ) := by
  intro P T hP8 hF
  obtain ⟨c, hc⟩ := t8b_forms_single hF
  intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD hH ht₁ ht₂
  have hA : Adm (roundDomain ℝ) (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) :=
    ⟨hD, RoundModel.prodPolicy_isPolicy hA₁.2 hA₂.2⟩
  have ht : (M₁.prod M₂).terminal (s₁, s₂) = true := by simp [RoundModel.prod, ht₁]
  rw [hc _ _ (t8b_tpAt_terminal _ _ _ hA ht), hc _ _ (t8b_tpAt_terminal _ _ _ hA₁ ht₁),
    hc _ _ (t8b_tpAt_terminal _ _ _ hA₂ ht₂), hP8 M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD hH]
  ring

/-- **At a point mass each form of Proposition 6 is a multiple of the value**: `λ τ`, `−λρ τ`
and `λρ τ` for the first, second and third form (`ld 2^(−ρτ) = −ρτ`).

* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `𝒟`: the domain (implicit)
* `hF`: `L` has one of the three forms of Proposition 6 against `T` on `𝒟`

The result is a constant `c` with `v = c τ` wherever the point mass `δ_τ` is realised with the
value `v` (`LPAt`). -/
theorem t8b_lforms_single {T : RoundTPObject ℝ} {L : RoundLPObject ℝ} {𝒟 : RoundDomain ℝ}
    (hF : LPFirstForm T L 𝒟 ∨ LPSecondForm T L 𝒟 ∨ LPThirdForm T L 𝒟) :
    ∃ c : ℝ, ∀ τ v, LPAt T L 𝒟 (Finsupp.single τ 1) v → v = c * τ := by
  have h2 : ∀ y : ℝ, Real.logb 2 ((2 : ℝ) ^ y) = y := fun y =>
    Real.logb_rpow (by norm_num) (by norm_num)
  rcases hF with ⟨lam, -, h⟩ | ⟨lam, ρ, -, -, h⟩ | ⟨lam, ρ, -, -, h⟩
  · exact ⟨lam, fun τ v hv => by
      rw [h _ _ hv]; beta_reduce; rw [Finsupp.sum_single_index (by simp)]; ring⟩
  · exact ⟨-(lam * ρ), fun τ v hv => by
      rw [h _ _ hv]; beta_reduce
      rw [Finsupp.sum_single_index (by simp), one_mul, h2]; ring⟩
  · exact ⟨lam * ρ, fun τ v hv => by
      rw [h _ _ hv]; beta_reduce
      rw [Finsupp.sum_single_index (by simp), one_mul, h2]; ring⟩

/-- **At a terminal state the law of `T` is the point mass at `T(s, [])`**: the law of the
trajectories is the point mass at `[]` (`RoundModel.trajRestLaw_terminal`).

* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `𝒟`: the domain (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
  (implicit)
* `M`: the model with one human
* `π`: the robot's policy
* `s`: the state
* `hA`: `(M, π)` is an admissible pair of `𝒟`
* `ht`: `s` is terminal

The result is `LPAt T L 𝒟 δ_{T(s, [])} (L(s))`, with the human `0` counted. -/
theorem t8b_lpAt_terminal {T : RoundTPObject ℝ} {L : RoundLPObject ℝ} {𝒟 : RoundDomain ℝ}
    {St Ar Ah Γ : Type} (M : RoundModel 1 St Ar Ah Γ ℝ) (π : St → FinDist ℝ Ar) (s : St)
    (hA : Adm 𝒟 M π) (ht : M.terminal s = true) :
    LPAt T L 𝒟 (Finsupp.single (T.val M π [0] s []) 1) (L.val M π [0] s) := by
  refine ⟨1, St, Ar, Ah, Γ, M, π, [0], s, hA, List.nodup_singleton _, List.cons_ne_nil _ _,
    ?_, rfl⟩
  rw [valueLaw, RoundModel.trajRestLaw_terminal ht]
  simp [FinDist.map, FinDist.pure, FinDist.toFinsupp, FinDist.expect]

/-- **With (T8b-h), every form of Proposition 6 meets (L5b-h)** (ruling 110; proved): at a
terminal state the law of `T` is a point mass (`t8b_lpAt_terminal`), at which each form is
`c T` (`t8b_lforms_single`), and (T8b-h) makes `T` add.  So (L5b-h) separates none of the three
forms.

* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain; the unnamed hypotheses after
  it are (T8b-h) for `T` and one of the three forms of Proposition 6 for `L` against `T`, on the
  Round domain over ℝ

The result is (L5b-h) for `L`. -/
theorem FindingL5bhForms :
    ∀ (T : RoundTPObject ℝ) (L : RoundLPObject ℝ), AxiomT8bh T (roundDomain ℝ) →
      (LPFirstForm T L (roundDomain ℝ) ∨ LPSecondForm T L (roundDomain ℝ) ∨
        LPThirdForm T L (roundDomain ℝ)) → AxiomL5bh L (roundDomain ℝ) := by
  intro T L hT hF
  obtain ⟨c, hc⟩ := t8b_lforms_single hF
  intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD hH ht₁ ht₂
  have hA : Adm (roundDomain ℝ) (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) :=
    ⟨hD, RoundModel.prodPolicy_isPolicy hA₁.2 hA₂.2⟩
  have ht : (M₁.prod M₂).terminal (s₁, s₂) = true := by simp [RoundModel.prod, ht₁]
  rw [hc _ _ (t8b_lpAt_terminal _ _ _ hA ht), hc _ _ (t8b_lpAt_terminal _ _ _ hA₁ ht₁),
    hc _ _ (t8b_lpAt_terminal _ _ _ hA₂ ht₂), hT M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD hH ht₁ ht₂]
  ring

/-- **With (T8b), every form of Proposition 6 meets (L5b)** (proved; the companion of
`FindingL5bhForms` without the horizons): as there, with (T8b) for (T8b-h).

* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain; the unnamed hypotheses after
  it are (T8b) for `T` and one of the three forms of Proposition 6 for `L` against `T`, on the
  Round domain over ℝ

The result is (L5b) for `L`. -/
theorem FindingL5bForms :
    ∀ (T : RoundTPObject ℝ) (L : RoundLPObject ℝ), AxiomT8b T (roundDomain ℝ) →
      (LPFirstForm T L (roundDomain ℝ) ∨ LPSecondForm T L (roundDomain ℝ) ∨
        LPThirdForm T L (roundDomain ℝ)) → AxiomL5b L (roundDomain ℝ) := by
  intro T L hT hF
  obtain ⟨c, hc⟩ := t8b_lforms_single hF
  intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD ht₁ ht₂
  have hA : Adm (roundDomain ℝ) (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) :=
    ⟨hD, RoundModel.prodPolicy_isPolicy hA₁.2 hA₂.2⟩
  have ht : (M₁.prod M₂).terminal (s₁, s₂) = true := by simp [RoundModel.prod, ht₁]
  rw [hc _ _ (t8b_lpAt_terminal _ _ _ hA ht), hc _ _ (t8b_lpAt_terminal _ _ _ hA₁ ht₁),
    hc _ _ (t8b_lpAt_terminal _ _ _ hA₂ ht₂), hT M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD ht₁ ht₂]
  ring

end SafeAgents

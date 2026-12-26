import Trial.Mind.InferenceRule

/-!
# Trial: A Bayesian player with a model of its own behaviour: recursive and linear value agree

Finding 3 of `notes/active-inference.md`: the expected free energy of an action needs the action as
an input of the update, or a self-model with full support.  The first alternative is
`Trial/Mind/InferenceBayes.lean`; this file is the second.  The rule is `bayes` itself, with `r`'s
part of the state policy as its self-model, a law of actions for each event type and information
state.  The self-model need not be right: it only has to give a weight other than 0 to every action
that the procedure plays, since the weights of the own actions shown cancel in the posterior.

* `map_fst_bayesStep_of_eq`: the forward step on the form with a mind under a policy that agrees
  with σ at the memory is the forward step of the form.
* `bayes_isBeliefAt_of_self`: under such a self-model every memory is the belief given the memory.
* `sophFixed_eq_linear_bayes_self`, `sophV_eq_linear_bayes_self`: the sophisticated value of a
  fixed procedure, and of a decision rule, is the linear value of its play.
* `TwoDoors.sophV_bayes_soft_eq_linear`: the soft rule with the uniform self-model, 676/289 on both
  sides.  `TwoDoors.fixed_bayes_uncovered`: without the condition the equation fails (2 against 1):
  the self-model "look, open door 0" gives resting the weight 0, the belief after resting is the
  zero list, and the recursion counts nothing more.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω : Type}

/-- the forward step on the form with a mind, under a state policy that agrees with σ at the
memory, is the forward step of the form.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: sums and products of weights
* `[DecidableEq Ω]`: the test of the reading
* `Mem`: the memories
* `G`: the form
* `σ`: the state policy of the form
* `see`: the sensor
* `upd`: the update of the memory
* `τ`: the state policy of the form with a mind
* `μ`: the memory
* `hτ`: τ is σ at the memory `μ`
* `b`: the belief
* `ω`: the reading

The result is the equation of the image, under the first component, of the step at `b` paired with
`μ`, and of `(bayesStep G σ see b ω).toFinsupp`. -/
theorem map_fst_bayesStep_of_eq [Semiring K] [DecidableEq Ω] {Mem : Type}
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) (upd : Mem → Ω → Mem)
    (τ : StatePolicy S (X × Mem) K) (μ : Mem) (hτ : ∀ e y, τ e (y, μ) = σ e y) (b : FinDist K X)
    (ω : Ω) :
    Meas.map Prod.fst (bayesStep (withMind G see upd) τ (see.comap Prod.fst)
        (b.map fun x => (x, μ)) ω).toFinsupp = (bayesStep G σ see b ω).toFinsupp := by
  rw [← FinDist.toFinsupp_map, FinDist.toFinsupp, FinDist.expect_map, expect_bayesStep,
    FinDist.toFinsupp, expect_bayesStep]
  simp only [withMind, EventGameForm.augment, FinDist.expect_map, Sensor.comap, hτ]
  rfl

/-- **with `bayes` and a self-model that covers the play, every memory is the belief given the
memory**, from the point mass at the start, if the sensor shows `r` its own play.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `[DecidableEq (FinDist K X)]`: the fibres of the memory
* `G`: the model
* `σ`: the state policy, with the self-model as `r`'s part
* `see`: the sensor
* `r`: the agent
* `dec`: the decoding of a reading
* `self`: the self-model, a law of actions for each event type and information state
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `hsee`: the sensor shows `r` its own play, decoded by `dec`
* `hself`: `r`'s part of σ is the self-model
* `hplay`: at `r`'s event types the self-model gives a weight other than 0 to every action to
  which the procedure gives one
* `x₀`: the start state

The result is `IsBeliefAt` on the form with a mind of the rule `bayes`, under the procedure, from
`(x₀, FinDist.pure x₀)`, with the memory as its own meaning. -/
theorem bayes_isBeliefAt_of_self [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] [DecidableEq (FinDist K X)] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (r : S.M) (dec : Ω → Option (S.Label × S.A))
    (self : S.E → S.B → FinDist K S.A) (pol : FinDist K X → S.E → S.B → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (hsee : SeesOwnPlay G r see dec)
    (hself : ∀ e, S.owner e = r → ∀ y, σ e y = self e (G.info r y))
    (hplay : ∀ μ e β a, S.owner e = r → (pol μ e β).weight a ≠ 0 → (self e β).weight a ≠ 0)
    (x₀ : X) :
    IsBeliefAt (withMind G see (bayes G σ see)) (mindPolicy G r pol σ)
      (x₀, FinDist.pure x₀) Prod.snd Prod.fst id := by
  -- at the event types of the others the self-model may be anything: count the menu there
  let self' : S.E → S.B → FinDist K S.A := fun e β =>
    if S.owner e = r then self e β else ⟨(S.menu e β).map fun a => (a, 1)⟩
  have hself' : ∀ e, S.owner e = r → ∀ y, σ e y = self' e (G.info r y) := fun e he y => by
    simp only [self', he, ↓reduceIte, hself e he y]
  have hplay' : ∀ μ e β a, (pol μ e β).weight a ≠ 0 → (self' e β).weight a ≠ 0 := by
    intro μ e β a ha
    by_cases he : S.owner e = r
    · simp only [self', he, ↓reduceIte]
      exact hplay μ e β a he ha
    · simp only [self', he, ↓reduceIte]
      have hc : (pol μ e β).Charges a := by
        by_contra hc
        exact ha (FinDist.weight_eq_zero_of_not_charges _ a hc)
      classical
      refine (FinDist.mem_support_iff_weight _ (fun p hp => ?_) a).1
        ((FinDist.mem_support_iff _ a).2
          ⟨1, List.mem_map.2 ⟨a, (hpol μ).onMenu e β a hc, rfl⟩, one_ne_zero⟩)
      obtain ⟨a', -, rfl⟩ := List.mem_map.1 hp
      exact zero_le_one
  have hτ := mindPolicy_isPolicyAtDraws G see (bayes G σ see) r pol σ hpol hσ
  refine isBeliefAt_of_step G see _ _ hG hτ id (fun μ hμ ω => ?_) x₀ _ ?_
  · -- `c`, `c'`: the weights of the action shown under the procedure and under the self-model
    let c : K := ownWeight pol (bayes G σ see) dec μ [ω]
    let c' : K := ownWeight (fun _ : Unit => self') (fun _ _ => ()) dec () [ω]
    let F : Meas K X := (bayesStepFree G σ r see dec μ ω).toFinsupp
    have hJ : Meas.map Prod.fst (bayesStep (withMind G see (bayes G σ see))
        (mindPolicy G r pol σ) (see.comap Prod.fst) ((id μ).map fun x => (x, μ)) ω).toFinsupp
          = c • F :=
      map_fst_bayesStep_withMind G σ see r dec hsee _ pol μ μ ω
    have hn : Meas.NonNeg (c • F) := by
      rw [← hJ, Meas.map_eq_bind]
      refine Meas.NonNeg.bind (bayesStep_toFinsupp_nonNeg _ _ _
        (moveLaw_nonNeg _ _ (withMind_wf G see _ hG) hτ) _ ?_ ω) fun z _ =>
          (Meas.isProb_pure z.1).1
      rw [FinDist.toFinsupp_map, Meas.map_eq_bind]
      exact Meas.NonNeg.bind hμ.1 fun x _ => (Meas.isProb_pure (x, μ)).1
    have hB : (bayesStep G σ see μ ω).toFinsupp = c' • F := by
      have h1 := map_fst_bayesStep_withMind G σ see r dec hsee (fun _ _ => ())
        (fun _ : Unit => self') () μ ω
      rw [map_fst_bayesStep_of_eq G σ see _ _ () (fun e y => ?_) μ ω] at h1
      · exact h1
      · unfold mindPolicy
        split_ifs with h
        · exact (hself' e h y).symm
        · rfl
    rw [hJ]
    show IsPosteriorOf (normalise (bayesStep G σ see μ ω)).toFinsupp (c • F)
    by_cases h0 : c = 0
    · intro x
      rw [h0, zero_smul]
      simp [Meas.mass]
    · have h1 : c' ≠ 0 := by
        revert h0
        rcases hd : dec ω with _ | ⟨l, a⟩
        · simp [c, c', ownWeight, hd]
        · simpa [c, c', ownWeight, hd] using hplay' μ l.1 l.2 a
      have h2 : c • F = (c * c'⁻¹) • (bayesStep G σ see μ ω).toFinsupp := by
        rw [hB, smul_smul, mul_assoc, inv_mul_cancel₀ h1, mul_one]
      rw [h2] at hn ⊢
      exact normalise_isPosteriorOf_smul _ _ hn
  · intro x
    rw [id, FinDist.toFinsupp_pure, Meas.mass_pure, mul_one]

/-- **with `bayes` and a self-model that covers the play, the sophisticated value of a fixed
procedure is its linear value**, from the point mass at the start, if the sensor shows `r` its own
play.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy, with the self-model as `r`'s part
* `see`: the sensor
* `r`: the agent
* `dec`: the decoding of a reading
* `cost`: the cost
* `self`: the self-model, a law of actions for each event type and information state
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `hsee`: the sensor shows `r` its own play, decoded by `dec`
* `hself`: `r`'s part of σ is the self-model
* `hplay`: at `r`'s event types the self-model gives a weight other than 0 to every action to
  which the procedure gives one
* `x₀`: the start state
* `n`: the horizon
* `hn`: the rank of `x₀` is at most `n`

The result is the equation of the two values with the rule `bayes`. -/
theorem sophFixed_eq_linear_bayes_self [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [WaitWF D] [DecidableEq Ω] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) (r : S.M)
    (dec : Ω → Option (S.Label × S.A)) (cost : FinDist K X → S.E → S.B → S.A → V)
    (self : S.E → S.B → FinDist K S.A) (pol : FinDist K X → S.E → S.B → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (hsee : SeesOwnPlay G r see dec)
    (hself : ∀ e, S.owner e = r → ∀ y, σ e y = self e (G.info r y))
    (hplay : ∀ μ e β a, S.owner e = r → (pol μ e β).weight a ≠ 0 → (self e β).weight a ≠ 0)
    (x₀ : X) (n : ℕ) (hn : G.rank x₀ ≤ n) :
    fixedValue G σ see bayes r cost pol (x₀, FinDist.pure x₀)
      = sophFixed G σ see bayes r cost pol n (FinDist.pure x₀) := by
  classical
  exact sophFixed_eq_linear_of_rank_le G σ see bayes r cost pol hG hσ hpol
    (fun b ω x' h => bayes_believesSuccessors G σ see b ω x' hG hσ h) x₀ _
    (bayes_isBeliefAt_of_self G σ see r dec self pol hG hσ hpol hsee hself hplay x₀) n
    fun x hx => by rw [FinDist.Charges.of_pure hx]; exact hn

/-- **with `bayes` and a self-model of full support, the value of a decision rule is the linear
value of its own procedure**, from the point mass at the start, if the sensor shows `r` its own
play.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy, with the self-model as `r`'s part
* `see`: the sensor
* `r`: the agent
* `dec`: the decoding of a reading
* `cost`: the cost
* `self`: the self-model, a law of actions for each event type and information state
* `rule`: the decision rule
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hrule`: for every memory and action values at each label, the rule is a policy
* `hmenu`: the rule reads the action values on the menu only
* `hsee`: the sensor shows `r` its own play, decoded by `dec`
* `hself`: `r`'s part of σ is the self-model
* `hfull`: at `r`'s event types the self-model gives a weight other than 0 to every action of the
  menu
* `x₀`: the start state
* `n`: the horizon
* `N`: the horizon of the action values that the procedure reads
* `hn`: the rank of `x₀` is at most `n`
* `hN`: `n ≤ N + 1`

The result is the equation of the linear value of `sophPol … rule N` and of `sophV … rule n`, with
the rule `bayes`. -/
theorem sophV_eq_linear_bayes_self [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [WaitWF D] [DecidableEq Ω] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) (r : S.M)
    (dec : Ω → Option (S.Label × S.A)) (cost : FinDist K X → S.E → S.B → S.A → V)
    (self : S.E → S.B → FinDist K S.A)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hrule : ∀ b (q : S.E → S.B → S.A → V), Profile.IsPolicy fun e β => rule b e β (q e β))
    (hmenu : ReadsMenu rule) (hsee : SeesOwnPlay G r see dec)
    (hself : ∀ e, S.owner e = r → ∀ y, σ e y = self e (G.info r y))
    (hfull : ∀ e β, S.owner e = r → ∀ a ∈ S.menu e β, (self e β).weight a ≠ 0)
    (x₀ : X) (n N : ℕ) (hn : G.rank x₀ ≤ n) (hN : n ≤ N + 1) :
    fixedValue G σ see bayes r cost (sophPol G σ see bayes r cost rule N) (x₀, FinDist.pure x₀)
      = sophV G σ see bayes r cost rule n (FinDist.pure x₀) := by
  classical
  have hpol : ∀ b, Profile.IsPolicy (sophPol G σ see bayes r cost rule N b) := fun b => hrule b _
  refine sophV_eq_linear_general G σ see bayes r cost rule hG hσ hrule hmenu FinDist.Charges
    (fun _ _ h => FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 h))
    (fun b m x' _ h => bayes_believesSuccessors G σ see b _ x' hG hσ h) x₀ _ N
    (bayes_isBeliefAt_of_self G σ see r dec self _ hG hσ hpol hsee hself
      (fun μ e β a he ha => hfull e β he a ?_) x₀) n hN
    fun x hx => by rw [FinDist.Charges.of_pure hx]; exact hn
  by_contra hc
  exact ha (FinDist.weight_eq_zero_of_not_charges _ a fun h => hc ((hpol μ).onMenu e β a h))

/-! ### The two doors -/

namespace TwoDoors

/-- the uniform self-model as a law of actions for each event type (nature's part: its single
action).  It has no parameters; the result is a map from event types and information states to
laws. -/
def unifSelf : sig.E → sig.B → FinDist ℚ sig.A := fun e _ => unif e start

/-- the value that the soft rule computes at the start under `bayes` with the uniform self-model
is 676/289, by the kernel.  It has no parameters; the result is the equation. -/
theorem sophV_bayes_soft_start :
    sophV game unif see bayes .r cost soft 3 (FinDist.pure start) = 676 / 289 := by
  rw [cost_eq]
  decide +kernel

/-- **the two doors, plain `bayes` with the uniform self-model**: the value 676/289 that the soft
rule computes at the start is the mean total cost of its own play.  It has no parameters; the
result is the equation of the linear value of the rule's procedure and 676/289. -/
theorem sophV_bayes_soft_eq_linear :
    fixedValue game unif see bayes .r cost (sophPol game unif see bayes .r cost soft 2)
      (start, FinDist.pure start) = 676 / 289 :=
  (sophV_eq_linear_bayes_self game unif see .r Prod.fst cost unifSelf soft game_wf unif_isPolicy
    soft_isPolicy (softWith_readsMenu ex2) seesOwnPlay (fun e _ y => by cases e <;> rfl)
    (fun e β he a ha => by
      cases e
      · exact absurd he (by decide)
      · clear he; revert β a; decide +kernel
      · clear he; revert β a; decide +kernel) start 3 2 (by decide +kernel) le_rfl).trans
    sophV_bayes_soft_start

/-- the procedure "rest, open door 0" on memories.  It has no parameters; the result is a
procedure. -/
def restOpen0P : FinDist ℚ St → sig.E → sig.B → FinDist ℚ sig.A := fun _ e _ => match e with
  | .draw => FinDist.pure .go
  | .act1 => FinDist.pure .rest
  | .act2 => FinDist.pure .open0

/-- the procedure is a policy for every memory.

* `μ`: the memory

The result is `Profile.IsPolicy (restOpen0P μ)`. -/
theorem restOpen0P_isPolicy (μ : FinDist ℚ St) : Profile.IsPolicy (restOpen0P μ) :=
  (Profile.isPolicyB_iff (S := sig) (restOpen0P FinDist.zero)).1 (by decide +kernel)

/-- the self-model "look, open door 0" is a policy at the draws.  It has no parameters; the result
is `lookOpen0.IsPolicyAtDraws game`. -/
theorem lookOpen0_isPolicy : lookOpen0.IsPolicyAtDraws game := by
  refine ⟨fun e y a ha => ?_, fun _ p _ _ => ?_⟩
  · cases e <;> rw [FinDist.Charges.of_pure ha] <;> simp [EventGameForm.menuAt, sig]
  · rcases p with ⟨_ | _ | _, y⟩ <;> exact FinDist.isProb_pure _

/-- "look, open door 0" reads the label only: it is the law of the procedure `lookOpen0P`.

* `e`: the event type
* `y`: the pre-event state

The result is `lookOpen0 e y = lookOpen0P FinDist.zero e (game.info .r y)`. -/
theorem lookOpen0_eq (e : sig.E) (y : St) :
    lookOpen0 e y = lookOpen0P FinDist.zero e (game.info .r y) := by
  cases e <;> rfl

/-- **a self-model that excludes the action played breaks the equation**: under `bayes` with the
self-model "look, open door 0", the procedure "rest, open door 0" and the cost 1 of every own
move, the linear value is 2 and the sophisticated value at the horizon 3, the rank of the start,
is 1.  The hypotheses of `sophFixed_eq_linear_bayes_self` other than `hplay` hold (`game_wf`,
`lookOpen0_isPolicy`, `restOpen0P_isPolicy`, `seesOwnPlay`, `lookOpen0_eq`).  It has no parameters;
the result is the conjunction of the two equations. -/
theorem fixed_bayes_uncovered :
    fixedValue game lookOpen0 see bayes .r (fun _ _ _ _ => (1 : ℚ)) restOpen0P
        (start, FinDist.pure start) = 2
      ∧ sophFixed game lookOpen0 see bayes .r (fun _ _ _ _ => (1 : ℚ)) restOpen0P 3
        (FinDist.pure start) = 1 := by
  rw [fixedValue_eq_linList game lookOpen0 see bayes .r _ restOpen0P game_wf.rank_lt
    restOpen0P_isPolicy lookOpen0_isPolicy 4 _ (by decide +kernel)]
  decide +kernel

end TwoDoors

end Mind
end SafeAgents

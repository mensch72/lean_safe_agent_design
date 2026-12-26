import Trial.Mind.Satisfice
import Trial.Mind.InferenceRealInfo

/-!
# Trial: Active inference that stops at enough: a level that only randomised behaviour meets

One move of `r` with two actions, `false` and `true`; the reading is the action; both readings have
the preference weight 1/2.  With the real logarithm:

* a behaviour that plays one action for certain has the expected free energy `ln 2`; the one that
  plays both with probability 1/2 has 0;
* `TwoActs.only_randomised`: for every `G₀` with `0 ≤ G₀ < ln 2` some behaviour has exactly the
  value `G₀`, and **every behaviour with a value of at most `G₀` gives both actions a positive
  probability**.

`riskWith_half_neg`: without a fixed length of the episode a risk term may be negative.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

/-- **without the fixed length a risk term can be negative**: a step that is reached with
probability
1/2, with a reading of preference weight 1, has the risk `-(ln 2) / 2`.  So behaviours that end the
play before a step can have a lower expected free energy than any that reaches it (question C38).

It has no parameters. -/
theorem riskWith_half_neg :
    riskWith Real.log (fun _ : Unit => 1) (Finsupp.single () (1 / 2 : ℝ)) = -(Real.log 2 / 2) := by
  rw [riskWith_eq_sum _ _ _ Finset.univ (Finset.subset_univ _)]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
    Finsupp.single_eq_same, Real.log_one, sub_zero, one_div, Real.log_inv]
  ring

namespace TwoActs

/-- the signature: one player, one event type, one information state, the actions `false`, `true`.
It has no parameters. -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Bool
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [false, true]

/-- the form: from the start `none` one move of the player, landing at `some a` after the action
`a`, where the play ends.  It has no parameters. -/
noncomputable def game : EventGameForm sig (Option Bool) ℝ where
  info := fun _ _ => ()
  pre := fun
    | none => ⟨[(((), none), 1)]⟩
    | some _ => ⟨[]⟩
  land := fun _ _ a => FinDist.pure (some a)
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun
    | none => 1
    | some _ => 0

/-- the sensor: the reading is the action.  Its arguments are the event type, the pre-event state,
the action and the landing state of a move; the result is the action. -/
def see : Sensor sig (Option Bool) Bool := fun _ _ a _ => a

/-- the number of the player's moves before a state (the unnamed argument): 0 at the start, 1 at the
ends. -/
def step : Option Bool → ℕ
  | none => 0
  | some _ => 1

/-- the preference weights: 1/2 for each reading (the unnamed argument). -/
noncomputable def pref : Bool → ℝ := fun _ => 1 / 2

/-- the policy of the others, who do not move; it plays both actions with probability 1/2 (its
arguments are the event type and the pre-event state). -/
noncomputable def fair : StatePolicy sig (Option Bool) ℝ :=
  fun _ _ => ⟨[(false, 1 / 2), (true, 1 / 2)]⟩

/-- the only draw is that of the start.

* `h`: `(Mind.TwoActs.game.pre (WaitLaw ℝ) x).Charges p`
* `x`: the state
* `p`: the draw, with `h`: it is charged at `x`

The result is `x = none ∧ p = ((), none)`. -/
theorem charges_pre {x : Option Bool} {p : Unit × Option Bool} (h : (game.pre x).Charges p) :
    x = none ∧ p = ((), none) := by
  obtain ⟨w, hw, -⟩ := h
  cases x with
  | none => exact ⟨rfl, (Prod.mk.inj (List.mem_singleton.1 hw)).1⟩
  | some b => exact absurd hw (List.not_mem_nil)

/-- the form is well formed.  It has no parameters. -/
theorem game_wf : game.WF where
  pre_nonneg x p hp := by
    cases x with
    | none => rw [List.mem_singleton.1 hp]; exact zero_le_one
    | some b => exact absurd hp (List.not_mem_nil)
  pre_mass x := by
    cases x with
    | none => exact Or.inr (by simp [game, FinDist.mass])
    | some b => exact Or.inl rfl
  menu_ok _ _ _ := ⟨List.cons_ne_nil _ _, by simp [menuAt]⟩
  chance_forced _ _ _ h := by cases h
  land_prob _ _ _ _ _ := FinDist.isProb_pure _
  rank_lt m hm := by
    obtain ⟨h1, h2⟩ := charges_pre hm.1
    rw [h1, FinDist.Charges.of_pure hm.2.2]
    exact Nat.zero_lt_one
  hold_wf _ _ := ⟨FinDist.isProb_pure _, fun l hl p hp => by
    rw [FinDist.Charges.of_pure hl] at hp; exact absurd hp (List.not_mem_nil)⟩

/-- the state counts the player's moves.  It has no parameters. -/
theorem counts : CountsMoves game () step := by
  intro m hm
  obtain ⟨h1, h2⟩ := charges_pre hm.1
  rw [h1, FinDist.Charges.of_pure hm.2.2]
  rfl

/-- a state policy whose laws are probabilities is a policy at the draws.

* `h`: `∀ (e : Mind.TwoActs.sig.E) (y : Option Bool), (σ e y).IsProb`
* `σ`: the state policy, with `h`: its laws are probabilities

The result is `σ.IsPolicyAtDraws game`. -/
theorem isPolicy (σ : StatePolicy sig (Option Bool) ℝ) (h : ∀ e y, (σ e y).IsProb) :
    σ.IsPolicyAtDraws game :=
  ⟨fun _ _ a _ => by cases a <;> simp [menuAt], fun _ p _ _ => h p.1 p.2⟩

/-- the mixed policy is a probability everywhere.

* `e`: the event type
* `y`: the pre-event state

The result is `(fair e y).IsProb`. -/
theorem fair_isProb (e : Unit) (y : Option Bool) : (fair e y).IsProb := by
  refine ⟨fun p hp => ?_, by simp [fair, FinDist.mass]; norm_num⟩
  simp only [fair, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

/-- **the expected free energy of a behaviour is the risk of its first law of actions.**

* `hpol`: `∀ (h : List (Move Mind.TwoActs.sig (Option Bool))), (pol h).IsPolicyAtDraws
  Mind.TwoActs.game`
* `pol`: the behaviour with memory, with `hpol`: a policy at the draws after every history

The result is `histEFE … pol = riskWith Real.log pref (pol [] () none).toFinsupp`. -/
theorem histEFE_coin (pol : List (Move sig (Option Bool)) → StatePolicy sig (Option Bool) ℝ)
    (hpol : ∀ h, (pol h).IsPolicyAtDraws game) :
    histEFE game fair see () pref 2 none 1 pol
      = riskWith Real.log pref (pol [] () none).toFinsupp := by
  have hf := isPolicy fair fair_isProb
  have hσ' := histPolicy_isPolicyAtDraws (r := ()) hf none pol hpol
  have ho : ∀ a, (ownObs (histForm game none) (see.comap Prod.fst) () (none, []) a).toFinsupp
      = Meas.pure a := fun a => FinDist.toFinsupp_pure a
  have he : ∀ a : Bool, entWith Real.log (Meas.pure a : Meas ℝ Bool) = 0 := fun a => by
    simp [entWith, Meas.pure]
  have hv : histTotals game fair see () step 1 none pol
      = (fun _ => (pol [] () none).toFinsupp, 0) := by
    rw [← moveTotal_histForm, moveTotal_eq (histForm_wf game_wf none).rank_lt hσ'.onMenu]
    have h1 : ∀ a z, moveTotal (histForm game none) (histPolicy fair () pol)
        (efeCm (histForm game none) (see.comap Prod.fst) () Real.log (fun z => step z.1) 1)
          (some a, z) = 0 := fun a z =>
      moveTotal_ownCm_eq_zero (histForm_wf game_wf none).rank_lt hσ'.onMenu
        (histForm_counts counts none) _ 1 _ Nat.zero_lt_one fun j hj => by
          have hj' : 1 ≤ j := hj
          funext e y a
          exact Prod.ext (funext fun τ => ite_eq_right (by omega)) (ite_eq_right (by omega))
    have h2 : ∀ a, efeStep (histForm game none) (see.comap Prod.fst) Real.log 1 0 () (none, []) a
        = (fun _ => Meas.pure a, 0) := fun a => by
      refine Prod.ext (funext fun τ => ?_) ?_
      · simp only [efeStep, ho]
        exact ite_eq_left (by omega)
      · simp only [efeStep, ho, he, ite_self]
    calc _ = (1 : ℝ) • ((pol [] () none).expect fun a => (1 : ℝ) •
          (efeStep (histForm game none) (see.comap Prod.fst) Real.log 1 0 () (none, []) a
            + moveTotal (histForm game none) (histPolicy fair () pol) (efeCm (histForm game none)
              (see.comap Prod.fst) () Real.log (fun z => step z.1) 1)
                (some a, [⟨none, (), none, a, some a⟩])) + 0) + 0 := rfl
      _ = (pol [] () none).expect fun a => ((fun _ => Meas.pure a, 0) :
          (Fin 1 → Meas ℝ Bool) × ℝ) := by simp only [h1, h2, one_smul, add_zero]
      _ = _ := by
        refine Prod.ext (funext fun τ => ?_) ?_
        · exact FD.map_expect ((LinearMap.proj τ).comp (LinearMap.fst ℝ (Fin 1 → Meas ℝ Bool) ℝ))
            _ _
        · refine (FD.map_expect (LinearMap.snd ℝ (Fin 1 → Meas ℝ Bool) ℝ) _ _).trans ?_
          simp only [LinearMap.snd_apply, expect_const_smul, smul_zero]
  rw [histEFE_eq game_wf hf see pref counts 2 1 none rfl (by decide) pol hpol, hv, efeOf]
  simp only [Finset.univ_unique, Finset.sum_singleton, add_zero]

/-- the risk of a law of the two actions, written out.

* `q`: the law

The result is `riskWith Real.log pref q = q false (ln q false + ln 2) + q true (ln q true + ln 2)`.
-/ theorem risk_coin (q : Meas ℝ Bool) : riskWith Real.log pref q
    = q false * (Real.log (q false) + Real.log 2) + q true * (Real.log (q true) + Real.log 2) := by
  rw [riskWith_eq_sum _ _ _ Finset.univ (Finset.subset_univ _), Fintype.sum_bool, add_comm]
  simp only [pref, one_div, Real.log_inv, sub_neg_eq_add]

/-- **a threshold that only randomised behaviours meet**: for `0 ≤ G₀ < ln 2` some behaviour has
the expected free energy `G₀`, and every behaviour of value at most `G₀` plays both actions with
positive probability at the start.

* `h0`, `h1`: `0 ≤ G₀`; `G₀ < Real.log 2`
* `G₀`: the threshold, with `h0`, `h1`: it is at least 0 and below `ln 2`

The result is the conjunction of the two. -/
theorem only_randomised (G₀ : ℝ) (h0 : 0 ≤ G₀) (h1 : G₀ < Real.log 2) :
    (∃ pol : List (Move sig (Option Bool)) → StatePolicy sig (Option Bool) ℝ,
      (∀ h, (pol h).IsPolicyAtDraws game) ∧ histEFE game fair see () pref 2 none 1 pol = G₀) ∧
    ∀ pol : List (Move sig (Option Bool)) → StatePolicy sig (Option Bool) ℝ,
      (∀ h, (pol h).IsPolicyAtDraws game) → histEFE game fair see () pref 2 none 1 pol ≤ G₀ →
        ∀ a, 0 < (pol [] () none).toFinsupp a := by
  have hf := isPolicy fair fair_isProb
  have hsure : ∀ _ : List (Move sig (Option Bool)),
      StatePolicy.IsPolicyAtDraws (fun _ _ => FinDist.pure true) game :=
    fun _ => isPolicy _ fun _ _ => FinDist.isProb_pure _
  constructor
  · refine exists_histEFE_eq game_wf hf see pref counts 2 1 none rfl (by decide) G₀ (fun _ => fair)
      (fun _ _ _ => FinDist.pure true) (fun _ => hf) hsure ?_ ?_
    · rw [histEFE_coin _ fun _ => hf, risk_coin]
      have : ∀ a, (fair () none).toFinsupp a = 1 / 2 := fun a => by
        cases a <;> simp [fair, FinDist.toFinsupp, FinDist.expect]
      rw [this, this, one_div, Real.log_inv]
      simpa using h0
    · rw [histEFE_coin _ hsure, risk_coin, FinDist.toFinsupp_pure]
      simpa [Meas.pure] using h1.le
  · intro pol hpol hle a
    have hp := ((hpol []).prob none ((), none) ⟨1, List.mem_singleton.2 rfl, one_ne_zero⟩
      (List.cons_ne_nil _ _)).toFinsupp
    rw [histEFE_coin pol hpol, risk_coin] at hle
    have hm : (pol [] () none).toFinsupp true + (pol [] () none).toFinsupp false = 1 := by
      rw [← hp.2, Meas.mass, Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_bool]
    refine lt_of_le_of_ne (hp.1 a) fun h => ?_
    cases a
    · rw [← h, add_zero] at hm
      rw [← h, hm] at hle
      simp only [zero_mul, Real.log_one, zero_add, one_mul] at hle
      exact absurd h1 (not_lt.2 hle)
    · rw [← h, zero_add] at hm
      rw [← h, hm] at hle
      simp only [zero_mul, Real.log_one, zero_add, one_mul, add_zero] at hle
      exact absurd h1 (not_lt.2 hle)

end TwoActs

end Mind
end SafeAgents

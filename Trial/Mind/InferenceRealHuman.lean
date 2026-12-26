import Trial.Mind.InferenceRealInfo

/-!
# Trial: the expected free energy with the real logarithm, 3: a person with a goal (plan Section
5.11, test case 1, "Role"; task 9.1)

* **A believed behaviour for each goal.**  `efeGoalPolicy`: the sophisticated rule with the
  exponential law, one preference for each goal label, is a goal-conditioned policy model
  (`GoalPolicy`) at every memory; `efeGoalPolicy_isPolicy`, `efeGoalPolicy_pos`: it is a policy on
  the menus and gives every action of a menu a positive probability.
* **Preferences made of a goal.**  `goalPref g c w`: the readings in `g` have `c` times the weight
  of the others.  `efeCostAt_goalPref`: the cost is `− ln w − ln c · P(g) − I`.
* **When the ranking by the cost of one step is that of the probabilities of reaching `g`.**
  `efeCostAt_lt_iff`: exactly;
  `efeCostAt_lt_of_gap`: if `ln c · δ` exceeds a bound of the expected information, where `δ` is a
  lower bound of the differences; `infoWith_le_log_card`: `ln` of the number of readings is one.
* `LookGo.go_lt_look_iff`: an exact example in which the ranking is that of the probabilities
  exactly for `c > 2` and is reversed for `c < 2`.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X D Ω Γ : Type}

/-! ### The believed behaviour of a person with a goal -/

/-- **the soft rule gives every action of the menu a positive weight**, where the exponential is
positive.

* `hex`, `ha`: `∀ (t : ℝ), 0 < ex t`; `a ∈ S.menu e β`
* `S`, `X`: the signature and the states
* `ex`: the exponential, with `hex`: it is positive
* `b`: the memory
* `e`: the event type
* `β`: the information state
* `q`: the action values
* `a`: the action, with `ha`: it is on the menu

The result is `0 < (softWith ex b e β q).toFinsupp a`. -/
theorem softWith_pos (ex : ℝ → ℝ) (hex : ∀ t, 0 < ex t) (b : FinDist ℝ X) (e : S.E) (β : S.B)
    (q : S.A → ℝ) (a : S.A) (ha : a ∈ S.menu e β) : 0 < (softWith ex b e β q).toFinsupp a := by
  have hs : 0 < ((S.menu e β).map fun a' => ex (q a')).sum :=
    List.sum_pos _ (fun t ht => by obtain ⟨a', -, rfl⟩ := List.mem_map.1 ht; exact hex _)
      (List.ne_nil_of_mem (List.mem_map.2 ⟨a, ha, rfl⟩))
  have hnn : (softWith ex b e β q).NonNeg := fun p hp => by
    obtain ⟨a', -, rfl⟩ := List.mem_map.1 hp; exact (div_pos (hex _) hs).le
  have hc : (softWith ex b e β q).Charges a :=
    ⟨_, List.mem_map.2 ⟨a, ha, rfl⟩, (div_pos (hex _) hs).ne'⟩
  exact lt_of_le_of_ne (hnn.toFinsupp a)
    (Finsupp.mem_support_iff.1 ((FinDist.mem_support_toFinsupp_iff _ hnn a).2 hc)).symm

/-- **the believed behaviour of a person for each goal**: the law of the sophisticated rule with the
exponential `t ↦ exp (−β t)`, at the memory `b`, for the preference weights of the goal.  A
goal-conditioned policy model in the sense of the power metrics (one profile for each goal label);
with a memory that changes, `sophPolicy` is the state policy on the form with the mind.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the person's model
* `Ω`: the readings
* `Γ`: the goal labels
* `G`: the person's model
* `σ`: the model's full state policy
* `see`: the person's sensor
* `U`: the person's updating rule
* `r`: the person
* `pref`: the preference weights of each goal
* `β`: the precision
* `n`: the horizon
* `b`: the person's memory

The result is a `GoalPolicy`. -/
noncomputable def efeGoalPolicy (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ)
    (see : Sensor S X Ω) (U : UpdateRule S X ℝ D Ω) (r : S.M) (pref : Γ → Ω → ℝ) (β : ℝ) (n : ℕ)
    (b : FinDist ℝ X) : GoalPolicy S Γ ℝ :=
  fun g => sophPol G σ see U r (efeCostReal G see (pref g)) (efeSoftmax β) n b

/-- the believed behaviour is a policy on the menus, for every goal and memory.

* `S`, `X`, `D`, `Ω`, `Γ`, `G`, `σ`, `see`, `U`, `r`, `pref`, `β`, `n`, `b`: as in `efeGoalPolicy`
* `g`: the goal label

The result is `Profile.IsPolicy (efeGoalPolicy … b g)`. -/
theorem efeGoalPolicy_isPolicy (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ)
    (see : Sensor S X Ω) (U : UpdateRule S X ℝ D Ω) (r : S.M) (pref : Γ → Ω → ℝ) (β : ℝ) (n : ℕ)
    (b : FinDist ℝ X) (g : Γ) : Profile.IsPolicy (efeGoalPolicy G σ see U r pref β n b g) :=
  softWith_isPolicy _ (fun _ => Real.exp_pos _) b _

/-- the believed behaviour gives every action of a menu a positive probability.

* `ha`: `a ∈ S.menu e β'`
* `S`, `X`, `D`, `Ω`, `Γ`, `G`, `σ`, `see`, `U`, `r`, `pref`, `β`, `n`, `b`: as in `efeGoalPolicy`
* `g`: the goal label
* `e`: the event type
* `β'`: the information state
* `a`: the action, with `ha`: it is on the menu

The result is `0 < (efeGoalPolicy … b g e β').toFinsupp a`. -/
theorem efeGoalPolicy_pos (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ) (see : Sensor S X Ω)
    (U : UpdateRule S X ℝ D Ω) (r : S.M) (pref : Γ → Ω → ℝ) (β : ℝ) (n : ℕ) (b : FinDist ℝ X)
    (g : Γ) (e : S.E) (β' : S.B) (a : S.A) (ha : a ∈ S.menu e β') :
    0 < (efeGoalPolicy G σ see U r pref β n b g e β').toFinsupp a :=
  softWith_pos _ (fun _ => Real.exp_pos _) b e β' _ a ha

/-! ### Preferences made of a goal -/

/-- **the preference weights of a goal**: `c` times the weight of the other readings for the
readings in the goal.

* `Ω`: the readings
* `g`: the goal, a set of readings
* `c`: the factor
* `w`: the weight of the readings outside the goal

The result is a weight for each reading. -/
noncomputable def goalPref (g : Ω → Bool) (c w : ℝ) : Ω → ℝ := fun o => if g o then c * w else w

/-- the probability of a reading in the goal.

* `Ω`: the readings
* `g`: the goal, a set of readings
* `q`: the law of the reading

The result is `∑ q(o)` over the readings `o` in `g`. -/
noncomputable def goalProb (g : Ω → Bool) (q : Meas ℝ Ω) : ℝ :=
  Meas.expect q fun o => if g o then (1 : ℝ) else 0

/-- the predicted law of the reading of an action, at a belief on the pre-event states.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`: the readings
* `G`: the form
* `see`: the sensor
* `e`: the event type
* `d`: the belief
* `a`: the action

The result is a measure on the readings. -/
noncomputable def predAt (G : EventGameForm S X ℝ D) (see : Sensor S X Ω) (e : S.E)
    (d : FinDist ℝ X) (a : S.A) : Meas ℝ Ω := (d.bind fun y => ownObs G see e y a).toFinsupp

/-- **the cost of one step for the preference of a goal**: `− ln w − ln c · P(g) − I`, with `P(g)`
the probability of a reading in the goal and `I` the expected information.

* `hc`, `hw`, `hq`: `0 < c`; `0 < w`; `(Mind.predAt G see e d a).mass = 1`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`: the readings
* `G`: the form
* `see`: the sensor
* `g`: the goal
* `c`, `w`: the factor and the weight outside the goal, with `hc`, `hw`: both are positive
* `e`: the event type
* `d`: the belief on the pre-event states
* `a`: the action, with `hq`: the predicted reading has mass 1

The result is the equation of `efeCostAt` and that expression. -/
theorem efeCostAt_goalPref (G : EventGameForm S X ℝ D) (see : Sensor S X Ω) (g : Ω → Bool)
    {c w : ℝ} (hc : 0 < c) (hw : 0 < w) (e : S.E) (d : FinDist ℝ X) (a : S.A)
    (hq : Meas.mass (predAt G see e d a) = 1) :
    efeCostAt G see Real.log (goalPref g c w) e d a
      = -Real.log w - Real.log c * goalProb g (predAt G see e d a)
        - infoWith Real.log d fun y => ownObs G see e y a := by
  have h : ((predAt G see e d a).sum fun o x => x * Real.log (goalPref g c w o))
      = Real.log w + Real.log c * goalProb g (predAt G see e d a) := by
    have h1 : Real.log w = (predAt G see e d a).sum fun _ x => x * Real.log w := by
      rw [← Finsupp.sum_mul]
      exact (one_mul _).symm.trans (congrArg (· * Real.log w) hq.symm)
    rw [h1, goalProb, Meas.expect, Finsupp.mul_sum, Finsupp.sum, Finsupp.sum, Finsupp.sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    unfold goalPref
    split_ifs
    · rw [Real.log_mul hc.ne' hw.ne', smul_eq_mul]; ring
    · rw [smul_eq_mul]; ring
  rw [efeCostAt_eq_info]
  show -((predAt G see e d a).sum fun o x => x * Real.log (goalPref g c w o)) - _ = _
  rw [h]
  ring

/-- **when the preference of a goal ranks one action before another**: exactly if `ln c` times the
difference of the probabilities of reaching the goal exceeds the difference of the expected
information of the other action and this one.

* `hc`, `hw`, `hq`, `hq'`: `0 < c`; `0 < w`; `(Mind.predAt G see e d a).mass = 1`; `(Mind.predAt G
  see e d a').mass = 1`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`: the readings
* `G`: the form
* `see`: the sensor
* `g`: the goal
* `c`, `w`: the factor and the weight outside the goal, with `hc`, `hw`: both are positive
* `e`: the event type
* `d`: the belief on the pre-event states
* `a`, `a'`: the actions, with `hq`, `hq'`: their predicted readings have mass 1

The result is `cost a < cost a' ↔ I(a') - I(a) < ln c · (P_a(g) - P_a'(g))`. -/
theorem efeCostAt_lt_iff (G : EventGameForm S X ℝ D) (see : Sensor S X Ω) (g : Ω → Bool)
    {c w : ℝ} (hc : 0 < c) (hw : 0 < w) (e : S.E) (d : FinDist ℝ X) (a a' : S.A)
    (hq : Meas.mass (predAt G see e d a) = 1) (hq' : Meas.mass (predAt G see e d a') = 1) :
    efeCostAt G see Real.log (goalPref g c w) e d a
        < efeCostAt G see Real.log (goalPref g c w) e d a'
      ↔ (infoWith Real.log d fun y => ownObs G see e y a')
          - (infoWith Real.log d fun y => ownObs G see e y a)
        < Real.log c * (goalProb g (predAt G see e d a) - goalProb g (predAt G see e d a')) := by
  rw [efeCostAt_goalPref G see g hc hw e d a hq,
    efeCostAt_goalPref G see g hc hw e d a' hq', mul_sub]
  constructor <;> intro h <;> linarith

/-- the expected information is at most the logarithm of the number of readings.

* `Ω`: the readings (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hd`, `hκ`: `d.IsProb`; `∀ (y : X), d.Charges y → (κ y).IsProb`
* `X`: the states
* `Ω`, with `[Fintype Ω]`: the readings, finitely many
* `d`: the belief, with `hd`: it is a probability
* `κ`: the law of the reading given the state, with `hκ`: a probability at the charged states

The result is `infoWith Real.log d κ ≤ Real.log (Fintype.card Ω)`. -/
theorem infoWith_le_log_card [Fintype Ω] (d : FinDist ℝ X) (hd : d.IsProb) (κ : X → FinDist ℝ Ω)
    (hκ : ∀ y, d.Charges y → (κ y).IsProb) :
    infoWith Real.log d κ ≤ Real.log (Fintype.card Ω) := by
  refine (infoWith_le_ent d hd κ hκ).trans ?_
  have hq : Meas.IsProb (d.bind κ).toFinsupp :=
    (FinDist.IsProb.bind hd fun p hp hp0 => hκ p.1 ⟨p.2, hp, hp0⟩).toFinsupp
  have hne : (d.bind κ).toFinsupp.support.Nonempty := by
    by_contra h
    have h0 : Meas.mass (d.bind κ).toFinsupp = 0 := by
      rw [Meas.mass, Finsupp.sum, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty]
    rw [hq.2] at h0
    exact one_ne_zero h0
  have hN : (0 : ℝ) < Fintype.card Ω :=
    Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨hne.choose⟩)
  have h1 : ∑ _o ∈ (d.bind κ).toFinsupp.support, (Fintype.card Ω : ℝ)⁻¹ ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one hN]
    exact_mod_cast Finset.card_le_univ _
  have h2 := riskWith_nonneg (fun _ => (Fintype.card Ω : ℝ)⁻¹) _ hq (fun _ _ => inv_pos.2 hN) h1
  have h3 := riskWith_add_entWith Real.log (fun _ => (Fintype.card Ω : ℝ)⁻¹) (d.bind κ).toFinsupp
  have h4 : (Meas.expect (d.bind κ).toFinsupp fun _ => Real.log ((Fintype.card Ω : ℝ)⁻¹))
      = -Real.log (Fintype.card Ω) := by
    rw [expect_const, hq.2, one_mul, Real.log_inv]
  rw [h4] at h3
  linarith

/-- **with a large factor the ranking is that of the probabilities of reaching the goal**: if two
actions differ by at least `δ` in this probability and `ln c · δ` exceeds a bound `B` of the
expected
information, the action with the larger probability has the lower cost.  With finitely many readings
`B = ln (number of readings)` is a bound (`infoWith_le_log_card`).

* `hc`, `hw`, `hd`, `ha`: `1 ≤ c`; `0 < w`; `d.IsProb`; `∀ (y : X), d.Charges y → (Mind.ownObs G see
  e y a).IsProb`
* `ha'`: `∀ (y : X), d.Charges y → (Mind.ownObs G see e y a').IsProb`
* `hB`: `(Mind.infoWith Real.log d fun y ↦ Mind.ownObs G see e y a') ≤ B`
* `hδ`: `δ ≤ Mind.goalProb g (Mind.predAt G see e d a) - Mind.goalProb g (Mind.predAt G see e d a')`
* `S`, `X`, `D`: the signature, the states and the laws of waiting times of the form
* `Ω`: the readings
* `G`: the form
* `see`: the sensor
* `g`: the goal
* `c`, `w`: the factor and the weight outside the goal, with `hc`: `c ≥ 1`, and `hw`: `w > 0`
* `e`: the event type
* `d`: the belief on the pre-event states, with `hd`: it is a probability
* `a`, `a'`: the actions, with `ha`, `ha'`: the readings given a charged state are probabilities
* `B`: the bound, with `hB`: the expected information of `a'` is at most `B`
* `δ`: the difference, with `hδ`: `P_a(g) - P_a'(g) ≥ δ`
* `h`: `B < ln c · δ`

The result is `cost a < cost a'`. -/
theorem efeCostAt_lt_of_gap (G : EventGameForm S X ℝ D) (see : Sensor S X Ω) (g : Ω → Bool)
    {c w : ℝ} (hc : 1 ≤ c) (hw : 0 < w) (e : S.E) (d : FinDist ℝ X) (hd : d.IsProb) (a a' : S.A)
    (ha : ∀ y, d.Charges y → (ownObs G see e y a).IsProb)
    (ha' : ∀ y, d.Charges y → (ownObs G see e y a').IsProb) {B δ : ℝ}
    (hB : (infoWith Real.log d fun y => ownObs G see e y a') ≤ B)
    (hδ : δ ≤ goalProb g (predAt G see e d a) - goalProb g (predAt G see e d a'))
    (h : B < Real.log c * δ) :
    efeCostAt G see Real.log (goalPref g c w) e d a
      < efeCostAt G see Real.log (goalPref g c w) e d a' := by
  have hm : ∀ a, (∀ y, d.Charges y → (ownObs G see e y a).IsProb) →
      Meas.mass (predAt G see e d a) = 1 := fun a ha =>
    (FinDist.IsProb.bind hd fun p hp hp0 => ha p.1 ⟨p.2, hp, hp0⟩).toFinsupp.2
  refine (efeCostAt_lt_iff G see g (one_pos.trans_le hc) hw e d a a' (hm a ha) (hm a' ha')).2 ?_
  have h1 := infoWith_nonneg d hd _ ha
  have h2 := mul_le_mul_of_nonneg_left hδ (Real.log_nonneg hc)
  linarith

/-! ### An exact example: look or go -/

namespace LookGo

/-- the signature: one player, one event type, one information state; the action `true` looks at the
hidden state, `false` goes to the goal.  It has no parameters. -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Bool
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [true, false]

/-- the form: from the hidden state `some θ` one move of the player, after which the play ends at
`none`.  It has no parameters. -/
noncomputable def game : EventGameForm sig (Option Bool) ℝ where
  info := fun _ _ => ()
  pre := fun
    | some θ => ⟨[(((), some θ), 1)]⟩
    | none => ⟨[]⟩
  land := fun _ _ _ => FinDist.pure none
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun
    | some _ => 1
    | none => 0

/-- the sensor: looking shows the hidden state (`some θ`), going shows that the goal is reached
(`none`).  Its arguments are the event type, the pre-event state, the action and the landing. -/
def see : Sensor sig (Option Bool) (Option Bool) := fun _ y a _ => if a then y else none

/-- the goal: the reading (the unnamed argument) is `none`. -/
def goal : Option Bool → Bool := fun o => o.isNone

/-- the belief: each hidden state with probability 1/2.  It has no parameters. -/
noncomputable def half : FinDist ℝ (Option Bool) := ⟨[(some false, 1 / 2), (some true, 1 / 2)]⟩

/-- the mean of 0 is 0.

* `α`: the points
* `d`: the weighted list

The result is `d.expect (fun _ => 0) = 0`. -/
theorem expect_const_zero {α : Type} (d : FinDist ℝ α) : (d.expect fun _ => (0 : ℝ)) = 0 := by
  simp [FinDist.expect]

/-- the laws of the readings: the hidden state after looking, `none` after going.

* `y`: the pre-event state
* `a`: the action

The result is `(ownObs game see () y a).toFinsupp = Meas.pure (if a then y else none)`. -/
theorem ownObs_eq (y : Option Bool) (a : Bool) :
    (ownObs game see () y a).toFinsupp = Meas.pure (if a then y else none) :=
  FinDist.toFinsupp_pure _

/-- **looking or going**: going reaches the goal for certain and tells nothing, looking never
reaches
it and shows the hidden state (`ln 2` of information).  Going has the lower cost exactly if `c > 2`;
for `c < 2` the ranking of the two actions is the reverse of that of the probabilities of reaching
the goal.

* `hc`, `hw`: `0 < c`; `0 < w`
* `c`, `w`: the factor and the weight outside the goal, with `hc`, `hw`: both are positive

The result is the pair of the two equivalences. -/
theorem go_lt_look_iff {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    (efeCostAt game see Real.log (goalPref goal c w) () half false
        < efeCostAt game see Real.log (goalPref goal c w) () half true ↔ 2 < c) ∧
      (efeCostAt game see Real.log (goalPref goal c w) () half true
        < efeCostAt game see Real.log (goalPref goal c w) () half false ↔ c < 2) := by
  have hp : ∀ a, predAt game see () half a =
      (1 / 2 : ℝ) • Meas.pure (if a then some false else none)
      + (1 / 2 : ℝ) • Meas.pure (if a then some true else none) := fun a => by
    rw [predAt, FinDist.toFinsupp_bind, Meas.bind_eq_expect, FinDist.expect_toFinsupp]
    simp only [ownObs_eq, FinDist.expect, half, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
  have hgo : predAt game see () half false = Meas.pure none := by
    rw [hp]
    simp only [Bool.false_eq_true, ite_false, ← add_smul]
    norm_num
  have hent : ∀ o : Option Bool, entWith Real.log (Meas.pure o : Meas ℝ (Option Bool)) = 0 :=
    fun o => by simp [entWith, Meas.pure]
  have hI : ∀ a, (infoWith Real.log half fun y => ownObs game see () y a)
      = entWith Real.log (predAt game see () half a) := fun a => by
    simp only [infoWith, ownObs_eq, hent, expect_const_zero, sub_zero]
    rfl
  have hlook : entWith Real.log (predAt game see () half true) = Real.log 2 := by
    rw [hp, entWith, Finsupp.sum_fintype _ _ fun _ => zero_mul _]
    simp [Fintype.sum_option, Meas.pure, Finsupp.single_apply]
    ring
  have hm : ∀ a, Meas.mass (predAt game see () half a) = 1 := fun a => by
    rw [hp, Meas.mass, Finsupp.sum_fintype _ _ fun _ => rfl]
    cases a <;> simp [Fintype.sum_option, Meas.pure, Finsupp.single_apply] <;> norm_num
  have h1 : goalProb goal (predAt game see () half false) = 1 := by
    rw [hgo, goalProb, Meas.pure, Meas.expect, Finsupp.sum_single_index] <;> simp [goal]
  have h0 : goalProb goal (predAt game see () half true) = 0 := by
    rw [hp, goalProb, Meas.expect, Finsupp.sum_fintype _ _ fun o =>
      zero_smul ℝ (if goal o then (1 : ℝ) else 0)]
    simp [Meas.pure, Finsupp.single_apply, goal]
  rw [efeCostAt_lt_iff game see goal hc hw () half false true (hm _) (hm _),
    efeCostAt_lt_iff game see goal hc hw () half true false (hm _) (hm _), hI, hI, h1, h0, hlook,
    hgo, hent]
  simp only [sub_zero, mul_one, zero_sub, mul_neg, neg_lt_neg_iff]
  exact ⟨Real.log_lt_log_iff two_pos hc, Real.log_lt_log_iff hc two_pos⟩

end LookGo

end Mind
end SafeAgents

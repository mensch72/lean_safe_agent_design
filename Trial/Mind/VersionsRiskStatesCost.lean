import Trial.Mind.VersionsRiskStates

/-!
# The cost of an action if the agent has preferences about states

`Mind.efeCostAt` is the cost of an action if the agent has preferences about what it perceives: the
risk of the predicted perception plus the mean uncertainty of the perception.  `stateCostAt` is the
version for preferences about states: the first part is the risk of the predicted landing state, the
second part is the same.

* `stateCostAt_eq`: for a sensor that shows something of the landing state, the cost for preferences
  about states is the cost for the preferences about perceptions that they induce, plus the mean
  relative entropy of what the agent will believe about the landing state from what it would prefer
  to believe after the same perception.  So it is never smaller (`efeCostAt_le_stateCostAt`).
* `ThreePlaces.order_reversed`: an example in which the risk on states and the risk on perceptions
  rank two predicted laws in opposite orders.  It is about the risks only, not about the second part
  of the cost.
-/

namespace SafeAgents

namespace Mind

variable {S : GameSig} {X K D Ω : Type}

/-- **The cost of an action for preferences about states**: the risk of the predicted landing state
plus the mean uncertainty of the perception where the state before the move is known.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Ω`: the perceptions
* `[Ring K]`: the arithmetic of the scalars
* `G`: the event game form
* `see`: the sensor
* `lg`: the logarithm
* `pref`: the preferred weight of each state
* `e`: the kind of event
* `d`: the belief about the state before the move
* `a`: the action

The result is a scalar. -/
noncomputable def stateCostAt [Ring K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (lg : K → K) (pref : X → K) (e : S.E) (d : FinDist K X) (a : S.A) : K :=
  riskWith lg pref (d.bind fun y => G.land e y a).toFinsupp +
    d.expect fun y => entWith lg (ownObs G see e y a).toFinsupp

/-- The predicted law of the perception, if the sensor shows something of the landing state only.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Ω`: the perceptions
* `[CommSemiring K]`: the arithmetic of the scalars
* `G`: the event game form
* `see`: the sensor
* `look`: what the sensor shows of a landing state
* `e`: the kind of event
* `d`: the belief about the state before the move
* `a`: the action
* `hsee`: the hypothesis that the sensor shows `look x'` after a landing at `x'`

The result: the predicted law of the perception is the law of the landing state with the sensor
applied to it. -/
theorem ownObs_law_eq [CommSemiring K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (look : X → Ω) (e : S.E) (d : FinDist K X) (a : S.A)
    (hsee : ∀ y x', see e y a x' = look x') :
    (d.bind fun y => ownObs G see e y a).toFinsupp
      = Meas.bind (d.bind fun y => G.land e y a).toFinsupp fun x' => Meas.pure (look x') := by
  have h : ∀ y, ownObs G see e y a = (G.land e y a).map look := fun y => by
    unfold ownObs
    congr 1
    exact funext fun x' => hsee y x'
  rw [FinDist.toFinsupp_bind, FinDist.toFinsupp_bind, Meas.bind_assoc]
  congr 1
  funext y
  rw [h, FinDist.toFinsupp_map, Meas.map_eq_bind]

/-- **The two costs compared**: the cost for preferences about states is the cost for the induced
preferences about perceptions, plus the mean distance of the predicted from the preferred law of the
landing state, each given the perception.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `Ω`: the perceptions
* `G`: the event game form over the real numbers
* `see`: the sensor
* `look`: what the sensor shows of a landing state
* `p`: the preferred weights of the states
* `hp`: the hypothesis that they are not negative
* `e`: the kind of event
* `d`: the belief about the state before the move
* `a`: the action
* `hd`: the hypothesis that `d` has no negative weights
* `hl`: the hypothesis that the laws of the landing state have no negative weights
* `hsee`: the hypothesis that the sensor shows `look x'` after a landing at `x'`
* `hpq`: the hypothesis that each possible landing state has a positive weight

The result is the equation; a perception has the summed weight of the states that it may come from,
`Meas.map look p`. -/
theorem stateCostAt_eq (G : EventGameForm S X ℝ D) (see : Sensor S X Ω) (look : X → Ω)
    {p : Meas ℝ X} (hp : Meas.NonNeg p) (e : S.E) {d : FinDist ℝ X} (a : S.A) (hd : d.NonNeg)
    (hl : ∀ y, (G.land e y a).NonNeg) (hsee : ∀ y x', see e y a x' = look x')
    (hpq : ∀ x' ∈ (d.bind fun y => G.land e y a).toFinsupp.support, 0 < p x') :
    stateCostAt G see Real.log p e d a = efeCostAt G see Real.log (Meas.map look p) e d a +
      Meas.expect (d.bind fun y => ownObs G see e y a).toFinsupp fun o =>
        riskWith Real.log (givenObs p (fun x' => Meas.pure (look x')) o)
          (givenObs (d.bind fun y => G.land e y a).toFinsupp (fun x' => Meas.pure (look x'))
            o) := by
  have hq : Meas.NonNeg (d.bind fun y => G.land e y a).toFinsupp := by
    rw [FinDist.toFinsupp_bind]
    exact hd.toFinsupp.bind fun y _ => (hl y).toFinsupp
  unfold stateCostAt efeCostAt
  rw [riskStates_eq hp hq (fun x' => Meas.isProb_pure (look x')) hpq,
    ownObs_law_eq G see look e d a hsee, Meas.map_eq_bind]
  ring

/-- **Preferences about states never cost less** than the preferences about perceptions that they
induce.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `Ω`: the perceptions
* `G`: the event game form over the real numbers
* `see`: the sensor
* `look`: what the sensor shows of a landing state
* `p`: the preferred weights of the states
* `hp`: the hypothesis that they are not negative
* `e`: the kind of event
* `d`: the belief about the state before the move
* `a`: the action
* `hd`: the hypothesis that `d` has no negative weights
* `hl`: the hypothesis that the laws of the landing state have no negative weights
* `hsee`: the hypothesis that the sensor shows `look x'` after a landing at `x'`
* `hpq`: the hypothesis that each possible landing state has a positive weight

The result is the inequality of the two costs. -/
theorem efeCostAt_le_stateCostAt (G : EventGameForm S X ℝ D) (see : Sensor S X Ω) (look : X → Ω)
    {p : Meas ℝ X} (hp : Meas.NonNeg p) (e : S.E) {d : FinDist ℝ X} (a : S.A) (hd : d.NonNeg)
    (hl : ∀ y, (G.land e y a).NonNeg) (hsee : ∀ y x', see e y a x' = look x')
    (hpq : ∀ x' ∈ (d.bind fun y => G.land e y a).toFinsupp.support, 0 < p x') :
    efeCostAt G see Real.log (Meas.map look p) e d a ≤ stateCostAt G see Real.log p e d a := by
  have hq : Meas.NonNeg (d.bind fun y => G.land e y a).toFinsupp := by
    rw [FinDist.toFinsupp_bind]
    exact hd.toFinsupp.bind fun y _ => (hl y).toFinsupp
  unfold stateCostAt efeCostAt
  rw [ownObs_law_eq G see look e d a hsee, Meas.map_eq_bind]
  exact add_le_add (riskObs_le_riskStates hp hq (fun x' => Meas.isProb_pure (look x')) hpq) le_rfl

/-! ### Two risks, two rankings -/

namespace ThreePlaces

/-- The law of three places, home (0) and two others (1 and 2), with the given weights.

* `a`, `b`, `c`: the weights of the places 0, 1 and 2

The result is a law on `Fin 3`. -/
noncomputable def law (a b c : ℝ) : Meas ℝ (Fin 3) := Finsupp.equivFunOnFinite.symm ![a, b, c]

/-- the sensor: it shows whether the agent is at home, but not at which of the two other places -/
def atHome : Fin 3 → Bool := fun i => decide (i = 0)

/-- The risk on the three places.

* `a`, `b`, `c`: the preferred weights
* `x`, `y`, `z`: the predicted chances

The result is the sum of the three terms. -/
theorem risk_law (a b c x y z : ℝ) : riskWith Real.log (law a b c) (law x y z)
    = x * (Real.log x - Real.log a) + y * (Real.log y - Real.log b)
      + z * (Real.log z - Real.log c) := by
  rw [riskWith_eq_sum Real.log _ _ Finset.univ (Finset.subset_univ _), Fin.sum_univ_three]
  simp [law]

/-- The weights of what the sensor shows.

* `a`, `b`, `c`: the weights of the places

The result: “at home” has the weight `a`, “not at home” the weight `b + c`. -/
theorem map_law (a b c : ℝ) : Meas.map atHome (law a b c) true = a ∧
    Meas.map atHome (law a b c) false = b + c := by
  have h : ∀ o, Meas.map atHome (law a b c) o
      = ∑ i : Fin 3, (law a b c) i * (if atHome i = o then 1 else 0) := fun o => by
    rw [Meas.map_eq_bind, Meas.bind_apply,
      expect_eq_sum_subset _ _ Finset.univ (Finset.subset_univ _)]
    exact Finset.sum_congr rfl fun i _ => by rw [Meas.pure, Finsupp.single_apply]
  constructor <;> rw [h, Fin.sum_univ_three] <;> simp [law, atHome]

/-- The risk on what the sensor shows.

* `a`, `b`, `c`: the preferred weights of the places
* `x`, `y`, `z`: the predicted chances of the places

The result is the sum of the two terms, for “at home” and “not at home”. -/
theorem risk_map (a b c x y z : ℝ) :
    riskWith Real.log (Meas.map atHome (law a b c)) (Meas.map atHome (law x y z))
      = x * (Real.log x - Real.log a) + (y + z) * (Real.log (y + z) - Real.log (b + c)) := by
  rw [riskWith_eq_sum Real.log _ _ Finset.univ (Finset.subset_univ _), Fintype.sum_bool,
    (map_law a b c).1, (map_law a b c).2, (map_law x y z).1, (map_law x y z).2]

/-- **The two risks rank two predicted laws in opposite orders.**  Home has the preferred weight
1/2, each of the two other places 1/4; the sensor shows only whether the agent is at home.  By the
first law the agent is at home with chance 1/2 and else always at the place 1, by the second one at
home with chance 3/4 and at each other place with chance 1/8.  Judged by perceptions the first law
is nearer to the preferred weights, judged by states the second one.

The result is the conjunction of the two inequalities. -/
theorem order_reversed :
    riskWith Real.log (Meas.map atHome (law (1 / 2) (1 / 4) (1 / 4)))
        (Meas.map atHome (law (1 / 2) (1 / 2) 0))
      < riskWith Real.log (Meas.map atHome (law (1 / 2) (1 / 4) (1 / 4)))
        (Meas.map atHome (law (3 / 4) (1 / 8) (1 / 8))) ∧
    riskWith Real.log (law (1 / 2) (1 / 4) (1 / 4)) (law (3 / 4) (1 / 8) (1 / 8))
      < riskWith Real.log (law (1 / 2) (1 / 4) (1 / 4)) (law (1 / 2) (1 / 2) 0) := by
  have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h4 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h8 : Real.log (1 / 8) = -(3 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  have h34 : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h16 : 4 * Real.log 2 < 3 * Real.log 3 := by
    have h := Real.log_lt_log (by norm_num) (show (2 : ℝ) ^ 4 < 3 ^ 3 by norm_num)
    rw [Real.log_pow, Real.log_pow] at h
    exact_mod_cast h
  have h3 : Real.log 3 < 2 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num) (show (3 : ℝ) < 2 ^ 2 by norm_num)
    rw [Real.log_pow] at h
    exact_mod_cast h
  constructor
  · rw [risk_map, risk_map, show (1 / 2 : ℝ) + 0 = 1 / 2 by norm_num,
      show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num,
      h2, h4, h34]
    linarith
  · rw [risk_law, risk_law, h2, h4, h8, h34]
    linarith

end ThreePlaces

end Mind

end SafeAgents

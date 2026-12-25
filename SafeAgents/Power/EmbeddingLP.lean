import SafeAgents.Power.EmbeddingPath
import SafeAgents.Power.LPBellman
import SafeAgents.Power.Axioms.SMExistsLEv

/-!
# The embedding theorem, levels T and L: LP agrees under per-event aggregation

Plan task 3.1 (Phase B), levels T and L, with the time aggregated per event: each start state of
an event counts once, with the discount `γ_r^u` of the number `u` of the events before it.  The
objects of the general layer are the candidates of the library read per event, `smEvTP`
(trajectory-specific power) and `smEvLP` (long-term power); on the embedded model
(`RoundModel.toWorld`, `RoundModel.toHumanModel`) they are the paper's objects.

* `smEvPairsW_onRound`: along a history of the embedded model every event has the duration 1.
* `smEvTP_onRound_tpOfSeq` (**level T**): on the Round domain `smEvTP P λ γ η` is
  `T = −λ ld ∑_u γ^u 2^(−η P(s_u))`, the third form of Proposition 5 of the EMPO paper.
* `smEvLP_onRound_lpOfLaw` (**level L**): on the Round domain `smEvLP T λ ρ` is
  `L = −λ ld E 2^(−ρ T)`, the expectation over the paper's trajectories (`RoundForm.restLaw`), for
  every `ρ`; `smEvLP_onRound_lpOfLaw_of`: this holds for every object `T` of level T that reads only
  the start states of the events.
* `smEvLP_onRound_paper` (**every `ρ`**): `L(s) = −λ_L ld E (∑_u γ_r^u 2^(−η P(s_u)))^(ρ λ_T)`; with
  `λ_T = λ_L = 1` this is the paper's equation (4).
* `smEvLP_onRound_occ`, `smEvLP_onRound_bellman`, `smEvLP_onRound_signed` (**ρ = 1**): with
  `ρ λ_T = 1` and `κ λ_L = 1`, `2^(−κ L(s)) = E ∑_u γ_r^u 2^(−η P(s_u))`, and the paper's Bellman
  equation (7) holds for the restricted objects.
* `smEvLP_onRound_terminal` (**point (d) of the task**): at a terminal state
  `2^(−κ L(s)) = 2^(−η P(s))`: the continuation value of the LP sum is derived from the value of
  present aggregate power there.

The factor `κ` of this file undoes the scale `λ_L` of the logarithm.  It is not the factor
`(1 − γ_r)/ω_r` of the time integral, which is treated in
`SafeAgents/Power/EmbeddingOcc.lean`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-! ### Level T -/

/-- **Every event of the embedded model has the duration 1**: the event pairs along a history are
the values at the start states of the events, each with the duration 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the paper's states, the robot's and the
  humans' actions and the goal labels (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model of the Round domain over ℝ
* `v`: the value at a state of the image
* `hist`: the history, a list of moves
* `x`: its start state

The result is `smEvPairsW v x hist = (startSeq x hist).map (v ·, 1)`. -/
theorem smEvPairsW_onRound {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] [DecidableEq Ar]
    [DecidableEq Ah] (M : RoundModel n St Ar Ah Γ ℝ) (v : RoundState St Ar Ah → ℝ) :
    ∀ (hist : List (Move M.toRoundForm.sig (RoundState St Ar Ah))) (x : RoundState St Ar Ah),
      smEvPairsW M.toWorld v x hist
        = (M.toWorld.startSeq x hist).map fun y => (v y, (1 : ℝ))
  | [], _ => rfl
  | m :: l, x => by
    by_cases hw : M.toWorld.wp m.e m.y = true
    · have hh : M.toWorld.hold m = WaitLaw.fixed 1 :=
        M.toRoundForm.toGame_hold_waypoint m hw
      simp only [smEvPairsW, hw, ↓reduceIte, hh, smWaitDur_fixed, EventGameForm.startSeq,
        List.filter_cons, List.map_cons]
      exact congrArg _ (smEvPairsW_onRound M v l m.dst)
    · have h1 := smEvPairsW_onRound M v l x
      simp only [smEvPairsW, hw, Bool.false_eq_true, ↓reduceIte, h1, EventGameForm.startSeq,
        List.filter_cons]

/-- **The event sum along a history of the embedded model is the paper's discounted sum**: for
`γ ≠ 1`, `∑` over the events of `γ^(time) · duration weight · 2^(−η v)` is
`∑_u γ^u 2^(−η v(s_u))` over the start states.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `smEvPairsW_onRound` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model of the Round domain over ℝ
* `v`: the value at a state of the image
* `γ`, `η`: the discount factor per event (implicit) and the weight in the exponent
* `hγ`: `γ ≠ 1`
* `hist`: the history
* `x`: its start state

The result is `smEvE γ η (smEvPairsW v x hist) = discSum γ (2^(−η v(startSeq x hist)))`. -/
theorem smEvE_onRound {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] [DecidableEq Ar]
    [DecidableEq Ah] (M : RoundModel n St Ar Ah Γ ℝ) (v : RoundState St Ar Ah → ℝ) {γ : ℝ}
    (hγ : γ ≠ 1) (η : ℝ) (hist : List (Move M.toRoundForm.sig (RoundState St Ar Ah)))
    (x : RoundState St Ar Ah) :
    smEvE γ η (smEvPairsW M.toWorld v x hist)
      = discSum γ ((M.toWorld.startSeq x hist).map fun y => (2 : ℝ) ^ (-(η * v y))) := by
  have h := evDiscSum_unit γ hγ
    ((M.toWorld.startSeq x hist).map fun y => (2 : ℝ) ^ (-(η * v y)))
  rw [smEvE, smEvPairsW_onRound, List.map_map]
  rw [List.map_map] at h
  exact h

/-- **T per event on the embedded model, at a possible trajectory of the paper**:
`T(s, rest) = −λ ld ∑_u γ^u 2^(−η P(s_u))` along `s₀ = s, s₁, …`.

* `P`: the aggregate object (level P) of the general layer
* `lam`, `γ`, `η`: the parameters of the form (`γ` implicit)
* `hγ`: `γ ≠ 1`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the paper's states, the robot's and the
  humans' actions and the goal labels (implicit)
* `M`: the model of the Round domain over ℝ
* `πr`: the robot's policy
* `who`: the counted humans
* `s`: the start state (implicit)
* `rest`: the later states (implicit)
* `h`: `s, rest` is a possible trajectory up to a terminal state

The result is that equation for the restricted objects `P.onRound` and
`(smEvTP P lam γ η).onRound`. -/
theorem smEvTP_onRound_val (P : PPObject ℝ) (lam : ℝ) {γ : ℝ} (hγ : γ ≠ 1) (η : ℝ) {n : ℕ}
    {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (who : List (Fin n)) {s : St} {rest : List St} (h : M.IsPlay s rest) :
    (smEvTP P lam γ η).onRound.val M πr who s rest
      = -(lam * Real.logb 2 (discSum γ
          ((ppSeq P.onRound M πr who s rest).map fun x => (2 : ℝ) ^ (-(η * x))))) := by
  let := Classical.decEq St; let := Classical.decEq Ar; let := Classical.decEq Ah
  have h1 := smEvE_onRound M (P.val M.toWorld M.toHumanModel (M.roundProfile πr)
    fun _ => who.map RoundMover.human) hγ η (M.imageHist s rest) (RoundState.round s)
  rw [M.imageHist_startSeq h] at h1
  have h2 : (smEvTP P lam γ η).onRound.val M πr who s rest
      = -(lam * Real.logb 2 (smEvE γ η (smEvPairsW M.toWorld
          (P.val M.toWorld M.toHumanModel (M.roundProfile πr) fun _ => who.map RoundMover.human)
          (RoundState.round s) (M.imageHist s rest)))) := rfl
  rw [h2, h1, ppSeq, List.map_map, List.map_map]
  rfl

/-- **Level T: the per-event candidate has the paper's form on the embedded models.**  On the
Round domain, trajectory-specific power is the function
`Φ(x₀, x₁, …) = −λ ld ∑_u γ^u 2^(−η x_u)` of the sequence of present aggregate power (the third
form of Proposition 5 of the EMPO paper).

* `P`: the aggregate object (level P) of the general layer
* `lam`, `γ`, `η`: the parameters of the form (`γ` implicit)
* `hγ`: `γ ≠ 1`

The result is `TPOfSeq` for `P.onRound` and `(smEvTP P lam γ η).onRound` on the Round domain. -/
theorem smEvTP_onRound_tpOfSeq (P : PPObject ℝ) (lam : ℝ) {γ : ℝ} (hγ : γ ≠ 1) (η : ℝ) :
    TPOfSeq P.onRound (smEvTP P lam γ η).onRound (roundDomain ℝ) fun xs =>
      -(lam * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))) := by
  rintro xs v ⟨n, St, Ar, Ah, Γ, M, πr, who, s, rest, hadm, hwho, hne, hplay, rfl, rfl⟩
  exact smEvTP_onRound_val P lam hγ η M πr who hplay

/-! ### Level L -/

/-- The sum `∑_x ℓ(x) 2^(−ρ x)` over the law `ℓ` of the values `v` is the expectation of
`2^(−ρ v)`.

* `α`: the outcomes (implicit)
* `d`: the finite law of the outcomes
* `v`: the value of an outcome
* `ρ`: the weight in the exponent

The result is that equation. -/
theorem embLP_valueLaw_sum {α : Type} (d : FinDist ℝ α) (v : α → ℝ) (ρ : ℝ) :
    ((valueLaw d v).sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))
      = d.expect fun a => (2 : ℝ) ^ (-(ρ * v a)) := by
  have h := FinDist.expect_toFinsupp (d.map v) fun x => (2 : ℝ) ^ (-(ρ * x))
  rw [FinDist.expect_map] at h
  exact h

/-- **The expectation over the paths of the embedded model is that over the paper's
trajectories**, for a trajectory-specific power that reads only the start states of the events:
`E_path 2^(−ρ T(path)) = E_{rest ∼ restLaw(s)} 2^(−ρ T(s, rest))`.

* `T`: the trajectory-specific object (level T) of the general layer
* `ρ`: the weight in the exponent
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the paper's states, the robot's and the
  humans' actions and the goal labels (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `M`: the model of the Round domain over ℝ (implicit)
* `hM`: the laws of the model
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `who`: the counted humans at each state of the image
* `s`: the state in which the first round begins
* `hT`: on this model `T` has equal values at two histories with the same start states

The result is that equation, with `T(s, rest)` read at the history that `imageHist` chooses. -/
theorem embLP_expect_path (T : TPObject ℝ) (ρ : ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] {M : RoundModel n St Ar Ah Γ ℝ}
    (hM : M.WF) {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr)
    (who : RoundState St Ar Ah → List (RoundMover n)) (s : St)
    (hT : ∀ hist hist' : List (Move M.toRoundForm.sig (RoundState St Ar Ah)),
      M.toWorld.startSeq (RoundState.round s) hist
        = M.toWorld.startSeq (RoundState.round s) hist' →
      T.val M.toWorld M.toHumanModel (M.roundProfile πr) who (RoundState.round s) hist
        = T.val M.toWorld M.toHumanModel (M.roundProfile πr) who (RoundState.round s) hist') :
    ((M.toWorld.pathLawFrom (M.toHumanModel.plain M.toWorld.toEventGameForm (M.roundProfile πr))
        (RoundState.round s)).expect fun hist => (2 : ℝ) ^ (-(ρ * T.val M.toWorld M.toHumanModel
          (M.roundProfile πr) who (RoundState.round s) hist)))
      = (M.restLaw πr M.joint s).expect fun rest => (2 : ℝ) ^ (-(ρ * T.val M.toWorld
          M.toHumanModel (M.roundProfile πr) who (RoundState.round s) (M.imageHist s rest))) := by
  classical
  set Θ : List (RoundState St Ar Ah) → ℝ := fun l =>
    if h : ∃ hist, M.toWorld.startSeq (RoundState.round s) hist = l then
      T.val M.toWorld M.toHumanModel (M.roundProfile πr) who (RoundState.round s) h.choose
    else 0 with hΘ
  have h1 : ∀ hist, T.val M.toWorld M.toHumanModel (M.roundProfile πr) who (RoundState.round s)
      hist = Θ (M.toWorld.startSeq (RoundState.round s) hist) := fun hist => by
    have hex : ∃ hist', M.toWorld.startSeq (RoundState.round s) hist'
        = M.toWorld.startSeq (RoundState.round s) hist := ⟨hist, rfl⟩
    rw [hΘ]
    simp only [hex, ↓reduceDIte]
    exact hT _ _ hex.choose_spec.symm
  simp only [h1]
  have h2 := RoundModel.embedded_path_expect hM hπ M.toRoundForm.firstHumanPolicy_isPolicy
    hM.joint_joint s fun l => (2 : ℝ) ^ (-(ρ * Θ l))
  refine Eq.trans ?_ (h2.trans ?_)
  · rfl
  · refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    rw [M.imageHist_startSeq (RoundModel.lpBellman_isPlay_of_charges hM hπ hM.joint_joint
      ⟨p.2, hp, hp0⟩)]

/-- **Level L: the per-event candidate has the paper's form on the embedded models**, for every
trajectory-specific power that reads only the start states of the events there.  On the Round
domain, long-term power is `L = −λ ld E 2^(−ρ T)`, the expectation over the paper's trajectories
from the state (`RoundForm.restLaw`), generated by the robot's policy and the believed behaviour
without a goal.

* `T`: the trajectory-specific object (level T) of the general layer
* `lam`, `ρ`: the parameters of the form
* `hT`: on every embedded model `T` has equal values at two histories from the start of a round
  with the same start states

The result is `LPOfLaw` for `T.onRound` and `(smEvLP T lam ρ).onRound` on the Round domain, with
`Ψ(ℓ) = −λ ld ∑_x ℓ(x) 2^(−ρ x)`. -/
theorem smEvLP_onRound_lpOfLaw_of (T : TPObject ℝ) (lam ρ : ℝ)
    (hT : ∀ {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
      (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (who : RoundState St Ar Ah → List (RoundMover n)) (s : St)
      (hist hist' : List (Move M.toRoundForm.sig (RoundState St Ar Ah))),
      M.toWorld.startSeq (RoundState.round s) hist
        = M.toWorld.startSeq (RoundState.round s) hist' →
      T.val M.toWorld M.toHumanModel (M.roundProfile πr) who (RoundState.round s) hist
        = T.val M.toWorld M.toHumanModel (M.roundProfile πr) who (RoundState.round s) hist') :
    LPOfLaw T.onRound (smEvLP T lam ρ).onRound (roundDomain ℝ) fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) := by
  rintro ℓ v ⟨n, St, Ar, Ah, Γ, M, πr, who, s, hadm, hwho, hne, rfl, rfl⟩
  let := Classical.decEq St; let := Classical.decEq Ar; let := Classical.decEq Ah
  have h2 : (smEvLP T lam ρ).onRound.val M πr who s
      = -(lam * Real.logb 2 ((valueLaw (M.toWorld.pathLawFrom (M.toHumanModel.plain
          M.toWorld.toEventGameForm (M.roundProfile πr)) (RoundState.round s))
          (T.val M.toWorld M.toHumanModel (M.roundProfile πr) (fun _ => who.map RoundMover.human)
            (RoundState.round s))).sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) := rfl
  rw [h2, embLP_valueLaw_sum, embLP_expect_path T ρ hadm.1 hadm.2 _ s
    fun hist hist' h => hT M πr _ s hist hist' h]
  beta_reduce
  rw [embLP_valueLaw_sum]
  rfl

/-- **Level L for the paper's trajectory-specific power**: `smEvLP_onRound_lpOfLaw_of` for the
object `smEvTP P λ_T γ η`, which reads the start states of the events only.

* `P`: the aggregate object (level P) of the general layer
* `lamT`, `γ`, `η`: the parameters of the form of level T (`γ` implicit)
* `lamL`, `ρ`: the parameters of the form of level L
* `hγ`: `γ ≠ 1`

The result is `LPOfLaw` on the Round domain for the restrictions of `smEvTP P λ_T γ η` and
`smEvLP (smEvTP P λ_T γ η) λ_L ρ`, with `Ψ(ℓ) = −λ_L ld ∑_x ℓ(x) 2^(−ρ x)`. -/
theorem smEvLP_onRound_lpOfLaw (P : PPObject ℝ) (lamT : ℝ) {γ : ℝ} (hγ : γ ≠ 1) (η lamL ρ : ℝ) :
    LPOfLaw (smEvTP P lamT γ η).onRound (smEvLP (smEvTP P lamT γ η) lamL ρ).onRound
      (roundDomain ℝ) fun ℓ =>
        -(lamL * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) := by
  refine smEvLP_onRound_lpOfLaw_of (smEvTP P lamT γ η) lamL ρ ?_
  intro n St Ar Ah Γ _ _ _ M πr who s hist hist' h
  have e : ∀ hi, (smEvTP P lamT γ η).val M.toWorld M.toHumanModel (M.roundProfile πr) who
      (RoundState.round s) hi = -(lamT * Real.logb 2 (smEvE γ η (smEvPairsW M.toWorld
        (P.val M.toWorld M.toHumanModel (M.roundProfile πr) who) (RoundState.round s) hi))) :=
    fun _ => rfl
  rw [e, e, smEvE_onRound M _ hγ, smEvE_onRound M _ hγ, h]

/-- A power of 2 whose exponent is a scaled binary logarithm: `2^(−(ρ · −(λ ld D))) = D^(ρ λ)`.

* `ρ`, `lam`: the two factors
* `D`: the number under the logarithm (implicit)
* `hD`: it is positive

The result is that equation. -/
theorem embLP_two_rpow_logb (ρ lam : ℝ) {D : ℝ} (hD : 0 < D) :
    (2 : ℝ) ^ (-(ρ * -(lam * Real.logb 2 D))) = D ^ (ρ * lam) := by
  have h : -(ρ * -(lam * Real.logb 2 D)) = Real.logb 2 D * (ρ * lam) := by ring
  rw [h, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hD]

/-- **Long-term power on the embedded models, written out, for every `ρ`**:
`L(s) = −λ_L ld E_{rest ∼ restLaw(s)} (∑_u γ^u 2^(−η P(s_u)))^(ρ λ_T)`.  With `λ_T = λ_L = 1` this
is the EMPO paper's equation (4).

* `P`: the aggregate object (level P) of the general layer
* `lamT`, `γ`, `η`: the parameters of the form of level T (`γ` implicit)
* `lamL`, `ρ`: the parameters of the form of level L
* `hγ`: `0 ≤ γ`
* `hγ1`: `γ ≠ 1`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the paper's states, the robot's and the
  humans' actions and the goal labels (implicit)
* `M`: the model of the Round domain over ℝ (implicit)
* `πr`: the robot's policy (implicit)
* `hadm`: the pair of the model and the policy is admissible in the Round domain
* `who`: the counted humans (implicit)
* `hwho`: no human is counted twice
* `hne`: some human is counted
* `s`: the state

The result is that equation for the restricted objects. -/
theorem smEvLP_onRound_paper (P : PPObject ℝ) (lamT : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≠ 1)
    (η lamL ρ : ℝ) {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {πr : St → FinDist ℝ Ar} (hadm : Adm (roundDomain ℝ) M πr) {who : List (Fin n)}
    (hwho : who.Nodup) (hne : who ≠ []) (s : St) :
    (smEvLP (smEvTP P lamT γ η) lamL ρ).onRound.val M πr who s
      = -(lamL * Real.logb 2 ((M.restLaw πr M.joint s).expect fun rest =>
          (discSum γ ((s :: rest).map fun s' =>
            (2 : ℝ) ^ (-(η * P.onRound.val M πr who s')))) ^ (ρ * lamT))) := by
  have h := smEvLP_onRound_lpOfLaw P lamT hγ1 η lamL ρ _ _
    ⟨n, St, Ar, Ah, Γ, M, πr, who, s, hadm, hwho, hne, rfl, rfl⟩
  beta_reduce at h
  rw [embLP_valueLaw_sum] at h
  rw [h]
  congr 3
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  rw [smEvTP_onRound_val P lamT hγ1 η M πr who
    (RoundModel.lpBellman_isPlay_of_charges hadm.1 hadm.2 hadm.1.joint_joint ⟨p.2, hp, hp0⟩),
    ppSeq, List.map_map]
  have hpos : 0 < discSum γ ((s :: p.1).map fun s' =>
      (2 : ℝ) ^ (-(η * P.onRound.val M πr who s'))) := by
    rw [List.map_cons, discSum_cons]
    refine add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos two_pos _)
      (mul_nonneg hγ (discSum_nonneg hγ fun x hx => ?_))
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact (Real.rpow_pos_of_pos two_pos _).le
  exact embLP_two_rpow_logb ρ lamT hpos

/-! ### The exponent ρ = 1 -/

section RhoOne

variable (P : PPObject ℝ) {lamT lamL γ η ρ κ : ℝ} {n : ℕ} {St Ar Ah Γ : Type}
  {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} {who : List (Fin n)}

/-- **LP agrees under per-event aggregation, `ρ = 1`** (plan task 3.1).  For the library's
candidates read per event, on an embedded model, with `ρ λ_T = 1` (the exponent in
`smEvLP_onRound_paper` is 1) and `κ λ_L = 1`:
`2^(−κ L(s)) = E_{rest ∼ restLaw(s)} ∑_u γ^u 2^(−η P(s_u))`, the paper's occupation sum.

* `P`: the aggregate object (level P) of the general layer
* `lamT`, `lamL`, `γ`, `η`, `ρ`, `κ`: the parameters of the forms of levels T and L (implicit)
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the paper's states, the robot's and the
  humans' actions and the goal labels (implicit)
* `M`: the model of the Round domain over ℝ (implicit)
* `πr`: the robot's policy (implicit)
* `who`: the counted humans (implicit)
* `hγ`: `0 ≤ γ`
* `hγ1`: `γ ≠ 1`
* `hρ`: `ρ λ_T = 1`
* `hκ`: `κ λ_L = 1`
* `hadm`: the pair of the model and the policy is admissible in the Round domain
* `hwho`: no human is counted twice
* `hne`: some human is counted
* `s`: the state

The result is that equation for the restricted objects. -/
theorem smEvLP_onRound_occ (hγ : 0 ≤ γ) (hγ1 : γ ≠ 1) (hρ : ρ * lamT = 1) (hκ : κ * lamL = 1)
    (hadm : Adm (roundDomain ℝ) M πr) (hwho : who.Nodup) (hne : who ≠ []) (s : St) :
    (2 : ℝ) ^ (-(κ * (smEvLP (smEvTP P lamT γ η) lamL ρ).onRound.val M πr who s)) =
      (M.restLaw πr M.joint s).expect fun rest =>
        discSum γ ((s :: rest).map fun s' =>
          (2 : ℝ) ^ (-(η * P.onRound.val M πr who s'))) :=
  RoundModel.lpBellman_two_rpow_eq (fun _ _ _ _ _ _ h => h) hγ hρ hκ
    (smEvTP_onRound_tpOfSeq P lamT hγ1 η) (smEvLP_onRound_lpOfLaw P lamT hγ1 η lamL ρ)
    hadm hwho hne s

/-- **The paper's Bellman equation of long-term power on the embedded model** (its equation (7)
with `ρ = 1`, in positive quantities): with `ρ λ_T = 1` and `κ λ_L = 1`,
`2^(−κ L(s)) = 2^(−η P(s)) + γ E_{s'} 2^(−κ L(s'))` at a state that is not terminal, and
`2^(−κ L(s)) = 2^(−η P(s))` at a terminal state.

* `P`, `lamT`, `lamL`, `γ`, `η`, `ρ`, `κ`, `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `πr`, `who`, `hγ`,
  `hγ1`, `hρ`, `hκ`, `hadm`, `hwho`, `hne`: as in `smEvLP_onRound_occ`
* `s`: the state

The result is that equation for the restricted objects. -/
theorem smEvLP_onRound_bellman (hγ : 0 ≤ γ) (hγ1 : γ ≠ 1) (hρ : ρ * lamT = 1)
    (hκ : κ * lamL = 1) (hadm : Adm (roundDomain ℝ) M πr) (hwho : who.Nodup) (hne : who ≠ [])
    (s : St) :
    (2 : ℝ) ^ (-(κ * (smEvLP (smEvTP P lamT γ η) lamL ρ).onRound.val M πr who s)) =
      (2 : ℝ) ^ (-(η * P.onRound.val M πr who s)) + (if M.terminal s then 0 else
        γ * (M.stepLaw πr M.joint s).expect fun s' =>
          (2 : ℝ) ^ (-(κ * (smEvLP (smEvTP P lamT γ η) lamL ρ).onRound.val M πr who s'))) :=
  RoundModel.lpBellman_paper_form (fun _ _ _ _ _ _ h => h) hγ hρ hκ
    (smEvTP_onRound_tpOfSeq P lamT hγ1 η) (smEvLP_onRound_lpOfLaw P lamT hγ1 η lamL ρ)
    hadm hwho hne s

/-- **The same with the signs of the paper's equation (7)**: the negative of
`smEvLP_onRound_bellman`; `−2^(−κ L)` and `−2^(−η P)` are the paper's state value and reward.

* `P`, `lamT`, `lamL`, `γ`, `η`, `ρ`, `κ`, `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `πr`, `who`, `hγ`,
  `hγ1`, `hρ`, `hκ`, `hadm`, `hwho`, `hne`: as in `smEvLP_onRound_occ`
* `s`: the state

The result is that equation for the restricted objects. -/
theorem smEvLP_onRound_signed (hγ : 0 ≤ γ) (hγ1 : γ ≠ 1) (hρ : ρ * lamT = 1)
    (hκ : κ * lamL = 1) (hadm : Adm (roundDomain ℝ) M πr) (hwho : who.Nodup) (hne : who ≠ [])
    (s : St) :
    -((2 : ℝ) ^ (-(κ * (smEvLP (smEvTP P lamT γ η) lamL ρ).onRound.val M πr who s))) =
      -((2 : ℝ) ^ (-(η * P.onRound.val M πr who s))) + (if M.terminal s then 0 else
        γ * (M.stepLaw πr M.joint s).expect fun s' =>
          -((2 : ℝ) ^ (-(κ * (smEvLP (smEvTP P lamT γ η) lamL ρ).onRound.val M πr who s')))) :=
  RoundModel.lpBellman_paper_signed (fun _ _ _ _ _ _ h => h) hγ hρ hκ
    (smEvTP_onRound_tpOfSeq P lamT hγ1 η) (smEvLP_onRound_lpOfLaw P lamT hγ1 η lamL ρ)
    hadm hwho hne s

/-- **The continuation value of the LP sum at a terminal state** (plan task 3.1, point (d), per
event): `2^(−κ L(s)) = 2^(−η P(s))`; the last state counts once, and its value is derived from
present aggregate power, which reads the capabilities `1[s ∈ g]` there
(`RoundModel.embedded_cap_step`).

* `P`, `lamT`, `lamL`, `γ`, `η`, `ρ`, `κ`, `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `πr`, `who`, `hγ`,
  `hγ1`, `hρ`, `hκ`, `hadm`, `hwho`, `hne`: as in `smEvLP_onRound_occ`
* `s`: the state (implicit)
* `hs`: `s` is terminal

The result is that equation for the restricted objects. -/
theorem smEvLP_onRound_terminal (hγ : 0 ≤ γ) (hγ1 : γ ≠ 1) (hρ : ρ * lamT = 1)
    (hκ : κ * lamL = 1) (hadm : Adm (roundDomain ℝ) M πr) (hwho : who.Nodup) (hne : who ≠ [])
    {s : St} (hs : M.terminal s = true) :
    (2 : ℝ) ^ (-(κ * (smEvLP (smEvTP P lamT γ η) lamL ρ).onRound.val M πr who s)) =
      (2 : ℝ) ^ (-(η * P.onRound.val M πr who s)) := by
  rw [smEvLP_onRound_bellman P hγ hγ1 hρ hκ hadm hwho hne s, hs]
  simp

end RhoOne

end SafeAgents

import Trial.Mind.InferenceReal

/-!
# Trial: satisficing active inference, 1: the classical expected free energy through totals of
linear metrics (plan Section 5.11, "A bridge between the two"; tasks 9.1 and 9.3)

The plan's metrics are `f_{τ,o}` (the probability of the reading `o` at the `τ`-th move of `r`, 0 at
the other moves) and `h` (the entropy of the reading given the pre-event state).  They need the
number of `r`'s moves so far as a function of the state (`CountsMoves`).

* `moveTotal`: the expected total of a contribution of the moves, the linear metric with weight 1,
  factor 1 and continuation 0.
* `moveTotal_eq_sum`: the total of a contribution of `r`'s moves that reads the number of `r`'s
  moves before is the sum over the steps of the means under `ownDrawLaw` (the laws of `r`'s draws).
* `classicalEFE_eq_efeOf`: **the classical expected free energy of a closed policy is the function
  `efeOf` of the vector of the totals of the metrics `f_{τ,o}` and `h`**, for every function in the
  place of the logarithm and with no hypothesis on the length of the play.

The place of a fixed length of the episode is `Trial/Mind/SatisficeLength.lean`.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω V : Type}

/-! ### Totals of contributions -/

/-- **the state counts the moves of `r`**: along every move the count `step` grows by 1 if the mover
is `r`, and stays the same otherwise.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Zero K]`: weights are compared with 0
* `G`: the form
* `r`: the agent
* `step`: the number of `r`'s moves before a state

The result is a proposition. -/
def CountsMoves [Zero K] (G : EventGameForm S X K D) (r : S.M) (step : X → ℕ) : Prop :=
  ∀ m, G.IsMove m → step m.dst = step m.src + if S.owner m.e = r then 1 else 0

/-- **the expected total** of a contribution of the moves: the linear metric with weight 1, factor 1
and continuation 0.

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module K V]`: the elements of `V` can be added; vectors with scalars
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `V`, with `[AddCommMonoid V]`, `[Module K V]`: the values
* `G`: the form
* `σ`: the state policy
* `cm`: the contribution of each move

The result is a map from the states to `V`. -/
noncomputable def moveTotal [Semiring K] [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (cm : Move S X → V) : X → V :=
  G.linValue (fun _ => 1) σ cm (fun _ => 1) fun _ => 0

/-- **a contribution of `r`'s moves** that reads the number of `r`'s moves before; 0 at the moves of
the others.

* `V`: the values (implicit)
* `[Zero V]`: the 0 of `V`
* `S`, `X`: the signature and the states
* `V`, with `[Zero V]`: the values
* `r`: the agent
* `step`: the number of `r`'s moves before a state
* `F`: the contribution of `r`'s move, given that number, the event type, the pre-event state and
  the action
* `m`: the move

The result is a value. -/
def ownCm [Zero V] (r : S.M) (step : X → ℕ) (F : ℕ → S.E → X → S.A → V) (m : Move S X) : V :=
  if S.owner m.e = r then F (step m.src) m.e m.y m.a else 0

/-- two functions that agree on the charged points have the same mean.

* `K`, `V`: the scalars, the values (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `K` is a semiring; the elements of `V` can be
  added; vectors with scalars
* `α`: the points
* `K`, with `[Semiring K]`: the scalars
* `V`, with `[AddCommMonoid V]`, `[Module K V]`: the values
* `d`: the weighted list
* `f`, `g`: the functions
* `h`: they agree on the points that `d` charges

The result is `d.expect f = d.expect g`. -/
theorem expect_congr_charged [Semiring K] [AddCommMonoid V] [Module K V] {α : Type}
    (d : FinDist K α) (f g : α → V) (h : ∀ a, d.Charges a → f a = g a) :
    d.expect f = d.expect g :=
  FinDist.expect_congr d f g fun p hp hp0 => h p.1 ⟨p.2, hp, hp0⟩

/-- the mean of a constant is the mass times the constant.

* `K`, `V`: the scalars, the values (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `K` is a semiring; the elements of `V` can be
  added; vectors with scalars
* `α`: the points
* `K`, with `[Semiring K]`: the scalars
* `V`, with `[AddCommMonoid V]`, `[Module K V]`: the values
* `d`: the weighted list
* `v`: the constant

The result is `d.expect (fun _ => v) = d.mass • v`. -/
theorem expect_const_smul [Semiring K] [AddCommMonoid V] [Module K V] {α : Type}
    (d : FinDist K α) (v : V) : (d.expect fun _ => v) = d.mass • v := by
  have h := FD.map_expect (LinearMap.toSpanSingleton K V v) d fun _ => (1 : K)
  simp only [LinearMap.toSpanSingleton_apply, one_smul] at h
  rw [← h, ← FinDist.mass_eq_expect]

/-- the mean of a finite sum is the sum of the means.

* `K`, `V`: the scalars, the values (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `K` is a semiring; the elements of `V` can be
  added; vectors with scalars
* `α`, `ι`: the points and the indices
* `K`, with `[Semiring K]`: the scalars
* `V`, with `[AddCommMonoid V]`, `[Module K V]`: the values
* `d`: the weighted list
* `s`: the finite set of indices
* `f`: the summands

The result is the interchange of the two sums. -/
theorem expect_finsetSum [Semiring K] [AddCommMonoid V] [Module K V] {α ι : Type}
    (d : FinDist K α) (s : Finset ι) (f : ι → α → V) :
    (d.expect fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, d.expect (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [expect_const_smul, smul_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [FinDist.expect_add_fun, ih]

section Totals

variable [Semiring K] [PartialOrder K] [WaitWF D] [AddCommMonoid V] [Module K V]
  {G : EventGameForm S X K D} {σ : StatePolicy S X K} {r : S.M} {step : X → ℕ}

omit [PartialOrder K] [WaitWF D] in
/-- the defining equation of the expected total, over the draw, the action and the landing.

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module K V]`: the elements of `V` can be added; vectors with scalars
* `hG`, `hσ`: `G.RankLaw`; `σ.OnMenu G`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `V`, with `[AddCommMonoid V]`, `[Module K V]`: the values
* `G`: the form, with `hG`: the rank law
* `σ`: the state policy, with `hσ`: it charges only actions of the menu
* `cm`: the contribution of each move
* `x`: the state

The result is the equation of `moveTotal G σ cm x` and the mean of the contribution of the next move
plus the total from its landing state. -/
theorem moveTotal_eq (hG : G.RankLaw) (hσ : σ.OnMenu G) (cm : Move S X → V) (x : X) :
    moveTotal G σ cm x = (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
      (G.land p.1 p.2 a).expect fun x' => cm ⟨x, p.1, p.2, a, x'⟩ + moveTotal G σ cm x' := by
  unfold moveTotal
  rw [G.linValue_eq hG _ σ hσ]
  simp only [moveLawAt, FD.reweight_one, ite_self, zero_add, one_smul, moveLaw, FinDist.expect_bind,
    FinDist.expect_map]

omit [PartialOrder K] [WaitWF D] in
/-- the total is 0 where the contribution of `r`'s moves is 0 from the present count on.

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module K V]`: the elements of `V` can be added; vectors with scalars
* `hG`, `hσ`, `hstep`, `hx`: `G.RankLaw`; `σ.OnMenu G`; `Mind.CountsMoves G r step`; `G.rank x < n`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `V`, with `[AddCommMonoid V]`, `[Module K V]`: the values
* `G`: the form, with `hG`: the rank law
* `σ`: the state policy, with `hσ`: it charges only actions of the menu
* `r`: the agent
* `step`: the number of `r`'s moves before a state, with `hstep`: it counts them
* `F`: the contribution of `r`'s moves
* `n`: a bound of the rank
* `x`: the state, with `hx`: its rank is below `n`
* `hF`: `F` is 0 at every count from `step x` on

The result is `moveTotal G σ (ownCm r step F) x = 0`. -/
theorem moveTotal_ownCm_eq_zero (hG : G.RankLaw) (hσ : σ.OnMenu G) (hstep : CountsMoves G r step)
    (F : ℕ → S.E → X → S.A → V) (n : ℕ) (x : X) (hx : G.rank x < n)
    (hF : ∀ j, step x ≤ j → F j = 0) : moveTotal G σ (ownCm r step F) x = 0 := by
  induction n generalizing x with
  | zero => exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    rw [moveTotal_eq hG hσ]
    have h0 : ∀ {α : Type} (d : FinDist K α), (d.expect fun _ => (0 : V)) = 0 := fun d => by
      rw [expect_const_smul, smul_zero]
    refine (expect_congr_charged _ _ _ fun p hp => (expect_congr_charged _ _ _ fun a ha =>
      (expect_congr_charged _ _ (fun _ => (0 : V)) fun x' hx' => ?_).trans (h0 _)).trans
        (h0 _)).trans (h0 _)
    have hm : G.IsMove ⟨x, p.1, p.2, a, x'⟩ := ⟨hp, hσ _ _ _ ha, hx'⟩
    have hs : step x ≤ step x' := by have := hstep _ hm; simp only at this; omega
    have hr : G.rank x' < G.rank x := hG _ hm
    rw [ih x' (by omega) fun j hj => hF j (hs.trans hj), add_zero, ownCm]
    split_ifs
    · rw [hF _ le_rfl]; rfl
    · rfl

/-- **the first move of `r`**: the total of a contribution of `r`'s moves is the mean, under the law
of `r`'s next draw, of the contribution of that move plus the total from its landing state.

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module K V]`: the elements of `V` can be added; vectors with scalars
* `hG`, `hσ`, `hstep`, `hx`: `G.WF`; `σ.IsPolicyAtDraws G`; `Mind.CountsMoves G r step`; `G.rank x <
  n`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: ordered weights and well-formed waiting times
* `V`, with `[AddCommMonoid V]`, `[Module K V]`: the values
* `G`: the form, with `hG`: it is well formed
* `σ`: the state policy, with `hσ`: it is a policy at the draws
* `r`: the agent
* `step`: the number of `r`'s moves before a state, with `hstep`: it counts them
* `F`: the contribution of `r`'s moves
* `n`: the horizon of the search for the next draw
* `x`: the state, with `hx`: its rank is below `n`

The result is the equation of the total at `x` and that mean. -/
theorem moveTotal_first (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hstep : CountsMoves G r step)
    (F : ℕ → S.E → X → S.A → V) (n : ℕ) (x : X) (hx : G.rank x < n) :
    moveTotal G σ (ownCm r step F) x = (ownDrawList G σ r n x).expect fun p =>
      (σ p.1 p.2).expect fun a => F (step x) p.1 p.2 a +
        (G.land p.1 p.2 a).expect (moveTotal G σ (ownCm r step F)) := by
  induction n generalizing x with
  | zero => exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    rw [moveTotal_eq hG.rank_lt hσ.onMenu]
    simp only [ownDrawList, moveLaw, FinDist.expect_bind, FinDist.expect_map]
    refine expect_congr_charged _ _ _ fun p hp => ?_
    by_cases ho : S.owner p.1 = r
    · simp only [ho, ownCm, ite_true, FinDist.expect_pure]
      have hland : ∀ a, (σ p.1 p.2).Charges a → (G.land p.1 p.2 a).mass = 1 := fun a ha =>
        (hG.land_prob x p hp a (hσ.onMenu _ _ a ha)).2
      have hR : ∀ v : V, ((σ p.1 p.2).expect fun a => (G.land p.1 p.2 a).expect fun _ => v) = v :=
        fun v => (expect_congr_charged _ _ (fun _ => v) fun a ha => by
          rw [expect_const_smul, hland a ha, one_smul]).trans (by
            rw [expect_const_smul, (hσ.prob x p hp (hG.menu_ok x p hp).1).2, one_smul])
      refine Eq.trans ?_ (hR _).symm
      refine expect_congr_charged _ _ _ fun a ha => ?_
      rw [FinDist.expect_add_fun, expect_const_smul, hland a ha, one_smul]
    · simp only [ho, ownCm, ite_false, zero_add]
      refine expect_congr_charged _ _ _ fun a ha => expect_congr_charged _ _ _ fun x' hx' => ?_
      have hm : G.IsMove ⟨x, p.1, p.2, a, x'⟩ := ⟨hp, hσ.onMenu _ _ _ ha, hx'⟩
      have hs : step x' = step x := by
        have := hstep _ hm
        simpa only [ho, ite_false, add_zero] using this
      have hr : G.rank x' < G.rank x := hG.rank_lt _ hm
      exact (ih x' (by omega)).trans (by rw [hs])

omit [PartialOrder K] [WaitWF D] in
/-- where `r`'s next draw comes from: a state of the same count, of rank at most that of the start.

* `hG`, `hσ`, `hstep`, `hp`: `G.RankLaw`; `σ.OnMenu G`; `Mind.CountsMoves G r step`;
  `(Mind.ownDrawList G σ r n x).Charges p`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form, with `hG`: the rank law
* `σ`: the state policy, with `hσ`: it charges only actions of the menu
* `r`: the agent
* `step`: the number of `r`'s moves before a state, with `hstep`: it counts them
* `n`: the horizon of the search
* `x`: the state
* `p`: the draw, with `hp`: the law of `r`'s next draw charges it

The result is a state `x₁` with the count of `x`, of rank at most that of `x`, from which `p` is
drawn; and `r` owns the event type of `p`. -/
theorem ownDrawList_charges (hG : G.RankLaw) (hσ : σ.OnMenu G) (hstep : CountsMoves G r step)
    (n : ℕ) (x : X) (p : S.E × X) (hp : (ownDrawList G σ r n x).Charges p) :
    ∃ x₁, step x₁ = step x ∧ G.rank x₁ ≤ G.rank x ∧ (G.pre x₁).Charges p ∧ S.owner p.1 = r := by
  induction n generalizing x with
  | zero => obtain ⟨w, hw, -⟩ := hp; exact absurd hw (List.not_mem_nil)
  | succ n ih =>
    obtain ⟨m, hm, hp⟩ := FinDist.Charges.of_bind hp
    obtain ⟨hsrc, hmv, -⟩ := G.moveLaw_charges hσ hm
    split_ifs at hp with ho
    · obtain rfl := FinDist.Charges.of_pure hp
      exact ⟨x, rfl, le_rfl, hsrc ▸ hmv.1, ho⟩
    · obtain ⟨x₁, h1, h2, h3⟩ := ih m.dst hp
      have hs := hstep m hmv
      have hr := hG m hmv
      rw [hsrc] at hr hs
      rw [ite_eq_right ho, add_zero] at hs
      exact ⟨x₁, h1.trans hs, h2.trans hr.le, h3⟩

omit [PartialOrder K] [WaitWF D] in
/-- the law of `r`'s `(k + 2)`-th draw, read from the first draw on.

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module K V]`: the elements of `V` can be added; vectors with scalars
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `V`, with `[AddCommMonoid V]`, `[Module K V]`: the values
* `G`: the form
* `σ`: the state policy
* `r`: the agent
* `n`: the horizon of each search
* `x`: the state
* `k`: the number of `r`'s draws between
* `Φ`: a function of the draw

The result is the equation of the mean of `Φ` at the draw `k + 1` from `x` and the mean, over the
first draw, the action and the landing state, of the mean of `Φ` at the draw `k` from there. -/
theorem ownDrawLaw_succ_expect (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)
    (n : ℕ) (x : X) (k : ℕ) (Φ : S.E × X → V) :
    (ownDrawLaw G σ r n x (k + 1)).expect Φ = (ownDrawList G σ r n x).expect fun p =>
      (σ p.1 p.2).expect fun a => (G.land p.1 p.2 a).expect fun x' =>
        (ownDrawLaw G σ r n x' k).expect Φ := by
  induction k generalizing Φ with
  | zero => simp only [ownDrawLaw, FinDist.expect_bind]
  | succ k ih =>
    rw [ownDrawLaw, FinDist.expect_bind, ih]
    simp only [ownDrawLaw, FinDist.expect_bind]

/-- **the total over the steps**: the expected total of a contribution of `r`'s moves is the sum,
over the counts `k < T`, of its mean at `r`'s `(k + 1)`-th draw, if it is 0 from the count
`step x + T` on.

* `V`: the values (implicit)
* `[AddCommMonoid V]`, `[Module K V]`: the elements of `V` can be added; vectors with scalars
* `hG`, `hσ`, `hstep`, `hx`: `G.WF`; `σ.IsPolicyAtDraws G`; `Mind.CountsMoves G r step`; `G.rank x <
  n`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: ordered weights and well-formed waiting times
* `V`, with `[AddCommMonoid V]`, `[Module K V]`: the values
* `G`: the form, with `hG`: it is well formed
* `σ`: the state policy, with `hσ`: it is a policy at the draws
* `r`: the agent
* `step`: the number of `r`'s moves before a state, with `hstep`: it counts them
* `F`: the contribution of `r`'s moves
* `n`: the horizon of each search for the next draw
* `T`: the number of steps
* `x`: the state, with `hx`: its rank is below `n`
* `hF`: `F` is 0 at every count from `step x + T` on

The result is `moveTotal G σ (ownCm r step F) x = ∑ k < T, E[F (step x + k)]`, the mean under the
law of the `(k + 1)`-th draw of `r` and σ. -/
theorem moveTotal_eq_sum (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hstep : CountsMoves G r step)
    (F : ℕ → S.E → X → S.A → V) (n T : ℕ) (x : X) (hx : G.rank x < n)
    (hF : ∀ j, step x + T ≤ j → F j = 0) :
    moveTotal G σ (ownCm r step F) x = ∑ k ∈ Finset.range T,
      (ownDrawLaw G σ r n x k).expect fun p => (σ p.1 p.2).expect (F (step x + k) p.1 p.2) := by
  induction T generalizing x with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact moveTotal_ownCm_eq_zero hG.rank_lt hσ.onMenu hstep F n x hx hF
  | succ T ih =>
    rw [moveTotal_first hG hσ hstep F n x hx, Finset.sum_range_succ', add_comm]
    simp only [FinDist.expect_add_fun, ownDrawLaw_succ_expect, add_zero]
    refine congrArg₂ (· + ·) rfl ?_
    rw [← expect_finsetSum]
    refine expect_congr_charged _ _ _ fun p hp => ?_
    rw [← expect_finsetSum]
    refine expect_congr_charged _ _ _ fun a ha => ?_
    rw [← expect_finsetSum]
    refine expect_congr_charged _ _ _ fun x' hx' => ?_
    obtain ⟨x₁, h1, h2, h3, h4⟩ := ownDrawList_charges hG.rank_lt hσ.onMenu hstep n x p hp
    have hm : G.IsMove ⟨x₁, p.1, p.2, a, x'⟩ := ⟨h3, hσ.onMenu _ _ _ ha, hx'⟩
    have hs : step x' = step x + 1 := by
      have := hstep _ hm; simp only [h4, ite_true] at this; omega
    have hr : G.rank x' < G.rank x₁ := hG.rank_lt _ hm
    rw [ih x' (by omega) fun j hj => hF j (by omega), hs]
    simp only [add_comm, add_left_comm]

end Totals

/-! ### The metrics `f_{τ,o}` and `h`, and the classical expected free energy -/

/-- **the metrics of the plan's bridge** at `r`'s move with `k` moves of `r` before: the law of the
reading given the pre-event state and the action, placed at the step `k`, and its entropy; 0 at the
counts from `T` on.  The entry `(τ, o)` of the first part is `f_{τ,o}`, the second part is `h`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Ring K]`: differences of weights
* `G`: the form
* `see`: the sensor
* `lg`: the logarithm
* `T`: the number of steps
* `k`: the number of `r`'s moves before
* `e`: the event type
* `y`: the pre-event state
* `a`: the action

The result is a vector: a measure of readings for each step below `T`, and a scalar. -/
noncomputable def efeStep [Ring K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (lg : K → K)
    (T k : ℕ) (e : S.E) (y : X) (a : S.A) : (Fin T → Meas K Ω) × K :=
  (fun τ => if (τ : ℕ) = k then (ownObs G see e y a).toFinsupp else 0,
    if k < T then entWith lg (ownObs G see e y a).toFinsupp else 0)

/-- **the contribution of a move to the metrics** `f_{τ,o}` and `h`: `efeStep` at the count of the
source at `r`'s moves, 0 at the moves of the others.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Ring K]`: differences of weights
* `G`: the form
* `see`: the sensor
* `r`: the agent
* `lg`: the logarithm
* `step`: the number of `r`'s moves before a state
* `T`: the number of steps

The result is a map from the moves to vectors. -/
noncomputable def efeCm [Ring K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (r : S.M)
    (lg : K → K) (step : X → ℕ) (T : ℕ) : Move S X → (Fin T → Meas K Ω) × K :=
  ownCm r step (efeStep G see lg T)

section Classical

variable [CommRing K] [PartialOrder K] [WaitWF D] {G : EventGameForm S X K D}
  {σ : StatePolicy S X K} {r : S.M} {step : X → ℕ}

/-- **the vector of the totals of the metrics**: its part at the step `τ` is the law of the reading
of `r`'s `(τ + 1)`-th move, its last part the sum over the steps of the mean entropies.

* `hG`, `hσ`, `hstep`, `h0`: `G.WF`; `σ.IsPolicyAtDraws G`; `Mind.CountsMoves G r step`; `step x₀ =
  0`
* `hn`: `G.rank x₀ < n`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[CommRing K]`, `[PartialOrder K]`, `[WaitWF D]`: ordered weights and well-formed waiting times
* `G`: the form, with `hG`: it is well formed
* `σ`: the closed state policy, with `hσ`: it is a policy at the draws
* `see`: the sensor
* `r`: the agent
* `lg`: the logarithm
* `step`: the number of `r`'s moves before a state, with `hstep`: it counts them
* `n`: the horizon of each search for the next draw
* `T`: the number of steps
* `x₀`: the start state, with `h0`: no move of `r` before it, and `hn`: its rank is below `n`

The result is the equation of the totals at `x₀` and the pair of these two parts. -/
theorem moveTotal_efeCm (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (see : Sensor S X Ω) (lg : K → K)
    (hstep : CountsMoves G r step) (n T : ℕ) (x₀ : X) (h0 : step x₀ = 0) (hn : G.rank x₀ < n) :
    moveTotal G σ (efeCm G see r lg step T) x₀ =
      (fun τ : Fin T => (obsAt G σ see r n x₀ τ).toFinsupp,
        ∑ k ∈ Finset.range T, (ownDrawLaw G σ r n x₀ k).expect fun p => (σ p.1 p.2).expect fun a =>
          entWith lg (ownObs G see p.1 p.2 a).toFinsupp) := by
  have hF : ∀ j, step x₀ + T ≤ j → efeStep G see lg T j = 0 := by
    intro j hj
    funext e y a
    refine Prod.ext (funext fun τ => ite_eq_right ?_) (ite_eq_right ?_) <;> omega
  rw [efeCm, moveTotal_eq_sum hG hσ hstep _ n T x₀ hn hF, h0]
  simp only [zero_add]
  have hφ : ∀ (k : ℕ) {W : Type} [AddCommMonoid W] [Module K W]
      (φ : ((Fin T → Meas K Ω) × K) →ₗ[K] W), φ ((ownDrawLaw G σ r n x₀ k).expect fun p =>
        (σ p.1 p.2).expect (efeStep G see lg T k p.1 p.2)) = (ownDrawLaw G σ r n x₀ k).expect
          fun p => (σ p.1 p.2).expect fun a => φ (efeStep G see lg T k p.1 p.2 a) := by
    intro k W _ _ φ
    simp only [FD.map_expect]
  refine Prod.ext (funext fun τ => ?_) ?_
  · rw [Prod.fst_sum, Finset.sum_apply]
    have h1 : ∀ k, ((ownDrawLaw G σ r n x₀ k).expect fun p =>
        (σ p.1 p.2).expect (efeStep G see lg T k p.1 p.2)).1 τ
          = if (τ : ℕ) = k then (obsAt G σ see r n x₀ k).toFinsupp else 0 := by
      intro k
      refine (hφ k ((LinearMap.proj τ).comp (LinearMap.fst K (Fin T → Meas K Ω) K))).trans ?_
      simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.proj_apply, efeStep]
      split_ifs with h
      · simp only [obsAt, FinDist.toFinsupp_bind, Meas.bind_eq_expect, FinDist.expect_toFinsupp]
      · simp only [expect_const_smul, smul_zero]
    simp only [h1]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 τ.2)]
  · rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    refine (hφ k (LinearMap.snd K (Fin T → Meas K Ω) K)).trans ?_
    simp only [LinearMap.snd_apply, efeStep, Finset.mem_range.1 hk, ite_true]

/-- **the classical expected free energy through expected totals** (plan Section 5.11, "A bridge
between the two"): `classicalEFE` of a closed policy is `efeOf` of the vector of the totals of the
metrics `f_{τ,o}` and `h`.  For every function in the place of the logarithm; no hypothesis on the
length of the play.

* `hG`, `hσ`, `hstep`, `h0`: `G.WF`; `σ.IsPolicyAtDraws G`; `Mind.CountsMoves G r step`; `step x₀ =
  0`
* `hn`: `G.rank x₀ < n`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[CommRing K]`, `[PartialOrder K]`, `[WaitWF D]`: ordered weights and well-formed waiting times
* `[DecidableEq K]`, `[DecidableEq Ω]`: merging equal readings
* `G`: the form, with `hG`: it is well formed
* `σ`: the closed state policy, with `hσ`: it is a policy at the draws
* `see`: the sensor
* `r`: the agent
* `lg`: the logarithm
* `pref`: the preference weights
* `step`: the number of `r`'s moves before a state, with `hstep`: it counts them
* `n`: the horizon of each search for the next draw
* `T`: the number of steps
* `x₀`: the start state, with `h0`: no move of `r` before it, and `hn`: its rank is below `n`

The result is the equation of `classicalEFE G σ see r lg pref n x₀ T` and
`efeOf lg (fun _ => pref) (moveTotal G σ (efeCm G see r lg step T) x₀)`. -/
theorem classicalEFE_eq_efeOf [DecidableEq K] [DecidableEq Ω] (hG : G.WF)
    (hσ : σ.IsPolicyAtDraws G) (see : Sensor S X Ω) (lg : K → K) (pref : Ω → K)
    (hstep : CountsMoves G r step) (n T : ℕ) (x₀ : X) (h0 : step x₀ = 0) (hn : G.rank x₀ < n) :
    classicalEFE G σ see r lg pref n x₀ T
      = efeOf lg (fun _ => pref) (moveTotal G σ (efeCm G see r lg step T) x₀) := by
  have hL : classicalEFE G σ see r lg pref n x₀ T = ∑ k ∈ Finset.range T,
      (riskList lg pref (obsAt G σ see r n x₀ k) + (ownDrawLaw G σ r n x₀ k).expect fun p =>
        (σ p.1 p.2).expect fun a => entList lg (ownObs G see p.1 p.2 a)) := rfl
  rw [hL, moveTotal_efeCm hG hσ see lg hstep n T x₀ h0 hn, efeOf, Finset.sum_add_distrib]
  simp only [riskList_eq, entList_eq]
  rw [Fin.sum_univ_eq_sum_range fun k => riskWith lg pref (obsAt G σ see r n x₀ k).toFinsupp]

end Classical

end Mind
end SafeAgents

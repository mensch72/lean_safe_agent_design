import Trial.Mind.Inference

/-!
# Trial: the occupation measure and linear metrics (for plan task 2.7)

General facts on the occupation measure `occ` of a form with the rank law, used by
`Trial/Mind/InferenceFixed.lean` for the linear value of a fixed procedure.

* `rank_induction`: induction along the moves of a form with the rank law.
* `expect_moveLaw_congr`: the mean over the law of the next move reads its function at moves only.
* `linValue_eq_expect_occ`: a linear metric with weight 1, factor 1 and continuation 0 is the
  occupation measure paired with the mean contribution of the next move.
* `expect_occ_eq`: the flow equation of the occupation measure (last step), for any test function.
* `occ_nonNeg`, `occ_support_inv`: the occupation measure is non-negative, and it charges only
  states of a set that contains the start and is closed under moves.
* `FD.expect_comm`: two means commute.  `add_right_cancel_of_module`: cancellation in a module
  over a ring.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D : Type}

/-- **induction along the moves** of a form with the rank law.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Zero K]`: the weight 0
* `G`: the form
* `hG`: `G` satisfies the rank law
* `P`: the property of states
* `h`: `P` holds at a state if it holds at the landing state of every move from it
* `x`: the state (bound in the result)

The result is `∀ x, P x`. -/
theorem rank_induction [Zero K] (G : EventGameForm S X K D) (hG : G.RankLaw) (P : X → Prop)
    (h : ∀ x, (∀ m, G.IsMove m → m.src = x → P m.dst) → P x) : ∀ x, P x := by
  have key : ∀ n x, G.rank x < n → P x := by
    intro n
    induction n with
    | zero => exact fun x hx => absurd hx (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx
      refine h x fun m hm hs => ih _ ?_
      have := hG m hm
      rw [hs] at this
      omega
  exact fun x => key _ x (Nat.lt_succ_self _)

/-- the mean over the law of the next move reads its function at the moves from the state only.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the form
* `σ`: the state policy
* `hσ`: σ is on the menus
* `x`: the state
* `f`, `g`: the two functions of the move
* `h`: `f` and `g` agree at every move from `x`

The result is the equation of the two means under `G.moveLaw σ x`. -/
theorem expect_moveLaw_congr [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (x : X)
    (f g : Move S X → V) (h : ∀ m, G.IsMove m → m.src = x → f m = g m) :
    (G.moveLaw σ x).expect f = (G.moveLaw σ x).expect g :=
  FinDist.expect_congr _ f g fun p hp hp0 => by
    obtain ⟨hs, hm, -⟩ := G.moveLaw_charges hσ ⟨p.2, hp, hp0⟩
    exact h p.1 hm hs

/-- **a linear metric is the occupation measure paired with the mean contribution of the next
move** (weight 1, factor 1, continuation 0).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the form
* `σ`: the state policy
* `hG`: `G` satisfies the rank law
* `hσ`: σ is on the menus
* `cm`: the contribution of each move
* `x`: the start state

The result is the equation of `G.linValue 1 σ cm 1 0 x` and the mean, under `occ G σ x`, of
`fun y => (G.moveLaw σ y).expect cm`. -/
theorem linValue_eq_expect_occ [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hG : G.RankLaw) (hσ : σ.OnMenu G)
    (cm : Move S X → V) (x : X) :
    G.linValue (fun _ => 1) σ cm (fun _ => 1) (fun _ => 0) x
      = Meas.expect (occ G σ x) fun y => (G.moveLaw σ y).expect cm := by
  revert x
  refine rank_induction G hG _ fun x ih => ?_
  rw [G.linValue_eq hG _ σ hσ, occ_eq G σ hG hσ, Meas.expect_add, Meas.expect_pure]
  simp only [moveLawAt, FD.reweight_one, ite_self, zero_add, one_smul]
  rw [FinDist.expect_add_fun]
  congr 1
  rw [Meas.expect_eq_linearCombination, FD.map_expect]
  exact expect_moveLaw_congr G σ hσ x _ _ fun m hm hs => ih m hm hs

/-- **the flow equation of the occupation measure**: the mean of a test function is its value at
the start plus the mean of its mean after the next move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the form
* `σ`: the state policy
* `hG`: `G` satisfies the rank law
* `hσ`: σ is on the menus
* `k`: the test function
* `x`: the start state

The result is `⟨occ x, k⟩ = k x + ⟨occ x, fun y => (G.moveLaw σ y).expect fun m => k m.dst⟩`. -/
theorem expect_occ_eq [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hG : G.RankLaw) (hσ : σ.OnMenu G)
    (k : X → V) (x : X) :
    Meas.expect (occ G σ x) k
      = k x + Meas.expect (occ G σ x) fun y => (G.moveLaw σ y).expect fun m => k m.dst := by
  revert x
  refine rank_induction G hG _ fun x ih => ?_
  rw [occ_eq G σ hG hσ, Meas.expect_add, Meas.expect_pure, Meas.expect_add, Meas.expect_pure]
  simp only [Meas.expect_eq_linearCombination, FD.map_expect]
  rw [← FinDist.expect_add_fun]
  congr 1
  exact expect_moveLaw_congr G σ hσ x _ _ fun m hm hs => ih m hm hs

/-- **the occupation measure is non-negative** where the laws of the next move are.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `G`: the form
* `σ`: the state policy
* `hG`: `G` satisfies the rank law
* `hσ`: σ is on the menus
* `hm`: the law of the next move is non-negative at every state
* `x`: the start state

The result is `Meas.NonNeg (occ G σ x)`. -/
theorem occ_nonNeg [Semiring K] [PartialOrder K] [IsOrderedRing K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (hG : G.RankLaw) (hσ : σ.OnMenu G)
    (hm : ∀ x, (G.moveLaw σ x).NonNeg) (x : X) : Meas.NonNeg (occ G σ x) := by
  revert x
  refine rank_induction G hG _ fun x ih => ?_
  rw [occ_eq G σ hG hσ, ← FinDist.expect_toFinsupp]
  have h1 : Meas.NonNeg (Meas.pure x : Meas K X) := (Meas.isProb_pure x).1
  have h2 : Meas.NonNeg (Meas.bind (G.moveLaw σ x).toFinsupp fun m => occ G σ m.dst) :=
    Meas.NonNeg.bind (hm x).toFinsupp fun m hms => by
      obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ (FinDist.charges_of_mem_support hms)
      exact ih m hmv hs
  exact (Meas.nonNeg_iff _).2 fun a => by
    rw [Finsupp.add_apply]
    exact add_nonneg ((Meas.nonNeg_iff _).1 h1 a) ((Meas.nonNeg_iff _).1 h2 a)

/-- **the occupation measure charges only states of a set closed under moves** that contains the
start.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `σ`: the state policy
* `hG`: `G` satisfies the rank law
* `hσ`: σ is on the menus
* `I`: the set of states, as a property
* `hI`: every move from a state of `I` lands in `I`
* `x`: the start state
* `hx`: the start is in `I`
* `y`: a state
* `hy`: the occupation measure from `x` has a weight other than 0 at `y`

The result is `I y`. -/
theorem occ_support_inv [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (hG : G.RankLaw) (hσ : σ.OnMenu G) (I : X → Prop)
    (hI : ∀ m, G.IsMove m → I m.src → I m.dst) (x : X) (hx : I x) (y : X)
    (hy : occ G σ x y ≠ 0) : I y := by
  classical
  revert x
  refine rank_induction G hG (fun x => I x → occ G σ x y ≠ 0 → I y) fun x ih hx hy => ?_
  by_contra hc
  apply hy
  have hxy : x ≠ y := fun h => hc (h ▸ hx)
  have hp : (Meas.pure x : Meas K X) y = 0 := by simp [Meas.pure, hxy]
  rw [occ_eq G σ hG hσ, Finsupp.add_apply, hp, zero_add,
    ← Finsupp.lapply_apply (R := K), FD.map_expect,
    expect_moveLaw_congr G σ hσ x _ (fun _ => (0 : K)) fun m hm hs => ?_]
  · simp [FinDist.expect]
  · by_contra h0
    exact hc (ih m hm hs (hI m hm (hs ▸ hx)) h0)

/-- **two means commute**.

* `K`: the weights
* `[CommSemiring K]`: a commutative semiring of weights
* `α`, `β`: the points of the two weighted lists
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `d`, `d'`: the two weighted lists
* `f`: the function of the two points

The result is `d.expect (fun a => d'.expect (f a)) = d'.expect fun b => d.expect fun a => f a b`.
-/
theorem FD.expect_comm [CommSemiring K] {α β V : Type} [AddCommMonoid V] [Module K V]
    (d : FinDist K α) (d' : FinDist K β) (f : α → β → V) :
    d.expect (fun a => d'.expect (f a)) = d'.expect fun b => d.expect fun a => f a b := by
  simp only [← FinDist.expect_toFinsupp, Meas.expect, Finsupp.smul_sum]
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun b _ => Finsupp.sum_congr fun a _ => ?_
  rw [smul_comm]

/-- **cancellation in a module over a ring**: the module is an additive group.

* `K`: the scalars
* `[Ring K]`: the scalars have a negative
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `a`, `b`, `c`: the values
* `h`: `a + c = b + c`

The result is `a = b`. -/
theorem add_right_cancel_of_module [Ring K] {V : Type} [AddCommMonoid V] [Module K V]
    {a b c : V} (h : a + c = b + c) : a = b := by
  have hc : c + (-1 : K) • c = 0 := by
    nth_rewrite 1 [← one_smul K c]
    rw [← add_smul, add_neg_cancel, zero_smul]
  calc a = a + (c + (-1 : K) • c) := by rw [hc, add_zero]
    _ = (a + c) + (-1 : K) • c := (add_assoc _ _ _).symm
    _ = (b + c) + (-1 : K) • c := by rw [h]
    _ = b + (c + (-1 : K) • c) := add_assoc _ _ _
    _ = b := by rw [hc, add_zero]

end Mind
end SafeAgents

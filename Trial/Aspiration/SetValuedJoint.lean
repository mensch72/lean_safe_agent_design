import Trial.Aspiration.SetValuedMarkov

/-!
# Trial: one state policy for a joint feasible point (plan task 9.2)

The second half of the proof of Lemma 1 (`Trial/Aspiration/SetValuedLemma1.lean`).  A point of the
feasibility set is made of separate choices at every occurrence of a state, while a state policy
makes one choice for all of them.  For non-negative factors the choices can be averaged:

* `moveLaw_expect`, `freeValue_eq_moveLaw`, `updateGroup_atDraws`: one step written with the law
  of one move.
* `exists_step_of_mem_feas`: a feasible point is one step under a state policy, with feasible points
  at the landing states.
* `exists_freeValue_eq`: for a weighted list of states with non-negative weights and a feasible
  point at each of them, there is **one** state policy of the free movers whose values have the
  same weighted sum.  The induction is on a bound of the ranks: the states of the highest rank are
  expanded by one step; the points at equal landing states are merged by convexity (here `κ ≥ 0`
  enters); the pending moves of the expanded states are drawn by no other state
  (`SourceDetermined`), so their laws can be set afterwards.
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V : Type}

namespace SetSpec

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] {G : EventGameForm S X K D}
  (P : SetSpec G V)

omit [LinearOrder K] in
/-- the expectation under the law of one move, stage by stage.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[AddCommGroup V]`, `[Module K V]`: the field of the weights and the vector space
* `G`: the event game form
* `π`: the state policy of all movers
* `x`: the source state
* `g`: the integrand, a function of the move

The result is the equality of `(G.moveLaw π x).expect g` with the iterated expectation over the
draws, the actions and the landing states. -/
theorem moveLaw_expect (π : StatePolicy S X K) (x : X) (g : Move S X → V) :
    (G.moveLaw π x).expect g = (G.pre x).expect fun p => (π p.1 p.2).expect fun a =>
      (G.land p.1 p.2 a).expect fun x' => g ⟨x, p.1, p.2, a, x'⟩ := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]

/-- the defining equation of the value of a state policy, with the law of one move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion
* `contV`: the continuation value at terminal states
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `τ`: the state policy of the free movers
* `hτ`: the hypothesis that `τ` is on the menus of `G`
* `x`: the state

The result is: the value at `x` is the continuation value (at a terminal state; `0` elsewhere)
plus the expectation of `cm m + κ m • value m.dst` over the moves `m` from `x`. -/
theorem freeValue_eq_moveLaw (contV : X → V) (hG : G.RankLaw) (hσ : P.σ.OnMenu G)
    (τ : StatePolicy S X K) (hτ : τ.OnMenu G) (x : X) :
    P.freeValue contV τ x = (if G.isTerminal x then contV x else 0)
      + (G.moveLaw (P.σ.updateGroup P.free τ) x).expect fun m =>
          P.cm m + P.κ m • P.freeValue contV τ m.dst := by
  rw [P.freeValue_eq contV hG hσ τ hτ x, moveLaw_expect]
  simp only [StatePolicy.updateGroup, ite_apply]

omit [AddCommGroup V] [Module K V] in
/-- a policy at the draws for the free movers and one for the others give a policy at the draws.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`: the ordered field of the weights
* `G`: the event game form
* `σ`, `τ`: the policies of the other movers and of the group
* `g`: the group of movers
* `hσ`, `hτ`: the hypotheses that both are policies at the draws of `G`

The result is `(σ.updateGroup g τ).IsPolicyAtDraws G`. -/
theorem updateGroup_atDraws {σ τ : StatePolicy S X K} (g : S.M → Bool)
    (hσ : σ.IsPolicyAtDraws G) (hτ : τ.IsPolicyAtDraws G) :
    (σ.updateGroup g τ).IsPolicyAtDraws G := by
  refine ⟨updateGroup_onMenu g hσ.onMenu hτ.onMenu, fun x p hp hne => ?_⟩
  simp only [StatePolicy.updateGroup]
  split_ifs
  · exact hτ.prob x p hp hne
  · exact hσ.prob x p hp hne

/-- **a feasible point is one step under a state policy**, with feasible points at the landing
states (from the completeness of history-dependent policies, `exists_hist_value_eq`: the policy
after the empty history, and the values after one move).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `P`: the data of the recursion
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `x`: the state
* `u`: the point
* `hu`: the hypothesis `u ∈ P.feas x`

The result is a policy `ρ` at the draws and a vector `v m ∈ P.feas m.dst` for every move `m`, such
that `u` is the continuation value (at a terminal state; `0` elsewhere) plus the expectation of
`cm m + κ m • v m` over the moves from `x`, with `ρ` at the free movers' moves. -/
theorem exists_step_of_mem_feas [IsStrictOrderedRing K] [WaitWF D] (hG : G.WF)
    (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V) (hcont : ∀ x, P.cont x = {contV x}) (x : X)
    (u : V) (hu : u ∈ P.feas x) :
    ∃ (ρ : StatePolicy S X K) (v : Move S X → V), ρ.IsPolicyAtDraws G ∧
      (∀ m, v m ∈ P.feas m.dst) ∧
      u = (if G.isTerminal x then contV x else 0)
        + (G.moveLaw (P.σ.updateGroup P.free ρ) x).expect fun m => P.cm m + P.κ m • v m := by
  obtain ⟨pol, hpol, hval⟩ := exists_hist_value_eq hG P hσ contV hcont x x [] u hu
  refine ⟨pol [], fun m => (AspRule.ofHistory x (fun _ => (Set.univ : Set V)) pol).value P contV
    (m.dst, [m]), hpol [], fun m => hist_value_mem_feas hG P hσ contV hcont x pol hpol _ _, ?_⟩
  rw [← hval, hist_value_eq P contV hG.rank_lt hσ.onMenu x pol (fun h => (hpol h).onMenu) x [],
    moveLaw_expect]
  simp only [StatePolicy.updateGroup, ite_apply]
  rfl

/-- **one state policy for a joint feasible point**: a weighted sum, with non-negative weights, of
feasible points at finitely many states is the weighted sum of the values of one state policy of
the free movers, if the factors are non-negative and the pre-event states determine the source.

* `n`: the bound on the rank
* `d`: an element of `FinDist K X`
* `f`: a value for each state
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `P`: the data of the recursion
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `hκ`: the hypothesis that every factor `P.κ m` is `≥ 0`
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `hsrc`: the hypothesis that the pre-event state of a move determines its source

The result is, for every bound `n`, every list `d` of states with non-negative weights whose
charged states have rank below `n`, and every `f` with `f x ∈ P.feas x` at the charged states, a
policy `τ` of `G` with `d.expect f = d.expect (P.freeValue contV τ)`. -/
theorem exists_freeValue_eq [IsStrictOrderedRing K] [WaitWF D] (hG : G.WF)
    (hσ : P.σ.IsPolicyAtDraws G) (hκ : ∀ m, 0 ≤ P.κ m) (contV : X → V)
    (hcont : ∀ x, P.cont x = {contV x}) (hsrc : SourceDetermined G) :
    ∀ (n : ℕ) (d : FinDist K X) (f : X → V), d.NonNeg → (∀ x, d.Charges x → G.rank x < n) →
      (∀ x, d.Charges x → f x ∈ P.feas x) →
      ∃ τ : StatePolicy S X K, τ.IsPolicy G ∧ d.expect f = d.expect (P.freeValue contV τ) := by
  classical
  have hconv : ∀ x, Convex K (P.feas x) :=
    P.feas_convex hG.rank_lt hσ.onMenu fun x => by rw [hcont]; exact convex_singleton _
  have hfst : StatePolicy.IsPolicy (G.lift (Profile.first : Profile S K)) G :=
    ⟨fun e y a ha => Profile.first_isPolicy.onMenu e _ a ha,
      fun e y hne => Profile.first_isPolicy.prob e _ hne⟩
  intro n
  induction n with
  | zero =>
    intro d f _ hr _
    exact ⟨_, hfst, expect_congr_of_charges _ _ _ fun x hx => absurd (hr x hx) (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro d f hd hr hf
    -- one step at every charged state
    have hex : ∀ x, ∃ (ρ : StatePolicy S X K) (v : Move S X → V), d.Charges x →
        ρ.IsPolicyAtDraws G ∧ (∀ m, v m ∈ P.feas m.dst) ∧
        f x = (if G.isTerminal x then contV x else 0)
          + (G.moveLaw (P.σ.updateGroup P.free ρ) x).expect fun m => P.cm m + P.κ m • v m := by
      intro x
      by_cases hx : d.Charges x
      · obtain ⟨ρ, v, h⟩ := P.exists_step_of_mem_feas hG hσ contV hcont x (f x) (hf x hx)
        exact ⟨ρ, v, fun _ => h⟩
      · exact ⟨P.σ, fun _ => 0, fun h => absurd h hx⟩
    choose ρ v hρ using hex
    -- the states of rank `n` are replaced by the moves from them, the others are kept
    let k : X → FinDist K (X ⊕ Move S X) := fun x =>
      if G.rank x = n then (G.moveLawAt P.κ (P.σ.updateGroup P.free (ρ x)) x).map Sum.inr
      else FinDist.pure (Sum.inl x)
    let pt : X ⊕ Move S X → V := Sum.elim f fun m => v m.src m
    let ed : X ⊕ Move S X → X := Sum.elim id Move.dst
    have hπ : ∀ x, d.Charges x → (P.σ.updateGroup P.free (ρ x)).IsPolicyAtDraws G := fun x hx =>
      updateGroup_atDraws P.free hσ (hρ x hx).1
    have hch : ∀ z, (d.bind k).Charges z → pt z ∈ P.feas (ed z) ∧ G.rank (ed z) < n := by
      intro z hz
      obtain ⟨x, hx, hz'⟩ := FinDist.Charges.of_bind hz
      simp only [k] at hz'
      split_ifs at hz' with hxn
      · obtain ⟨m, hm, rfl⟩ := FinDist.charges_map_iff.1 hz'
        obtain ⟨hsrc', hmv, -⟩ := G.moveLawAt_charges (hπ x hx).onMenu hm
        refine ⟨(hρ m.src (hsrc' ▸ hx)).2.1 m, ?_⟩
        have := hG.rank_lt m hmv
        rw [hsrc', hxn] at this
        exact this
      · rw [FinDist.Charges.of_pure hz']
        exact ⟨hf x hx, lt_of_le_of_ne (Nat.lt_succ_iff.1 (hr x hx)) hxn⟩
    have hnn : ((d.bind k).map ed).NonNeg := by
      intro p hp
      obtain ⟨p', hp', rfl⟩ := FinDist.mem_entries_map.1 hp
      obtain ⟨p1, hp1, p2, hp2, rfl⟩ := FinDist.mem_entries_bind.1 hp'
      by_cases h0 : p1.2 = 0
      · simp [h0]
      · have hx : d.Charges p1.1 := ⟨p1.2, hp1, h0⟩
        refine mul_nonneg (hd p1 hp1) ?_
        simp only [k] at hp2
        split_ifs at hp2
        · obtain ⟨q, hq, rfl⟩ := FinDist.mem_entries_map.1 hp2
          obtain ⟨q', hq', rfl⟩ := FinDist.mem_entries_reweight.1 hq
          exact mul_nonneg ((G.moveLaw_isSubProb hG (hπ _ hx) p1.1).1 q' hq') (hκ _)
        · simp only [FinDist.pure, List.mem_singleton] at hp2
          rw [hp2]
          exact zero_le_one
    -- the points at equal states are merged, and the induction hypothesis gives one policy
    have hmem : (d.bind k).expect pt ∈ ((d.bind k).map ed).setSum P.feas := by
      rw [setSum_map]
      exact expect_mem_setSum _ _ _ fun z hz => (hch z hz).1
    obtain ⟨f', hf', he⟩ := exists_expect_eq_of_mem_setSum _ hnn P.feas (fun x _ => hconv x) hmem
    obtain ⟨τ, hτ, hval⟩ := ih _ f' hnn (fun x hx => by
      obtain ⟨z, hz, rfl⟩ := FinDist.charges_map_iff.1 hx
      exact (hch z hz).2) hf'
    rw [he, FinDist.expect_map] at hval
    -- at the pending moves of the expanded states the laws of the step are put in
    let τ' : StatePolicy S X K := fun e y =>
      if h : ∃ x, d.Charges x ∧ G.rank x = n ∧ (G.pre x).Charges (e, y) then ρ h.choose e y
      else τ e y
    have hτρ : ∀ x, d.Charges x → G.rank x = n → ∀ p, (G.pre x).Charges p →
        τ' p.1 p.2 = ρ x p.1 p.2 := by
      intro x hx hxn p hp
      have h : ∃ x, d.Charges x ∧ G.rank x = n ∧ (G.pre x).Charges (p.1, p.2) := ⟨x, hx, hxn, hp⟩
      simp only [τ', h, dite_true]
      rw [source_unique hG hsrc h.choose_spec.2.2 hp]
    have hττ : ∀ z p, G.rank z < n → (G.pre z).Charges p → τ' p.1 p.2 = τ p.1 p.2 := by
      intro z p hz hp
      have h : ¬ ∃ x, d.Charges x ∧ G.rank x = n ∧ (G.pre x).Charges (p.1, p.2) := by
        rintro ⟨x, -, hxn, hp'⟩
        rw [source_unique hG hsrc hp hp', hxn] at hz
        exact lt_irrefl _ hz
      simp only [τ', h, dite_false]
    have hτ' : τ'.IsPolicy G := by
      constructor
      · intro e y a ha
        simp only [τ'] at ha
        split_ifs at ha with h
        · exact (hρ _ h.choose_spec.1).1.onMenu e y a ha
        · exact hτ.onMenu e y a ha
      · intro e y hne
        simp only [τ']
        split_ifs with h
        · exact (hρ _ h.choose_spec.1).1.prob _ (e, y) h.choose_spec.2.2 hne
        · exact hτ.prob e y hne
    refine ⟨τ', hτ', ?_⟩
    -- both sides are the same constants plus the same weighted sum over the kept states and moves
    let C : X → V := fun x => if G.rank x = n then (if G.isTerminal x then contV x else 0)
      + (G.moveLaw (P.σ.updateGroup P.free (ρ x)) x).expect P.cm else 0
    have h1 : ∀ x, d.Charges x → f x = C x + (k x).expect pt := by
      intro x hx
      by_cases hxn : G.rank x = n
      · simp only [C, k, ite_eq_left hxn]
        rw [(hρ x hx).2.2, FinDist.expect_add_fun, ← add_assoc, FinDist.expect_map,
          EventGameForm.moveLawAt, FinDist.expect_reweight]
        congr 1
        refine expect_congr_of_charges _ _ _ fun m hm => ?_
        rw [← (G.moveLaw_charges (hπ x hx).onMenu hm).1]
        rfl
      · simp only [C, k, ite_eq_right hxn, FinDist.expect_pure, zero_add]
        rfl
    have h2 : ∀ x, d.Charges x → P.freeValue contV τ' x
        = C x + (k x).expect fun z => P.freeValue contV τ (ed z) := by
      intro x hx
      have hlow : ∀ x', G.rank x' < n → P.freeValue contV τ' x' = P.freeValue contV τ x' :=
        P.freeValue_congr contV hG.rank_lt hσ.onMenu hτ'.onMenu hτ.onMenu n hττ
      by_cases hxn : G.rank x = n
      · simp only [C, k, ite_eq_left hxn]
        rw [P.freeValue_eq_moveLaw contV hG.rank_lt hσ.onMenu τ' hτ'.onMenu x, add_assoc,
          FinDist.expect_map, EventGameForm.moveLawAt, FinDist.expect_reweight,
          ← FinDist.expect_add_fun, moveLaw_expect, moveLaw_expect]
        congr 1
        refine expect_congr_of_charges _ _ _ fun p hp => ?_
        have hlaw : P.σ.updateGroup P.free τ' p.1 p.2 = P.σ.updateGroup P.free (ρ x) p.1 p.2 := by
          simp only [StatePolicy.updateGroup, ite_apply, hτρ x hx hxn p hp]
        rw [hlaw]
        refine expect_congr_of_charges _ _ _ fun a ha =>
          expect_congr_of_charges _ _ _ fun x' hx' => ?_
        have hlt : G.rank x' < G.rank x :=
          hG.rank_lt ⟨x, p.1, p.2, a, x'⟩ ⟨hp, (hπ x hx).onMenu _ _ a ha, hx'⟩
        rw [hlow x' (hxn ▸ hlt)]
        rfl
      · simp only [C, k, ite_eq_right hxn, FinDist.expect_pure, zero_add]
        exact hlow x (lt_of_le_of_ne (Nat.lt_succ_iff.1 (hr x hx)) hxn)
    rw [expect_congr_of_charges d _ _ h1, expect_congr_of_charges d _ _ h2,
      FinDist.expect_add_fun, FinDist.expect_add_fun, ← FinDist.expect_bind,
      ← FinDist.expect_bind, hval]

end SetSpec

end Aspiration

end SafeAgents

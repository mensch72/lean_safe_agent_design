import Trial.Models.ReorderChain

/-!
# Trial: models that differ by swapped pairs, and their waypoint chains (plan task 4.4)

Two models on the same states that differ by swaps on a set `C` of common states (`IsSwapOn`): at
each state of `C` they take the same step (`IsSameStepAt`) or differ by a swapped pair
(`IsSwapAt`), and are back in `C` afterwards.  The middle states of a pair need not be in `C`:
there the two models are in different places.

By induction on the rank, every linear metric that reads the model at its waypoints only
(`waypointValue`) agrees on `C` (`IsSwapOn.waypointValue_eq`).  The next-waypoint kernel is the
case `r = δ`, `k = 0`, so the kernels agree on `C` and `C` is closed under them; hence the laws of
the waypoint chain agree (`IsSwapOn.waypointChain_eq`, `IsSwapOn.waypointPath_eq`).  The hypothesis
`hcont` of `IsSwapAt.nextWaypointAt_eq` is not needed here: it is the induction hypothesis at the
landing states, whose rank is smaller.  The case of one swapped pair is
`IsSwapAt.waypointChain_eq`.

No invariance is claimed for responsibility (plan 4.4; ruling 53).
-/

namespace SafeAgents

namespace EventGameForm

variable {S : GameSig} {X K V : Type}

/-! ### Linear metrics that read the model at its waypoints only -/

section Value

variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- **A linear metric that reads the model at its waypoints only**: a waypoint move contributes
`r` of its landing state and passes on the value there with the factor `k` of that state; a hidden
sub-move contributes nothing and passes on the value unchanged; terminal states contribute `cont`.
In a formula `V(x) = 1[x terminal] cont(x) + ∑_m P(m) w(m) (wp(m) ? r(z) + k(z) V(z) : V(z))` with
`z` the landing state of `m`.  It is the library's `linValue` with such contributions and factors;
the next-waypoint kernel has this form (`nextWaypointAt_eq_waypointValue`).

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `w`: the weight of each move
* `σ`: the state policy
* `r`: the contribution of a waypoint, by its state
* `k`: the factor on the value of a waypoint, by its state
* `cont`: the continuation value at terminal states

The result is the value function, from the states to `V`. -/
noncomputable def waypointValue (G : EventGameForm S X K) (w : Move S X → K)
    (σ : StatePolicy S X K) (r : X → V) (k : X → K) (cont : X → V) : X → V :=
  G.linValue w σ (fun m => if G.wp m.e m.y then r m.dst else 0)
    (fun m => if G.wp m.e m.y then k m.dst else 1) cont

/-- the defining equation of a linear metric that reads the model at its waypoints only

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `hG`: every move lowers the rank
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: it charges only actions of the menus
* `r`, `k`, `cont`: the contribution and the factor of a waypoint, the value at terminal states
* `x`: the state

The result is `V(x) = 1[x terminal] cont(x) + E_m[wp(m) ? r(z) + k(z) • V(z) : V(z)]`, the move `m`
drawn from `moveLawAt w σ x`, with `z = m.dst`. -/
theorem waypointValue_eq (G : EventGameForm S X K) (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (r : X → V) (k : X → K) (cont : X → V) (x : X) :
    G.waypointValue w σ r k cont x
      = (if G.isTerminal x then cont x else 0) + (G.moveLawAt w σ x).expect fun m =>
          if G.wp m.e m.y then r m.dst + k m.dst • G.waypointValue w σ r k cont m.dst
          else G.waypointValue w σ r k cont m.dst := by
  unfold waypointValue
  rw [G.linValue_eq hG w σ hσ]
  congr 2
  funext m
  split_ifs <;> simp

/-- the next-waypoint kernel is the linear metric with the point mass as contribution and no
continuation

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the scalars form a semiring
* `G`, `w`, `σ`: the event game form, the weight of each move and the state policy

The result is `G.nextWaypointAt w σ = G.waypointValue w σ δ 0 0`. -/
theorem nextWaypointAt_eq_waypointValue (G : EventGameForm S X K) (w : Move S X → K)
    (σ : StatePolicy S X K) :
    G.nextWaypointAt w σ = G.waypointValue w σ Meas.pure (fun _ => 0) (fun _ => 0) := rfl

/-- an expectation under the next-waypoint kernel is the linear metric without continuation

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `hG`: every move lowers the rank
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: it charges only actions of the menus
* `f`: the integrand
* `x`: the state

The result is `(G.nextWaypointAt w σ x).expect f = G.waypointValue w σ f 0 0 x`. -/
theorem expect_nextWaypointAt (G : EventGameForm S X K) (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (f : X → V) (x : X) :
    (G.nextWaypointAt w σ x).expect f
      = G.waypointValue w σ f (fun _ => 0) (fun _ => 0) x := by
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rw [G.nextWaypointAt_eq hG w σ hσ x, G.waypointValue_eq hG w σ hσ]
    simp only [ite_self, zero_add, zero_smul, add_zero]
    rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp, ← Meas.bind_eq_expect,
      Meas.expect_bind]
    apply Meas.expect_congr
    intro m hm
    have hmove := G.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
    have hlt := hG m hmove.2.1
    rw [hmove.1, hN] at hlt
    split_ifs
    · simp
    · exact ih _ hlt _ rfl

end Value

/-! ### Two models that take the same step at a state -/

section SameStep

variable [Semiring K]

/-- **two models take the same step at `x`**: they agree on whether `x` is terminal, the weighted
law of one move from `x` is the same, and so are the waypoint flags of the moves it charges.  This
is less than equality of the data at `x` (`IsSameStepAt.of_data`).

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the sums and products of weights
* `G`, `G'`: the two event game forms
* `σ`, `σ'`: their state policies
* `w`, `w'`: their weights of moves
* `x`: the state

The result is the proposition that the three clauses below hold. -/
structure IsSameStepAt (G G' : EventGameForm S X K) (σ σ' : StatePolicy S X K)
    (w w' : Move S X → K) (x : X) : Prop where
  /-- `x` is terminal in both models or in neither -/
  term : G.isTerminal x = G'.isTerminal x
  /-- the weighted laws of one move from `x` are the same measure -/
  law : (G.moveLawAt w σ x).toFinsupp = (G'.moveLawAt w' σ' x).toFinsupp
  /-- the moves that are charged have the same waypoint flag -/
  wp : ∀ m ∈ (G.moveLawAt w σ x).toFinsupp.support, G.wp m.e m.y = G'.wp m.e m.y

variable {G G' : EventGameForm S X K} {σ σ' : StatePolicy S X K} {w w' : Move S X → K} {x : X}

/-- **equality of the data at `x` gives the same step at `x`**: the same draw of the event, and at
the pairs `(e, y)` it charges the same policy, landing laws, flags and weights

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the sums and products of weights
* `G`, `G'`: the two event game forms
* `σ`, `σ'`: their state policies
* `w`, `w'`: their weights of moves
* `x`: the state
* `hpre`: the draws at `x` are the same
* `hσ`, `hland`, `hwp`, `hw`: at a charged pair `(e, y)` the policies, the landing laws, the flags
  and the weights of the moves from `x` are the same

The result is `IsSameStepAt G G' σ σ' w w' x`. -/
theorem IsSameStepAt.of_data (hpre : G.pre x = G'.pre x)
    (hσ : ∀ e y, (G.pre x).Charges (e, y) → σ e y = σ' e y)
    (hland : ∀ e y a, (G.pre x).Charges (e, y) → G.land e y a = G'.land e y a)
    (hwp : ∀ e y, (G.pre x).Charges (e, y) → G.wp e y = G'.wp e y)
    (hw : ∀ e y a x', (G.pre x).Charges (e, y) → w ⟨x, e, y, a, x'⟩ = w' ⟨x, e, y, a, x'⟩) :
    IsSameStepAt G G' σ σ' w w' x where
  term := by simp only [isTerminal, hpre]
  law := by
    unfold FinDist.toFinsupp
    simp only [moveLawAt, moveLaw, FinDist.expect_reweight, FinDist.expect_bind,
      FinDist.expect_map]
    rw [← hpre]
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    have hc : (G.pre x).Charges (p.1.1, p.1.2) := ⟨p.2, hp, hp0⟩
    simp only [hσ _ _ hc, hland _ _ _ hc, hw _ _ _ _ hc]
  wp := by
    intro m hm
    obtain ⟨p, hp, h1⟩ := FinDist.Charges.of_bind
      (FinDist.charges_reweight (FinDist.charges_of_mem_support hm))
    obtain ⟨a, _, h2⟩ := FinDist.Charges.of_bind h1
    obtain ⟨x', _, rfl⟩ := FinDist.charges_map_iff.1 h2
    exact hwp _ _ hp

end SameStep

/-! ### Two models that differ by swapped pairs on a set of common states -/

section Swap

variable [CommSemiring K]

/-- **`G'` arises from `G` by swaps of adjacent sub-moves on the set `C` of common states** (a
relation between models with their policies and weights; ruling 107).  At each state of `C` one of
two things holds: both models take the same step and land in `C`; or the two models differ there by
a swapped pair (`IsSwapAt`) and are back in `C` after the pair.  `C` need not contain the middle
states of a pair, where the two models are in different places; typically it is the set of all other
states.  The pair may start at a waypoint or at a hidden state inside an event.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states
* `G`, `G'`: the two event game forms
* `σ`, `σ'`: their state policies
* `w`, `w'`: their weights of moves

The result is the proposition that this holds at every state of `C`. -/
def IsSwapOn (C : X → Prop) (G G' : EventGameForm S X K) (σ σ' : StatePolicy S X K)
    (w w' : Move S X → K) : Prop :=
  ∀ x, C x →
    (IsSameStepAt G G' σ σ' w w' x ∧
      ∀ m ∈ (G.moveLawAt w σ x).toFinsupp.support, C m.dst) ∨
    ∃ d : SwapData S X K, IsSwapAt G G' σ σ' w w' x d ∧
      ∀ a₁ a₂, (σ d.e₁ x).Charges a₁ → (σ' d.e₂ x).Charges a₂ →
        ∀ x', (d.L a₁ a₂).Charges x' → C x'

variable {G G' : EventGameForm S X K} {σ σ' : StatePolicy S X K} {w w' : Move S X → K}

/-- the landing states of a pair have a smaller rank than the state where it starts

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `z`, `d`: the state where the pair starts and the data of the swap
* `hG`: every move of `G` lowers the rank
* `hσ`: `σ` charges only actions of the menus
* `h`: the swap relation
* `a₁`, `a₂`, `ha₁`, `ha₂`: actions charged by the two policies
* `x'`, `hx'`: a landing state charged after them

The result is `G.rank x' < G.rank z`. -/
theorem IsSwapAt.rank_lt {z : X} {d : SwapData S X K} (hG : G.RankLaw) (hσ : σ.OnMenu G)
    (h : IsSwapAt G G' σ σ' w w' z d) {a₁ a₂ : S.A} (ha₁ : (σ d.e₁ z).Charges a₁)
    (ha₂ : (σ' d.e₂ z).Charges a₂) {x' : X} (hx' : (d.L a₁ a₂).Charges x') :
    G.rank x' < G.rank z := by
  obtain ⟨c, hc, hc0⟩ := hx'
  have : Nontrivial K := ⟨⟨c, 0, hc0⟩⟩
  have h1 := hG ⟨z, d.e₁, z, a₁, d.mid₁ a₁⟩
    ⟨by rw [h.pre]; exact FinDist.charges_pure _, hσ _ _ _ ha₁,
      by rw [h.land₁]; exact FinDist.charges_pure _⟩
  have h2 := hG ⟨d.mid₁ a₁, d.e₂, d.mid₁ a₁, a₂, x'⟩
    ⟨by rw [h.pre₂]; exact FinDist.charges_pure _, hσ _ _ _ (by rw [h.pol₂]; exact ha₂),
      by rw [h.land₂]; exact ⟨c, hc, hc0⟩⟩
  exact lt_trans h2 h1

variable [AddCommMonoid V] [Module K V]

/-- **a swapped pair leaves a linear metric that reads the model at its waypoints only unchanged**
at the state where the pair starts, if the two metrics agree at the landing states of the pair

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `z`, `d`: the state where the pair starts and the data of the swap
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the swap relation
* `r`, `r'`, `k`, `k'`, `cont`, `cont'`: the contributions and factors of a waypoint and the values
  at terminal states, for the two models
* `hland`: they and the two metrics agree at the landing states charged after the pair

The result is that the two metrics agree at `z`. -/
theorem IsSwapAt.waypointValue_eq {z : X} {d : SwapData S X K} (hG : G.RankLaw)
    (hG' : G'.RankLaw) (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (h : IsSwapAt G G' σ σ' w w' z d)
    {r r' : X → V} {k k' : X → K} {cont cont' : X → V}
    (hland : ∀ a₁ a₂, (σ d.e₁ z).Charges a₁ → (σ' d.e₂ z).Charges a₂ →
      ∀ x', (d.L a₁ a₂).Charges x' → r x' = r' x' ∧ k x' = k' x' ∧
        G.waypointValue w σ r k cont x' = G'.waypointValue w' σ' r' k' cont' x') :
    G.waypointValue w σ r k cont z = G'.waypointValue w' σ' r' k' cont' z := by
  have hz : G.isTerminal z = false := by simp [isTerminal, h.pre, FinDist.pure]
  have hz' : G'.isTerminal z = false := by simp [isTerminal, h.pre', FinDist.pure]
  have hm₁ : ∀ a₁, G.isTerminal (d.mid₁ a₁) = false := fun a₁ => by
    simp [isTerminal, h.pre₂, FinDist.pure]
  have hm₂ : ∀ a₂, G'.isTerminal (d.mid₂ a₂) = false := fun a₂ => by
    simp [isTerminal, h.pre₂', FinDist.pure]
  have h2 : ∀ a₁, G.waypointValue w σ r k cont (d.mid₁ a₁)
      = (σ' d.e₂ z).expect fun a₂ => (d.L a₁ a₂).expect fun x' =>
          w ⟨d.mid₁ a₁, d.e₂, d.mid₁ a₁, a₂, x'⟩ •
            (if d.last = true then r x' + k x' • G.waypointValue w σ r k cont x'
              else G.waypointValue w σ r k cont x') := by
    intro a₁
    rw [G.waypointValue_eq hG w σ hσ r k cont (d.mid₁ a₁), hm₁]
    simp only [moveLawAt, moveLaw, h.pre₂, h.land₂, h.wp₂, h.pol₂, FinDist.expect_reweight,
      FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_map, Bool.false_eq_true,
      ite_false, zero_add]
  have h2' : ∀ a₂, G'.waypointValue w' σ' r' k' cont' (d.mid₂ a₂)
      = (σ d.e₁ z).expect fun a₁ => (d.L a₁ a₂).expect fun x' =>
          w' ⟨d.mid₂ a₂, d.e₁, d.mid₂ a₂, a₁, x'⟩ •
            (if d.last = true then r' x' + k' x' • G'.waypointValue w' σ' r' k' cont' x'
              else G'.waypointValue w' σ' r' k' cont' x') := by
    intro a₂
    rw [G'.waypointValue_eq hG' w' σ' hσ' r' k' cont' (d.mid₂ a₂), hm₂]
    simp only [moveLawAt, moveLaw, h.pre₂', h.land₂', h.wp₂', h.pol₁, FinDist.expect_reweight,
      FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_map, Bool.false_eq_true,
      ite_false, zero_add]
  rw [G.waypointValue_eq hG w σ hσ r k cont z, G'.waypointValue_eq hG' w' σ' hσ' r' k' cont' z,
    hz, hz']
  simp only [moveLawAt, moveLaw, h.pre, h.land₁, h.wp₁, h.pre', h.land₁', h.wp₁',
    FinDist.expect_reweight, FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_map,
    Bool.false_eq_true, ite_false, zero_add, h2, h2', FinDist.smul_expect, smul_smul]
  rw [FinDist.expect_comm]
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => FinDist.expect_congr _ _ _ fun q hq hq0 =>
    FinDist.expect_congr _ _ _ fun x hx hx0 => ?_
  obtain ⟨e1, e2, e3⟩ := hland q.1 p.1 ⟨q.2, hq, hq0⟩ ⟨p.2, hp, hp0⟩ x.1 ⟨x.2, hx, hx0⟩
  rw [h.weight, e1, e2, e3]

/-- **invariance of the linear metrics that read the model at its waypoints only**: two models that
differ by swaps on `C` give the same value at every state of `C`.  The contributions, the factors
and the terminal values need to agree on `C` only.

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `C`: the set of common states
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the models differ by swaps on `C`
* `r`, `r'`, `k`, `k'`, `cont`, `cont'`: the contributions and factors of a waypoint and the values
  at terminal states, for the two models
* `hr`, `hk`, `hc`: they agree on `C`
* `x`, `hx`: a state of `C`

The result is `G.waypointValue w σ r k cont x = G'.waypointValue w' σ' r' k' cont' x`. -/
theorem IsSwapOn.waypointValue_eq {C : X → Prop} (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (h : IsSwapOn C G G' σ σ' w w')
    {r r' : X → V} {k k' : X → K} {cont cont' : X → V} (hr : ∀ x, C x → r x = r' x)
    (hk : ∀ x, C x → k x = k' x) (hc : ∀ x, C x → cont x = cont' x) {x : X} (hx : C x) :
    G.waypointValue w σ r k cont x = G'.waypointValue w' σ' r' k' cont' x := by
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rcases h x hx with ⟨hs, hland⟩ | ⟨d, hd, hland⟩
    · rw [G.waypointValue_eq hG w σ hσ, G'.waypointValue_eq hG' w' σ' hσ', hs.term, hc x hx]
      congr 1
      rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp, ← hs.law]
      apply Meas.expect_congr
      intro m hm
      have hmove := G.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
      have hlt := hG m hmove.2.1
      rw [hmove.1, hN] at hlt
      rw [hs.wp m hm, hr _ (hland m hm), hk _ (hland m hm), ih _ hlt (hland m hm) rfl]
    · refine hd.waypointValue_eq hG hG' hσ hσ' fun a₁ a₂ ha₁ ha₂ x' hx' => ?_
      have hC := hland a₁ a₂ ha₁ ha₂ x' hx'
      exact ⟨hr _ hC, hk _ hC, ih _ (hN ▸ hd.rank_lt hG hσ ha₁ ha₂ hx') hC rfl⟩

/-! ### The waypoint chains of two models that differ by swaps -/

omit [AddCommMonoid V] [Module K V] in
/-- **the next-waypoint kernels of two models that differ by swaps on `C` agree on `C`**

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the models differ by swaps on `C`
* `x`, `hx`: a state of `C`

The result is `G.nextWaypointAt w σ x = G'.nextWaypointAt w' σ' x`. -/
theorem IsSwapOn.nextWaypointAt_eq {C : X → Prop} (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (h : IsSwapOn C G G' σ σ' w w') {x : X} (hx : C x) :
    G.nextWaypointAt w σ x = G'.nextWaypointAt w' σ' x := by
  rw [G.nextWaypointAt_eq_waypointValue, G'.nextWaypointAt_eq_waypointValue]
  exact h.waypointValue_eq (V := Meas K X) (r := Meas.pure) (r' := Meas.pure)
    (k := fun _ => 0) (k' := fun _ => 0) (cont := fun _ => 0) (cont' := fun _ => 0)
    hG hG' hσ hσ' (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hx

omit [AddCommMonoid V] [Module K V] in
/-- the set of common states is closed under the next-waypoint kernel: the waypoints that follow a
common state are common states

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the models differ by swaps on `C`

The result is `G.WaypointClosed w σ C`. -/
theorem IsSwapOn.waypointClosed {C : X → Prop} (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (h : IsSwapOn C G G' σ σ' w w') :
    G.WaypointClosed w σ C := by
  classical
  intro x hx y hy
  by_contra hCy
  have h1 : G.nextWaypointAt w σ x
      = (G'.nextWaypointAt w' σ' x).expect fun z => if C z then Meas.pure z else 0 := by
    rw [G'.expect_nextWaypointAt hG' w' σ' hσ', G.nextWaypointAt_eq_waypointValue]
    exact h.waypointValue_eq (V := Meas K X) (r := Meas.pure)
      (r' := fun z => if C z then Meas.pure z else 0) (k := fun _ => 0) (k' := fun _ => 0)
      (cont := fun _ => 0) (cont' := fun _ => 0) hG hG' hσ hσ' (fun z hz => by simp [hz])
      (fun _ _ => rfl) (fun _ _ => rfl) hx
  rw [Finsupp.mem_support_iff, h1, ← Meas.bind_eq_expect, Meas.bind_apply] at hy
  apply hy
  rw [Meas.expect_congr (g := fun _ => (0 : K))]
  · simp [Meas.expect]
  · intro a _
    by_cases ha : C a
    · have hay : a ≠ y := fun e => hCy (e ▸ ha)
      simp [ha, Meas.pure, hay]
    · simp [ha]

omit [AddCommMonoid V] [Module K V] in
/-- **invariance of the waypoint chain under swaps of adjacent sub-moves**: two models that differ
by swaps on `C` have the same law of the `n`-th waypoint from every state of `C`

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the models differ by swaps on `C`
* `n`: the number of waypoints
* `x`, `hx`: the start state, in `C`

The result is `G.waypointChain w σ n x = G'.waypointChain w' σ' n x`. -/
theorem IsSwapOn.waypointChain_eq {C : X → Prop} (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (h : IsSwapOn C G G' σ σ' w w') (n : ℕ) {x : X}
    (hx : C x) : G.waypointChain w σ n x = G'.waypointChain w' σ' n x :=
  waypointChain_congr (h.waypointClosed hG hG' hσ hσ')
    (fun _ hy => h.nextWaypointAt_eq hG hG' hσ hσ' hy) n hx

omit [AddCommMonoid V] [Module K V] in
/-- **invariance of the joint law of the first `n` waypoints under swaps of adjacent sub-moves**

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the models differ by swaps on `C`
* `n`: the number of waypoints
* `x`, `hx`: the start state, in `C`

The result is `G.waypointPath w σ n x = G'.waypointPath w' σ' n x`. -/
theorem IsSwapOn.waypointPath_eq {C : X → Prop} (hG : G.RankLaw) (hG' : G'.RankLaw)
    (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (h : IsSwapOn C G G' σ σ' w w') (n : ℕ) {x : X}
    (hx : C x) : G.waypointPath w σ n x = G'.waypointPath w' σ' n x :=
  waypointPath_congr (h.waypointClosed hG hG' hσ hσ')
    (fun _ hy => h.nextWaypointAt_eq hG hG' hσ hσ' hy) n hx

omit [AddCommMonoid V] [Module K V] in
/-- **one swapped pair, the same step elsewhere**: the models differ by a swap at `z`, take the
same step at every other state of `C`, and stay in `C` apart from the middle states of the pair

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states, for example all states but the middle states of the pair
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `z`, `d`: the state where the pair starts and the data of the swap
* `h`: the swap relation at `z`
* `hsame`: at every other state of `C` the models take the same step
* `hstep`: a step from another state of `C` lands in `C`
* `hpair`: the pair lands in `C`

The result is `IsSwapOn C G G' σ σ' w w'`. -/
theorem IsSwapAt.isSwapOn {C : X → Prop} {z : X} {d : SwapData S X K}
    (h : IsSwapAt G G' σ σ' w w' z d)
    (hsame : ∀ x, C x → x ≠ z → IsSameStepAt G G' σ σ' w w' x)
    (hstep : ∀ x, C x → x ≠ z → ∀ m ∈ (G.moveLawAt w σ x).toFinsupp.support, C m.dst)
    (hpair : ∀ a₁ a₂, (σ d.e₁ z).Charges a₁ → (σ' d.e₂ z).Charges a₂ →
      ∀ x', (d.L a₁ a₂).Charges x' → C x') : IsSwapOn C G G' σ σ' w w' := by
  intro x hx
  by_cases hxz : x = z
  · subst hxz
    exact Or.inr ⟨d, h, hpair⟩
  · exact Or.inl ⟨hsame x hx hxz, hstep x hx hxz⟩

omit [AddCommMonoid V] [Module K V] in
/-- **one swapped pair leaves the waypoint chain unchanged**: `IsSwapAt.nextWaypointAt_eq` without
the hypothesis `hcont`, for every number of waypoints

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `C`: the set of common states, for example all states but the middle states of the pair
* `G`, `G'`, `σ`, `σ'`, `w`, `w'`: the two models with their policies and weights
* `z`, `d`: the state where the pair starts and the data of the swap
* `hG`, `hG'`: the rank laws
* `hσ`, `hσ'`: the policies charge only actions of the menus
* `h`: the swap relation at `z`
* `hsame`: at every other state of `C` the models take the same step
* `hstep`: a step from another state of `C` lands in `C`
* `hpair`: the pair lands in `C`
* `n`: the number of waypoints
* `x`, `hx`: the start state, in `C`

The result is `G.waypointChain w σ n x = G'.waypointChain w' σ' n x`. -/
theorem IsSwapAt.waypointChain_eq {C : X → Prop} {z : X} {d : SwapData S X K} (hG : G.RankLaw)
    (hG' : G'.RankLaw) (hσ : σ.OnMenu G) (hσ' : σ'.OnMenu G') (h : IsSwapAt G G' σ σ' w w' z d)
    (hsame : ∀ x, C x → x ≠ z → IsSameStepAt G G' σ σ' w w' x)
    (hstep : ∀ x, C x → x ≠ z → ∀ m ∈ (G.moveLawAt w σ x).toFinsupp.support, C m.dst)
    (hpair : ∀ a₁ a₂, (σ d.e₁ z).Charges a₁ → (σ' d.e₂ z).Charges a₂ →
      ∀ x', (d.L a₁ a₂).Charges x' → C x') (n : ℕ) {x : X} (hx : C x) :
    G.waypointChain w σ n x = G'.waypointChain w' σ' n x :=
  (h.isSwapOn hsame hstep hpair).waypointChain_eq hG hG' hσ hσ' n hx

end Swap

end EventGameForm

end SafeAgents

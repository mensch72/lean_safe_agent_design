import SafeAgents.Power.Axioms.BasesMin

/-!
# Comparing two staged recursions stage by stage

Tools for plan task 3.6 (decision 13: power under a policy model of the AI players), stated on the
objects of the core alone.

* `FinDist.expect_le_of_least`: the mean of `f` under a probability that charges only points
  where `f` is least is at most the mean of any `g ≥ f` under any other probability.
* `EventGameForm.Staged.value_rel`: if the three stages of two staged recursions on one form
  carry three relations forward (from the values of the pending moves to the value of the state,
  from the values of the actions to the value of the pending move, from the values of the landing
  states to the value of the action), then the values of the two recursions are related at every
  state.  The two recursions may have different types of values.  By induction on the rank; the
  stages are compared only where the form has weight (at charged draws, at actions of the menu,
  at charged landing states).
* `EventGameForm.Staged.value_le_value`: the case of the order: if each stage of the first
  recursion is at most the same stage of the second when its argument is at most the other's, then
  the value of the first is at most the value of the second at every state.  The principle of
  optimality of a Markov decision problem is the instance in which the action stage of the first
  recursion takes a least value.
-/

namespace SafeAgents

namespace FinDist

variable {α K : Type}

/-- **A mean over least points is at most every mean**: if the probability `d` charges only
points at which `f` is at most its value at every point that the probability `d'` charges, and
`f ≤ g` at the points that `d'` charges, then `E_d[f] ≤ E_{d'}[g]`.

* `α`: the points
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `d`: the first weighted list, which charges only least points
* `d'`: the second weighted list
* `hd`: `d` is a probability
* `hd'`: `d'` is a probability
* `f`: the integrand of the first mean
* `g`: the integrand of the second mean
* `hleast`: `f a ≤ f b` whenever `d` charges `a` and `d'` charges `b`
* `hfg`: `f b ≤ g b` at every point `b` that `d'` charges

The result is `d.expect f ≤ d'.expect g`. -/
theorem expect_le_of_least [Semiring K] [PartialOrder K] [IsOrderedRing K] {d d' : FinDist K α}
    (hd : d.IsProb) (hd' : d'.IsProb) {f g : α → K}
    (hleast : ∀ a, d.Charges a → ∀ b, d'.Charges b → f a ≤ f b)
    (hfg : ∀ b, d'.Charges b → f b ≤ g b) : d.expect f ≤ d'.expect g := by
  have h1 : ∀ a, d.Charges a → f a ≤ d'.expect f := fun a ha => by
    have h2 : d'.expect (fun _ => f a) ≤ d'.expect f :=
      domQB_expect_mono d' hd'.1 _ _ fun b hb => hleast a ha b hb
    rwa [domQB_expect_const_mul, hd'.2, one_mul] at h2
  have h3 : d.expect f ≤ d.expect fun _ => d'.expect f := domQB_expect_mono d hd.1 _ _ h1
  rw [domQB_expect_const_mul, hd.2, one_mul] at h3
  exact h3.trans (domQB_expect_mono d' hd'.1 _ _ hfg)

end FinDist

namespace EventGameForm

variable {S : GameSig} {X K D : Type}

/-- **Two staged recursions related stage by stage**: if the draw stages of `T` and `T'` carry
the relation `Rδ` of the values of the pending moves to the relation `Rβ` of the values of the
state, their action stages carry `Rγ` of the values of the actions to `Rδ`, and their landing
stages carry `Rβ` of the values of the landing states to `Rγ`, then the values of `T` and `T'`
are related by `Rβ` at every state.  The two recursions may have different types of values.  The
stages are compared only where the form has weight.  By induction on the rank.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`: the weight 0
* `G`: the event game form
* `β`, `γ`, `δ`: the values of states, of state–action pairs and of pending moves in `T`
* `β'`, `γ'`, `δ'`: the same three types of values in `T'`
* `T`, `T'`: the two staged recursions
* `Rβ`, `Rγ`, `Rδ`: the relations between the values of `T` and of `T'`, of states, of
  state–action pairs and of pending moves
* `hG`: the rank law of `G`: every move lowers the rank
* `hT`, `hT'`: `T` and `T'` are local (`Staged.Local`)
* `hdraw`: the draw stages carry the relations: at a state `x`, if `Rδ` holds between `q` and
  `q'` at the charged draws, then `Rβ (T.draw x q) (T'.draw x q')`
* `hact`: the action stages carry the relations: at a charged draw `p` from `x`, if `Rγ` holds
  between `q` and `q'` on the menu, then `Rδ (T.act x p.1 p.2 q) (T'.act x p.1 p.2 q')`
* `hland`: the landing stages carry the relations: at a charged draw `p` from `x` and an action
  `a` of the menu, if `Rβ` holds between `v` and `v'` at the charged landing states, then
  `Rγ (T.land x p.1 p.2 a v) (T'.land x p.1 p.2 a v')`
* `bot`, `bot'`: the starting values of the two recursions (irrelevant under the rank law)
* `x`: the state

The result is `Rβ (T.value bot x) (T'.value bot' x)`. -/
theorem Staged.value_rel [Zero K] {G : EventGameForm S X K D} {β γ δ β' γ' δ' : Type}
    {T : Staged G β γ δ} {T' : Staged G β' γ' δ'} (Rβ : β → β' → Prop) (Rγ : γ → γ' → Prop)
    (Rδ : δ → δ' → Prop) (hG : G.RankLaw) (hT : T.Local) (hT' : T'.Local)
    (hdraw : ∀ x q q', (∀ p, (G.pre x).Charges p → Rδ (q p.1 p.2) (q' p.1 p.2)) →
      Rβ (T.draw x q) (T'.draw x q'))
    (hact : ∀ x p, (G.pre x).Charges p → ∀ q q', (∀ a ∈ G.menuAt p.1 p.2, Rγ (q a) (q' a)) →
      Rδ (T.act x p.1 p.2 q) (T'.act x p.1 p.2 q'))
    (hland : ∀ x p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2, ∀ v v',
      (∀ x', (G.land p.1 p.2 a).Charges x' → Rβ (v x') (v' x')) →
      Rγ (T.land x p.1 p.2 a v) (T'.land x p.1 p.2 a v'))
    (bot : X → β) (bot' : X → β') (x : X) : Rβ (T.value bot x) (T'.value bot' x) := by
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    rw [Staged.value_eq hG hT, Staged.value_eq hG hT']
    simp only [Staged.step]
    refine hdraw x _ _ fun p hp => ?_
    refine hact x p hp _ _ fun a ha => ?_
    refine hland x p hp a ha _ _ fun x' hx' => ?_
    exact ih _ (by rw [← hn]; exact hG ⟨x, p.1, p.2, a, x'⟩ ⟨hp, ha, hx'⟩) x' rfl

/-- **Two staged recursions compared stage by stage**: if each stage of `T` is at most the same
stage of `T'` whenever its argument is at most the other's, then the value of `T` is at most the
value of `T'` at every state.  The stages are compared only where the form has weight.  The case
of `Staged.value_rel` in which the three relations are the orders.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `[Zero K]`: the weight 0
* `G`: the event game form
* `β`, `γ`, `δ`: the values of states, of state–action pairs and of pending moves
* `[LE β]`, `[LE γ]`, `[LE δ]`: the comparison of values at each stage
* `T`, `T'`: the two staged recursions
* `hG`: the rank law of `G`: every move lowers the rank
* `hT`, `hT'`: `T` and `T'` are local (`Staged.Local`)
* `hdraw`: the draw stages compare: at a state `x`, if `q ≤ q'` at the charged draws, then
  `T.draw x q ≤ T'.draw x q'`
* `hact`: the action stages compare: at a charged draw `p` from `x`, if `q ≤ q'` on the menu, then
  `T.act x p.1 p.2 q ≤ T'.act x p.1 p.2 q'`
* `hland`: the landing stages compare: at a charged draw `p` from `x` and an action `a` of the
  menu, if `v ≤ v'` at the charged landing states, then
  `T.land x p.1 p.2 a v ≤ T'.land x p.1 p.2 a v'`
* `bot`, `bot'`: the starting values of the two recursions (irrelevant under the rank law)
* `x`: the state

The result is `T.value bot x ≤ T'.value bot' x`. -/
theorem Staged.value_le_value [Zero K] {G : EventGameForm S X K D} {β γ δ : Type} [LE β] [LE γ]
    [LE δ] {T T' : Staged G β γ δ} (hG : G.RankLaw) (hT : T.Local) (hT' : T'.Local)
    (hdraw : ∀ x q q', (∀ p, (G.pre x).Charges p → q p.1 p.2 ≤ q' p.1 p.2) →
      T.draw x q ≤ T'.draw x q')
    (hact : ∀ x p, (G.pre x).Charges p → ∀ q q', (∀ a ∈ G.menuAt p.1 p.2, q a ≤ q' a) →
      T.act x p.1 p.2 q ≤ T'.act x p.1 p.2 q')
    (hland : ∀ x p, (G.pre x).Charges p → ∀ a ∈ G.menuAt p.1 p.2, ∀ v v',
      (∀ x', (G.land p.1 p.2 a).Charges x' → v x' ≤ v' x') →
      T.land x p.1 p.2 a v ≤ T'.land x p.1 p.2 a v')
    (bot bot' : X → β) (x : X) : T.value bot x ≤ T'.value bot' x :=
  Staged.value_rel (T := T) (T' := T') (fun b b' => b ≤ b') (fun c c' => c ≤ c')
    (fun d d' => d ≤ d') hG hT hT' hdraw hact hland bot bot' x

end EventGameForm

end SafeAgents

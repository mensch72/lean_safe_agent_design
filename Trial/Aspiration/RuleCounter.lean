import SafeAgents.Aspiration.RulePropagates

/-!
# The claim that a propagating aspiration rule exists fails: a coin whose toss is hidden

The counter-model to `ExistsPropagatingRule` (`SafeAgents/Aspiration/RulePropagates.lean`): chance
tosses a coin, and the AI player guesses the result in a pre-event state that does not show it.  A
right guess contributes `1`, a wrong one `-1`.  The set-valued recursion chooses separately after
`heads` and after `tails`, so `1` is feasible at the start.  A rule that propagates the aspiration
`{1}` inside the feasibility sets must hold it after both results, so its label at the guess is the
same, and one law would have to guess right in both cases.

* `not_propagatesFrom`: no rule whose labels are told apart by their meaning propagates the
  aspiration `{1}` inside the feasibility sets.  The law of the rule is not restricted: it may
  leave the menu, and its weights need not be a probability.
* `not_existsPropagatingRule`: the claim is false, for the largest self-supporting family.
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

namespace HiddenCoin

/-! ### The form -/

/-- the states: the start, the two results of the coin, the pre-event state of the guess, and the
end -/
inductive Coin
  /-- before the toss -/
  | start
  /-- the coin shows heads -/
  | heads
  /-- the coin shows tails -/
  | tails
  /-- the pre-event state of the guess, the same after both results -/
  | guess
  /-- the terminal state after the guess -/
  | over
  deriving DecidableEq, Repr

/-- the enumeration of the five states.  It has no parameters. -/
instance : Enum Coin :=
  ⟨[.start, .heads, .tails, .guess, .over], fun x => by cases x <;> decide, by decide⟩

/-- the signature: the movers, event types and actions of `Aspiration.Ex` (the AI player with the
actions `l`, `r`; chance with the action `go`); information states are states.
It has no parameters; the result is a signature (`GameSig`). -/
@[reducible] def sig : GameSig where
  M := Ex.Mv
  E := Ex.Ev
  B := Coin
  A := Ex.Ac
  kind := fun
    | .ai => .player
    | .ch => .chance
  owner := fun
    | .eA => .ai
    | .eC => .ch
  menu := fun
    | .eA, _ => [.l, .r]
    | .eC, _ => [.go]

/-- the form: at `start` chance lands at `heads` or `tails` with probability 1/2 each; from both
the AI player's move is drawn in the pre-event state `guess`, and it lands at `over`.
It has no parameters; the result is an event game form over `sig` with states `Coin` and scalars
ℚ. -/
def game : EventGameForm sig Coin ℚ where
  info := fun _ x => x
  pre := fun
    | .start => ⟨[((.eC, .start), 1)]⟩
    | .heads => ⟨[((.eA, .guess), 1)]⟩
    | .tails => ⟨[((.eA, .guess), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .eC, .start, _ => ⟨[(.heads, 1 / 2), (.tails, 1 / 2)]⟩
    | .eA, .guess, _ => ⟨[(.over, 1)]⟩
    | _, _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .start => 2
    | .heads => 1
    | .tails => 1
    | _ => 0

/-- the contribution of a move: `1` for a right guess (`l` after `heads`, `r` after `tails`), `-1`
for a wrong one, `0` for the toss.
The move (the unnamed argument) is read by its source and its action; the result is a number. -/
def cm : Move sig Coin → ℚ := fun m =>
  match m.src, m.a with
  | .heads, .l => 1
  | .heads, .r => -1
  | .tails, .l => -1
  | .tails, .r => 1
  | _, _ => 0

/-- the policy of the other movers (chance plays `go`; the AI player's part is not read).
It has no parameters; the result is a state policy of `sig` on `Coin` over ℚ. -/
def pol : StatePolicy sig Coin ℚ := fun
  | .eA, _ => FinDist.pure .l
  | .eC, _ => FinDist.pure .go

/-- the data of the recursion: the AI player is free, factor 1, continuation `{0}`.
It has no parameters; the result is the data of the recursion on `game` with values in ℚ. -/
def spec : SetSpec game ℚ where
  free := fun i => decide (i = Ex.Mv.ai)
  σ := pol
  cm := cm
  κ := fun _ => 1
  cont := fun _ => {0}

/-- the form is well formed, by the kernel (`wfB_iff`).  It has no parameters. -/
theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- the policy `σ` of `spec` is a policy at the draws of `game`.  It has no parameters. -/
theorem pol_policy : spec.σ.IsPolicyAtDraws game := by
  constructor
  · intro e y a ha
    obtain ⟨w, hw, -⟩ := ha
    cases e <;> simp [spec, pol, FinDist.pure] at hw <;> obtain ⟨rfl, -⟩ := hw <;>
      simp [EventGameForm.menuAt]
  · intro x p hp hne
    cases p with
    | mk e y => cases e <;> exact FinDist.isProb_pure _

/-- the pre-event state `guess` does not determine the source: `SourceDetermined` fails.
It has no parameters. -/
theorem not_sourceDetermined : ¬ SourceDetermined game := fun h => by
  have h1 : game.IsMove ⟨.heads, .eA, .guess, .l, .over⟩ := by decide +kernel
  have h2 : game.IsMove ⟨.tails, .eA, .guess, .l, .over⟩ := by decide +kernel
  exact absurd (h _ _ h1 h2 rfl) (by decide)

/-! ### The feasibility sets -/

/-- the feasibility sets as hulls of the generators that the kernel computes.

* `x`: the state

The result is `spec.feas x = convexHull ℚ (gset (spec.gens (fun _ => [0]) x))`. -/
theorem feas_eq_hull (x : Coin) :
    spec.feas x = convexHull ℚ (gset (spec.gens (fun _ => [0]) x)) := by
  rw [spec.gens_meaning game_wf.rank_lt pol_policy.onMenu _ fun _ => ?_]
  have : gset [(0 : ℚ)] = {0} := by ext u; simp [gset]
  rw [this, convexHull_singleton]
  rfl

/-- no feasible value exceeds 1 at the two results of the coin.

* `x`: the state, `heads` or `tails`
* `hx`: the hypothesis that it is one of the two
* `u`: the value
* `hu`: the hypothesis that `u` is feasible at `x`

The result is `u ≤ 1`. -/
theorem feas_le_one {x : Coin} (hx : x = .heads ∨ x = .tails) {u : ℚ} (hu : u ∈ spec.feas x) :
    u ≤ 1 := by
  rw [feas_eq_hull] at hu
  have hg : spec.gens (fun _ => [0]) x = [1, -1] ∨ spec.gens (fun _ => [0]) x = [-1, 1] := by
    rcases hx with rfl | rfl
    · exact Or.inl (by decide +kernel)
    · exact Or.inr (by decide +kernel)
  have hsub : gset (spec.gens (fun _ => [0]) x) ⊆ Set.Iic (1 : ℚ) := by
    intro v hv
    rcases hg with hg | hg <;> rw [hg] at hv <;> simp only [gset, List.mem_cons,
      List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hv <;> rcases hv with rfl | rfl <;>
      norm_num
  exact convexHull_min hsub (convex_Iic 1) hu

/-- the only feasible value at the end is 0.

* `u`: the value
* `hu`: the hypothesis that `u` is feasible at `over`

The result is `u = 0`. -/
theorem feas_over {u : ℚ} (hu : u ∈ spec.feas .over) : u = 0 := by
  rw [feas_eq_hull] at hu
  have hg : gset (spec.gens (fun _ => [0]) .over) = {0} := by
    rw [show spec.gens (fun _ => [0]) .over = [0] by decide +kernel]
    ext v
    simp [gset]
  rw [hg, convexHull_singleton] at hu
  exact hu

/-- the value 1 (a right guess after both results) is feasible at the start.
It has no parameters. -/
theorem one_mem_feas_start : (1 : ℚ) ∈ spec.feas .start := by
  rw [feas_eq_hull]
  refine subset_convexHull ℚ _ ?_
  rw [show spec.gens (fun _ => [0]) .start = [0, 1, -1, 0] by decide +kernel]
  simp [gset]

/-! ### No rule with aspirations as labels -/

/-- the law at the guess, from a result `x` of the coin where the label means `{1}`: the label after
the draw means `{1}` too, and the law guesses right in expectation.

* `Λ`: the labels
* `r`: the rule
* `z₀`: the start pair
* `h`: the hypothesis that the rule propagates inside the feasibility sets from `z₀` on
* `x`, `ℓ`: a result of the coin and the label there
* `hx`: the hypothesis that `x` is `heads` or `tails`
* `hr`: the hypothesis that `(x, ℓ)` is reached
* `hℓ`: the hypothesis that `ℓ` means `{1}`

The result is that the label `r.updDraw ℓ x eA guess` means `{1}`, and that the expected
contribution of the guess under its law is 1. -/
theorem guess_law {Λ : Type} {r : AspRule sig Coin ℚ ℚ Λ} {z₀ : Coin × Λ}
    (h : r.PropagatesFrom spec (fun _ => 0) spec.feasFamily z₀) {x : Coin} {ℓ : Λ}
    (hx : x = .heads ∨ x = .tails) (hr : r.Reached spec z₀ (x, ℓ)) (hℓ : r.mean ℓ = {1}) :
    r.mean (r.updDraw ℓ x .eA .guess) = {1} ∧
      ((r.pol (r.updDraw ℓ x .eA .guess) .eA .guess).expect fun a =>
        cm ⟨x, .eA, .guess, a, .over⟩) = 1 := by
  have hs := (h _ hr).2.2
  have hpre : game.pre x = ⟨[((.eA, .guess), 1)]⟩ := by rcases hx with rfl | rfl <;> rfl
  have hp : (game.pre x).Charges (.eA, .guess) := by
    rw [hpre]
    exact ⟨1, List.mem_singleton.2 rfl, one_ne_zero⟩
  have ht : game.isTerminal x = false := by rcases hx with rfl | rfl <;> rfl
  have hdraw : r.mean (r.updDraw ℓ x .eA .guess) ⊆ {1} := by
    have h1 := hs.draw ht
    rw [hpre, hℓ] at h1
    simpa [FinDist.setSum] using h1
  have hmem : ((r.pol (r.updDraw ℓ x .eA .guess) .eA .guess).expect fun a =>
      cm ⟨x, .eA, .guess, a, .over⟩) ∈ r.mean (r.updDraw ℓ x .eA .guess) := by
    refine hs.move _ hp (expect_mem_setSum _ _ _ fun a ha => ?_)
    have hland : (game.land .eA .guess a).Charges .over :=
      ⟨1, List.mem_singleton.2 rfl, one_ne_zero⟩
    have hnext := h _ (AspRule.reached_next hr hp ha hland)
    have h0 : (0 : ℚ) ∈ r.mean (r.updLand (r.updDraw ℓ x .eA .guess) .eA .guess a .over) := by
      obtain ⟨u, hu⟩ := hnext.2.1
      have hu0 : u = 0 := feas_over (hnext.1 hu)
      rwa [← hu0]
    have h1 := expect_mem_setSum (game.land .eA .guess a)
      (fun x' => cm ⟨x, .eA, .guess, a, x'⟩ + (1 : ℚ) • (0 : ℚ))
      (fun x' => {cm ⟨x, .eA, .guess, a, x'⟩} + (1 : ℚ) •
        r.mean (r.updLand (r.updDraw ℓ x .eA .guess) .eA .guess a x')) fun x' hx' => by
          have hx'' : x' = .over := FinDist.Charges.of_pure hx'
          subst hx''
          exact Set.add_mem_add rfl (Set.smul_mem_smul_set h0)
    have h2 : ((game.land .eA .guess a).expect fun x' =>
        cm ⟨x, .eA, .guess, a, x'⟩ + (1 : ℚ) • (0 : ℚ)) = cm ⟨x, .eA, .guess, a, .over⟩ := by
      simp [game, FinDist.expect]
    rw [h2] at h1
    exact h1
  have hval := hdraw hmem
  rw [Set.mem_singleton_iff] at hval
  refine ⟨Set.Subset.antisymm hdraw (Set.singleton_subset_iff.2 ?_), hval⟩
  rw [hval] at hmem
  exact hmem

/-- **no rule whose labels are told apart by their meaning propagates the aspiration `{1}` inside
the feasibility sets**: after both results of the coin the label must mean `{1}`, so the label at
the guess is the same, and one law would have the expected contribution 1 after `heads` and after
`tails`, where the contributions are opposite.  Nothing is asked of the law of the rule.

* `Λ`: the labels
* `r`: the rule
* `hr`: the hypothesis that `r.mean` is injective (labels are aspirations; `r.mean = id` is a case)
* `ℓ₀`: the start label
* `h₀`: the hypothesis that it means `{1}`

The result is that `r.PropagatesFrom spec (fun _ => 0) spec.feasFamily (start, ℓ₀)` fails. -/
theorem not_propagatesFrom {Λ : Type} (r : AspRule sig Coin ℚ ℚ Λ)
    (hr : Function.Injective r.mean) (ℓ₀ : Λ) (h₀ : r.mean ℓ₀ = {1}) :
    ¬ r.PropagatesFrom spec (fun _ => 0) spec.feasFamily (.start, ℓ₀) := by
  intro h
  have hrefl : r.Reached spec (.start, ℓ₀) (.start, ℓ₀) := Relation.ReflTransGen.refl
  have hs := (h _ hrefl).2.2
  have hp : (game.pre .start).Charges (.eC, .start) := ⟨1, List.mem_singleton.2 rfl, one_ne_zero⟩
  have hgo : (r.policy spec.free spec.σ .eC (.start, r.updDraw ℓ₀ .start .eC .start)).Charges
      .go := ⟨1, List.mem_singleton.2 rfl, one_ne_zero⟩
  have hh : (game.land .eC .start .go).Charges .heads :=
    ⟨1 / 2, by simp [game], by norm_num⟩
  have ht : (game.land .eC .start .go).Charges .tails :=
    ⟨1 / 2, by simp [game], by norm_num⟩
  have rh := AspRule.reached_next hrefl hp hgo hh
  have rt := AspRule.reached_next hrefl hp hgo ht
  have hdraw : r.mean (r.updDraw ℓ₀ .start .eC .start) ⊆ {1} := by
    have h1 := hs.draw rfl
    rw [h₀] at h1
    simpa [FinDist.setSum, game] using h1
  -- the aspirations after the two results average to 1, and both are at most 1
  have havg : ∀ u ∈ r.mean (r.updLand (r.updDraw ℓ₀ .start .eC .start) .eC .start .go .heads),
      ∀ v ∈ r.mean (r.updLand (r.updDraw ℓ₀ .start .eC .start) .eC .start .go .tails),
        u = 1 ∧ v = 1 := by
    intro u hu v hv
    have h1 : ((r.policy spec.free spec.σ .eC
        (.start, r.updDraw ℓ₀ .start .eC .start)).expect fun a =>
          (game.land .eC .start a).expect fun x' =>
            cm ⟨.start, .eC, .start, a, x'⟩ + (1 : ℚ) • (if x' = .heads then u else v))
          ∈ r.mean (r.updDraw ℓ₀ .start .eC .start) := by
      refine hs.move _ hp (expect_mem_setSum _ _ _ fun a ha => ?_)
      have hago : a = .go := FinDist.Charges.of_pure ha
      subst hago
      refine expect_mem_setSum _ _ _ fun x' hx' => ?_
      refine Set.add_mem_add rfl (Set.smul_mem_smul_set ?_)
      obtain ⟨w, hw, -⟩ := hx'
      simp only [game, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · simpa using hu
      · simpa using hv
    have h2 := hdraw h1
    simp [AspRule.policy, spec, pol, game, cm, FinDist.expect, FinDist.pure] at h2
    have hu1 := feas_le_one (Or.inl rfl) ((h _ rh).1 hu)
    have hv1 := feas_le_one (Or.inr rfl) ((h _ rt).1 hv)
    constructor <;> linarith
  obtain ⟨u, hu⟩ := (h _ rh).2.1
  obtain ⟨v, hv⟩ := (h _ rt).2.1
  have hmh : r.mean (r.updLand (r.updDraw ℓ₀ .start .eC .start) .eC .start .go .heads) = {1} :=
    Set.Subset.antisymm (fun u' hu' => (havg u' hu' v hv).1)
      (Set.singleton_subset_iff.2 ((havg u hu v hv).1 ▸ hu))
  have hmt : r.mean (r.updLand (r.updDraw ℓ₀ .start .eC .start) .eC .start .go .tails) = {1} :=
    Set.Subset.antisymm (fun v' hv' => (havg u hu v' hv').2)
      (Set.singleton_subset_iff.2 ((havg u hu v hv).2 ▸ hv))
  obtain ⟨m1, e1⟩ := guess_law h (Or.inl rfl) rh hmh
  obtain ⟨m2, e2⟩ := guess_law h (Or.inr rfl) rt hmt
  rw [hr (m2.trans m1.symm)] at e2
  have hsum := FinDist.expect_add_fun
    (r.pol (r.updDraw (r.updLand (r.updDraw ℓ₀ .start .eC .start) .eC .start .go .heads)
      .heads .eA .guess) .eA .guess)
    (fun a => cm ⟨.heads, .eA, .guess, a, .over⟩) (fun a => cm ⟨.tails, .eA, .guess, a, .over⟩)
  rw [e1, e2] at hsum
  have hzero : (fun a => cm ⟨.heads, .eA, .guess, a, .over⟩ + cm ⟨.tails, .eA, .guess, a, .over⟩)
      = fun _ => (0 : ℚ) := by
    funext a
    cases a <;> simp [cm]
  rw [hzero] at hsum
  simp [FinDist.expect] at hsum
  norm_num at hsum

end HiddenCoin

/-- **the intended form of `exists_rule` is false**: in the form `HiddenCoin.game`, with the family
of all the feasibility sets (the largest self-supporting family) and the aspiration `{1}`, no rule
with aspiration sets as labels propagates inside the family.  The cause is that the law of a rule
reads the label and the pending move but not the source, while the contributions read the source;
`SourceDetermined` repairs it (`exists_rule_of_sourceDetermined`), and so does a label that stores
the source (`exists_rule_sourceLabel`).

No parameters.  The result is the negation of `ExistsPropagatingRule`. -/
theorem not_existsPropagatingRule : ¬ ExistsPropagatingRule := by
  intro h
  open HiddenCoin in
  have hconv : ∀ x, Convex ℚ (spec.feas x) :=
    spec.feas_convex game_wf.rank_lt pol_policy.onMenu fun _ => convex_singleton _
  have hact : ∀ x e y a, Convex ℚ (HiddenCoin.spec.feasAct x e y a) := fun x e y a =>
    setSum_convex _ _ fun x' _ => (convex_singleton _).add ((hconv x').smul _)
  have hpend : ∀ x e y, Convex ℚ (HiddenCoin.spec.feasPend x e y) := fun x e y => by
    simp only [SetSpec.feasPend, SetSpec.stages]
    split_ifs
    · exact convex_convexHull _ _
    · exact setSum_convex _ _ fun a _ => hact x e y a
  obtain ⟨r, hr, -, hk⟩ := h HiddenCoin.sig HiddenCoin.Coin ℚ (WaitLaw ℚ) ℚ HiddenCoin.game
    HiddenCoin.spec (fun _ => 0) HiddenCoin.spec.feasFamily .start {1} HiddenCoin.game_wf
    HiddenCoin.pol_policy (fun _ => rfl)
    (HiddenCoin.spec.feasFamily_selfSupporting HiddenCoin.game_wf.rank_lt
      HiddenCoin.pol_policy.onMenu)
    hconv hpend hact (Set.singleton_subset_iff.2 HiddenCoin.one_mem_feas_start)
    (Set.singleton_nonempty _)
  exact HiddenCoin.not_propagatesFrom r (hr ▸ Function.injective_id) {1} (by rw [hr]; rfl) hk

end Aspiration

end SafeAgents

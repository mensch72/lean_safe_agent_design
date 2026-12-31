import Trial.Rules.HierTeamReal
import Trial.Rules.HierTeam

/-!
# From planning ahead to the one-shot team rule

At a fixed account vector, project a plans-ahead behaviour to its lotteries.  If the
payment selected at a choice makes every lottery affordable, the optimality condition in
`Team.PlansAhead` is optimality over the whole lottery simplex at that fixed payment.
`OpenHier.lotteryWorth_best` then identifies the lottery as a softmax.  When `ownWish`
agrees with the one-shot `Team.score`, this is precisely `Team.Obeys`.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)

namespace Team

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St}

/-- The one-shot behaviour obtained by reading a plans-ahead behaviour at one account vector. -/
def lotteryAt (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ))
    (a : Rb → J → ℕ) : Sit ι St → Rb → Act → ℝ :=
  fun s i => (f a s i).1

variable [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
  {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
  {α g : Rb → ℝ} {d : Sit ι St → Rb → Act}
  {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}

/-- A plans-ahead behaviour obeys the one-shot team rule at a fixed account vector if
its selected payment makes every lottery affordable there and its wish is the one-shot score.

The first hypothesis says that the payment already selected by `f` covers the cost of every
lottery `q`; the selected payment also satisfies the account bound by `hf`.  Thus every `q`
can be compared with the selected pair **at the same payment**.  No zero-cost or zero-payment
special case is needed. -/
theorem obeys_of_plansAhead_of_all_affordable [Fintype H] [DecidableEq (Sit ι St)]
    (hT : T.Ok) {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} {a₀ : Rb → J → ℕ}
    (hf : T.PlansAhead u y α g d f)
    (hfull : ∀ s, T.hier.Moves s → ∀ i, ∀ q ∈ lawsOn (T.menu s i).toList,
      ∀ j, y j s i q ≤ u i j * (f a₀ s i).2 j)
    (hscore : ∀ s, T.hier.Moves s → ∀ i x,
      T.ownWish α g d f i a₀ s (f a₀ s i).2 x =
        T.score κ ε harm r m (together (lotteryAt f a₀)) s (lotteryAt f a₀ s) i x) :
    T.Obeys κ ε harm r m (lotteryAt f a₀) := by
  rw [Team.obeys_iff]
  intro s hs
  have hi := hf a₀ s hs
  have hlaws : lotteryAt f a₀ s ∈ lawsOf (T.menu s) := fun i => (hi i).1.1
  refine ⟨hlaws, fun i x hx => ?_⟩
  have hbest : ∀ q ∈ lawsOn (T.menu s i).toList,
      OpenHier.lotteryWorth (T.menu s i) (T.ownWish α g d f i a₀ s (f a₀ s i).2) q ≤
        OpenHier.lotteryWorth (T.menu s i) (T.ownWish α g d f i a₀ s (f a₀ s i).2)
          (f a₀ s i).1 := by
    intro q hq
    exact (hi i).2 q hq (f a₀ s i).2 (hfull s hs i q hq) (hi i).1.2.2
  have hsoft := (OpenHier.lotteryWorth_best (hT.menu_nonempty hs i)
    (T.ownWish α g d f i a₀ s (f a₀ s i).2) (hi i).1.1).1 hbest x hx
  simpa only [lotteryAt, hscore s hs i] using hsoft

/-- Uniqueness of the one-shot rule implies uniqueness of the **lottery projections** of
plans-ahead behaviours satisfying the bridge hypotheses.  It says nothing about equality of
their payment vectors. -/
theorem lotteryAt_unique_of_obeys_unique [Fintype H] [DecidableEq (Sit ι St)]
    (hT : T.Ok) {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} {a₀ : Rb → J → ℕ}
    {f' : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (hf : T.PlansAhead u y α g d f) (hf' : T.PlansAhead u y α g d f')
    (hfull : ∀ s, T.hier.Moves s → ∀ i, ∀ q ∈ lawsOn (T.menu s i).toList,
      ∀ j, y j s i q ≤ u i j * (f a₀ s i).2 j)
    (hfull' : ∀ s, T.hier.Moves s → ∀ i, ∀ q ∈ lawsOn (T.menu s i).toList,
      ∀ j, y j s i q ≤ u i j * (f' a₀ s i).2 j)
    (hscore : ∀ s, T.hier.Moves s → ∀ i x,
      T.ownWish α g d f i a₀ s (f a₀ s i).2 x =
        T.score κ ε harm r m (together (lotteryAt f a₀)) s (lotteryAt f a₀ s) i x)
    (hscore' : ∀ s, T.hier.Moves s → ∀ i x,
      T.ownWish α g d f' i a₀ s (f' a₀ s i).2 x =
        T.score κ ε harm r m (together (lotteryAt f' a₀)) s (lotteryAt f' a₀ s) i x)
    (hunique : ∀ p p', T.Obeys κ ε harm r m p → T.Obeys κ ε harm r m p' →
      ∀ s, T.hier.Moves s → p s = p' s) :
    ∀ s, T.hier.Moves s → lotteryAt f a₀ s = lotteryAt f' a₀ s := by
  intro s hs
  exact hunique _ _ (obeys_of_plansAhead_of_all_affordable hT hf hfull hscore)
    (obeys_of_plansAhead_of_all_affordable hT hf' hfull' hscore') s hs

/-- Conversely, uniqueness of plans-ahead lottery projections implies uniqueness of the
one-shot rule if every one-shot behaviour lifts to a plans-ahead behaviour with that projection.
This is the exact additional lifting condition needed for the reverse implication. -/
theorem obeys_unique_of_plansAhead_lotteryAt_unique [Fintype H] [DecidableEq (Sit ι St)]
    {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ} {a₀ : Rb → J → ℕ}
    (hlift : ∀ p, T.Obeys κ ε harm r m p →
      ∃ f, T.PlansAhead u y α g d f ∧ lotteryAt f a₀ = p)
    (hunique : ∀ f f', T.PlansAhead u y α g d f → T.PlansAhead u y α g d f' →
      ∀ s, T.hier.Moves s → lotteryAt f a₀ s = lotteryAt f' a₀ s) :
    ∀ p p', T.Obeys κ ε harm r m p → T.Obeys κ ε harm r m p' →
      ∀ s, T.hier.Moves s → p s = p' s := by
  intro p p' hp hp' s hs
  obtain ⟨f, hf, hfp⟩ := hlift p hp
  obtain ⟨f', hf', hfp'⟩ := hlift p' hp'
  have h := hunique f f' hf hf' s hs
  rwa [hfp, hfp'] at h

end Team

end SafeAgents

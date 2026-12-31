import Trial.Rules.HierTeamReal
import Trial.Rules.HierOneBest

/-!
# Uniqueness for rank-local team plans

The complete team rule constrains behaviour only at situations where the robots move.
The theorems below therefore first prove uniqueness on those situations.  A corollary
gives literal equality of whole behaviour functions when every situation is a move.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

namespace Team

open OpenHier

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]

/-- An affordable lottery/payment pair, together with optimality among all such pairs.
This is the pointwise content of `Team.Plans`. -/
def BestPair (T : Team H A Rb Act B Γ Θ ι St)
    (u : Rb → J → ℝ) (y : J → Sit ι St → Rb → (Act → ℝ) → ℝ)
    (G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) →
      Sit ι St → (Act → ℝ) → (J → ℕ) → ℝ)
    (i : Rb) (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ))
    (m : Rb → J → ℕ) (s : Sit ι St) (z : (Act → ℝ) × (J → ℕ)) : Prop :=
  (z.1 ∈ lawsOn (T.menu s i).toList ∧
      (∀ j, y j s i z.1 ≤ u i j * z.2 j) ∧ ∀ j, z.2 j ≤ m i j) ∧
    ∀ r ∈ lawsOn (T.menu s i).toList, ∀ k : J → ℕ,
      (∀ j, y j s i r ≤ u i j * k j) → (∀ j, k j ≤ m i j) →
        G i f m s r k ≤ G i f m s z.1 z.2

/-- The pointwise best-pair predicate for the complete plans-ahead rule. -/
def PlansAheadBestPair (T : Team H A Rb Act B Γ Θ ι St)
    (u : Rb → J → ℝ) (y : J → Sit ι St → Rb → (Act → ℝ) → ℝ) (α g : Rb → ℝ)
    (d : Sit ι St → Rb → Act) (i : Rb)
    (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ))
    (m : Rb → J → ℕ) (s : Sit ι St) (z : (Act → ℝ) × (J → ℕ)) : Prop :=
  BestPair T u y
    (fun i f m s r k => lotteryWorth (T.menu s i) (T.ownWish α g d f i m s k) r)
    i f m s z

/-- The lotteries affordable with one fixed payment vector. -/
def AffordableLotteries (T : Team H A Rb Act B Γ Θ ι St)
    (u : Rb → J → ℝ) (y : J → Sit ι St → Rb → (Act → ℝ) → ℝ)
    (s : Sit ι St) (i : Rb) (k : J → ℕ) : Set (Act → ℝ) :=
  {r | r ∈ lawsOn (T.menu s i).toList ∧ ∀ j, y j s i r ≤ u i j * k j}

variable {T : Team H A Rb Act B Γ Θ ι St}

/-- If every pointwise best pair is unique and the score reads lower-rank behaviour only,
two planning behaviours agree at every move.  The proof is strong induction on rank,
written as bounded induction to make the lower-rank estimate explicit. -/
theorem plans_unique_on_moves
    {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) →
      Sit ι St → (Act → ℝ) → (J → ℕ) → ℝ}
    (hG : ∀ i f f' m s, T.hier.Moves s →
      (∀ m' s', T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s →
        f m' s' = f' m' s') →
      ∀ r k, G i f m s r k = G i f' m s r k)
    (hunique : ∀ i f m s, T.hier.Moves s → ∀ z z',
      BestPair T u y G i f m s z → BestPair T u y G i f m s z' → z = z')
    {f f' : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (hf : T.Plans u y G f) (hf' : T.Plans u y G f') :
    ∀ m s, T.hier.Moves s → f m s = f' m s := by
  have un : ∀ n m s, T.hier.base.rank s < n → T.hier.Moves s → f m s = f' m s := by
    intro n
    induction n with
    | zero => exact fun _ _ h => (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro m s hn hs
      funext i
      have hlower : ∀ m' s', T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s →
          f m' s' = f' m' s' := by
        intro m' s' hs' hr
        exact ih m' s' (hr.trans_le (Nat.le_of_lt_succ hn)) hs'
      have e : ∀ r k, G i f m s r k = G i f' m s r k := hG i f f' m s hs hlower
      have hi : BestPair T u y G i f m s (f m s i) := hf m s hs i
      have hi' : BestPair T u y G i f' m s (f' m s i) := hf' m s hs i
      have hi'_f : BestPair T u y G i f m s (f' m s i) := by
        refine ⟨hi'.1, ?_⟩
        intro r hr k hk hkm
        rw [e r k, e (f' m s i).1 (f' m s i).2]
        exact hi'.2 r hr k hk hkm
      exact hunique i f m s hs _ _ hi hi'_f
  exact fun m s hs => un (T.hier.base.rank s + 1) m s (Nat.lt_succ_self _) hs

/-- Strict concavity of `lotteryWorth` makes the lottery unique when the affordable
sets are convex and two optimal pairs have the same payment vector. -/
theorem plansAheadBestPair_eq_of_convex
    {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {α g : Rb → ℝ} {d : Sit ι St → Rb → Act}
    {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    {m : Rb → J → ℕ} {s : Sit ι St} {i : Rb} {z z' : (Act → ℝ) × (J → ℕ)}
    (hconv : ∀ k, Convex ℝ (AffordableLotteries T u y s i k))
    (hp : z.2 = z'.2)
    (hz : PlansAheadBestPair T u y α g d i f m s z)
    (hz' : PlansAheadBestPair T u y α g d i f m s z') : z = z' := by
  rcases z with ⟨r, k⟩
  rcases z' with ⟨r', k'⟩
  dsimp at hp
  subst k'
  have hrr : r = r' := by
    refine lotteryWorth_unique (t := T.menu s i) (w := T.ownWish α g d f i m s k)
      (S := AffordableLotteries T u y s i k) (hconv k) (fun _ h => h.1) ?_ ?_ ?_ ?_
    · exact ⟨hz.1.1, hz.1.2.1⟩
    · exact ⟨hz'.1.1, hz'.1.2.1⟩
    · intro p hp
      exact hz.2 p hp.1 k hp.2 hz.1.2.2
    · intro p hp
      exact hz'.2 p hp.1 k hp.2 hz'.1.2.2
  subst r'
  rfl

/-- Two complete plans-ahead behaviours agree at every move if each robot has at most
one optimal affordable pair.  The default plan and `T.Ok` are used only to show that
the wish, and hence the score, depends on lower-rank behaviour only. -/
theorem plansAhead_unique_on_moves
    (hT : T.Ok) {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {α g : Rb → ℝ} {d : Sit ι St → Rb → Act}
    (hd : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i)
    (hunique : ∀ i f m s, T.hier.Moves s → ∀ z z',
      PlansAheadBestPair T u y α g d i f m s z →
      PlansAheadBestPair T u y α g d i f m s z' → z = z')
    {f f' : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (hf : T.PlansAhead u y α g d f) (hf' : T.PlansAhead u y α g d f') :
    ∀ m s, T.hier.Moves s → f m s = f' m s := by
  refine plans_unique_on_moves (T := T) (u := u) (y := y)
    (G := fun i f m s r k => lotteryWorth (T.menu s i) (T.ownWish α g d f i m s k) r)
    ?_ ?_ hf hf'
  · intro i f₀ f₁ m s hs hlower r k
    simp only [lotteryWorth]
    refine sum_congr rfl fun x hx => congrArg (r x * · + _) ?_
    unfold ownWish
    refine (T.robot i).realWish_below (hT.robot i) (α i) (g i) hs
      (fun m' s' hs' hr => ⟨?_, ?_⟩) _ ?_
    · funext j₀ j
      rw [spent, spent, hlower m' s' hs' hr]
    · rw [lots, lots, hlower m' s' hs' hr]
    · show Function.update (d s) i x ∈ T.hier.base.menuAt s
      rw [hT.menu s hs]
      refine Fintype.mem_piFinset.2 fun j => ?_
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact hx
      · rw [Function.update_of_ne hj]
        exact hd s hs j
  · intro i f₀ m s hs z z' hz hz'
    exact hunique i f₀ m s hs z z' hz hz'

/-- Uniqueness on moves from convex fixed-payment affordable sets and uniqueness of
the optimal payment vector.  Uniqueness of the lottery follows by strict concavity. -/
theorem plansAhead_unique_on_moves_of_convex
    (hT : T.Ok) {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {α g : Rb → ℝ} {d : Sit ι St → Rb → Act}
    (hd : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i)
    (hconv : ∀ s, T.hier.Moves s → ∀ i k,
      Convex ℝ (AffordableLotteries T u y s i k))
    (hpay : ∀ i f m s, T.hier.Moves s → ∀ z z',
      PlansAheadBestPair T u y α g d i f m s z →
      PlansAheadBestPair T u y α g d i f m s z' → z.2 = z'.2)
    {f f' : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (hf : T.PlansAhead u y α g d f) (hf' : T.PlansAhead u y α g d f') :
    ∀ m s, T.hier.Moves s → f m s = f' m s := by
  refine plansAhead_unique_on_moves hT hd ?_ hf hf'
  intro i f₀ m s hs z z' hz hz'
  exact plansAheadBestPair_eq_of_convex (fun k => hconv s hs i k)
    (hpay i f₀ m s hs z z' hz hz') hz hz'

/-- Existence and uniqueness on moves under the convexity/payment hypotheses. -/
theorem exists_plansAhead_exactly_one_on_moves_of_convex [Fintype J]
    (hT : T.Ok) {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {d : Sit ι St → Rb → Act} (hy : T.LotShares d y)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hu : ∀ i j, 0 ≤ u i j) (α g : Rb → ℝ)
    (hconv : ∀ s, T.hier.Moves s → ∀ i k,
      Convex ℝ (AffordableLotteries T u y s i k))
    (hpay : ∀ i f m s, T.hier.Moves s → ∀ z z',
      PlansAheadBestPair T u y α g d i f m s z →
      PlansAheadBestPair T u y α g d i f m s z' → z.2 = z'.2) :
    ∃ f, T.PlansAhead u y α g d f ∧
      ∀ f', T.PlansAhead u y α g d f' →
        ∀ m s, T.hier.Moves s → f' m s = f m s := by
  have hd' : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i := fun s hs =>
    fun i => Fintype.mem_piFinset.1 (hT.menu s hs ▸ hd s hs) i
  obtain ⟨f, hf⟩ := T.exists_plansAhead hT hy hd hu α g
  refine ⟨f, hf, ?_⟩
  intro f' hf' m s hs
  exact plansAhead_unique_on_moves_of_convex hT hd' hconv hpay hf' hf m s hs

/-- Existence and uniqueness on move situations for the complete team rule with a
pointwise unique best affordable pair. -/
theorem exists_plansAhead_exactly_one_on_moves [Fintype J]
    (hT : T.Ok) {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {d : Sit ι St → Rb → Act} (hy : T.LotShares d y)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hu : ∀ i j, 0 ≤ u i j) (α g : Rb → ℝ)
    (hunique : ∀ i f m s, T.hier.Moves s → ∀ z z',
      PlansAheadBestPair T u y α g d i f m s z →
      PlansAheadBestPair T u y α g d i f m s z' → z = z') :
    ∃ f, T.PlansAhead u y α g d f ∧
      ∀ f', T.PlansAhead u y α g d f' →
        ∀ m s, T.hier.Moves s → f' m s = f m s := by
  have hd' : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i := fun s hs =>
    fun i => Fintype.mem_piFinset.1 (hT.menu s hs ▸ hd s hs) i
  obtain ⟨f, hf⟩ := T.exists_plansAhead hT hy hd hu α g
  refine ⟨f, hf, ?_⟩
  intro f' hf' m s hs
  exact plansAhead_unique_on_moves hT hd' hunique hf' hf m s hs

/-- Literal existence and uniqueness of the whole behaviour function when every
situation is a move.  Without `hall`, `Team.PlansAhead` says nothing off moves. -/
theorem existsUnique_plansAhead_of_all_moves [Fintype J]
    (hT : T.Ok) {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {d : Sit ι St → Rb → Act} (hy : T.LotShares d y)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hu : ∀ i j, 0 ≤ u i j) (α g : Rb → ℝ)
    (hall : ∀ s, T.hier.Moves s)
    (hunique : ∀ i f m s, T.hier.Moves s → ∀ z z',
      PlansAheadBestPair T u y α g d i f m s z →
      PlansAheadBestPair T u y α g d i f m s z' → z = z') :
    ∃! f, T.PlansAhead u y α g d f := by
  obtain ⟨f, hf, h⟩ := exists_plansAhead_exactly_one_on_moves hT hy hd hu α g hunique
  refine ⟨f, hf, ?_⟩
  intro f' hf'
  funext m s
  exact h f' hf' m s (hall s)

end Team

end SafeAgents

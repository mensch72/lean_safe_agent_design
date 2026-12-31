import Trial.Rules.TeamTieBreak
import Trial.Rules.TeamPlansAheadUnique

/-!
# Selection by least total payment

`Team.PlansLeast` selects a best affordable pair and then minimizes the total payment among
best pairs.  This module makes that selection principle pointwise, proves that all selected
pairs have the same total, and gives a rank-induction uniqueness theorem.  Equal totals do not
in general determine payment vectors; the uniqueness theorems therefore assume explicitly that
`paymentTotal` is injective.  This hypothesis is automatic for a subsingleton account index.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

namespace Team

namespace LeastPaymentSelection

open OpenHier

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}

/-- A best affordable lottery/payment pair whose total payment is least among all best pairs. -/
def BestPairLeast [Fintype J] (T : Team H A Rb Act B Γ Θ ι St)
    (u : Rb → J → ℝ) (y : J → Sit ι St → Rb → (Act → ℝ) → ℝ)
    (G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) →
      Sit ι St → (Act → ℝ) → (J → ℕ) → ℝ)
    (i : Rb) (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ))
    (m : Rb → J → ℕ) (s : Sit ι St) (z : (Act → ℝ) × (J → ℕ)) : Prop :=
  BestPair T u y G i f m s z ∧
    ∀ z', BestPair T u y G i f m s z' → paymentTotal z.2 ≤ paymentTotal z'.2

/-- The pointwise least-payment predicate for the complete plans-ahead score. -/
def PlansAheadBestPairLeast [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
    (T : Team H A Rb Act B Γ Θ ι St)
    (u : Rb → J → ℝ) (y : J → Sit ι St → Rb → (Act → ℝ) → ℝ) (α g : Rb → ℝ)
    (d : Sit ι St → Rb → Act) (i : Rb)
    (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ))
    (m : Rb → J → ℕ) (s : Sit ι St) (z : (Act → ℝ) × (J → ℕ)) : Prop :=
  BestPairLeast T u y
    (fun i f m s r k => lotteryWorth (T.menu s i) (T.ownWish α g d f i m s k) r)
    i f m s z

/-- A best pair remains best when the score is transported along a score equality. -/
theorem bestPair_congr_of_score_eq
    {T : Team H A Rb Act B Γ Θ ι St} {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) →
      Sit ι St → (Act → ℝ) → (J → ℕ) → ℝ}
    {i : Rb} {f f' : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    {m : Rb → J → ℕ} {s : Sit ι St} {z : (Act → ℝ) × (J → ℕ)}
    (e : ∀ r k, G i f m s r k = G i f' m s r k)
    (hz : BestPair T u y G i f m s z) : BestPair T u y G i f' m s z := by
  refine ⟨hz.1, ?_⟩
  intro r hr k hk hkm
  rw [← e r k, ← e z.1 z.2]
  exact hz.2 r hr k hk hkm

/-- A least-payment best pair remains least-payment best under a score equality. -/
theorem bestPairLeast_congr_of_score_eq [Fintype J]
    {T : Team H A Rb Act B Γ Θ ι St} {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) →
      Sit ι St → (Act → ℝ) → (J → ℕ) → ℝ}
    {i : Rb} {f f' : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    {m : Rb → J → ℕ} {s : Sit ι St} {z : (Act → ℝ) × (J → ℕ)}
    (e : ∀ r k, G i f m s r k = G i f' m s r k)
    (hz : BestPairLeast T u y G i f m s z) : BestPairLeast T u y G i f' m s z := by
  refine ⟨bestPair_congr_of_score_eq e hz.1, ?_⟩
  intro z' hz'
  apply hz.2 z'
  exact bestPair_congr_of_score_eq (fun r k => (e r k).symm) hz'

/-- The global least-payment rule is exactly the pointwise least-payment best-pair rule at
every move. -/
theorem plansLeast_iff_bestPairLeast [Fintype J]
    {T : Team H A Rb Act B Γ Θ ι St} {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) →
      Sit ι St → (Act → ℝ) → (J → ℕ) → ℝ}
    {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)} :
    T.PlansLeast u y G f ↔
      ∀ m s, T.hier.Moves s → ∀ i, BestPairLeast T u y G i f m s (f m s i) := by
  constructor
  · intro h m s hs i
    refine ⟨h.1 m s hs i, ?_⟩
    intro z hz
    have hle : G i f m s z.1 z.2 ≤ G i f m s (f m s i).1 (f m s i).2 :=
      (h.1 m s hs i).2 z.1 hz.1.1 z.2 hz.1.2.1 hz.1.2.2
    have hle' : G i f m s (f m s i).1 (f m s i).2 ≤ G i f m s z.1 z.2 :=
      hz.2 (f m s i).1 (h.1 m s hs i).1.1 (f m s i).2
        (h.1 m s hs i).1.2.1 (h.1 m s hs i).1.2.2
    have heq : G i f m s z.1 z.2 = G i f m s (f m s i).1 (f m s i).2 :=
      le_antisymm hle hle'
    exact h.2 m s hs i z.1 hz.1.1 z.2 hz.1.2.1 hz.1.2.2 heq
  · intro h
    constructor
    · intro m s hs i
      exact (h m s hs i).1
    · intro m s hs i r hr k hk hkm heq
      apply (h m s hs i).2 (r, k)
      refine ⟨⟨hr, hk, hkm⟩, ?_⟩
      intro r' hr' k' hk' hkm'
      rw [heq]
      exact (h m s hs i).1.2 r' hr' k' hk' hkm'

/-- Every nonempty family of best pairs has a least-total-payment member.  This is the
indifference case: the selected set is nonempty, without any uniqueness assumption. -/
theorem exists_bestPairLeast [Fintype J]
    {T : Team H A Rb Act B Γ Θ ι St} {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) →
      Sit ι St → (Act → ℝ) → (J → ℕ) → ℝ}
    {i : Rb} {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    {m : Rb → J → ℕ} {s : Sit ι St}
    (h : ∃ z, BestPair T u y G i f m s z) :
    ∃ z, BestPairLeast T u y G i f m s z := by
  simpa only [BestPairLeast] using
    exists_least_payment (BestPair T u y G i f m s) (fun z => paymentTotal z.2) h

/-- All least-payment best pairs have the same total payment. -/
theorem bestPairLeast_paymentTotal_unique [Fintype J]
    {T : Team H A Rb Act B Γ Θ ι St} {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) →
      Sit ι St → (Act → ℝ) → (J → ℕ) → ℝ}
    {i : Rb} {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    {m : Rb → J → ℕ} {s : Sit ι St} {z z' : (Act → ℝ) × (J → ℕ)}
    (hz : BestPairLeast T u y G i f m s z) (hz' : BestPairLeast T u y G i f m s z') :
    paymentTotal z.2 = paymentTotal z'.2 :=
  le_antisymm (hz.2 z' hz'.1) (hz'.2 z hz.1)

/-- If total payment determines the payment vector and best pairs with a fixed vector are
unique, the least-payment best pair is unique. -/
theorem bestPairLeast_eq_of_injective [Fintype J]
    {T : Team H A Rb Act B Γ Θ ι St} {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) →
      Sit ι St → (Act → ℝ) → (J → ℕ) → ℝ}
    {i : Rb} {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    {m : Rb → J → ℕ} {s : Sit ι St}
    (hpay : Function.Injective (paymentTotal (J := J)))
    (hunique : ∀ z z', BestPair T u y G i f m s z → BestPair T u y G i f m s z' →
      z.2 = z'.2 → z = z')
    {z z' : (Act → ℝ) × (J → ℕ)}
    (hz : BestPairLeast T u y G i f m s z) (hz' : BestPairLeast T u y G i f m s z') :
    z = z' :=
  hunique z z' hz.1 hz'.1 (hpay (bestPairLeast_paymentTotal_unique hz hz'))

/-- Convex affordable lottery sets and injective total payment make the plans-ahead
least-payment best pair unique. -/
theorem plansAheadBestPairLeast_eq_of_convex
    [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
    {T : Team H A Rb Act B Γ Θ ι St} {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ} {α g : Rb → ℝ} {d : Sit ι St → Rb → Act}
    {i : Rb} {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    {m : Rb → J → ℕ} {s : Sit ι St}
    (hconv : ∀ k, Convex ℝ (AffordableLotteries T u y s i k))
    (hpay : Function.Injective (paymentTotal (J := J)))
    {z z' : (Act → ℝ) × (J → ℕ)}
    (hz : PlansAheadBestPairLeast T u y α g d i f m s z)
    (hz' : PlansAheadBestPairLeast T u y α g d i f m s z') : z = z' := by
  have hp : z.2 = z'.2 := hpay (bestPairLeast_paymentTotal_unique hz hz')
  exact plansAheadBestPair_eq_of_convex hconv hp hz.1 hz'.1

/-- Two least-payment planning behaviours agree on moves when the score reads lower-rank
moves only and each pointwise least-payment best pair is unique. -/
theorem plansLeast_unique_on_moves [Fintype J]
    {T : Team H A Rb Act B Γ Θ ι St} {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) →
      Sit ι St → (Act → ℝ) → (J → ℕ) → ℝ}
    (hG : ∀ i f f' m s, T.hier.Moves s →
      (∀ m' s', T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s →
        f m' s' = f' m' s') →
      ∀ r k, G i f m s r k = G i f' m s r k)
    (hunique : ∀ i f m s, T.hier.Moves s → ∀ z z',
      BestPairLeast T u y G i f m s z → BestPairLeast T u y G i f m s z' → z = z')
    {f f' : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (hf : T.PlansLeast u y G f) (hf' : T.PlansLeast u y G f') :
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
      have hi : BestPairLeast T u y G i f m s (f m s i) :=
        (plansLeast_iff_bestPairLeast).1 hf m s hs i
      have hi' : BestPairLeast T u y G i f' m s (f' m s i) :=
        (plansLeast_iff_bestPairLeast).1 hf' m s hs i
      have hi'_f : BestPairLeast T u y G i f m s (f' m s i) :=
        bestPairLeast_congr_of_score_eq (fun r k => (e r k).symm) hi'
      exact hunique i f m s hs _ _ hi hi'_f
  exact fun m s hs => un (T.hier.base.rank s + 1) m s (Nat.lt_succ_self _) hs

/-- For the complete plans-ahead rule, convexity and injective total payment give uniqueness
of every least-payment behaviour on moves. -/
theorem plansAheadLeast_unique_on_moves_of_convex
    [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
    (T : Team H A Rb Act B Γ Θ ι St) (hT : T.Ok) {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ} {α g : Rb → ℝ} {d : Sit ι St → Rb → Act}
    (hd : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i)
    (hconv : ∀ s, T.hier.Moves s → ∀ i k,
      Convex ℝ (AffordableLotteries T u y s i k))
    (hpay : Function.Injective (paymentTotal (J := J)))
    {f f' : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (hf : T.PlansAheadLeast u y α g d f) (hf' : T.PlansAheadLeast u y α g d f') :
    ∀ m s, T.hier.Moves s → f m s = f' m s := by
  refine plansLeast_unique_on_moves (T := T) (u := u) (y := y)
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
    change PlansAheadBestPairLeast T u y α g d i f₀ m s z at hz
    change PlansAheadBestPairLeast T u y α g d i f₀ m s z' at hz'
    exact plansAheadBestPairLeast_eq_of_convex (T := T) (u := u) (y := y)
      (α := α) (g := g) (d := d) (i := i) (f := f₀) (m := m) (s := s)
      (fun k => hconv s hs i k) hpay hz hz'

/-- Existence and uniqueness on moves for the complete rule refined by least total payment. -/
theorem exists_plansAheadLeast_exactly_one_on_moves_of_convex
    [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
    (T : Team H A Rb Act B Γ Θ ι St) (hT : T.Ok) {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ} {d : Sit ι St → Rb → Act}
    (hy : T.LotShares d y) (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hu : ∀ i j, 0 ≤ u i j) (α g : Rb → ℝ)
    (hconv : ∀ s, T.hier.Moves s → ∀ i k,
      Convex ℝ (AffordableLotteries T u y s i k))
    (hpay : Function.Injective (paymentTotal (J := J))) :
    ∃ f, T.PlansAheadLeast u y α g d f ∧
      ∀ f', T.PlansAheadLeast u y α g d f' →
        ∀ m s, T.hier.Moves s → f' m s = f m s := by
  have hd' : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i := fun s hs =>
    fun i => Fintype.mem_piFinset.1 (hT.menu s hs ▸ hd s hs) i
  obtain ⟨f, hf⟩ := T.exists_plansAheadLeast hT hy hd hu α g
  refine ⟨f, hf, ?_⟩
  intro f' hf' m s hs
  exact plansAheadLeast_unique_on_moves_of_convex T hT hd' hconv hpay hf' hf m s hs

/-- On a subsingleton account index, total payment determines the whole payment vector. -/
theorem paymentTotal_injective_of_subsingleton [Fintype J] [Subsingleton J] :
    Function.Injective (paymentTotal (J := J)) := by
  intro k k' h
  funext j
  have hk : paymentTotal k = k j := by
    simp only [paymentTotal]
    apply Finset.sum_eq_single j
    · intro j' _ hji
      exact (hji (Subsingleton.elim j' j)).elim
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  have hk' : paymentTotal k' = k' j := by
    simp only [paymentTotal]
    apply Finset.sum_eq_single j
    · intro j' _ hji
      exact (hji (Subsingleton.elim j' j)).elim
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rwa [hk, hk'] at h

/-- Literal existence and uniqueness of the whole least-payment behaviour when every situation
is a move and there is at most one account.  The selected behaviour also fits the original
plans-ahead rule by `PlansAheadLeast.plansAhead`. -/
theorem existsUnique_plansAheadLeast_of_all_moves_of_convex
    [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J] [Subsingleton J]
    (T : Team H A Rb Act B Γ Θ ι St) (hT : T.Ok) {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ} {d : Sit ι St → Rb → Act}
    (hy : T.LotShares d y) (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hu : ∀ i j, 0 ≤ u i j) (α g : Rb → ℝ) (hall : ∀ s, T.hier.Moves s)
    (hconv : ∀ s, T.hier.Moves s → ∀ i k,
      Convex ℝ (AffordableLotteries T u y s i k)) :
    ∃! f, T.PlansAheadLeast u y α g d f := by
  obtain ⟨f, hf, h⟩ := exists_plansAheadLeast_exactly_one_on_moves_of_convex
    T hT hy hd hu α g hconv paymentTotal_injective_of_subsingleton
  refine ⟨f, hf, ?_⟩
  intro f' hf'
  funext m s
  exact h f' hf' m s (hall s)

end LeastPaymentSelection

end Team

end SafeAgents

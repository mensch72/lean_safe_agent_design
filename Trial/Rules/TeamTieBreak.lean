import Trial.Rules.HierTeamReal

/-!
# A least-payment tie-break for the complete team rule

`Team.Plans` chooses a best lottery/payment pair, but does not say which pair to
choose when several pairs have the same value.  This file adds the secondary
condition that the total number of units paid is least among all pairs tied for
the best value.  The construction is backward induction, just as for
`Team.exists_plans`; the secondary condition is preserved because the score
only reads later choices.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

namespace Team

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}

/-- The total number of units in a payment vector. -/
def paymentTotal [Fintype J] (k : J → ℕ) : ℕ := ∑ j, k j

/-- A nonempty set of natural-number-valued payments has a least element. -/
theorem exists_least_payment {α : Type} (P : α → Prop) (pay : α → ℕ)
    (h : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → pay x ≤ pay y := by
  classical
  let Q : ℕ → Prop := fun n => ∃ x, P x ∧ pay x = n
  have hQ : ∃ n, Q n := by
    obtain ⟨x, hx⟩ := h
    exact ⟨pay x, x, hx, rfl⟩
  obtain ⟨x, hx, hpx⟩ := Nat.find_spec hQ
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [hpx]
  exact Nat.find_min' hQ ⟨y, hy, rfl⟩

/-- A canonical choice of a least-payment element, using classical choice. -/
noncomputable def leastPaymentChoice {α : Type} (P : α → Prop) (pay : α → ℕ)
    (h : ∃ x, P x) : α := Classical.choose (exists_least_payment P pay h)

/-- The canonical least-payment choice has the stated specification. -/
theorem leastPaymentChoice_spec {α : Type} (P : α → Prop) (pay : α → ℕ)
    (h : ∃ x, P x) : P (leastPaymentChoice P pay h) ∧
      ∀ y, P y → pay (leastPaymentChoice P pay h) ≤ pay y :=
  Classical.choose_spec (exists_least_payment P pay h)

variable (T : Team H A Rb Act B Γ Θ ι St)

/-- `Team.Plans` with a least-total-payment tie-break.  The second conjunct
compares only pairs whose score is equal to the selected score; by the first
conjunct these are precisely the other best pairs. -/
def PlansLeast [Fintype J] (u : Rb → J → ℝ)
    (y : J → Sit ι St → Rb → (Act → ℝ) → ℝ)
    (G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) →
      Sit ι St → (Act → ℝ) → (J → ℕ) → ℝ)
    (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) : Prop :=
  T.Plans u y G f ∧ ∀ m s, T.hier.Moves s → ∀ i,
    ∀ r ∈ lawsOn (T.menu s i).toList, ∀ k : J → ℕ,
      (∀ j, y j s i r ≤ u i j * k j) → (∀ j, k j ≤ m i j) →
      G i f m s r k = G i f m s (f m s i).1 (f m s i).2 →
      paymentTotal (f m s i).2 ≤ paymentTotal k

/-- The tie-break refines the original team rule. -/
theorem PlansLeast.plans [Fintype J] {u : Rb → J → ℝ}
    {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
    {G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) →
      Sit ι St → (Act → ℝ) → (J → ℕ) → ℝ}
    {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (h : T.PlansLeast u y G f) : T.Plans u y G f := h.1

variable {T} {d : Sit ι St → Rb → Act} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
  {u : Rb → J → ℝ}
  {G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) →
    Sit ι St → (Act → ℝ) → (J → ℕ) → ℝ}
  {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}

/-- If two tie-broken behaviors have the same score function at a choice, their
total payments agree.  This is uniqueness of the secondary criterion, not of
the individual account vector. -/
theorem PlansLeast.paymentTotal_unique [Fintype J]
    {f' : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (h : T.PlansLeast u y G f) (h' : T.PlansLeast u y G f')
    (m : Rb → J → ℕ) (s : Sit ι St) (hs : T.hier.Moves s) (i : Rb)
    (e : ∀ r k, G i f m s r k = G i f' m s r k) :
    paymentTotal (f m s i).2 = paymentTotal (f' m s i).2 := by
  have hf := h.1 m s hs i
  have hf' := h'.1 m s hs i
  have hle : G i f m s (f' m s i).1 (f' m s i).2 ≤
      G i f m s (f m s i).1 (f m s i).2 :=
    hf.2 _ hf'.1.1 _ hf'.1.2.1 hf'.1.2.2
  have hle' : G i f' m s (f m s i).1 (f m s i).2 ≤
      G i f' m s (f' m s i).1 (f' m s i).2 :=
    hf'.2 _ hf.1.1 _ hf.1.2.1 hf.1.2.2
  rw [← e (f m s i).1 (f m s i).2, ← e (f' m s i).1 (f' m s i).2] at hle'
  have heq : G i f m s (f' m s i).1 (f' m s i).2 =
      G i f m s (f m s i).1 (f m s i).2 := le_antisymm hle hle'
  have hforward := h.2 m s hs i (f' m s i).1 hf'.1.1 (f' m s i).2
    hf'.1.2.1 hf'.1.2.2 heq
  have heq' : G i f' m s (f m s i).1 (f m s i).2 =
      G i f' m s (f' m s i).1 (f' m s i).2 := by
    rw [← e (f m s i).1 (f m s i).2, ← e (f' m s i).1 (f' m s i).2]
    exact heq.symm
  have hback := h'.2 m s hs i (f m s i).1 hf.1.1 (f m s i).2
    hf.1.2.1 hf.1.2.2 heq'
  exact le_antisymm hforward hback

/-- A best pair can be chosen with least total payment among all best pairs. -/
theorem exists_plansLeast [DecidableEq Act] [Fintype J] (hy : T.LotShares d y)
    (hd : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i) (hu : ∀ i j, 0 ≤ u i j)
    (hG : ∀ i f m s, T.hier.Moves s → ∀ k, ContinuousOn (fun r => G i f m s r k)
      (lawsOn (T.menu s i).toList))
    (hl : ∀ i f f' m s, T.hier.Moves s →
      (∀ m' s', T.hier.base.rank s' < T.hier.base.rank s → f m' s' = f' m' s') → ∀ r k,
        G i f m s r k = G i f' m s r k) : ∃ f, T.PlansLeast u y G f := by
  classical
  let good : ((Rb → J → ℕ) × Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) →
      (Rb → J → ℕ) × Sit ι St → (Rb → (Act → ℝ) × (J → ℕ)) → Prop := fun f x z =>
    T.hier.Moves x.2 → ∀ i,
      (((z i).1 ∈ lawsOn (T.menu x.2 i).toList ∧
        (∀ j, y j x.2 i (z i).1 ≤ u i j * (z i).2 j) ∧ ∀ j, (z i).2 j ≤ x.1 i j) ∧
        ∀ r ∈ lawsOn (T.menu x.2 i).toList, ∀ k : J → ℕ,
          (∀ j, y j x.2 i r ≤ u i j * k j) → (∀ j, k j ≤ x.1 i j) →
          G i (fun m s => f (m, s)) x.1 x.2 r k ≤
            G i (fun m s => f (m, s)) x.1 x.2 (z i).1 (z i).2) ∧
      ∀ r ∈ lawsOn (T.menu x.2 i).toList, ∀ k : J → ℕ,
        (∀ j, y j x.2 i r ≤ u i j * k j) → (∀ j, k j ≤ x.1 i j) →
        G i (fun m s => f (m, s)) x.1 x.2 r k =
          G i (fun m s => f (m, s)) x.1 x.2 (z i).1 (z i).2 →
        paymentTotal (z i).2 ≤ paymentTotal k
  have ex : ∀ f x, ∃ z, good f x z := fun f x => by
    by_cases hs : T.hier.Moves x.2
    · let best : Rb → ((Act → ℝ) × (J → ℕ)) → Prop := fun i z =>
        ((z.1 ∈ lawsOn (T.menu x.2 i).toList ∧
          (∀ j, y j x.2 i z.1 ≤ u i j * z.2 j) ∧ ∀ j, z.2 j ≤ x.1 i j) ∧
          ∀ r ∈ lawsOn (T.menu x.2 i).toList, ∀ k : J → ℕ,
            (∀ j, y j x.2 i r ≤ u i j * k j) → (∀ j, k j ≤ x.1 i j) →
            G i (fun m s => f (m, s)) x.1 x.2 r k ≤
              G i (fun m s => f (m, s)) x.1 x.2 z.1 z.2)
      have h1 : ∀ i, ∃ z, best i z := fun i => by
        exact exists_best_pair (sure_mem (hd x.2 hs) i)
          (fun j => hy.plan j x.2 hs i) (fun j C hC => hy.closed j x.2 hs i C hC)
          (hu i) (x.1 i) (hG i (fun m s => f (m, s)) x.1 x.2 hs)
      have h2 : ∀ i, ∃ z, best i z ∧ ∀ z', best i z' → paymentTotal z.2 ≤ paymentTotal z'.2 :=
        fun i => exists_least_payment (best i) (fun z => paymentTotal z.2) (h1 i)
      choose z hz hmin using h2
      refine ⟨z, fun _ i => ⟨?_, ?_⟩⟩
      · exact hz i
      · intro r hr k hk hkm heq
        apply hmin i (r, k)
        refine ⟨⟨hr, hk, hkm⟩, fun r' hr' k' hk' hkm' => ?_⟩
        rw [heq]
        exact (hz i).2 r' hr' k' hk' hkm'
    · exact ⟨fun _ => (0, 0), fun h => absurd h hs⟩
  have same : ∀ f f' x, (∀ x', T.hier.base.rank x'.2 < T.hier.base.rank x.2 → f x' = f' x') →
      ∀ z, good f x z → good f' x z := fun f f' x h z hz hs i => by
    have e : ∀ r k, G i (fun m s => f (m, s)) x.1 x.2 r k =
        G i (fun m s => f' (m, s)) x.1 x.2 r k :=
      hl i _ _ x.1 x.2 hs fun m' s' h' => h (m', s') h'
    refine ⟨⟨(hz hs i).1.1, fun p hp k h1 h2 => ?_⟩, ?_⟩
    · rw [← e, ← e]
      exact (hz hs i).1.2 p hp k h1 h2
    · intro r hr k hk hkm heq
      apply (hz hs i).2 r hr k hk hkm
      rw [e, e]
      exact heq
  obtain ⟨f, hf⟩ := OpenHier.exists_backward
    (fun x : (Rb → J → ℕ) × Sit ι St => T.hier.base.rank x.2) ex same
  refine ⟨fun m s => f (m, s), ?_⟩
  constructor
  · intro m s hs i
    exact (hf (m, s) hs i).1
  · intro m s hs i r hr k hk hkm heq
    exact (hf (m, s) hs i).2 r hr k hk hkm heq

/-- The complete team rule with the least-total-payment secondary criterion. -/
def PlansAheadLeast [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
    (u : Rb → J → ℝ) (y : J → Sit ι St → Rb → (Act → ℝ) → ℝ) (α g : Rb → ℝ)
    (d : Sit ι St → Rb → Act)
    (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) : Prop :=
  T.PlansLeast u y (fun i f m s r k =>
    OpenHier.lotteryWorth (T.menu s i) (T.ownWish α g d f i m s k) r) f

/-- The refined complete rule implies the original complete rule, and hence all
of its existing promise theorems apply unchanged. -/
theorem PlansAheadLeast.plansAhead [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
    {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ} {α g : Rb → ℝ}
    {d : Sit ι St → Rb → Act}
    {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (h : T.PlansAheadLeast u y α g d f) : T.PlansAhead u y α g d f := h.1

/-- The complete team rule has a behavior with the least-total-payment
 tie-break, under the same hypotheses as `Team.exists_plansAhead`. -/
theorem exists_plansAheadLeast [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
    (hT : T.Ok) (hy : T.LotShares d y)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hu : ∀ i j, 0 ≤ u i j)
    (α g : Rb → ℝ) : ∃ f, T.PlansAheadLeast u y α g d f := by
  have hc : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i := fun s hs =>
    Fintype.mem_piFinset.1 (hT.menu s hs ▸ hd s hs)
  unfold PlansAheadLeast
  refine exists_plansLeast hy hc hu
    (fun _ _ _ _ _ _ => (OpenHier.lotteryWorth_cont _ _).continuousOn)
    fun i f f' m s hs h r k => sum_congr rfl fun x hx => congrArg (r x * · + _) ?_
  refine (T.robot i).realWish_below (hT.robot i) (α i) (g i) hs
    (fun m s' _ h2 => ⟨?_, ?_⟩) _ ?_
  · funext i j
    rw [spent, spent, h m s' h2]
  · rw [lots, lots, h m s' h2]
  · show Function.update (d s) i x ∈ T.hier.base.menuAt s
    rw [hT.menu s hs]
    refine Fintype.mem_piFinset.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hx
    · rw [Function.update_of_ne hj]
      exact hc s hs j

end Team

end SafeAgents

import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Monoid
import Trial.Levels.FamilyCountValue

/-!
# Trial: when the count of a family is a sum over sequences (plan task 6.1)

The count of trajectory goals is a sum over sequences of waypoints. Where the description can pass
from one model to another and back, sequences of any length occur and the sum can be infinite. The
joined system of the count can then still have exactly one solution, which is no count. The rows of
the count can add up to more than 1, so `ModelFamily.wellPosed_iff` does not decide it either.

* `cutSolve c k 0 n` of the core is the sum over all plays of at most `n` steps, moves and
  hand-overs. For weights and constants that are not negative it is at most every solution that is
  nowhere negative (`cutSolve_zero_le`), these sums are bounded exactly if there is such a solution
  (`exists_nonneg_solution_iff`), and then their limit is the least one (`iSup_cutSolve_isLeast`).
* `ModelFamily.wellPosed_of_nonneg`: a finite family with positive payments and inputs and without
  a circle of hand-overs alone is well posed as soon as it has a value that is nowhere negative.
* `ModelFamily.sums_bounded_iff`: so the sum over all sequences is finite exactly if the family is
  well posed *and* its value is nowhere negative; the value is then that sum
  (`ModelFamily.value_eq_iSup`).
* Well posed alone is not enough: `FamilyCountLoops.lean` has a well posed count family with the
  value −50/31.

`ModelFamily.wellPosed_iff` stays the test where the terms of each state add up to at most 1
(`countFamily_wellPosed_iff`).
-/

namespace SafeAgents

open Filter Topology

/-! ## Sums over plays of bounded length -/

section Sums

variable {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The sum over the plays of bounded length is at most every solution that is nowhere negative.**

* `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the states and the scalars,
  an ordered field (implicit)
* `k`, `hk`: the kernel, with weights that are not negative
* `c`: the constant (implicit)
* `v`, `h0`, `hv`: a function that is nowhere negative and at least one step of the system
* `n`, `x`: the number of steps and the state

The result is `cutSolve c k 0 n x ≤ v x`. -/
theorem cutSolve_zero_le {k : Kern K X X} (hk : ∀ x, Meas.NonNeg (k x)) {c v : X → K}
    (h0 : ∀ x, 0 ≤ v x) (hv : ∀ x, c x + Meas.expect (k x) v ≤ v x) (n : ℕ) (x : X) :
    cutSolve c k 0 n x ≤ v x := by
  have key : ∀ m x, rankRec (linStep c k) 0 m x ≤ v x := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      exact fun x => (add_le_add le_rfl (Meas.expect_mono (hk x) fun y _ => ih y)).trans (hv x)
  exact key (n + 1) x

/-- the sums over the plays of bounded length grow with the bound, for constants and weights that
are not negative.

* `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as in `cutSolve_zero_le`
* `k`, `hk`, `c`, `hc`: the kernel and the constant, not negative
* `x`: the state

The result is that `n ↦ cutSolve c k 0 n x` is monotone. -/
theorem cutSolve_zero_mono {k : Kern K X X} (hk : ∀ x, Meas.NonNeg (k x)) {c : X → K}
    (hc : ∀ x, 0 ≤ c x) (x : X) : Monotone fun n => cutSolve c k 0 n x := by
  have key : ∀ m x, rankRec (linStep c k) 0 m x ≤ rankRec (linStep c k) 0 (m + 1) x := by
    intro m
    induction m with
    | zero => exact fun x => add_nonneg (hc x) (Meas.expect_nonneg (hk x) fun _ _ => le_rfl)
    | succ m ih => exact fun x => add_le_add le_rfl (Meas.expect_mono (hk x) fun y _ => ih y)
  exact monotone_nat_of_le_succ fun n => key (n + 1) x

end Sums

section Real

variable {X : Type} {k : Kern ℝ X X} {c : X → ℝ}

/-- **The limit of the sums over the plays is the least solution that is nowhere negative**, where
the sums are bounded.

* `X`: the states (implicit)
* `k`, `hk`, `c`, `hc`: the kernel and the constant, not negative
* `hb`: the sums over the plays of bounded length are bounded at every state

The result is that their supremum is the least of these solutions of `v = c + K v`. -/
theorem iSup_cutSolve_isLeast (hk : ∀ x, Meas.NonNeg (k x)) (hc : ∀ x, 0 ≤ c x)
    (hb : ∀ x, BddAbove (Set.range fun n => cutSolve c k 0 n x)) :
    IsLeast {v : X → ℝ | (∀ x, 0 ≤ v x) ∧ ∀ x, v x = c x + Meas.expect (k x) v}
      fun x => ⨆ n, cutSolve c k 0 n x := by
  have ht : ∀ x, Tendsto (fun n => cutSolve c k 0 n x) atTop (𝓝 (⨆ n, cutSolve c k 0 n x)) :=
    fun x => tendsto_atTop_ciSup (cutSolve_zero_mono hk hc x) (hb x)
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, fun v hv x => ?_⟩
  · have h1 : 0 ≤ cutSolve c k 0 0 x :=
      add_nonneg (hc x) (Meas.expect_nonneg (hk x) fun _ _ => le_rfl)
    exact h1.trans (le_ciSup (hb x) 0)
  · have h1 := (tendsto_add_atTop_iff_nat 1).2 (ht x)
    have h2 : Tendsto (fun n => cutSolve c k 0 (n + 1) x) atTop
        (𝓝 (c x + Meas.expect (k x) fun y => ⨆ n, cutSolve c k 0 n y)) :=
      tendsto_const_nhds.add (tendsto_finsetSum _ fun y _ => (ht y).const_mul (k x y))
    exact tendsto_nhds_unique h1 h2
  · exact ciSup_le fun n => cutSolve_zero_le hk hv.1 (fun x => (hv.2 x).ge) n x

/-- **The sums over the plays are bounded exactly if there is a solution that is nowhere
negative.**

* `X`: the states (implicit)
* `k`, `hk`, `c`, `hc`: the kernel and the constant, not negative

The result is the equivalence. -/
theorem exists_nonneg_solution_iff (hk : ∀ x, Meas.NonNeg (k x)) (hc : ∀ x, 0 ≤ c x) :
    (∃ v : X → ℝ, (∀ x, 0 ≤ v x) ∧ ∀ x, v x = c x + Meas.expect (k x) v) ↔
      ∀ x, BddAbove (Set.range fun n => cutSolve c k 0 n x) := by
  constructor
  · rintro ⟨v, h0, hv⟩ x
    exact ⟨v x, Set.forall_mem_range.2 fun n => cutSolve_zero_le hk h0 (fun x => (hv x).ge) n x⟩
  · exact fun hb => ⟨_, (iSup_cutSolve_isLeast hk hc hb).1⟩

end Real

/-! ## Families -/

namespace ModelFamily

variable {K ι : Type} {St : ι → Type}

section Field

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the weights of the joined kernel are not negative if those of the models and of the entry laws
are not.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field (implicit)
* `ι`, `St`: the indices of the models and their states (implicit)
* `F`, `r`: the family and the rule (implicit)
* `hε`: every entry law has weights that are not negative
* `hk`: so has every row of every model
* `p`: the place

The result is `Meas.NonNeg (F.joinKern r p)`. -/
theorem joinKern_nonNeg {F : ModelFamily K K ι St} {r : PassRule ι St}
    (hε : ∀ i j x ε, (F.link i j).hand x = some ε → Meas.NonNeg ε)
    (hk : ∀ i x, Meas.NonNeg ((F.model i).kern x)) (p : Place ι St) :
    Meas.NonNeg (F.joinKern r p) := by
  cases hp : F.handAt r p with
  | some μ =>
    obtain ⟨j, ε, -, h, rfl⟩ := handAt_some hp
    rw [F.joinKern_hand hp]
    exact Finsupp.mapDomain_nonneg (hε _ _ _ _ h)
  | none =>
    cases he : (F.model p.1).exit p.2 with
    | true => rw [F.joinKern_stop hp he]; exact le_rfl
    | false => rw [F.joinKern_move hp he]; exact Finsupp.mapDomain_nonneg (hk _ _)

/-- from every place play can reach a place that is not handed over, if no circle consists of
hand-overs alone.

* `K`, `ι`, `St`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as in
  `joinKern_nonNeg`
* `F`, `r`: the family and the rule (implicit)
* `hε`: every entry law is a probability
* `hη`: there is no circle of hand-overs without a move
* `p`: the place

The result is a place that `p` passes on to and that is not handed over. -/
theorem exists_passes_inUse {F : ModelFamily K K ι St} {r : PassRule ι St}
    (hε : ∀ i j, (F.link i j).EntryProb) (hη : F.HandEnds r) (p : Place ι St) :
    ∃ q, Passes (F.joinKern r) p q ∧ F.handAt r q = none := by
  obtain ⟨η, hη⟩ := hη
  induction hm : η p using Nat.strong_induction_on generalizing p with
  | _ m ih =>
    cases hp : F.handAt r p with
    | none => exact ⟨p, Relation.ReflTransGen.refl, hp⟩
    | some ε =>
      have hprob : Meas.IsProb ε := by
        obtain ⟨j, ε', -, h, rfl⟩ := handAt_some hp
        exact (hε _ _ _ _ h).map _
      obtain ⟨q, hq⟩ : ε.support.Nonempty := by
        by_contra hne
        have h1 := hprob.2
        rw [Finsupp.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 hne)] at h1
        exact zero_ne_one h1
      obtain ⟨q', hpass, hq'⟩ := ih (η q) (hm ▸ hη p ε hp q hq) q rfl
      exact ⟨q', Relation.ReflTransGen.head (by rwa [F.joinKern_hand hp]) hpass, hq'⟩

/-- **A value that is nowhere negative is positive**, if the payments in use and the inputs are
positive, and no circle consists of hand-overs alone.

* `K`, `ι`, `St`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as in
  `joinKern_nonNeg`
* `F`, `r`, `b`: the family, the rule and the inputs (implicit)
* `hε`: every entry law is a probability
* `hk`: the weights of the moves are not negative
* `hη`: there is no circle of hand-overs without a move
* `hc`: the constant is positive at every place that is not handed over
* `v`, `hv`, `h0`: a value of the family that is nowhere negative
* `p`: the place

The result is `0 < v p`. -/
theorem value_pos {F : ModelFamily K K ι St} {r : PassRule ι St} {b v : Place ι St → K}
    (hε : ∀ i j, (F.link i j).EntryProb) (hk : ∀ i x, Meas.NonNeg ((F.model i).kern x))
    (hη : F.HandEnds r) (hc : ∀ p, F.handAt r p = none → 0 < F.joinPay r b p)
    (hv : F.IsValue r b v) (h0 : ∀ p, 0 ≤ v p) (p : Place ι St) : 0 < v p := by
  have hn := joinKern_nonNeg (r := r) (fun i j x ε h => (hε i j x ε h).1) hk
  obtain ⟨η, hη⟩ := hη
  induction hm : η p using Nat.strong_induction_on generalizing p with
  | _ m ih =>
    cases hp : F.handAt r p with
    | none =>
      rw [(F.isValue_iff r b v).1 hv p]
      exact add_pos_of_pos_of_nonneg (hc p hp) (Meas.expect_nonneg (hn p) fun q _ => h0 q)
    | some ε =>
      have hprob : Meas.IsProb ε := by
        obtain ⟨j, ε', -, h, rfl⟩ := handAt_some hp
        exact (hε _ _ _ _ h).map _
      have hs : ε.support.Nonempty := by
        by_contra hne
        have h1 := hprob.2
        rw [Finsupp.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 hne)] at h1
        exact zero_ne_one h1
      rw [hv.hand p ε hp]
      exact Finset.sum_pos (fun q hq => mul_pos (lt_of_le_of_ne (hprob.1 q)
        (Ne.symm (Finsupp.mem_support_iff.1 hq))) (ih (η q) (hm ▸ hη p ε hp q hq) q rfl)) hs

/-- **A family with a value that is nowhere negative is well posed**, if it is finite, its payments
in use and its inputs are positive, and no circle consists of hand-overs alone. No bound of the rows
is asked.

* `K`, `ι`, `St`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as in
  `joinKern_nonNeg`
* `[Finite ι]`, `[∀ i, Finite (St i)]`: finitely many models with finitely many states
* `F`, `r`, `b`, `hε`, `hk`, `hη`, `hc`, `v`, `hv`, `h0`: as in `value_pos`

The result is that the joined system has exactly one solution, for all constants. -/
theorem wellPosed_of_nonneg [Finite ι] [∀ i, Finite (St i)] {F : ModelFamily K K ι St}
    {r : PassRule ι St} {b v : Place ι St → K} (hε : ∀ i j, (F.link i j).EntryProb)
    (hk : ∀ i x, Meas.NonNeg ((F.model i).kern x)) (hη : F.HandEnds r)
    (hc : ∀ p, F.handAt r p = none → 0 < F.joinPay r b p) (hv : F.IsValue r b v)
    (h0 : ∀ p, 0 ≤ v p) : WellPosed K (F.joinKern r) := by
  have hn := joinKern_nonNeg (r := r) (fun i j x ε h => (hε i j x ε h).1) hk
  have he := (F.isValue_iff r b v).1 hv
  refine (wellPosed_iff_loses hn (value_pos hε hk hη hc hv h0) fun p => ?_).2 fun p => ?_
  · have h1 : 0 ≤ F.joinPay r b p := by
      cases hp : F.handAt r p with
      | none => exact (hc p hp).le
      | some ε => exact (F.joinPay_hand b hp).ge
    linarith [he p]
  · obtain ⟨q, hpass, hq⟩ := exists_passes_inUse hε hη p
    exact ⟨q, hpass, by linarith [he q, hc q hq]⟩

end Field

section Real

variable [Finite ι] [∀ i, Finite (St i)] {F : ModelFamily ℝ ℝ ι St} {r : PassRule ι St}
  {b : Place ι St → ℝ}

/-- **When the sum over all sequences is finite**: exactly if the family is well posed and its value
is nowhere negative; for positive payments and inputs and without a circle of hand-overs alone.

* `ι`, `St`, `[Finite ι]`, `[∀ i, Finite (St i)]`: finitely many models with finitely many states
* `F`, `r`, `b`, `hε`, `hk`, `hη`, `hc`: as in `wellPosed_of_nonneg`, over ℝ

The result is the equivalence with bounded sums over the plays of bounded length. -/
theorem sums_bounded_iff (hε : ∀ i j, (F.link i j).EntryProb)
    (hk : ∀ i x, Meas.NonNeg ((F.model i).kern x)) (hη : F.HandEnds r)
    (hc : ∀ p, F.handAt r p = none → 0 < F.joinPay r b p) :
    (∀ p, BddAbove (Set.range fun n => cutSolve (F.joinPay r b) (F.joinKern r) 0 n p)) ↔
      WellPosed ℝ (F.joinKern r) ∧ ∀ p, 0 ≤ F.value r b p := by
  have hn := joinKern_nonNeg (r := r) (fun i j x ε h => (hε i j x ε h).1) hk
  have hc0 : ∀ p, 0 ≤ F.joinPay r b p := fun p => by
    cases hp : F.handAt r p with
    | none => exact (hc p hp).le
    | some ε => exact (F.joinPay_hand b hp).ge
  rw [← exists_nonneg_solution_iff hn hc0]
  constructor
  · rintro ⟨v, h0, hv⟩
    have hv' := (F.isValue_iff r b v).2 hv
    have hw := wellPosed_of_nonneg hε hk hη hc hv' h0
    exact ⟨hw, fun p => (congrFun (hv'.eq_value hw) p) ▸ h0 p⟩
  · rintro ⟨hw, h0⟩
    exact ⟨F.value r b, h0, (F.isValue_iff r b _).1 (value_isValue hw b)⟩

/-- **The value is the sum over all sequences**, where this sum is finite.

* `ι`, `St`, `[Finite ι]`, `[∀ i, Finite (St i)]`, `F`, `r`, `b`, `hε`, `hk`, `hη`, `hc`: as in
  `sums_bounded_iff`
* `hw`, `h0`: the family is well posed and its value nowhere negative
* `p`: the place

The result is that the value is the supremum of the sums over the plays of at most `n` steps. -/
theorem value_eq_iSup (hε : ∀ i j, (F.link i j).EntryProb)
    (hk : ∀ i x, Meas.NonNeg ((F.model i).kern x)) (hη : F.HandEnds r)
    (hc : ∀ p, F.handAt r p = none → 0 < F.joinPay r b p) (hw : WellPosed ℝ (F.joinKern r))
    (h0 : ∀ p, 0 ≤ F.value r b p) (p : Place ι St) :
    F.value r b p = ⨆ n, cutSolve (F.joinPay r b) (F.joinKern r) 0 n p := by
  have hn := joinKern_nonNeg (r := r) (fun i j x ε h => (hε i j x ε h).1) hk
  have hc0 : ∀ p, 0 ≤ F.joinPay r b p := fun p => by
    cases hp : F.handAt r p with
    | none => exact (hc p hp).le
    | some ε => exact (F.joinPay_hand b hp).ge
  have hl := iSup_cutSolve_isLeast hn hc0 ((sums_bounded_iff hε hk hη hc).2 ⟨hw, h0⟩)
  exact (congrFun (((F.isValue_iff r b _).2 hl.1.2).eq_value hw) p).symm

end Real

end ModelFamily

end SafeAgents

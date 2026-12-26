import SafeAgents.Mind.CodeFixedPoint

/-!
# MARKED fixed-point construction, for codes with a meaning (plan task 5.4, HX-4)

The equation `v = b + A v` of `SafeAgents/Mind/CodeFixedPoint.lean`, read off from a meaning map:
the codes are held in the states of the meanings, and the value of a code may read its own value.

* **Linear values.**  `linValue_add`, `map_linValue` (a linear map passes through a linear value),
  `linValue_rel` (so does a relation that is closed under sums and non-negative factors).
* **The coefficients.**  `LinearInnerMetric`: a metric in which the inner value enters linearly;
  `innerConst` is `b`; `innerCoeff` is `A`: `A c c'` is the expected total weight with which the
  value of `c` counts the value of `c'`, over the moves that land where `c'` is held.
  `innerStep_eq_coeff`: the value of a code is `b c + ∑ c', A c c' * q c'`.
* **Discounting as an expected weight.**  `innerCoeff_sum_le`: `∑ c', |A c c'|` is at most the
  linear value of `|lam|`, the expected total weight on inner values.
  `fixedPoint_model_existsUnique`: if it is at most `q < 1` for every code, the codes have exactly
  one value, although they may contain themselves.
* **Agreement** (goal (d)).  `fixedPoint_model_eq_innerBelow`: for well nested codes the
  construction gives the value computed along an order, without any bound.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D C V W : Type}

/-! ### Linear values: sums, linear maps, relations -/

/-- a linear value is additive in the contributions and the continuation.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the form
* `hG`: `G` satisfies the rank law
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `cm`, `cm'`: the two contributions
* `κ`: the factor of each move
* `cont`, `cont'`: the two continuation values
* `x`: the state

The result is that the value of the sums is the sum of the values. -/
theorem linValue_add [Semiring K] [AddCommMonoid V] [Module K V] {G : EventGameForm S X K D}
    (hG : G.RankLaw) (w : Move S X → K) {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    (cm cm' : Move S X → V) (κ : Move S X → K) (cont cont' : X → V) (x : X) :
    G.linValue w σ (fun m => cm m + cm' m) κ (fun x => cont x + cont' x) x
      = G.linValue w σ cm κ cont x + G.linValue w σ cm' κ cont' x := by
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [G.linValue_eq hG w σ hσ, G.linValue_eq hG w σ hσ cm, G.linValue_eq hG w σ hσ cm']
    have he : ((G.moveLawAt w σ x).expect fun m => cm m + cm' m + κ m •
          G.linValue w σ (fun m => cm m + cm' m) κ (fun x => cont x + cont' x) m.dst)
        = (G.moveLawAt w σ x).expect fun m => (cm m + κ m • G.linValue w σ cm κ cont m.dst)
          + (cm' m + κ m • G.linValue w σ cm' κ cont' m.dst) := by
      refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
      obtain ⟨hs, hm, -⟩ := G.moveLawAt_charges hσ ⟨p.2, hp, hp0⟩
      rw [ih _ (by rw [← hn, ← hs]; exact hG _ hm) p.1.dst rfl, smul_add]
      exact add_add_add_comm _ _ _ _
    rw [he, FinDist.expect_add_fun]
    split_ifs
    · exact add_add_add_comm _ _ _ _
    · simp only [zero_add]

/-- **a linear map passes through a linear value**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `V`, `W`: the values before and after the map
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[AddCommMonoid W]`, `[Module K W]`: modules
  over `K`
* `f`: the linear map
* `G`: the form
* `hG`: `G` satisfies the rank law
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value
* `x`: the state

The result is that `f` of the value is the value of `f ∘ cm` with the continuation `f ∘ cont`. -/
theorem map_linValue [Semiring K] [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    (f : V →ₗ[K] W) {G : EventGameForm S X K D} (hG : G.RankLaw) (w : Move S X → K)
    {σ : StatePolicy S X K} (hσ : σ.OnMenu G) (cm : Move S X → V) (κ : Move S X → K)
    (cont : X → V) (x : X) :
    f (G.linValue w σ cm κ cont x)
      = G.linValue w σ (fun m => f (cm m)) κ (fun x => f (cont x)) x := by
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [G.linValue_eq hG w σ hσ, G.linValue_eq hG w σ hσ, map_add, FD.map_expect]
    congr 1
    · split_ifs
      · rfl
      · exact map_zero f
    · refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
      obtain ⟨hs, hm, -⟩ := G.moveLawAt_charges hσ ⟨p.2, hp, hp0⟩
      rw [map_add, map_smul, ih _ (by rw [← hn, ← hs]; exact hG _ hm) p.1.dst rfl]

/-- a relation that is closed under sums and non-negative factors passes through a mean.

* `K`: the scalars
* `V`, `W`: the values on the two sides
* `[Semiring K]`, `[PartialOrder K]`: ordered scalars
* `[AddCommMonoid V]`, `[Module K V]`, `[AddCommMonoid W]`, `[Module K W]`: modules over `K`
* `R`: the relation
* `h0`: it holds between 0 and 0
* `hadd`: it is closed under sums
* `hsmul`: it is closed under non-negative factors
* `α`: the outcomes
* `d`: the weighted list
* `hd`: its weights are non-negative
* `f`, `g`: the two integrands
* `h`: they are related at every charged outcome

The result is `R (d.expect f) (d.expect g)`. -/
theorem expect_rel [Semiring K] [PartialOrder K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] {R : V → W → Prop} (h0 : R 0 0)
    (hadd : ∀ u u' b b', R u b → R u' b' → R (u + u') (b + b'))
    (hsmul : ∀ r : K, 0 ≤ r → ∀ u b, R u b → R (r • u) (r • b)) {α : Type} {d : FinDist K α}
    (hd : d.NonNeg) {f : α → V} {g : α → W} (h : ∀ a, d.Charges a → R (f a) (g a)) :
    R (d.expect f) (d.expect g) := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => exact h0
  | cons p l ih =>
    simp only [FinDist.expect, List.map_cons, List.sum_cons] at ih ⊢
    refine hadd _ _ _ _ ?_ (ih (fun q hq => hd q (List.mem_cons_of_mem _ hq))
      fun a ⟨w, hw, hw0⟩ => h a ⟨w, List.mem_cons_of_mem _ hw, hw0⟩)
    by_cases hp : p.2 = 0
    · rw [hp, zero_smul, zero_smul]; exact h0
    · exact hsmul _ (hd p List.mem_cons_self) _ _ (h p.1 ⟨p.2, List.mem_cons_self, hp⟩)

/-- **a relation that is closed under sums and non-negative factors passes from the contributions
to the linear values**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `V`, `W`: the values on the two sides
* `[Semiring K]`, `[PartialOrder K]`: ordered scalars
* `[AddCommMonoid V]`, `[Module K V]`, `[AddCommMonoid W]`, `[Module K W]`: modules over `K`
* `R`: the relation
* `h0`, `hadd`, `hsmul`: it holds at 0 and is closed under sums and non-negative factors
* `G`: the form
* `hG`: `G` satisfies the rank law
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: `σ` charges menu actions only
* `hn`: the weighted law of the next move is non-negative in every state
* `κ`: the factor of each move
* `hκ`: it is non-negative at every move
* `cm`, `cm'`: the two contributions
* `hc`: they are related at every move
* `cont`, `cont'`: the two continuation values
* `ht`: they are related in every state
* `x`: the state

The result is that the two linear values at `x` are related. -/
theorem linValue_rel [Semiring K] [PartialOrder K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] {R : V → W → Prop} (h0 : R 0 0)
    (hadd : ∀ u u' b b', R u b → R u' b' → R (u + u') (b + b'))
    (hsmul : ∀ r : K, 0 ≤ r → ∀ u b, R u b → R (r • u) (r • b)) {G : EventGameForm S X K D}
    (hG : G.RankLaw) {w : Move S X → K} {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    (hn : ∀ x, (G.moveLawAt w σ x).NonNeg) {κ : Move S X → K} (hκ : ∀ m, G.IsMove m → 0 ≤ κ m)
    {cm : Move S X → V} {cm' : Move S X → W} (hc : ∀ m, G.IsMove m → R (cm m) (cm' m))
    {cont : X → V} {cont' : X → W} (ht : ∀ x, R (cont x) (cont' x)) (x : X) :
    R (G.linValue w σ cm κ cont x) (G.linValue w σ cm' κ cont' x) := by
  induction hr : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [G.linValue_eq hG w σ hσ, G.linValue_eq hG w σ hσ]
    refine hadd _ _ _ _ ?_ (expect_rel h0 hadd hsmul (hn x) fun m hm => ?_)
    · split_ifs
      · exact ht x
      · exact h0
    · obtain ⟨hs, hm, -⟩ := G.moveLawAt_charges hσ hm
      exact hadd _ _ _ _ (hc m hm) (hsmul _ (hκ m hm) _ _
        (ih _ (by rw [← hr, ← hs]; exact hG _ hm) m.dst rfl))

/-! ### The coefficients of the equation -/

/-- **(fixed-point construction) a metric in which the inner value enters linearly**: the
contribution of a move is `g m`, plus `lam m` times the inner value of the code held where the move
lands.

* `S`: the signature
* `X`: the states
* `K`: the scalars, which are also the values

The result is the type of such metrics. -/
structure LinearInnerMetric (S : GameSig) (X K : Type) where
  /-- the weight of each move -/
  w : Move S X → K
  /-- the state policy -/
  σ : StatePolicy S X K
  /-- the contribution of each move apart from the inner value -/
  g : Move S X → K
  /-- the weight of the inner value in the contribution of each move -/
  lam : Move S X → K
  /-- the factor of each move on the value of its landing state -/
  κ : Move S X → K
  /-- the continuation value at terminal states -/
  cont : X → K

/-- the metric as an `InnerMetric`; a landing state without a code adds nothing.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: sums and products
* `M`: the metric

The result is the metric with the contributions `g m + lam m * v`, where `v` is the inner value
(0 where no code is held). -/
def LinearInnerMetric.toInner [Semiring K] (M : LinearInnerMetric S X K) : InnerMetric S X K K :=
  ⟨M.w, M.σ, fun m v => M.g m + M.lam m * v.getD 0, M.κ, M.cont⟩

/-- **(fixed-point construction) the part `b` of the equation**: the value of each code with all
inner values put to 0.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes
* `[Semiring K]`: sums and products
* `cs`: the meaning map
* `start`: the start state of the meaning of each code
* `M`: the metric of each code
* `c`: the code

The result is a scalar. -/
noncomputable def innerConst [Semiring K] (cs : CodeSpec C S X K D) (start : C → X)
    (M : C → LinearInnerMetric S X K) (c : C) : K :=
  (cs.mean c).linValue (M c).w (M c).σ (M c).g (M c).κ (M c).cont (start c)

open Classical in
/-- **(fixed-point construction) the weights `A` of the equation**: `A c c'` is the expected total
of the weights `lam` of the moves, in the meaning of `c`, that land where `c'` is held.

It is a linear value itself, with values in the vectors indexed by the codes.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes
* `[Semiring K]`: sums and products
* `cs`: the meaning map
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `M`: the metric of each code

The result is a matrix indexed by the codes, the reader first. -/
noncomputable def innerCoeff [Semiring K] (cs : CodeSpec C S X K D) (start : C → X)
    (codeOf : X → Option C) (M : C → LinearInnerMetric S X K) : Matrix C C K := fun c =>
  (cs.mean c).linValue (M c).w (M c).σ
    (fun m c' => if codeOf m.dst = some c' then (M c).lam m else 0) (M c).κ (fun _ => 0) (start c)

/-- **(fixed-point construction) the value of a code is `b c + ∑ c', A c c' * q c'`**, for the
coefficients read off from the meanings.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes
* `[Semiring K]`, `[Fintype C]`: the finite sums
* `cs`: the meaning map
* `hG`: every meaning satisfies the rank law
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `M`: the metric of each code
* `hσ`: the policy of each code charges menu actions only
* `c`: the code
* `q`: the inner values

The result is the equation. -/
theorem innerStep_eq_coeff [Semiring K] [Fintype C] {cs : CodeSpec C S X K D}
    (hG : ∀ c, (cs.mean c).RankLaw) (start : C → X) (codeOf : X → Option C)
    {M : C → LinearInnerMetric S X K} (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c)) (c : C) (q : C → K) :
    innerStep cs start codeOf (fun c => (M c).toInner) c q
      = innerConst cs start M c + ∑ c', innerCoeff cs start codeOf M c c' * q c' := by
  classical
  have h1 := map_linValue (Fintype.linearCombination K q) (hG c) (M c).w (hσ c)
    (fun m c' => if codeOf m.dst = some c' then (M c).lam m else 0) (M c).κ (fun _ => 0) (start c)
  have h2 : ∑ c', innerCoeff cs start codeOf M c c' * q c'
      = (cs.mean c).linValue (M c).w (M c).σ
        (fun m => (M c).lam m * ((codeOf m.dst).map q).getD 0) (M c).κ (fun _ => 0) (start c) := by
    refine Eq.trans ?_ (h1.trans ?_)
    · rw [Fintype.linearCombination_apply]
      refine Finset.sum_congr rfl fun c' _ => ?_
      rw [smul_eq_mul]
      unfold innerCoeff
      congr!
    · congr 1
      · funext m
        rw [Fintype.linearCombination_apply]
        cases codeOf m.dst with
        | none => simp
        | some c₀ => simp [ite_mul]
      · funext _
        exact map_zero _
  rw [h2]
  have h3 := linValue_add (hG c) (M c).w (hσ c) (M c).g
    (fun m => (M c).lam m * ((codeOf m.dst).map q).getD 0) (M c).κ (M c).cont (fun _ => 0) (start c)
  simp only [add_zero] at h3
  exact h3

/-- (fixed-point construction) the inner values are the solutions of the equation of the
coefficients.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes
* `[Semiring K]`, `[Fintype C]`: the finite sums
* `cs`: the meaning map
* `hG`: every meaning satisfies the rank law
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `M`: the metric of each code
* `hσ`: the policy of each code charges menu actions only
* `q`: the candidate values

The result is the equivalence of `q c = innerStep … c q` at every code and
`IsFixedPointOfCodes (innerCoeff …) (innerConst …) q`. -/
theorem innerValue_iff_fixedPoint [Semiring K] [Fintype C] {cs : CodeSpec C S X K D}
    (hG : ∀ c, (cs.mean c).RankLaw) (start : C → X) (codeOf : X → Option C)
    {M : C → LinearInnerMetric S X K} (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c)) (q : C → K) :
    (∀ c, q c = innerStep cs start codeOf (fun c => (M c).toInner) c q) ↔
      IsFixedPointOfCodes (innerCoeff cs start codeOf M) (innerConst cs start M) q :=
  forall_congr' fun c => by rw [innerStep_eq_coeff hG start codeOf hσ]

/-! ### Discounting as an expected weight -/

/-- **(fixed-point construction) the total weight on inner values is an expected weight**: the sum
of the `|A c c'|` is at most the linear value of `|lam|` in the meaning of `c`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes, finitely many
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[Fintype C]`: ordered scalars, sums
* `cs`: the meaning map
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `M`: the metric of each code
* `c`: the code
* `hG`: its meaning satisfies the rank law
* `hσ`: its policy charges menu actions only
* `hn`: the weighted law of the next move is non-negative in every state
* `hκ`: the factor is non-negative at every move

The result is `∑ c', |innerCoeff … c c'| ≤ linValue … |lam| … (start c)`. -/
theorem innerCoeff_sum_le [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype C]
    {cs : CodeSpec C S X K D} (start : C → X) (codeOf : X → Option C)
    {M : C → LinearInnerMetric S X K} {c : C} (hG : (cs.mean c).RankLaw)
    (hσ : (M c).σ.OnMenu (cs.mean c))
    (hn : ∀ x, ((cs.mean c).moveLawAt (M c).w (M c).σ x).NonNeg)
    (hκ : ∀ m, (cs.mean c).IsMove m → 0 ≤ (M c).κ m) :
    ∑ c', |innerCoeff cs start codeOf M c c'|
      ≤ (cs.mean c).linValue (M c).w (M c).σ (fun m => |(M c).lam m|) (M c).κ (fun _ => 0)
        (start c) := by
  classical
  refine linValue_rel (R := fun (u : C → K) (b : K) => ∑ c', |u c'| ≤ b) (by simp)
    (fun u u' b b' h h' => ?_) (fun r hr u b h => ?_) hG hσ hn hκ (fun m _ => ?_)
    (fun _ => by simp) (start c)
  · refine le_trans (Finset.sum_le_sum fun c' _ => abs_add_le (u c') (u' c')) ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add h h'
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h hr
  · cases codeOf m.dst with
    | none => simp
    | some c₀ => simp [apply_ite abs]

/-- **(fixed-point construction) codes that may contain themselves have exactly one value, if inner
values are discounted**: if in the meaning of every code the expected total weight on inner values
is at most `q < 1`.

No order on the codes is assumed, and no limit is taken.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes, finitely many
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[Fintype C]`: ordered scalars, sums
* `cs`: the meaning map
* `hG`: every meaning satisfies the rank law
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `M`: the metric of each code
* `hσ`: the policy of each code charges menu actions only
* `hn`: the weighted law of the next move is non-negative in every state of every meaning
* `hκ`: the factors are non-negative
* `q`: the bound
* `hq`: `q < 1`
* `hb`: the linear value of `|lam|` from the start state is at most `q`, for every code

The result is that exactly one `v` satisfies `v c = innerStep … c v` at every code. -/
theorem fixedPoint_model_existsUnique [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype C] {cs : CodeSpec C S X K D} (hG : ∀ c, (cs.mean c).RankLaw) (start : C → X)
    (codeOf : X → Option C) {M : C → LinearInnerMetric S X K}
    (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c))
    (hn : ∀ c x, ((cs.mean c).moveLawAt (M c).w (M c).σ x).NonNeg)
    (hκ : ∀ c m, (cs.mean c).IsMove m → 0 ≤ (M c).κ m) {q : K} (hq : q < 1)
    (hb : ∀ c, (cs.mean c).linValue (M c).w (M c).σ (fun m => |(M c).lam m|) (M c).κ (fun _ => 0)
      (start c) ≤ q) :
    ∃! v : C → K, ∀ c, v c = innerStep cs start codeOf (fun c => (M c).toInner) c v := by
  simp only [innerValue_iff_fixedPoint hG start codeOf hσ]
  exact fixedPoint_existsUnique hq (fun c => (innerCoeff_sum_le start codeOf (hG c) (hσ c) (hn c)
    (hκ c)).trans (hb c)) _

/-! ### Agreement with the evaluation along an order -/

/-- **(fixed-point construction) for well nested codes the construction gives the value computed
along an order**, for every well-founded order that contains the references after the start, and
without any bound on the weights.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes, finitely many
* `[Field K]`, `[Fintype C]`, `[DecidableEq C]`: the inverse of a matrix indexed by the codes
* `cs`: the meaning map
* `hG`: every meaning satisfies the rank law
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state, if any
* `M`: the metric of each code
* `hσ`: the policy of each code charges menu actions only
* `lt`: an order on the codes
* `wf`: `lt` is well founded
* `hlt`: every code referred to after the start is below the code that refers to it
* `bot`: the default values (any)

The result is `fixedPointValue (innerCoeff …) (innerConst …) = innerBelow wf (innerStep …) bot`. -/
theorem fixedPoint_model_eq_innerBelow [Field K] [Fintype C] [DecidableEq C]
    {cs : CodeSpec C S X K D} (hG : ∀ c, (cs.mean c).RankLaw) (start : C → X)
    (codeOf : X → Option C) {M : C → LinearInnerMetric S X K}
    (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c)) {lt : C → C → Prop} (wf : WellFounded lt)
    (hlt : ∀ c c', RefersAfter cs start codeOf c c' → lt c' c) (bot : C → K) :
    fixedPointValue (innerCoeff cs start codeOf M) (innerConst cs start M)
      = innerBelow wf (innerStep cs start codeOf fun c => (M c).toInner) bot := by
  have hW : WellNested (RefersAfter cs start codeOf) :=
    (wellNested_iff_exists_order _).2 ⟨lt, wf, hlt⟩
  have hR : ∀ (N : C → LinearInnerMetric S X K), (∀ c, (N c).σ.OnMenu (cs.mean c)) →
      ReadsOnly (RefersAfter cs start codeOf) (innerStep cs start codeOf fun c => (N c).toInner) :=
    fun N hN => innerStep_readsOnly hG start codeOf hN
  -- without `b` only 0 is a solution: the difference of two solutions of the full equation
  have h0 : ∀ v, IsFixedPointOfCodes (innerCoeff cs start codeOf M) 0 v → v = 0 := by
    intro v hv
    obtain ⟨u, hu, -⟩ := innerValue_existsUnique hG hW (M := fun c => (M c).toInner) hσ
    have hu' := (innerValue_iff_fixedPoint hG start codeOf hσ u).1 hu
    have hs : IsFixedPointOfCodes (innerCoeff cs start codeOf M) (innerConst cs start M)
        (u + v) := by
      intro c
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      rw [hu' c, hv c]
      simp only [Pi.zero_apply]
      ring
    have := solution_unique hW (hR M hσ) ((innerValue_iff_fixedPoint hG start codeOf hσ _).2 hs) hu
    simpa using this
  exact ((fixedPointValue_spec h0 _ _).1 ((innerValue_iff_fixedPoint hG start codeOf hσ _).1
    (innerBelow_eq wf hlt (hR M hσ) bot))).symm

end Mind
end SafeAgents

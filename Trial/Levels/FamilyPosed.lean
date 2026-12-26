import Trial.Levels.Family

/-!
# Trial: when the joined system of a family is well posed (plan task 6.1)

Inside one model of finite play every quantity has one value. Across several models a play can pass
from one to another and back, so *well posed* is a named property of a family with its rule and not
of one model (`notes/model-families.md`, Section 7.3).

* `WellPosed`: the system `v = c + K v` has exactly one solution for every constant `c`.
* **Finite play across the family** is enough, over every semiring and every set of states: a rank
  on the places that every move and every hand-over lowers (`wellPosed_of_rank`). It exists if the
  hand-overs go one way only (`ModelFamily.joinKern_rank_of_oneWay`).
* **With hand-overs in a circle**, for finitely many places and weights that are not negative and
  add up to at most 1 at each place, the condition is exact (`wellPosed_iff_mass`): the system is
  well posed if and only if from every place play can reach a place at which weight is lost. In a
  family weight is lost at an exit at which no link is used and at a move that takes time under
  discounting, and never at a hand-over (`ModelFamily.mass_joinKern_lt_iff`). So a family in which a
  link leads back and no time passes is excluded; the examples are in `FamilyCycle.lean`.
  `wellPosed_iff_loses` is the same with a positive weight on the states instead of 1; it covers
  kernels whose rows add up to more than 1, such as those of counts.
  Behind both: over a field, for finitely many states, a system is well posed exactly if `v = K v`
  has the solution 0 only (`wellPosed_iff_zero`).
* `ModelFamily.value`: the value of the family, with existence and uniqueness
  (`ModelFamily.value_isValue`, `ModelFamily.IsValue.eq_value`).
-/

namespace SafeAgents

/-! ## Well posed -/

/-- **Well posed**: the linear system `v = c + K v` has exactly one solution, whatever the constant.
It is a property of the kernel and of the type of the values.

* `V`: the values
* `X`: the states (implicit)
* `K`: the scalars (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the values form a module over the scalars
* `k`: the kernel, in use `F.joinKern r` for a family `F` with the rule `r`

The result is a proposition. -/
def WellPosed (V : Type) {X K : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    (k : Kern K X X) : Prop :=
  ∀ c : X → V, ∃! v : X → V, ∀ x, v x = c x + Meas.expect (k x) v

/-- **Finite play makes a system well posed**: a rank that every transition lowers.

* `V`, `X`, `K`: the values, the states and the scalars (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the values form a module over the scalars
* `rank`: the rank of each state (implicit)
* `k`: the kernel (implicit)
* `h`: every transition of `k` lowers the rank

The result is `WellPosed V k`. -/
theorem wellPosed_of_rank {V X K : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    {rank : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k) : WellPosed V k := fun c =>
  ⟨linSolve rank c k, linSolve_eq h c, fun v hv => linSolve_unique h c v hv⟩

/-- **Play can pass from one state to another**: by finitely many transitions of non-zero weight,
possibly none.

* `K`, `X`: the scalars and the states (implicit)
* `[Zero K]`: the weight 0
* `k`: the kernel
* the last two arguments: the first and the last state

The result is a proposition. -/
def Passes {K X : Type} [Zero K] (k : Kern K X X) : X → X → Prop :=
  Relation.ReflTransGen fun x y => y ∈ (k x).support

/-- **Well posed means that nothing keeps itself up**: for finitely many states over a field, the
system has exactly one solution for every constant if and only if `v = K v` has the solution 0
only.

* `X`, `K`, `[Field K]`: the states and the scalars (implicit)
* `[Finite X]`: there are finitely many states
* `k`: the kernel (implicit)

The result is the equivalence, for values in the scalars. -/
theorem wellPosed_iff_zero {X K : Type} [Field K] [Finite X] {k : Kern K X X} :
    WellPosed K k ↔ ∀ v : X → K, (∀ x, v x = Meas.expect (k x) v) → v = 0 := by
  constructor
  · intro h v hv
    refine (h 0).unique (fun x => ?_) fun x => ?_
    · rw [Pi.zero_apply, zero_add]
      exact hv x
    · simp [Meas.expect]
  · intro hinj
    let T : (X → K) →ₗ[K] (X → K) :=
      { toFun := fun v x => v x - Meas.expect (k x) v
        map_add' := fun v w => funext fun x => by
          show v x + w x - Meas.expect (k x) (fun a => v a + w a) = _
          rw [Meas.expect_add_fun]
          show _ = v x - Meas.expect (k x) v + (w x - Meas.expect (k x) w)
          ring
        map_smul' := fun a v => funext fun x => by
          show a * v x - Meas.expect (k x) (fun y => a * v y) = a * (v x - Meas.expect (k x) v)
          rw [expect_mul_left, mul_sub] }
    have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hv =>
      hinj v fun x => sub_eq_zero.1 (congrFun hv x)
    intro c
    obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hT c
    refine ⟨v, fun x => ?_, fun w hw => hT ?_⟩
    · have e : v x - Meas.expect (k x) v = c x := congrFun hv x
      linear_combination e
    · rw [hv]
      funext x
      show w x - Meas.expect (k x) w = c x
      linear_combination hw x

section Order

variable {X K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- a bound of the absolute value passes to the expectation under weights that are not negative.

* `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the outcomes and the scalars,
  a linearly ordered field
* `d`, `hd`: the finite measure, with weights that are not negative
* `f`, `g`, `h`: the integrand and its bound, at the outcomes of non-zero weight

The result is `|E_d[f]| ≤ E_d[g]`. -/
theorem abs_expect_le_expect {d : Meas K X} (hd : Meas.NonNeg d) {f g : X → K}
    (h : ∀ a ∈ d.support, |f a| ≤ g a) : |Meas.expect d f| ≤ Meas.expect d g := by
  have h1 := Meas.expect_mono hd fun a ha => (abs_le.1 (h a ha)).2
  have h2 : Meas.expect d (fun a => (-1 : K) * g a) ≤ Meas.expect d f :=
    Meas.expect_mono hd fun a ha => by linarith [(abs_le.1 (h a ha)).1]
  rw [expect_mul_left] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-- a strict inequality at one outcome of non-zero weight makes the expectations differ strictly.

* `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as in `abs_expect_le_expect`
* `d`, `hd`: the finite measure, with weights that are not negative
* `f`, `g`, `h`: the two integrands, `f ≤ g` at the outcomes of non-zero weight
* `z`, `hz`, `hlt`: such an outcome at which `f z < g z`

The result is `E_d[f] < E_d[g]`. -/
theorem expect_lt_expect {d : Meas K X} (hd : Meas.NonNeg d) {f g : X → K}
    (h : ∀ a ∈ d.support, f a ≤ g a) {z : X} (hz : z ∈ d.support) (hlt : f z < g z) :
    Meas.expect d f < Meas.expect d g :=
  Finset.sum_lt_sum (fun a ha => mul_le_mul_of_nonneg_left (h a ha) (hd a))
    ⟨z, hz, mul_lt_mul_of_pos_left hlt
      (lt_of_le_of_ne (hd z) (Ne.symm (Finsupp.mem_support_iff.1 hz)))⟩

/-- **The exact condition with circles**, for finitely many states, weights that are not negative
and a positive function `u` that no row of the kernel increases: the system is well posed if and
only if from every state play can reach a state at which `u` falls strictly in the mean.

* `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as in `abs_expect_le_expect`
* `[Finite X]`: there are finitely many states
* `k`, `hk`: the kernel, with weights that are not negative
* `u`, `hu`: a positive weight of each state
* `hle`: `E_{k x}[u] ≤ u x` at every state

The result is the equivalence. If no such state can be reached from `x`, the system with the
constant `u` on what can be reached has no solution. -/
theorem wellPosed_iff_loses [Finite X] {k : Kern K X X} (hk : ∀ x, Meas.NonNeg (k x)) {u : X → K}
    (hu : ∀ x, 0 < u x) (hle : ∀ x, Meas.expect (k x) u ≤ u x) :
    WellPosed K k ↔ ∀ x, ∃ y, Passes k x y ∧ Meas.expect (k y) u < u y := by
  constructor
  · intro hw x
    by_contra hno
    have hno' : ∀ y, Passes k x y → u y ≤ Meas.expect (k y) u := fun y hy =>
      not_lt.1 fun hlt => hno ⟨y, hy, hlt⟩
    classical
    obtain ⟨v, hv, -⟩ := hw fun y => if Passes k x y then u y else 0
    have : Nonempty {y // Passes k x y} := ⟨⟨x, Relation.ReflTransGen.refl⟩⟩
    obtain ⟨⟨z, hz⟩, hmin⟩ := Finite.exists_min fun y : {y // Passes k x y} => v y.1 / u y.1
    have hb : ∀ y, Passes k x y → v z / u z * u y ≤ v y := fun y hy =>
      (le_div_iff₀ (hu y)).1 (hmin ⟨y, hy⟩)
    have e1 : v z = v z / u z * u z := (div_mul_cancel₀ _ (hu z).ne').symm
    have e2 : v z = u z + Meas.expect (k z) v := by simpa [hz] using hv z
    have e3 : v z / u z * u z ≤ Meas.expect (k z) v := by
      calc v z / u z * u z = v z / u z * Meas.expect (k z) u := by
            rw [le_antisymm (hle z) (hno' z hz)]
        _ = Meas.expect (k z) fun y => v z / u z * u y := (expect_mul_left _ _ _).symm
        _ ≤ Meas.expect (k z) v := Meas.expect_mono (hk z) fun y hy => hb y (hz.tail hy)
    linarith [hu z]
  · intro h
    have hinj : ∀ v : X → K, (∀ x, v x = Meas.expect (k x) v) → v = 0 := by
      intro v hv
      by_contra hne
      obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
      have : Nonempty X := ⟨x₀⟩
      obtain ⟨p, hp⟩ := Finite.exists_max fun x => |v x| / u x
      obtain ⟨D, hDp⟩ : ∃ D, D = |v p| / u p := ⟨_, rfl⟩
      have hD : 0 < D := hDp ▸ lt_of_lt_of_le (div_pos (abs_pos.2 hx₀) (hu x₀)) (hp x₀)
      have hb : ∀ x, |v x| ≤ D * u x := fun x => hDp ▸ (div_le_iff₀ (hu x)).1 (hp x)
      have hE : ∀ x, Meas.expect (k x) (fun y => |v y|) ≤ D * Meas.expect (k x) u := fun x => by
        rw [← expect_mul_left]
        exact Meas.expect_mono (hk x) fun y _ => hb y
      have hA : ∀ x, |v x| ≤ Meas.expect (k x) fun y => |v y| := fun x => by
        conv_lhs => rw [hv x]
        exact abs_expect_le_expect (hk x) fun a _ => le_rfl
      have key : ∀ y, Passes k p y → |v y| = D * u y := by
        intro y hy
        induction hy with
        | refl => rw [hDp, div_mul_cancel₀ _ (hu p).ne']
        | @tail y z _ hyz ih =>
          refine le_antisymm (hb z) (not_lt.1 fun hlt => ?_)
          have s := expect_lt_expect (hk y) (fun a _ => hb a) hyz hlt
          rw [expect_mul_left] at s
          have t := mul_le_mul_of_nonneg_left (hle y) hD.le
          linarith [hA y]
      obtain ⟨y, hy, hlt⟩ := h p
      linarith [hA y, hE y, mul_lt_mul_of_pos_left hlt hD, key y hy]
    exact wellPosed_iff_zero.2 hinj

/-- **The exact condition with circles, by mass**: for finitely many states and weights that are not
negative and add up to at most 1 at each state, the system is well posed if and only if from every
state play can reach a state at which weight is lost.

* `X`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: as in `abs_expect_le_expect`
* `[Finite X]`: there are finitely many states
* `k`, `hk`: the kernel, with weights that are not negative
* `hle`: the mass of every row is at most 1

The result is the equivalence. -/
theorem wellPosed_iff_mass [Finite X] {k : Kern K X X} (hk : ∀ x, Meas.NonNeg (k x))
    (hle : ∀ x, Meas.mass (k x) ≤ 1) :
    WellPosed K k ↔ ∀ x, ∃ y, Passes k x y ∧ Meas.mass (k y) < 1 := by
  simp only [Meas.mass_eq_expect] at hle ⊢
  exact wellPosed_iff_loses hk (fun _ => one_pos) hle

end Order

/-! ## The joined system of a family -/

/-- a state of non-zero weight under an image measure is the image of one of non-zero weight.

* `K`, `α`, `β`: the scalars and the two types of outcomes (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `f`, `d`: the map and the finite measure (implicit)
* `y`, `hy`: an outcome of non-zero weight under the image measure

The result is an outcome of `d` of non-zero weight that `f` sends to `y`. -/
theorem exists_charged_of_map {K α β : Type} [Semiring K] {f : α → β} {d : Meas K α} {y : β}
    (hy : y ∈ (Meas.map f d).support) : ∃ x ∈ d.support, f x = y := by
  classical
  simpa using Finset.mem_image.1 (Finsupp.mapDomain_support hy)

namespace ModelFamily

variable {K V ι : Type} {St : ι → Type}

section Value

variable [Semiring K]

/-- the hand-over at a place, taken apart: the model that the rule names and the entry law.

* `K`, `V`, `ι`, `St`, `[Semiring K]`: as in `ModelFamily.handAt`
* `F`, `r`, `p`: the family, the rule and the place (implicit)
* `μ`: the law of the next place (implicit)
* `h`: the hand-over at `p` has the law `μ`

The result is a model `j` and an entry law `ε` of the link into `j` of which `μ` is the image. -/
theorem handAt_some {F : ModelFamily K V ι St} {r : PassRule ι St} {p : Place ι St}
    {μ : Meas K (Place ι St)} (h : F.handAt r p = some μ) :
    ∃ j ε, r p = some j ∧ (F.link p.1 j).hand p.2 = some ε ∧ μ = Meas.map (Sigma.mk j) ε := by
  cases hj : r p with
  | none => simp [handAt, hj] at h
  | some j =>
    cases hε : (F.link p.1 j).hand p.2 with
    | none => simp [handAt, hj, hε] at h
    | some ε => exact ⟨j, ε, rfl, hε, by simpa [handAt, hj, hε] using h.symm⟩

variable [AddCommMonoid V] [Module K V]

open Classical in
/-- **The value of a family**: the solution of the joined system, where it has one.

* `K`, `V`, `ι`, `St`: as in `ModelFamily` (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the values form a module over the scalars
* `F`, `r`, `b`: the family, the rule and the inputs at the exits at which no link is used

The result is a value for each place; it is 0 if the joined system has no solution, and a solution
that is not determined if it has several (`WellPosed` excludes both). -/
noncomputable def value (F : ModelFamily K V ι St) (r : PassRule ι St) (b : Place ι St → V) :
    Place ι St → V :=
  if h : ∃ v, F.IsValue r b v then h.choose else 0

/-- **The value exists**: in a well-posed family it solves the joined system, for all inputs.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `value`
* `F`, `r`: the family and the rule (implicit)
* `h`: the joined system is well posed
* `b`: the inputs

The result is `F.IsValue r b (F.value r b)`. -/
theorem value_isValue {F : ModelFamily K V ι St} {r : PassRule ι St}
    (h : WellPosed V (F.joinKern r)) (b : Place ι St → V) : F.IsValue r b (F.value r b) := by
  obtain ⟨v, hv, -⟩ := h (F.joinPay r b)
  have he : ∃ v, F.IsValue r b v := ⟨v, (F.isValue_iff r b v).2 hv⟩
  rw [value, dite_eq_left he]
  exact he.choose_spec

/-- **The value is unique**: in a well-posed family every solution of the joined system is the
value.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `value`
* `F`, `r`, `b`: the family, the rule and the inputs (implicit)
* `v`, `hv`: a solution of the joined system
* `h`: the joined system is well posed

The result is `v = F.value r b`. -/
theorem IsValue.eq_value {F : ModelFamily K V ι St} {r : PassRule ι St} {b v : Place ι St → V}
    (hv : F.IsValue r b v) (h : WellPosed V (F.joinKern r)) : v = F.value r b :=
  (h (F.joinPay r b)).unique ((F.isValue_iff r b v).1 hv)
    ((F.isValue_iff r b _).1 (value_isValue h b))

/-- **Under finite play the value is the core's solution** `linSolve`.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `value`
* `F`, `r`: the family and the rule (implicit)
* `rank`, `h`: a rank on the places that every move and every hand-over lowers
* `b`: the inputs

The result is the equation. -/
theorem value_eq_linSolve {F : ModelFamily K V ι St} {r : PassRule ι St} {rank : Place ι St → ℕ}
    (h : RankDecreasing rank (F.joinKern r)) (b : Place ι St → V) :
    F.value r b = linSolve rank (F.joinPay r b) (F.joinKern r) :=
  (IsValue.eq_value ((F.isValue_iff r b _).2 (linSolve_eq h _)) (wellPosed_of_rank h)).symm

omit [AddCommMonoid V] [Module K V] in
/-- **Hand-overs one way only give finite play**: the models have ranks of their own, bounded by
one number, and every link in use leads to a model of a lower level.

* `K`, `V`, `ι`, `St`, `[Semiring K]`: as in `value`
* `F`, `r`: the family and the rule (implicit)
* `d`: the level of each model
* `hd`: a link that is used and has a hand-over leads to a lower level
* `m`: the rank of each state in its model
* `B`, `hB`: a bound on all these ranks (it exists if the sets of states are finite)
* `hm`: every move of a model lowers its rank

The result is a rank on the places that every move and every hand-over lowers. -/
theorem joinKern_rank_of_oneWay {F : ModelFamily K V ι St} {r : PassRule ι St} (d : ι → ℕ)
    (hd : ∀ p j ε, r p = some j → (F.link p.1 j).hand p.2 = some ε → d j < d p.1)
    (m : (i : ι) → St i → ℕ) (B : ℕ) (hB : ∀ i x, m i x ≤ B)
    (hm : ∀ i x, (F.model i).exit x = false → ∀ y ∈ ((F.model i).kern x).support, m i y < m i x) :
    RankDecreasing (fun p : Place ι St => d p.1 * (B + 1) + m p.1 p.2) (F.joinKern r) := by
  intro p q hq
  cases hp : F.handAt r p with
  | some μ =>
    obtain ⟨j, ε, hj, hε, rfl⟩ := handAt_some hp
    rw [F.joinKern_hand hp] at hq
    obtain ⟨y, -, rfl⟩ := exists_charged_of_map hq
    have h1 : (d j + 1) * (B + 1) ≤ d p.1 * (B + 1) := Nat.mul_le_mul_right _ (hd p j ε hj hε)
    have h2 := hB j y
    show d j * (B + 1) + m j y < d p.1 * (B + 1) + m p.1 p.2
    rw [Nat.succ_mul] at h1
    omega
  | none =>
    cases he : (F.model p.1).exit p.2 with
    | true => simp [F.joinKern_stop hp he] at hq
    | false =>
      rw [F.joinKern_move hp he] at hq
      obtain ⟨y, hy, rfl⟩ := exists_charged_of_map hq
      exact Nat.add_lt_add_left (hm p.1 p.2 he y hy) _

end Value

section Mass

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Where a family loses weight**: if every entry law in use is a probability, the row of a place
has a mass below 1 exactly at an exit at which no link is used, and at a move of its model whose own
weights add up to less than 1 (a move that takes time, under discounting).

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: a linearly ordered field
* `V`, `ι`, `St`: as in `ModelFamily` (implicit)
* `F`, `r`: the family and the rule (implicit)
* `hε`: every entry law is a probability
* `p`: the place

The result is the equivalence. -/
theorem mass_joinKern_lt_iff {F : ModelFamily K V ι St} {r : PassRule ι St}
    (hε : ∀ i j, (F.link i j).EntryProb) (p : Place ι St) :
    Meas.mass (F.joinKern r p) < 1 ↔ F.handAt r p = none ∧
      ((F.model p.1).exit p.2 = true ∨ Meas.mass ((F.model p.1).kern p.2) < 1) := by
  cases hp : F.handAt r p with
  | some μ =>
    obtain ⟨j, ε, -, h, rfl⟩ := handAt_some hp
    simp [F.joinKern_hand hp, Meas.mass_map, (hε _ _ _ _ h).2]
  | none =>
    cases he : (F.model p.1).exit p.2 with
    | true => simp [F.joinKern_stop hp he, Meas.mass]
    | false => simp [F.joinKern_move hp he, Meas.mass_map]

/-- the rows of the joined kernel have weights that are not negative and add up to at most 1, if
those of the models do and the entry laws are probabilities.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `K`, `V`, `ι`, `St`, `F`, `r`, `hε`: as in `mass_joinKern_lt_iff`
* `hk`: every row of every model is a sub-probability
* `p`: the place

The result is `Meas.IsSubProb (F.joinKern r p)`. -/
theorem joinKern_isSubProb {F : ModelFamily K V ι St} {r : PassRule ι St}
    (hε : ∀ i j, (F.link i j).EntryProb) (hk : ∀ i x, Meas.IsSubProb ((F.model i).kern x))
    (p : Place ι St) : Meas.IsSubProb (F.joinKern r p) := by
  have hmap : ∀ {α β : Type} (f : α → β) (d : Meas K α), Meas.IsSubProb d →
      Meas.IsSubProb (Meas.map f d) := fun f d hd => by
    refine ⟨?_, (Meas.mass_map f d).le.trans hd.2⟩
    rw [Meas.map_eq_bind]
    exact Meas.NonNeg.bind hd.1 fun a _ => (Meas.isProb_pure (f a)).1
  cases hp : F.handAt r p with
  | some μ =>
    obtain ⟨j, ε, -, h, rfl⟩ := handAt_some hp
    rw [F.joinKern_hand hp]
    exact hmap _ _ ⟨(hε _ _ _ _ h).1, (hε _ _ _ _ h).2.le⟩
  | none =>
    cases he : (F.model p.1).exit p.2 with
    | true =>
      rw [F.joinKern_stop hp he]
      exact ⟨le_rfl, by simp [Meas.mass]⟩
    | false =>
      rw [F.joinKern_move hp he]
      exact hmap _ _ (hk _ _)

/-- **When a finite family is well posed**, for rows of sub-probabilities and entry laws that are
probabilities: exactly if from every place play can reach an exit at which no link is used, or a
move at which weight is lost. If all moves take time under discounting, this holds as soon as no
circle of hand-overs is without a move; if no time passes, a circle that play cannot leave excludes
it.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `K`, `V`, `ι`, `St`, `F`, `r`, `hε`, `hk`: as in `joinKern_isSubProb`
* `[Finite ι]`, `[∀ i, Finite (St i)]`: finitely many models with finitely many states

The result is the equivalence, for values in the scalars. -/
theorem wellPosed_iff [Finite ι] [∀ i, Finite (St i)] {F : ModelFamily K V ι St}
    {r : PassRule ι St} (hε : ∀ i j, (F.link i j).EntryProb)
    (hk : ∀ i x, Meas.IsSubProb ((F.model i).kern x)) :
    WellPosed K (F.joinKern r) ↔ ∀ p, ∃ q, Passes (F.joinKern r) p q ∧ F.handAt r q = none ∧
      ((F.model q.1).exit q.2 = true ∨ Meas.mass ((F.model q.1).kern q.2) < 1) := by
  rw [wellPosed_iff_mass (fun p => (joinKern_isSubProb hε hk p).1)
    fun p => (joinKern_isSubProb hε hk p).2]
  simp only [mass_joinKern_lt_iff hε]

end Mass

end ModelFamily

end SafeAgents

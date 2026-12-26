import Trial.Levels.FamilyConsistent

/-!
# Trial: A family of models that only contains reality: what it gives are bounds

*Contained* (ruling 15; `notes/model-families.md`, Section 8): the coarse description is a set of
possibilities, and the summary of the finer one is one of them. A possibility is a family with its
inputs; for dynamics and behaviour the set is what the ambiguity of the coarse model leaves open,
for numbers it is a bracket.

* `WithinAlong`, `ImageWithin`: the same for one datum by itself, a function of the state or a
  weight on the states.
* `ModelFamily.Contained`: some possibility is consistent with reality.
  *Consistent* is the case of one possibility (`ModelFamily.contained_singleton`).
* **What it gives: bounds on both sides.** The value of reality is among the values of the
  possibilities (`ModelFamily.Contained.exists_value`), so it lies between any lower and any upper
  bound of them (`ModelFamily.Contained.bounds`).
* **Each side has its own certificate**, for weights that are not negative: a function that lies
  below one step of every possibility at every place is a lower bound
  (`ModelFamily.Contained.lower`), one that lies above is an upper bound
  (`ModelFamily.Contained.upper`). No sign of the payments is asked, and one side can be had without
  the other. Fewer possibilities keep every bound (`ModelFamily.IsLower.anti`).
* **Brackets of numbers**: a bracket of the payments and inputs gives both bounds, by the values
  with the lower and with the upper numbers (`ModelFamily.isLower_of_pay`, `isUpper_of_pay`). A
  bracket of the weights gives them where the bounding function is not negative
  (`ModelFamily.isLower_of_bracket`, `isUpper_of_bracket`), in particular for payments that are not
  negative. With negative payments the values with the extreme weights are no bounds
  (`not_WeightBracket`).
-/

namespace SafeAgents

/-! ## A datum by itself -/

/-- **Contained, for a datum that is a function of the state**: the coarse datum is a set of
possible values at each state, and the datum of reality is one of them. For a number the set is a
bracket (`Set.Icc lo hi`), for the relevant humans the lists on which the belief of the model has
weight.

* `Ω`, `X`, `A`: the real states, the states of the model and the values of the datum (implicit)
* `read`: the partial map from the real states to those of the model
* `f`: the datum in reality
* `P`: the possible values at each state of the model

The result is a proposition; `AgreesAlong` is the case of sets with one element
(`withinAlong_singleton`). -/
def WithinAlong {Ω X A : Type} (read : Ω → Option X) (f : Ω → A) (P : X → Set A) : Prop :=
  ∀ s x, read s = some x → f s ∈ P x

/-- *consistent* is *contained* in sets of one element, for a function of the state.

* `Ω`, `X`, `A`, `read`, `f`: as in `WithinAlong`
* `f'`: the datum in the model

The result is the equivalence. -/
theorem withinAlong_singleton {Ω X A : Type} (read : Ω → Option X) (f : Ω → A) (f' : X → A) :
    WithinAlong read f (fun x => {f' x}) ↔ AgreesAlong read f f' :=
  forall_congr' fun _ => forall_congr' fun _ => imp_congr_right fun _ => eq_comm

/-- **Contained, for a weight on the states and for a belief about the present state**: the image of
the fine one is among the possible ones. For numbers the set is a bracket (`Set.Icc lo hi`), for a
belief `β` the laws with weight only where `β` has weight (`{ν | ν.support ⊆ β.support}`).

* `K`, `Ω`, `X`: the scalars, the real states and the states of the model (implicit)
* `[Semiring K]`: the sums of weights
* `read`: the partial map from the real states to those of the model
* `μ`: the weight on the real states
* `P`: the possible weights on the states of the model

The result is a proposition; `ImageAlong` is the case of a set with one element
(`imageWithin_singleton`). -/
def ImageWithin {K Ω X : Type} [Semiring K] (read : Ω → Option X) (μ : Meas K Ω)
    (P : Set (Meas K X)) : Prop := Meas.partImage read μ ∈ P

/-- *consistent* is *contained* in a set of one element, for a weight on the states.

* `K`, `Ω`, `X`, `[Semiring K]`, `read`, `μ`: as in `ImageWithin`
* `μ'`: the weight on the states of the model

The result is the equivalence. -/
theorem imageWithin_singleton {K Ω X : Type} [Semiring K] (read : Ω → Option X) (μ : Meas K Ω)
    (μ' : Meas K X) : ImageWithin read μ {μ'} ↔ ImageAlong read μ μ' := eq_comm

/-! ## Comparing a function with the solution of a system -/

section Compare

variable {X K V : Type} [Semiring K] [PartialOrder K] [AddCommMonoid V] [PartialOrder V]
  [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V]

/-- **A function below one step of the system is below its solution**, for weights that are not
negative and finite play.

* `X`, `K`, `V`: the states, the scalars and the values (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the scalars, ordered
* `[AddCommMonoid V]`, `[PartialOrder V]`, `[IsOrderedAddMonoid V]`, `[Module K V]`,
  `[PosSMulMono K V]`: the values, an ordered module whose order the weights `≥ 0` keep
* `rank`, `k`, `hk`: the rank that every transition of the kernel lowers
* `hn`: the weights are not negative
* `c`, `v`, `hv`: the constant and a solution of the system
* `L`, `hL`: a function with `L x ≤ c x + E_{k x}[L]` at every state
* `x`: the state

The result is `L x ≤ v x`. -/
theorem le_solution_of_lower {rank : X → ℕ} {k : Kern K X X} (hk : RankDecreasing rank k)
    (hn : ∀ x, Meas.NonNeg (k x)) {c v L : X → V} (hv : ∀ x, v x = c x + Meas.expect (k x) v)
    (hL : ∀ x, L x ≤ c x + Meas.expect (k x) L) (x : X) : L x ≤ v x := by
  induction hr : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [hv x]
    exact (hL x).trans (add_le_add le_rfl
      (Meas.expect_mono (hn x) fun y hy => ih (rank y) (hr ▸ hk x y hy) y rfl))

/-- **A function above one step of the system is above its solution**, for weights that are not
negative and finite play.

* `X`, `K`, `V`: the states, the scalars, the values (implicit)
* `[Semiring K]`, `[PartialOrder K]`, `[AddCommMonoid V]`, `[PartialOrder V]`, `[IsOrderedAddMonoid
  V]`, `[Module K V]`, `[PosSMulMono K V]`: `K` is a semiring; `K` is ordered; the elements of `V`
  can be added; `V` is ordered; sums in `V` respect the order; vectors with scalars; multiples
  respect the order
* `rank`: a natural number for each state (implicit)
* `k`: the kernel (implicit)
* `hk`: every real move lowers the rank
* `hn`: the weights are not negative
* `c`, `v`: a value for each state (implicit)
* `hv`: `∀ (x : X), v x = c x + (k x).expect v`
* `X`, `K`, `V` and their instances, `rank`, `k`, `hk`, `hn`, `c`, `v`, `hv`: as in
  `le_solution_of_lower`
* `U`, `hU`: a function with `c x + E_{k x}[U] ≤ U x` at every state
* `x`: the state

The result is `v x ≤ U x`. -/
theorem solution_le_of_upper {rank : X → ℕ} {k : Kern K X X} (hk : RankDecreasing rank k)
    (hn : ∀ x, Meas.NonNeg (k x)) {c v U : X → V} (hv : ∀ x, v x = c x + Meas.expect (k x) v)
    (hU : ∀ x, c x + Meas.expect (k x) U ≤ U x) (x : X) : v x ≤ U x := by
  induction hr : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [hv x]
    exact (add_le_add le_rfl
      (Meas.expect_mono (hn x) fun y hy => ih (rank y) (hr ▸ hk x y hy) y rfl)).trans (hU x)

end Compare

/-! ## A contained family -/

namespace ModelFamily

variable {K V ι : Type} {St : ι → Type} [Semiring K] [AddCommMonoid V] [Module K V] {Ω : Type}

/-- **Contained** (ruling 15): among the possibilities of the coarse description there is one that
is consistent with reality. The possibilities share the indices and the states of the models; they
may differ in payments, moves, exits, links and inputs.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in
  `ModelFamily.Consistent`
* `𝓕`: the set of possibilities, each a family with its inputs
* `r`: the rule of the metric
* `rank`, `c`, `k`, `read`: reality and the partial maps, as in `ModelFamily.Consistent`

The result is a proposition. -/
def Contained (𝓕 : Set (ModelFamily K V ι St × (Place ι St → V))) (r : PassRule ι St)
    (rank : Ω → ℕ) (c : Ω → V) (k : Kern K Ω Ω) (read : (i : ι) → Ω → Option (St i)) : Prop :=
  ∃ Fb ∈ 𝓕, Fb.1.Consistent r Fb.2 rank c k read

/-- **Consistent is contained in a set of one possibility.**

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in `Contained`
* `F`, `b`: the family and its inputs
* `r`, `rank`, `c`, `k`, `read`: as in `Contained`

The result is the equivalence. -/
theorem contained_singleton (F : ModelFamily K V ι St) (b : Place ι St → V) (r : PassRule ι St)
    (rank : Ω → ℕ) (c : Ω → V) (k : Kern K Ω Ω) (read : (i : ι) → Ω → Option (St i)) :
    Contained {(F, b)} r rank c k read ↔ F.Consistent r b rank c k read := by
  simp [Contained]

/-- more possibilities contain what fewer contain.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in `Contained`
* `𝓕`, `𝓖`, `h𝓕`: two sets of possibilities, the first inside the second (implicit)
* `r`, `rank`, `c`, `k`, `read`: as in `Contained` (implicit)
* `h`: the family is contained in the first set

The result is that it is contained in the second. -/
theorem Contained.mono {𝓕 𝓖 : Set (ModelFamily K V ι St × (Place ι St → V))} (h𝓕 : 𝓕 ⊆ 𝓖)
    {r : PassRule ι St} {rank : Ω → ℕ} {c : Ω → V} {k : Kern K Ω Ω}
    {read : (i : ι) → Ω → Option (St i)} (h : Contained 𝓕 r rank c k read) :
    Contained 𝓖 r rank c k read :=
  let ⟨Fb, hF, hc⟩ := h
  ⟨Fb, h𝓕 hF, hc⟩

/-- **The value of reality is the value of a possibility**: one and the same for all real states and
all models that describe them.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in `Contained`
* `𝓕`, `r`, `rank`, `c`, `k`, `read`, `h`: as in `Contained.mono`
* `hk`: every real move lowers the rank
* `hη`: no possibility has a circle of hand-overs without a move
* `hw`: every possibility is well posed

The result is a possibility whose value is that of reality at every state that a model describes.
-/
theorem Contained.exists_value {𝓕 : Set (ModelFamily K V ι St × (Place ι St → V))}
    {r : PassRule ι St} {rank : Ω → ℕ} {c : Ω → V} {k : Kern K Ω Ω}
    {read : (i : ι) → Ω → Option (St i)} (h : Contained 𝓕 r rank c k read)
    (hk : RankDecreasing rank k) (hη : ∀ Fb ∈ 𝓕, Fb.1.HandEnds r)
    (hw : ∀ Fb ∈ 𝓕, WellPosed V (Fb.1.joinKern r)) :
    ∃ Fb ∈ 𝓕, ∀ i s x, read i s = some x → Fb.1.value r Fb.2 ⟨i, x⟩ = linSolve rank c k s :=
  let ⟨Fb, hF, hc⟩ := h
  ⟨Fb, hF, fun _ _ _ hs => hc.value_eq hk (hη Fb hF) (value_isValue (hw Fb hF) Fb.2) hs⟩

/-- **Contained gives bounds on both sides**: any lower and any upper bound of the values of the
possibilities bounds the value of reality.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in `Contained`
* `[Preorder V]`: the order of the values
* `𝓕`, `r`, `rank`, `c`, `k`, `read`, `h`, `hk`, `hη`, `hw`: as in `Contained.exists_value`
* `i`, `s`, `x`, `hs`: the model `i` describes the real state `s` by `x`
* `lo`, `hi`, `hb`: bounds of the values of all possibilities at this place

The result is `lo ≤ linSolve rank c k s ∧ linSolve rank c k s ≤ hi`. -/
theorem Contained.bounds [Preorder V] {𝓕 : Set (ModelFamily K V ι St × (Place ι St → V))}
    {r : PassRule ι St} {rank : Ω → ℕ} {c : Ω → V} {k : Kern K Ω Ω}
    {read : (i : ι) → Ω → Option (St i)} (h : Contained 𝓕 r rank c k read)
    (hk : RankDecreasing rank k) (hη : ∀ Fb ∈ 𝓕, Fb.1.HandEnds r)
    (hw : ∀ Fb ∈ 𝓕, WellPosed V (Fb.1.joinKern r)) {i : ι} {s : Ω} {x : St i}
    (hs : read i s = some x) {lo hi : V}
    (hb : ∀ Fb ∈ 𝓕, lo ≤ Fb.1.value r Fb.2 ⟨i, x⟩ ∧ Fb.1.value r Fb.2 ⟨i, x⟩ ≤ hi) :
    lo ≤ linSolve rank c k s ∧ linSolve rank c k s ≤ hi := by
  obtain ⟨Fb, hF, hv⟩ := h.exists_value hk hη hw
  rw [← hv i s x hs]
  exact hb Fb hF

/-! ## Bounds with a certificate at every place -/

/-- **A lower function for all possibilities**: at every place it lies below one step of the joined
system of every possibility.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `Contained`
* `[LE V]`: the order of the values
* `𝓕`, `r`: the possibilities and the rule
* `L`: the function on the places

The result is a proposition. -/
def IsLower [LE V] (𝓕 : Set (ModelFamily K V ι St × (Place ι St → V))) (r : PassRule ι St)
    (L : Place ι St → V) : Prop :=
  ∀ Fb ∈ 𝓕, ∀ p, L p ≤ Fb.1.joinPay r Fb.2 p + Meas.expect (Fb.1.joinKern r p) L

/-- **An upper function for all possibilities**: at every place it lies above one step of the
joined system of every possibility.

* `K`, `V`, `ι`, `St`: the scalars, the values, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[LE V]`: `K` is a semiring; the elements of
  `V` can be added; vectors with scalars; the order of `V`
* `K`, `V`, `ι`, `St` and their instances, `[LE V]`: as in `IsLower`
* `𝓕`, `r`: the possibilities and the rule
* `U`: the function on the places

The result is a proposition. -/
def IsUpper [LE V] (𝓕 : Set (ModelFamily K V ι St × (Place ι St → V))) (r : PassRule ι St)
    (U : Place ι St → V) : Prop :=
  ∀ Fb ∈ 𝓕, ∀ p, Fb.1.joinPay r Fb.2 p + Meas.expect (Fb.1.joinKern r p) U ≤ U p

/-- **Fewer possibilities keep a lower function**: a refinement that excludes possibilities only
narrows the bounds.

* `K`, `V`, `ι`, `St`: the scalars, the values, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[LE V]`: `K` is a semiring; the elements of
  `V` can be added; vectors with scalars; the order of `V`
* `K`, `V`, `ι`, `St` and their instances, `[LE V]`: as in `IsLower`
* `𝓕`, `𝓖`, `h𝓕`: two sets of possibilities, the first inside the second (implicit)
* `r`, `L`, `h`: a lower function for the second set

The result is that it is one for the first. -/
theorem IsLower.anti [LE V] {𝓕 𝓖 : Set (ModelFamily K V ι St × (Place ι St → V))} (h𝓕 : 𝓕 ⊆ 𝓖)
    {r : PassRule ι St} {L : Place ι St → V} (h : IsLower 𝓖 r L) : IsLower 𝓕 r L :=
  fun Fb hF => h Fb (h𝓕 hF)

/-- **Fewer possibilities keep an upper function.**

* `K`, `V`, `ι`, `St`: the scalars, the values, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[LE V]`: `K` is a semiring; the elements of
  `V` can be added; vectors with scalars; the order of `V`
* `K`, `V`, `ι`, `St` and their instances, `[LE V]`: as in `IsLower`
* `𝓕`, `𝓖`, `h𝓕`: two sets of possibilities, the first inside the second (implicit)
* `r`, `U`, `h`: an upper function for the second set

The result is that it is one for the first. -/
theorem IsUpper.anti [LE V] {𝓕 𝓖 : Set (ModelFamily K V ι St × (Place ι St → V))} (h𝓕 : 𝓕 ⊆ 𝓖)
    {r : PassRule ι St} {U : Place ι St → V} (h : IsUpper 𝓖 r U) : IsUpper 𝓕 r U :=
  fun Fb hF => h Fb (h𝓕 hF)

section Order

variable [PartialOrder K] [PartialOrder V] [IsOrderedAddMonoid V] [PosSMulMono K V]

/-- **The lower bound alone**: a lower function for all possibilities bounds the value of reality
from below, at every real state that a model describes.

* `K`, `V`, `ι`, `St`, `Ω`: the scalars, the values, the names of the models, the states of each
  model, the possibilities (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[PartialOrder K]`, `[PartialOrder V]`,
  `[IsOrderedAddMonoid V]`, `[PosSMulMono K V]`: `K` is a semiring; the elements of `V` can be
  added; vectors with scalars; `K` is ordered; `V` is ordered; sums in `V` respect the order;
  multiples respect the order
* `K`, `V`, `ι`, `St`, `Ω` and their instances: as in `Contained`, with the ordered module of
  `le_solution_of_lower`
* `𝓕`, `r`, `rank`, `c`, `k`, `read`, `h`, `hk`: as in `Contained.exists_value`
* `rk`, `hr`: for every possibility a rank that its moves and hand-overs lower
* `hn`: the weights of every possibility are not negative
* `L`, `hL`: the lower function
* `i`, `s`, `x`, `hs`: the model `i` describes the real state `s` by `x`

The result is `L ⟨i, x⟩ ≤ linSolve rank c k s`. -/
theorem Contained.lower {𝓕 : Set (ModelFamily K V ι St × (Place ι St → V))} {r : PassRule ι St}
    {rank : Ω → ℕ} {c : Ω → V} {k : Kern K Ω Ω} {read : (i : ι) → Ω → Option (St i)}
    (h : Contained 𝓕 r rank c k read) (hk : RankDecreasing rank k)
    (rk : ModelFamily K V ι St × (Place ι St → V) → Place ι St → ℕ)
    (hr : ∀ Fb ∈ 𝓕, RankDecreasing (rk Fb) (Fb.1.joinKern r))
    (hn : ∀ Fb ∈ 𝓕, ∀ p, Meas.NonNeg (Fb.1.joinKern r p)) {L : Place ι St → V}
    (hL : IsLower 𝓕 r L) {i : ι} {s : Ω} {x : St i} (hs : read i s = some x) :
    L ⟨i, x⟩ ≤ linSolve rank c k s := by
  obtain ⟨Fb, hF, hv⟩ := h.exists_value hk (fun Fb hF => handEnds_of_rank (hr Fb hF))
    fun Fb hF => wellPosed_of_rank (hr Fb hF)
  rw [← hv i s x hs]
  exact le_solution_of_lower (hr Fb hF) (hn Fb hF) ((Fb.1.isValue_iff r Fb.2 _).1
    (value_isValue (wellPosed_of_rank (hr Fb hF)) Fb.2)) (hL Fb hF) _

/-- **The upper bound alone**: an upper function for all possibilities bounds the value of reality
from above, at every real state that a model describes.

* `K`, `V`, `ι`, `St`, `Ω`: the scalars, the values, the names of the models, the states of each
  model, the possibilities (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[PartialOrder K]`, `[PartialOrder V]`,
  `[IsOrderedAddMonoid V]`, `[PosSMulMono K V]`: `K` is a semiring; the elements of `V` can be
  added; vectors with scalars; `K` is ordered; `V` is ordered; sums in `V` respect the order;
  multiples respect the order
* `K`, `V`, `ι`, `St`, `Ω` and their instances: as in `Contained.lower`
* `𝓕`, `r`, `rank`, `c`, `k`, `read`, `h`, `hk`, `rk`, `hr`, `hn`: as in `Contained.lower`
* `U`, `hU`: the upper function
* `i`, `s`, `x`, `hs`: the model `i` describes the real state `s` by `x`

The result is `linSolve rank c k s ≤ U ⟨i, x⟩`. -/
theorem Contained.upper {𝓕 : Set (ModelFamily K V ι St × (Place ι St → V))} {r : PassRule ι St}
    {rank : Ω → ℕ} {c : Ω → V} {k : Kern K Ω Ω} {read : (i : ι) → Ω → Option (St i)}
    (h : Contained 𝓕 r rank c k read) (hk : RankDecreasing rank k)
    (rk : ModelFamily K V ι St × (Place ι St → V) → Place ι St → ℕ)
    (hr : ∀ Fb ∈ 𝓕, RankDecreasing (rk Fb) (Fb.1.joinKern r))
    (hn : ∀ Fb ∈ 𝓕, ∀ p, Meas.NonNeg (Fb.1.joinKern r p)) {U : Place ι St → V}
    (hU : IsUpper 𝓕 r U) {i : ι} {s : Ω} {x : St i} (hs : read i s = some x) :
    linSolve rank c k s ≤ U ⟨i, x⟩ := by
  obtain ⟨Fb, hF, hv⟩ := h.exists_value hk (fun Fb hF => handEnds_of_rank (hr Fb hF))
    fun Fb hF => wellPosed_of_rank (hr Fb hF)
  rw [← hv i s x hs]
  exact solution_le_of_upper (hr Fb hF) (hn Fb hF) ((Fb.1.isValue_iff r Fb.2 _).1
    (value_isValue (wellPosed_of_rank (hr Fb hF)) Fb.2)) (hU Fb hF) _

/-! ## Brackets of numbers -/

omit [PartialOrder K] [PosSMulMono K V] in
/-- **A bracket of payments and inputs, from below**: if all possibilities have the same weights and
constants that are at least `clo`, the solution with the constant `clo` is a lower function. The
payments may have any sign.

* `K`, `V`, `ι`, `St`: the scalars, the values, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[PartialOrder V]`, `[IsOrderedAddMonoid V]`:
  `K` is a semiring; the elements of `V` can be added; vectors with scalars; `V` is ordered; sums in
  `V` respect the order
* `K`, `V`, `ι`, `St` and their instances: as in `Contained.lower`, the scalars without order
* `𝓕`, `r`: the possibilities and the rule (implicit)
* `kj`, `hkj`: the joined kernel of all possibilities
* `clo`, `hc`: a constant for each place, at most the constant of every possibility
* `L`, `hL`: the solution of the system with the constant `clo`

The result is `IsLower 𝓕 r L`. -/
theorem isLower_of_pay {𝓕 : Set (ModelFamily K V ι St × (Place ι St → V))} {r : PassRule ι St}
    {kj : Kern K (Place ι St) (Place ι St)} (hkj : ∀ Fb ∈ 𝓕, Fb.1.joinKern r = kj)
    {clo L : Place ι St → V} (hc : ∀ Fb ∈ 𝓕, ∀ p, clo p ≤ Fb.1.joinPay r Fb.2 p)
    (hL : ∀ p, L p = clo p + Meas.expect (kj p) L) : IsLower 𝓕 r L := fun Fb hF p => by
  rw [hkj Fb hF]
  exact (hL p).le.trans (add_le_add (hc Fb hF p) le_rfl)

omit [PartialOrder K] [PosSMulMono K V] in
/-- **A bracket of payments and inputs, from above**: the solution with constants that are at least
those of every possibility is an upper function. The payments may have any sign.

* `K`, `V`, `ι`, `St`: the scalars, the values, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[PartialOrder V]`, `[IsOrderedAddMonoid V]`:
  `K` is a semiring; the elements of `V` can be added; vectors with scalars; `V` is ordered; sums in
  `V` respect the order
* `𝓕`: an element of `Set (ModelFamily K V ι St × (Place ι St → V))`
* `r`: the rule of the metric (implicit)
* `kj`: an element of `Kern K (Place ι St) (Place ι St)`
* `hkj`: `∀ Fb ∈ 𝓕, Fb.1.joinKern r = kj`
* `K`, `V`, `ι`, `St` and their instances, `𝓕`, `r`, `kj`, `hkj`: as in `isLower_of_pay`
* `chi`, `hc`: a constant for each place, at least the constant of every possibility
* `U`, `hU`: the solution of the system with the constant `chi`

The result is `IsUpper 𝓕 r U`. -/
theorem isUpper_of_pay {𝓕 : Set (ModelFamily K V ι St × (Place ι St → V))} {r : PassRule ι St}
    {kj : Kern K (Place ι St) (Place ι St)} (hkj : ∀ Fb ∈ 𝓕, Fb.1.joinKern r = kj)
    {chi U : Place ι St → V} (hc : ∀ Fb ∈ 𝓕, ∀ p, Fb.1.joinPay r Fb.2 p ≤ chi p)
    (hU : ∀ p, U p = chi p + Meas.expect (kj p) U) : IsUpper 𝓕 r U := fun Fb hF p => by
  rw [hkj Fb hF]
  exact (add_le_add (hc Fb hF p) le_rfl).trans (hU p).ge

omit [PosSMulMono K V] in
/-- **A bracket of the weights too, from below**: the solution with constants and weights that are
at most those of every possibility is a lower function, if it is not negative (so it is for payments
that are not negative, `linSolve_nonneg`).

* `K`, `V`, `ι`, `St`: the scalars, the values, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[PartialOrder K]`, `[PartialOrder V]`,
  `[IsOrderedAddMonoid V]`: `K` is a semiring; the elements of `V` can be added; vectors with
  scalars; `K` is ordered; `V` is ordered; sums in `V` respect the order
* `K`, `V`, `ι`, `St` and their instances: as in `Contained.lower`
* `[SMulPosMono K V]`: a value `≥ 0` keeps the order of the weights
* `𝓕`, `r`: the possibilities and the rule (implicit)
* `clo`, `klo`, `hc`, `hk`: constants and weights that are at most those of every possibility
* `L`, `h0`, `hL`: the solution of the system with `clo` and `klo`, not negative

The result is `IsLower 𝓕 r L`. -/
theorem isLower_of_bracket [SMulPosMono K V]
    {𝓕 : Set (ModelFamily K V ι St × (Place ι St → V))} {r : PassRule ι St}
    {clo L : Place ι St → V} {klo : Kern K (Place ι St) (Place ι St)}
    (hc : ∀ Fb ∈ 𝓕, ∀ p, clo p ≤ Fb.1.joinPay r Fb.2 p)
    (hk : ∀ Fb ∈ 𝓕, ∀ p, klo p ≤ Fb.1.joinKern r p) (h0 : ∀ p, 0 ≤ L p)
    (hL : ∀ p, L p = clo p + Meas.expect (klo p) L) : IsLower 𝓕 r L := fun Fb hF p =>
  (hL p).le.trans (add_le_add (hc Fb hF p) (Meas.expect_mono_measure (hk Fb hF p) h0))

omit [PosSMulMono K V] in
/-- **A bracket of the weights too, from above**: the solution with constants and weights that are
at least those of every possibility is an upper function, if it is not negative.

* `K`, `V`, `ι`, `St`: the scalars, the values, the names of the models, the states of each model
  (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `[PartialOrder K]`, `[PartialOrder V]`,
  `[IsOrderedAddMonoid V]`, `[SMulPosMono K V]`: `K` is a semiring; the elements of `V` can be
  added; vectors with scalars; `K` is ordered; `V` is ordered; sums in `V` respect the order;
  multiples respect the order
* `𝓕`: an element of `Set (ModelFamily K V ι St × (Place ι St → V))`
* `r`: the rule of the metric (implicit)
* `K`, `V`, `ι`, `St` and their instances, `[SMulPosMono K V]`, `𝓕`, `r`: as in
  `isLower_of_bracket`
* `chi`, `khi`, `hc`, `hk`: constants and weights that are at least those of every possibility
* `U`, `h0`, `hU`: the solution of the system with `chi` and `khi`, not negative

The result is `IsUpper 𝓕 r U`. -/
theorem isUpper_of_bracket [SMulPosMono K V]
    {𝓕 : Set (ModelFamily K V ι St × (Place ι St → V))} {r : PassRule ι St}
    {chi U : Place ι St → V} {khi : Kern K (Place ι St) (Place ι St)}
    (hc : ∀ Fb ∈ 𝓕, ∀ p, Fb.1.joinPay r Fb.2 p ≤ chi p)
    (hk : ∀ Fb ∈ 𝓕, ∀ p, Fb.1.joinKern r p ≤ khi p) (h0 : ∀ p, 0 ≤ U p)
    (hU : ∀ p, U p = chi p + Meas.expect (khi p) U) : IsUpper 𝓕 r U := fun Fb hF p =>
  (add_le_add (hc Fb hF p) (Meas.expect_mono_measure (hk Fb hF p) h0)).trans (hU p).ge

end Order

end ModelFamily

/-! ## Weights in a bracket and payments of any sign -/

/-- **The claim**: smaller weights give smaller values, for payments of any sign. It is **false**
(`not_WeightBracket`); for payments that are not negative it holds (`linSolve_mono_kernel`).

The result is a proposition over the rationals. -/
def WeightBracket : Prop :=
  ∀ (X : Type) (rank : X → ℕ) (c : X → ℚ) (k k' : Kern ℚ X X), RankDecreasing rank k' →
    (∀ x, Meas.NonNeg (k x)) → (∀ x, k x ≤ k' x) →
    ∀ x, linSolve rank c k x ≤ linSolve rank c k' x

/-- **With negative payments the values with the extreme weights are no bounds**: one move with the
weight 1/2 or 1 to a state that pays -1 has the values -1/2 and -1.

The result is the negation of the claim `WeightBracket`. -/
theorem not_WeightBracket : ¬ WeightBracket := by
  intro h
  let ks : ℚ → Kern ℚ Bool Bool := fun w x => if x then 0 else Finsupp.single true w
  let c : Bool → ℚ := fun x => if x then -1 else 0
  let rank : Bool → ℕ := fun x => if x then 0 else 1
  have hr : ∀ w, RankDecreasing rank (ks w) := by
    rintro w (_ | _) y hy
    · have : y = true := by
        by_contra hne
        have : ks w false y = 0 := by simp [ks, Ne.symm hne]
        exact Finsupp.mem_support_iff.1 hy this
      subst this
      decide
    · simp [ks] at hy
  have hv : ∀ w, linSolve rank c (ks w) false = -w := fun w => by
    have h1 : linSolve rank c (ks w) true = -1 := linSolve_of_zero _ _ rfl
    rw [linSolve_eq (hr w)]
    simp [ks, c, Meas.expect, h1]
  have e := h Bool rank c (ks (1 / 2)) (ks 1) (hr 1)
    (by rintro (_ | _) a <;> simp [ks, Finsupp.single_apply]; split_ifs <;> norm_num)
    (by rintro (_ | _) a <;> simp [ks, Finsupp.single_apply]; split_ifs <;> norm_num) false
  rw [hv, hv] at e
  norm_num at e

end SafeAgents

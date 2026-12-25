import Trial.Levels.FamilyPosed

/-!
# Trial: a consistent family of models (plan task 6.1): the values are those of reality

Two models of one modeller may disagree; *consistent* is a named property and no law (ruling 15;
`notes/model-families.md`, Section 8). It is said relative to a model that is taken as reality (the
analyst's finest one), or to any finer model, which every model of the family reads by a partial
map: `read s = some x` says that the model describes the real state `s` by its state `x`, and
`read s = none` that it says nothing of `s`, because `s` lies outside its part or in the middle of
one of its steps.

* **The summary of reality** for one model: `summaryPay` and `summaryKern`, the payments and the
  weighted landing on the way from a real state to the next one that the model describes. It is the
  core's elimination of all states that the model does not describe.
* `PartModel.Summarises`: a model is the summary of reality at every real state that it describes.
  Such a model exists exactly if the summary is the same at any two real states that it describes
  by one state (`exists_summarises_iff`).
  `PartModel.Summarises.value_eq`: with the values of reality at its exits, its value at `x` is the
  value of reality at every real state that it describes by `x`.
* `ModelFamily.Consistent`: the same for a family, with its hand-overs and inputs.
  `ModelFamily.Consistent.value_eq`: the value of the family at a state that describes a real state
  is that of reality there. `ModelFamily.Consistent.cut_value_eq`: so is the value in any model by
  itself, with the inputs at its blind spots taken from the values in the other models.
* `ModelFamily.SameAlong`: the correspondences of the links are those of reality; then
  corresponding states have equal values (`ModelFamily.Consistent.value_same`).
* The other data of a model: `AgreesAlong` for a function of the state (the target of a goal label,
  the relevant humans), `ImageAlong` for a weight on the states and for a belief about the present
  state.

Choice: a model describes a real state at the moments at which it has a state of its own. In the
middle of one of its steps it says nothing (`none`), although its last state is still the present
one; so a coarse step is the way from one described state to the next.

This form asks for the summary at every real state, so a coarse state stands for real states with
the same future, and an entry law is a point mass. The form in the mean, with spread entry laws, is
in `FamilyMean.lean`; there too: the landing laws alone are not enough.
-/

namespace SafeAgents

/-! ## Data of a model along a partial map -/

/-- **The image of a finite measure under a partial map**: the weight of each outcome moves to its
image, and that of the outcomes without image is dropped.

* `K`, `α`, `β`: the scalars, the outcomes and their images (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `f`: the partial map
* `d`: the finite measure

The result is a finite measure on `β`. -/
noncomputable def Meas.partImage {K α β : Type} [Semiring K] (f : α → Option β) (d : Meas K α) :
    Meas K β :=
  Meas.bind d fun a => (f a).elim 0 Meas.pure

/-- the expectation under the image by a partial map.

* `K`, `α`, `β`, `V`: the scalars, the outcomes, their images and the values (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the values form a module over the scalars
* `f`, `d`: the partial map and the finite measure
* `g`: the integrand

The result is the expectation of `g ∘ f`, read as 0 where `f` is not defined. -/
theorem Meas.expect_partImage {K α β V : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    (f : α → Option β) (d : Meas K α) (g : β → V) :
    Meas.expect (Meas.partImage f d) g = Meas.expect d fun a => (f a).elim 0 g := by
  rw [Meas.partImage, Meas.expect_bind]
  refine Meas.expect_congr fun a _ => ?_
  cases f a <;> simp

/-- under a map that is defined everywhere it is the image measure, so `ImageAlong` is the
denotation of `MergedAlong` (`SafeAgents/Models/World.lean`).

* `K`, `α`, `β`, `[Semiring K]`: as in `Meas.partImage`
* `f`, `d`: the map and the finite measure

The result is the equation of the two images. -/
theorem Meas.partImage_some {K α β : Type} [Semiring K] (f : α → β) (d : Meas K α) :
    Meas.partImage (fun a => some (f a)) d = Meas.map f d := (Meas.map_eq_bind f d).symm

/-- **Consistent, for a datum that is a function of the state**: the target of a goal label, the
labels of the relevant humans, whether play has ended.

* `Ω`, `X`, `A`: the real states, the states of the model and the values of the datum (implicit)
* `read`: the partial map from the real states to those of the model
* `f`, `f'`: the datum in reality and in the model

The result is the proposition that the two agree at every real state that the model describes. -/
def AgreesAlong {Ω X A : Type} (read : Ω → Option X) (f : Ω → A) (f' : X → A) : Prop :=
  ∀ s x, read s = some x → f' x = f s

/-- **Consistent, for a weight on the states** (the importance measure) and for a belief about the
present state: the coarse one is the image of the fine one, on the part that the model describes.

* `K`, `Ω`, `X`: the scalars, the real states and the states of the model (implicit)
* `[Semiring K]`: the sums of weights
* `read`: the partial map
* `μ`, `μ'`: the weight on the real states and on the states of the model

The result is a proposition; the mass of `μ'` is that of the part that the model describes. -/
def ImageAlong {K Ω X : Type} [Semiring K] (read : Ω → Option X) (μ : Meas K Ω)
    (μ' : Meas K X) : Prop := μ' = Meas.partImage read μ

/-! ## The summary of reality for one model -/

section Summary

variable {K V Ω X : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- **The summary of the payments** of reality: what the quantity collects from a real state on
until the next one that the model describes. (*Until* begins after the state itself.)

* `K`, `V`, `Ω`, `X`: the scalars, the values, the real states and those of the model (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the values form a module over the scalars
* `rank`, `c`, `k`: reality, as a linear quantity reads it: a rank, the payments (at a real state at
  which play ends, what is collected there) and the weighted moves
* `read`: the partial map from the real states to those of the model

The result is a value for each real state, read at the states that the model describes. -/
noncomputable def summaryPay (rank : Ω → ℕ) (c : Ω → V) (k : Kern K Ω Ω) (read : Ω → Option X) :
    Ω → V :=
  elimConst rank c k {s | read s = none}

/-- **The summary of the moves** of reality: the weighted law of the next real state that the model
describes, as a law on the states of the model. Landing laws, durations and behaviour enter it
together, as the weights of the quantity's kernel.

* `K`, `Ω`, `X`, `[Semiring K]`: as in `summaryPay`
* `rank`, `k`, `read`: as in `summaryPay`

The result is a kernel from the real states to the states of the model. -/
noncomputable def summaryKern (rank : Ω → ℕ) (k : Kern K Ω Ω) (read : Ω → Option X) : Kern K Ω X :=
  fun s => Meas.partImage read (elimKernel rank k {s | read s = none} s)

/-- **A model is the summary of reality** at every real state that it describes by a state that is
no exit: the row *consistent* of the payments and of the moves (landing laws, durations and
believed behaviour at once, as the quantity reads them).

* `K`, `V`, `Ω`, `X`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `summaryPay`
* `M`: the model
* `rank`, `c`, `k`, `read`: as in `summaryPay`

The result is a proposition, the conjunction of the fields. -/
structure PartModel.Summarises (M : PartModel K V X) (rank : Ω → ℕ) (c : Ω → V) (k : Kern K Ω Ω)
    (read : Ω → Option X) : Prop where
  /-- the payment is the summary of the payments -/
  pay : ∀ s x, read s = some x → M.exit x = false → M.pay x = summaryPay rank c k read s
  /-- the moves are the summary of the moves -/
  kern : ∀ s x, read s = some x → M.exit x = false → M.kern x = summaryKern rank k read s

/-- **When a model can be the summary of reality at every real state**: exactly if the summary of
reality is the same at any two real states that the model describes by one state (that is no exit).

* `K`, `V`, `Ω`, `X`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `summaryPay`
* `rank`, `c`, `k`, `read`: as in `summaryPay`
* `ex`: the exits of the model

The result is the equivalence. -/
theorem exists_summarises_iff (rank : Ω → ℕ) (c : Ω → V) (k : Kern K Ω Ω) (read : Ω → Option X)
    (ex : X → Bool) :
    (∃ M : PartModel K V X, M.exit = ex ∧ M.Summarises rank c k read) ↔
      ∀ s s' x, read s = some x → read s' = some x → ex x = false →
        summaryPay rank c k read s = summaryPay rank c k read s' ∧
          summaryKern rank k read s = summaryKern rank k read s' := by
  classical
  constructor
  · rintro ⟨M, rfl, h⟩ s s' x hs hs' he
    exact ⟨(h.pay s x hs he).symm.trans (h.pay s' x hs' he),
      (h.kern s x hs he).symm.trans (h.kern s' x hs' he)⟩
  · intro h
    refine ⟨⟨ex,
      fun x => if hx : ∃ s, read s = some x then summaryPay rank c k read hx.choose else 0,
      fun x => if hx : ∃ s, read s = some x then summaryKern rank k read hx.choose else 0⟩, rfl,
      ⟨fun s x hs he => ?_, fun s x hs he => ?_⟩⟩
    · have hx : ∃ s, read s = some x := ⟨s, hs⟩
      exact (dite_eq_left hx).trans (h _ s x hx.choose_spec hs he).1
    · have hx : ∃ s, read s = some x := ⟨s, hs⟩
      exact (dite_eq_left hx).trans (h _ s x hx.choose_spec hs he).2

/-- **One step of the summary**: the value of reality at a described state, if it is a function `w`
of the model's state at the described states of lower rank.

* `K`, `V`, `Ω`, `X`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `summaryPay`
* `rank`, `c`, `k`, `read`: as in `summaryPay` (`rank` and `k` implicit)
* `hk`: every real move lowers the rank
* `s`: the real state
* `w`: the function on the states of the model
* `h`: it gives the value of reality at every described real state of lower rank

The result is `summaryPay … s + E_{summaryKern … s}[w] = linSolve rank c k s`. -/
theorem summary_step {rank : Ω → ℕ} {k : Kern K Ω Ω} (hk : RankDecreasing rank k) (c : Ω → V)
    (read : Ω → Option X) (s : Ω) (w : X → V)
    (h : ∀ s' x', rank s' < rank s → read s' = some x' → w x' = linSolve rank c k s') :
    summaryPay rank c k read s + Meas.expect (summaryKern rank k read s) w =
      linSolve rank c k s := by
  rw [elimination_step {s | read s = none} hk c s, summaryKern, Meas.expect_partImage]
  refine congrArg (summaryPay rank c k read s + ·) (Meas.expect_congr fun s' hs' => ?_)
  obtain ⟨hn, hlt⟩ := elimKernel_support _ hk s s' hs'
  obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.1 hn
  rw [hx']
  exact h s' x' hlt hx'

/-- **The value of a model that is the summary of reality**, with the values of reality at its
exits: at every real state that the model describes it is the value of reality. No rank and no
uniqueness is asked of the model.

* `K`, `V`, `Ω`, `X`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `summaryPay`
* `M`, `rank`, `c`, `k`, `read`: the model, reality and the partial map (implicit)
* `h`: the model is the summary of reality
* `hk`: every real move lowers the rank
* `b`: the inputs of the model
* `hb`: at an exit that describes a real state the input is the value of reality there
* `v`, `hv`: a value of the model with these inputs
* `s`, `x`, `hs`: a real state that the model describes by `x`

The result is `v x = linSolve rank c k s`. -/
theorem PartModel.Summarises.value_eq {M : PartModel K V X} {rank : Ω → ℕ} {c : Ω → V}
    {k : Kern K Ω Ω} {read : Ω → Option X} (h : M.Summarises rank c k read)
    (hk : RankDecreasing rank k) {b : X → V}
    (hb : ∀ s x, read s = some x → M.exit x = true → b x = linSolve rank c k s) {v : X → V}
    (hv : M.IsValue b v) {s : Ω} {x : X} (hs : read s = some x) : v x = linSolve rank c k s := by
  induction hn : rank s using Nat.strong_induction_on generalizing s x with
  | _ n ih =>
    cases he : M.exit x with
    | true => rw [hv.stop x he, hb s x hs he]
    | false =>
      rw [hv.move x he, h.pay s x hs he, h.kern s x hs he]
      exact summary_step hk c read s v fun s' x' hlt hx' => ih (rank s') (hn ▸ hlt) hx' rfl

end Summary

/-! ## A consistent family -/

namespace ModelFamily

variable {K V ι : Type} {St : ι → Type} [Semiring K]

/-- **No circle of hand-overs without a move**: a number for each place that every hand-over in use
lowers. A circle of hand-overs alone (`x` in `A` passes on to `y` in `B`, and `y` back to `x`) would
say nothing of the value. Finite play across the family implies it (`handEnds_of_rank`).

* `K`, `V`, `ι`, `St`, `[Semiring K]`: as in `ModelFamily.handAt`
* `F`, `r`: the family and the rule

The result is a proposition. -/
def HandEnds (F : ModelFamily K V ι St) (r : PassRule ι St) : Prop :=
  ∃ η : Place ι St → ℕ, ∀ p ε, F.handAt r p = some ε → ∀ q ∈ ε.support, η q < η p

/-- finite play across the family excludes a circle of hand-overs.

* `K`, `V`, `ι`, `St`, `[Semiring K]`: as in `ModelFamily.handAt`
* `F`, `r`: the family and the rule (implicit)
* `rank`, `h`: a rank on the places that every move and every hand-over lowers

The result is `F.HandEnds r`. -/
theorem handEnds_of_rank {F : ModelFamily K V ι St} {r : PassRule ι St} {rank : Place ι St → ℕ}
    (h : RankDecreasing rank (F.joinKern r)) : F.HandEnds r :=
  ⟨rank, fun p ε hp q hq => h p q (by rwa [F.joinKern_hand hp])⟩

variable [AddCommMonoid V] [Module K V] {Ω : Type}

/-- **A consistent family** (ruling 15), at every real state: the coarse data of every model, where
the rule uses it, are the summary of reality.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in
  `ModelFamily.IsValue`
* `Ω`: the real states (implicit)
* `F`, `r`, `b`: the family, the rule and the inputs at the exits at which no link is used
* `rank`, `c`, `k`: reality, as a linear quantity reads it, as in `summaryPay`. It may be a model of
  the family itself, read by `some`
* `read`: for each model the partial map from the real states to its states

The result is a proposition, the conjunction of the fields. -/
structure Consistent (F : ModelFamily K V ι St) (r : PassRule ι St) (b : Place ι St → V)
    (rank : Ω → ℕ) (c : Ω → V) (k : Kern K Ω Ω) (read : (i : ι) → Ω → Option (St i)) : Prop where
  /-- payments and moves of every model, at the states at which it is in use, are the summary of
  reality -/
  moves : ∀ i, (F.cut r i).Summarises rank c k (read i)
  /-- where the description passes on, the entry law is the point mass on the state by which the
  other model describes the same real state -/
  hand : ∀ i s x ε, read i s = some x → F.handAt r ⟨i, x⟩ = some ε →
    ∃ j y, read j s = some y ∧ ε = Meas.pure ⟨j, y⟩
  /-- at an exit at which no link is used the input is the value of reality -/
  input : ∀ i s x, read i s = some x → F.handAt r ⟨i, x⟩ = none → (F.model i).exit x = true →
    b ⟨i, x⟩ = linSolve rank c k s

/-- **In a consistent family the value is that of reality**: at every state by which a model
describes a real state. Two models that describe one real state have the same value there, and it
does not matter which one the rule uses.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in `Consistent`
* `F`, `r`, `b`, `rank`, `c`, `k`, `read`: as in `Consistent` (implicit)
* `h`: the family is consistent
* `hk`: every real move lowers the rank
* `hη`: there is no circle of hand-overs without a move
* `v`, `hv`: a value of the family, a solution of the joined system
* `i`, `s`, `x`, `hs`: the model `i` describes the real state `s` by `x`

The result is `v ⟨i, x⟩ = linSolve rank c k s`. -/
theorem Consistent.value_eq {F : ModelFamily K V ι St} {r : PassRule ι St} {b : Place ι St → V}
    {rank : Ω → ℕ} {c : Ω → V} {k : Kern K Ω Ω} {read : (i : ι) → Ω → Option (St i)}
    (h : F.Consistent r b rank c k read) (hk : RankDecreasing rank k) (hη : F.HandEnds r)
    {v : Place ι St → V} (hv : F.IsValue r b v) {i : ι} {s : Ω} {x : St i}
    (hs : read i s = some x) : v ⟨i, x⟩ = linSolve rank c k s := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · have : Subsingleton V := Module.subsingleton K V
    exact Subsingleton.elim _ _
  obtain ⟨η, hη⟩ := hη
  induction hn : rank s using Nat.strong_induction_on generalizing i s x with
  | _ n ihs =>
    induction hm : η ⟨i, x⟩ using Nat.strong_induction_on generalizing i x with
    | _ m ihp =>
      cases hp : F.handAt r ⟨i, x⟩ with
      | some ε =>
        obtain ⟨j, y, hy, rfl⟩ := h.hand i s x ε hs hp
        rw [hv.hand _ _ hp, Meas.expect_pure]
        exact ihp (η ⟨j, y⟩) (hm ▸ hη _ _ hp ⟨j, y⟩ (by simp [Meas.pure])) hy rfl
      | none =>
        cases he : (F.model i).exit x with
        | true => rw [hv.stop _ hp he, h.input i s x hs hp he]
        | false =>
          have hc : (F.cut r i).exit x = false := by simp [cut, hp, he]
          have e1 := (h.moves i).pay s x hs hc
          have e2 := (h.moves i).kern s x hs hc
          rw [hv.move _ hp he]
          show (F.cut r i).pay x + Meas.expect ((F.cut r i).kern x) _ = _
          rw [e1, e2]
          exact summary_step hk c (read i) s (fun x' => v ⟨i, x'⟩) fun s' x' hlt hx' =>
            ihs (rank s') (hn ▸ hlt) hx' rfl

/-- **The value in any model by itself is that of reality**, in a consistent family, with the
inputs at its blind spots taken from the values in the other models: at every real state that the
model describes.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in `Consistent`
* `F`, `r`, `b`, `rank`, `c`, `k`, `read`, `h`, `hk`, `hη`: as in `Consistent.value_eq`
* `v`, `hv`: a value of the family, from which the inputs are computed
* `i`: the model
* `u`, `hu`: a value in this model, cut at its blind spots, with the inputs `F.inputs r b v i`
* `s`, `x`, `hs`: the model describes the real state `s` by `x`

The result is `u x = linSolve rank c k s`. -/
theorem Consistent.cut_value_eq {F : ModelFamily K V ι St} {r : PassRule ι St}
    {b : Place ι St → V} {rank : Ω → ℕ} {c : Ω → V} {k : Kern K Ω Ω}
    {read : (i : ι) → Ω → Option (St i)} (h : F.Consistent r b rank c k read)
    (hk : RankDecreasing rank k) (hη : F.HandEnds r) {v : Place ι St → V} (hv : F.IsValue r b v)
    {i : ι} {u : St i → V} (hu : (F.cut r i).IsValue (F.inputs r b v i) u) {s : Ω} {x : St i}
    (hs : read i s = some x) : u x = linSolve rank c k s :=
  (h.moves i).value_eq hk (fun _ x' hs' he =>
    (((F.isValue_iff_cut r b v).1 hv i).stop x' he).symm.trans (h.value_eq hk hη hv hs')) hu hs

/-- **Two models that describe one real state agree there**, in a consistent family.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in `Consistent`
* `F`, `r`, `b`, `rank`, `c`, `k`, `read`, `h`, `hk`, `hη`, `v`, `hv`: as in `Consistent.value_eq`
* `i`, `j`, `s`, `x`, `y`, `hx`, `hy`: the models `i`, `j` describe the real state `s` by `x`, `y`

The result is `v ⟨i, x⟩ = v ⟨j, y⟩`. -/
theorem Consistent.value_overlap {F : ModelFamily K V ι St} {r : PassRule ι St}
    {b : Place ι St → V} {rank : Ω → ℕ} {c : Ω → V} {k : Kern K Ω Ω}
    {read : (i : ι) → Ω → Option (St i)} (h : F.Consistent r b rank c k read)
    (hk : RankDecreasing rank k) (hη : F.HandEnds r) {v : Place ι St → V} (hv : F.IsValue r b v)
    {i j : ι} {s : Ω} {x : St i} {y : St j} (hx : read i s = some x) (hy : read j s = some y) :
    v ⟨i, x⟩ = v ⟨j, y⟩ :=
  (h.value_eq hk hη hv hx).trans (h.value_eq hk hη hv hy).symm

omit [AddCommMonoid V] [Module K V] in
/-- **The correspondences are those of reality**: two states correspond exactly if some real state
is described by both. It is a named property, no law; the correspondence is read by no value.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `Ω`: as in `Consistent`
* `F`: the family
* `read`: for each model the partial map from the real states to its states

The result is a proposition on all links of the family. -/
def SameAlong (F : ModelFamily K V ι St) (read : (i : ι) → Ω → Option (St i)) : Prop :=
  ∀ i j x y, (F.link i j).same x y ↔ ∃ s, read i s = some x ∧ read j s = some y

/-- **Corresponding states have equal values**, in a consistent family whose correspondences are
those of reality.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in `Consistent`
* `F`, `r`, `b`, `rank`, `c`, `k`, `read`, `h`, `hk`, `hη`, `v`, `hv`: as in `Consistent.value_eq`
* `hF`: the correspondences are those of reality
* `i`, `j`, `x`, `y`, `hxy`: the link from `i` to `j` lets `x` correspond to `y`

The result is `v ⟨i, x⟩ = v ⟨j, y⟩`. -/
theorem Consistent.value_same {F : ModelFamily K V ι St} {r : PassRule ι St}
    {b : Place ι St → V} {rank : Ω → ℕ} {c : Ω → V} {k : Kern K Ω Ω}
    {read : (i : ι) → Ω → Option (St i)} (h : F.Consistent r b rank c k read)
    (hk : RankDecreasing rank k) (hη : F.HandEnds r) {v : Place ι St → V} (hv : F.IsValue r b v)
    (hF : F.SameAlong read) {i j : ι} {x : St i} {y : St j} (hxy : (F.link i j).same x y) :
    v ⟨i, x⟩ = v ⟨j, y⟩ :=
  let ⟨_, hx, hy⟩ := (hF i j x y).1 hxy
  h.value_overlap hk hη hv hx hy

end ModelFamily

end SafeAgents

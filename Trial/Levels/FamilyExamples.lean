import Trial.Levels.FamilyCountValue

/-!
# Trial: a fine short-term model inside one coarse state (plan task 6.1)

The worked example of `notes/model-families.md`, Section 3: a coarse model `M₀` and a finer model
`M₁` that describes what can happen until the state of `M₀` changes. An exit `e` of `M₁` hands over
to `M₀`, at the state `φ(e)`.

* `twoModels`: the family of a coarse and a finer model. Every exit of the finer one is handed over
  to the coarser; a place of the coarser one can be handed over to the finer (`down`, used in
  `FamilyExamplesStep.lean`; here it is empty).
* `twoLevels_isValue_iff`: **the value on two levels is the single-level formula on `M₁` with
  boundary values taken from `M₀` through `φ`**, for every linear quantity: the capability for a
  goal of the coarse model (Section 3.1) with the contribution 0 at the interior states. `M₀` is
  evaluated as it stands.
* `twoLevels_count_iff`: the count of trajectory goals on two levels (Section 3.3): the count of
  `M₁` with the boundary values `V₀(φ(e))`.
* `Inside.values`: the two-level count differs from that of `M₀` alone. If the one coarse step has
  one more target inside, and all terms are 1, the count is 3 instead of 2.
-/

namespace SafeAgents

variable {K V X₀ X₁ : Type}

/-! ## A coarse and a finer model -/

/-- the states of two models: `false` is the coarser one, `true` the finer one.

* `X₀`, `X₁`: the states of the coarser and of the finer model

The result is the type of the states of each. -/
abbrev TwoSt (X₀ X₁ : Type) : Bool → Type
  | false => X₀
  | true => X₁

section TwoModels

variable [Semiring K] [AddCommMonoid V] [Module K V]

omit [AddCommMonoid V] [Module K V] in
/-- **A coarse and a finer model**: every exit of the finer one is handed over to the coarser.

* `K`, `V`, `X₀`, `X₁`: the scalars, the values and the states of the two models (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M₀`, `M₁`: what the quantity reads from the coarser and from the finer model
* `down`: the places of the coarser model at which the finer one takes over, with its entry law
* `out`: the law of the coarse state after each exit of the finer model; for a map `φ` the point
  mass at `φ(e)`

The result is a family of two models. -/
noncomputable def twoModels (M₀ : PartModel K V X₀) (M₁ : PartModel K V X₁)
    (down : X₀ → Option (Meas K X₁)) (out : X₁ → Meas K X₀) :
    ModelFamily K V Bool (TwoSt X₀ X₁) where
  model i := match i with
    | false => M₀
    | true => M₁
  link i j := match i, j with
    | false, true => ⟨fun x y => ∃ ε, down x = some ε ∧ y ∈ ε.support, down⟩
    | true, false => ⟨fun y x => M₁.exit y = true ∧ x ∈ (out y).support,
        fun y => if M₁.exit y then some (out y) else none⟩
    | false, false => ⟨fun _ _ => False, fun _ => none⟩
    | true, true => ⟨fun _ _ => False, fun _ => none⟩

omit [AddCommMonoid V] [Module K V] in
/-- the rule for a coarse and a finer model: the finer one is used wherever it can be, and left at
its exits.

* `K`, `V`, `X₀`, `X₁`, `[Semiring K]`, `M₁`, `down`: as in `twoModels`

The result is a rule in the sense of `PassRule`. -/
def twoRule (M₁ : PartModel K V X₁) (down : X₀ → Option (Meas K X₁)) :
    PassRule Bool (TwoSt X₀ X₁) := fun p => match p with
  | ⟨false, x⟩ => (down x).map fun _ => true
  | ⟨true, y⟩ => if M₁.exit y then some false else none

/-- **A value of a coarse and a finer model**, written out: the finer model has the boundary values
that the coarser one gives after its exits.

* `K`, `V`, `X₀`, `X₁`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `twoModels`
* `M₀`, `M₁`, `down`, `out`: as in `twoModels`
* `b`: the inputs, read at the exits of the coarser model that are not handed over
* `v`: the candidate value of each place

The result is the equivalence. -/
theorem twoModels_isValue_iff (M₀ : PartModel K V X₀) (M₁ : PartModel K V X₁)
    (down : X₀ → Option (Meas K X₁)) (out : X₁ → Meas K X₀)
    (b v : Place Bool (TwoSt X₀ X₁) → V) :
    (twoModels M₀ M₁ down out).IsValue (twoRule M₁ down) b v ↔
      (∀ (x : X₀) (ε : Meas K X₁), down x = some ε →
        v ⟨false, x⟩ = Meas.expect ε fun y => v ⟨true, y⟩) ∧
      (∀ x : X₀, down x = none → M₀.exit x = true → v ⟨false, x⟩ = b ⟨false, x⟩) ∧
      (∀ x : X₀, down x = none → M₀.exit x = false →
        v ⟨false, x⟩ = M₀.pay x + Meas.expect (M₀.kern x) fun x' => v ⟨false, x'⟩) ∧
      M₁.IsValue (fun e => Meas.expect (out e) fun x => v ⟨false, x⟩) fun y => v ⟨true, y⟩ := by
  have h0 : ∀ x ε, down x = some ε → (twoModels M₀ M₁ down out).handAt (twoRule M₁ down)
      ⟨false, x⟩ = some (Meas.map (Sigma.mk true) ε) := fun x ε h =>
    (twoModels M₀ M₁ down out).handAt_eq (j := true) (by simp [twoRule, h]) h
  have h0' : ∀ x, down x = none → (twoModels M₀ M₁ down out).handAt (twoRule M₁ down)
      ⟨false, x⟩ = none := fun x h =>
    (twoModels M₀ M₁ down out).handAt_none (by simp [twoRule, h])
  have h1 : ∀ y, M₁.exit y = true → (twoModels M₀ M₁ down out).handAt (twoRule M₁ down)
      ⟨true, y⟩ = some (Meas.map (Sigma.mk false) (out y)) := fun y h =>
    (twoModels M₀ M₁ down out).handAt_eq (j := false) (by simp [twoRule, h])
      (by simp [twoModels, h])
  have h1' : ∀ y, M₁.exit y = false → (twoModels M₀ M₁ down out).handAt (twoRule M₁ down)
      ⟨true, y⟩ = none := fun y h =>
    (twoModels M₀ M₁ down out).handAt_none (by simp [twoRule, h])
  constructor
  · intro hv
    refine ⟨fun x ε h => ?_, fun x h hx => hv.stop ⟨false, x⟩ (h0' x h) hx,
      fun x h hx => hv.move ⟨false, x⟩ (h0' x h) hx, fun y hy => ?_,
      fun y hy => hv.move ⟨true, y⟩ (h1' y hy) hy⟩
    · rw [hv.hand ⟨false, x⟩ _ (h0 x ε h), Meas.expect_map]
    · rw [hv.hand ⟨true, y⟩ _ (h1 y hy), Meas.expect_map]
  · rintro ⟨a1, a2, a3, a4⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_ | _, x⟩ ε hε
      · cases h : down x with
        | none => rw [h0' x h] at hε; cases hε
        | some ε' =>
          rw [h0 x ε' h] at hε
          obtain rfl := Option.some.inj hε
          rw [Meas.expect_map]
          exact a1 x ε' h
      · cases h : M₁.exit x with
        | false => rw [h1' x h] at hε; cases hε
        | true =>
          rw [h1 x h] at hε
          obtain rfl := Option.some.inj hε
          rw [Meas.expect_map]
          exact a4.stop x h
    · rintro ⟨_ | _, x⟩ hn hx
      · cases h : down x with
        | none => exact a2 x h hx
        | some ε' => rw [h0 x ε' h] at hn; cases hn
      · exact absurd ((h1 x hx).symm.trans hn) (by simp)
    · rintro ⟨_ | _, x⟩ hn hx
      · cases h : down x with
        | none => exact a3 x h hx
        | some ε' => rw [h0 x ε' h] at hn; cases hn
      · exact a4.move x hx

/-- **The value on two levels** (Section 3 of the note): the coarse model is evaluated as it stands,
and the finer one by the same formula, with the coarse values after its exits as boundary values.

* `K`, `V`, `X₀`, `X₁`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `M₀`, `M₁`: as in
  `twoModels`
* `φ`: the map from the exits of the finer model to the states of the coarser one
* `b`, `v`: the inputs of the coarse model, and the candidate value of each place

The result is the equivalence. -/
theorem twoLevels_isValue_iff (M₀ : PartModel K V X₀) (M₁ : PartModel K V X₁) (φ : X₁ → X₀)
    (b v : Place Bool (TwoSt X₀ X₁) → V) :
    (twoModels M₀ M₁ (fun _ => none) fun e => Meas.pure (φ e)).IsValue
        (twoRule M₁ fun _ => none) b v ↔
      M₀.IsValue (fun x => b ⟨false, x⟩) (fun x => v ⟨false, x⟩) ∧
        M₁.IsValue (fun e => v ⟨false, φ e⟩) fun y => v ⟨true, y⟩ := by
  rw [twoModels_isValue_iff]
  simp only [Meas.expect_pure]
  exact ⟨fun h => ⟨⟨fun x => h.2.1 x trivial, fun x => h.2.2.1 x trivial⟩, h.2.2.2⟩,
    fun h => ⟨fun _ _ hx => (by cases hx), fun x _ => h.1.1 x, fun x _ => h.1.2 x, h.2⟩⟩

end TwoModels

/-! ## The count on two levels -/

section Count

variable [Field K] {D H A Ar : Type}

/-- **The count of trajectory goals on two levels** (Section 3.3 of the note): `V₀` is the count of
the coarse model, `V(e) = V₀(φ(e))` at the exits of the finer model, and
`V(y) = 1 + ∑_{y′} K₁(y, y′) V(y′)` at its interior states.

* `K`, `[Field K]`: the scalars, a field
* `X₀`, `X₁`: the states of the coarser and of the finer model
* `D`, `H`, `A`, `Ar`: as in `WayModel` (implicit)
* `N₀`, `N₁`, `φ`: the two models, and the coarse state after each exit of the finer one
* `term`, `p₀`, `disc`, `h`: as in `WayModel.countPart`, the same for both models
* `b`, `v`: the continuation counts of the coarse model, and the candidate

The result is the equivalence. -/
theorem twoLevels_count_iff (N₀ : WayModel K D H A Ar X₀) (N₁ : WayModel K D H A Ar X₁)
    (φ : X₁ → X₀) (term : K → K → K) (p₀ : K) (disc : D → K) (h : H)
    (b v : Place Bool (TwoSt X₀ X₁) → K) :
    (twoModels (N₀.countPart term p₀ disc h) (N₁.countPart term p₀ disc h) (fun _ => none)
        fun e => Meas.pure (φ e)).IsValue
          (twoRule (N₁.countPart term p₀ disc h) fun _ => none) b v ↔
      (N₀.countPart term p₀ disc h).IsValue (fun x => b ⟨false, x⟩) (fun x => v ⟨false, x⟩) ∧
      (∀ e, N₁.terminal e = true → v ⟨true, e⟩ = v ⟨false, φ e⟩) ∧
      ∀ y, N₁.terminal y = false → v ⟨true, y⟩ =
        1 + ∑ w ∈ N₁.ways h y, N₁.wayTerm term p₀ disc h y w * v ⟨true, w.2⟩ := by
  rw [twoLevels_isValue_iff, N₁.countPart_isValue_iff]

end Count

/-! ## An example -/

namespace Inside

/-- a reading with one line of moves of weight 1, each of which pays 1: from `n + 1` to `n`, with
the exit 0. With payments 1 this is a count in which every term is 1.

The result is a reading on the numbers. -/
noncomputable def line : PartModel ℚ ℚ ℕ where
  exit n := n == 0
  pay _ := 1
  kern n := Meas.pure (n - 1)

/-- **The two-level count differs from the coarse one**: the coarse model has one step to its exit,
with the continuation count 1; the finer model has two steps, that is one more target inside. All
terms are 1.

* `b`, `hb`: the inputs, 1 at the exit of the coarse model
* `v`, `hv`: a value on two levels; every exit of the finer model leads to the coarse exit

The result is that the count at the coarse start is 2, and at the start of the finer model 3. -/
theorem values {b v : Place Bool (TwoSt ℕ ℕ) → ℚ} (hb : b ⟨false, 0⟩ = 1)
    (hv : (twoModels line line (fun _ => none) fun _ => Meas.pure 0).IsValue
      (twoRule line fun _ => none) b v) : v ⟨false, 1⟩ = 2 ∧ v ⟨true, 2⟩ = 3 := by
  obtain ⟨h0, h1⟩ := (twoLevels_isValue_iff line line (fun _ => 0) b v).1 hv
  have e0 : v ⟨false, 0⟩ = 1 := (h0.stop 0 rfl).trans hb
  have e1 : v ⟨false, 1⟩ = 1 + Meas.expect (Meas.pure 0) fun x => v ⟨false, x⟩ := h0.move 1 rfl
  have f0 : v ⟨true, 0⟩ = v ⟨false, 0⟩ := h1.stop 0 rfl
  have f1 : v ⟨true, 1⟩ = 1 + Meas.expect (Meas.pure 0) fun x => v ⟨true, x⟩ := h1.move 1 rfl
  have f2 : v ⟨true, 2⟩ = 1 + Meas.expect (Meas.pure 1) fun x => v ⟨true, x⟩ := h1.move 2 rfl
  rw [Meas.expect_pure] at e1 f1 f2
  constructor
  · rw [e1, e0]; norm_num
  · rw [f2, f1, f0, e0]; norm_num

end Inside

end SafeAgents

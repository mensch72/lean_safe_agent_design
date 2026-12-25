import Trial.Levels.FamilyExamples
import Trial.Levels.FamilyStep

/-!
# Trial: a fine model beneath one coarse step (plan task 6.1)

`notes/model-families.md`, Section 6: at some steps of a coarse model (this state, this action) a
finer model `M₁` says what happens. It starts from an entry law `ε` and stops at its exits; `φ`
sends each exit to the coarse state at which the coarse description takes over again.

* **The summary of the finer model** for a linear quantity is a pair: `c*`, what the quantity
  collects inside (`PartModel.inside`, averaged over `ε`), and `K*`, the weighted law of the coarse
  state after the exit (`PartModel.exitLaw`, averaged over `ε` and mapped by `φ`). A value of `M₁`
  is affine in its boundary values, with this pair (`PartModel.isValue_iff_affine`).
* **The two routes of the note agree** (`routes_agree`): (A) the coarse model with `c*` and `K*` in
  place of the payment and the moves of the step, and (B) the two models joined, with hand-overs at
  the step and at the exits, have the same values on the coarse model. The note had checked this on
  random pairs. Any number of steps may have a finer description, and no other step changes.
* **The consistent case** (`routes_consistent`): if the pair is the payment and the weighted moves
  that the coarse model itself has at each such step, the finer model changes no coarse value.
* **The factor form**, with the weight `K*(x′)/P₀(x′)` on the landing law `P₀` of the coarse model,
  gives the same number exactly if what `K*` charges outside the support of `P₀` adds up to 0
  (`factor_eq_iff`). The examples of the note: it loses half (`Factor.loses_half`), its weight can
  exceed 1 (`Factor.weights`), and `c*` must not be multiplied by it (`Factor.inside_multiplied`).
-/

namespace SafeAgents

/-! ## The summary of the finer model -/

section Summary

variable {K V Y : Type} [Semiring K] [AddCommMonoid V] [Module K V]

omit [AddCommMonoid V] [Module K V] in
/-- the weighted moves of a model by itself, with none from an exit.

* `K`, `V`, `Y`, `[Semiring K]`: as in `PartModel` (implicit)
* `M`: the model

The result is a kernel on its states. -/
noncomputable def PartModel.ownKern (M : PartModel K V Y) : Kern K Y Y :=
  fun y => if M.exit y then 0 else M.kern y

/-- **What a quantity collects inside a model**: its value with the boundary values 0.

* `K`, `V`, `Y`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `PartModel.IsValue`
* `M`: the model
* `rank`: a rank that its moves lower

The result is a function on its states, `C` in the note. -/
noncomputable def PartModel.inside (M : PartModel K V Y) (rank : Y → ℕ) : Y → V :=
  linSolve rank (fun y => if M.exit y then 0 else M.pay y) M.ownKern

omit [AddCommMonoid V] [Module K V] in
/-- **The weighted law of the exit**: from each state, the discounted weight with which play leaves
the model at each exit. It is a solution of the same system, with measures as values.

* `K`, `V`, `Y`, `[Semiring K]`, `M`, `rank`: as in `PartModel.inside`

The result is a kernel from the states to the exits, `Q` in the note. -/
noncomputable def PartModel.exitLaw (M : PartModel K V Y) (rank : Y → ℕ) : Kern K Y Y :=
  linSolve rank (fun y => if M.exit y then Meas.pure y else 0) M.ownKern

/-- **A value of a model is affine in its boundary values**: what is collected inside, plus the mean
of the boundary values under the weighted law of the exit.

* `K`, `V`, `Y`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `M`, `rank`: as in
  `PartModel.inside`
* `hr`: the moves of the model lower the rank
* `w`, `v`: the boundary values and the candidate

The result is the equivalence. -/
theorem PartModel.isValue_iff_affine {M : PartModel K V Y} {rank : Y → ℕ}
    (hr : RankDecreasing rank M.ownKern) (w v : Y → V) :
    M.IsValue w v ↔ ∀ y, v y = M.inside rank y + Meas.expect (M.exitLaw rank y) w := by
  let c : Y → V := fun y => if M.exit y then w y else M.pay y
  have h1 : ∀ u : Y → V, M.IsValue w u ↔ ∀ y, u y = c y + Meas.expect (M.ownKern y) u := by
    intro u
    constructor
    · intro h y
      cases hy : M.exit y with
      | true => simpa [c, PartModel.ownKern, hy] using h.stop y hy
      | false => simpa [c, PartModel.ownKern, hy] using h.move y hy
    · exact fun h => ⟨fun y hy => by simpa [c, PartModel.ownKern, hy] using h y,
        fun y hy => by simpa [c, PartModel.ownKern, hy] using h y⟩
  have h2 : ∀ y, M.inside rank y + Meas.expect (M.exitLaw rank y) w = c y +
      Meas.expect (M.ownKern y) fun y => M.inside rank y + Meas.expect (M.exitLaw rank y) w := by
    intro y
    have e1 : M.inside rank y = (if M.exit y then 0 else M.pay y) +
        Meas.expect (M.ownKern y) (M.inside rank) := linSolve_eq hr _ y
    have e2 : M.exitLaw rank y = (if M.exit y then Meas.pure y else 0) +
        Meas.bind (M.ownKern y) (M.exitLaw rank) := linSolve_eq hr _ y
    rw [Meas.expect_add_fun, ← Meas.expect_bind, e2, Meas.expect_add, e1]
    cases hy : M.exit y with
    | true => simp [c, PartModel.ownKern, hy, Meas.bind]
    | false =>
      simp only [c, hy, Bool.false_eq_true, ite_false, Meas.expect_zero, zero_add]
      rw [add_assoc]
  rw [h1]
  constructor
  · intro h
    have e := (linSolve_unique hr c v h).trans (linSolve_unique hr c _ h2).symm
    exact fun y => congrFun e y
  · intro h y
    rw [show v = _ from funext h]
    exact h2 y

end Summary

/-! ## The two routes -/

section Routes

variable {K V X Y A : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- **The payment of a step in route A**: `c*` where a finer model describes the step, else the
payment of the coarse model.

* `K`, `V`, `X`, `Y`, `A`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in
  `routes_agree`
* `rank`, `M₁`: the finer model with a rank
* `down`: the steps that it describes, with its entry law
* `pay`: the payment of each step in the coarse model
* `x`, `a`: the state and the action

The result is a value. -/
noncomputable def replacePay (rank : Y → ℕ) (M₁ : PartModel K V Y)
    (down : X → A → Option (Meas K Y)) (pay : X → A → V) (x : X) (a : A) : V :=
  (down x a).elim (pay x a) fun ε => Meas.expect ε (M₁.inside rank)

omit [AddCommMonoid V] [Module K V] in
/-- **The moves of a step in route A**: `K*` where a finer model describes the step, else the moves
of the coarse model.

* `K`, `V`, `X`, `Y`, `A`, `[Semiring K]`, `rank`, `M₁`, `down`: as in `replacePay`
* `φ`: the coarse state after each exit
* `kern`: the weighted moves of each step in the coarse model
* `x`, `a`: the state and the action

The result is a finite measure on the coarse states; it can charge states that the coarse step does
not. -/
noncomputable def replaceKern (rank : Y → ℕ) (M₁ : PartModel K V Y)
    (down : X → A → Option (Meas K Y)) (φ : Y → X) (kern : X → A → Meas K X) (x : X) (a : A) :
    Meas K X :=
  (down x a).elim (kern x a) fun ε => Meas.map φ (Meas.bind ε (M₁.exitLaw rank))

omit [AddCommMonoid V] [Module K V] in
/-- the places of the coarse model at which the finer one takes over: steps, never states.

* `K`, `X`, `Y`, `A`, `[Semiring K]`, `down`: as in `replacePay`

The result is a partial function on the states and steps. -/
def stepDown (down : X → A → Option (Meas K Y)) : X ⊕ X × A → Option (Meas K Y) :=
  Sum.elim (fun _ => none) fun p => down p.1 p.2

/-- **The two routes agree**: on the coarse model the joined system (route B) has the same values as
the coarse model with the summary of the finer one in place of the step (route A); and inside the
finer model the value is the affine function of the coarse values after its exits.

* `K`, `V`, `X`, `Y`, `A`: the scalars, the values, the coarse states, the fine states and the
  coarse actions (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the values form a module over the scalars
* `rank`, `M₁`, `hr`: the finer model, with a rank that its moves lower
* `ex`, `π`, `pay`, `kern`: the coarse model by states and steps, as in `stepPart`
* `down`, `φ`: the steps that the finer model describes, with its entry laws, and the coarse state
  after each of its exits
* `b`, `v`: the inputs at the coarse exits and the candidate value of each place

The result is the equivalence. -/
theorem routes_agree {rank : Y → ℕ} {M₁ : PartModel K V Y} (hr : RankDecreasing rank M₁.ownKern)
    (ex : X → Bool) (π : X → Meas K A) (pay : X → A → V) (kern : X → A → Meas K X)
    (down : X → A → Option (Meas K Y)) (φ : Y → X) (b v : Place Bool (TwoSt (X ⊕ X × A) Y) → V) :
    (twoModels (stepPart ex π pay kern) M₁ (stepDown down)
        fun e => Meas.pure (Sum.inl (φ e))).IsValue (twoRule M₁ (stepDown down)) b v ↔
      (stepPart ex π (replacePay rank M₁ down pay) (replaceKern rank M₁ down φ kern)).IsValue
          (fun p => b ⟨false, p⟩) (fun p => v ⟨false, p⟩) ∧
        ∀ y, v ⟨true, y⟩ = M₁.inside rank y +
          Meas.expect (M₁.exitLaw rank y) fun e => v ⟨false, Sum.inl (φ e)⟩ := by
  rw [twoModels_isValue_iff]
  simp only [Meas.expect_pure]
  rw [PartModel.isValue_iff_affine hr]
  have key : (∀ y, v ⟨true, y⟩ = M₁.inside rank y +
      Meas.expect (M₁.exitLaw rank y) fun e => v ⟨false, Sum.inl (φ e)⟩) →
      ∀ x a ε, down x a = some ε → Meas.expect ε (fun y => v ⟨true, y⟩) =
        replacePay rank M₁ down pay x a + Meas.expect
          (Meas.map Sum.inl (replaceKern rank M₁ down φ kern x a)) fun p => v ⟨false, p⟩ := by
    intro h x a ε hε
    rw [replacePay, replaceKern, hε, Option.elim_some, Option.elim_some, Meas.expect_map,
      Meas.expect_map, Meas.expect_bind, ← Meas.expect_add_fun]
    exact Meas.expect_congr fun y _ => h y
  constructor
  · rintro ⟨a1, a2, a3, a4⟩
    refine ⟨⟨?_, ?_⟩, a4⟩
    · rintro (x | ⟨x, a⟩) hx
      · exact a2 (Sum.inl x) rfl hx
      · exact absurd hx Bool.false_ne_true
    · rintro (x | ⟨x, a⟩) hx
      · exact a3 (Sum.inl x) rfl hx
      · cases hd : down x a with
        | some ε => exact (a1 (Sum.inr (x, a)) ε hd).trans (key a4 x a ε hd)
        | none =>
          refine (a3 (Sum.inr (x, a)) hd rfl).trans ?_
          simp [stepPart, replacePay, replaceKern, hd]
  · rintro ⟨h, a4⟩
    refine ⟨?_, ?_, ?_, a4⟩
    · rintro (x | ⟨x, a⟩) ε hε
      · cases hε
      · exact (h.move (Sum.inr (x, a)) rfl).trans (key a4 x a ε hε).symm
    · rintro (x | ⟨x, a⟩) hd hx
      · exact h.stop (Sum.inl x) hx
      · exact absurd hx Bool.false_ne_true
    · rintro (x | ⟨x, a⟩) hd hx
      · exact h.move (Sum.inl x) hx
      · refine (h.move (Sum.inr (x, a)) rfl).trans ?_
        have hd' : down x a = none := hd
        simp [stepPart, replacePay, replaceKern, hd']

/-- **The consistent case**: where the summary of the finer model is what the coarse model itself
says at the step, the finer model changes no value of the coarse one.

* `K`, `V`, `X`, `Y`, `A`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `rank`, `M₁`, `hr`,
  `ex`, `π`, `pay`, `kern`, `down`, `φ`, `b`, `v`: as in `routes_agree`
* `hp`, `hk`: at each step with a finer description, the payment is `c*` and the weighted moves are
  `K*`

The result is the equivalence, with the coarse model as it stands. -/
theorem routes_consistent {rank : Y → ℕ} {M₁ : PartModel K V Y}
    (hr : RankDecreasing rank M₁.ownKern) (ex : X → Bool) (π : X → Meas K A) {pay : X → A → V}
    {kern : X → A → Meas K X} {down : X → A → Option (Meas K Y)} {φ : Y → X}
    (hp : ∀ x a ε, down x a = some ε → pay x a = Meas.expect ε (M₁.inside rank))
    (hk : ∀ x a ε, down x a = some ε → kern x a = Meas.map φ (Meas.bind ε (M₁.exitLaw rank)))
    (b v : Place Bool (TwoSt (X ⊕ X × A) Y) → V) :
    (twoModels (stepPart ex π pay kern) M₁ (stepDown down)
        fun e => Meas.pure (Sum.inl (φ e))).IsValue (twoRule M₁ (stepDown down)) b v ↔
      (stepPart ex π pay kern).IsValue (fun p => b ⟨false, p⟩) (fun p => v ⟨false, p⟩) ∧
        ∀ y, v ⟨true, y⟩ = M₁.inside rank y +
          Meas.expect (M₁.exitLaw rank y) fun e => v ⟨false, Sum.inl (φ e)⟩ := by
  have e1 : replacePay rank M₁ down pay = pay := by
    funext x a
    cases h : down x a with
    | none => simp [replacePay, h]
    | some ε => simp [replacePay, h, hp x a ε h]
  have e2 : replaceKern rank M₁ down φ kern = kern := by
    funext x a
    cases h : down x a with
    | none => simp [replaceKern, h]
    | some ε => simp [replaceKern, h, hk x a ε h]
  rw [routes_agree hr, e1, e2]

end Routes

/-! ## The factor form -/

open Classical in
/-- **When the factor form gives the number of the replacement**: exactly if what the summary
charges outside the support of the coarse landing law adds up to 0.

* `K`, `[Field K]`, `X`: the scalars, a field, and the coarse states (implicit)
* `P`: the landing law of the coarse step
* `Q`: the weighted law of the coarse state after the exit, `K*`
* `u`: what the quantity reads on arrival

The result is the equivalence. -/
theorem factor_eq_iff {K X : Type} [Field K] (P Q : Meas K X) (u : X → K) :
    (Meas.expect P fun x => Q x / P x * u x) = Meas.expect Q u ↔
      ∑ x ∈ Q.support \ P.support, Q x * u x = 0 := by
  have h1 : (Meas.expect P fun x => Q x / P x * u x) = ∑ x ∈ P.support ∩ Q.support, Q x * u x := by
    rw [Meas.expect, Finsupp.sum, ← Finset.sum_subset Finset.inter_subset_left fun x hx hx' => ?_]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : P x ≠ 0 := Finsupp.mem_support_iff.1 (Finset.mem_inter.1 hx).1
      rw [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hx']
    · have : Q x = 0 := by
        by_contra hne
        exact hx' (Finset.mem_inter.2 ⟨hx, Finsupp.mem_support_iff.2 hne⟩)
      rw [this, zero_div, zero_mul, smul_zero]
  have h2 : Meas.expect Q u = (∑ x ∈ P.support ∩ Q.support, Q x * u x) +
      ∑ x ∈ Q.support \ P.support, Q x * u x := by
    rw [Finset.inter_comm, Finset.sum_inter_add_sum_sdiff]
    rfl
  rw [h1, h2, left_eq_add]

namespace Factor

/-- a law on two coarse states `p` (`false`) and `q` (`true`).

* `u`, `w`: the weights of `p` and `q`

The result is a finite measure. -/
noncomputable def two (u w : ℚ) : Meas ℚ Bool := Finsupp.single false u + Finsupp.single true w

/-- the expectation under a law on two states.

* `u`, `w`: the weights of `p` and `q`
* `f`: the integrand

The result is `u f(p) + w f(q)`. -/
theorem expect_two (u w : ℚ) (f : Bool → ℚ) :
    Meas.expect (two u w) f = u * f false + w * f true := by
  rw [two, Meas.expect_add]
  simp [Meas.expect]

/-- **The factor form loses what the coarse step does not foresee**: the coarse step leads to `p`
for sure, the finer model ends at `p` and at `q` with the weight 1/2 each.

* `u`: what the quantity reads on arrival

The result is `u(p)/2 + u(q)/2` for the replacement and `u(p)/2` for the factor form. -/
theorem loses_half (u : Bool → ℚ) :
    Meas.expect (two (1 / 2) (1 / 2)) u = u false / 2 + u true / 2 ∧
      (Meas.expect (two 1 0) fun x => two (1 / 2) (1 / 2) x / two 1 0 x * u x) = u false / 2 := by
  constructor
  · rw [expect_two]; ring
  · rw [expect_two]
    simp [two]
    ring

/-- **The weight of the factor form is no probability weight**: the coarse step leads to `p` with
1/4 and to `q` with 3/4, the finer model ends at `p` for sure.

The result is that the weights are 4 and 0. -/
theorem weights : two 1 0 false / two (1 / 4) (3 / 4) false = 4 ∧
    two 1 0 true / two (1 / 4) (3 / 4) true = 0 := by
  constructor <;> norm_num [two]

/-- **What is collected inside must not be multiplied by the weight**: the goal is attained inside
the step for sure, so `c* = 1` and `K* = 0`.

* `P`, `u`: the landing law of the coarse step, and what the quantity reads on arrival

The result is that the step has the value 1, and that multiplying `c*` by the weight gives 0. -/
theorem inside_multiplied (P : Meas ℚ Bool) (u : Bool → ℚ) :
    (1 : ℚ) + Meas.expect (0 : Meas ℚ Bool) u = 1 ∧
      (Meas.expect P fun x => (0 : Meas ℚ Bool) x / P x * (1 + u x)) = 0 := by
  constructor <;> simp [Meas.expect]

end Factor

end SafeAgents

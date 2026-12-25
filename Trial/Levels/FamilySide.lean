import Trial.Levels.FamilyPosed

/-!
# Trial: two models side by side (plan task 6.1): when the overlap has one value

Two models of a family may describe one situation by a state each, and neither contains the other.
The joined system gives two numbers there, and the types do not relate them. This file gives
conditions under which they agree, so that the values do not depend on which model is in use nor on
where the hand-overs lie (`notes/model-families.md`, Section 7.4).

* `ModelFamily.Compatible`: an equivalence relation on the places such that related places in use
  have equal constants and equal weights into every class, and a hand-over keeps the mass and stays
  in its class. `ModelFamily.Compatible.value_eq`: in a well-posed family with finitely many places
  related places have equal values. `ModelFamily.Compatible.value_rule`: two rules that are both
  compatible with one relation, and use rows that agree, give the same values, so the hand-overs
  can be moved along the correspondence.
* **The note's condition read literally says nothing at a hand-over.** It compares the rows of all
  related places, and counts a place that is handed over with the constant 0 and the entry law as
  its row (`ModelFamily.CompatibleRows`). In a well-posed family no hand-over then stays in its
  class (`ModelFamily.CompatibleRows.not_within`), so an exit is never related to the state at which
  the other model is entered. `ModelFamily.Compatible` is the repair.
* `ModelFamily.RefinesCommon`: all models refine one common description `Q`, the note's special
  case. `ModelFamily.RefinesCommon.isValue`: the values are then those of `Q`; here no finiteness is
  needed. The analyst's reality can serve as `Q` where the models are finer than it, and a model of
  the family where the others are finer than this one.

None is a law; all are named properties (ruling 15).
-/

namespace SafeAgents

/-! ## Lumping a system of which some states only pass on inside their class -/

/-- the mean of a function that is constant on the charged outcomes, for the mass 1.

* `K`, `V`, `α`: the scalars, the values and the outcomes (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the values form a module over the scalars
* `d`, `h1`: the finite measure, of mass 1
* `f`, `a`, `h`: the function, equal to `a` at every charged outcome

The result is `E_d[f] = a`. -/
theorem Meas.expect_of_const {K V α : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    {d : Meas K α} (h1 : Meas.mass d = 1) {f : α → V} {a : V} (h : ∀ x ∈ d.support, f x = a) :
    Meas.expect d f = a := by
  rw [Meas.expect_congr (g := fun _ => a) h]
  have e : Meas.expect d (fun _ => a) = Meas.mass d • a := by
    simp [Meas.expect, Meas.mass, Finsupp.sum, Finset.sum_smul]
  rw [e, h1, one_smul]

section Lump

variable {X K : Type} [Field K] [Finite X] {k : Kern K X X}

/-- **The lumped kernel of a well-posed system is well posed**, and every class has a state that is
not idle. An *idle* state only passes on, with the mass 1 and inside its class.

* `X`, `K`, `[Field K]`: the states and the scalars (implicit)
* `[Finite X]`: there are finitely many states
* `k`, `h`: the kernel, well posed for values in the scalars
* `S`: the equivalence relation
* `P`: the idle states
* `hP`: from an idle state all the mass 1 stays in its class
* `hk`: related states that are not idle send equal weights into every class

The result is a kernel on the classes that is well posed and is the image of the row of every state
that is not idle, and that each class has such a state. -/
theorem WellPosed.exists_lump (h : WellPosed K k) (S : Setoid X) (P : X → Prop)
    (hP : ∀ x, P x → Meas.mass (k x) = 1 ∧ ∀ y ∈ (k x).support, S y x)
    (hk : ∀ x y, S x y → ¬ P x → ¬ P y →
      Meas.map (Quotient.mk S) (k x) = Meas.map (Quotient.mk S) (k y)) :
    ∃ kQ : Kern K (Quotient S) (Quotient S), WellPosed K kQ ∧
      (∀ x, ¬ P x → kQ (Quotient.mk S x) = Meas.map (Quotient.mk S) (k x)) ∧
      ∀ q, ∃ x, Quotient.mk S x = q ∧ ¬ P x := by
  classical
  let kQ : Kern K (Quotient S) (Quotient S) := fun q =>
    if hq : ∃ x, Quotient.mk S x = q ∧ ¬ P x then Meas.map (Quotient.mk S) (k hq.choose)
    else Meas.pure q
  have hkQ : ∀ x, ¬ P x → kQ (Quotient.mk S x) = Meas.map (Quotient.mk S) (k x) := fun x hx => by
    have hq : ∃ y, Quotient.mk S y = Quotient.mk S x ∧ ¬ P y := ⟨x, rfl, hx⟩
    have e : kQ (Quotient.mk S x) = Meas.map (Quotient.mk S) (k hq.choose) := dite_eq_left hq
    rw [e]
    exact hk _ _ (Quotient.exact hq.choose_spec.1) hq.choose_spec.2 hx
  have hwQ : WellPosed K kQ := wellPosed_iff_zero.2 fun w hw => by
    have h0 : (fun x => w (Quotient.mk S x)) = 0 := wellPosed_iff_zero.1 h _ fun x => by
      by_cases hx : P x
      · exact (Meas.expect_of_const (hP x hx).1 fun y hy =>
          congrArg w (Quotient.sound ((hP x hx).2 y hy))).symm
      · rw [hw, hkQ x hx, Meas.expect_map]
    funext q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact congrFun h0 x
  refine ⟨kQ, hwQ, hkQ, fun q => ?_⟩
  by_contra hq
  obtain ⟨w, hw, -⟩ := hwQ fun _ => 1
  have e : kQ q = Meas.pure q := dite_eq_right hq
  have := hw q
  rw [e, Meas.expect_pure] at this
  exact one_ne_zero (add_right_cancel (this.symm.trans (zero_add _).symm))

/-- **States that a well-posed system does not tell apart have equal values**: an equivalence
relation such that related states that are not idle have equal constants and equal weights into
every class, while the idle ones only pass on inside their class.

* `X`, `K`, `[Field K]`, `[Finite X]`, `k`, `h`, `S`, `P`, `hP`, `hk`: as in `WellPosed.exists_lump`
* `c`, `v`, `hv`: the constant and the solution of the system
* `h0`: an idle state has the constant 0
* `hc`: related states that are not idle have equal constants

The result is that the solution is a function of the class. -/
theorem WellPosed.eq_of_lump (h : WellPosed K k) {c v : X → K}
    (hv : ∀ x, v x = c x + Meas.expect (k x) v) (S : Setoid X) (P : X → Prop)
    (h0 : ∀ x, P x → c x = 0)
    (hP : ∀ x, P x → Meas.mass (k x) = 1 ∧ ∀ y ∈ (k x).support, S y x)
    (hc : ∀ x y, S x y → ¬ P x → ¬ P y → c x = c y)
    (hk : ∀ x y, S x y → ¬ P x → ¬ P y →
      Meas.map (Quotient.mk S) (k x) = Meas.map (Quotient.mk S) (k y)) :
    ∃ w : Quotient S → K, v = fun x => w (Quotient.mk S x) := by
  obtain ⟨kQ, hwQ, hkQ, hex⟩ := h.exists_lump S P hP hk
  choose rep hrep hnot using hex
  obtain ⟨w, hw, -⟩ := hwQ fun q => c (rep q)
  refine ⟨w, (h c).unique hv fun x => ?_⟩
  by_cases hx : P x
  · rw [h0 x hx, zero_add]
    exact (Meas.expect_of_const (hP x hx).1 fun y hy =>
      congrArg w (Quotient.sound ((hP x hx).2 y hy))).symm
  · rw [hw, hkQ x hx, Meas.expect_map, hc _ _ (Quotient.exact (hrep _)) (hnot _) hx]

end Lump

namespace ModelFamily

variable {K V ι : Type} {St : ι → Type}

/-- **Compatible with the joined system**: an equivalence relation on the places, in use one that
contains the correspondences of the links, that the values cannot tell apart.

* `K`, `V`, `ι`, `St`: as in `ModelFamily` (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`: the arithmetic of the weights and of the values
* `F`, `r`, `b`: the family, the rule and the inputs
* `S`: the equivalence relation

The result is a proposition, the conjunction of the fields. -/
structure Compatible [Semiring K] [AddCommMonoid V] (F : ModelFamily K V ι St) (r : PassRule ι St)
    (b : Place ι St → V) (S : Setoid (Place ι St)) : Prop where
  /-- related places at which no link is used have equal payments (at exits: equal inputs) -/
  pay : ∀ p q, S p q → F.handAt r p = none → F.handAt r q = none →
    F.joinPay r b p = F.joinPay r b q
  /-- they send equal weights into every class -/
  kern : ∀ p q, S p q → F.handAt r p = none → F.handAt r q = none →
    Meas.map (Quotient.mk S) (F.joinKern r p) = Meas.map (Quotient.mk S) (F.joinKern r q)
  /-- a hand-over changes the description and not the situation: its law has the mass 1 and stays in
  the class -/
  hand : ∀ p ε, F.handAt r p = some ε → Meas.mass ε = 1 ∧ ∀ q ∈ ε.support, S q p

section Field

variable [Field K] [Finite ι] [∀ i, Finite (St i)]

omit [Finite ι] [∀ i, Finite (St i)] in
/-- a place that is handed over is idle for a compatible relation.

* `K`, `[Field K]`, `ι`, `St`: the scalars, which are also the values, and the models (implicit)
* `F`, `r`, `b`, `S`, `h`: a compatible relation
* `p`, `hp`: a place at which a link is used

The result is that its row has the constant 0 and the mass 1 inside the class. -/
theorem Compatible.idle {F : ModelFamily K K ι St} {r : PassRule ι St} {b : Place ι St → K}
    {S : Setoid (Place ι St)} (h : F.Compatible r b S) {p : Place ι St}
    (hp : ¬ F.handAt r p = none) : F.joinPay r b p = 0 ∧
      Meas.mass (F.joinKern r p) = 1 ∧ ∀ q ∈ (F.joinKern r p).support, S q p := by
  obtain ⟨ε, hε⟩ := Option.ne_none_iff_exists'.1 hp
  rw [F.joinPay_hand b hε, F.joinKern_hand hε]
  exact ⟨rfl, h.hand p ε hε⟩

/-- **Compatible places have one value**, in a well-posed family with finitely many places. So the
two numbers of two models at one situation agree.

* `K`, `[Field K]`, `ι`, `St`: the scalars, which are also the values, and the models (implicit)
* `[Finite ι]`, `[∀ i, Finite (St i)]`: finitely many models with finitely many states
* `F`, `r`, `b`, `S`: as in `Compatible` (implicit)
* `h`: `S` is compatible with the joined system
* `hw`: the joined system is well posed
* `p`, `q`, `hpq`: two related places

The result is `F.value r b p = F.value r b q`. -/
theorem Compatible.value_eq {F : ModelFamily K K ι St} {r : PassRule ι St} {b : Place ι St → K}
    {S : Setoid (Place ι St)} (h : F.Compatible r b S) (hw : WellPosed K (F.joinKern r))
    {p q : Place ι St} (hpq : S p q) : F.value r b p = F.value r b q := by
  obtain ⟨w, e⟩ := hw.eq_of_lump ((F.isValue_iff r b _).1 (value_isValue hw b)) S
    (fun p => ¬ F.handAt r p = none) (fun p hp => (h.idle hp).1) (fun p hp => (h.idle hp).2)
    (fun p q e hp hq => h.pay p q e (not_not.1 hp) (not_not.1 hq))
    (fun p q e hp hq => h.kern p q e (not_not.1 hp) (not_not.1 hq))
  rw [e]
  exact congrArg w (Quotient.sound hpq)

/-- **The hand-overs can be moved along the correspondence**: two rules that are compatible with one
relation have the same values, if the rows that they use agree between related places.

* `K`, `[Field K]`, `ι`, `St`, `[Finite ι]`, `[∀ i, Finite (St i)]`: as in `Compatible.value_eq`
* `F`, `S`: the family and the relation (implicit)
* `r`, `b`, `h`, `hw`: the first rule with its inputs; compatible and well posed
* `r'`, `b'`, `h'`, `hw'`: the second one
* `hp`, `hk`: a place in use under the first rule and a related one in use under the second have
  equal payments and send equal weights into every class

The result is `F.value r b = F.value r' b'`. -/
theorem Compatible.value_rule {F : ModelFamily K K ι St} {r r' : PassRule ι St}
    {b b' : Place ι St → K} {S : Setoid (Place ι St)} (h : F.Compatible r b S)
    (hw : WellPosed K (F.joinKern r)) (h' : F.Compatible r' b' S)
    (hw' : WellPosed K (F.joinKern r'))
    (hp : ∀ p q, S p q → F.handAt r p = none → F.handAt r' q = none →
      F.joinPay r b p = F.joinPay r' b' q)
    (hk : ∀ p q, S p q → F.handAt r p = none → F.handAt r' q = none →
      Meas.map (Quotient.mk S) (F.joinKern r p) = Meas.map (Quotient.mk S) (F.joinKern r' q)) :
    F.value r b = F.value r' b' := by
  have hv := (F.isValue_iff r b _).1 (value_isValue hw b)
  obtain ⟨w, e⟩ := hw.eq_of_lump hv S
    (fun p => ¬ F.handAt r p = none) (fun p hp => (h.idle hp).1) (fun p hp => (h.idle hp).2)
    (fun p q e hp hq => h.pay p q e (not_not.1 hp) (not_not.1 hq))
    (fun p q e hp hq => h.kern p q e (not_not.1 hp) (not_not.1 hq))
  obtain ⟨_, -, -, hex⟩ := hw.exists_lump S (fun p => ¬ F.handAt r p = none)
    (fun p hp => (h.idle hp).2) (fun p q e hp hq => h.kern p q e (not_not.1 hp) (not_not.1 hq))
  refine IsValue.eq_value ((F.isValue_iff r' b' _).2 fun q => ?_) hw'
  rw [e] at hv ⊢
  by_cases hq : F.handAt r' q = none
  · obtain ⟨p, hpq, hpn⟩ := hex (Quotient.mk S q)
    have e1 := hv p
    rw [hp p q (Quotient.exact hpq) (not_not.1 hpn) hq] at e1
    have e2 := congrArg (fun d => Meas.expect d w)
      (hk p q (Quotient.exact hpq) (not_not.1 hpn) hq)
    simp only [Meas.expect_map] at e2
    rw [e2] at e1
    exact (congrArg w hpq).symm.trans e1
  · rw [(h'.idle hq).1, zero_add]
    exact (Meas.expect_of_const (h'.idle hq).2.1 fun y hy =>
      congrArg w (Quotient.sound ((h'.idle hq).2.2 y hy))).symm

/-! ## The note's condition, read literally -/

omit [Finite ι] [∀ i, Finite (St i)] in
/-- **The condition of the note read literally**: all related places have equal constants and equal
weights into every class, and a place that is handed over counts with the constant 0 and its entry
law.

* `K`, `[Field K]`, `ι`, `St`: the scalars, which are also the values, and the models (implicit)
* `F`, `r`, `b`, `S`: as in `Compatible`

The result is a proposition. It is satisfied by the equality of places, and excludes every
hand-over inside a class (`CompatibleRows.not_within`). -/
def CompatibleRows (F : ModelFamily K K ι St) (r : PassRule ι St) (b : Place ι St → K)
    (S : Setoid (Place ι St)) : Prop :=
  ∀ p q, S p q → F.joinPay r b p = F.joinPay r b q ∧
    Meas.map (Quotient.mk S) (F.joinKern r p) = Meas.map (Quotient.mk S) (F.joinKern r q)

/-- **Read literally the condition says nothing at a hand-over**: in a well-posed family no
hand-over stays in its class. In particular an exit is not related to the state at which the other
model is entered, although the two describe one situation.

* `K`, `[Field K]`, `ι`, `St`, `[Finite ι]`, `[∀ i, Finite (St i)]`: as in `Compatible.value_eq`
* `F`, `r`, `b`, `S`, `h`: a relation that satisfies the condition
* `hw`: the joined system is well posed
* `p`, `ε`, `hp`, `h1`: a hand-over, with a law of mass 1

The result is that `ε` charges a place that is not related to `p`. -/
theorem CompatibleRows.not_within {F : ModelFamily K K ι St} {r : PassRule ι St}
    {b : Place ι St → K} {S : Setoid (Place ι St)} (h : F.CompatibleRows r b S)
    (hw : WellPosed K (F.joinKern r)) {p : Place ι St} {ε : Meas K (Place ι St)}
    (hp : F.handAt r p = some ε) (h1 : Meas.mass ε = 1) : ¬ ∀ q ∈ ε.support, S q p := by
  intro hin
  obtain ⟨kQ, hwQ, hkQ, -⟩ := hw.exists_lump S (fun _ => False) (fun _ hx => hx.elim)
    fun p q e _ _ => (h p q e).2
  obtain ⟨w, hw', -⟩ := hwQ fun _ => 1
  have e := hw' (Quotient.mk S p)
  rw [hkQ p not_false, Meas.expect_map, F.joinKern_hand hp,
    Meas.expect_of_const h1 fun q hq => congrArg w (Quotient.sound (hin q hq))] at e
  exact one_ne_zero (add_right_cancel (e.symm.trans (zero_add _).symm))

end Field

/-! ## One common description -/

/-- **All models refine one common description** `Q` of the union of their parts: every place
belongs to a class, a model in use sends from its state the weight into every class that `Q` sends
from its class, a hand-over stays in its class, and the inputs are the values of `Q`.

* `K`, `V`, `ι`, `St`: as in `ModelFamily` (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`: the arithmetic of the weights and of the values
* `Q`: the classes of the common description (implicit)
* `F`, `r`, `b`: the family, the rule and the inputs
* `cQ`, `kQ`, `vQ`: the payments, the moves and the values of the common description
* `q`: the class of each place

The result is a proposition, the conjunction of the fields. -/
structure RefinesCommon [Semiring K] [AddCommMonoid V] {Q : Type}
    (F : ModelFamily K V ι St) (r : PassRule ι St) (b : Place ι St → V) (cQ : Q → V)
    (kQ : Kern K Q Q) (vQ : Q → V) (q : Place ι St → Q) : Prop where
  /-- the payment is that of the class -/
  pay : ∀ p, F.handAt r p = none → (F.model p.1).exit p.2 = false →
    (F.model p.1).pay p.2 = cQ (q p)
  /-- the weight sent into every class is that of the class -/
  kern : ∀ p, F.handAt r p = none → (F.model p.1).exit p.2 = false →
    Meas.map (fun x => q ⟨p.1, x⟩) ((F.model p.1).kern p.2) = kQ (q p)
  /-- an entry law has the mass 1 and stays in the class: the hand-over changes the description and
  not the situation -/
  hand : ∀ p ε, F.handAt r p = some ε → Meas.mass ε = 1 ∧ ∀ p' ∈ ε.support, q p' = q p
  /-- the input at an exit at which no link is used is the value of its class -/
  input : ∀ p, F.handAt r p = none → (F.model p.1).exit p.2 = true → b p = vQ (q p)

/-- **The values of the common description solve the joined system**, over every semiring. In a
well-posed family they are thus *the* values (`IsValue.eq_value`), for every rule under which the
models refine this description, and two places of one class have the same value.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Q`: as in
  `RefinesCommon`, and the values form a module over the scalars
* `F`, `r`, `b`, `cQ`, `kQ`, `vQ`, `q`: as in `RefinesCommon` (implicit)
* `h`: all models refine the common description
* `hv`: `vQ` solves the system of the common description

The result is that `p ↦ vQ (q p)` is a value of the family. -/
theorem RefinesCommon.isValue [Semiring K] [AddCommMonoid V] [Module K V] {Q : Type}
    {F : ModelFamily K V ι St} {r : PassRule ι St} {b : Place ι St → V} {cQ : Q → V}
    {kQ : Kern K Q Q} {vQ : Q → V} {q : Place ι St → Q} (h : F.RefinesCommon r b cQ kQ vQ q)
    (hv : ∀ y, vQ y = cQ y + Meas.expect (kQ y) vQ) : F.IsValue r b fun p => vQ (q p) := by
  refine ⟨fun p ε hp => ?_, fun p hp he => (h.input p hp he).symm, fun p hp he => ?_⟩
  · exact (Meas.expect_of_const (h.hand p ε hp).1 fun p' hp' =>
      congrArg vQ ((h.hand p ε hp).2 p' hp')).symm
  · show vQ (q p) = _
    rw [hv, h.pay p hp he, ← h.kern p hp he, Meas.expect_map]

end ModelFamily

end SafeAgents

import Trial.Levels.FamilyConsistent

/-!
# Trial: a family that is consistent in the mean (plan task 6.1)

`FamilyConsistent.lean` asks for the summary of reality at every real state. A coarse state may
stand for real states with different futures, and a finer model may be entered with a spread law.
Then the value of a coarse state can only be a mean. Here every place of the family has a *law of
the real state* (the law of the situation, given that the family is at this place), and the data are
the summary of reality in the mean over it (`notes/model-families.md`, Section 8, the rows with an
entry law `ε`).

* `ModelFamily.ConsistentMean`: payments, moves, hand-overs and inputs in the mean. The moves carry
  the laws along: after one move of the coarse model the real state is distributed as the law of
  the place at which it lands.
* `ModelFamily.ConsistentMean.isValue`, `.value_eq`: the value of every place is the mean of the
  values of reality under its law. Well-posedness is enough; no rank is asked of the family.
* **The landing laws alone are not enough.** The note's row for them asks only that the coarse
  landing law is the image of the fine one, entered by the entry law of the coarse state
  (`ModelFamily.ConsistentLanding`). That the values then agree is false (`not_LandingEnough`): in
  the example a coarse state stands for two real states with the payments 1 and 0, each with the
  weight 1/2, and is always reached at the first. What is missing is that the landings reproduce the
  law of the state on which they land; `ConsistentMean` asks for that, and it gives the image
  (`ModelFamily.ConsistentMean.landing`).
-/

namespace SafeAgents

namespace ModelFamily

variable {K V ι : Type} {St : ι → Type} [Semiring K] [AddCommMonoid V] [Module K V] {Ω : Type}

/-- **A family that is consistent in the mean**, for a law of the real state at every place.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in
  `ModelFamily.Consistent`
* `F`, `r`, `b`, `rank`, `c`, `k`, `read`: as in `ModelFamily.Consistent`
* `law`: for each place the law of the real state, given that the family is there

The result is a proposition, the conjunction of the fields. -/
structure ConsistentMean (F : ModelFamily K V ι St) (r : PassRule ι St) (b : Place ι St → V)
    (rank : Ω → ℕ) (c : Ω → V) (k : Kern K Ω Ω) (read : (i : ι) → Ω → Option (St i))
    (law : Place ι St → Meas K Ω) : Prop where
  /-- the payment of a state in use is the mean of the summary of the payments -/
  pay : ∀ p, F.handAt r p = none → (F.model p.1).exit p.2 = false →
    (F.model p.1).pay p.2 = Meas.expect (law p) (summaryPay rank c k (read p.1))
  /-- **the moves carry the laws along**: the real state after the way to the next one that the
  model describes has the law that belongs to the landing of the coarse move -/
  kern : ∀ p, F.handAt r p = none → (F.model p.1).exit p.2 = false →
    Meas.bind (law p) (elimKernel rank k {s | read p.1 s = none}) =
      Meas.bind ((F.model p.1).kern p.2) fun x => law ⟨p.1, x⟩
  /-- the law of the real state at a hand-over is the mixture of the laws of the entry states -/
  hand : ∀ p ε, F.handAt r p = some ε → law p = Meas.bind ε law
  /-- at an exit at which no link is used the input is the mean of the values of reality -/
  input : ∀ p, F.handAt r p = none → (F.model p.1).exit p.2 = true →
    b p = Meas.expect (law p) (linSolve rank c k)

/-- **The means of the values of reality solve the joined system** of a family that is consistent
in the mean.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in
  `ConsistentMean`
* `F`, `r`, `b`, `rank`, `c`, `k`, `read`, `law`: as in `ConsistentMean` (implicit)
* `h`: the family is consistent in the mean
* `hk`: every real move lowers the rank

The result is that `p ↦ E_{law p}[linSolve rank c k]` is a value of the family. -/
theorem ConsistentMean.isValue {F : ModelFamily K V ι St} {r : PassRule ι St}
    {b : Place ι St → V} {rank : Ω → ℕ} {c : Ω → V} {k : Kern K Ω Ω}
    {read : (i : ι) → Ω → Option (St i)} {law : Place ι St → Meas K Ω}
    (h : F.ConsistentMean r b rank c k read law) (hk : RankDecreasing rank k) :
    F.IsValue r b fun p => Meas.expect (law p) (linSolve rank c k) := by
  refine ⟨fun p ε hp => ?_, fun p hp he => (h.input p hp he).symm, fun p hp he => ?_⟩
  · show Meas.expect (law p) (linSolve rank c k) = _
    rw [h.hand p ε hp, Meas.expect_bind]
  · have e : linSolve rank c k = fun s => summaryPay rank c k (read p.1) s +
        Meas.expect (elimKernel rank k {s | read p.1 s = none} s) (linSolve rank c k) :=
      funext fun s => elimination_step {s | read p.1 s = none} hk c s
    show Meas.expect (law p) (linSolve rank c k) = _
    conv_lhs => rw [e]
    rw [Meas.expect_add_fun, ← h.pay p hp he, ← Meas.expect_bind, h.kern p hp he,
      Meas.expect_bind]

/-- **In a well-posed family that is consistent in the mean** the value of every place is the mean
of the values of reality.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in
  `ConsistentMean`
* `F`, `r`, `b`, `rank`, `c`, `k`, `read`, `law`, `h`, `hk`: as in `ConsistentMean.isValue`
* `hw`: the joined system is well posed
* `p`: the place

The result is `F.value r b p = E_{law p}[linSolve rank c k]`. -/
theorem ConsistentMean.value_eq {F : ModelFamily K V ι St} {r : PassRule ι St}
    {b : Place ι St → V} {rank : Ω → ℕ} {c : Ω → V} {k : Kern K Ω Ω}
    {read : (i : ι) → Ω → Option (St i)} {law : Place ι St → Meas K Ω}
    (h : F.ConsistentMean r b rank c k read law) (hk : RankDecreasing rank k)
    (hw : WellPosed V (F.joinKern r)) (p : Place ι St) :
    F.value r b p = Meas.expect (law p) (linSolve rank c k) :=
  (congrFun ((h.isValue hk).eq_value hw) p).symm

/-- **Consistent landing laws**, the note's row by itself: payments, hand-overs and inputs as in
`ConsistentMean`, and of the moves only that the coarse landing law is the image of the fine one,
started from the law of the coarse state.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in
  `ConsistentMean`
* `F`, `r`, `b`, `rank`, `c`, `k`, `read`, `law`: as in `ConsistentMean`

The result is a proposition, the conjunction of the fields. -/
structure ConsistentLanding (F : ModelFamily K V ι St) (r : PassRule ι St) (b : Place ι St → V)
    (rank : Ω → ℕ) (c : Ω → V) (k : Kern K Ω Ω) (read : (i : ι) → Ω → Option (St i))
    (law : Place ι St → Meas K Ω) : Prop where
  /-- the law of a place charges only real states that its model describes by its state -/
  cell : ∀ p, ∀ s ∈ (law p).support, read p.1 s = some p.2
  /-- the payment of a state in use is the mean of the summary of the payments -/
  pay : ∀ p, F.handAt r p = none → (F.model p.1).exit p.2 = false →
    (F.model p.1).pay p.2 = Meas.expect (law p) (summaryPay rank c k (read p.1))
  /-- the coarse landing law is the image of the fine one, started from the law of the place -/
  kern : ∀ p, F.handAt r p = none → (F.model p.1).exit p.2 = false →
    (F.model p.1).kern p.2 = Meas.bind (law p) (summaryKern rank k (read p.1))
  /-- the law of the real state at a hand-over is the mixture of the laws of the entry states -/
  hand : ∀ p ε, F.handAt r p = some ε → law p = Meas.bind ε law
  /-- at an exit at which no link is used the input is the mean of the values of reality -/
  input : ∀ p, F.handAt r p = none → (F.model p.1).exit p.2 = true →
    b p = Meas.expect (law p) (linSolve rank c k)

/-- **Consistent in the mean gives consistent landing laws**, if the law of every place is a law of
mass 1 on the real states that its model describes by its state.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`, `Ω`: as in
  `ConsistentMean`
* `F`, `r`, `b`, `rank`, `c`, `k`, `read`, `law`, `h`: as in `ConsistentMean.isValue`
* `hc`: the law of a place charges only such states
* `h1`: it has the mass 1

The result is `F.ConsistentLanding …`. -/
theorem ConsistentMean.landing {F : ModelFamily K V ι St} {r : PassRule ι St}
    {b : Place ι St → V} {rank : Ω → ℕ} {c : Ω → V} {k : Kern K Ω Ω}
    {read : (i : ι) → Ω → Option (St i)} {law : Place ι St → Meas K Ω}
    (h : F.ConsistentMean r b rank c k read law)
    (hc : ∀ p, ∀ s ∈ (law p).support, read p.1 s = some p.2) (h1 : ∀ p, Meas.mass (law p) = 1) :
    F.ConsistentLanding r b rank c k read law := by
  refine ⟨hc, h.pay, fun p hp he => ?_, h.hand, h.input⟩
  have e1 : Meas.bind (law p) (summaryKern rank k (read p.1)) = Meas.partImage (read p.1)
      (Meas.bind (law p) (elimKernel rank k {s | read p.1 s = none})) := by
    rw [Meas.partImage, Meas.bind_assoc]
    rfl
  rw [e1, h.kern p hp he, Meas.partImage, Meas.bind_assoc]
  conv_lhs => rw [← Meas.bind_pure ((F.model p.1).kern p.2)]
  refine Meas.expect_congr fun x _ => ?_
  show Meas.pure x = Meas.bind (law ⟨p.1, x⟩) fun s => (read p.1 s).elim 0 Meas.pure
  have e2 : Meas.bind (law ⟨p.1, x⟩) (fun s => (read p.1 s).elim 0 Meas.pure) =
      Meas.expect (law ⟨p.1, x⟩) fun _ => (Meas.pure x : Meas K (St p.1)) :=
    Meas.expect_congr fun s hs => by rw [hc ⟨p.1, x⟩ s hs]; rfl
  rw [e2]
  have e3 : Meas.expect (law ⟨p.1, x⟩) (fun _ => (Meas.pure x : Meas K (St p.1))) =
      Meas.mass (law ⟨p.1, x⟩) • Meas.pure x := by
    simp [Meas.expect, Meas.mass, Finsupp.sum, Finset.sum_smul]
  rw [e3, h1, one_smul]

end ModelFamily

/-! ## The landing laws alone are not enough -/

/-- **The claim**: in a well-posed family whose payments, landing laws, hand-overs and inputs are
consistent, each with the entry law of its state, the value of every place is the mean of the
values of reality. It is **false** (`not_LandingEnough`); the repairs are
`ModelFamily.ConsistentMean.value_eq` and `ModelFamily.Consistent.value_eq`.

The result is a proposition over the rationals. -/
def LandingEnough : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Ω : Type) (F : ModelFamily ℚ ℚ ι St) (r : PassRule ι St)
    (b : Place ι St → ℚ) (rank : Ω → ℕ) (c : Ω → ℚ) (k : Kern ℚ Ω Ω)
    (read : (i : ι) → Ω → Option (St i)) (law : Place ι St → Meas ℚ Ω),
    RankDecreasing rank k → WellPosed ℚ (F.joinKern r) →
    (∀ p, Meas.IsProb (law p)) → F.ConsistentLanding r b rank c k read law →
    ∀ p, F.value r b p = Meas.expect (law p) (linSolve rank c k)

namespace LandingEx

/-- reality in the example: from `none` play goes to `some true` for sure; at `some a` it ends.

The result is the kernel. -/
noncomputable def realKern : Kern ℚ (Option Bool) (Option Bool)
  | none => Meas.pure (some true)
  | some _ => 0

/-- the payments in the example: 1 at the end in `some true`, 0 elsewhere.

The result is the payment at each real state. -/
def realPay : Option Bool → ℚ
  | some true => 1
  | _ => 0

/-- the rank in the example: 1 at the start, 0 at the ends. -/
def realRank : Option Bool → ℕ
  | none => 1
  | some _ => 0

/-- the coarse model: a start `false` and one state `true` for the two ends, at which it pays the
mean 1/2; the start leads there for sure. It has no exit.

The result is the model. -/
noncomputable def coarse : PartModel ℚ ℚ Bool where
  exit _ := false
  pay x := if x then 1 / 2 else 0
  kern x := if x then 0 else Meas.pure true

/-- the law of the real state at each place: the start for sure, and the two ends with 1/2 each. -/
noncomputable def cell : Place Unit (fun _ => Bool) → Meas ℚ (Option Bool) := fun p =>
  if p.2 then Finsupp.single (some true) (1 / 2) + Finsupp.single (some false) (1 / 2)
  else Meas.pure none

/-- real moves lower the rank. -/
theorem realKern_rank : RankDecreasing realRank realKern := by
  rintro (_ | a) y hy
  · have : y = some true := by simpa [realKern, Meas.pure, eq_comm] using hy
    subst this
    decide
  · simp [realKern] at hy

end LandingEx

open LandingEx in
/-- **The landing laws alone are not enough**: the claim `LandingEnough` is false. The coarse start
has the value 1/2, reality has the value 1 there.

The result is the negation of the claim. -/
theorem not_LandingEnough : ¬ LandingEnough := by
  intro hall
  let read : Unit → Option Bool → Option Bool := fun _ s => some s.isSome
  have hread : ∀ i, {s | read i s = none} = (∅ : Set (Option Bool)) := fun i => by
    ext s; simp [read]
  let r : PassRule Unit (fun _ => Bool) := fun _ => none
  have hh : ∀ p, coarse.alone.handAt r p = none := fun p => coarse.alone.handAt_none rfl
  have hsup : ∀ s, elimKernel realRank realKern {s | read () s = none} s = realKern s := fun s => by
    rw [elimKernel_eq _ realKern_rank]
    simp only [Set.mem_ofPred_eq, read, reduceCtorEq, ite_false]
    exact Meas.bind_pure _
  have hpay : ∀ s, summaryPay realRank realPay realKern (read ()) s = realPay s := fun s => by
    have e := elimination_step {s | read () s = none} realKern_rank realPay s
    rw [hsup s, linSolve_eq realKern_rank realPay s] at e
    exact (add_right_cancel e).symm
  have hV1 : ∀ a, linSolve realRank realPay realKern (some a) = realPay (some a) := fun a =>
    linSolve_of_zero _ _ rfl
  have hV0 : linSolve realRank realPay realKern none = 1 := by
    rw [linSolve_eq realKern_rank]
    simp [realKern, realPay, hV1]
  have hrank : RankDecreasing (fun p : Place Unit fun _ => Bool => if p.2 then 0 else 1)
      (coarse.alone.joinKern r) := by
    rintro ⟨⟨⟩, x⟩ q hq
    rw [ModelFamily.joinKern_move _ (hh _) rfl] at hq
    cases x with
    | true => simp [PartModel.alone, coarse, Meas.map] at hq
    | false =>
      obtain ⟨y, hy, rfl⟩ := exists_charged_of_map hq
      have : y = true := by simpa [PartModel.alone, coarse, Meas.pure, eq_comm] using hy
      subst this
      simp
  have hprob : ∀ p, Meas.IsProb (cell p) := by
    rintro ⟨⟨⟩, x⟩
    cases x with
    | false => exact Meas.isProb_pure _
    | true =>
      refine ⟨?_, ?_⟩
      · intro s
        simp only [cell, ite_true, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply]
        exact add_nonneg (by rw [Finsupp.single_apply]; split_ifs <;> norm_num)
          (by rw [Finsupp.single_apply]; split_ifs <;> norm_num)
      · rw [Meas.mass_eq_expect]
        simp only [cell, ite_true]
        rw [Meas.expect_add]
        simp [Meas.expect]
        norm_num
  have hcons : coarse.alone.ConsistentLanding r (fun _ => 0) realRank realPay realKern read
      cell := by
    refine ⟨?_, ?_, ?_, fun p ε hp => by simp [hh p] at hp, fun p _ he => by
      simp [PartModel.alone, coarse] at he⟩
    · rintro ⟨⟨⟩, x⟩ s hs
      cases x with
      | false =>
        have : s = none := by simpa [cell, Meas.pure, eq_comm] using hs
        subst this
        rfl
      | true =>
        cases s with
        | none => simp [cell] at hs
        | some a => rfl
    · rintro ⟨⟨⟩, x⟩ - -
      rw [show summaryPay realRank realPay realKern (read ()) = realPay from funext hpay]
      cases x with
      | false => simp [PartModel.alone, coarse, cell, realPay]
      | true =>
        simp only [PartModel.alone, coarse, cell, ite_true]
        rw [Meas.expect_add]
        simp [Meas.expect, realPay]
    · rintro ⟨⟨⟩, x⟩ - -
      have e : summaryKern realRank realKern (read ()) = fun s =>
          Meas.partImage (read ()) (realKern s) := funext fun s => by rw [summaryKern, hsup s]
      rw [e]
      cases x with
      | false =>
        simp [PartModel.alone, coarse, cell, Meas.pure_bind, realKern, Meas.partImage, read]
      | true =>
        simp only [PartModel.alone, coarse, cell, ite_true]
        rw [Meas.bind_eq_expect, Meas.expect_add]
        simp [Meas.expect, realKern, Meas.partImage, Meas.bind]
  have hval := hall Unit (fun _ => Bool) (Option Bool) coarse.alone r (fun _ => 0) realRank realPay
    realKern read cell realKern_rank (wellPosed_of_rank hrank) hprob hcons
  have hv := (ModelFamily.alone_isValue_iff coarse r _ _).1
    (ModelFamily.value_isValue (wellPosed_of_rank hrank) fun _ => (0 : ℚ))
  have h1 : coarse.alone.value r (fun _ => 0) ⟨(), true⟩ = 1 / 2 := by
    refine (hv.move true rfl).trans ?_
    simp [coarse]
  have h0 : coarse.alone.value r (fun _ => 0) ⟨(), false⟩ =
      coarse.alone.value r (fun _ => 0) ⟨(), true⟩ := by
    refine (hv.move false rfl).trans ?_
    simp [coarse]
  have h2 := hval ⟨(), false⟩
  simp only [cell, Bool.false_eq_true, ite_false, Meas.expect_pure, hV0] at h2
  rw [h2, h1] at h0
  norm_num at h0

end SafeAgents

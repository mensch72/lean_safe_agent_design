import Trial.Levels.FamilyData

/-!
# Trial: A coarse model is consistent with reality, one datum at a time

`notes/model-families.md`, Section 8, says for each datum of a coarse model what *consistent* means.
Here the rows of the believed behaviour, the landing laws and the durations are stated one by one,
for the coarse model and the reality of `FamilyData.lean`, and they give the weighted kernel at
every rate.

* **The rows** (`StepData.ConsistentWith`): (a) *behaviour*: the law of the option is the same;
  (b) *landing*: for each option, the law of the next state is the image of the law of the first
  described real state; (c) *durations*: for each option **and each landing state**, at every rate,
  the waiting time has the weight of the real time until then.
* **They are enough** (`StepData.ConsistentWith.kern_eq`): the weighted kernels then agree at every
  rate, for weights that turn the sequence of two waits into a product. So a coarse model with these
  data is the summary of reality for every quantity whose payments are consistent too
  (`StepData.ConsistentWith.summarises`); payments that are made at described states only are
  (`summaryPay_of_zero`).
* **They are needed**, if the coarse model shall be consistent under every behaviour and with no
  discounting among the rates (`rows_iff`). Under one behaviour alone the errors of two options can
  cancel, for example if two options chosen with 1/2 each have each other's landing law
  `[by hand]`.
* **The durations must be given the landing.** If row (c) is asked of the law of the waiting time of
  an option as a whole, the claim is false (`MarginalEnough`, `not_MarginalEnough`): an option that
  leads to one state after 1 and to another after 2, with 1/2 each, has at the weight 1/2 for one
  unit of time the discounted landing weights 1/4 and 1/8; the landing law times the mean weight of
  the time gives 3/16 and 3/16.
-/

namespace SafeAgents

variable {K D A X Ω V : Type}

/-! ## Images of weighted landing laws -/

/-- the image of a weighted landing law, as one composition.

* `K`, `D`, `X`, `Ω`, `[Semiring K]`: the scalars, the waits, the coarse and the real states
* `read`: the partial map
* `δ`: the weight of a waiting time
* `J`: the joint law of the real landing state and the waiting time

The result is the equation. -/
theorem Meas.partImage_landWeight [Semiring K] (read : Ω → Option X) (δ : D → K)
    (J : Meas K (Ω × D)) : Meas.partImage read (Meas.landWeight δ J) =
      Meas.bind J fun q => δ q.2 • ((read q.1).elim 0 Meas.pure : Meas K X) := by
  rw [Meas.partImage, Meas.landWeight, Meas.bind_assoc]
  exact Meas.expect_congr fun q _ => Meas.bind_single _ _ _

section Order

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- a state that has no weight in the landing law has none in the weighted one.

* `K`, `D`, `X`, `Ω`: as in `Meas.partImage_landWeight`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `J`, `hJ`: the joint law, with weights that are not negative
* `read`, `δ`: the partial map and the weight of a waiting time
* `y`, `h`: a coarse state without weight in the image of the landing law

The result is that it has no weight in the image of the weighted landing law. -/
theorem partImage_landWeight_eq_zero {J : Meas K (Ω × D)} (hJ : Meas.NonNeg J)
    (read : Ω → Option X) (δ : D → K) {y : X}
    (h : Meas.partImage read (Meas.map Prod.fst J) y = 0) :
    Meas.partImage read (Meas.landWeight δ J) y = 0 := by
  have g0 : ∀ q : Ω × D, 0 ≤ ((read q.1).elim 0 Meas.pure : Meas K X) y := fun q => by
    cases read q.1 with
    | none => exact le_rfl
    | some x => exact (Meas.isProb_pure x).1 y
  rw [← Meas.landWeight_one, Meas.partImage_landWeight, Meas.bind_apply, Meas.expect,
    Finsupp.sum] at h
  rw [Meas.partImage_landWeight, Meas.bind_apply, Meas.expect, Finsupp.sum]
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => by
    simpa using mul_nonneg (hJ q) (g0 q)).1 h
  refine Finset.sum_eq_zero fun q hq => ?_
  have h2 : J q * ((read q.1).elim 0 Meas.pure : Meas K X) y = 0 := by simpa using h1 q hq
  rw [Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rw [h3, zero_mul]
  · rw [h3, mul_zero, mul_zero]

/-- **One option**: if the landing law is the image of the real one, and the waiting time to each
landing state of positive probability has the weight of the real one, the weighted landing laws
agree.

* `K`, `D`, `X`, `Ω`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `J`, `hJ`, `read`,
  `δ`: as in `partImage_landWeight_eq_zero`
* `l`, `hl`: the coarse landing law, the image of the real one
* `w`, `hw`: the coarse waiting time to each landing state, with the weight of the real one

The result is the equation of the weighted landing laws. -/
theorem landing_eq {J : Meas K (Ω × D)} (hJ : Meas.NonNeg J) (read : Ω → Option X) (δ : D → K)
    {l : Meas K X} (hl : l = Meas.partImage read (Meas.map Prod.fst J)) {w : X → D}
    (hw : ∀ y ∈ l.support, l y * δ (w y) = Meas.partImage read (Meas.landWeight δ J) y) :
    (Meas.bind l fun y => Finsupp.single y (δ (w y))) =
      Meas.partImage read (Meas.landWeight δ J) := by
  ext y
  rw [Meas.bind_single_apply]
  by_cases hy : y ∈ l.support
  · exact hw y hy
  · have h1 : l y = 0 := Finsupp.notMem_support_iff.1 hy
    rw [h1, zero_mul, partImage_landWeight_eq_zero hJ read δ (hl ▸ h1)]

/-- **The rows of the landing laws and the durations are what consistency under every behaviour
asks**, at one state and for a set of rates with no discounting among them.

* `K`, `D`, `A`, `X`, `Ω`: the scalars, the waits, the options, the coarse and the real states
  (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `J`, `hJ`: for each option the joint law of the real landing state and the waiting time, with
  weights that are not negative
* `read`: the partial map
* `Δ`, `h1`: the weights of a waiting time at the rates, the constant 1 among them
* `land`, `wait`: for each option the coarse landing law, and the waiting time to each landing state

The result is: the weighted landing laws agree for every law of the option and every rate, exactly
if for every option the landing law is the image of the real one, and the waiting time to each
landing state of positive probability has at every rate the weight of the real one. -/
theorem rows_iff {J : A → Meas K (Ω × D)} (hJ : ∀ a, Meas.NonNeg (J a)) (read : Ω → Option X)
    {Δ : Set (D → K)} (h1 : (fun _ => 1) ∈ Δ) (land : A → Meas K X) (wait : A → X → D) :
    (∀ π : Meas K A, ∀ δ ∈ Δ,
      (Meas.bind π fun a => Meas.bind (land a) fun y => Finsupp.single y (δ (wait a y))) =
        Meas.bind π fun a => Meas.partImage read (Meas.landWeight δ (J a))) ↔
      ∀ a, land a = Meas.partImage read (Meas.map Prod.fst (J a)) ∧ ∀ y ∈ (land a).support,
        ∀ δ ∈ Δ, land a y * δ (wait a y) = Meas.partImage read (Meas.landWeight δ (J a)) y := by
  constructor
  · intro h a
    have h2 : ∀ δ ∈ Δ, (Meas.bind (land a) fun y => Finsupp.single y (δ (wait a y))) =
        Meas.partImage read (Meas.landWeight δ (J a)) := fun δ hδ => by
      simpa only [Meas.pure_bind] using h (Meas.pure a) δ hδ
    refine ⟨?_, fun y _ δ hδ => ?_⟩
    · rw [← Meas.landWeight_one, ← h2 _ h1]
      ext y
      rw [Meas.bind_single_apply, mul_one]
    · rw [← h2 δ hδ, Meas.bind_single_apply]
  · exact fun h π δ hδ => Meas.expect_congr fun a _ =>
      landing_eq (hJ a) read δ (h a).1 fun y hy => (h a).2 y hy δ hδ

end Order

/-! ## The rows for a coarse model and reality -/

/-- **The real landing state and the time until then**, under one option: the joint law of the first
real state that the coarse model describes and of the waiting time until it is reached.

* `K`, `D`, `A`, `Ω`, `X`: as in `RealData` and `carryOption` (implicit)
* `[Semiring K]`, `[WaitSummary K D]`: the arithmetic, and the sequence of two waits
* `R`: the data of reality
* `rank`: a rank on the real states
* `read`: the partial map
* `a`, `s`: the option and the real state at which it starts

The result is a law on the pairs of a real state and a waiting time. -/
noncomputable def RealData.arrival [Semiring K] [WaitSummary K D] (R : RealData K D A Ω)
    (rank : Ω → ℕ) (read : Ω → Option X) (a : A) (s : Ω) : Meas K (Ω × D) :=
  elimDur rank (R.run a) {s | read s = none} s

/-- **A coarse model is consistent with reality, one datum at a time**: the rows *believed
behaviour*, *landing laws* and *durations* of Section 8 of `notes/model-families.md`.

* `K`, `D`, `A`, `X`, `Ω`, `[Semiring K]`, `[WaitSummary K D]`: as in `RealData.arrival` (implicit)
* `C`, `R`: the data of the coarse model and of reality
* `rank`, `read`: a rank on the real states and the partial map
* `ex`: the exits of the coarse model, at which nothing is asked
* `Δ`: the weights of a waiting time at the rates of the quantities, `d ↦ E[e^(−ω d)]` for `ω ≥ 0`

The result is a proposition, the conjunction of the fields. -/
structure StepData.ConsistentWith [Semiring K] [WaitSummary K D] (C : StepData K D A X)
    (R : RealData K D A Ω) (rank : Ω → ℕ) (read : Ω → Option X) (ex : X → Bool)
    (Δ : Set (D → K)) : Prop where
  /-- the believed behaviour: the option has the same law -/
  act : ∀ s x, read s = some x → ex x = false → C.act x = R.act s
  /-- the landing laws: for each option the law is the image of the real one -/
  land : ∀ s x, read s = some x → ex x = false → ∀ a ∈ (C.act x).support,
    C.land x a = Meas.partImage read (Meas.map Prod.fst (R.arrival rank read a s))
  /-- the durations: for each option and each landing state, at every rate, the waiting time has the
  weight of the real one (`WaitLaw.SameDiscount` with the mixture over the real ways) -/
  wait : ∀ s x, read s = some x → ex x = false → ∀ a ∈ (C.act x).support,
    ∀ y ∈ (C.land x a).support, ∀ δ ∈ Δ, C.land x a y * δ (C.wait x a y) =
      Meas.partImage read (Meas.landWeight δ (R.arrival rank read a s)) y

section Rows

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitSummary K D]
  {C : StepData K D A X} {R : RealData K D A Ω} {rank : Ω → ℕ} {read : Ω → Option X}
  {ex : X → Bool} {Δ : Set (D → K)}

/-- the joint law of the landing state and the waiting time has no negative weight.

* `K`, `D`, `A`, `X`, `Ω`, `[WaitSummary K D]`: as in `StepData.ConsistentWith`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `R`, `h0`: the data of reality, with weights that are not negative
* `rank`, `read`, `a`, `s`: as in `RealData.arrival`

The result is `Meas.NonNeg (R.arrival rank read a s)`. -/
theorem RealData.arrival_nonNeg (h0 : ∀ a s, Meas.NonNeg (R.run a s)) (a : A) (s : Ω) :
    Meas.NonNeg (R.arrival rank read a s) :=
  rankFix_rel (fun (m : Meas K (Ω × D)) (_ : Unit) => Meas.NonNeg m) rank
    (F' := fun _ _ => ()) (bot' := fun _ => ()) (fun _ => le_rfl) (fun s v _ hv => by
      refine Meas.NonNeg.bind (h0 a s) fun q _ => ?_
      split_ifs
      · exact Finsupp.mapDomain_nonneg (hv q.1)
      · exact (Meas.isProb_pure q).1) s

/-- **Consistent one datum at a time gives the consistent kernel at every rate.**

* `K`, `D`, `A`, `X`, `Ω`, `[WaitSummary K D]`: as in `StepData.ConsistentWith`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `C`, `R`, `rank`, `read`, `ex`, `Δ`, `h`: the two models, whose rows are consistent
* `hR`, `h0`: every real move lowers the rank, and its weights are not negative
* `δ`, `hδ`, `hcat`: the weight at one of the rates, which turns the sequence of two waits into a
  product (`WaitLaw.weightOf_cat`)
* `s`, `x`, `hs`, `hx`: a real state that the coarse model describes by `x`, which is no exit

The result is that the row of the coarse kernel at `x` is the summary of reality at `s`. -/
theorem StepData.ConsistentWith.kern_eq (h : C.ConsistentWith R rank read ex Δ)
    (hR : R.RankLaw rank) (h0 : ∀ a s, Meas.NonNeg (R.run a s)) {δ : D → K} (hδ : δ ∈ Δ)
    (hcat : ∀ a b, δ (WaitSummary.cat (K := K) a b) = δ a * δ b) {s : Ω} {x : X}
    (hs : read s = some x) (hx : ex x = false) :
    C.kern δ x = summaryKern (fun p : Ω × Option A => rank p.1) (R.kern read δ) (readFree read)
      (s, none) := by
  rw [RealData.summaryKern_run read hR δ s, StepData.kern, ← h.act s x hs hx]
  refine Meas.expect_congr fun a ha => ?_
  rw [← elimDur_landWeight δ hcat]
  exact landing_eq (RealData.arrival_nonNeg h0 a s) read δ (h.land s x hs hx a ha)
    fun y hy => h.wait s x hs hx a ha y hy δ hδ

/-- **A coarse model whose data are consistent one by one is the summary of reality**, for every
quantity whose payments are consistent too, at every rate.

* `K`, `D`, `A`, `X`, `Ω`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`,
  `[WaitSummary K D]`, `C`, `R`, `rank`, `read`, `Δ`, `hR`, `h0`, `δ`, `hδ`, `hcat`: as in
  `StepData.ConsistentWith.kern_eq`
* `V`, `[AddCommMonoid V]`, `[Module K V]`: the values form a module over the scalars
* `M`, `hM`: what the quantity reads from the coarse model; its moves are the weighted kernel
* `h`: the rows are consistent, at every state that is no exit of `M`
* `c`, `hp`: the real payments, of which those of `M` are the summary

The result is `M.Summarises …`, the property that `ModelFamily.Consistent` asks of each model. -/
theorem StepData.ConsistentWith.summarises [AddCommMonoid V] [Module K V] {M : PartModel K V X}
    (h : C.ConsistentWith R rank read M.exit Δ) (hR : R.RankLaw rank)
    (h0 : ∀ a s, Meas.NonNeg (R.run a s)) {δ : D → K} (hδ : δ ∈ Δ)
    (hcat : ∀ a b, δ (WaitSummary.cat (K := K) a b) = δ a * δ b)
    (hM : ∀ x, M.exit x = false → M.kern x = C.kern δ x) {c : Ω × Option A → V}
    (hp : ∀ s x, read s = some x → M.exit x = false → M.pay x =
      summaryPay (fun p : Ω × Option A => rank p.1) c (R.kern read δ) (readFree read) (s, none)) :
    M.Summarises (fun p : Ω × Option A => rank p.1) c (R.kern read δ) (readFree read) where
  pay := by
    rintro ⟨s, _ | a⟩ x hs hx
    · exact hp s x hs hx
    · simp [readFree] at hs
  kern := by
    rintro ⟨s, _ | a⟩ x hs hx
    · exact (hM x hx).trans (h.kern_eq hR h0 hδ hcat hs hx)
    · simp [readFree] at hs

end Rows

/-- **Payments that are made at described states only are consistent**: the summary of the payments
is then the payment at the state itself.

* `K`, `V`, `Ω`, `X`: the scalars, the values, the real states and those of the model (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the values form a module over the scalars
* `rank`, `k`, `hk`: reality, whose moves lower the rank
* `read`: the partial map
* `c`, `hc`: the real payments, 0 at every real state that the model does not describe
* `s`: the real state

The result is `summaryPay rank c k read s = c s`. -/
theorem summaryPay_of_zero [Semiring K] [AddCommMonoid V] [Module K V] {rank : Ω → ℕ}
    {k : Kern K Ω Ω} (hk : RankDecreasing rank k) {read : Ω → Option X} {c : Ω → V}
    (hc : ∀ s, read s = none → c s = 0) (s : Ω) : summaryPay rank c k read s = c s := by
  have hk' := restrictTo_rankDecreasing {s | read s = none} hk
  have key : ∀ s, read s = none → summaryPay rank c k read s = 0 := by
    intro s
    induction hn : rank s using Nat.strong_induction_on generalizing s with
    | _ n ih =>
      intro hs
      rw [summaryPay, elimConst, linSolve_eq hk', hc s hs, zero_add, expect_restrictTo]
      refine Finset.sum_eq_zero fun y hy => ?_
      by_cases h : read y = none
      · have h1 : y ∈ {s | read s = none} := h
        beta_reduce
        rw [ite_eq_left h1, show linSolve rank c (restrictTo k {s | read s = none}) y = 0 from
          ih _ (hn ▸ hk s y hy) y rfl h, smul_zero]
      · have h1 : y ∉ {s | read s = none} := h
        beta_reduce
        rw [ite_eq_right h1, smul_zero]
  rw [summaryPay, elimConst, linSolve_eq hk', expect_restrictTo]
  refine (congrArg (c s + ·) (Finset.sum_eq_zero fun y _ => ?_)).trans (add_zero _)
  by_cases h : read y = none
  · have h1 : y ∈ {s | read s = none} := h
    beta_reduce
    rw [ite_eq_left h1, show linSolve rank c (restrictTo k {s | read s = none}) y = 0 from key y h,
      smul_zero]
  · have h1 : y ∉ {s | read s = none} := h
    beta_reduce
    rw [ite_eq_right h1, smul_zero]

/-! ## Durations that are not given the landing -/

/-- the claim that the landing law of an option and the law of its waiting time, each by itself,
give the discounted landing law: every landing weight is multiplied by the mean weight of the time.

The result is a closed proposition over ℚ, with durations in ℕ; it is false
(`not_MarginalEnough`). -/
def MarginalEnough : Prop :=
  ∀ (X : Type) (joint : Meas ℚ (X × ℕ)), Meas.IsProb joint → ∀ δ : ℚ, 0 < δ → δ ≤ 1 →
    Meas.landWeight (fun n => δ ^ n) joint =
      Meas.expect (Meas.map Prod.snd joint) (fun n => δ ^ n) • Meas.map Prod.fst joint

/-- **The durations must be given the landing**: an option leads to one state after 1 and to another
after 2, with 1/2 each. At the weight 1/2 for a unit of time the first landing has the weight 1/4;
the landing law times the mean weight of the time gives 3/16.

The result is the negation of `MarginalEnough`. -/
theorem not_MarginalEnough : ¬ MarginalEnough := by
  intro h
  let J : Meas ℚ (Bool × ℕ) := Finsupp.single (false, 1) (1 / 2) + Finsupp.single (true, 2) (1 / 2)
  have hJ : ∀ f : Bool × ℕ → ℚ, Meas.expect J f = 1 / 2 * f (false, 1) + 1 / 2 * f (true, 2) :=
    fun f => by
      show Meas.expect (Finsupp.single (false, 1) (1 / 2) + Finsupp.single (true, 2) (1 / 2)) f = _
      rw [Meas.expect_add]
      simp [Meas.expect]
  have hp : Meas.IsProb J :=
    ⟨add_nonneg (Finsupp.single_nonneg.2 (by norm_num)) (Finsupp.single_nonneg.2 (by norm_num)), by
      rw [Meas.mass_eq_expect, hJ]; norm_num⟩
  have e := congrArg (fun m : Meas ℚ Bool => Meas.expect m fun b => if b then (0 : ℚ) else 1)
    (h Bool J hp (1 / 2) (by norm_num) (by norm_num))
  simp only [Meas.landWeight, Meas.expect_bind, Meas.expect_smul, Meas.expect_map, hJ] at e
  norm_num [Meas.expect] at e

end SafeAgents

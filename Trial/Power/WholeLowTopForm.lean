import Trial.Power.WholeLowTop

/-!
# Trial: the axioms on long-term power fix its values at ∞

For the definitions of `WholeLowTop.lean`. The theorem `topRule_of_axioms`: a rule for one move whose
later values may be `∞` and that meets `TopAxioms` is
`L = −(1/η) log₂ E[κ (1 − a(D)) 2^(−η P) + a(D) 2^(−η L′)]`, with `2^(−η ∞) = 0`.

The steps:

* `TopAxioms.ne_top`: a move with real later values has a real value, since raising one later value
  to `∞` would still raise it. So the rule has a finite part (`finitePart`), which meets the axioms
  of `WholeLowUnit.lean`, and the theorem there gives `η`, `κ` and `a`.
* `TopAxioms.low_even_top`: an even chance of `y` and `∞` has half the powerlessness of `y`; the
  argument with two ways to draw one law is in the head of `WholeLowTop.lean`.
* `TopAxioms.low_chance`: the powerlessness of a chance move is the expectation of that of its
  landings, for every law. For this the law `μ` is mixed evenly with a real value, which keeps all
  values real.
* `TopAxioms.low_sure_top` and `TopAxioms.low_eq`: waits, and then every move.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

variable {D : Type} [AddCommMonoid D] [PartialOrder D] {R : TopRule D}

/-- the value of a chance move that takes no time, where the landings may have the value `∞`.

* `D`, `[AddCommMonoid D]`: the durations (`D` implicit)
* `R`: the rule
* `p`: the present power
* `μ`: the law of the later value

The result is the long-term power before the move. -/
noncomputable def chanceTop (R : TopRule D) (p : ℝ) (μ : Meas ℝ (WithTop ℝ)) : WithTop ℝ :=
  R p (Meas.map (fun x => ((0 : D), x)) μ)

/-- **The finite part of a rule**: its values on laws with real later values, read as real numbers
(0 where the value is `∞`, which the axioms exclude, `TopAxioms.ne_top`).

* `D`: the durations (implicit)
* `R`: the rule

The result is a rule for real later values. -/
noncomputable def finitePart {D : Type} (R : TopRule D) : MoveRule D := fun p lam =>
  (R p (toTop lam)).untopD 0

omit [AddCommMonoid D] [PartialOrder D] in
/-- a law with real later values, and one outcome of positive weight with its later value raised to
`∞`, as a sum of the rest and of that outcome.

* `D`: the durations (implicit)
* `lam`: the law
* `m`: the outcome

The result: `toTop lam` is the rest plus the outcome, and there is a map that raises the later value
at `m` only and takes `lam` to the rest plus the raised outcome. -/
theorem toTop_split (lam : Meas ℝ (D × ℝ)) (m : D × ℝ) :
    toTop lam = toTop (Finsupp.erase m lam) +
        lam m • Meas.pure (m.1, (m.2 : WithTop ℝ)) ∧
      ∃ f : D × ℝ → WithTop ℝ, Meas.map (fun n => (n.1, f n)) lam =
        toTop (Finsupp.erase m lam) + lam m • Meas.pure (m.1, (⊤ : WithTop ℝ)) := by
  classical
  have e : lam = Finsupp.erase m lam + lam m • (Meas.pure m : Meas ℝ (D × ℝ)) := by
    rw [Meas.pure, Finsupp.smul_single_one, Finsupp.erase_add_single]
  have hadd : ∀ g : D × ℝ → D × WithTop ℝ, Meas.map g lam =
      Meas.map g (Finsupp.erase m lam) + lam m • Meas.pure (g m) := fun g => by
    conv_lhs => rw [e]
    rw [Meas.map, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
    exact congrArg₂ _ rfl (congrArg _ (map_pure g m))
  refine ⟨hadd _, fun n => if n = m then ⊤ else (n.2 : WithTop ℝ), ?_⟩
  rw [hadd]
  refine congrArg₂ _ (map_congr fun n hn => ?_) (by simp)
  have hne : n ≠ m := fun h => by
    rw [h, Finsupp.support_erase] at hn
    exact Finset.notMem_erase m _ hn
  simp [hne]

/-- **Real later values give a real value.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `h`: the axioms
* `p`: the present power
* `lam`: the law (implicit)
* `hlam`: it is the law of a move

The result is `R p (toTop lam) ≠ ⊤`. -/
theorem TopAxioms.ne_top (h : TopAxioms R) (p : ℝ) {lam : Meas ℝ (D × ℝ)}
    (hlam : IsMoveLaw lam) : R p (toTop lam) ≠ ⊤ := by
  have hne : lam.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have h1 := hlam.prob.2
    rw [Meas.mass, Finsupp.sum, h0, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨m, hm⟩ := hne
  have hq : 0 < lam m := lt_of_le_of_ne (hlam.prob.1 m) (Finsupp.mem_support_iff.1 hm).symm
  obtain ⟨e1, f, e2⟩ := toTop_split lam m
  have h1 : IsTopLaw (toTop lam) := isTopLaw_map hlam.prob hlam.wait_nonneg fun m => m.2
  have h2 := isTopLaw_map hlam.prob hlam.wait_nonneg f
  rw [e1] at h1 ⊢
  rw [e2] at h2
  exact ne_top_of_lt (h.monoLater p _ (lam m) m.1 _ ⊤ hq (WithTop.coe_lt_top _) h1 h2)

/-- the finite part has the values of the rule on laws with real later values.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `h`: the axioms
* `p`: the present power
* `lam`: the law (implicit)
* `hlam`: it is the law of a move

The result is `finitePart R p lam = R p (toTop lam)`. -/
theorem TopAxioms.coe_finitePart (h : TopAxioms R) (p : ℝ) {lam : Meas ℝ (D × ℝ)}
    (hlam : IsMoveLaw lam) : ((finitePart R p lam : ℝ) : WithTop ℝ) = R p (toTop lam) := by
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (h.ne_top p hlam)
  rw [finitePart, ← hv]
  rfl

/-- **The finite part meets the axioms for real values.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `[IsOrderedAddMonoid D]`: sums keep the order
* `R`: the rule (implicit)
* `h`: the axioms

The result is `LowAxiomsUnit (finitePart R)`. -/
theorem TopAxioms.finitePart_axioms [IsOrderedAddMonoid D] (h : TopAxioms R) :
    LowAxiomsUnit (finitePart R) := by
  have hpure : ∀ (d : D) (x : ℝ), toTop (Meas.pure (d, x)) =
      Meas.pure (d, (x : WithTop ℝ)) := fun d x => map_pure _ _
  refine ⟨fun p p' μ hμ => ?_, fun p M hM hm => ?_, fun p c lam hlam => ?_,
    fun p ν q d x y hq hxy hx hy => ?_, fun p p' d x hp hd => ?_, ?_, ?_⟩
  · have e : toTop (afterWait (0 : D) μ) =
        Meas.map (fun x => ((0 : D), x)) (Meas.map (fun x : ℝ => (x : WithTop ℝ)) μ) := by
      rw [toTop, afterWait, Meas.map_map, Meas.map_map]
      rfl
    show (R p (toTop (afterWait 0 μ))).untopD 0 = (R p' (toTop (afterWait 0 μ))).untopD 0
    rw [e, h.noTime p p' _ (hμ.map _)]
  · have h1 : IsMoveLaw (Meas.map (fun m : D × Meas ℝ (D × ℝ) =>
        (m.1, finitePart R p m.2)) M) :=
      ⟨hM.map _, fun m hm' => by
        obtain ⟨n, hn, rfl⟩ := exists_of_mem_support_map hm'
        exact (hm n hn).1⟩
    refine WithTop.coe_injective ?_
    rw [h.coe_finitePart p (isMoveLaw_twoMoves hM hm), h.coe_finitePart p h1]
    have e := h.cut p (Meas.map (fun m => (m.1, toTop m.2)) M) (hM.map _) fun m hm' => by
      obtain ⟨n, hn, rfl⟩ := exists_of_mem_support_map hm'
      exact ⟨(hm n hn).1, isTopLaw_map (hm n hn).2.prob (hm n hn).2.wait_nonneg fun m => m.2⟩
    have e1 : twoMovesTop (Meas.map (fun m : D × Meas ℝ (D × ℝ) => (m.1, toTop m.2)) M) =
        toTop (twoMoves M) := by
      rw [twoMovesTop, bind_map, toTop, twoMoves, map_bind]
      refine Meas.expect_congr fun m _ => ?_
      rw [toTop, Meas.map_map, Meas.map_map]
      rfl
    have e2 : Meas.map (fun m => (m.1, R p m.2))
          (Meas.map (fun m : D × Meas ℝ (D × ℝ) => (m.1, toTop m.2)) M) =
        toTop (Meas.map (fun m => (m.1, finitePart R p m.2)) M) := by
      rw [toTop, Meas.map_map, Meas.map_map]
      refine map_congr fun m hm' => ?_
      show (m.1, R p (toTop m.2)) = (m.1, ((finitePart R p m.2 : ℝ) : WithTop ℝ))
      rw [h.coe_finitePart p (hm m hm').2]
    rw [← e1, e, e2]
  · refine WithTop.coe_injective ?_
    rw [h.coe_finitePart _ (hlam.map_value fun m => m.2 + c), WithTop.coe_add,
      h.coe_finitePart p hlam, ← h.shift p c (toTop lam)
        (isTopLaw_map hlam.prob hlam.wait_nonneg fun m => m.2)]
    refine congrArg _ ?_
    rw [toTop, toTop, Meas.map_map, Meas.map_map]
    rfl
  · have e : ∀ z : ℝ, toTop (ν + q • Meas.pure (d, z)) =
        toTop ν + q • Meas.pure (d, (z : WithTop ℝ)) := fun z => by
      rw [toTop, Meas.map, Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
      exact congrArg₂ _ rfl (congrArg _ (hpure d z))
    have hz : ∀ z : ℝ, IsMoveLaw (ν + q • Meas.pure (d, z)) →
        IsTopLaw (toTop ν + q • Meas.pure (d, (z : WithTop ℝ))) := fun z hz => by
      rw [← e z]
      exact isTopLaw_map hz.prob hz.wait_nonneg fun m => m.2
    rw [← WithTop.coe_lt_coe, h.coe_finitePart p hx, h.coe_finitePart p hy, e, e]
    exact h.monoLater p _ q d _ _ hq (WithTop.coe_lt_coe.2 hxy) (hz x hx) (hz y hy)
  · rw [← WithTop.coe_lt_coe, valueSure, valueSure, h.coe_finitePart p (isMoveLaw_pure hd.le x),
      h.coe_finitePart p' (isMoveLaw_pure hd.le x), hpure]
    exact h.monoPower p p' d x hp hd
  · obtain ⟨c, hc⟩ := h.steady
    refine ⟨c, fun p d hd => WithTop.coe_injective ?_⟩
    rw [valueSure, h.coe_finitePart p (isMoveLaw_pure hd _), hpure]
    exact hc p d hd
  · obtain ⟨d, hd, x, B, hB⟩ := h.noComp
    refine ⟨d, hd, x, B, fun p => ?_⟩
    rw [← WithTop.coe_le_coe, valueSure, h.coe_finitePart p (isMoveLaw_pure hd.le x), hpure]
    exact hB p

/-! ### The clauses of the cut axiom -/

/-- chance before a wait: which sure move follows is drawn first.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `h`: the axioms
* `p`: the present power
* `lam`: the law (implicit)
* `hlam`: it is the law of a move

The result: the value of the move is that of the chance move that draws the value of a sure move. -/
theorem TopAxioms.chanceBefore (h : TopAxioms R) (p : ℝ) {lam : Meas ℝ (D × WithTop ℝ)}
    (hlam : IsTopLaw lam) : R p lam = chanceTop R p (Meas.map (fun m => R p (Meas.pure m)) lam) := by
  have e := h.cut p (Meas.map (fun m => (0, Meas.pure m)) lam) (hlam.prob.map _) fun m hm => by
    obtain ⟨n, hn, rfl⟩ := exists_of_mem_support_map hm
    exact ⟨le_rfl, isTopLaw_pure (hlam.wait_nonneg n hn) n.2⟩
  have e1 : twoMovesTop (Meas.map (fun m : D × WithTop ℝ =>
      ((0 : D), (Meas.pure m : Meas ℝ (D × WithTop ℝ)))) lam) = lam := by
    rw [twoMovesTop, bind_map]
    refine Eq.trans (Meas.expect_congr fun m _ => ?_) (Meas.bind_pure lam)
    rw [map_pure, zero_add]
  rw [e1, Meas.map_map] at e
  rw [e, chanceTop, Meas.map_map]
  rfl

/-- chance after a wait: the landing is drawn after the wait.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `h`: the axioms
* `p`: the present power
* `d`: the wait (implicit)
* `hd`: it is not negative
* `μ`: the law of the later value (implicit)
* `hμ`: it is a probability

The result: the value is that of the sure wait before the value of the chance move. -/
theorem TopAxioms.chanceAfter (h : TopAxioms R) (p : ℝ) {d : D} (hd : 0 ≤ d)
    {μ : Meas ℝ (WithTop ℝ)} (hμ : Meas.IsProb μ) :
    R p (Meas.map (fun x => (d, x)) μ) = R p (Meas.pure (d, chanceTop R p μ)) := by
  have e := h.cut p (Meas.pure (d, Meas.map (fun x => ((0 : D), x)) μ)) (Meas.isProb_pure _)
    fun m hm => by
      rw [eq_of_mem_support_pure hm]
      exact ⟨hd, isTopLaw_wait le_rfl hμ⟩
  have e1 : twoMovesTop (Meas.pure (d, Meas.map (fun x => ((0 : D), x)) μ)) =
      Meas.map (fun x => (d, x)) μ := by
    rw [twoMovesTop, Meas.pure_bind, Meas.map_map]
    exact map_congr fun x _ => by simp
  rwa [e1, map_pure] at e

/-- two chance moves without a wait are one.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `h`: the axioms
* `p`: the present power
* `M`: the law of the law that the first chance move draws (implicit)
* `hM`: it is a probability
* `hμ`: so is every law that it draws

The result: the value of the total law is that of the chance move that draws the values. -/
theorem TopAxioms.twoChances (h : TopAxioms R) (p : ℝ) {M : Meas ℝ (Meas ℝ (WithTop ℝ))}
    (hM : Meas.IsProb M) (hμ : ∀ μ ∈ M.support, Meas.IsProb μ) :
    chanceTop R p (Meas.bind M id) = chanceTop R p (Meas.map (chanceTop R p) M) := by
  have e := h.cut p (Meas.map (fun μ => (0, Meas.map (fun x => ((0 : D), x)) μ)) M) (hM.map _)
    fun m hm => by
      obtain ⟨μ, hμM, rfl⟩ := exists_of_mem_support_map hm
      exact ⟨le_rfl, isTopLaw_wait le_rfl (hμ μ hμM)⟩
  have e1 : twoMovesTop (Meas.map (fun μ => ((0 : D), Meas.map (fun x : WithTop ℝ =>
      ((0 : D), x)) μ)) M) = Meas.map (fun x => ((0 : D), x)) (Meas.bind M id) := by
    rw [twoMovesTop, bind_map, map_bind]
    refine Meas.expect_congr fun μ _ => ?_
    rw [Meas.map_map]
    exact map_congr fun x _ => by simp
  rw [e1, Meas.map_map] at e
  rw [chanceTop, e, chanceTop, Meas.map_map]
  rfl

/-! ### The values at ∞ -/

section Values

variable {η κ : ℝ} {a : D → ℝ}

/-- a chance move whose landings all have real values: its powerlessness is the expectation of that
of the landings.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `η`, `κ`, `a`: the exponent, the factor and the discount (implicit)
* `ha`: `a` is a discount
* `hF`: on real later values the rule has the form with these numbers
* `p`: the present power
* `ν`: the law of the later value (implicit)
* `hν`: it is a probability
* `ht`: it does not reach `∞`

The result is `lowTop η (chanceTop R p ν) = ν.expect (lowTop η)`. -/
theorem low_chance_real (ha : IsDisc a)
    (hF : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → lowTop η (R p (toTop lam)) =
      Meas.expect lam fun m => κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2)
    (p : ℝ) {ν : Meas ℝ (WithTop ℝ)} (hν : Meas.IsProb ν) (ht : (⊤ : WithTop ℝ) ∉ ν.support) :
    lowTop η (chanceTop R p ν) = Meas.expect ν (lowTop η) := by
  have hc : ∀ x ∈ ν.support, ((WithTop.untopD 0 x : ℝ) : WithTop ℝ) = x := fun x hx => by
    obtain ⟨v, rfl⟩ := WithTop.ne_top_iff_exists.1 fun h : x = ⊤ => ht (h ▸ hx)
    rfl
  have e : Meas.map (fun x => ((0 : D), x)) ν =
      toTop (afterWait 0 (Meas.map (WithTop.untopD 0) ν)) := by
    rw [toTop, afterWait, Meas.map_map, Meas.map_map]
    exact map_congr fun x hx => Prod.ext rfl (hc x hx).symm
  rw [chanceTop, e, hF p _ (isMoveLaw_afterWait le_rfl (hν.map _)), afterWait, Meas.expect_map,
    Meas.expect_map]
  refine Meas.expect_congr fun x hx => ?_
  show κ * (1 - a 0) * lowOf η p + a 0 * lowTop η ((WithTop.untopD 0 x : ℝ) : WithTop ℝ) = _
  rw [hc x hx, ha.zero]
  ring

/-- an even chance of two real values.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `η`, `κ`, `a`: the exponent, the factor and the discount (implicit)
* `ha`: `a` is a discount
* `hF`: on real later values the rule has the form with these numbers
* `p`: the present power
* `x`, `y`: the two values (implicit)
* `hx`, `hy`: they are not `∞`

The result: its powerlessness is the mean of the two. -/
theorem low_even_real (ha : IsDisc a)
    (hF : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → lowTop η (R p (toTop lam)) =
      Meas.expect lam fun m => κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2)
    (p : ℝ) {x y : WithTop ℝ} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    lowTop η (chanceTop R p (evenLaw x y)) = 1 / 2 * lowTop η x + 1 / 2 * lowTop η y := by
  rw [low_chance_real ha hF p (isProb_evenLaw x y) fun h => ?_, expect_evenLaw]
  · rfl
  · rcases eq_or_of_mem_evenLaw h with h | h
    · exact hx h.symm
    · exact hy h.symm

/-- a sure landing at once keeps a real value.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `η`, `κ`, `a`: the exponent, the factor and the discount (implicit)
* `hη`: `η` is not 0
* `ha`: `a` is a discount
* `hF`: on real later values the rule has the form with these numbers
* `p`: the present power
* `x`: the value (implicit)
* `hx`: it is not `∞`

The result is `chanceTop R p (Meas.pure x) = x`. -/
theorem chance_pure_real (hη : η ≠ 0) (ha : IsDisc a)
    (hF : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → lowTop η (R p (toTop lam)) =
      Meas.expect lam fun m => κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2)
    (p : ℝ) {x : WithTop ℝ} (hx : x ≠ ⊤) : chanceTop R p (Meas.pure x) = x := by
  refine lowTop_inj hη ?_
  rw [low_chance_real ha hF p (Meas.isProb_pure x) fun h => hx (eq_of_mem_support_pure h).symm,
    Meas.expect_pure]

/-- an even chance of a real value and `∞` has a real value.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `h`: the axioms
* `p`: the present power
* `x`: the real value

The result is `chanceTop R p (evenLaw x ⊤) ≠ ⊤`. -/
theorem TopAxioms.even_ne_top (h : TopAxioms R) (p x : ℝ) :
    chanceTop R p (evenLaw (x : WithTop ℝ) ⊤) ≠ ⊤ := by
  have e : ∀ z : WithTop ℝ, Meas.map (fun x => ((0 : D), x)) (evenLaw z ⊤) =
      (1 / 2 : ℝ) • Meas.pure ((0 : D), (⊤ : WithTop ℝ)) + (1 / 2 : ℝ) • Meas.pure (0, z) :=
    fun z => by rw [map_evenLaw, evenLaw, add_comm]
  have ht : ∀ z : WithTop ℝ, IsTopLaw ((1 / 2 : ℝ) • Meas.pure ((0 : D), (⊤ : WithTop ℝ)) +
      (1 / 2 : ℝ) • Meas.pure (0, z)) := fun z => by
    rw [← e z]
    exact isTopLaw_wait le_rfl (isProb_evenLaw _ _)
  rw [chanceTop, e]
  exact ne_top_of_lt (h.monoLater p _ (1 / 2) 0 x ⊤ (by norm_num) (WithTop.coe_lt_top x)
    (ht x) (ht ⊤))

/-- an even chance of `y` and `∞` is that of 0 and `∞`, shifted by `y`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `h`: the axioms
* `p`: the present power
* `y`: the real value

The result is `chanceTop R p (evenLaw y ⊤) = chanceTop R p (evenLaw 0 ⊤) + y`. -/
theorem TopAxioms.even_shift (h : TopAxioms R) (p y : ℝ) :
    chanceTop R p (evenLaw (y : WithTop ℝ) ⊤) =
      chanceTop R p (evenLaw ((0 : ℝ) : WithTop ℝ) ⊤) + (y : WithTop ℝ) := by
  have e := h.shift p y (Meas.map (fun x => ((0 : D), x)) (evenLaw ((0 : ℝ) : WithTop ℝ) ⊤))
    (isTopLaw_wait le_rfl (isProb_evenLaw _ _))
  rw [chanceTop, chanceTop, ← e, Meas.map_map, h.noTime p (p + y) _ (isProb_evenLaw _ _)]
  refine congrArg _ ?_
  rw [map_evenLaw, map_evenLaw]
  simp

/-- **An even chance of a real value and `∞` has half the powerlessness of the real value.** The law
`½ y + ¼ 0 + ¼ ∞` is drawn in two ways, see the head of `WholeLowTop.lean`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `η`, `κ`, `a`: the exponent, the factor and the discount (implicit)
* `hη`: `η` is positive
* `ha`: `a` is a discount
* `h`: the axioms
* `hF`: on real later values the rule has the form with these numbers
* `p`: the present power
* `y`: the real value

The result is `lowTop η (chanceTop R p (evenLaw y ⊤)) = 1/2 * lowOf η y`. -/
theorem TopAxioms.low_even_top (hη : 0 < η) (ha : IsDisc a) (h : TopAxioms R)
    (hF : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → lowTop η (R p (toTop lam)) =
      Meas.expect lam fun m => κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2)
    (p y : ℝ) : lowTop η (chanceTop R p (evenLaw (y : WithTop ℝ) ⊤)) = 1 / 2 * lowOf η y := by
  -- the powerlessness of the even chance of 0 and `∞`
  set G := chanceTop R p (evenLaw ((0 : ℝ) : WithTop ℝ) ⊤) with hG
  have hGt : G ≠ ⊤ := h.even_ne_top p 0
  have hs : ∀ y : ℝ, lowTop η (chanceTop R p (evenLaw (y : WithTop ℝ) ⊤)) =
      lowTop η G * lowOf η y := fun y => by rw [h.even_shift p y, lowTop_add]
  -- the value 1 on the real branch
  let u : WithTop ℝ := ((1 : ℝ) : WithTop ℝ)
  let z : WithTop ℝ := ((0 : ℝ) : WithTop ℝ)
  have hu : u ≠ ⊤ := WithTop.coe_ne_top
  have hz : z ≠ ⊤ := WithTop.coe_ne_top
  have hut : chanceTop R p (evenLaw u ⊤) ≠ ⊤ := h.even_ne_top p 1
  have hp : ∀ μ ν : Meas ℝ (WithTop ℝ), Meas.IsProb μ → Meas.IsProb ν →
      ∀ ρ ∈ (evenLaw μ ν).support, Meas.IsProb ρ := fun μ ν hμ hν ρ hρ => by
    rcases eq_or_of_mem_evenLaw hρ with rfl | rfl
    · exact hμ
    · exact hν
  -- the two ways to draw the law
  have e1 := h.twoChances p (isProb_evenLaw (Meas.pure u) (evenLaw z ⊤))
    (hp _ _ (Meas.isProb_pure u) (isProb_evenLaw z ⊤))
  have e2 := h.twoChances p (isProb_evenLaw (evenLaw u z) (evenLaw u ⊤))
    (hp _ _ (isProb_evenLaw u z) (isProb_evenLaw u ⊤))
  have e3 : Meas.bind (evenLaw (Meas.pure u) (evenLaw z ⊤)) id =
      Meas.bind (evenLaw (evenLaw u z) (evenLaw u ⊤)) id := by
    refine (expect_evenLaw _ _ id).trans (Eq.trans ?_ (expect_evenLaw _ _ id).symm)
    simp only [id, evenLaw, smul_add, smul_smul]
    have e : (1 / 2 : ℝ) • (Meas.pure u : Meas ℝ (WithTop ℝ)) =
        (1 / 2 * (1 / 2) : ℝ) • Meas.pure u + (1 / 2 * (1 / 2) : ℝ) • Meas.pure u := by
      rw [← add_smul]
      norm_num
    rw [e]
    abel
  have e4 := congrArg (chanceTop R p) e3
  rw [e1, e2, map_evenLaw, map_evenLaw, chance_pure_real hη.ne' ha hF p hu] at e4
  replace e4 := congrArg (lowTop η) e4
  have h1 : chanceTop R p (evenLaw u z) ≠ ⊤ := (lowTop_pos_iff (η := η)).1 (by
    rw [low_even_real ha hF p hu hz]
    have := (lowTop_pos_iff (η := η)).2 hu
    have := (lowTop_pos_iff (η := η)).2 hz
    positivity)
  rw [low_even_real ha hF p hu hGt, low_even_real ha hF p h1 hut, low_even_real ha hF p hu hz,
    hs 1] at e4
  have hz1 : lowTop η z = 1 := lowOf_zero η
  have hu1 : lowTop η u = lowOf η 1 := rfl
  rw [hz1, hu1] at e4
  have hlt : lowOf η 1 < 1 := by
    have h1 := (lowOf_lt_iff hη (x := 0) (y := 1)).2 one_pos
    rwa [lowOf_zero] at h1
  have hg : lowTop η G = 1 / 2 := by
    have e5 : (lowTop η G - 1 / 2) * (1 - lowOf η 1) = 0 := by linarith
    rcases mul_eq_zero.1 e5 with h | h
    · linarith
    · linarith
  rw [hs y, hg]

/-- an even chance of a real value and any value has the mean of the powerlessnesses.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `η`, `κ`, `a`: the exponent, the factor and the discount (implicit)
* `hη`: `η` is positive
* `ha`: `a` is a discount
* `h`: the axioms
* `hF`: on real later values the rule has the form with these numbers
* `p`: the present power
* `y`: the real value
* `x`: the other value, a real number or `∞`

The result: the powerlessness is `1/2 * lowOf η y + 1/2 * lowTop η x`. -/
theorem TopAxioms.low_even (hη : 0 < η) (ha : IsDisc a) (h : TopAxioms R)
    (hF : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → lowTop η (R p (toTop lam)) =
      Meas.expect lam fun m => κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2)
    (p y : ℝ) (x : WithTop ℝ) : lowTop η (chanceTop R p (evenLaw (y : WithTop ℝ) x)) =
      1 / 2 * lowOf η y + 1 / 2 * lowTop η x := by
  induction x using WithTop.recTopCoe with
  | top => rw [h.low_even_top hη ha hF p y, lowTop_top, mul_zero, add_zero]
  | coe x => exact low_even_real ha hF p WithTop.coe_ne_top WithTop.coe_ne_top

/-- **The powerlessness of a chance move is the expectation of that of its landings**, for every
law, also one that reaches `∞`. The law is mixed evenly with the real value 0, and the mixture is
drawn in two ways: as an even chance of 0 and of the whole law, or by drawing the landing `x` first
and then an even chance of 0 and `x`, which has a real value.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `η`, `κ`, `a`: the exponent, the factor and the discount (implicit)
* `hη`: `η` is positive
* `ha`: `a` is a discount
* `h`: the axioms
* `hF`: on real later values the rule has the form with these numbers
* `p`: the present power
* `μ`: the law of the later value (implicit)
* `hμ`: it is a probability

The result is `lowTop η (chanceTop R p μ) = μ.expect (lowTop η)`. -/
theorem TopAxioms.low_chance (hη : 0 < η) (ha : IsDisc a) (h : TopAxioms R)
    (hF : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → lowTop η (R p (toTop lam)) =
      Meas.expect lam fun m => κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2)
    (p : ℝ) {μ : Meas ℝ (WithTop ℝ)} (hμ : Meas.IsProb μ) :
    lowTop η (chanceTop R p μ) = Meas.expect μ (lowTop η) := by
  let z : WithTop ℝ := ((0 : ℝ) : WithTop ℝ)
  have hz1 : lowOf η 0 = 1 := lowOf_zero η
  have e1 := h.twoChances p (isProb_evenLaw (Meas.pure z) μ) fun ρ hρ => by
    rcases eq_or_of_mem_evenLaw hρ with rfl | rfl
    · exact Meas.isProb_pure z
    · exact hμ
  have e2 := h.twoChances p (hμ.map fun x => evenLaw z x) fun ρ hρ => by
    obtain ⟨x, _, rfl⟩ := exists_of_mem_support_map hρ
    exact isProb_evenLaw z x
  have e3 : Meas.bind (evenLaw (Meas.pure z) μ) id =
      Meas.bind (Meas.map (fun x => evenLaw z x) μ) id := by
    refine (expect_evenLaw _ _ id).trans ?_
    rw [bind_map]
    show _ = Meas.expect μ fun x => (1 / 2 : ℝ) • Meas.pure z + (1 / 2 : ℝ) • Meas.pure x
    rw [Meas.expect_add_fun, Meas.expect_smul_fun μ (1 / 2 : ℝ) fun x => Meas.pure x]
    refine congrArg₂ _ ?_ (congrArg _ (Meas.bind_pure μ).symm)
    show _ = μ.sum fun _ w => w • ((1 / 2 : ℝ) • (Meas.pure z : Meas ℝ (WithTop ℝ)))
    rw [Finsupp.sum, ← Finset.sum_smul]
    have e : (∑ x ∈ μ.support, μ x) = 1 := hμ.2
    rw [e, one_smul]
    rfl
  have e4 := congrArg (chanceTop R p) e3
  rw [e1, e2, map_evenLaw, chance_pure_real hη.ne' ha hF p (WithTop.coe_ne_top : z ≠ ⊤),
    Meas.map_map] at e4
  replace e4 := congrArg (lowTop η) e4
  have hreal : ∀ x, chanceTop R p (evenLaw z x) ≠ ⊤ := fun x => (lowTop_pos_iff (η := η)).1 (by
    rw [h.low_even hη ha hF p 0 x, hz1]
    have := lowTop_nonneg η x
    linarith)
  rw [h.low_even hη ha hF p 0, low_chance_real ha hF p (hμ.map _) (fun ht => by
    obtain ⟨x, _, hx⟩ := exists_of_mem_support_map ht
    exact hreal x hx), Meas.expect_map] at e4
  have e5 : (Meas.expect μ fun x => lowTop η ((chanceTop R p ∘ fun x => evenLaw z x) x)) =
      1 / 2 + 1 / 2 * Meas.expect μ (lowTop η) := by
    rw [← expect_const_add hμ]
    refine Meas.expect_congr fun x _ => ?_
    show lowTop η (chanceTop R p (evenLaw z x)) = _
    rw [h.low_even hη ha hF p 0 x, hz1, mul_one]
  rw [e5, hz1] at e4
  linarith

/-- **A sure wait before the value `∞`** has the powerlessness of the wait alone.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `η`, `κ`, `a`: the exponent, the factor and the discount (implicit)
* `hη`: `η` is positive
* `ha`: `a` is a discount
* `h`: the axioms
* `hF`: on real later values the rule has the form with these numbers
* `p`: the present power
* `d`: the wait (implicit)
* `hd`: it is not negative

The result is `lowTop η (R p (Meas.pure (d, ⊤))) = κ * (1 - a d) * lowOf η p`. -/
theorem TopAxioms.low_sure_top (hη : 0 < η) (ha : IsDisc a) (h : TopAxioms R)
    (hF : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → lowTop η (R p (toTop lam)) =
      Meas.expect lam fun m => κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2)
    (p : ℝ) {d : D} (hd : 0 ≤ d) :
    lowTop η (R p (Meas.pure (d, (⊤ : WithTop ℝ)))) = κ * (1 - a d) * lowOf η p := by
  let z : WithTop ℝ := ((0 : ℝ) : WithTop ℝ)
  have hsure : ∀ x : ℝ, lowTop η (R p (Meas.pure (d, (x : WithTop ℝ)))) =
      κ * (1 - a d) * lowOf η p + a d * lowOf η x := fun x => by
    have e := hF p _ (isMoveLaw_pure hd x)
    rwa [toTop, map_pure, Meas.expect_pure] at e
  -- the wait, then an even chance of 0 and `∞`
  have e1 := h.chanceAfter p hd (isProb_evenLaw z ⊤)
  have e2 := h.chanceBefore p (isTopLaw_wait hd (isProb_evenLaw z ⊤))
  rw [e1, Meas.map_map, map_evenLaw] at e2
  replace e2 := congrArg (lowTop η) e2
  rw [h.low_chance hη ha hF p (isProb_evenLaw _ _), expect_evenLaw] at e2
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (h.even_ne_top p 0)
  have hg1 : lowOf η g = 1 / 2 := by
    have e := h.low_even_top hη ha hF p 0
    rwa [← hg, lowOf_zero, mul_one] at e
  have hz : lowTop η (R p (Meas.pure (d, z))) = κ * (1 - a d) * lowOf η p + a d := by
    rw [hsure 0, lowOf_zero, mul_one]
  have e3 : lowTop η (R p (Meas.pure (d, chanceTop R p (evenLaw z ⊤)))) =
      κ * (1 - a d) * lowOf η p + a d * (1 / 2) := by
    rw [← hg, hsure g, hg1]
  rw [e3] at e2
  change _ = (1 / 2 : ℝ) • lowTop η (R p (Meas.pure (d, z))) +
    (1 / 2 : ℝ) • lowTop η (R p (Meas.pure (d, ⊤))) at e2
  rw [hz, smul_eq_mul, smul_eq_mul] at e2
  linarith

/-- **The powerlessness after a move**, for every law of a move, also one that reaches `∞`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `R`: the rule (implicit)
* `η`, `κ`, `a`: the exponent, the factor and the discount (implicit)
* `hη`: `η` is positive
* `ha`: `a` is a discount
* `h`: the axioms
* `hF`: on real later values the rule has the form with these numbers
* `p`: the present power
* `lam`: the law (implicit)
* `hlam`: it is the law of a move

The result is `lowTop η (R p lam) = topMean η κ a p lam`. -/
theorem TopAxioms.low_eq (hη : 0 < η) (ha : IsDisc a) (h : TopAxioms R)
    (hF : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → lowTop η (R p (toTop lam)) =
      Meas.expect lam fun m => κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2)
    (p : ℝ) {lam : Meas ℝ (D × WithTop ℝ)} (hlam : IsTopLaw lam) :
    lowTop η (R p lam) = topMean η κ a p lam := by
  rw [h.chanceBefore p hlam, h.low_chance hη ha hF p (hlam.prob.map _), Meas.expect_map, topMean]
  refine Meas.expect_congr fun m hm => ?_
  obtain ⟨d, x⟩ := m
  have hd : 0 ≤ d := hlam.wait_nonneg _ hm
  induction x using WithTop.recTopCoe with
  | top => rw [h.low_sure_top hη ha hF p hd, lowTop_top, mul_zero, add_zero]
  | coe x =>
    have e := hF p _ (isMoveLaw_pure hd x)
    rwa [toTop, map_pure, Meas.expect_pure] at e

end Values

/-- **The axioms give the form, also at `∞`**: a rule for one move that meets `TopAxioms` is
`L = −(1/η) log₂ E[κ (1 − a(D)) 2^(−η P) + a(D) 2^(−η L′)]` on every law of a move, for some
`η > 0`, `κ > 0` and some discount `a`, with `2^(−η ∞) = 0` and `−(1/η) log₂ 0 = ∞`.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations (`D` implicit)
* `[IsOrderedAddMonoid D]`: sums keep the order
* `R`: the rule (implicit)
* `h`: the axioms

The result is the existence of the numbers and of the discount. -/
theorem topRule_of_axioms [IsOrderedAddMonoid D] (h : TopAxioms R) :
    ∃ (η κ : ℝ) (a : D → ℝ), 0 < η ∧ 0 < κ ∧ IsDisc a ∧
      ∀ (p : ℝ) (lam : Meas ℝ (D × WithTop ℝ)), IsTopLaw lam → R p lam = topRule η κ a p lam := by
  have hD : ∃ d : D, 0 < d := h.noComp.imp fun _ hd => hd.1
  obtain ⟨η, κ, a, hη, hκ, ha, e⟩ := (lowAxiomsUnit_iff hD _).1 h.finitePart_axioms
  have hF : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → lowTop η (R p (toTop lam)) =
      Meas.expect lam fun m => κ * (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2 := by
    intro p lam hlam
    rw [← h.coe_finitePart p hlam, lowTop_coe, e p lam hlam, lowRuleUnit]
    refine lowOf_levelL hη.ne' (expect_pos_on hlam.prob fun m hm => ?_)
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg hκ.le (by linarith [ha.le_one (hlam.wait_nonneg m hm)]))
        (lowOf_pos η p).le)
      (mul_pos (ha.pos' (hlam.wait_nonneg m hm)) (lowOf_pos η m.2))
  refine ⟨η, κ, a, hη, hκ, ha, fun p lam hlam => ?_⟩
  rw [topRule, ← h.low_eq hη ha hF p hlam, levelTop_lowTop hη.ne']

end WholeLow

end SafeAgents

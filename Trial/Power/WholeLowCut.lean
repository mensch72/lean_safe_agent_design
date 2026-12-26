import Trial.Power.WholeLowRule

/-!
# Trial: the cut axiom on long-term power is the conjunction of four clauses

For the definitions of `WholeLowRule.lean`. `AxiomCut` says that a process at constant power may be
cut into two moves anywhere. The theorem `axiomCut_iff` shows that this one axiom is the same as
four clauses, each asked at one and the same present power: two chance moves without a wait are
one, a wait may be cut in two, and chance may be resolved before a wait and after it. No other
axiom is used.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

variable {D : Type}

/-! ### Laws: images, mixtures and supports -/

/-- the image of a sure outcome is a sure outcome.

* `α`, `β`: the outcomes (implicit)
* `f`: the map
* `a`: the outcome

The result is `Meas.map f (Meas.pure a) = Meas.pure (f a)`. -/
theorem map_pure {α β : Type} (f : α → β) (a : α) :
    Meas.map f (Meas.pure a : Meas ℝ α) = Meas.pure (f a) :=
  Finsupp.mapDomain_single

/-- the image of a law of laws is the law of the images.

* `α`, `β`, `γ`: the outcomes (implicit)
* `f`: the map
* `d`: the first law
* `k`: the laws that it draws

The result is `Meas.map f (Meas.bind d k) = Meas.bind d fun a => Meas.map f (k a)`. -/
theorem map_bind {α β γ : Type} (f : β → γ) (d : Meas ℝ α) (k : α → Meas ℝ β) :
    Meas.map f (Meas.bind d k) = Meas.bind d fun a => Meas.map f (k a) := by
  rw [Meas.map_eq_bind, Meas.bind_assoc]
  exact Meas.expect_congr fun a _ => (Meas.map_eq_bind f (k a)).symm

/-- a mixture over an image is a mixture over the law before.

* `α`, `β`, `γ`: the outcomes (implicit)
* `f`: the map
* `d`: the law
* `k`: the laws that are mixed

The result is `Meas.bind (Meas.map f d) k = Meas.bind d fun a => k (f a)`. -/
theorem bind_map {α β γ : Type} (f : α → β) (d : Meas ℝ α) (k : β → Meas ℝ γ) :
    Meas.bind (Meas.map f d) k = Meas.bind d fun a => k (f a) :=
  Meas.expect_map f d k

/-- two maps that agree on the support give the same image.

* `α`, `β`: the outcomes (implicit)
* `f`, `g`: the maps (implicit)
* `d`: the law (implicit)
* `h`: they agree on the support

The result is `Meas.map f d = Meas.map g d`. -/
theorem map_congr {α β : Type} {f g : α → β} {d : Meas ℝ α} (h : ∀ a ∈ d.support, f a = g a) :
    Meas.map f d = Meas.map g d :=
  Finsupp.mapDomain_congr h

/-- an outcome of an image with positive probability comes from one before.

* `α`, `β`: the outcomes (implicit)
* `f`: the map (implicit)
* `d`: the law (implicit)
* `b`: the outcome (implicit)
* `hb`: `b` is in the support of the image

The result is an outcome `a` of the support of `d` with `f a = b`. -/
theorem exists_of_mem_support_map {α β : Type} {f : α → β} {d : Meas ℝ α} {b : β}
    (hb : b ∈ (Meas.map f d).support) : ∃ a ∈ d.support, f a = b := by
  classical
  exact Finset.mem_image.1 (Finsupp.mapDomain_support hb)

/-- an outcome of a mixture with positive probability is one of a law that is mixed.

* `α`, `β`: the outcomes (implicit)
* `d`: the law (implicit)
* `k`: the laws that are mixed (implicit)
* `b`: the outcome (implicit)
* `hb`: `b` is in the support of the mixture

The result is an outcome `a` of the support of `d` with `b` in the support of `k a`. -/
theorem exists_of_mem_support_bind {α β : Type} {d : Meas ℝ α} {k : α → Meas ℝ β} {b : β}
    (hb : b ∈ (Meas.bind d k).support) : ∃ a ∈ d.support, b ∈ (k a).support := by
  obtain ⟨a, ha, h⟩ := Finsupp.mem_support_finsetSum b hb
  exact ⟨a, ha, Finsupp.support_smul h⟩

/-- the support of a sure outcome.

* `α`: the outcomes (implicit)
* `a`, `b`: two outcomes (implicit)
* `h`: `b` is in the support of the sure outcome `a`

The result is `b = a`. -/
theorem eq_of_mem_support_pure {α : Type} {a b : α} (h : b ∈ (Meas.pure a : Meas ℝ α).support) :
    b = a :=
  Finset.mem_singleton.1 (Finsupp.support_single_subset h)

/-! ### Laws of moves -/

/-- a sure wait and then a drawn landing is the law of a move.

* `D`: the durations (implicit)
* `[Zero D]`, `[LE D]`: the durations
* `d`: the wait (implicit)
* `hd`: it is not negative
* `μ`: the law of the landing (implicit)
* `hμ`: it is a probability

The result is `IsMoveLaw (afterWait d μ)`. -/
theorem isMoveLaw_afterWait [Zero D] [LE D] {d : D} (hd : 0 ≤ d) {μ : Meas ℝ ℝ}
    (hμ : Meas.IsProb μ) : IsMoveLaw (afterWait d μ) where
  prob := hμ.map _
  wait_nonneg m hm := by
    obtain ⟨x, -, rfl⟩ := exists_of_mem_support_map hm
    exact hd

/-- a sure wait and a sure landing are the law of a move.

* `D`: the durations (implicit)
* `[Zero D]`, `[LE D]`: the durations
* `d`: the wait (implicit)
* `hd`: it is not negative
* `x`: the later value

The result is `IsMoveLaw (Meas.pure (d, x))`. -/
theorem isMoveLaw_pure [Zero D] [LE D] {d : D} (hd : 0 ≤ d) (x : ℝ) :
    IsMoveLaw (Meas.pure (d, x)) where
  prob := Meas.isProb_pure _
  wait_nonneg m hm := by
    rw [eq_of_mem_support_pure hm]
    exact hd

/-- a law of a move stays one if only the later values are changed.

* `D`: the durations (implicit)
* `[Zero D]`, `[LE D]`: the durations
* `lam`: the law (implicit)
* `h`: it is the law of a move
* `f`: the new value, from the wait and the old value

The result is `IsMoveLaw (Meas.map (fun m => (m.1, f m)) lam)`. -/
theorem IsMoveLaw.map_value [Zero D] [LE D] {lam : Meas ℝ (D × ℝ)} (h : IsMoveLaw lam)
    (f : D × ℝ → ℝ) : IsMoveLaw (Meas.map (fun m => (m.1, f m)) lam) where
  prob := h.prob.map _
  wait_nonneg m hm := by
    obtain ⟨n, hn, rfl⟩ := exists_of_mem_support_map hm
    exact h.wait_nonneg n hn

variable [AddCommMonoid D] [PartialOrder D]

/-- two moves as one are the law of a move.

* `D`: the durations (implicit)
* `[AddCommMonoid D]`, `[PartialOrder D]`: the elements of `D` can be added; `D` is ordered
* `[IsOrderedAddMonoid D]`: the durations form an ordered monoid
* `M`: the law of the first wait and of the law of the second move (implicit)
* `hM`: it is a probability
* `h`: no first wait is negative, and every second law is the law of a move

The result is `IsMoveLaw (twoMoves M)`. -/
theorem isMoveLaw_twoMoves [IsOrderedAddMonoid D] {M : Meas ℝ (D × Meas ℝ (D × ℝ))}
    (hM : Meas.IsProb M) (h : ∀ m ∈ M.support, 0 ≤ m.1 ∧ IsMoveLaw m.2) :
    IsMoveLaw (twoMoves M) where
  prob := hM.bind fun m hm => (h m hm).2.prob.map _
  wait_nonneg n hn := by
    obtain ⟨m, hm, hn⟩ := exists_of_mem_support_bind hn
    obtain ⟨n', hn', rfl⟩ := exists_of_mem_support_map hn
    exact add_nonneg (h m hm).1 ((h m hm).2.wait_nonneg n' hn')

/-! ### From the one axiom to the four clauses -/

variable {R : MoveRule D}

/-- the cut axiom gives the cut of a wait.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h`: the cut axiom

The result is `AxiomCutWait R`. -/
theorem AxiomCut.cutWait (h : AxiomCut R) : AxiomCutWait R := by
  intro p d d' x hd hd'
  have e := h p (Meas.pure (d, Meas.pure (d', x))) (Meas.isProb_pure _) fun m hm => by
    rw [eq_of_mem_support_pure hm]
    exact ⟨hd, isMoveLaw_pure hd' x⟩
  rwa [twoMoves, Meas.pure_bind, map_pure, map_pure] at e

/-- the cut axiom allows to resolve chance before a wait.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h`: the cut axiom

The result is `AxiomChanceBefore R`. -/
theorem AxiomCut.chanceBefore (h : AxiomCut R) : AxiomChanceBefore R := by
  intro p lam hlam
  have e := h p (Meas.map (fun m => (0, Meas.pure m)) lam) (hlam.prob.map _) fun m hm => by
    obtain ⟨n, hn, rfl⟩ := exists_of_mem_support_map hm
    exact ⟨le_rfl, isMoveLaw_pure (hlam.wait_nonneg n hn) n.2⟩
  have e1 : twoMoves (Meas.map (fun m : D × ℝ => ((0 : D), (Meas.pure m : Meas ℝ (D × ℝ)))) lam)
      = lam := by
    rw [twoMoves, bind_map]
    refine Eq.trans (Meas.expect_congr fun m _ => ?_) (Meas.bind_pure lam)
    rw [map_pure, zero_add]
  rw [e1, Meas.map_map] at e
  rw [e, valueChance, afterWait, Meas.map_map]
  rfl

/-- the cut axiom allows to resolve chance after a wait.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h`: the cut axiom

The result is `AxiomChanceAfter R`. -/
theorem AxiomCut.chanceAfter (h : AxiomCut R) : AxiomChanceAfter R := by
  intro p d μ hd hμ
  have e := h p (Meas.pure (d, afterWait 0 μ)) (Meas.isProb_pure _) fun m hm => by
    rw [eq_of_mem_support_pure hm]
    exact ⟨hd, isMoveLaw_afterWait le_rfl hμ⟩
  have e1 : twoMoves (Meas.pure (d, afterWait 0 μ)) = afterWait d μ := by
    rw [twoMoves, Meas.pure_bind, afterWait, Meas.map_map]
    exact map_congr fun x _ => by simp
  rwa [e1, map_pure] at e

/-- the cut axiom merges two chance moves without a wait.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h`: the cut axiom

The result is `AxiomTwoChances R`. -/
theorem AxiomCut.twoChances (h : AxiomCut R) : AxiomTwoChances R := by
  intro p M hM hμ
  have e := h p (Meas.map (fun μ => (0, afterWait 0 μ)) M) (hM.map _) fun m hm => by
    obtain ⟨μ, hμM, rfl⟩ := exists_of_mem_support_map hm
    exact ⟨le_rfl, isMoveLaw_afterWait le_rfl (hμ μ hμM)⟩
  have e1 : twoMoves (Meas.map (fun μ => ((0 : D), afterWait (0 : D) μ)) M) =
      afterWait 0 (Meas.bind M id) := by
    rw [twoMoves, bind_map, afterWait, map_bind]
    refine Meas.expect_congr fun μ _ => ?_
    rw [afterWait, Meas.map_map]
    exact map_congr fun x _ => by simp
  rw [e1, Meas.map_map] at e
  rw [valueChance, e, valueChance, afterWait, Meas.map_map]
  rfl

/-! ### From the four clauses to the one axiom -/

/-- **The four clauses give the cut axiom.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `R`: the rule (implicit)
* `h1`: two chance moves without a wait are one
* `h2`: a wait may be cut in two
* `h3`: chance may be resolved before a wait
* `h4`: chance may be resolved after a wait

The result is `AxiomCut R`. -/
theorem axiomCut_of_clauses [IsOrderedAddMonoid D] (h1 : AxiomTwoChances R) (h2 : AxiomCutWait R)
    (h3 : AxiomChanceBefore R) (h4 : AxiomChanceAfter R) : AxiomCut R := by
  intro p M hM h
  -- the value of the second move, drawn before its wait, and moved behind the first wait
  have inner : ∀ m ∈ M.support, valueChance R p
      (Meas.map (fun n => valueSure R p m.1 (valueSure R p n.1 n.2)) m.2) =
        valueSure R p m.1 (R p m.2) := fun m hm => by
    have hν : Meas.IsProb (Meas.map (fun n : D × ℝ => valueSure R p n.1 n.2) m.2) :=
      (h m hm).2.prob.map _
    have e := (h3 p _ (isMoveLaw_afterWait (h m hm).1 hν)).symm.trans (h4 p m.1 _ (h m hm).1 hν)
    rw [← h3 p m.2 (h m hm).2] at e
    rw [← e, afterWait, Meas.map_map, Meas.map_map]
    rfl
  have hl : Meas.map (fun m => valueSure R p m.1 m.2) (twoMoves M) = Meas.bind
      (Meas.map (fun m => Meas.map (fun n => valueSure R p m.1 (valueSure R p n.1 n.2)) m.2) M)
      id := by
    rw [twoMoves, map_bind, bind_map]
    refine Meas.expect_congr fun m hm => ?_
    rw [Meas.map_map]
    exact map_congr fun n hn => h2 p m.1 n.1 n.2 (h m hm).1 ((h m hm).2.wait_nonneg n hn)
  have hr : IsMoveLaw (Meas.map (fun m : D × Meas ℝ (D × ℝ) => (m.1, R p m.2)) M) :=
    ⟨hM.map _, fun m hm => by
      obtain ⟨n, hn, rfl⟩ := exists_of_mem_support_map hm
      exact (h n hn).1⟩
  rw [h3 p _ (isMoveLaw_twoMoves hM h), hl, h1 p _ (hM.map _) fun μ hμ => by
    obtain ⟨m, hm, rfl⟩ := exists_of_mem_support_map hμ
    exact (h m hm).2.prob.map _, h3 p _ hr, Meas.map_map, Meas.map_map]
  exact congrArg _ (map_congr fun m hm => inner m hm)

/-- **The cut axiom is the conjunction of four clauses**, each at one and the same present power:
two chance moves without a wait are one; a wait may be cut in two; chance may be resolved before
a wait; chance may be resolved after a wait. No other axiom enters.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `R`: the rule

The result is the equivalence. -/
theorem axiomCut_iff [IsOrderedAddMonoid D] (R : MoveRule D) : AxiomCut R ↔
    AxiomTwoChances R ∧ AxiomCutWait R ∧ AxiomChanceBefore R ∧ AxiomChanceAfter R :=
  ⟨fun h => ⟨h.twoChances, h.cutWait, h.chanceBefore, h.chanceAfter⟩,
    fun h => axiomCut_of_clauses h.1 h.2.1 h.2.2.1 h.2.2.2⟩

end WholeLow

end SafeAgents

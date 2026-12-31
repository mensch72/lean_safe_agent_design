import Trial.AxiomPool.OthersRobot

/-!
# The cautious reading when the robot does not see what the other people do

Three sides: the person (`A`), the other people (`P`) and the robot (`R`), with a table
`M : A → P → R → ℝ`.  `Trial/AxiomPool/OthersRobot.lean` treats the reading `cautious β` in which
the robot sees what the other people do: `max_a ∑_p β_p min_r M a p r`.  Here the robot chooses
its action without seeing the people's choice, so the least over its action stands outside the
mean: `cautiousBlind β M = max_a min_r ∑_p β_p M a p r`.

* `cautiousBlind_axioms`: for a belief `β` with `β.Ok` the blind reading satisfies the axioms
  `TrioSure`, `TrioRise`, `TrioOwn`, `TrioShown`, the `p`-independent robot restriction
  `TrioRobotBlind`, the constant pure reply `TrioReplyBlind`, and `TrioAdds`.
* **`cautiousBlind_iff`**: these seven axioms characterise exactly the blind readings for some
  belief `β` with `β.Ok`.
* `cautious_le_cautiousBlind`: the seeing robot prevents at least as much; `matchingTable_not_le`
  shows the reverse inequality is false.
* `not_trioRobot_cautiousBlind_uniform`: the axiom `TrioRobot` of `OthersRobot.lean` (whose
  restriction may depend on the people's action) fails for the blind reading; the `p`-independent
  `TrioRobotBlind` is what survives.
-/

namespace SafeAgents.Others.Blind

open Finset
open SafeAgents.Others

/-- The least weighted mean over a pure robot action, for one own action. -/
noncomputable def blindRow {A P R : Type} [Fintype A] [Fintype P] [Fintype R] [Nonempty R]
    (y : P → ℝ) (M : A → P → R → ℝ) (a : A) : ℝ :=
  univ.inf' univ_nonempty fun r => ∑ p, y p * M a p r

/-- The best own action for the blind robot reading. -/
noncomputable def blindBest {A P R : Type} [Fintype A] [Nonempty A] [Fintype P] [Fintype R]
    [Nonempty R] (y : P → ℝ) (M : A → P → R → ℝ) : ℝ :=
  univ.sup' univ_nonempty (blindRow y M)

/-- The reading in which the robot chooses without seeing the other people. -/
noncomputable def cautiousBlind (β : Belief) : TrioReading :=
  fun _ P _ _ _ _ _ _ _ M => blindBest (β P) M

/-- The two defining properties of the finite minimum. -/
theorem blindRow_spec {A P R : Type} [Fintype A] [Fintype P] [Fintype R] [Nonempty R]
    (y : P → ℝ) (M : A → P → R → ℝ) (a : A) :
    (∀ r, blindRow y M a ≤ ∑ p, y p * M a p r) ∧
      ∃ r, blindRow y M a = ∑ p, y p * M a p r := by
  constructor
  · intro r
    exact inf'_le _ (mem_univ r)
  · obtain ⟨r, _, h⟩ := exists_mem_eq_inf' (univ_nonempty (α := R))
      (fun r => ∑ p, y p * M a p r)
    exact ⟨r, h⟩

/-- The two defining properties of the finite maximum. -/
theorem blindBest_spec {A P R : Type} [Fintype A] [Nonempty A] [Fintype P] [Fintype R]
    [Nonempty R] (y : P → ℝ) (M : A → P → R → ℝ) :
    (∀ a, blindRow y M a ≤ blindBest y M) ∧ ∃ a, blindBest y M = blindRow y M a := by
  constructor
  · intro a
    exact le_sup' _ (mem_univ a)
  · obtain ⟨a, _, h⟩ := exists_mem_eq_sup' (univ_nonempty (α := A)) (blindRow y M)
    exact ⟨a, h⟩

/-- The mean under a law `q` over the robot's pure actions. -/
noncomputable def blindLawRow {A P R : Type} [Fintype A] [Fintype P] [Fintype R]
    (y : P → ℝ) (M : A → P → R → ℝ) (a : A) (q : R → ℝ) : ℝ :=
  ∑ r, q r * ∑ p, y p * M a p r

/-- A pure least mean is the least of all its randomised means.  This is the
linear-objective argument: a law over `R` cannot improve the robot's minimum. -/
theorem blindRow_isLeast_laws {A P R : Type} [Fintype A] [Fintype P] [Fintype R] [Nonempty R]
    (y : P → ℝ) (M : A → P → R → ℝ) (a : A) :
    IsLeast {x : ℝ | ∃ q : R → ℝ, IsLaw q ∧ x = blindLawRow y M a q} (blindRow y M a) := by
  classical
  obtain ⟨r, hr⟩ := (blindRow_spec y M a).2
  constructor
  · refine ⟨Pi.single r 1, point_law r, ?_⟩
    simp only [blindLawRow, hr]
    symm
    rw [Finset.sum_eq_single r (fun c _ hc => by simp [hc])
      (fun hb => absurd (mem_univ r) hb), Pi.single_eq_same, one_mul]
  · rintro x ⟨q, hq, rfl⟩
    exact le_mean hq (fun r => (blindRow_spec y M a).1 r)

/-- The infimum over robot laws is attained by a pure action. -/
theorem blindRow_eq_sInf_laws {A P R : Type} [Fintype A] [Fintype P] [Fintype R] [Nonempty R]
    (y : P → ℝ) (M : A → P → R → ℝ) (a : A) :
    sInf {x : ℝ | ∃ q : R → ℝ, IsLaw q ∧ x = blindLawRow y M a q} = blindRow y M a :=
  (blindRow_isLeast_laws y M a).csInf_eq

/-- The blind reading with an arbitrary law over the robot's actions. -/
noncomputable def blindLawBest {A P R : Type} [Fintype A] [Nonempty A] [Fintype P] [Fintype R]
    [Nonempty R] (y : P → ℝ) (M : A → P → R → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun a =>
    sInf {x : ℝ | ∃ q : R → ℝ, IsLaw q ∧ x = blindLawRow y M a q}

/-- Randomising the robot does not change the blind reading. -/
theorem blindLawBest_eq {A P R : Type} [Fintype A] [Nonempty A] [Fintype P] [Fintype R]
    [Nonempty R] (y : P → ℝ) (M : A → P → R → ℝ) :
    blindLawBest y M = blindBest y M := by
  simp only [blindLawBest, blindBest, blindRow_eq_sInf_laws]

/-- The law-over-`R` version as a three-sided reading. -/
noncomputable def cautiousBlindLaw (β : Belief) : TrioReading :=
  fun _ P _ _ _ _ _ _ _ M => blindLawBest (β P) M

/-- Pointwise, the law-over-`R` and pure-action readings agree. -/
theorem cautiousBlindLaw_apply (β : Belief) {A P R : Type} [Fintype A] [Nonempty A]
    [Fintype P] [Nonempty P] [Fintype R] [Nonempty R] (M : A → P → R → ℝ) :
    cautiousBlindLaw β A P R M = cautiousBlind β A P R M := by
  exact blindLawBest_eq (β P) M

/-- Robot options may be restricted only by a map independent of the people's
action.  This is the blind analogue of `TrioRobot`. -/
def TrioRobotBlind (f : TrioReading) : Prop :=
  ∀ (A P R R' : Type) [Fintype A] [Nonempty A] [Fintype P] [Nonempty P]
    [Fintype R] [Nonempty R] [Fintype R'] [Nonempty R'] (j : R' → R)
    (M : A → P → R → ℝ), TrioChances M →
      f A P R M ≤ f A P R' (fun a p r => M a p (j r))

/-- One fixed pure reply, not a reply depending on `p`, is enough for a blind
robot.  This is the strong form needed for the characterisation below. -/
def TrioReplyBlind (f : TrioReading) : Prop :=
  ∀ (P R : Type) [Fintype P] [Nonempty P] [Fintype R] [Nonempty R] (M : P → R → ℝ),
    (∀ p r, 0 ≤ M p r ∧ M p r ≤ 1) →
      ∃ r : R, f Unit P Unit (fun _ p _ => M p r) ≤ f Unit P R (fun _ => M)

/-- With no robot choice, the row minimum is just its sole weighted mean. -/
theorem blindRow_unit_right {A P : Type} [Fintype A] [Fintype P]
    (y : P → ℝ) (M : A → P → Unit → ℝ) (a : A) :
    blindRow y M a = ∑ p, y p * M a p () := by
  obtain ⟨r, hr⟩ := (blindRow_spec y M a).2
  cases r
  exact hr

/-- With one own option, the outer maximum is just that option's row. -/
theorem blindBest_unit_left {P R : Type} [Fintype P] [Fintype R] [Nonempty R]
    (y : P → ℝ) (M : Unit → P → R → ℝ) :
    blindBest y M = blindRow y M () := by
  obtain ⟨a, ha⟩ := (blindBest_spec y M).2
  cases a
  exact ha

/-- The blind reading obeys robot restrictions that do not depend on `p`. -/
theorem cautiousBlind_robotBlind (β : Belief) : TrioRobotBlind (cautiousBlind β) := by
  intro A P R R' _ _ _ _ _ _ _ _ j M _
  change blindBest (β P) M ≤ blindBest (β P) (fun a p r => M a p (j r))
  obtain ⟨a, ha⟩ := (blindBest_spec (β P) M).2
  refine ha.trans_le ?_
  refine (show blindRow (β P) M a ≤
    blindRow (β P) (fun a p r => M a p (j r)) a from ?_).trans
      ((blindBest_spec (β P) (fun a p r => M a p (j r))).1 a)
  unfold blindRow
  apply le_inf'
  intro r' _
  exact inf'_le _ (mem_univ (j r'))

/-- The blind reading has a constant pure reply attaining its minimum. -/
theorem cautiousBlind_replyBlind {β : Belief} (_hβ : β.Ok) :
    TrioReplyBlind (cautiousBlind β) := by
  intro P R _ _ _ _ M _
  obtain ⟨r, _, hr⟩ := exists_mem_eq_inf' (univ_nonempty (α := R))
    (fun r => ∑ p, β P p * M p r)
  refine ⟨r, ?_⟩
  change blindBest (β P) (fun (_ : Unit) p (_ : Unit) => M p r) ≤
    blindBest (β P) (fun (_ : Unit) p r => M p r)
  rw [blindBest_unit_left, blindBest_unit_left, blindRow_unit_right]
  exact hr.ge

/-- Weighted means and their finite minima are monotone for nonnegative weights. -/
theorem blindRow_mono {A P R : Type} [Fintype A] [Fintype P] [Fintype R] [Nonempty R]
    {y : P → ℝ} (hy : ∀ p, 0 ≤ y p) {M N : A → P → R → ℝ}
    (h : ∀ a p r, M a p r ≤ N a p r) (a : A) :
    blindRow y M a ≤ blindRow y N a := by
  unfold blindRow
  apply le_inf'
  intro r _
  exact (inf'_le (fun r => ∑ p, y p * M a p r) (mem_univ r)).trans
    (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h a p r) (hy p))

/-- The outer maximum preserves monotonicity as well. -/
theorem blindBest_mono {A P R : Type} [Fintype A] [Nonempty A] [Fintype P] [Fintype R]
    [Nonempty R] {y : P → ℝ} (hy : ∀ p, 0 ≤ y p) {M N : A → P → R → ℝ}
    (h : ∀ a p r, M a p r ≤ N a p r) :
    blindBest y M ≤ blindBest y N := by
  obtain ⟨a, ha⟩ := (blindBest_spec y M).2
  exact ha.trans_le ((blindRow_mono hy h a).trans ((blindBest_spec y N).1 a))

/-- A sure chance counts as itself. -/
theorem cautiousBlind_sure {β : Belief} (hβ : β.Ok) : TrioSure (cautiousBlind β) := by
  intro A P R _ _ _ _ _ _ c _ _
  change blindBest (β P) (fun _ _ _ => c) = c
  obtain ⟨a, ha⟩ := (blindBest_spec (β P) (fun (_ : A) (_ : P) (_ : R) => c)).2
  rw [ha]
  unfold blindRow
  rw [inf'_const, ← sum_mul, (hβ P).2, one_mul]

/-- Higher chances never lower the blind reading. -/
theorem cautiousBlind_rise {β : Belief} (hβ : β.Ok) : TrioRise (cautiousBlind β) := by
  intro A P R _ _ _ _ _ _ M N _ _ h
  exact blindBest_mono (fun p => (hβ P).1 p) h

/-- Restricting the person's options cannot help. -/
theorem cautiousBlind_own (β : Belief) : TrioOwn (cautiousBlind β) := by
  intro A A' P R _ _ _ _ _ _ _ _ i M _
  change blindBest (β P) (fun a p r => M (i a) p r) ≤ blindBest (β P) M
  obtain ⟨a, ha⟩ := (blindBest_spec (β P) (fun a p r => M (i a) p r)).2
  exact ha.trans_le ((blindBest_spec (β P) M).1 (i a))

/-- One own option attains the outer maximum. -/
theorem cautiousBlind_shown (β : Belief) : TrioShown (cautiousBlind β) := by
  intro A P R _ _ _ _ _ _ M _
  obtain ⟨a, ha⟩ := (blindBest_spec (β P) M).2
  refine ⟨a, ?_⟩
  change blindBest (β P) M ≤ blindBest (β P) (fun (_ : Unit) p r => M a p r)
  rw [ha, blindBest_unit_left]
  unfold blindRow
  exact le_rfl

/-- Exclusive chances add when both the person and robot have one option. -/
theorem cautiousBlind_adds (β : Belief) : TrioAdds (cautiousBlind β) := by
  intro P _ _ r r' _ _ _
  change blindBest (β P) (fun (_ : Unit) p (_ : Unit) => r p + r' p) =
    blindBest (β P) (fun (_ : Unit) p (_ : Unit) => r p) +
      blindBest (β P) (fun (_ : Unit) p (_ : Unit) => r' p)
  rw [blindBest_unit_left, blindBest_unit_left, blindBest_unit_left,
    blindRow_unit_right, blindRow_unit_right, blindRow_unit_right]
  simp only [mul_add, sum_add_distrib]

/-- The blind reading has the seven axioms in its corrected list. -/
theorem cautiousBlind_axioms {β : Belief} (hβ : β.Ok) :
    TrioSure (cautiousBlind β) ∧ TrioRise (cautiousBlind β) ∧
      TrioOwn (cautiousBlind β) ∧ TrioShown (cautiousBlind β) ∧
      TrioRobotBlind (cautiousBlind β) ∧ TrioReplyBlind (cautiousBlind β) ∧
      TrioAdds (cautiousBlind β) :=
  ⟨cautiousBlind_sure hβ, cautiousBlind_rise hβ, cautiousBlind_own β,
    cautiousBlind_shown β, cautiousBlind_robotBlind β,
    cautiousBlind_replyBlind hβ, cautiousBlind_adds β⟩

/-- **Characterisation of the blind reading.**  The ordinary four axioms and
additivity determine the belief; a `p`-independent robot restriction and a
constant pure reply determine the minimum outside the mean. -/
theorem cautiousBlind_iff (f : TrioReading) :
    (TrioSure f ∧ TrioRise f ∧ TrioOwn f ∧ TrioShown f ∧
      TrioRobotBlind f ∧ TrioReplyBlind f ∧ TrioAdds f) ↔
    ∃ β : Belief, β.Ok ∧
      ∀ (A P R : Type) [Fintype A] [Nonempty A] [Fintype P] [Nonempty P]
        [Fintype R] [Nonempty R] (M : A → P → R → ℝ), TrioChances M →
        f A P R M = cautiousBlind β A P R M := by
  classical
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have key := fun (P : Type) [Fintype P] [Nonempty P] =>
      mean_of_adds (φ := fun r : P → ℝ => f Unit P Unit fun _ p _ => r p)
        (h1 Unit P Unit 0 le_rfl zero_le_one)
        (h1 Unit P Unit 1 zero_le_one le_rfl)
        (fun r r' h h' hrr => h2 Unit P Unit _ _
          (fun _ p _ => h p) (fun _ p _ => h' p) (fun _ p _ => hrr p)) (h7 P)
    let β : Belief := fun P _ _ p => f Unit P Unit fun _ q _ =>
      (Pi.single p 1 : P → ℝ) q
    refine ⟨β, ?_, ?_⟩
    · intro P _ _
      simpa [β] using (key P).1
    · intro A P R _ _ _ _ _ _ M hM
      change f A P R M = blindBest (β P) M
      apply le_antisymm
      · obtain ⟨a, ha⟩ := h4 A P R M hM
        refine ha.trans ?_
        refine (show f Unit P R (fun _ p r => M a p r) ≤ blindRow (β P) M a from ?_).trans
          ((blindBest_spec (β P) M).1 a)
        unfold blindRow
        apply le_inf'
        intro r _
        have hr := h5 Unit P R Unit (fun _ => r)
          (fun (_ : Unit) p r => M a p r) (fun _ => hM a)
        refine hr.trans_eq ?_
        simpa [β] using (key P).2 (fun p => M a p r) (fun p => hM a p r)
      · obtain ⟨a, ha⟩ := (blindBest_spec (β P) M).2
        rw [ha]
        obtain ⟨r, hr⟩ := h6 P R (M a) (hM a)
        have hown := h3 A Unit P R (fun _ => a) M hM
        refine (show blindRow (β P) M a ≤
          f Unit P Unit (fun _ p _ => M a p r) from ?_).trans (hr.trans hown)
        refine ((blindRow_spec (β P) M a).1 r).trans_eq ?_
        simpa [β] using ((key P).2 (fun p => M a p r) (fun p => hM a p r)).symm
  · rintro ⟨β, hβ, h⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := cautiousBlind_axioms hβ
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A P R _ _ _ _ _ _ c h0 h1
      rw [h A P R _ (fun _ _ _ => ⟨h0, h1⟩)]
      exact g1 A P R c h0 h1
    · intro A P R _ _ _ _ _ _ M N hM hN hMN
      rw [h A P R M hM, h A P R N hN]
      exact g2 A P R M N hM hN hMN
    · intro A A' P R _ _ _ _ _ _ _ _ i M hM
      rw [h A P R M hM, h A' P R (fun a p r => M (i a) p r)
        (fun a p r => hM (i a) p r)]
      exact g3 A A' P R i M hM
    · intro A P R _ _ _ _ _ _ M hM
      obtain ⟨a, ha⟩ := g4 A P R M hM
      refine ⟨a, ?_⟩
      rw [h A P R M hM, h Unit P R (fun _ p r => M a p r) (fun _ => hM a)]
      exact ha
    · intro A P R R' _ _ _ _ _ _ _ _ j M hM
      rw [h A P R M hM, h A P R' (fun a p r => M a p (j r))
        (fun a p r => hM a p (j r))]
      exact g5 A P R R' j M hM
    · intro P R _ _ _ _ M hM
      obtain ⟨r, hr⟩ := g6 P R M hM
      refine ⟨r, ?_⟩
      rw [h Unit P Unit (fun _ p _ => M p r) (fun _ p _ => hM p r),
        h Unit P R _ (fun _ => hM)]
      exact hr
    · intro P _ _ r r' h0 h0' h1
      rw [h Unit P Unit _ (fun _ p _ => ⟨add_nonneg (h0 p) (h0' p), h1 p⟩),
        h Unit P Unit _ (fun _ p _ => ⟨h0 p, by linarith [h1 p, h0' p]⟩),
        h Unit P Unit _ (fun _ p _ => ⟨h0' p, by linarith [h1 p, h0 p]⟩)]
      exact g7 P r r' h0 h0' h1

/-- A constant-reply axiom implies the original, possibly `p`-dependent,
reply axiom. -/
theorem TrioReplyBlind.toTrioReply {f : TrioReading} (h : TrioReplyBlind f) : TrioReply f := by
  intro P R _ _ _ _ M hM
  obtain ⟨r, hr⟩ := h P R M hM
  exact ⟨fun _ => r, hr⟩

/-- In particular, the blind reading satisfies the existing `TrioReply`. -/
theorem cautiousBlind_reply {β : Belief} (hβ : β.Ok) : TrioReply (cautiousBlind β) :=
  TrioReplyBlind.toTrioReply (cautiousBlind_replyBlind hβ)

/-- Moving the minimum inside the weighted mean lowers the row value. -/
theorem cautiousMean_le_blindRow {β : Belief} (hβ : β.Ok) {A P R : Type}
    [Fintype A] [Nonempty A] [Fintype P] [Nonempty P] [Fintype R] [Nonempty R]
    (M : A → P → R → ℝ) (a : A) :
    (∑ p, β P p * (univ.inf' univ_nonempty fun r => M a p r)) ≤
      blindRow (β P) M a := by
  obtain ⟨r, hr⟩ := (blindRow_spec (β P) M a).2
  rw [hr]
  exact sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left ((least_spec M a p).1 r) ((hβ P).1 p)

/-- The seeing robot is at least as good at preventing as the blind robot:
`cautious β M ≤ cautiousBlind β M`.  The reverse inequality requested in the
task is false in general, as the Boolean example below shows. -/
theorem cautious_le_cautiousBlind {β : Belief} (hβ : β.Ok) {A P R : Type}
    [Fintype A] [Nonempty A] [Fintype P] [Nonempty P] [Fintype R] [Nonempty R]
    (M : A → P → R → ℝ) :
    cautious β A P R M ≤ cautiousBlind β A P R M := by
  unfold cautiousBlind cautious cautiousMean bestMean blindBest
  apply Finset.sup'_mono_fun
  intro a _
  exact cautiousMean_le_blindRow hβ M a

/-- The uniform belief on every finite nonempty type. -/
noncomputable def uniformBelief : Belief := fun B _ _ _ => 1 / Fintype.card B

/-- The uniform belief is a valid belief. -/
theorem uniformBelief_ok : uniformBelief.Ok := fun B _ _ => by
  refine ⟨fun _ => by unfold uniformBelief; positivity, ?_⟩
  have h : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [uniformBelief, h]

/-- A matching table: the chance is zero exactly when the robot matches the
other person's Boolean action. -/
def matchingTable (p r : Bool) : ℝ := if p = r then 0 else 1

/-- Every fixed pure robot action has mean `1/2` under the uniform belief. -/
theorem matchingTable_blind :
    cautiousBlind uniformBelief Unit Bool Bool
      (fun _ p r => matchingTable p r) = 1 / 2 := by
  norm_num [cautiousBlind, blindBest, blindRow, uniformBelief, matchingTable,
    Fintype.univ_bool, Fintype.univ_unit, Finset.inf'_insert, Finset.sup'_insert]

/-- A restriction that may match each `p` makes the table identically zero. -/
theorem matchingTable_blind_restricted :
    cautiousBlind uniformBelief Unit Bool Unit
      (fun _ p _ => matchingTable p p) = 0 := by
  norm_num [cautiousBlind, blindBest, blindRow, uniformBelief, matchingTable,
    Fintype.univ_bool, Fintype.univ_unit, Finset.inf'_insert, Finset.sup'_insert]

/-- The seeing robot can match `p`, so the existing cautious value is zero. -/
theorem matchingTable_cautious :
    cautious uniformBelief Unit Bool Bool
      (fun _ p r => matchingTable p r) = 0 := by
  norm_num [cautious, cautiousMean, bestMean, otherMix, uniformBelief,
    matchingTable, Fintype.univ_bool, Fintype.univ_unit,
    Finset.inf'_insert, Finset.sup'_insert]

/-- `TrioRobot` fails for the blind reading: its `p`-dependent restriction
lowers the value from `1/2` to `0`. -/
theorem not_trioRobot_cautiousBlind_uniform :
    ¬ TrioRobot (cautiousBlind uniformBelief) := by
  intro h
  have H := h Unit Bool Bool Unit (fun p _ => p)
    (fun _ p r => matchingTable p r) (by
      intro a p r
      dsimp only [matchingTable]
      split_ifs <;> norm_num)
  rw [matchingTable_blind, matchingTable_blind_restricted] at H
  norm_num at H

/-- The requested reverse comparison is false on this explicit table. -/
theorem matchingTable_not_le :
    ¬ cautiousBlind uniformBelief Unit Bool Bool
        (fun _ p r => matchingTable p r) ≤
      cautious uniformBelief Unit Bool Bool
        (fun _ p r => matchingTable p r) := by
  rw [matchingTable_blind, matchingTable_cautious]
  norm_num

/-- There is a valid belief for which the existing robot axiom fails. -/
theorem exists_okBelief_not_trioRobot_cautiousBlind :
    ∃ β : Belief, β.Ok ∧ ¬ TrioRobot (cautiousBlind β) :=
  ⟨uniformBelief, uniformBelief_ok, not_trioRobot_cautiousBlind_uniform⟩

/-! ## Basic facts and reductions -/

section More

variable {A P R : Type} [Fintype A] [Nonempty A] [Fintype P] [Nonempty P]
  [Fintype R] [Nonempty R]

/-- A constant table has its constant as its blind cautious value. -/
theorem cautiousBlind_const {β : Belief} (hβ : β.Ok) (c : ℝ) :
    cautiousBlind β A P R (fun _ _ _ => c) = c := by
  have hrow : ∀ a : A, blindRow (A := A) (P := P) (R := R) (β P) (fun _ _ _ => c) a = c := by
    intro a
    obtain ⟨r, hr⟩ := (blindRow_spec (A := A) (P := P) (R := R) (β P) (fun _ _ _ => c) a).2
    rw [hr, ← Finset.sum_mul, (hβ P).2, one_mul]
  unfold cautiousBlind blindBest
  simp only [hrow]
  exact Finset.sup'_const (s := (Finset.univ : Finset A)) (H := Finset.univ_nonempty) c

/-- The blind cautious reading is monotone in every entry of the table. -/
theorem cautiousBlind_mono {β : Belief} (hβ : β.Ok) {M N : A → P → R → ℝ}
    (h : ∀ a p r, M a p r ≤ N a p r) :
    cautiousBlind β A P R M ≤ cautiousBlind β A P R N := by
  unfold cautiousBlind blindBest
  apply Finset.sup'_mono_fun
  intro a _
  obtain ⟨r, hr⟩ := (blindRow_spec (β P) N a).2
  rw [hr]
  exact ((blindRow_spec (β P) M a).1 r).trans
    (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h a p r) ((hβ P).1 p))

/-- On a table of chances, the blind cautious value lies between zero and one. -/
theorem cautiousBlind_bounds {β : Belief} (hβ : β.Ok) {M : A → P → R → ℝ}
    (hM : TrioChances M) :
    0 ≤ cautiousBlind β A P R M ∧ cautiousBlind β A P R M ≤ 1 := by
  have h0 := cautiousBlind_mono (A := A) (P := P) (R := R) hβ
    (M := fun _ _ _ => (0 : ℝ)) (N := M) (fun a p r => (hM a p r).1)
  have h1 := cautiousBlind_mono (A := A) (P := P) (R := R) hβ
    (M := M) (N := fun _ _ _ => (1 : ℝ)) (fun a p r => (hM a p r).2)
  rw [cautiousBlind_const (A := A) (P := P) (R := R) hβ 0] at h0
  rw [cautiousBlind_const (A := A) (P := P) (R := R) hβ 1] at h1
  exact ⟨h0, h1⟩

/-- If the robot has only one action up to equality, the blind reading is the
believed reading at any chosen robot action `r₀`. -/
theorem cautiousBlind_of_subsingleton [Subsingleton R] (β : Belief)
    (M : A → P → R → ℝ) (r₀ : R) :
    cautiousBlind β A P R M = believed β A P (fun a p => M a p r₀) := by
  have hrow : ∀ a, blindRow (β P) M a = ∑ p, β P p * M a p r₀ := by
    intro a
    apply le_antisymm
    · exact (blindRow_spec (β P) M a).1 r₀
    · obtain ⟨r, hr⟩ := (blindRow_spec (β P) M a).2
      rw [hr]
      have h : r = r₀ := Subsingleton.elim _ _
      subst r
      exact le_rfl
  unfold cautiousBlind blindBest believed bestMean otherMix
  congr 1
  funext a
  exact hrow a

/-- If the robot has no choice, the blind cautious reading is the reading for
a belief about the other people. -/
theorem cautiousBlind_no_robot (β : Belief) {A P : Type} [Fintype A] [Nonempty A]
    [Fintype P] [Nonempty P] (M : A → P → ℝ) :
    cautiousBlind β A P Unit (fun a p _ => M a p) = believed β A P M := by
  simpa using cautiousBlind_of_subsingleton (A := A) (P := P) (R := Unit) β
    (fun a p _ => M a p) ()

/-- If there are no other people who have a choice, the blind reading is what
the person can make sure of against the robot. -/
theorem cautiousBlind_no_people {β : Belief} (hβ : β.Ok) {A R : Type}
    [Fintype A] [Nonempty A] [Fintype R] [Nonempty R] (M : A → R → ℝ) :
    cautiousBlind β A Unit R (fun a _ r => M a r) = sureShown M := by
  have h := (hβ Unit).2
  simp only [Fintype.sum_unique] at h
  unfold cautiousBlind blindBest blindRow sureShown
  congr 1
  funext a
  simp only [Fintype.sum_unique]
  rw [show β Unit default = 1 from h]
  simp only [one_mul]

/-- With one own option, the blind reading is that option's row. -/
theorem cautiousBlind_unit_left (β : Belief) {P R : Type} [Fintype P] [Nonempty P]
    [Fintype R] [Nonempty R] (M : Unit → P → R → ℝ) :
    cautiousBlind β Unit P R M = blindRow (β P) M () := by
  show blindBest (β P) M = blindRow (β P) M ()
  obtain ⟨a, ha⟩ := (blindBest_spec (β P) M).2
  rw [Subsingleton.elim a ()] at ha
  exact ha

end More

end SafeAgents.Others.Blind

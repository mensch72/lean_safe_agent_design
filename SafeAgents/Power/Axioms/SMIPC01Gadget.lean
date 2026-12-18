import SafeAgents.Power.Axioms.SMFirstIP

/-!
# A timed gadget that realises every profile in `[0, 1]ⁿ` with a positive entry

The realisation step of the repairs with (C01) of the first theorems of the level I on the
SemiMarkov domain (`notes/phase-a-g-semimarkov.md`, Section 3.3; step Y6 of its Section 6): for a
capability object `C` with the form `SMGACForm` of the level C (`smFirstTheoremGACEnd`), every
point `p ∈ [0, 1]ⁿ` with a positive entry is the profile of the capabilities of a counted human
at a start state of an admissible timed situation (`SMIPC01.realise`).

The situation (`SMIPC01.sit`) has the world model of the two-level gadgets of
`SafeAgents/Power/Axioms/SMGadgets.lean` over the branches `b : Fin n → Bool`, with the
specification `SMIPC01.spec q D`: the event at `root` has the duration 0 and ends at `mid b`
with the probability `∏ₖ (b k ? q k : 1 − q k)` (independent coins of the biases `q k`); the
event at `mid b` has the duration `D` and ends at `goal b` surely.  The counted human has the
goals `j : Fin n`, listed in the order of `Fin n`; the goal `j` of a positive entry
(`pos j`) is the set of the states `mid b` with `b j`, and of every state `goal b` and `dead b`;
the goal of an entry 0 is empty.  So the goal `j` of a positive entry is hit at the time 0 with
the probability `q j` and at the time `D` otherwise: with `c = a^D` and `q j = (y j − c)/(1 − c)`
the form gives `f(C) = q j + (1 − q j) c = y j`, whatever `y j ∈ (c, 1]`.

* `SMIPC01.record`, `SMIPC01.sit`: the record with the goals `Fin n` and given targets, and the
  timed situation over the world model of a gadget; `SMIPC01.sit_adm`: admissible where some goal
  contains every state `goal b` and `dead b` (`SMIPC01.weakCoverage`).
* `SMIPC01.coins`, `SMIPC01.sum_coins`, `SMIPC01.sum_coins_ind`: the law of the coins.
* `SMIPC01.expect_hitTimeLaw_root`: the expectation over the hitting time of a goal at `root`.
* `SMIPC01.realise`: the realisation.
-/

namespace SafeAgents

namespace SMIPC01

open SMGadget Finset

/-! ### The record and the situation -/

section Sit

variable {ι : Type}

/-- **The record of the humans**: the robot is `robot`, the relevant human `human`; every mover
has the listed goals `j : Fin n` (in the order of `Fin n`) with the targets `tgt` and the volume
1; no believed behaviour is charged (there are no player events); every weight is 1.

* `ι`: the type of the branches (implicit)
* `n`: the number of goals
* `tgt`: the target of each goal

The result is the record over ℝ. -/
noncomputable def record (n : ℕ) (tgt : Fin n → St ι → Bool) :
    HumanModel sig (GoalSet (Fin n) (Fin n) (St ι) ℝ) (Fin n) (St ι) ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => [Mv.human]
  goals := fun _ => GoalSet.listed (List.finRange n) tgt fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

variable [Fintype ι] [DecidableEq ι]

/-- **The timed situation**: the world model `world s` of a gadget, the record `record n tgt`, the
robot `robot`, the human `human`; every state is a start state; the times `s.time` and
`s.etime`; the profile plays `()`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification of the gadget
* `n`: the number of goals
* `tgt`: the target of each goal

The result is the timed situation over ℝ. -/
@[reducible] noncomputable def sit (s : Spec ι) (n : ℕ) (tgt : Fin n → St ι → Bool) :
    TimedSit ℝ where
  S := sig
  X := St ι
  Γ := Fin n
  decX := inferInstance
  W := world s
  H := record n tgt
  r := Mv.robot
  humans := [Mv.human]
  start := fun _ => true
  π := fun _ _ => FinDist.pure ()
  t := s.time
  τ := s.etime

omit [DecidableEq ι] in
/-- The record is well formed.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `n`: the number of goals
* `tgt`: the targets

The result is `(record n tgt).WF (world s).toEventGameForm GoalSet.toGoalFamily`. -/
theorem recordWF (s : Spec ι) (n : ℕ) (tgt : Fin n → St ι → Bool) :
    (record n tgt).WF (world s).toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [record, sig]
  relevant_nodup := by intro _; simp [record]
  relevant_believed := by
    intro _ i hi
    simp [record] at hi
    subst hi
    simp [believed, record, sig]
  joint_isPolicy := by
    refine ⟨fun e he => ?_, fun s p _ hg => ?_⟩
    · simp [believed, record, sig] at he
    · simp [believed, record, sig] at hg
  cond_isPolicy := by
    intro _ _ _ _ _ _ _
    refine ⟨fun e he => ?_, fun s p _ hg => ?_⟩
    · simp [believed, record, sig] at he
    · simp [believed, record, sig] at hg

omit [Fintype ι] [DecidableEq ι] in
/-- The goal sets of every mover are well formed.

* `ι`: the type of the branches (implicit)
* `n`: the number of goals
* `tgt`: the targets
* `h`: the mover

The result is `((record n tgt).goals h).WF`. -/
theorem goals_wf (n : ℕ) (tgt : Fin n → St ι → Bool) (h : Mv) :
    ((record n tgt).goals h).WF where
  volume_pos := by intro _ _; simp [record, GoalSet.listed]
  aims_reach := by intro _ _ _ _; simp [record, GoalSet.listed]
  aims_waypoints := by intro _ _ _ hm; simp [record, GoalSet.listed] at hm

/-- The situation meets the clauses of the SemiMarkov domain, for a specification that meets its
laws.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `n`: the number of goals (implicit)
* `tgt`: the targets (implicit)
* `hs`: the laws of `s`

The result is `IsSemiMarkov` of the world model, the record, the robot, the humans and the start
states of `sit s n tgt`. -/
theorem isSemiMarkov {s : Spec ι} {n : ℕ} {tgt : Fin n → St ι → Bool} (hs : s.WF) :
    IsSemiMarkov (sit s n tgt).W (sit s n tgt).H (sit s n tgt).r (sit s n tgt).humans
      (sit s n tgt).start where
  gameWF := gameWF hs
  dataWF := ⟨recordWF s n tgt, fun h _ => goals_wf n tgt h⟩
  flat := by intro _ h hh g _; simp [sit, record, GoalSet.listed]
  posWeights := by intro _ _ _; simp [sit, record]
  robot := by intro i; cases i <;> simp [sit, record]
  relevant_eq := by intro _; rfl
  listed := by intro h _; exact ⟨_, _, _, rfl⟩
  reach := by intro h _ g _; exact ⟨_, rfl⟩
  starts := ⟨fun _ _ _ => rfl, fun _ _ hw => by simp [sit, world] at hw⟩
  sub := fun _ _ hw => by simp [sit, world] at hw

/-- The profile of the situation is a policy.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `n`: the number of goals
* `tgt`: the targets

The result is `(sit s n tgt).π.IsPolicy`. -/
theorem isPolicy (s : Spec ι) (n : ℕ) (tgt : Fin n → St ι → Bool) :
    (sit s n tgt).π.IsPolicy := by
  refine ⟨fun e b a _ => ?_, fun e b _ => ?_⟩
  · exact List.mem_singleton.2 rfl
  · exact FinDist.isProb_pure _

/-- The capability of the record is the goal-attainment capability under `pol`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `n`: the number of goals
* `tgt`: the targets
* `w`: the weights of the moves
* `h`: the mover
* `cont`: the continuation values
* `g`: the goal
* `x`: the state

The result is the equality of `(sit s n tgt).H.cap` with `gac` of `tgt g` under `pol`. -/
theorem cap_eq (s : Spec ι) (n : ℕ) (tgt : Fin n → St ι → Bool) (w : Move sig (St ι) → ℝ)
    (h : Mv) (cont : St ι → ℕ → ℝ) (g : Fin n) (x : St ι) :
    (sit s n tgt).H.cap (sit s n tgt).W.toEventGameForm w (sit s n tgt).π h cont g x =
      (world s).gac w pol (tgt g) (fun y => cont y 0) x := rfl

omit [DecidableEq ι] in
/-- The goal-attainment capability with the weight 1 of a goal that contains `goal j` and
`dead j` is 1 at `mid j`: both moves from `mid j` hit it.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `g`: the target
* `j`: the branch
* `hg`: `g` contains `goal j` and `dead j`

The result is `(world s).gacBelow (fun _ => 1) pol g (fun _ => 0) (mid j) = 1`. -/
theorem gacBelow_mid (s : Spec ι) (g : St ι → Bool) (j : ι)
    (hg : g (St.goal j) = true ∧ g (St.dead j) = true) :
    (world s).gacBelow (fun _ => 1) pol g (fun _ => 0) (St.mid j) = 1 := by
  rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s), EventGameForm.moveLawAt,
    FinDist.expect_reweight, expect_moveLaw_mid]
  have hT : (world s).isTerminal (St.mid j) = false := rfl
  have h1 : (world s).hit g (mGoal j) = true := by
    simp [EventGameForm.hit, mGoal, world, hg.1]
  have h2 : (world s).hit g (mDead j) = true := by
    simp [EventGameForm.hit, mDead, world, hg.2]
  simp only [hT, h1, h2, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, zero_add]
  ring

/-- **Weak coverage**: a goal that contains every state `goal b` and `dead b` has the capability
1 with the weight 1 at every state that it does not contain, and so a positive one everywhere.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `n`: the number of goals (implicit)
* `tgt`: the targets (implicit)
* `hs`: the laws of `s`
* `j₀`: the goal
* `hj₀`: `tgt j₀` contains every state `goal b` and `dead b`

The result is `WeakCoverage` of `sit s n tgt` at its start states. -/
theorem weakCoverage {s : Spec ι} {n : ℕ} {tgt : Fin n → St ι → Bool} (hs : s.WF) (j₀ : Fin n)
    (hj₀ : ∀ b, tgt j₀ (St.goal b) = true ∧ tgt j₀ (St.dead b) = true) :
    WeakCoverage (sit s n tgt).W (sit s n tgt).H (sit s n tgt).π (sit s n tgt).humans
      (sit s n tgt).start := by
  intro h _ x _
  refine ⟨j₀, (List.mem_finRange j₀ : j₀ ∈ List.finRange n), ?_⟩
  rw [cap_eq, EventGameForm.gac]
  cases x with
  | root =>
    by_cases hr : tgt j₀ St.root = true
    · simp [hr]
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s), EventGameForm.moveLawAt,
        FinDist.expect_reweight, expect_moveLaw_root]
      have hT : (world s).isTerminal St.root = false := rfl
      have hv : ∀ b, (if (world s).hit (tgt j₀) (mRoot b) = true then (1 : ℝ) else
          (world s).gacBelow (fun _ => 1) pol (tgt j₀) (fun _ => 0) (mRoot b).dst) = 1 := by
        intro b
        split_ifs
        · rfl
        · exact gacBelow_mid s (tgt j₀) b (hj₀ b)
      simp only [hT, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, zero_add, hv,
        hs.p_sum]
      norm_num
  | mid b =>
    by_cases hm : tgt j₀ (St.mid b) = true
    · simp [hm]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      rw [gacBelow_mid s (tgt j₀) b (hj₀ b)]
      norm_num
  | goal b => simp [(hj₀ b).1]
  | dead b => simp [(hj₀ b).2]

/-- **The situation is a member of the timed part of the SemiMarkov domain**, for a specification
that meets its laws and targets of which one contains every state `goal b` and `dead b`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `n`: the number of goals (implicit)
* `tgt`: the targets (implicit)
* `hs`: the laws of `s`
* `j₀`: the goal
* `hj₀`: `tgt j₀` contains every state `goal b` and `dead b`

The result is `(sit s n tgt).Adm`. -/
theorem sit_adm {s : Spec ι} {n : ℕ} {tgt : Fin n → St ι → Bool} (hs : s.WF) (j₀ : Fin n)
    (hj₀ : ∀ b, tgt j₀ (St.goal b) = true ∧ tgt j₀ (St.dead b) = true) : (sit s n tgt).Adm :=
  ⟨⟨isSemiMarkov hs, isPolicy s n tgt, weakCoverage hs j₀ hj₀⟩, timed hs⟩

/-- **The expectation over the hitting time of a goal at `root`**, for a target that does not
contain `root`: the branch `b` with the probability `s.p b`, then `goal b` with the probability
`s.q b` and `dead b` with the probability `1 − s.q b`; the hit is at `mid b`, at `goal b` or
`dead b`, or none.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `n`: the number of goals
* `tgt`: the targets
* `j`: the goal
* `hr`: `tgt j` does not contain `root`
* `F`: the integrand on the hitting times

The result is the expectation of `F` under `(sit s n tgt).hitTimeLaw human j root`, as a sum over
the branches. -/
theorem expect_hitTimeLaw_root (s : Spec ι) (n : ℕ) (tgt : Fin n → St ι → Bool) (j : Fin n)
    (hr : tgt j St.root = false) (F : Option ℝ → ℝ) :
    ((sit s n tgt).hitTimeLaw Mv.human j St.root).expect F =
      ∑ b, s.p b * (s.q b * F (if tgt j (St.mid b) then some s.d₀ else
          if tgt j (St.goal b) then some (s.d₀ + s.d b) else none) +
        (1 - s.q b) * F (if tgt j (St.mid b) then some s.d₀ else
          if tgt j (St.dead b) then some (s.d₀ + s.d b) else none)) := by
  rw [TimedSit.hitTimeLaw, FinDist.expect_map]
  show ((world s).pathLawFrom pol St.root).expect _ = _
  rw [expect_pathLaw_root]
  refine Finset.sum_congr rfl fun b _ => ?_
  have htg : (sit s n tgt).target Mv.human j = tgt j := rfl
  simp only [htg, smul_eq_mul]
  congr 2
  · congr 2
    by_cases hm : tgt j (St.mid b) = true
    · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mRoot, mGoal, world, hr, hm,
        Spec.time]
    · by_cases hg : tgt j (St.goal b) = true
      · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mRoot, mGoal, world, hr, hm, hg,
          Spec.time]
      · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mRoot, mGoal, world, hr, hm, hg]
  · congr 2
    by_cases hm : tgt j (St.mid b) = true
    · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mRoot, mDead, world, hr, hm,
        Spec.time]
    · by_cases hg : tgt j (St.dead b) = true
      · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mRoot, mDead, world, hr, hm, hg,
          Spec.time]
      · simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, mRoot, mDead, world, hr, hm, hg]

end Sit

/-! ### The coins and the realisation -/

/-- **the law of independent coins** of the biases `q`: the probability of the outcome `b`,
`∏ₖ (b k ? q k : 1 − q k)`.

* `n`: the number of coins (implicit)
* `q`: the bias of each coin, its probability of `true`
* `b`: the outcome

The result is the probability of `b`. -/
noncomputable def coins {n : ℕ} (q : Fin n → ℝ) (b : Fin n → Bool) : ℝ :=
  ∏ k, if b k then q k else 1 - q k

/-- The law of the coins is a probability.

* `n`: the number of coins (implicit)
* `q`: the biases

The result is `∑ b, coins q b = 1`. -/
theorem sum_coins {n : ℕ} (q : Fin n → ℝ) : ∑ b, coins q b = 1 := by
  unfold coins
  rw [← Fintype.prod_sum (fun k (x : Bool) => if x then q k else 1 - q k)]
  simp

/-- The coin `j` shows `true` with the probability `q j`.

* `n`: the number of coins (implicit)
* `q`: the biases
* `j`: the coin

The result is `∑ b, coins q b * (if b j then 1 else 0) = q j`. -/
theorem sum_coins_ind {n : ℕ} (q : Fin n → ℝ) (j : Fin n) :
    ∑ b, coins q b * (if b j then 1 else 0) = q j := by
  have hprod : ∀ b : Fin n → Bool, coins q b * (if b j then 1 else 0) =
      ∏ k, (if k = j then (if b k then q k else 0) else (if b k then q k else 1 - q k)) := by
    intro b
    unfold coins
    by_cases hb : b j = true
    · simp only [hb, ↓reduceIte, mul_one]
      refine Finset.prod_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · subst hk; simp [hb]
      · simp [hk]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, mul_zero]
      rw [eq_comm]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp [hb]
  simp only [hprod]
  rw [← Fintype.prod_sum (fun k (x : Bool) =>
    if k = j then (if x then q k else 0) else (if x then q k else 1 - q k))]
  simp only [Fintype.sum_bool, ↓reduceIte]
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- the biases are not negative and the probabilities of the coins are not negative.

* `n`: the number of coins (implicit)
* `q`: the biases (implicit)
* `hq`: every bias lies in `[0, 1]`
* `b`: the outcome

The result is `0 ≤ coins q b`. -/
theorem coins_nonneg {n : ℕ} {q : Fin n → ℝ} (hq : ∀ k, q k ∈ Set.Icc (0 : ℝ) 1)
    (b : Fin n → Bool) : 0 ≤ coins q b :=
  Finset.prod_nonneg fun k _ => by
    split_ifs
    · exact (hq k).1
    · exact sub_nonneg.2 (hq k).2

/-- **the specification of the gadget**: the event at `root` has the duration 0 and ends at
`mid b` with the probability `coins q b`; the event at `mid b` has the duration `D` and ends at
`goal b` surely.

* `n`: the number of coins (implicit)
* `q`: the biases
* `D`: the duration of the events at the states `mid b`

The result is the specification over the branches `Fin n → Bool`. -/
noncomputable def spec {n : ℕ} (q : Fin n → ℝ) (D : ℝ) : Spec (Fin n → Bool) :=
  ⟨0, coins q, fun _ => D, fun _ => 1⟩

/-- The specification meets its laws, for biases in `[0, 1]` and `D ≥ 0`.

* `n`: the number of coins (implicit)
* `q`: the biases (implicit)
* `D`: the duration (implicit)
* `hq`: every bias lies in `[0, 1]`
* `hD`: `0 ≤ D`

The result is `(spec q D).WF`. -/
theorem spec_wf {n : ℕ} {q : Fin n → ℝ} {D : ℝ} (hq : ∀ k, q k ∈ Set.Icc (0 : ℝ) 1)
    (hD : 0 ≤ D) : (spec q D).WF where
  d₀_nonneg := le_rfl
  p_nonneg := coins_nonneg hq
  p_sum := sum_coins q
  d_nonneg := fun _ => hD
  q_nonneg := fun _ => zero_le_one
  q_le_one := fun _ => le_rfl

/-- **the targets of the gadget**: for an entry marked positive (`pos j`), the states `mid b`
with `b j` and every state `goal b` and `dead b`; for the other entries, no state.

* `n`: the number of goals (implicit)
* `pos`: which entries are positive
* `j`: the goal
* `x`: the state

The result is whether `x` lies in the target of `j`. -/
def tgt {n : ℕ} (pos : Fin n → Bool) (j : Fin n) : St (Fin n → Bool) → Bool
  | .root => false
  | .mid b => pos j && b j
  | .goal _ => pos j
  | .dead _ => pos j

/-- **A positive lower bound below the positive entries**: for `y` on `[0, 1]` with a positive
entry, some `c ∈ (0, 1)` lies below every positive entry.

* `n`: the number of entries (implicit)
* `y`: the entries
* `hy`: every entry lies in `[0, 1]`
* `hpos`: some entry is positive

The result is the existence of such a `c`. -/
theorem exists_lower {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∃ j, 0 < y j) : ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ j, 0 < y j → c < y j := by
  classical
  obtain ⟨j₀, hj₀⟩ := hpos
  set S := Finset.univ.filter fun j => 0 < y j with hS
  have hne : S.Nonempty := ⟨j₀, by simp [hS, hj₀]⟩
  have hm : 0 < S.inf' hne y := (Finset.lt_inf'_iff hne).2 fun j hj => by
    simpa [hS] using hj
  have hle : ∀ j, 0 < y j → S.inf' hne y ≤ y j := fun j hj =>
    Finset.inf'_le _ (by simp [hS, hj])
  refine ⟨S.inf' hne y / 2, half_pos hm, ?_, fun j hj => ?_⟩
  · have := (hle j₀ hj₀).trans (hy j₀).2
    linarith
  · have := hle j hj
    linarith

/-- **The gadget realises every profile in `[0, 1]ⁿ` with a positive entry, the situation
shown**, for a capability object with the form `SMGACForm` whose values on the timed part lie in
`[0, 1]`: at `root` of `sit (spec q D) n (tgt pos)`, with `c = a^D` below every positive
`f (p j)` and `q j = (f (p j) − c)/(1 − c)`, the goal `j` has the capability `p j`.

* `C`: the capability object (implicit)
* `hF`: `C` has the form `SMGACForm`
* `hmem`: `C` lies in `[0, 1]` at the start states of the admissible timed situations
* `n`: the number of entries (implicit)
* `p`: the entries
* `hp`: every entry lies in `[0, 1]`
* `hpos`: some entry is positive

The result is the existence of biases `q`, a duration `D` and marks `pos` such that
`spec q D` meets its laws, one target `tgt pos j₀` contains every state `goal b` and `dead b`,
and the goal `j` has the capability `p j` at `root` of `sit (spec q D) n (tgt pos)`. -/
theorem realise_sit {C : GACObject ℝ} (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (hpos : ∃ j, 0 < p j) :
    ∃ (q : Fin n → ℝ) (D : ℝ) (pos : Fin n → Bool), (spec q D).WF ∧
      (∃ j₀, ∀ b, tgt pos j₀ (St.goal b) = true ∧ tgt pos j₀ (St.dead b) = true) ∧
      ∀ j, (sit (spec q D) n (tgt pos)).capv C Mv.human j St.root = p j := by
  classical
  obtain ⟨f, a, -, hfm, hf0, hf1, ha0, ha1, hform⟩ := hF
  have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hy : ∀ j, f (p j) ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨hf0 ▸ hfm.monotoneOn h0m (hp j) (hp j).1, hf1 ▸ hfm.monotoneOn (hp j) h1m (hp j).2⟩
  have hypos : ∀ j, 0 < f (p j) ↔ 0 < p j := by
    intro j
    constructor
    · intro h
      by_contra hn
      have : p j = 0 := le_antisymm (not_lt.1 hn) (hp j).1
      rw [this, hf0] at h
      exact lt_irrefl _ h
    · intro h
      rw [← hf0]
      exact hfm h0m (hp j) h
  obtain ⟨c, hc0, hc1, hcy⟩ := exists_lower (fun j => f (p j)) hy
    (by obtain ⟨j, hj⟩ := hpos; exact ⟨j, (hypos j).2 hj⟩)
  obtain ⟨j₀, hj₀⟩ := hpos
  set D := Real.logb a c with hD
  have haD : Real.rpow a D = c := Real.rpow_logb ha0 ha1.ne hc0
  have hD0 : 0 ≤ D := by
    rw [hD, Real.logb]
    exact div_nonneg_of_nonpos (Real.log_nonpos hc0.le hc1.le) (Real.log_nonpos ha0.le ha1.le)
  set pos : Fin n → Bool := fun j => decide (0 < p j) with hpos_def
  set q : Fin n → ℝ := fun j => if 0 < p j then (f (p j) - c) / (1 - c) else 0 with hq_def
  have hq : ∀ k, q k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    simp only [hq_def]
    split_ifs with hk
    · have h1 := hcy k ((hypos k).2 hk)
      have h2 := (hy k).2
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    · exact h0m
  set σ := sit (spec q D) n (tgt pos) with hσ
  have hA : σ.Adm := sit_adm (spec_wf hq hD0) j₀ fun b => by
    simp [tgt, hpos_def, hj₀]
  have hcap : ∀ j, σ.capv C Mv.human j St.root = p j := by
    intro j
    have hg : σ.IsGoal Mv.human j :=
      ⟨List.mem_singleton.2 rfl, (List.mem_finRange j : j ∈ List.finRange n)⟩
    have he := hform σ Mv.human j St.root hA hg rfl
    rw [expect_hitTimeLaw_root (spec q D) n (tgt pos) j rfl] at he
    have hcm := hmem σ Mv.human j St.root hA hg rfl
    by_cases hj : 0 < p j
    · have hpj : pos j = true := by simp [hpos_def, hj]
      have hsum : ∑ b, coins q b * (1 * (if b j then (1 : ℝ) else c) + (1 - 1) * 0) =
          f (p j) := by
        have e : ∀ b : Fin n → Bool, coins q b * (1 * (if b j then (1 : ℝ) else c) + (1 - 1) * 0)
            = c * coins q b + (1 - c) * (coins q b * (if b j then 1 else 0)) := by
          intro b
          split_ifs <;> ring
        simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_coins, sum_coins_ind]
        simp only [hq_def, hj, ↓reduceIte]
        field_simp
        ring
      have hrhs : ∑ b, (spec q D).p b * ((spec q D).q b *
            (fun o => match o with
              | some k => Real.rpow a k
              | none => 0 : Option ℝ → ℝ)
            (if tgt pos j (St.mid b) then some (spec q D).d₀ else
              if tgt pos j (St.goal b) then some ((spec q D).d₀ + (spec q D).d b) else none) +
          ((1 : ℝ) - (spec q D).q b) *
            (fun o => match o with
              | some k => Real.rpow a k
              | none => 0 : Option ℝ → ℝ)
            (if tgt pos j (St.mid b) then some (spec q D).d₀ else
              if tgt pos j (St.dead b) then some ((spec q D).d₀ + (spec q D).d b) else none)) =
          ∑ b, coins q b * (1 * (if b j then (1 : ℝ) else c) + (1 - 1) * 0) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b j = true
        · simp [spec, tgt, hpj, hb, Real.rpow_zero]
        · have haD' : a ^ D = c := haD
          simp [spec, tgt, hpj, hb, haD']
      exact hfm.injOn hcm (hp j) (he.trans (hrhs.trans hsum))
    · have hpj : pos j = false := by simp [hpos_def, hj]
      have hp0 : p j = 0 := le_antisymm (not_lt.1 hj) (hp j).1
      have hz : f (σ.capv C Mv.human j St.root) = f 0 := by
        rw [he, hf0]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [spec, tgt, hpj]
      rw [hp0]
      exact hfm.injOn hcm h0m hz
  exact ⟨q, D, pos, spec_wf hq hD0, ⟨j₀, fun b => by simp [tgt, hpos_def, hj₀]⟩, hcap⟩

/-- **The gadget realises every profile in `[0, 1]ⁿ` with a positive entry**, for a capability
object with the form `SMGACForm` whose values on the timed part lie in `[0, 1]`: at `root` of
`sit (spec q D) n (tgt pos)` (`realise_sit`), the goal `j` has the capability `p j`.

* `C`: the capability object (implicit)
* `I`: the individual power object
* `hF`: `C` has the form `SMGACForm`
* `hmem`: `C` lies in `[0, 1]` at the start states of the admissible timed situations
* `n`: the number of entries (implicit)
* `p`: the entries
* `hp`: every entry lies in `[0, 1]`
* `hpos`: some entry is positive

The result is `∃ v, SMLeak.SMIPAtTimed C I (Finset.univ.val.map p) v`. -/
theorem realise {C : GACObject ℝ} (I : IPObject ℝ) (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1) (hpos : ∃ j, 0 < p j) :
    ∃ v, SMLeak.SMIPAtTimed C I (Finset.univ.val.map p) v := by
  obtain ⟨q, D, pos, hs, ⟨j₀, hj₀⟩, hcap⟩ := realise_sit hF hmem p hp hpos
  refine ⟨_, sit (spec q D) n (tgt pos), Mv.human, St.root, List.finRange n, tgt pos, fun _ => 1,
    sit_adm hs j₀ hj₀, List.mem_singleton.2 rfl, rfl, List.nodup_finRange n, rfl, ?_, rfl⟩
  rw [Fin.univ_val_map, List.ofFn_eq_map]
  exact congrArg _ (List.map_congr_left fun j _ => hcap j)

end SMIPC01

end SafeAgents

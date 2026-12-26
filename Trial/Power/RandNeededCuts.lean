import Trial.Power.RandNeededMix
import Trial.Power.RandNeededSteady

/-!
# Trial: with random times one clause of the axiom on cuts follows from the others

The axiom (L2) on cuts is the conjunction of four clauses (`axiomCut_iff`). The first one says that
two chance moves without a wait are one. **If waits may have any law, it follows from the other
axioms on a move** (`twoChances_of_rest`): from (L1), the cut of a wait, chance before a wait, (L3),
(L4) and (L7). For moves with sure waits it does not follow (`onlyFails_twoChances`).

`RandNeeded.lean` and `RandNeededChance.lean` show that the other three clauses are needed. So
`lowAxiomsShort_iff_clauses` has a list for one move from which nothing can be left out.

**The proof.** Fix the present power 0 and a later value `y`, and let `W(D)` be the value of the
sure move with the random time `D` to `y`.

1. A lot over random times is a random time, and `W` of the lot is the value of the chance move that
   draws `W(D)` (`valueSure_mixture`). So two chance moves are one as long as all values are of the
   form `W(D)`.
2. The values `W(D)` fill an interval (`exists_valueSure_eq`).
3. The interval can be made as long as one likes (`exists_valueSure_far`): from a suitable `y`,
   waits of length 1 lead away by at least a fixed amount each, as long as the value stays on one
   side of some level.
4. By (L3) every finite set of values can be shifted into such an interval.

**Status**: every theorem is proved in Lean, with the standard axioms only; no new definition.
-/

namespace SafeAgents

open MeasureTheory Set

namespace WholeLow

open RandTime

variable {R : MoveRule RandTime}

/-! ### The interval can be made as long as one likes -/

/-- **The values of the sure moves to one later value can lie as far apart as one likes.**

* `h4`: the common shift
* `h2`, `h5`, `h6`: `WholeLow.AxiomCutWait R`; `WholeLow.AxiomMonoLater R`; `WholeLow.AxiomMonoPower
  R`
* `R`: the rule (implicit), with `h2`: a wait may be cut in two, `h4`: the common shift, `h5`, `h6`:
  (L4) in the later values and in the present power
* `L`: the distance

The result is a later value and two random times whose values are further apart than `L`. -/
theorem exists_valueSure_far (h2 : AxiomCutWait R) (h4 : AxiomShift R) (h5 : AxiomMonoLater R)
    (h6 : AxiomMonoPower R) (L : ℝ) :
    ∃ (y : ℝ) (D₁ D₂ : RandTime), valueSure R 0 D₁ y + L < valueSure R 0 D₂ y := by
  have h0 : ∀ x, valueSure R 0 (0 : RandTime) x = x := valueSure_zero h2 h5 0
  have n1 : (0 : RandTime) ≤ sure 1 := RandTime.zero_le _
  -- one wait of length 1; the distance `y - g y` increases
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ y, g y = valueSure R 0 (sure 1) y := ⟨_, fun _ => rfl⟩
  have hh : ∀ {y y' : ℝ}, y < y' → y - g y < y' - g y' := fun {y y'} h => by
    have e : ∀ z, g z = valueSure R (-z) (sure 1) 0 + z := fun z => by
      have k := valueSure_shift h4 (-z) n1 0
      rw [zero_sub, neg_neg] at k
      rw [hg]
      linarith
    have k := h6 (-y') (-y) (sure 1) 0 (neg_lt_neg h) (sure_pos one_pos)
    rw [e, e]
    linarith
  -- after `n` waits
  have iter : ∀ (n : ℕ) (y : ℝ), ∃ D : RandTime, valueSure R 0 D y = g^[n] y := fun n => by
    induction n with
    | zero => exact fun y => ⟨0, h0 y⟩
    | succ n ih =>
      intro y
      obtain ⟨D, hD⟩ := ih (g y)
      exact ⟨D + sure 1, by
        rw [h2 0 D (sure 1) y (RandTime.zero_le _) n1, ← hg, hD, Function.iterate_succ_apply]⟩
  -- a sequence that falls by `ε` as long as it is not below `y₀` gets below `y₀`
  have walk : ∀ {s : ℕ → ℝ} {y₀ ε : ℝ}, 0 < ε → (∀ n, y₀ ≤ s n → s (n + 1) ≤ s n - ε) →
      ∃ n, s n < y₀ := fun {s y₀ ε} hε hk => by
    by_contra hcon
    push Not at hcon
    have down : ∀ n : ℕ, s n ≤ s 0 - n * ε := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast
        linarith [hk n (hcon n)]
    obtain ⟨n, hn⟩ := exists_nat_gt ((s 0 - y₀) / ε)
    rw [div_lt_iff₀ hε] at hn
    linarith [down n, hcon n]
  by_cases hc : ∃ y₀, 0 < y₀ - g y₀
  · obtain ⟨y₀, hε⟩ := hc
    obtain ⟨n, hn⟩ := walk (s := fun n => g^[n] (y₀ + L)) hε fun n hn => by
      show g^[n + 1] (y₀ + L) ≤ g^[n] (y₀ + L) - (y₀ - g y₀)
      rw [Function.iterate_succ_apply']
      rcases (show y₀ ≤ g^[n] (y₀ + L) from hn).eq_or_lt with h | h
      · rw [← h]
        linarith
      · linarith [hh h]
    obtain ⟨D, hD⟩ := iter n (y₀ + L)
    refine ⟨y₀ + L, D, 0, ?_⟩
    rw [hD, h0]
    linarith [show g^[n] (y₀ + L) < y₀ from hn]
  · push Not at hc
    have hε : 0 < g 0 := by linarith [hh (zero_lt_one' ℝ), hc 1]
    obtain ⟨n, hn⟩ := walk (s := fun n => -g^[n] (-L)) (y₀ := 0) hε fun n hn => by
      show -g^[n + 1] (-L) ≤ -g^[n] (-L) - g 0
      rw [Function.iterate_succ_apply']
      rcases (neg_nonneg.1 hn : g^[n] (-L) ≤ 0).eq_or_lt with h | h
      · rw [h]
        linarith
      · linarith [hh h]
    obtain ⟨D, hD⟩ := iter n (-L)
    refine ⟨-L, 0, D, ?_⟩
    rw [hD, h0]
    linarith [show -g^[n] (-L) < 0 from hn]

/-! ### The result -/

/-- **With random times two chance moves are one**: the first clause of (L2) follows from the other
axioms on a move.

* `R`: the rule (implicit), with
  * `h1`: (L1)
  * `h2`: a wait may be cut in two
  * `h3`: chance may be resolved before a wait
  * `h4`: the common shift
  * `h5`, `h6`: (L4) in the later values and in the present power
  * `h7`: only the joint law counts

The result is the clause. -/
theorem twoChances_of_rest (h1 : AxiomNoTime R) (h2 : AxiomCutWait R) (h3 : AxiomChanceBefore R)
    (h4 : AxiomShift R) (h5 : AxiomMonoLater R) (h6 : AxiomMonoPower R) (h7 : AxiomLawOnly R) :
    AxiomTwoChances R := by
  intro p M hM hμ
  have hb : Meas.IsProb (Meas.bind M id) := hM.bind hμ
  have h0 : ∀ x, valueSure R 0 (0 : RandTime) x = x := valueSure_zero h2 h5 0
  -- the common shift of a chance move
  have hs : ∀ (c : ℝ) (μ : Meas ℝ ℝ), Meas.IsProb μ →
      valueChance R 0 (Meas.map (· + c) μ) = valueChance R 0 μ + c := fun c μ hμ => by
    have e := h4 0 c _ (isMoveLaw_afterWait le_rfl hμ)
    rw [afterWait, Meas.map_map, zero_add] at e
    rw [h1 0 c _ (hμ.map _), valueChance, valueChance, afterWait, afterWait, Meas.map_map]
    exact e
  -- all later values lie in some interval
  obtain ⟨F, hF⟩ : ∃ F : Finset ℝ, F = M.support.biUnion fun μ => μ.support := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := F.finite_toSet.bddBelow
  obtain ⟨m', hm'⟩ := F.finite_toSet.bddAbove
  have mem : ∀ μ ∈ M.support, ∀ z ∈ μ.support, m ≤ z ∧ z ≤ m' := fun μ hμ z hz => by
    have k : z ∈ (F : Set ℝ) := by
      rw [hF]
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨μ, hμ, hz⟩)
    exact ⟨hm k, hm' k⟩
  -- shifted by `c`, they are values of sure moves to `y`
  obtain ⟨y, D₁, D₂, hy⟩ := exists_valueSure_far h2 h4 h5 h6 (m' - m + 2)
  obtain ⟨c, hc⟩ : ∃ c, c = valueSure R 0 D₁ y + 1 - m := ⟨_, rfl⟩
  have ex : ∀ z, ∃ D : RandTime, m ≤ z ∧ z ≤ m' → valueSure R 0 D y = z + c := fun z => by
    by_cases hz : m ≤ z ∧ z ≤ m'
    · obtain ⟨D, hD⟩ := exists_valueSure_eq h3 h5 h7 h0 (y := y) (D₁ := D₁) (D₂ := D₂) (c := z + c)
        (by linarith [hz.1]) (by linarith [hz.2])
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose T hT using ex
  -- the random time of one of the second moves, and of both moves in a row
  have ex2 : ∀ μ : Meas ℝ ℝ, ∃ D : RandTime, Meas.IsProb μ → ∀ A, MeasurableSet A →
      (D.law A).toReal = (Meas.map T μ).expect fun e => (e.law A).toReal := fun μ => by
    by_cases hμ : Meas.IsProb μ
    · obtain ⟨D, hD⟩ := exists_mixture (hμ.map T)
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => absurd h hμ⟩
  choose S hS using ex2
  have one : ∀ μ ∈ M.support, valueSure R 0 (S μ) y = valueChance R 0 μ + c := fun μ hM' => by
    rw [valueSure_mixture h3 h7 0 y ((hμ μ hM').map T) (hS μ (hμ μ hM')), Meas.map_map,
      ← hs c μ (hμ μ hM')]
    exact congrArg _ (map_congr fun z hz => hT z (mem μ hM' z hz))
  obtain ⟨N, hN⟩ := exists_mixture (hM.map S)
  have both : valueSure R 0 N y = valueChance R 0 (Meas.bind M id) + c := by
    have e : ∀ A, MeasurableSet A → (N.law A).toReal =
        (Meas.map T (Meas.bind M id)).expect fun e => (e.law A).toReal := fun A hA => by
      rw [hN A hA, Meas.expect_map, Meas.expect_map, Meas.expect_bind]
      refine Meas.expect_congr fun μ hM' => ?_
      rw [hS μ (hμ μ hM') A hA, Meas.expect_map]
      rfl
    rw [valueSure_mixture h3 h7 0 y (hb.map T) e, Meas.map_map, ← hs c _ hb]
    refine congrArg _ (map_congr fun z hz => ?_)
    obtain ⟨μ, hM', hz'⟩ := exists_of_mem_support_bind hz
    exact hT z (mem μ hM' z hz')
  have e : valueChance R 0 (Meas.bind M id) + c =
      valueChance R 0 (Meas.map (fun μ => valueChance R 0 μ + c) M) := by
    rw [← both, valueSure_mixture h3 h7 0 y (hM.map S) hN, Meas.map_map]
    exact congrArg _ (map_congr one)
  have e2 := hs c _ (hM.map (valueChance R 0))
  rw [Meas.map_map] at e2
  have e3 : valueChance R 0 (Meas.bind M id) = valueChance R 0 (Meas.map (valueChance R 0) M) :=
    add_right_cancel (e.trans e2)
  rw [h1 p 0 _ hb, e3, h1 p 0 _ (hM.map _)]
  exact congrArg _ (map_congr fun μ hM' => (h1 p 0 μ (hμ μ hM')).symm)

/-- **The axioms for one move with random times, clause by clause.**

* `R`: the rule

The result: the shorter list and (L7) hold exactly if (L1), three clauses of (L2), (L3), both
clauses of (L4), (L6) and (L7) hold. For each of them there is a rule that meets the others and not
this one, in `RandNeeded.lean`, `RandNeededRules.lean` and `RandNeededChance.lean`. -/
theorem lowAxiomsShort_iff_clauses (R : MoveRule RandTime) :
    (LowAxiomsShort R ∧ AxiomLawOnly R) ↔
      AxiomNoTime R ∧ AxiomCutWait R ∧ AxiomChanceBefore R ∧ AxiomChanceAfter R ∧ AxiomShift R ∧
        AxiomMonoLater R ∧ AxiomMonoPower R ∧ AxiomNoComp R ∧ AxiomLawOnly R := by
  constructor
  · rintro ⟨h, h7⟩
    exact ⟨h.noTime, h.cut.cutWait, h.cut.chanceBefore, h.cut.chanceAfter, h.shift, h.monoLater,
      h.monoPower, h.noComp, h7⟩
  · rintro ⟨h1, h2, h3, h3', h4, h5, h6, h8, h7⟩
    exact ⟨⟨h1, axiomCut_of_clauses (twoChances_of_rest h1 h2 h3 h4 h5 h6 h7) h2 h3 h3', h4, h5, h6,
      h8⟩, h7⟩

end WholeLow

end SafeAgents

import Trial.Power.CountInfoChain

/-!
# Trial: Two ways to observe the same fork, the models of a counterexample

The models of the proof of `Trial/Power/CountInfoRec.lean`. The world is the fork `0 → 1, 2` with
probability `½` each, `1 → 3`, `2 → 4`. The human does not tell 1 from 2; under `fineObs` it tells
3 from 4, under `coarseObs` it does not.

* The observed sequences from the root are those of the chains with full information `stemChain`
  and `lineChain` (`fork_seqGoals_fine`, `fork_seqGoals_coarse`), whose N2 is
  `1 + a^ζ (1 + 2 (a/2)^ζ)` and `1 + a^ζ (1 + a^ζ)` (`stem_n2Count`, `line_n2Count`).
* The world successors of the root form one group of two in both (`fork_cellPairs`).

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-! ### The two situations and the two chains with full information -/

/-- the first observation map on the fork `0 → 1, 2`, `1 → 3`, `2 → 4`: the human does not tell
1 from 2, and tells 3 from 4.

The result is the map. -/
def fineObs : Fin 5 → Fin 4 := ![0, 1, 1, 2, 3]

/-- the second observation map on the fork: the human tells neither 1 from 2 nor 3 from 4.

The result is the map. -/
def coarseObs : Fin 5 → Fin 3 := ![0, 1, 1, 2, 2]

/-- the chain `0 → 1` surely, `1 → 2, 3` with probability `½` each: the observed sequences of the
fork under `fineObs`.

The result is the chain. -/
noncomputable def stemChain : FinChain (Fin 4) where
  all := [0, 1, 2, 3]
  all_nodup := by decide
  mem_all := by decide
  next := ![⟨[(1, 1)]⟩, ⟨[(2, 1 / 2), (3, 1 / 2)]⟩, ⟨[]⟩, ⟨[]⟩]
  rank := ![2, 1, 0, 0]
  next_prob x hx := by
    fin_cases x <;> simp_all [FinDist.IsProb, FinDist.NonNeg, FinDist.mass]; norm_num
  rank_lt u v hc := by
    obtain ⟨w, hw, -⟩ := hc
    fin_cases u <;> fin_cases v <;> simp_all

/-- the chain `0 → 1 → 2`, surely: the observed sequences of the fork under `coarseObs`.

The result is the chain. -/
noncomputable def lineChain : FinChain (Fin 3) where
  all := [0, 1, 2]
  all_nodup := by decide
  mem_all := by decide
  next := ![⟨[(1, 1)]⟩, ⟨[(2, 1)]⟩, ⟨[]⟩]
  rank := ![2, 1, 0]
  next_prob x hx := by
    fin_cases x <;> simp_all [FinDist.IsProb, FinDist.NonNeg, FinDist.mass]
  rank_lt u v hc := by
    obtain ⟨w, hw, -⟩ := hc
    fin_cases u <;> fin_cases v <;> simp_all

/-- the expectations under the laws of the next state of the fork.

* `f`: the integrand

The result is their values at the five states. -/
theorem fork_expect (f : Fin 5 → ℝ) : (forkChain.next 0).expect f = 1 / 2 * f 1 + 1 / 2 * f 2 ∧
    (forkChain.next 1).expect f = f 3 ∧ (forkChain.next 2).expect f = f 4 ∧
    (forkChain.next 3).expect f = 0 ∧ (forkChain.next 4).expect f = 0 := by
  simp [forkChain, FinDist.expect]

/-- the expectations under the laws of the next state of `stemChain`.

* `f`: the integrand

The result is their values at the four states. -/
theorem stem_expect (f : Fin 4 → ℝ) : (stemChain.next 0).expect f = f 1 ∧
    (stemChain.next 1).expect f = 1 / 2 * f 2 + 1 / 2 * f 3 ∧
    (stemChain.next 2).expect f = 0 ∧ (stemChain.next 3).expect f = 0 := by
  simp [stemChain, FinDist.expect]

/-- the expectations under the laws of the next state of `lineChain`.

* `f`: the integrand

The result is their values at the three states. -/
theorem line_expect (f : Fin 3 → ℝ) : (lineChain.next 0).expect f = f 1 ∧
    (lineChain.next 1).expect f = f 2 ∧ (lineChain.next 2).expect f = 0 := by
  simp [lineChain, FinDist.expect]

/-- N2 at the root of `stemChain`.

* `a`, `ζ`: the discount per step and the exponent

The result is `1 + a^ζ (1 + 2 (a/2)^ζ)`. -/
theorem stem_n2Count (a ζ : ℝ) : (n2Count a ζ).val stemChain.chainModel unitPolicy 0 0 =
    1 + a ^ ζ * (1 + 2 * (a * (1 / 2)) ^ ζ) := by
  have s0 : ∀ c, (stemChain.next 0).Charges c ↔ c ∈ ({1} : Finset (Fin 4)) := by
    intro c; fin_cases c <;> simp [FinDist.Charges, stemChain]
  have s1 : ∀ c, (stemChain.next 1).Charges c ↔ c ∈ ({2, 3} : Finset (Fin 4)) := by
    intro c; fin_cases c <;> simp [FinDist.Charges, stemChain]
  have s2 : ∀ c, (stemChain.next 2).Charges c ↔ c ∈ (∅ : Finset (Fin 4)) := by
    intro c; fin_cases c <;> simp [FinDist.Charges, stemChain]
  have s3 : ∀ c, (stemChain.next 3).Charges c ↔ c ∈ (∅ : Finset (Fin 4)) := by
    intro c; fin_cases c <;> simp [FinDist.Charges, stemChain]
  have q0 : (stemChain.next 0).toFinsupp 1 = 1 := by
    simp [FinDist.toFinsupp, FinDist.expect, stemChain]
  have q2 : (stemChain.next 1).toFinsupp 2 = 1 / 2 := by
    simp [FinDist.toFinsupp, FinDist.expect, stemChain]
  have q3 : (stemChain.next 1).toFinsupp 3 = 1 / 2 := by
    simp [FinDist.toFinsupp, FinDist.expect, stemChain]
  rw [stemChain.chainModel_n2Count a ζ 0 s0, Finset.sum_singleton,
    stemChain.chainModel_n2Count a ζ 1 s1, Finset.sum_pair (by decide),
    stemChain.chainModel_n2Count a ζ 2 s2, stemChain.chainModel_n2Count a ζ 3 s3,
    Finset.sum_empty, Finset.sum_empty, q0, q2, q3, mul_one a]
  ring

/-- N2 at the root of `lineChain`.

* `a`, `ζ`: the discount per step and the exponent

The result is `1 + a^ζ (1 + a^ζ)`. -/
theorem line_n2Count (a ζ : ℝ) : (n2Count a ζ).val lineChain.chainModel unitPolicy 0 0 =
    1 + a ^ ζ * (1 + a ^ ζ) := by
  have s0 : ∀ c, (lineChain.next 0).Charges c ↔ c ∈ ({1} : Finset (Fin 3)) := by
    intro c; fin_cases c <;> simp [FinDist.Charges, lineChain]
  have s1 : ∀ c, (lineChain.next 1).Charges c ↔ c ∈ ({2} : Finset (Fin 3)) := by
    intro c; fin_cases c <;> simp [FinDist.Charges, lineChain]
  have s2 : ∀ c, (lineChain.next 2).Charges c ↔ c ∈ (∅ : Finset (Fin 3)) := by
    intro c; fin_cases c <;> simp [FinDist.Charges, lineChain]
  have q0 : (lineChain.next 0).toFinsupp 1 = 1 := by
    simp [FinDist.toFinsupp, FinDist.expect, lineChain]
  have q1 : (lineChain.next 1).toFinsupp 2 = 1 := by
    simp [FinDist.toFinsupp, FinDist.expect, lineChain]
  rw [lineChain.chainModel_n2Count a ζ 0 s0, Finset.sum_singleton,
    lineChain.chainModel_n2Count a ζ 1 s1, Finset.sum_singleton,
    lineChain.chainModel_n2Count a ζ 2 s2, Finset.sum_empty, q0, q1, mul_one a]
  ring

/-- under `fineObs` a sequence of observations has at the root of the fork the probability that
it has in `stemChain`.

* `gs`: the sequence

The result is that equation. -/
theorem fork_seqProb_fine (gs : List (Fin 4)) :
    (forkChain.obsModel fineObs [0, 1, 2, 3]).seqProb unitPolicy 0 gs 0 =
      (stemChain.obsModel (fun s => s) [0, 1, 2, 3]).seqProb unitPolicy 0 gs 0 := by
  have h1 : fineObs 1 = 1 := rfl
  have h2 : fineObs 2 = 1 := rfl
  have h3 : fineObs 3 = 2 := rfl
  have h4 : fineObs 4 = 3 := rfl
  rcases gs with _ | ⟨g, _ | ⟨g', _ | ⟨g'', gs⟩⟩⟩
  · rfl
  · simp only [FinChain.obsModel_seqProb_cons, fork_expect, stem_expect, h1, h2,
      RoundModel.seqProb_nil]
    split_ifs <;> norm_num
  · simp only [FinChain.obsModel_seqProb_cons, fork_expect, stem_expect, h1, h2, h3, h4,
      RoundModel.seqProb_nil]
    split_ifs <;> norm_num
  · simp only [FinChain.obsModel_seqProb_cons, fork_expect, stem_expect, ite_self, mul_zero,
      add_zero]

/-- under `coarseObs` a sequence of observations has at the root of the fork the probability that
it has in `lineChain`.

* `gs`: the sequence

The result is that equation. -/
theorem fork_seqProb_coarse (gs : List (Fin 3)) :
    (forkChain.obsModel coarseObs [0, 1, 2]).seqProb unitPolicy 0 gs 0 =
      (lineChain.obsModel (fun s => s) [0, 1, 2]).seqProb unitPolicy 0 gs 0 := by
  have h1 : coarseObs 1 = 1 := rfl
  have h2 : coarseObs 2 = 1 := rfl
  have h3 : coarseObs 3 = 2 := rfl
  have h4 : coarseObs 4 = 2 := rfl
  rcases gs with _ | ⟨g, _ | ⟨g', _ | ⟨g'', gs⟩⟩⟩
  · rfl
  · simp only [FinChain.obsModel_seqProb_cons, fork_expect, line_expect, h1, h2,
      RoundModel.seqProb_nil]
    split_ifs <;> norm_num
  · simp only [FinChain.obsModel_seqProb_cons, fork_expect, line_expect, h1, h2, h3, h4,
      RoundModel.seqProb_nil]
    split_ifs <;> norm_num
  · simp only [FinChain.obsModel_seqProb_cons, fork_expect, line_expect, ite_self, mul_zero,
      add_zero]

/-- under `fineObs` the goals reached from the root of the fork are those of `stemChain`.

The result is that equation of multisets. -/
theorem fork_seqGoals_fine : (forkChain.obsModel fineObs [0, 1, 2, 3]).seqGoals unitPolicy 0 0 =
    stemChain.chainModel.seqGoals unitPolicy 0 0 :=
  RoundModel.seqGoals_congr (M' := stemChain.obsModel (fun s => s) [0, 1, 2, 3]) rfl rfl
    fork_seqProb_fine

/-- under `coarseObs` the goals reached from the root of the fork are those of `lineChain`.

The result is that equation of multisets. -/
theorem fork_seqGoals_coarse : (forkChain.obsModel coarseObs [0, 1, 2]).seqGoals unitPolicy 0 0 =
    lineChain.chainModel.seqGoals unitPolicy 0 0 :=
  RoundModel.seqGoals_congr (M' := lineChain.obsModel (fun s => s) [0, 1, 2]) rfl rfl
    fork_seqProb_coarse

/-- **The grouped pairs at the root of the fork**, for every observation map that does not tell 1
from 2: one observation, with the two states of probability `½`.

* `V`: the count
* `O`: the observations (implicit)
* `[DecidableEq O]`: they are compared
* `b`: the observation map (implicit)
* `L`: the listed observations (implicit)
* `hL`: none is listed twice
* `hb`: the human does not tell 1 from 2
* `h1`: the observation at 1 is listed

The result is that equation of multisets. -/
theorem fork_cellPairs (V : InfoCountObject ℝ) {O : Type} [DecidableEq O] {b : Fin 5 → O}
    {L : List O} (hL : L.Nodup) (hb : b 2 = b 1) (h1 : b 1 ∈ L) :
    cellPairs V (forkChain.obsModel b L) (fun _ => b) b unitPolicy 0 0 =
      {{(1 / 2, V.val (InfoModel.ofDur (forkChain.obsModel b L) (fun _ => 1) (fun _ => b) b)
          unitPolicy 0 1),
        (1 / 2, V.val (InfoModel.ofDur (forkChain.obsModel b L) (fun _ => 1) (fun _ => b) b)
          unitPolicy 0 2)}} := by
  classical
  have hch : (forkChain.obsModel b L).children 0 = {1, 2} := by
    ext c
    rw [RoundModel.mem_children]
    refine (FinChain.chainModel_isChild (C := forkChain)).trans ?_
    fin_cases c <;> simp [FinDist.Charges, forkChain]
  have hq : ∀ g c, ((forkChain.obsModel b L).stepLaw unitPolicy
      ((forkChain.obsModel b L).cond 0 g) 0).toFinsupp c = (forkChain.next 0).toFinsupp c := by
    intro g c
    unfold FinDist.toFinsupp
    exact congrArg (fun m : Meas ℝ (Fin 5) => m c)
      (FinChain.chainModel_expect (C := forkChain) 0 0 _)
  have q1 : (forkChain.next 0).toFinsupp 1 = 1 / 2 := by
    simp [FinDist.toFinsupp, FinDist.expect, forkChain]
  have q2 : (forkChain.next 0).toFinsupp 2 = 1 / 2 := by
    simp [FinDist.toFinsupp, FinDist.expect, forkChain]
  set W := V.val (InfoModel.ofDur (forkChain.obsModel b L) (fun _ => 1) (fun _ => b) b)
    unitPolicy 0 with hW
  have key : ∀ g, (((forkChain.obsModel b L).children 0).filter fun c =>
      (forkChain.obsModel b L).target g c = true).val.map (fun c =>
        (((forkChain.obsModel b L).stepLaw unitPolicy
          ((forkChain.obsModel b L).cond 0 g) 0).toFinsupp c, W c)) =
      if g = b 1 then {(1 / 2, W 1), (1 / 2, W 2)} else 0 := by
    intro g
    rw [hch]
    split_ifs with hg
    · have hf : (({1, 2} : Finset (Fin 5)).filter fun c =>
          (forkChain.obsModel b L).target g c = true) = {1, 2} := by
        refine Finset.filter_true_of_mem fun c hc => decide_eq_true ?_
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact hg.symm
        · rw [Finset.mem_singleton.1 hc, hb, hg]
      rw [hf]
      show Multiset.map _ ((1 : Fin 5) ::ₘ {2}) = _
      rw [Multiset.map_cons, Multiset.map_singleton, hq, hq, q1, q2]
      rfl
    · have hf : (({1, 2} : Finset (Fin 5)).filter fun c =>
          (forkChain.obsModel b L).target g c = true) = ∅ := by
        refine Finset.filter_false_of_mem fun c hc h => hg ?_
        have h := of_decide_eq_true h
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact h.symm
        · rw [Finset.mem_singleton.1 hc, hb] at h
          exact h.symm
      rw [hf]
      rfl
  have hne : ({(1 / 2, W 1), (1 / 2, W 2)} : Multiset (ℝ × ℝ)) ≠ 0 := Multiset.cons_ne_zero
  unfold cellPairs
  rw [Multiset.map_congr rfl fun g _ => key g, Multiset.filter_map,
    Multiset.filter_congr (q := fun g => g = b 1) fun g _ => by
      by_cases hg : g = b 1 <;> simp [hg], Multiset.filter_eq',
    show (((forkChain.obsModel b L).goals 0 : List O) : Multiset O) = (L : Multiset O) from rfl,
    Multiset.count_eq_one_of_mem (Multiset.coe_nodup.2 hL) (Multiset.mem_coe.2 h1),
    Multiset.replicate_one, Multiset.map_singleton, ite_eq_left rfl]

end SafeAgents

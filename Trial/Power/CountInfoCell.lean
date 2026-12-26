import Trial.Power.CountInfoBlind
import Trial.Power.CountInfoLinear

/-!
# Trial: Observed states as events: the one count that the recursion axiom selects

With observed states as waypoints, at unit waits. `cellCount a ζ`: N2 along the paths of world
states, with the aims at the observations. It is N2 with full information (`cellCount_full`) and
meets REC on the pairs of the world successors (`cellCount_rec`), for every `ζ`; and for `a, ζ > 0`
it is the only such count (`obsReadingRec`).

For `a > 0` it meets (C1) on the observed sequences if and only if `ζ = 1` (`cellCount_c1_iff`).
This is the counterpart of `seqCount_rec_iff`: the count that (C1) selects meets REC if and only if
`ζ = 1`.

**Status**: proved in Lean, with the standard axioms only; the definition is for review.
-/

namespace SafeAgents

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ O : Type}

/-- **N2 along the paths of world states, with the aims at the goals**, up to a bound on the
length: `1 + Σ_g Σ_{c ∈ g} (a P(s → c | aim at g))^ζ V(c)` over the goals `g` and the world
successors `c` in `g`, and 1 at the bound 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `a`, `ζ`: the discount per step and the exponent
* the bound and the state

The result is a real. -/
noncomputable def cellFold (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (a ζ : ℝ) : ℕ → St → ℝ
  | 0, _ => 1
  | k + 1, s => 1 + ((M.goals h).map fun g =>
      ∑ c ∈ (M.children s).filter fun c => M.target g c = true,
        (a * (M.stepLaw πr (M.cond h g) s).toFinsupp c) ^ ζ * cellFold M πr h a ζ k c).sum

/-- the bound does not matter once it is the rank of the state.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `a`, `ζ`: the discount per step and the exponent
* `k`: the bound (implicit)
* `s`: the state (implicit)
* `hs`: `M.rank s ≤ k`

The result is that the value with the bound `k` is that with the bound `M.rank s`. -/
theorem cellFold_of_rank_le {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (a ζ : ℝ) {k : ℕ} {s : St} (hs : M.rank s ≤ k) :
    M.cellFold πr h a ζ k s = M.cellFold πr h a ζ (M.rank s) s := by
  have step : ∀ k s, M.rank s ≤ k →
      M.cellFold πr h a ζ (k + 1) s = M.cellFold πr h a ζ k s := by
    intro k
    induction k with
    | zero =>
      intro s hs
      simp [cellFold, children_eq_empty_of_rank hM (Nat.le_zero.1 hs)]
    | succ k ih =>
      intro s hs
      rw [cellFold, cellFold]
      refine congrArg (1 + ·) (congrArg List.sum (List.map_congr_left fun g _ => ?_))
      refine Finset.sum_congr rfl fun c hc => ?_
      have := rank_lt_of_isChild hM (mem_children.1 (Finset.mem_filter.1 hc).1)
      rw [ih c (by omega)]
  induction k, hs using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [step k s hk, ih]

/-- **the recursion** of the count along the paths of world states.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: the laws of the form of `M`
* `πr`: the robot's policy
* `h`: the human
* `a`, `ζ`: the discount per step and the exponent
* `s`: the state

The result is `V(s) = 1 + Σ_g Σ_{c ∈ g} (a P(s → c | g))^ζ V(c)`. -/
theorem cellFold_eq {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (a ζ : ℝ) (s : St) :
    M.cellFold πr h a ζ (M.rank s) s = 1 + ((M.goals h).map fun g =>
      ∑ c ∈ (M.children s).filter fun c => M.target g c = true,
        (a * (M.stepLaw πr (M.cond h g) s).toFinsupp c) ^ ζ *
          M.cellFold πr h a ζ (M.rank c) c).sum := by
  rw [← cellFold_of_rank_le hM πr h a ζ (Nat.le_succ (M.rank s)), cellFold]
  refine congrArg (1 + ·) (congrArg List.sum (List.map_congr_left fun g _ => ?_))
  refine Finset.sum_congr rfl fun c hc => ?_
  have := rank_lt_of_isChild hM (mem_children.1 (Finset.mem_filter.1 hc).1)
  rw [cellFold_of_rank_le hM πr h a ζ this.le]

/-- **a sum over the goals and the states in them is a sum over the states**, if the goals are the
cells of the information map.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `O`: the information states (implicit)
* `A`: the values (implicit)
* `[AddCommMonoid A]`: they are added
* `M`: the model (implicit)
* `hM`: `M.WF`
* `b`: the information maps (implicit)
* `hb`: the goals are the cells of `b`
* `h`: the human (implicit)
* `lab`: the goal of each state (implicit)
* `hlab`: it is listed and is the cell of the state
* `S`: the states
* `F`: the term of a goal and a state in it

The result is `Σ_g Σ_{c ∈ S, c ∈ g} F g c = Σ_{c ∈ S} F (lab c) c`. -/
theorem sum_cells {A : Type} [AddCommMonoid A] {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF)
    {b : Fin n → St → O} (hb : M.CellGoals b) {h : Fin n} {lab : St → Γ}
    (hlab : ∀ c, lab c ∈ M.goals h ∧ ∀ x, M.target (lab c) x = true ↔ b h x = b h c)
    (S : Finset St) (F : Γ → St → A) :
    ((M.goals h).map fun g => ∑ c ∈ S.filter fun c => M.target g c = true, F g c).sum =
      ∑ c ∈ S, F (lab c) c := by
  classical
  rw [← List.sum_toFinset _ (hM.goals_nodup h)]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (lab c)]
  · rw [ite_eq_left (((hlab c).2 c).2 rfl)]
  · intro g hg hne
    refine ite_eq_right fun hc => hne ?_
    obtain ⟨x, hx⟩ := (hb h).1 g (List.mem_toFinset.1 hg)
    exact ((hb h).2 c).unique ⟨List.mem_toFinset.1 hg, fun y => by rw [hx y, (hx c).1 hc]⟩
      (hlab c)
  · exact fun hno => absurd (List.mem_toFinset.2 (hlab c).1) hno

end RoundModel

/-- **The count along the paths of world states, with the aims at the observations**: N2 over the
world successors, where the step to `c` has the probability `P(s → c | aim at the goal of c)`. With
the cells of the information map as goals, the states that the human does not tell apart are
waypoints of their own, and it aims at their observation.

* `a`: the discount per step
* `ζ`: the exponent

The result is a count on models with information states; it ignores the waits. -/
noncomputable def cellCount (a ζ : ℝ) : InfoCountObject ℝ where
  val M πr h s := M.toRoundModel.cellFold πr h a ζ (M.rank s) s

/-- the count along the paths of world states, in terms of the joined pairs of the successors.

* `a`, `ζ`: the discount per step and the exponent
* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`: as in `InfoModel` (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `b`: the information maps of the humans (implicit)
* `hb`: the goals are the cells of `b`
* `bR`: the information map of the robot
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is `V(s) = 1 + Σ (a q)^ζ v` over the joined pairs `(q, v)`. -/
theorem cellCount_eq (a ζ : ℝ) {n : ℕ} {St Ar Ah Γ O : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    (hM : M.WF) {b : Fin n → St → O} (hb : M.CellGoals b) (bR : St → O) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (s : St) : (cellCount a ζ).val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s =
      1 + ((cellPairs (cellCount a ζ) M b bR πr h s).join.map fun p =>
        (a * p.1) ^ ζ * p.2).sum := by
  obtain ⟨lab, hlab, hj⟩ := cellPairs_join (cellCount a ζ) hM hb bR πr h s
  show M.cellFold πr h a ζ (M.rank s) s = _
  rw [RoundModel.cellFold_eq hM.form, hj, Multiset.map_map]
  exact congrArg (1 + ·) (RoundModel.sum_cells hM hb hlab (M.children s) _)

/-- **the count along the paths of world states meets REC**, on the pairs of the world successors
alone, for every exponent.

* `a`, `ζ`: the discount per step and the exponent

The result is `AxiomRecObsBlind (cellCount a ζ)`. -/
theorem cellCount_rec (a ζ : ℝ) : AxiomRecObsBlind (cellCount a ζ) := by
  rintro m m' v v' e ⟨n, St, Ar, Ah, Γ, O, M, b, bR, πr, h, s, hA, hm, rfl⟩
    ⟨n', St', Ar', Ah', Γ', O', M', b', bR', πr', h', s', hA', hm', rfl⟩
  rw [cellCount_eq a ζ hA.wf hA.cells, cellCount_eq a ζ hA'.wf hA'.cells, hm, hm', e]

/-- **the count along the paths of world states is N2 with full information**.

* `a`, `ζ`: the discount per step and the exponent

The result is `AxiomG4Unit (cellCount a ζ) a ζ`. -/
theorem cellCount_full (a ζ : ℝ) : AxiomG4Unit (cellCount a ζ) a ζ := by
  intro n St Ar Ah Γ M πr h s hA
  have : NeZero n := ⟨fun hn => (hn ▸ h).elim0⟩
  have hO := obsAdm_full hA
  have hM : M.WF := hA.1.1
  show M.cellFold πr h a ζ (M.rank s) s = _
  have hex : ∀ c, ∃ g, g ∈ M.goals h ∧ ∀ x, M.target g x = true ↔ x = c :=
    fun c => ((hA.1.2.1 h).2 c).exists
  choose lab hlab using hex
  suffices ∀ k s, M.rank s < k →
      M.cellFold πr h a ζ (M.rank s) s = (n2Count a ζ).val M πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    rw [RoundModel.cellFold_eq hM.form, n2Count_eq_sum a ζ hM.form]
    refine congrArg (1 + ·) ((RoundModel.sum_cells hM hO.cells hlab (M.children s) _).trans ?_)
    refine Finset.sum_congr rfl fun c hc => ?_
    have := RoundModel.rank_lt_of_isChild hM.form (RoundModel.mem_children.1 hc)
    rw [ih c (by omega), RoundModel.aimProb_eq hA.1.2.1 (hlab c).1 (hlab c).2]

/-- **With observed states as waypoints, REC on the world successors and N2 with full information
select the count** (step G4, the note's Section 5.4), at unit waits: it is `cellCount a ζ`, N2 along
the paths of world states with the aims at the observations.

**Status**: proved in Lean (`obsReadingRec`).

The result is the proposition. -/
def ObsReadingRec : Prop :=
  ∀ (V : InfoCountObject ℝ) (a ζ : ℝ), 0 < a → 0 < ζ → AxiomG4Unit V a ζ → AxiomRecObsBlind V →
    ∀ {n : ℕ} {St Ar Ah Γ O : Type} (M : RoundModel n St Ar Ah Γ ℝ) (b : Fin n → St → O)
      (bR : St → O) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), ObsAdm M b bR πr →
      V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s =
        (cellCount a ζ).val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s

/-- `ObsReadingRec` holds: both counts meet the recursion of `obsReadingBlind`, so they agree by
induction on the rank.

The result is `ObsReadingRec`. -/
theorem obsReadingRec : ObsReadingRec := by
  intro V a ζ ha hζ hF hR n St Ar Ah Γ O M b bR πr h s hA
  suffices ∀ k s, M.rank s < k → V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s =
      (cellCount a ζ).val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s from
    this _ s (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    have e : cellPairs V M b bR πr h s = cellPairs (cellCount a ζ) M b bR πr h s := by
      unfold cellPairs
      refine congrArg (Multiset.filter fun p => p ≠ 0) (Multiset.map_congr rfl fun g _ => ?_)
      refine Multiset.map_congr rfl fun c hc => ?_
      have := RoundModel.rank_lt_of_isChild hA.wf.form
        (RoundModel.mem_children.1 (Finset.mem_filter.1 (Finset.mem_def.2 hc)).1)
      rw [ih c (by omega)]
    rw [obsReadingBlind V a ζ ha hζ hF hR M b bR πr h s hA, cellCount_eq a ζ hA.wf hA.cells, e]

/-- **The count along the paths of world states meets (C1) on the observed sequences if and only
if `ζ = 1`**, for `a > 0`: at `ζ = 1` it is the count of the observed sequences.

* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 < a`

The result is `AxiomC1Obs (cellCount a ζ) ↔ ζ = 1`. -/
theorem cellCount_c1_iff {a ζ : ℝ} (ha : 0 < a) : AxiomC1Obs (cellCount a ζ) ↔ ζ = 1 := by
  refine ⟨fun hC => obsReadingExponentOne _ a ζ ha (cellCount_full a ζ) hC
    (axiomRecObs_of_blind (cellCount_rec a ζ)), ?_⟩
  rintro rfl
  -- at `ζ = 1` the two counts meet the same recursion
  have heq : ∀ {n : ℕ} {St Ar Ah Γ O : Type} (M : RoundModel n St Ar Ah Γ ℝ) (b : Fin n → St → O)
      (bR : St → O) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), ObsAdm M b bR πr →
      (cellCount a 1).val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s =
        (seqCount a 1).val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s := by
    intro n St Ar Ah Γ O M b bR πr h s hA
    rw [seqCount_one]
    show M.cellFold πr h a 1 (M.rank s) s = _
    suffices ∀ k s, M.rank s < k →
        M.cellFold πr h a 1 (M.rank s) s = M.seqSum πr h a (M.rank s) s from
      this _ s (Nat.lt_succ_self _)
    intro k
    induction k with
    | zero => intro s hs; omega
    | succ k ih =>
      intro s hs
      rw [RoundModel.cellFold_eq hA.wf.form, RoundModel.seqSum_eq hA.wf hA.policy]
      refine congrArg (1 + ·) (congrArg List.sum (List.map_congr_left fun g _ => ?_))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      have := RoundModel.rank_lt_of_isChild hA.wf.form
        (RoundModel.mem_children.1 (Finset.mem_filter.1 hc).1)
      rw [ih c (by omega), Real.rpow_one, mul_assoc]
  rintro m v v' ⟨n, St, Ar, Ah, Γ, O, M, b, bR, πr, h, s, hA, hm, rfl⟩
    ⟨n', St', Ar', Ah', Γ', O', M', b', bR', πr', h', s', hA', hm', rfl⟩
  rw [heq M b bR πr h s hA, heq M' b' bR' πr' h' s' hA']
  exact obsC1_eq (seqCount_c1 a 1) hA hA' (hm.trans hm'.symm)

end SafeAgents

import SafeAgents.Models.GoalTypes
import SafeAgents.Power.Axioms.Capability

/-!
# The landing bound gives capability at most volume (plan task 3.5)

Let the landing bound (`WorldModel.LandingBound`, Assumption A of the trajectory-power note) hold
for the cells of a trajectory goal set.  Then the capability of every sequence of cells, leg by
leg under Assumption T ("one target at a time", ruling 19), is at most its volume, from every
state: `WorldModel.seqCap_le_volume`, and for the record
`HumanModel.capBelowVolume_of_landingBound`.  Both rest on `EventGameForm.seqCap_le_prod`: if
every waypoint move lands in the cell of the leg `i` with mass at most `vᵢ`, the capability of
the legs is at most `∏ᵢ vᵢ`.

Specification: `notes/goals.md`, Section 3.  (`notes/model-design.md`, Section 5.6, has a
statement at the finest resolution under a weaker hypothesis, a bound on the law of the next
waypoint; that one is checked on finite models and not proved here.)  The theorems read `seqCap` and
`HumanModel.cap` of the library `Power`, which `Models/` may not import, so they stand here rather
than beside `WorldModel.LandingBound` in `Models/GoalTypes`.
-/

namespace SafeAgents

variable {S : GameSig} {X K D C α : Type}

/-! ### Five facts on weighted lists and products -/

/-- the expectation under weights that are not negative is monotone in the integrand, read at the
listed points of weight other than 0: `∑ᵢ wᵢ f(aᵢ) ≤ ∑ᵢ wᵢ g(aᵢ)`.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `d`: the weighted list
* `hd`: its weights are not negative
* `f`, `g`: the smaller and the larger integrand
* `hfg`: `f a ≤ g a` at every entry `(a, w)` of `d` with `w ≠ 0`

The result is `d.expect f ≤ d.expect g`. -/
private theorem goalExpect_mono [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {d : FinDist K α} (hd : d.NonNeg) {f g : α → K}
    (hfg : ∀ q ∈ d.entries, q.2 ≠ 0 → f q.1 ≤ g q.1) : d.expect f ≤ d.expect g := by
  unfold FinDist.expect
  refine List.sum_le_sum fun q hq => ?_
  by_cases h : q.2 = 0
  · simp [h]
  · simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hfg q hq h) (hd q hq)

/-- the expectation of a constant is the mass times the constant: `∑ᵢ wᵢ b = (∑ᵢ wᵢ) b`.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`: the sums and products of weights
* `d`: the weighted list
* `b`: the constant

The result is `d.expect (fun _ => b) = d.mass * b`. -/
private theorem goalExpect_const [Semiring K] (d : FinDist K α) (b : K) :
    d.expect (fun _ => b) = d.mass * b := by
  simp [FinDist.expect, FinDist.mass, smul_eq_mul, List.sum_map_mul_right]

/-- under a sub-probability, an integrand at most `b ≥ 0` at the charged points has an
expectation at most `b`.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `d`: the weighted list
* `hd`: `d` is a sub-probability
* `f`: the integrand
* `b`: the bound
* `hb`: `0 ≤ b`
* `hf`: `f a ≤ b` at every entry `(a, w)` of `d` with `w ≠ 0`

The result is `d.expect f ≤ b`. -/
private theorem goalExpect_le [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : FinDist K α}
    (hd : d.IsSubProb) {f : α → K} {b : K} (hb : 0 ≤ b)
    (hf : ∀ q ∈ d.entries, q.2 ≠ 0 → f q.1 ≤ b) : d.expect f ≤ b :=
  (goalExpect_mono (g := fun _ => b) hd.1 hf).trans
    ((goalExpect_const d b).le.trans (mul_le_of_le_one_left hb hd.2))

/-- the expectation of `b` times the indicator of a set is the mass of the set times `b`.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`: the sums and products of weights
* `d`: the weighted list
* `c`: the set, as its indicator
* `b`: the constant

The result is `d.expect (fun a => if c a then b else 0) = (d.filter c).mass * b`. -/
private theorem goalExpect_ite [Semiring K] (d : FinDist K α) (c : α → Bool) (b : K) :
    d.expect (fun a => if c a then b else 0) = (d.filter c).mass * b := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect, FinDist.filter, FinDist.mass, smul_eq_mul, mul_ite, mul_zero]
  induction l with
  | nil => simp
  | cons q t ih =>
    by_cases h : c q.1 = true
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, ite_true, ih, add_mul]
    · simp only [List.map_cons, List.sum_cons, List.filter_cons, h, Bool.false_eq_true,
        ite_false, ih, zero_add]

/-- a product of scalars that are not negative is not negative (in an ordered semiring that need
not be commutative).

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `l`: the list of factors
* `h`: every factor is not negative

The result is `0 ≤ l.prod`. -/
private theorem goalProd_nonneg [Semiring K] [PartialOrder K] [IsOrderedRing K] {l : List K}
    (h : ∀ b ∈ l, 0 ≤ b) : 0 ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact mul_nonneg (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-! ### The bound on the capability of a sequence -/

/-- **The capability of a sequence of legs is at most the product of the landing bounds of its
cells.**  If at every charged draw of a waypoint move and for every action of its menu the
landing law gives the cell of the leg `i` at most `vᵢ ≥ 0`, every move has a weight in `[0, 1]`,
each leg's policy is a policy at the draws and the boundary value with `j` cells passed is at
most `∏_{i ≥ j} vᵢ`, then the capability is at most `∏ᵢ vᵢ`, from every state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[WaitWF D]`: the well-formedness of the laws of waiting times (for `G.WF`)
* `G`: the event game form
* `hG`: the laws of `G`
* `w`: the weight of every move (the metric's discounting)
* `hw`: every weight lies in `[0, 1]`
* `legs`: the legs, a state policy and a cell for each target in turn
* `hlegs`: the policy of every leg is a policy at the draws of `G`
* `v`: the bound for each leg
* `hlen`: one bound per leg
* `hv`: the bounds are not negative
* `hland`: the landing bound of each leg's cell, at every charged draw of a waypoint move and
  every action of its menu
* `cont`: the boundary value `cont x j` at a terminal state `x` with `j` cells passed
* `hcont`: `cont x j ≤ ∏_{i ≥ j} vᵢ`
* `x`: the start state

The result is `G.seqCap w legs cont x ≤ ∏ᵢ vᵢ`. -/
theorem EventGameForm.seqCap_le_prod [Semiring K] [PartialOrder K] [IsOrderedRing K]
    [WaitWF D] (G : EventGameForm S X K D) (hG : G.WF) {w : Move S X → K}
    (hw : G.UnitWeight w) (legs : List (Leg S X K)) (hlegs : ∀ l ∈ legs, l.1.IsPolicyAtDraws G)
    (v : List K) (hlen : v.length = legs.length) (hv : ∀ b ∈ v, 0 ≤ b)
    (hland : ∀ (i : ℕ) (st : Leg S X K) (b : K), legs[i]? = some st → v[i]? = some b →
      ∀ x p, (G.pre x).Charges p →
      G.wp p.1 p.2 = true → ∀ a ∈ G.menuAt p.1 p.2, ((G.land p.1 p.2 a).filter st.2).mass ≤ b)
    (cont : X → ℕ → K) (hcont : ∀ x j, cont x j ≤ (v.drop j).prod) (x : X) :
    G.seqCap w legs cont x ≤ v.prod := by
  have hB : ∀ j, 0 ≤ (v.drop j).prod := fun j =>
    goalProd_nonneg fun b hb => hv b (List.mem_of_mem_drop hb)
  have hon : ∀ l ∈ legs, l.1.OnMenu G := fun l hl => (hlegs l hl).onMenu
  set V := linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst legs.length cont)
    (G.seqKernel w legs).toKern with hV
  suffices key : ∀ n, ∀ s : X × ℕ, G.rank s.1 = n → V s ≤ (v.drop s.2).prod by
    simpa [seqCap, hV] using key _ (x, 0) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro ⟨x, j⟩ rfl
  have hrec : V (x, j) = G.seqConst legs.length cont (x, j)
      + (G.seqKernel w legs (x, j)).expect V := by
    rw [hV, G.seqSolve_eq hG.rank_lt w legs hon cont (x, j), FinDist.expect_toFinsupp]
  rw [hrec]
  cases hc : legs[j]? with
  | none =>
    have hj : legs.length ≤ j := List.getElem?_eq_none_iff.1 hc
    have hk : G.seqKernel w legs (x, j) = FinDist.zero := by
      simp [seqKernel, hc]
    rw [hk, List.drop_eq_nil_of_le (hlen ▸ hj)]
    simp [seqConst, hj, FinDist.expect, FinDist.zero]
  | some st =>
    obtain ⟨hjl, hst⟩ := List.getElem?_eq_some_iff.1 hc
    have hjv : j < v.length := hlen ▸ hjl
    have hvj : v[j]? = some v[j] := List.getElem?_eq_getElem hjv
    have hdrop : (v.drop j).prod = v[j] * (v.drop (j + 1)).prod := by
      rw [List.drop_eq_getElem_cons hjv, List.prod_cons]
    have hσ : st.1.IsPolicyAtDraws G := hlegs st (hst ▸ List.getElem_mem hjl)
    have hnot : ¬ legs.length ≤ j := Nat.not_le.2 hjl
    have hexp : (G.seqKernel w legs (x, j)).expect V
        = (G.pre x).expect fun p => (st.1 p.1 p.2).expect fun a =>
            (G.land p.1 p.2 a).expect fun x' =>
              w ⟨x, p.1, p.2, a, x'⟩ * ((if G.wp p.1 p.2 && !st.2 x' then 0 else 1)
                * V (x', if G.wp p.1 p.2 then j + 1 else j)) := by
      simp only [seqKernel, hc, FinDist.expect_map, FinDist.expect_reweight, moveLawAt, moveLaw,
        FinDist.expect_bind, smul_eq_mul]
    by_cases ht : G.isTerminal x = true
    · have he : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
      have h0 : (G.seqKernel w legs (x, j)).expect V = 0 := by
        rw [hexp]
        simp [FinDist.expect, he]
      rw [h0, add_zero]
      simpa [seqConst, hnot, ht] using hcont x j
    · have hc0 : G.seqConst legs.length cont (x, j) = 0 := by
        simp [seqConst, hnot, ht]
      rw [hc0, zero_add, hexp]
      refine goalExpect_le (G.pre_isSubProb hG x) (hB j) ?_
      rintro ⟨⟨e, y⟩, wt⟩ hq hwt
      have hpc : (G.pre x).Charges (e, y) := ⟨wt, hq, hwt⟩
      have hmenu := (hG.menu_ok x (e, y) hpc).1
      refine goalExpect_le (hσ.prob x (e, y) hpc hmenu).isSubProb (hB j) ?_
      rintro ⟨a, wa⟩ ha hwa
      have ham : a ∈ G.menuAt e y := hσ.onMenu e y a ⟨wa, ha, hwa⟩
      have hL := hG.land_prob x (e, y) hpc a ham
      -- the bound at a landing state `x'` charged by the landing law
      have hstep : ∀ x', (G.land e y a).Charges x' →
          0 ≤ w ⟨x, e, y, a, x'⟩ ∧ w ⟨x, e, y, a, x'⟩ ≤ 1 ∧ G.rank x' < G.rank x := by
        intro x' hx'
        have hm : G.IsMove ⟨x, e, y, a, x'⟩ := ⟨hpc, ham, hx'⟩
        exact ⟨(hw _ hm).1, (hw _ hm).2, hG.rank_lt _ hm⟩
      cases hwp : G.wp e y with
      | false =>
        refine goalExpect_le hL.isSubProb (hB j) ?_
        rintro ⟨x', wx⟩ hx hwx
        obtain ⟨hw0, hw1, hlt⟩ := hstep x' ⟨wx, hx, hwx⟩
        have hVx : V (x', j) ≤ (v.drop j).prod := ih _ hlt (x', j) rfl
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, one_mul]
        exact (mul_le_mul_of_nonneg_left hVx hw0).trans (mul_le_of_le_one_left (hB j) hw1)
      | true =>
        have hbound : ((G.land e y a).filter st.2).mass ≤ v[j] :=
          hland j st v[j] hc hvj x (e, y) hpc hwp a ham
        refine (goalExpect_mono (g := fun x' => if st.2 x' then (v.drop (j + 1)).prod else 0)
          hL.1 ?_).trans ?_
        · rintro ⟨x', wx⟩ hx hwx
          obtain ⟨hw0, hw1, hlt⟩ := hstep x' ⟨wx, hx, hwx⟩
          have hVx : V (x', j + 1) ≤ (v.drop (j + 1)).prod := ih _ hlt (x', j + 1) rfl
          cases hcell : st.2 x' with
          | false => simp
          | true =>
            simp only [Bool.true_and, Bool.not_true, Bool.false_eq_true, ite_false, one_mul,
              ite_true]
            exact (mul_le_mul_of_nonneg_left hVx hw0).trans
              (mul_le_of_le_one_left (hB (j + 1)) hw1)
        · rw [goalExpect_ite, hdrop]
          exact mul_le_mul_of_nonneg_right hbound (hB (j + 1))

/-- the mass of a weighted list with weights that are not negative is not negative.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `d`: the weighted list
* `hd`: its weights are not negative

The result is `0 ≤ d.mass`. -/
private theorem goalMass_nonneg [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {d : FinDist K α} (hd : d.NonNeg) : 0 ≤ d.mass :=
  List.sum_nonneg fun b hb => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hb
    exact hd q hq

/-- the factor of a cell in the volume of a trajectory goal is not negative: `0 ≤ Ψ(cell c)/p₀`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `C`: the cell labels
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[WaitWF D]`: the well-formedness of the laws of waiting times (for `W.WF`)
* `W`: the world model, with its importance measure Ψ
* `hW`: the laws of `W`, of which Ψ ≥ 0 is read
* `cell`: the set of states of each cell label
* `p₀`: the precision
* `hp`: `0 ≤ p₀`
* `c`: the cell label

The result is `0 ≤ (W.importance.filter (cell c)).mass / p₀`. -/
private theorem goalCell_nonneg [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (W : WorldModel S X K D) (hW : W.WF) (cell : C → X → Bool) {p₀ : K} (hp : 0 ≤ p₀)
    (c : C) : 0 ≤ (W.importance.filter (cell c)).mass / p₀ :=
  div_nonneg (goalMass_nonneg fun q hq => hW.importance_nonneg q (List.mem_of_mem_filter hq)) hp

/-- **Capability at most volume, for one sequence of cells.**  Let the landing bound hold for the
cells `cell` and the precision `p₀ ≥ 0`, let every move have a weight in `[0, 1]` and let the
policy of each cell of the sequence `l` be a policy at the draws.  If the boundary value with `j`
cells passed is at most the volume of the cells not yet passed, then the capability of `l`, leg
by leg (Assumption T: the policy in force while `c` is the next target is `σ c`), is at most the
volume of `l` in the trajectory goal set, from every state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `C`: the cell labels
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[WaitWF D]`: the well-formedness of the laws of waiting times (for `W.WF`)
* `W`: the world model, with its importance measure Ψ
* `hW`: the laws of `W`
* `cell`: the set of states of each cell label
* `p₀`: the precision of the trajectory goal set
* `hp`: `0 ≤ p₀`
* `hA`: the landing bound for `cell` and `p₀`
* `w`: the weight of every move (the metric's discounting)
* `hw`: every weight lies in `[0, 1]`
* `σ`: the policy in force while each cell is the next target
* `l`: the sequence of cell labels, the goal
* `hσ`: the policy of every cell of `l` is a policy at the draws of the form of `W`
* `cont`: the boundary value `cont x j` at a terminal state `x` with `j` cells passed
* `hcont`: `cont x j` is at most the volume of `l.drop j`, the cells not yet passed
* `x`: the start state

The result is that the capability `seqCap` of the legs `(σ cᵢ, cell cᵢ)` at `x` is at most
`(GoalSet.trajectory W cell p₀).volume l = ∏ᵢ Ψ(cell cᵢ)/p₀`. -/
theorem WorldModel.seqCap_le_volume [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [WaitWF D] (W : WorldModel S X K D) (hW : W.WF) (cell : C → X → Bool) {p₀ : K}
    (hp : 0 ≤ p₀) (hA : W.LandingBound cell p₀) {w : Move S X → K}
    (hw : W.toEventGameForm.UnitWeight w) (σ : C → StatePolicy S X K) (l : List C)
    (hσ : ∀ c ∈ l, (σ c).IsPolicyAtDraws W.toEventGameForm) (cont : X → ℕ → K)
    (hcont : ∀ x j, cont x j ≤ (GoalSet.trajectory W cell p₀).volume (l.drop j)) (x : X) :
    W.toEventGameForm.seqCap w ((l.map σ).zip (l.map cell)) cont x
      ≤ (GoalSet.trajectory W cell p₀).volume l := by
  set f : C → K := fun c => (W.importance.filter (cell c)).mass / p₀ with hf
  have hvol : ∀ l' : List C, (GoalSet.trajectory W cell p₀).volume l' = (l'.map f).prod :=
    fun _ => rfl
  rw [hvol]
  refine W.toEventGameForm.seqCap_le_prod hW.form hw _ ?_ (l.map f) (by simp) ?_ ?_ cont ?_ x
  · rintro ⟨s₁, s₂⟩ hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.of_mem_zip hs).1
    exact hσ c hc
  · intro b hb
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
    exact goalCell_nonneg W hW cell hp c
  · rintro i ⟨s₁, s₂⟩ b hs hb x' p hpc hwp a ha
    rw [List.getElem?_zip_eq_some, List.getElem?_map, List.getElem?_map] at hs
    rw [List.getElem?_map] at hb
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨-, hs₂⟩ := hs
    rw [hc, Option.map_some, Option.some_inj] at hs₂
    rw [← hs₂]
    exact hA x' p hpc hwp a ha c
  · intro x' j
    rw [← List.map_drop]
    exact hcont x' j

/-- **Capability at most volume, read from the record** (`notes/goals.md`, Section 3): if the
relevant humans of the record have the trajectory goal set of `W`, `cell` and `p₀`, the landing
bound holds for these cells, every move has a weight in `[0, 1]`, the record satisfies its laws,
the own policy is a policy and the boundary values are at most 0, then every goal of a relevant
human has a capability (`HumanModel.cap`, leg by leg under Assumption T) at most its volume, at
every state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `C`: the cell labels
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[WaitWF D]`: the well-formedness of the laws of waiting times (for `W.WF`)
* `W`: the world model, with its importance measure Ψ
* `hW`: the laws of `W`
* `cell`: the set of states of each cell label
* `p₀`: the precision of the trajectory goal set
* `hp`: `0 ≤ p₀`
* `hA`: the landing bound for `cell` and `p₀`
* `w`: the weight of every move (the metric's discounting)
* `hw`: every weight lies in `[0, 1]`
* `H`: the record, whose goal families are goal sets of lists of cells, with cells as aims
* `hH`: the laws of the record at the form of `W`
* `htraj`: every relevant human has the trajectory goal set of `W`, `cell` and `p₀`
* `π`: the profile of the modeller's own movers
* `hπ`: `π` is a policy
* `x₀`: a state at which `h` is relevant
* `h`: the human
* `hh`: `h` is relevant at `x₀`
* `cont`: the boundary values at terminal states, by the number of cells passed
* `hcont`: every boundary value is at most 0

The result is `CapBelowVolume` of the goal set of `h`, with the capability `H.cap`, at every
state. -/
theorem HumanModel.capBelowVolume_of_landingBound [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [WaitWF D] (W : WorldModel S X K D) (hW : W.WF)
    (cell : C → X → Bool) {p₀ : K} (hp : 0 ≤ p₀) (hA : W.LandingBound cell p₀)
    {w : Move S X → K} (hw : W.toEventGameForm.UnitWeight w)
    {H : HumanModel S (GoalSet (List C) C X K) C X K}
    (hH : H.WF W.toEventGameForm GoalSet.toGoalFamily) (htraj : H.TrajectoryGoals W cell p₀)
    {π : Profile S K} (hπ : π.IsPolicy) {x₀ : X} {h : S.M} (hh : h ∈ H.relevant x₀)
    {cont : X → ℕ → K} (hcont : ∀ x j, cont x j ≤ 0) :
    (H.goals h).CapBelowVolume (H.cap W.toEventGameForm w π h cont) fun _ => True := by
  intro l hl x _
  have hg : H.goals h = GoalSet.trajectory W cell p₀ := htraj x₀ h hh
  have hσ : ∀ c ∈ l, (H.aimed W.toEventGameForm π h c).IsPolicyAtDraws W.toEventGameForm :=
    fun c hc => HumanModel.aimed_isPolicy hH hπ hh hl (by rw [hg]; exact hc)
  have hnn : ∀ j, 0 ≤ (GoalSet.trajectory W cell p₀).volume (l.drop j) := fun j =>
    goalProd_nonneg fun b hb => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb
      exact goalCell_nonneg W hW cell hp c
  show H.capability W.toEventGameForm w π h cont ((H.goals h).meaning l) ((H.goals h).aims l) x
    ≤ (H.goals h).volume l
  rw [hg]
  exact W.seqCap_le_volume hW cell hp hA hw _ l hσ cont (fun x j => (hcont x j).trans (hnn j)) x

end SafeAgents

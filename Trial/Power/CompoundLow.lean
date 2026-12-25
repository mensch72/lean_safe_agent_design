import Trial.Power.CompoundRec

/-!
# Trial: the powerlessness count of the compound model

The count-level part of level L of the candidate metric (the public note "A candidate power metric
for a hierarchy of models", section "Levels T and L"), over any field; the level in bits is in
`Trial/Power/CompoundMetric.lean`.

* **The powerlessness count** (`Hierarchy.lowCount`): the solution `V_L` of the linear system of
  the note on the situations: at a settled situation `s` off the edge
  `V_L(s) = E[low(s) tw(D) + e^(−ω_r D) ∑_s′ R(s′ | s, x′) V_L(s′)]` over the move of the finest
  model under `π⁰_H` and `π_r` (`lowCount_handover`), at the edge `V̄_L`, at a hand-over the mean
  (`lowCount_hand`). The weight `low(s)` of the moment, `2^(−η P(s))` in the note, is an argument
  here, and so is `tw`, the weight `(1 − e^(−ω_r d))/ω_r` of a stay of length `d`.
* **Well defined** (`lowKern_rankDecreasing`, `lowCount_unique`) if hand-overs and the moves under
  `π⁰_H` lower the rank (`Hierarchy.HandLaw`, `Hierarchy.FlowLaw`).
* **The scale** (`lowCount_const`): if the weight of every moment is `u` and the play goes on like
  that beyond the edge (`V̄_L = u/ω_r`), then `V_L = u/ω_r`; so `L = P − (1/η) log₂ (1/ω_r)`.

The values of the robot's actions are in `Trial/Power/CompoundAct.lean`.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the expectation of a constant is the constant times the mass.

* `K`: the scalars (implicit)
* `α`: the outcomes (implicit)
* `[Field K]`: the scalars form a field
* `d`: the law
* `r`: the constant

The result is `Meas.expect d (fun _ => r) = r * Meas.mass d`. -/
theorem compound_expect_const {K α : Type} [Field K] (d : Meas K α) (r : K) :
    Meas.expect d (fun _ => r) = r * Meas.mass d := by
  have e := Meas.expect_smul_fun (V := K) d r (fun _ : α => (1 : K))
  simp only [smul_eq_mul, mul_one] at e
  rw [e, Meas.mass_eq_expect]

namespace Hierarchy

variable {K D H A Ar ι : Type} {St : ι → Type} [Field K] (Hy : Hierarchy K D H A Ar ι St)

/-- **The moves under the behaviour that aims at nothing**, discounted: from a situation whose
finest state `x` is not terminal, the landing `x′` of a move of duration `d` gets the weight of
the move times `discR d`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `discR`: the robot's discount of a duration, `e^(−ω_r d)` in the note
* the last argument: the situation

The result is a weighted law on the situations. -/
noncomputable def flowKern (discR : D → K) : Sit ι St → Meas K (Sit ι St)
  | [] => 0
  | ix :: up =>
    if (Hy.model ix.1).terminal ix.2 then 0
    else Meas.bind ((Hy.model ix.1).moveLaw ix.2) fun m =>
      discR m.1 • Meas.pure ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)

/-- the kernel of the moves under `π⁰_H` at a chain with a first state, unfolded.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `discR`: the robot's discount of a duration
* `ix`: the first state
* `up`: the chain above

The result is the equation of `Hy.flowKern discR (ix :: up)` with its two cases. -/
theorem flowKern_cons (discR : D → K) (ix : Σ i, St i) (up : Sit ι St) :
    Hy.flowKern discR (ix :: up) = if (Hy.model ix.1).terminal ix.2 then 0
      else Meas.bind ((Hy.model ix.1).moveLaw ix.2) fun m =>
        discR m.1 • Meas.pure ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := rfl

/-- **The kernel of the powerlessness count**: at a situation that is not settled the hand-over,
undiscounted; at a settled situation the discounted moves (`flowKern`).

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `discR`: the robot's discount of a duration

The result is a kernel on the situations. -/
noncomputable def lowKern (discR : D → K) : Kern K (Sit ι St) (Sit ι St) := fun s =>
  (Hy.hand s).getD (Hy.flowKern discR s)

/-- the expected weight of the time spent in the present state until the move ends.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `tw`: the weight of a stay of a given duration, `(1 − e^(−ω_r d))/ω_r` in the note
* the last argument: the situation

The result is a scalar (0 for the empty list, which is no situation). -/
noncomputable def stayOf (tw : D → K) : Sit ι St → K
  | [] => 0
  | ix :: _ => Meas.expect ((Hy.model ix.1).moveLaw ix.2) fun m => tw m.1

/-- **The constant of the powerlessness count**: 0 at a hand-over (it takes no time), the
continuation powerlessness at the edge, and `low(s)` times the weight of the stay elsewhere.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `low`: the powerlessness of each situation, `2^(−η P(s))` in the note
* `tw`: the weight of a stay of a given duration
* `VLbar`: the continuation powerlessness `V̄_L` at the edge
* `s`: the situation

The result is a scalar. -/
noncomputable def lowConst (low : Sit ι St → K) (tw : D → K) (VLbar : Sit ι St → K)
    (s : Sit ι St) : K :=
  if (Hy.hand s).isSome then 0 else if Hy.atEdge s then VLbar s else low s * Hy.stayOf tw s

/-- **The powerlessness count** `V_L` of the note: discounted powerlessness added up over the
play that the robot expects, as the solution of its linear system on the situations, by the
core's `linSolve` (`lowCount_handover` is the note's equation).

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `low`: the powerlessness of each situation, `2^(−η P(s))` in the note
* `tw`: the weight of a stay of a given duration, `(1 − e^(−ω_r d))/ω_r` in the note
* `discR`: the robot's discount of a duration, `e^(−ω_r d)` in the note
* `VLbar`: the continuation powerlessness `V̄_L` at the edge

The result is a function from the situations to the scalars. -/
noncomputable def lowCount (low : Sit ι St → K) (tw discR : D → K) (VLbar : Sit ι St → K) :
    Sit ι St → K :=
  linSolve Hy.rank (Hy.lowConst low tw VLbar) (Hy.lowKern discR)

/-- **The moves under `π⁰_H` lower the rank**: the counterpart of `WayLaw` for `moveLaw`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy

The result is a proposition. -/
def FlowLaw : Prop :=
  ∀ (i : ι) (x : St i) (up : Sit ι St), Hy.hand ((⟨i, x⟩ : Σ i, St i) :: up) = none →
    (Hy.model i).terminal x = false → ∀ m ∈ ((Hy.model i).moveLaw x).support,
      Hy.rank ((⟨i, m.2⟩ : Σ i, St i) :: up) < Hy.rank ((⟨i, x⟩ : Σ i, St i) :: up)

/-- **The powerlessness count is well defined**: under the rank laws its kernel lowers the rank.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`: hand-overs lower the rank
* `hf`: moves under `π⁰_H` lower the rank
* `discR`: the robot's discount of a duration

The result is `RankDecreasing Hy.rank (Hy.lowKern discR)`. -/
theorem lowKern_rankDecreasing (hh : Hy.HandLaw) (hf : Hy.FlowLaw) (discR : D → K) :
    RankDecreasing Hy.rank (Hy.lowKern discR) := by
  intro s s' hs'
  unfold lowKern at hs'
  cases hμ : Hy.hand s with
  | some μ =>
    rw [hμ] at hs'
    exact hh s μ hμ s' hs'
  | none =>
    rw [hμ] at hs'
    change s' ∈ (Hy.flowKern discR s).support at hs'
    cases s with
    | nil => exact absurd hs' (by simp [flowKern])
    | cons ix up =>
      rw [flowKern_cons] at hs'
      split_ifs at hs' with ht
      · exact absurd hs' (by simp)
      · obtain ⟨m, hm, hms⟩ := Finsupp.mem_support_finsetSum s' hs'
        have h1 : s' ∈ ({(⟨ix.1, m.2⟩ : Σ i, St i) :: up} : Finset (Sit ι St)) :=
          Finsupp.support_single_subset (Finsupp.support_smul (Finsupp.support_smul hms))
        rw [Finset.mem_singleton] at h1
        subst h1
        exact hf ix.1 ix.2 up hμ (by simpa using ht) m hm

/-- **Uniqueness of the powerlessness count**: every solution of the linear system is `V_L`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`, `hf`: the rank laws
* `low`, `tw`, `discR`, `VLbar`: as in `lowCount`
* `v`: a candidate solution
* `hv`: `v` solves the system at every situation

The result is `v = Hy.lowCount low tw discR VLbar`. -/
theorem lowCount_unique (hh : Hy.HandLaw) (hf : Hy.FlowLaw) (low : Sit ι St → K) (tw discR : D → K)
    (VLbar v : Sit ι St → K)
    (hv : ∀ s, v s = Hy.lowConst low tw VLbar s + Meas.expect (Hy.lowKern discR s) v) :
    v = Hy.lowCount low tw discR VLbar :=
  linSolve_unique (Hy.lowKern_rankDecreasing hh hf discR) _ v hv

/-- **A hand-over averages the powerlessness count** and adds nothing: it takes no time.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`, `hf`: the rank laws
* `low`, `tw`, `discR`, `VLbar`: as in `lowCount`
* `s`: the situation (implicit)
* `μ`: the law of the hand-over (implicit)
* `hμ`: the hand-over at `s` has the law `μ`

The result is `Hy.lowCount … s = Meas.expect μ (Hy.lowCount …)`. -/
theorem lowCount_hand (hh : Hy.HandLaw) (hf : Hy.FlowLaw) (low : Sit ι St → K) (tw discR : D → K)
    (VLbar : Sit ι St → K) {s : Sit ι St} {μ : Meas K (Sit ι St)} (hμ : Hy.hand s = some μ) :
    Hy.lowCount low tw discR VLbar s = Meas.expect μ (Hy.lowCount low tw discR VLbar) := by
  have e : Hy.lowCount low tw discR VLbar s = Hy.lowConst low tw VLbar s +
      Meas.expect (Hy.lowKern discR s) (Hy.lowCount low tw discR VLbar) :=
    linSolve_eq (Hy.lowKern_rankDecreasing hh hf discR) _ s
  have hc : Hy.lowConst low tw VLbar s = 0 := by simp [lowConst, hμ]
  have hk : Hy.lowKern discR s = μ := by simp [lowKern, hμ]
  rw [e, hc, hk, zero_add]

/-- **The powerlessness count at the edge** is the continuation powerlessness.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `low`, `tw`, `discR`, `VLbar`: as in `lowCount`
* `s`: the situation (implicit)
* `hs`: `s` is settled
* `he`: `s` is at the edge

The result is `Hy.lowCount … s = VLbar s`. No rank law is needed. -/
theorem lowCount_edge (low : Sit ι St → K) (tw discR : D → K) (VLbar : Sit ι St → K)
    {s : Sit ι St} (hs : Hy.hand s = none) (he : Hy.atEdge s = true) :
    Hy.lowCount low tw discR VLbar s = VLbar s := by
  have hk : Hy.lowKern discR s = 0 := by
    cases s with
    | nil => simp [lowKern, hs, flowKern]
    | cons ix up =>
      have ht : (Hy.model ix.1).terminal ix.2 = true := he
      simp [lowKern, hs, flowKern, ht]
  have e : Hy.lowCount low tw discR VLbar s = Hy.lowConst low tw VLbar s :=
    linSolve_of_zero (Hy.lowConst low tw VLbar) s hk
  rw [e]
  simp [lowConst, hs, he]

/-- the powerlessness count at a settled situation off the edge, with the landing not settled yet:
the expectation over the move of `low(s) tw(D) + discR(D) V_L(landing)`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`, `hf`: the rank laws
* `low`, `tw`, `discR`, `VLbar`: as in `lowCount`
* `ix`: the state of the finest model (implicit)
* `up`: the chain above (implicit)
* `hs`: the situation `ix :: up` is settled
* `ht`: the state of the finest model is not terminal

The result is that equation. -/
theorem lowCount_move (hh : Hy.HandLaw) (hf : Hy.FlowLaw) (low : Sit ι St → K) (tw discR : D → K)
    (VLbar : Sit ι St → K) {ix : Σ i, St i} {up : Sit ι St}
    (hs : Hy.hand (ix :: up) = none) (ht : (Hy.model ix.1).terminal ix.2 = false) :
    Hy.lowCount low tw discR VLbar (ix :: up) =
      Meas.expect ((Hy.model ix.1).moveLaw ix.2) fun m => low (ix :: up) * tw m.1 +
        discR m.1 * Hy.lowCount low tw discR VLbar ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by
  have e : Hy.lowCount low tw discR VLbar (ix :: up) = Hy.lowConst low tw VLbar (ix :: up) +
      Meas.expect (Hy.lowKern discR (ix :: up)) (Hy.lowCount low tw discR VLbar) :=
    linSolve_eq (Hy.lowKern_rankDecreasing hh hf discR) _ _
  have hc : Hy.lowConst low tw VLbar (ix :: up) =
      Meas.expect ((Hy.model ix.1).moveLaw ix.2) fun m => low (ix :: up) * tw m.1 := by
    have e1 := Meas.expect_smul_fun (V := K) ((Hy.model ix.1).moveLaw ix.2) (low (ix :: up))
      (fun m => tw m.1)
    simp only [smul_eq_mul] at e1
    rw [e1]
    simp [lowConst, hs, atEdge, ht, stayOf]
  have hk : Hy.lowKern discR (ix :: up) = Meas.bind ((Hy.model ix.1).moveLaw ix.2) fun m =>
      discR m.1 • Meas.pure ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by
    simp [lowKern, hs, flowKern, ht]
  rw [e, hc, hk, Meas.expect_bind, Meas.expect_add_fun]
  refine congrArg (_ + ·) (Meas.expect_congr fun m _ => ?_)
  rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]

/-- **The powerlessness count is its expectation under the law of the settled situation**, at
every situation: hand-overs add no powerlessness.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`, `hf`: the rank laws
* `low`, `tw`, `discR`, `VLbar`: as in `lowCount`
* `s`: the situation

The result is `Hy.lowCount … s = Meas.expect (Hy.settle s) (Hy.lowCount …)`. -/
theorem lowCount_settle (hh : Hy.HandLaw) (hf : Hy.FlowLaw) (low : Sit ι St → K)
    (tw discR : D → K) (VLbar : Sit ι St → K) (s : Sit ι St) :
    Hy.lowCount low tw discR VLbar s =
      Meas.expect (Hy.settle s) (Hy.lowCount low tw discR VLbar) := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | none => rw [Hy.settle_none hμ, Meas.expect_pure]
    | some μ =>
      rw [Hy.settle_some hh hμ, Meas.expect_bind, Hy.lowCount_hand hh hf low tw discR VLbar hμ]
      exact Meas.expect_congr fun s' hs' => ih (Hy.rank s') (hn ▸ hh s μ hμ s' hs') s' rfl

/-- **The equation of the note for `V_L`**: at a settled situation `s = ⟨i, x⟩ :: up` off the edge
`V_L(s) = E[low(s) tw(D) + discR(D) ∑_s′ R(s′ | s, x′) V_L(s′)]`, the move of duration `D` and
landing `x′` drawn from the finest model under `π⁰_H` and `π_r`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`, `hf`: the rank laws
* `low`, `tw`, `discR`, `VLbar`: as in `lowCount`
* `ix`: the state of the finest model (implicit)
* `up`: the chain above (implicit)
* `hs`: the situation `ix :: up` is settled
* `ht`: the state of the finest model is not terminal

The result is that equation. -/
theorem lowCount_handover (hh : Hy.HandLaw) (hf : Hy.FlowLaw) (low : Sit ι St → K)
    (tw discR : D → K) (VLbar : Sit ι St → K) {ix : Σ i, St i} {up : Sit ι St}
    (hs : Hy.hand (ix :: up) = none) (ht : (Hy.model ix.1).terminal ix.2 = false) :
    Hy.lowCount low tw discR VLbar (ix :: up) =
      Meas.expect ((Hy.model ix.1).moveLaw ix.2) fun m => low (ix :: up) * tw m.1 +
        discR m.1 * Meas.expect (Hy.settle ((⟨ix.1, m.2⟩ : Σ i, St i) :: up))
          (Hy.lowCount low tw discR VLbar) := by
  rw [Hy.lowCount_move hh hf low tw discR VLbar hs ht]
  refine Meas.expect_congr fun m _ => ?_
  rw [← Hy.lowCount_settle hh hf low tw discR VLbar]

/-- **The scale of `V_L`** (the check of the note, with the play going on beyond the edge): if the
powerlessness of every moment is `u`, the weight of a stay is `(1 − discR d)/ω`, every law has the
mass 1 and the continuation powerlessness is `u/ω`, then `V_L = u/ω` at every situation.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`, `hf`: the rank laws
* `hmh`: every hand-over has the mass 1
* `hmm`: every move under `π⁰_H` has the mass 1
* `discR`: the robot's discount of a duration
* `u`: the powerlessness of every moment
* `ω`: the robot's discount rate
* `hω`: `ω` is not 0
* `s`: the situation

The result is `Hy.lowCount (fun _ => u) (fun d => (1 - discR d) / ω) discR (fun _ => u / ω) s =
u / ω`. -/
theorem lowCount_const (hh : Hy.HandLaw) (hf : Hy.FlowLaw)
    (hmh : ∀ s μ, Hy.hand s = some μ → Meas.mass μ = 1)
    (hmm : ∀ i x, (Hy.model i).terminal x = false → Meas.mass ((Hy.model i).moveLaw x) = 1)
    (discR : D → K) (u : K) {ω : K} (hω : ω ≠ 0) (s : Sit ι St) :
    Hy.lowCount (fun _ => u) (fun d => (1 - discR d) / ω) discR (fun _ => u / ω) s = u / ω := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | some μ =>
      rw [Hy.lowCount_hand hh hf _ _ _ _ hμ,
        Meas.expect_congr fun s' hs' => ih (Hy.rank s') (hn ▸ hh s μ hμ s' hs') s' rfl,
        compound_expect_const, hmh s μ hμ, mul_one]
    | none =>
      cases he : Hy.atEdge s with
      | true => exact Hy.lowCount_edge _ _ _ _ hμ he
      | false =>
        cases s with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          have ht : (Hy.model ix.1).terminal ix.2 = false := he
          have hc : ∀ m ∈ ((Hy.model ix.1).moveLaw ix.2).support, u * ((1 - discR m.1) / ω) +
              discR m.1 * Hy.lowCount (fun _ => u) (fun d => (1 - discR d) / ω) discR
                (fun _ => u / ω) ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) = u / ω := fun m hm => by
            rw [ih _ (hn ▸ hf ix.1 ix.2 up hμ ht m hm) _ rfl]
            field_simp
            ring
          rw [Hy.lowCount_move hh hf _ _ _ _ hμ ht, Meas.expect_congr hc,
            compound_expect_const, hmm ix.1 ix.2 ht, mul_one]

end Hierarchy

end SafeAgents

import Trial.Power.CompoundAxioms
import Trial.Power.CompoundMerge
import Trial.Power.WholeCountWait

/-!
# Trial: what a count reads of a hierarchy

The data on which the axioms of the count `V` are stated (`Trial/Power/WholeCountAxioms.lean`),
for a hierarchy with real weights and real durations.

* **A waypoint** (`WayDatum`): the weight of the action that the human aims with, the volume of the
  state, the law of the wait, and the count after it. A goal is a path; the waypoint `e` reached
  through the waypoint `k` is again a waypoint (`WayDatum.after`), with the products of the weights
  and of the volumes and the law of the total wait.
* **The waypoints of a situation** (`Hierarchy.wayData`), one for each pair of a waypoint `(a, x′)`
  of the model and a settled situation `s′` that the hand-overs lead to from `x′`.
  `Hierarchy.Shows`: a settled situation, not at the edge, whose waypoints have given data.
* **The classes of hierarchies** (`HierClass`, `CountClass`, `HierClass.Rich`) on which the axioms
  are asked: all sound hierarchies, or fewer, as long as the small ones of one model are among them.
* `Hierarchy.metricV_eq_dataCount`: the note's count is a function of these data (`dataCount`).

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeCount

variable {H A Ar ι : Type} {St : ι → Type}

/-- **What a count reads of one waypoint** (for review), for a human `h`: the waypoint is a pair
`(a, x′)` of an action of the human and a state, and a settled situation `s′` to which the
hand-overs lead from `x′`, with the probability `R(s′)`. -/
@[ext] structure WayDatum where
  /-- the weight `Ψ_h(a)` of the action; 1 if the human has no action in this move -/
  act : ℝ
  /-- the volume `Ψ(x′) R(s′)/p₀` of the state, in units of the yardstick `p₀` -/
  vol : ℝ
  /-- the law `μ` of the wait until the waypoint, on the event that it is reached if the human aims
  at it; the mass of `μ` is the probability of reaching it -/
  law : Meas ℝ ℝ
  /-- the count after the waypoint, `V(s′)` -/
  later : ℝ

namespace WayDatum

/-- **The waypoint `e`, reached through the waypoint `k`**: the path has the product of the weights,
the product of the volumes and the law of the total wait.

* `k`: the waypoint in between
* `e`: the waypoint after it

The result is a waypoint. -/
noncomputable def after (k e : WayDatum) : WayDatum where
  act := k.act * e.act
  vol := k.vol * e.vol
  law := waitConv k.law e.law
  later := e.later

/-- **One volume**: the weight of the action is made a factor of the volume.

* `e`: the waypoint

The result is a waypoint with `act = 1` and the volume `e.act * e.vol`. -/
def joint (e : WayDatum) : WayDatum := ⟨1, e.act * e.vol, e.law, e.later⟩

/-- **The data that a sound hierarchy can have.**

* `e`: the waypoint

The result is a proposition, the conjunction of the fields. -/
structure Good (e : WayDatum) : Prop where
  /-- the weight of the action is positive -/
  act_pos : 0 < e.act
  /-- the volume is positive -/
  vol_pos : 0 < e.vol
  /-- the wait has a law of a wait -/
  wait : IsWaitLaw e.law
  /-- the count after the waypoint is at least 1 -/
  one_le : 1 ≤ e.later

end WayDatum

/-- **The count of the note as a function of the data** of the waypoints,
`1 + ∑ v^(1−ζ) (∫ e^(−ω d) dμ(d))^ζ x`.

* `ζ`: the exponent
* `ω`: the discount rate of the humans
* `m`: the waypoints

The result is a real. -/
noncomputable def dataCount (ζ ω : ℝ) (m : Multiset WayDatum) : ℝ :=
  1 + (m.map fun e =>
    termReal ζ (e.act * e.vol) (Meas.expect e.law (expFactor ω)) * e.later).sum

namespace Hierarchy

/-- **The waypoints of a situation** (for review), as a count reads them: for every waypoint
`(a, x′)` of the model of the situation and every settled situation `s′` to which the hand-overs
lead from `x′`, with the probability `R(s′)`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `p₀`: the yardstick, the weight of volume 1
* `V`: the count after a waypoint
* `h`: the human
* the last argument: the situation

The result is a finite multiset of waypoints. -/
noncomputable def wayData (Hy : Hierarchy ℝ ℝ H A Ar ι St) (p₀ : ℝ) (V : Sit ι St → ℝ) (h : H) :
    Sit ι St → Multiset WayDatum
  | [] => 0
  | ix :: up => ((Hy.model ix.1).ways h ix.2).val.bind fun y =>
      (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).support.val.map fun s' =>
        { act := y.1.elim 1 ((Hy.model ix.1).actW h)
          vol := (Hy.model ix.1).stateW y.2 *
            Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' / p₀
          law := Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' •
            (Hy.model ix.1).aimLaw h ix.2 y
          later := V s' }

/-- **A situation shows the data `m`** (for review): no hand-over is due, the state is not at the
edge, and `m` are the waypoints.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `p₀`: the yardstick
* `V`: the count after a waypoint
* `h`: the human
* `s`: the situation
* `m`: the data

The result is a proposition, the conjunction of the fields. -/
structure Shows (Hy : Hierarchy ℝ ℝ H A Ar ι St) (p₀ : ℝ) (V : Sit ι St → ℝ) (h : H)
    (s : Sit ι St) (m : Multiset WayDatum) : Prop where
  /-- no hand-over is due -/
  settled : Hy.hand s = none
  /-- the state is not at the edge -/
  inside : Hy.atEdge s = false
  /-- the waypoints have these data -/
  data : Hy.wayData p₀ V h s = m

end Hierarchy

/-- **A class of hierarchies with edge values**: the places on which an axiom of a count is asked.

* `H`: the humans
* `A`: the humans' actions
* `Ar`: the robot's actions

The result is the type of such classes. -/
abbrev HierClass (H A Ar : Type) : Type 1 :=
  ∀ (ι : Type) (St : ι → Type), Hierarchy ℝ ℝ H A Ar ι St → (H → Sit ι St → ℝ) → Prop

/-- **The class of all sound hierarchies** (for review): the ranks are lawful, the weights are
positive, the laws are laws, no wait is negative and the counts at the edge are at least 1.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `ι`, `St`: the nodes of the tree and the states of their models
* `Hy`: the hierarchy
* `Vbar`: the counts at the edge

The result is a proposition, the conjunction of the fields. -/
structure CountClass (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (Vbar : H → Sit ι St → ℝ) : Prop where
  /-- the ranks are lawful -/
  lawful : Hy.Lawful
  /-- the data are sound -/
  sound : Hy.Sound
  /-- no wait until a waypoint is negative -/
  wait_nonneg : ∀ i h x y, ∀ d ∈ ((Hy.model i).aimLaw h x y).support, 0 ≤ d
  /-- the counts at the edge are at least 1 -/
  one_le : ∀ h s, 1 ≤ Vbar h s

/-- **A rich class** (for review): between the sound hierarchies of one model in which every move
lowers the rank and takes no negative time, and all sound hierarchies. The axioms on such a class
determine the count on it.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `𝒟`: the class

The result is a proposition, the conjunction of the fields. -/
structure HierClass.Rich (𝒟 : HierClass H A Ar) : Prop where
  /-- the hierarchies of the class are sound -/
  sound : ∀ {ι St} {Hy : Hierarchy ℝ ℝ H A Ar ι St} {Vbar}, 𝒟 ι St Hy Vbar →
    CountClass ι St Hy Vbar
  /-- the small hierarchies of one model are in the class -/
  small : ∀ {X : Type} {Hy : Hierarchy ℝ ℝ H A Ar Unit fun _ => X} {Vbar},
    CountClass Unit (fun _ => X) Hy Vbar → Hy.IsTree → Hy.FlowLaw →
      (∀ i x, (Hy.model i).terminal x = false →
        ∀ m ∈ ((Hy.model i).moveLaw x).support, 0 ≤ m.1) → 𝒟 Unit (fun _ => X) Hy Vbar

/-- the class of all sound hierarchies is rich.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)

The result is `HierClass.Rich` for `CountClass`. -/
theorem countClass_rich : HierClass.Rich (H := H) (A := A) (Ar := Ar) CountClass :=
  ⟨fun h => h, fun h _ _ _ => h⟩

namespace Hierarchy

variable {Hy : Hierarchy ℝ ℝ H A Ar ι St} {Vbar : H → Sit ι St → ℝ}

/-- **The hand-overs end at settled situations.**

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `hh`: hand-overs lower the rank
* `s`: the situation
* `s'`: a situation (implicit)
* `hs'`: the law of the settled situation from `s` charges `s'`

The result is `Hy.hand s' = none`. -/
theorem settle_settled {D : Type} {Hy : Hierarchy ℝ D H A Ar ι St} (hh : Hy.HandLaw)
    (s : Sit ι St) {s' : Sit ι St}
    (hs' : s' ∈ (Hy.settle s).support) : Hy.hand s' = none := by
  classical
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | none =>
      rw [Hy.settle_none hμ] at hs'
      have e : s' = s := by simpa using Finsupp.support_single_subset hs'
      rw [e, hμ]
    | some μ =>
      rw [Hy.settle_some hh hμ] at hs'
      obtain ⟨s₁, hs₁, hs₂⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hs')
      exact ih _ (hn ▸ hh s μ hμ s₁ hs₁) s₁ (Finsupp.support_smul hs₂) rfl

/-- a sum over the waypoints of a situation is the double sum over the waypoints of the model and
the settled situations after the hand-overs.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `p₀`, `V`, `h`: as in `wayData`
* `ix`, `up`: the situation
* `f`: the function that is summed

The result is that equality. -/
theorem sum_wayData (p₀ : ℝ) (V : Sit ι St → ℝ) (h : H) (ix : Σ i, St i) (up : Sit ι St)
    (f : WayDatum → ℝ) : ((Hy.wayData p₀ V h (ix :: up)).map f).sum =
      ∑ y ∈ (Hy.model ix.1).ways h ix.2,
        ∑ s' ∈ (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).support,
          f { act := y.1.elim 1 ((Hy.model ix.1).actW h)
              vol := (Hy.model ix.1).stateW y.2 *
                Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' / p₀
              law := Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' •
                (Hy.model ix.1).aimLaw h ix.2 y
              later := V s' } := by
  rw [wayData, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun y _ => ?_)
  rw [Multiset.map_map]
  rfl

/-- **The waypoints of a situation have good data**, and the count after them is read at settled
situations of lower rank.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `Vbar`: the hierarchy and its counts at the edge (implicit)
* `hC`: they are sound
* `p₀`, `V`, `h`: as in `wayData` (implicit)
* `hp`: `0 < p₀`
* `s`: the situation (implicit)
* `hs`, `hi`: it is settled and not at the edge
* `e`: a waypoint of `s` (implicit)
* `he`: it is one

The result is: the weight and the volume are positive, the wait has a law of a wait, and the count
after `e` is `V s'` at a settled situation `s'` of lower rank. -/
theorem of_mem_wayData (hC : CountClass ι St Hy Vbar) {p₀ : ℝ} (hp : 0 < p₀) {V : Sit ι St → ℝ}
    {h : H} {s : Sit ι St} (hs : Hy.hand s = none) (hi : Hy.atEdge s = false) {e : WayDatum}
    (he : e ∈ Hy.wayData p₀ V h s) : 0 < e.act ∧ 0 < e.vol ∧ IsWaitLaw e.law ∧
      ∃ s', Hy.hand s' = none ∧ Hy.rank s' < Hy.rank s ∧ e.later = V s' := by
  classical
  cases s with
  | nil => simp [wayData] at he
  | cons ix up =>
    obtain ⟨y, hy, he⟩ := Multiset.mem_bind.1 he
    obtain ⟨s', hs', rfl⟩ := Multiset.mem_map.1 he
    have hpr := settle_isProb hC.lawful.hand hC.sound ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)
    have hn := (Meas.nonNeg_iff _).1 hpr.1
    have hR : 0 < Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' :=
      lt_of_le_of_ne (hn s') (Ne.symm (Finsupp.mem_support_iff.1 hs'))
    have hR1 : Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' ≤ 1 :=
      (Finset.single_le_sum (f := fun s => Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s)
        (fun s _ => hn s) hs').trans_eq hpr.2
    refine ⟨?_, div_pos (mul_pos ((hC.sound.model ix.1).stateW_pos y.2) hR) hp,
      isWaitLaw_smul ⟨(hC.sound.model ix.1).aim_sub h ix.2 y, hC.wait_nonneg ix.1 h ix.2 y⟩ hR.le
        hR1, s', settle_settled hC.lawful.hand _ hs',
      (Hy.settle_rank_le hC.lawful.hand _ hs').trans_lt
        (hC.lawful.way ix.1 ix.2 up hs hi h y hy), rfl⟩
    cases hy1 : y.1 with
    | none => exact one_pos
    | some a => exact (hC.sound.model ix.1).actW_pos h a

/-- the waypoints of a situation depend only on the count at the settled situations of lower rank.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `p₀`, `h`: as in `wayData`
* `V`, `V'`: two counts (implicit)
* `s`: the situation (implicit)
* `hs`, `hi`: it is settled and not at the edge
* `hV`: `V` and `V'` agree at the settled situations of lower rank

The result is that `s` has the same waypoints for `V` and for `V'`. -/
theorem wayData_congr (hl : Hy.Lawful) (p₀ : ℝ) (h : H) {V V' : Sit ι St → ℝ} {s : Sit ι St}
    (hs : Hy.hand s = none) (hi : Hy.atEdge s = false)
    (hV : ∀ s', Hy.hand s' = none → Hy.rank s' < Hy.rank s → V s' = V' s') :
    Hy.wayData p₀ V h s = Hy.wayData p₀ V' h s := by
  cases s with
  | nil => rfl
  | cons ix up =>
    refine Multiset.bind_congr fun y hy => Multiset.map_congr rfl fun s' hs' => ?_
    rw [hV s' (settle_settled hl.hand _ hs') ((Hy.settle_rank_le hl.hand _ hs').trans_lt
      (hl.way ix.1 ix.2 up hs hi h y hy))]

/-- **The note's count is a function of the data**: `V(s) = 1 + ∑ v^(1−ζ) κ(μ)^ζ V(s′)` over the
waypoints of `s`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `Vbar`: the hierarchy and its counts at the edge (implicit)
* `hC`: they are sound
* `m`: the parameters of the metric
* `hp`: `0 < m.p₀`
* `h`: the human
* `s`: the situation (implicit)
* `hs`, `hi`: it is settled and not at the edge

The result is that equality. -/
theorem metricV_eq_dataCount (hC : CountClass ι St Hy Vbar) (m : MetricPar) (hp : 0 < m.p₀) (h : H)
    {s : Sit ι St} (hs : Hy.hand s = none) (hi : Hy.atEdge s = false) :
    Hy.metricV m Vbar h s =
      dataCount m.ζ m.ωH (Hy.wayData m.p₀ (Hy.metricV m Vbar h) h s) := by
  cases s with
  | nil => simp [atEdge] at hi
  | cons ix up =>
    rw [dataCount, sum_wayData]
    refine (count_split hC.lawful hC.sound (termReal_splits m.ζ) hp.le (disc := expFactor m.ωH)
      (fun d => (Real.exp_pos _).le) Vbar h hs hi).trans
        (congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s' _ => ?_))
    have e1 : (Hy.model ix.1).wayW h y / m.p₀ *
        Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' =
        y.1.elim 1 ((Hy.model ix.1).actW h) * ((Hy.model ix.1).stateW y.2 *
          Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' / m.p₀) := by
      unfold WayModel.wayW
      ring
    have e2 : (Hy.model ix.1).aimQ (expFactor m.ωH) h ix.2 y *
        Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' =
        Meas.expect (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' •
          (Hy.model ix.1).aimLaw h ix.2 y) (expFactor m.ωH) := by
      rw [Meas.expect_smul, smul_eq_mul, mul_comm]
      rfl
    show termReal m.ζ _ _ * _ = _
    rw [e1, e2]
    rfl

end Hierarchy

end SafeAgents

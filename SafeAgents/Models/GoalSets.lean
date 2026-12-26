import SafeAgents.Models.Goals
import SafeAgents.Models.World

/-!
# Goal families and goal sets with volume

Goal families of every kind; goal sets with volume, listed and of trajectories; the integral over a
goal family; the merge of two goal sets; capability at most volume (`CapBelowVolume`). The goal
labels and their meanings are in `SafeAgents/Models/Goals.lean`.

Specification: `notes/model-design.md`, Section 5, and `GoalSet.trajectory_scale` of Section 4.1.

## Readings

* The carrier of a goal family is a predicate, so `GoalSet.WF` has no Boolean checker in general.
* The capability of a sequence goal (`seqKernel`, `seqConst`, `seqCap` in
  `SafeAgents/Power/Metrics.lean`) is defined leg by leg, under Assumption T ("one target at a
  time", ruling 19). This is an assumption on the modeller's belief, named by every statement that
  rests on it; it is not a hypothesis in Lean, since the record has no belief for a whole sequence.
* The empty sequence has the volume 1, the empty product, and the capability 1
  (`EventGameForm.seqCap_nil`).
-/

namespace SafeAgents

variable {S : GameSig} {X Y K D Γ Γ' A C F M V : Type}

/-! ## Section 5.1: goal families of every kind

What is common to all kinds (ruling 21).  Labels before states (decision 10): `Γ` and `A` do not
depend on the states, and a label gets its meaning from each model.  Goals of the utility kind
(`CIRL`) are a `GoalFamily` whose kind of meaning `M` is designed in task 2.4; they have no
volume.  Only the lumpy kinds have a volume (ruling 3: a volume, not a probability). -/

/-- **A family of goals of any kind**: which labels are goals, what each goal means (`M` is the
kind of meaning), and the aims of a goal in their order.  Mathematically a set `𝒢 ⊆ Γ` of goal
labels with a meaning `μ(g) ∈ M` and a finite sequence of aims `a₁, …, aₙ ∈ A` for each goal.

* `Γ`: the goal labels
* `A`: the aims (what a goal asks to be reached, one after another)
* `M`: the kind of meaning (for example `Meaning X`)

The result is the type of such families. -/
structure GoalFamily (Γ A M : Type) where
  /-- the carrier: which labels are goals of the family -/
  carrier : Γ → Prop
  /-- the meaning of each label -/
  meaning : Γ → M
  /-- the aims of each goal, in the order in which they are to be reached -/
  aims : Γ → List A

/-- **A goal set with volume**: the lumpy kinds, state-set goals and sequence goals.  A goal family
(inherited as `toGoalFamily`) whose meanings are those of `Meaning X`, with a volume `vol(g)` of
each goal (ruling 3: a volume, not a probability).

* `Γ`: the goal labels
* `A`: the aims
* `X`: the states, which the meanings refer to
* `K`: the scalars, the type of the volumes

The result is the type of such goal sets. -/
structure GoalSet (Γ A X K : Type) extends GoalFamily Γ A (Meaning X) where
  /-- the volume `vol(g)` of each goal -/
  volume : Γ → K

/-- **The laws of a goal set**: every goal has a positive volume, a reach goal has one aim, and a
waypoint-sequence goal has one aim per cell.

* `X`, `K`, `Γ`, `A`: the states, the scalars, the goal labels and the aims
* `[Zero K]`, `[LT K]`: the 0 and the strict order in which positivity is stated
* `𝒢`: the goal set whose laws are asked

The result is a proposition, the conjunction of the three fields. -/
structure GoalSet.WF [Zero K] [LT K] (𝒢 : GoalSet Γ A X K) : Prop where
  /-- every goal `g` of the carrier has a positive volume -/
  volume_pos : ∀ g, 𝒢.carrier g → 0 < 𝒢.volume g
  /-- a goal `g` of the carrier that means the reach goal `t` has exactly one aim -/
  aims_reach : ∀ g t, 𝒢.carrier g → 𝒢.meaning g = Meaning.reach t → (𝒢.aims g).length = 1
  /-- a goal `g` of the carrier that means the waypoint sequence `cells` has as many aims as
  cells -/
  aims_waypoints : ∀ g cells, 𝒢.carrier g → 𝒢.meaning g = Meaning.waypoints cells →
    (𝒢.aims g).length = cells.length

/-! ## Section 5.2: the two kinds with volume

In the Round domain every volume is 1 (ruling 12).  The cells and `p₀` are parameters of the goal
set, and `Ψ` is the weight of the modeller's world model: every model of every modeller has its
own yardstick (ruling 25). -/

/-- **Listed state-set goals**: the aim of a goal is the goal.  The goals are the labels of the list
`goals`; goal `g` means the reach goal `target g` and has the volume `volume g`.

* `X`, `K`, `Γ`: the states, the scalars and the goal labels
* `goals`: the list of the goal labels (the carrier)
* `target`: the set of states that each goal asks to reach, as its indicator
* `volume`: the volume of each goal

The result is a goal set whose labels are also its aims. -/
def GoalSet.listed (goals : List Γ) (target : Γ → X → Bool) (volume : Γ → K) :
    GoalSet Γ Γ X K where
  carrier := fun g => g ∈ goals
  meaning := fun g => Meaning.reach (target g)
  aims := fun g => [g]
  volume := volume

/-- **Unweighted**: every goal of the carrier has volume 1 (as in the Round domain, ruling 12).

* `X`, `K`, `Γ`, `A`: the states, the scalars, the goal labels and the aims
* `[One K]`: the 1 of the scalars
* `𝒢`: the goal set

The result is a proposition. -/
def GoalSet.Unweighted [One K] (𝒢 : GoalSet Γ A X K) : Prop :=
  ∀ g, 𝒢.carrier g → 𝒢.volume g = 1

/-- **The trajectory goal set of a world model**: sequences of cells; the aims are the cells.
A goal is a list `l = [c₁, …, cₙ]` of cell labels whose cells all have positive importance; it means
the waypoint sequence of the cells `cell c₁, …, cell cₙ`, and its volume is
`∏ᵢ Ψ(cell cᵢ) / p₀`, with `Ψ` the importance measure of `W`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the world model
* `C`: the cell labels
* `[DivisionRing K]`, `[LT K]`: the division by `p₀` and the order in which positivity is stated
* `W`: the world model, read for its importance measure Ψ only
* `cell`: the set of states of each cell label, as its indicator
* `p₀`: the reference mass, by which the mass of each cell is divided (Section 5.2)

The result is a goal set with labels and aims `List C` and `C`. -/
def GoalSet.trajectory [DivisionRing K] [LT K] (W : WorldModel S X K D) (cell : C → X → Bool)
    (p₀ : K) : GoalSet (List C) C X K where
  carrier := fun l => ∀ c ∈ l, 0 < (W.importance.filter (cell c)).mass
  meaning := fun l => Meaning.waypoints (l.map cell)
  aims := fun l => l
  volume := fun l => (l.map fun c => (W.importance.filter (cell c)).mass / p₀).prod

/-- The trajectory goal set satisfies the laws of a goal set when `p₀ > 0`.

* `S`, `X`, `K`, `D`, `C`: as in `GoalSet.trajectory`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `W`: the world model
* `cell`: the set of states of each cell label
* `p₀`: the reference mass
* `hp`: the hypothesis `0 < p₀`

The result is `GoalSet.WF` of the trajectory goal set. -/
theorem GoalSet.trajectory_wf [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : WorldModel S X K D) (cell : C → X → Bool) {p₀ : K} (hp : 0 < p₀) :
    (GoalSet.trajectory W cell p₀).WF := by
  refine ⟨fun l hl => ?_, fun l t _ h => ?_, fun l cells _ h => ?_⟩
  · show 0 < (l.map fun c => (W.importance.filter (cell c)).mass / p₀).prod
    induction l with
    | nil => simp
    | cons c t ih =>
      rw [List.map_cons, List.prod_cons]
      exact mul_pos (div_pos (hl c (by simp)) hp) (ih fun c' hc' => hl c' (by simp [hc']))
  · simp [GoalSet.trajectory] at h
  · simp only [GoalSet.trajectory, Meaning.waypoints.injEq] at h
    simp [GoalSet.trajectory, ← h]

/-! ### Section 4.1: only the pair (Ψ, p₀) up to a common positive factor matters -/

/-- The same importance measure with every weight multiplied by `c`: the world model `W` with Ψ
replaced by `c Ψ`; the event game form is unchanged.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Mul K]`: the multiplication of the weights
* `W`: the world model
* `c`: the factor

The result is a world model of the same type. -/
def WorldModel.scale [Mul K] (W : WorldModel S X K D) (c : K) : WorldModel S X K D :=
  { W with importance := W.importance.reweight fun _ => c }

/-- Multiplying every weight by `c` multiplies the mass of every set by `c`:
`(c d)(B) = d(B) c`.

* `X`, `K`: the points and the scalars
* `[Semiring K]`: the sums and products of weights
* `d`: the weighted list
* `B`: the set, as its indicator
* `c`: the factor

The result is the equality of the two masses. -/
theorem mass_filter_scale [Semiring K] (d : FinDist K X) (B : X → Bool) (c : K) :
    ((d.reweight fun _ => c).filter B).mass = (d.filter B).mass * c := by
  obtain ⟨l⟩ := d
  simp only [FinDist.mass, FinDist.filter, FinDist.reweight]
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : B a.1 = true
    · simp only [List.map_cons, List.filter_cons, h, ite_true, List.sum_cons, add_mul] at ih ⊢
      rw [ih]
    · have h' : B a.1 = false := by simpa using h
      simpa [List.filter_cons, h'] using ih

/-- Only the pair (Ψ, p₀) up to a common positive factor matters: multiplying Ψ and `p₀` by the same
`c > 0` gives the same trajectory goal set.

* `S`, `X`, `K`, `D`, `C`: as in `GoalSet.trajectory`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `W`: the world model
* `cell`: the set of states of each cell label
* `p₀`: the reference mass
* `c`: the common factor
* `hc`: the hypothesis `0 < c`

The result is the equality of the trajectory goal set of `W.scale c` with reference mass
`p₀ * c` and that of `W` with `p₀`. -/
theorem GoalSet.trajectory_scale [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (W : WorldModel S X K D) (cell : C → X → Bool) (p₀ : K) {c : K} (hc : 0 < c) :
    GoalSet.trajectory (W.scale c) cell (p₀ * c) = GoalSet.trajectory W cell p₀ := by
  have hm : ∀ a, ((W.scale c).importance.filter (cell a)).mass
      = (W.importance.filter (cell a)).mass * c := fun a => mass_filter_scale _ _ _
  unfold GoalSet.trajectory
  congr 2
  · funext l
    refine propext (forall_congr' fun a => forall_congr' fun _ => ?_)
    rw [hm]; exact mul_pos_iff_of_pos_right hc
  · funext l
    congr 1
    refine List.map_congr_left fun a _ => ?_
    rw [hm, mul_div_mul_right _ _ hc.ne']

/-! ## Section 5.4: integration over a goal set

The value is unique.  Its existence for a trajectory goal set needs ζ > 0, boundary values 0 and
finitely many cell labels at the reachable states (checked, not stated here). -/

/-- **The integral over a goal family** has the value `v`: `∑_{g ∈ 𝒢} f(g) = v`, where `f` is
nonzero at only finitely many goals.  Precisely, there is a list `l` without repetitions of goals
of the carrier that contains every goal of the carrier at which `f` is not 0, and
`∑_{g ∈ l} f(g) = v`.
It is a sum over the goals, not weighted by the volumes.

* `Γ`, `A`, `M`: the goal labels, the aims and the kind of meaning of the family
* `V`: the values of the integrand
* `[AddCommMonoid V]`: the sums of values
* `𝒢`: the goal family integrated over
* `f`: the integrand, a value for each goal label
* `v`: the claimed value of the integral

The result is a proposition. -/
def GoalFamily.HasIntegral [AddCommMonoid V] (𝒢 : GoalFamily Γ A M) (f : Γ → V) (v : V) :
    Prop :=
  ∃ l : List Γ, l.Nodup ∧ (∀ g ∈ l, 𝒢.carrier g) ∧
    (∀ g, 𝒢.carrier g → f g ≠ 0 → g ∈ l) ∧ (l.map f).sum = v

/-- The value of the integral over a goal family is unique.

* `Γ`, `A`, `M`, `V`: as in `GoalFamily.HasIntegral`
* `[AddCommMonoid V]`: the sums of values
* `𝒢`: the goal family
* `f`: the integrand
* `v`, `v'`: two values
* `h`, `h'`: the hypotheses that the integral has the value `v` and the value `v'`

The result is `v = v'`. -/
theorem GoalFamily.HasIntegral.unique [AddCommMonoid V] {𝒢 : GoalFamily Γ A M} {f : Γ → V}
    {v v' : V} (h : 𝒢.HasIntegral f v) (h' : 𝒢.HasIntegral f v') : v = v' := by
  classical
  obtain ⟨l, hn, hc, hf, rfl⟩ := h
  obtain ⟨l', hn', hc', hf', rfl⟩ := h'
  have key : ∀ l : List Γ,
      (l.map f).sum = ((l.filter fun g => decide (f g ≠ 0)).map f).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => by_cases ha : f a = 0 <;> simp [ha, ih]
  rw [key l, key l']
  refine List.Perm.sum_eq (List.Perm.map _ ?_)
  refine (List.perm_ext_iff_of_nodup (hn.filter _) (hn'.filter _)).2 fun g => ?_
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨hg, hne⟩ => ⟨hf' g (hc g hg) hne, hne⟩, fun ⟨hg, hne⟩ => ⟨hf g (hc' g hg) hne, hne⟩⟩

/-- "For a listed set without repetitions the list of the goals serves" (Section 5.4; the name is
the port's, the specification gives none): the integral of `f` over the listed goal set is the
sum of `f` over the list.

* `X`, `K`, `Γ`, `V`: the states, the scalars, the goal labels and the values
* `[AddCommMonoid V]`: the sums of values
* `goals`: the list of the goal labels
* `hg`: the hypothesis that `goals` has no repetitions
* `target`, `volume`: the targets and volumes of the listed goal set (not read by the integral)
* `f`: the integrand

The result is `HasIntegral` of `f` with the value `∑_{g ∈ goals} f(g)`. -/
theorem GoalSet.listed_hasIntegral [AddCommMonoid V] {goals : List Γ} (hg : goals.Nodup)
    (target : Γ → X → Bool) (volume : Γ → K) (f : Γ → V) :
    (GoalSet.listed goals target volume).HasIntegral f (goals.map f).sum :=
  ⟨goals, hg, fun _ h => h, fun _ h _ => h, rfl⟩

/-! ## Section 5.5: "volumes add up when goals are merged"

The consistency of two goal sets (ruling 15).  Reading (Section 11.2, rulings 3 and 15): it is a
named property of two goal sets, not a law of the type. -/

/-- **Consistency of two goal sets along a map of labels**: carriers correspond, volumes add up.
Mathematically `𝒢' = m(𝒢)` on the carriers, and `vol'(g') = ∑_{g ∈ m⁻¹(g')} vol(g)` for each
goal `g'` of `𝒢'` (a finite sum over the goals of `𝒢` that `m` sends to `g'`).

* `X`, `Y`: the states of the fine and of the coarse goal set
* `K`: the scalars, the type of the volumes
* `Γ`, `Γ'`: the fine and the coarse goal labels
* `A`, `C`: the aims of the fine and of the coarse goal set
* `[AddCommMonoid K]`: the sums of volumes
* `m`: the map from fine to coarse labels
* `𝒢`: the fine goal set
* `𝒢'`: the coarse goal set

The result is a proposition, the conjunction of the two fields. -/
structure GoalSet.IsMerge [AddCommMonoid K] (m : Γ → Γ') (𝒢 : GoalSet Γ A X K)
    (𝒢' : GoalSet Γ' C Y K) : Prop where
  /-- the coarse goals are exactly the images under `m` of the fine goals -/
  carrier : ∀ g', 𝒢'.carrier g' ↔ ∃ g, 𝒢.carrier g ∧ m g = g'
  /-- the volume of each coarse goal `g'` is the sum of the volumes of the fine goals sent to it,
  over a list without repetitions of exactly those goals -/
  volume : ∀ g', 𝒢'.carrier g' →
    ∃ l : List Γ, l.Nodup ∧ (∀ g, g ∈ l ↔ 𝒢.carrier g ∧ m g = g') ∧
      (l.map 𝒢.volume).sum = 𝒢'.volume g'

/-- Item 2 of Section 5.5, the volumes: if `Ψ'` is merged from `Ψ` along `p`, the trajectory goal
set of the single coarse states and that of their preimages have the same volumes.

* `S`, `X`, `Y`, `K`, `D`: the signature, the fine states, the coarse states, the scalars and
  the laws of waiting times
* `[Field K]`, `[LinearOrder K]`: the division and the order of the trajectory goal sets
* `[DecidableEq Y]`: equality of coarse states is decidable (the cells are single states)
* `W`: the fine world model, with importance Ψ
* `W'`: the coarse world model, with importance Ψ'
* `p`: the map from fine to coarse states
* `h`: the hypothesis that Ψ' is merged from Ψ along `p`
* `p₀`: the reference mass
* `l`: a list of coarse states, the goal whose volume is compared

The result is the equality of the volume of `l` in the goal set of `W'` with cells `{y}` and in
that of `W` with cells `p⁻¹(y)`. -/
theorem GoalSet.trajectory_volume_of_mergedAlong [Field K] [LinearOrder K] [DecidableEq Y]
    (W : WorldModel S X K D) (W' : WorldModel S Y K D) (p : X → Y)
    (h : MergedAlong p W.importance W'.importance) (p₀ : K) (l : List Y) :
    (GoalSet.trajectory W' (fun s y => decide (y = s)) p₀).volume l
      = (GoalSet.trajectory W (fun y x => decide (p x = y)) p₀).volume l := by
  show (l.map fun c => (W'.importance.filter fun y => decide (y = c)).mass / p₀).prod
    = (l.map fun c => (W.importance.filter fun x => decide (p x = c)).mass / p₀).prod
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rw [h.mass_filter]
  rfl

/-- Item 2 of Section 5.5, the carriers: under the same hypotheses, a list of coarse states is a
goal of one trajectory goal set exactly when it is one of the other.

* `S`, `X`, `Y`, `K`, `D`: as in `GoalSet.trajectory_volume_of_mergedAlong`
* `[Field K]`, `[LinearOrder K]`: the division and the order of the trajectory goal sets
* `[DecidableEq Y]`: equality of coarse states is decidable
* `W`, `W'`: the fine and the coarse world model
* `p`: the map from fine to coarse states
* `h`: the hypothesis that Ψ' is merged from Ψ along `p`
* `p₀`: the reference mass
* `l`: a list of coarse states

The result is the equivalence of the two carrier conditions at `l`. -/
theorem GoalSet.trajectory_carrier_of_mergedAlong [Field K] [LinearOrder K] [DecidableEq Y]
    (W : WorldModel S X K D) (W' : WorldModel S Y K D) (p : X → Y)
    (h : MergedAlong p W.importance W'.importance) (p₀ : K) (l : List Y) :
    (GoalSet.trajectory W' (fun s y => decide (y = s)) p₀).carrier l
      ↔ (GoalSet.trajectory W (fun y x => decide (p x = y)) p₀).carrier l := by
  show (∀ c ∈ l, 0 < (W'.importance.filter fun y => decide (y = c)).mass)
    ↔ ∀ c ∈ l, 0 < (W.importance.filter fun x => decide (p x = c)).mass
  refine forall_congr' fun c => imp_congr Iff.rfl ?_
  rw [h.mass_filter]
  rfl

/-! ## Section 5.6: capability at most volume

Stated at the states of a set `D`: over all states it would force a volume of at least 1 on
every state-set goal that is not empty; for such goals `D` excludes the target. -/

/-- **Capability at most volume**, at the states of `D`: `cap(g, x) ≤ vol(g)` for every goal `g` of
the carrier and every state `x ∈ D`.

* `X`, `K`, `Γ`, `A`: the states, the scalars, the goal labels and the aims
* `[LE K]`: the order of the scalars
* `𝒢`: the goal set, read for its carrier and volumes
* `cap`: the capability of each goal at each state
* `D`: the set of states at which the bound is asked (here a predicate, not the laws of waiting
  times)

The result is a proposition. -/
def GoalSet.CapBelowVolume [LE K] (𝒢 : GoalSet Γ A X K) (cap : Γ → X → K) (D : X → Prop) :
    Prop :=
  ∀ g, 𝒢.carrier g → ∀ x, D x → cap g x ≤ 𝒢.volume g

end SafeAgents

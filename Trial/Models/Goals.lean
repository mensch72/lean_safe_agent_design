import SafeAgents.Power.Metrics
import Trial.Models.World

/-!
# Trial: goals (step 5 of the batch)

The specification is `notes/model-design.md`, Section 5, and `GoalSet.trajectory_scale` of
Section 4.1: goal families of every kind; goal sets with volume, listed and of trajectories; the
integral over a goal family; the merge of two goal sets; capability at most volume.

* Section 5.3 (legs, `seqKernel`, `seqConst`, `seqCap`) is the main library's
  (`SafeAgents/Power/Metrics.lean`).  The capability of a sequence is defined leg by leg, under
  Assumption T ("one target at a time", ruling 19): an assumption of the modeller's belief, cited
  by every statement that rests on it; it is not a hypothesis in Lean, since the record has no
  belief for a whole sequence (Section 5.3).
* Choice of Section 11.1 that this file follows, as recommended there: the carrier of a goal
  family is a predicate (item 13), so `GoalSet.WF` has no Boolean checker in general.
* Properties defined in words only and not stated here (Section 11.2, item 18): "the cells are a
  partition" (Section 5.2).  Checked by the mathematics reviews and not stated in Lean: the
  existence of the integral over a trajectory goal set (Section 5.4), items 1 and 3 of Section
  5.5, and the landing bound (Section 5.6).
* Not printed in the specification and needed to compile: `WorldModel.scale` and
  `mass_filter_scale` (to state and prove `GoalSet.trajectory_scale`).  The specification gives
  no names for `GoalSet.listed_hasIntegral` (Section 5.4) and for item 2 of Section 5.5
  (`GoalSet.trajectory_volume_of_mergedAlong`, `GoalSet.trajectory_carrier_of_mergedAlong`).
* `GoalSet` and `GoalFamily` live beside `GoalSpec` (`SafeAgents/Models/Goals.lean`), which nothing
  uses since step 8 of the batch; its removal from the main library waits for step 1 (Section
  10.4).
-/

namespace SafeAgents

variable {S : GameSig} {X Y K D Γ Γ' A C F M V : Type}

/-! ## Section 5.1: goal families of every kind

What is common to all kinds (ruling 21).  Labels before states (decision 10): `Γ` and `A` do not
depend on the states, and a label gets its meaning from each model.  Goals of the utility kind
(`CIRL`) are a `GoalFamily` whose kind of meaning `M` is designed in task 2.4; they have no
volume.  Only the lumpy kinds have a volume (ruling 3: a volume, not a probability). -/

/-- what a family of goals of any kind has: which labels are goals, what each goal means (`M`
is the kind of meaning), and the aims of a goal in their order -/
structure GoalFamily (Γ A M : Type) where
  carrier : Γ → Prop
  meaning : Γ → M
  aims : Γ → List A

/-- a goal set with volume: the lumpy kinds, state-set goals and sequence goals -/
structure GoalSet (Γ A X K : Type) extends GoalFamily Γ A (Meaning X) where
  volume : Γ → K

structure GoalSet.WF [Zero K] [LT K] (𝒢 : GoalSet Γ A X K) : Prop where
  volume_pos : ∀ g, 𝒢.carrier g → 0 < 𝒢.volume g
  aims_reach : ∀ g t, 𝒢.carrier g → 𝒢.meaning g = Meaning.reach t → (𝒢.aims g).length = 1
  aims_waypoints : ∀ g cells, 𝒢.carrier g → 𝒢.meaning g = Meaning.waypoints cells →
    (𝒢.aims g).length = cells.length

/-! ## Section 5.2: the two kinds with volume

In the Round domain every volume is 1 (ruling 12).  The cells and `p₀` are parameters of the goal
set, and `Ψ` is the weight of the modeller's world model: every model of every modeller has its
own yardstick (ruling 25). -/

/-- listed state-set goals: the aim of a goal is the goal -/
def GoalSet.listed (goals : List Γ) (target : Γ → X → Bool) (volume : Γ → K) :
    GoalSet Γ Γ X K where
  carrier := fun g => g ∈ goals
  meaning := fun g => Meaning.reach (target g)
  aims := fun g => [g]
  volume := volume

def GoalSet.Unweighted [One K] (𝒢 : GoalSet Γ A X K) : Prop :=
  ∀ g, 𝒢.carrier g → 𝒢.volume g = 1

/-- the trajectory goal set of a world model: sequences of cells; the aims are the cells -/
def GoalSet.trajectory [DivisionRing K] [LT K] (W : WorldModel S X K D) (cell : C → X → Bool)
    (p₀ : K) : GoalSet (List C) C X K where
  carrier := fun l => ∀ c ∈ l, 0 < (W.importance.filter (cell c)).mass
  meaning := fun l => Meaning.waypoints (l.map cell)
  aims := fun l => l
  volume := fun l => (l.map fun c => (W.importance.filter (cell c)).mass / p₀).prod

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

/-! ### Section 5.2: the empty sequence

It has the volume 1 (by definition) and the capability 1 (`EventGameForm.seqCap_nil`, in the
core). -/

/-- the empty sequence has the volume 1 -/
example [Field K] [LinearOrder K] (W : WorldModel S X K D) (cell : C → X → Bool) (p₀ : K) :
    (GoalSet.trajectory W cell p₀).volume [] = 1 := by
  simp [GoalSet.trajectory]

/-! ### Section 4.1: only the pair (Ψ, p₀) up to a common positive factor matters -/

/-- the same importance measure with every weight multiplied by `c` -/
def WorldModel.scale [Mul K] (W : WorldModel S X K D) (c : K) : WorldModel S X K D :=
  { W with importance := W.importance.reweight fun _ => c }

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

/-- only the pair (Ψ, p₀) up to a common positive factor matters -/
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

def GoalFamily.HasIntegral [AddCommMonoid V] (𝒢 : GoalFamily Γ A M) (f : Γ → V) (v : V) :
    Prop :=
  ∃ l : List Γ, l.Nodup ∧ (∀ g ∈ l, 𝒢.carrier g) ∧
    (∀ g, 𝒢.carrier g → f g ≠ 0 → g ∈ l) ∧ (l.map f).sum = v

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

/-- "for a listed set without repetitions the list of the goals serves" (Section 5.4; the name is
the port's, the specification gives none) -/
theorem GoalSet.listed_hasIntegral [AddCommMonoid V] {goals : List Γ} (hg : goals.Nodup)
    (target : Γ → X → Bool) (volume : Γ → K) (f : Γ → V) :
    (GoalSet.listed goals target volume).HasIntegral f (goals.map f).sum :=
  ⟨goals, hg, fun _ h => h, fun _ h _ => h, rfl⟩

/-! ## Section 5.5: "volumes add up when goals are merged"

The consistency of two goal sets (ruling 15).  Reading (Section 11.2, rulings 3 and 15): it is a
named property of two goal sets, not a law of the type. -/

/-- consistency of two goal sets along a map of labels: carriers correspond, volumes add up -/
structure GoalSet.IsMerge [AddCommMonoid K] (m : Γ → Γ') (𝒢 : GoalSet Γ A X K)
    (𝒢' : GoalSet Γ' C Y K) : Prop where
  carrier : ∀ g', 𝒢'.carrier g' ↔ ∃ g, 𝒢.carrier g ∧ m g = g'
  volume : ∀ g', 𝒢'.carrier g' →
    ∃ l : List Γ, l.Nodup ∧ (∀ g, g ∈ l ↔ 𝒢.carrier g ∧ m g = g') ∧
      (l.map 𝒢.volume).sum = 𝒢'.volume g'

/-- item 2 of Section 5.5, the volumes: if `Ψ'` is merged from `Ψ` along `p`, the trajectory goal
set of the single coarse states and that of their preimages have the same volumes -/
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

/-- item 2 of Section 5.5, the carriers -/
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

/-- capability at most volume, at the states of `D` -/
def GoalSet.CapBelowVolume [LE K] (𝒢 : GoalSet Γ A X K) (cap : Γ → X → K) (D : X → Prop) :
    Prop :=
  ∀ g, 𝒢.carrier g → ∀ x, D x → cap g x ≤ 𝒢.volume g

end SafeAgents

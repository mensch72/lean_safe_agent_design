import SafeAgents.Power.CompoundLow
import SafeAgents.Power.CompoundSound

/-!
# A rank of situations from ranks of the models

A hierarchy carries a rank of its situations, which hand-overs and moves have to lower
(`Hierarchy.Lawful`, `Hierarchy.FlowLaw`). It need not be invented for each hierarchy: a number
`loc i x` for each state of each model is enough, if

* every move of a model lowers it,
* the first state of a child has a smaller number than the state whose stretch it refines, and the
  state of the parent after an exit a smaller one than the exit,
* every child lies exactly one level below its parent, and the root at the depth 0.

Then `levelRank`, that number plus the length of the chain above beyond the depth of the finest
model, is such a rank (`LevelNumbers.lawful`). A clock that counts the events left, numbered through
all levels, is one way to get the numbers.
-/

namespace SafeAgents

namespace Hierarchy

variable {K D H A Ar ι : Type} {St : ι → Type} [Field K] (Hy : Hierarchy K D H A Ar ι St)

/-- **The rank of a situation made of numbers for the states**: the number of the finest state, plus
the length of the chain above it beyond the depth of its model (0 for the chains that are
situations).

* `ι`, `St`: the models and their states (implicit)
* `depth`: the depth of each model
* `loc`: a number for each state of each model
* the last argument: the situation

The result is a natural number. -/
def levelRank (depth : ι → ℕ) (loc : (i : ι) → St i → ℕ) : Sit ι St → ℕ
  | [] => 0
  | ix :: up => up.length - depth ix.1 + loc ix.1 ix.2

/-- **Numbers for the states that every event lowers.**

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `loc`: a number for each state of each model

The result is a proposition, the conjunction of the fields. -/
structure LevelNumbers (loc : (i : ι) → St i → ℕ) : Prop where
  /-- the rank of the hierarchy is the one made of the numbers -/
  rank_eq : ∀ s, Hy.rank s = levelRank Hy.depth loc s
  /-- the rank of each model is given by the numbers of its states -/
  model_eq : ∀ i x, (Hy.model i).rank x = loc i x
  /-- the root lies at the depth 0 -/
  depth_root : Hy.depth Hy.root = 0
  /-- every other model lies one level below its parent -/
  depth_eq : ∀ c, c ≠ Hy.root → Hy.depth c = Hy.depth (Hy.parent c) + 1
  /-- the root is its own parent -/
  parent_root : Hy.parent Hy.root = Hy.root
  /-- the exit law of the root, which no situation uses, raises no number -/
  exit_root : ∀ e, ∀ x' ∈ (Hy.exit Hy.root e).support,
    loc (Hy.parent Hy.root) x' ≤ loc Hy.root e
  /-- a child is a child of the model that it refines, and its first state has a smaller number -/
  enter : ∀ i x cμ, Hy.enter i x = some cμ → Hy.parent cμ.1 = i ∧ cμ.1 ≠ Hy.root ∧
    ∀ z ∈ cμ.2.support, loc cμ.1 z < loc i x
  /-- after an exit the state of the parent has a smaller number -/
  exit : ∀ c, c ≠ Hy.root → ∀ e, (Hy.model c).terminal e = true →
    ∀ x' ∈ (Hy.exit c e).support, loc (Hy.parent c) x' < loc c e
  /-- the waypoints of a state have smaller numbers -/
  way : ∀ i x, (Hy.model i).terminal x = false → ∀ h, ∀ y ∈ (Hy.model i).ways h x,
    loc i y.2 < loc i x
  /-- so have the landings if nobody aims at anything -/
  move : ∀ i x, (Hy.model i).terminal x = false → ∀ m ∈ ((Hy.model i).moveLaw x).support,
    loc i m.2 < loc i x

variable {Hy}

/-- **Such numbers make a hierarchy lawful**: hand-overs and moves lower the rank made of them.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy (implicit)
* `loc`: the numbers (implicit)
* `hn`: every event lowers them

The result has two parts: `Lawful` and `FlowLaw`. -/
theorem LevelNumbers.lawful {loc : (i : ι) → St i → ℕ} (hn : Hy.LevelNumbers loc) :
    Hy.Lawful ∧ Hy.FlowLaw := by
  classical
  refine ⟨⟨fun s μ hμ s' hs' => ?_, fun i x up _ ht h y hy => ?_, fun i x ht h y hy => ?_⟩,
    fun i x up _ ht m hm => ?_⟩
  · rw [hn.rank_eq, hn.rank_eq]
    cases s with
    | nil => exact absurd hμ (by simp [hand])
    | cons ix up =>
      obtain ⟨i, x⟩ := ix
      rw [hand_cons] at hμ
      split_ifs at hμ with ht
      · cases up with
        | nil => exact absurd hμ (by simp [exitStep])
        | cons jy up =>
          have e : Meas.map (fun x' => (⟨Hy.parent i, x'⟩ : Σ i, St i) :: up) (Hy.exit i x) = μ :=
            Option.some.inj hμ
          rw [← e] at hs'
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
          simp only [levelRank, List.length_cons]
          by_cases hi : i = Hy.root
          · subst hi
            have h1 := hn.exit_root x x' hx'
            have h2 : Hy.depth (Hy.parent Hy.root) = 0 := by rw [hn.parent_root, hn.depth_root]
            have h3 := hn.depth_root
            omega
          · have h1 := hn.exit i hi x ht x' hx'
            have h2 := hn.depth_eq i hi
            omega
      · cases he : Hy.enter i x with
        | none => exact absurd hμ (by simp [enterStep, he])
        | some cμ =>
          have e : Meas.map (fun z => (⟨cμ.1, z⟩ : Σ i, St i) :: ⟨i, x⟩ :: up) cμ.2 = μ := by
            have := hμ
            simp only [enterStep, he, Option.map_some] at this
            exact Option.some.inj this
          rw [← e] at hs'
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
          obtain ⟨h1, h2, h3⟩ := hn.enter i x cμ he
          have h4 := h3 z hz
          have h5 := hn.depth_eq cμ.1 h2
          rw [h1] at h5
          simp only [levelRank, List.length_cons]
          omega
  · rw [hn.rank_eq, hn.rank_eq]
    exact Nat.add_lt_add_left (hn.way i x ht h y hy) _
  · rw [hn.model_eq, hn.model_eq]
    exact hn.way i x ht h y hy
  · rw [hn.rank_eq, hn.rank_eq]
    exact Nat.add_lt_add_left (hn.move i x ht m hm) _

end Hierarchy

end SafeAgents

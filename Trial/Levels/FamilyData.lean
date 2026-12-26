import Trial.Levels.FamilyConsistent
import Trial.Levels.HierarchyWeight

/-!
# Trial: The data of a coarse model and of reality, one by one

`PartModel.Summarises` (`FamilyConsistent.lean`) asks that the *weighted kernel* of a coarse model
is the summary of reality: the believed behaviour, the landing laws and the durations at once, as a
quantity reads them at its rate. `notes/model-families.md`, Section 8, has one row for each of these
data. This file separates them in both models; the rows, and that they are enough, are in
`FamilyDataRows.lean`.

* **A coarse model** (`StepData`) has at each state a law of the option that is chosen; for each
  option a law of the next state; and for each option and next state a waiting time. An option
  stands for a fine partial strategy (ruling 18), or for a profile of them, one for each agent.
* **Reality** (`RealData`) chooses the option at the states that the coarse model describes, and
  then follows it, one real move after the other, until the next described state. The option in
  progress is part of the real state (`RealData.step`), so it is a datum of its own.
* **The summary of reality, option by option** (`RealData.summaryKern_run`): the weighted law of the
  next described state is the mixture, over the option that is chosen, of the weighted laws of the
  first described state under each option.
-/

namespace SafeAgents

variable {K D A X Ω V : Type}

/-! ## The data of the two models -/

/-- **The data of a coarse model, one by one.**

* `K`: the scalars
* `D`: the laws of waiting times
* `A`: the options, each standing for a fine partial strategy or a profile of them
* `X`: the states of the model
* `[Zero K]`: the weight 0

The result is the type of such records. -/
structure StepData (K D A X : Type) [Zero K] where
  /-- the believed behaviour: the law of the option that is chosen at each state -/
  act : X → Meas K A
  /-- the landing law of each option -/
  land : X → A → Meas K X
  /-- the waiting time of the move, given the option and the landing state (read at landing states
  of positive probability only) -/
  wait : X → A → X → D

/-- **The weighted kernel of a coarse model at a rate**: choose the option, land, and discount the
waiting time.

* `K`, `D`, `A`, `X`, `[Semiring K]`: as in `StepData` (implicit)
* `C`: the data
* `δ`: the weight of a waiting time at the rate

The result is a kernel on the states of the model. -/
noncomputable def StepData.kern [Semiring K] (C : StepData K D A X) (δ : D → K) : Kern K X X :=
  fun x => Meas.bind (C.act x) fun a => Meas.bind (C.land x a) fun y =>
    Finsupp.single y (δ (C.wait x a y))

/-- **The data of reality**, for the same options.

* `K`, `D`, `A`: as in `StepData`
* `Ω`: the real states
* `[Zero K]`: the weight 0

The result is the type of such records. -/
structure RealData (K D A Ω : Type) [Zero K] where
  /-- the law of the option that is chosen at a real state that the coarse model describes -/
  act : Ω → Meas K A
  /-- one real move while an option is in progress, with its waiting time: the behaviour is that of
  the partial strategy for which the option stands -/
  run : A → Ω → Meas K (Ω × D)

/-- the real state after a move under an option: the option goes on, unless the coarse model
describes the state, for there the next option is chosen.

* `Ω`, `A`, `X`: the real states, the options and the states of the coarse model (implicit)
* `read`: the partial map from the real states to those of the coarse model
* `a`: the option in progress
* `s`: the real state

The result is the real state with the option in progress, if any. -/
def carryOption (read : Ω → Option X) (a : A) (s : Ω) : Ω × Option A :=
  (s, (read s).elim (some a) fun _ => none)

/-- the partial map of the coarse model on the real states with the option in progress: it
describes nothing while an option is in progress.

* `Ω`, `A`, `X`, `read`: as in `carryOption`
* `p`: the real state with the option in progress, if any

The result is the state of the coarse model, or `none`. -/
def readFree (read : Ω → Option X) (p : Ω × Option A) : Option X :=
  p.2.elim (read p.1) fun _ => none

namespace RealData

section Semiring

variable [Semiring K] (R : RealData K D A Ω) (read : Ω → Option X)

/-- **One move of reality with the option in progress**: if none is in progress, one is chosen.

* `K`, `D`, `A`, `Ω`, `X`, `[Semiring K]`: as in `RealData` and `carryOption` (implicit)
* `R`, `read`: the data of reality and the partial map
* `p`: the real state with the option in progress, if any

The result is the joint law of the next one and of the waiting time. -/
noncomputable def step (p : Ω × Option A) : Meas K ((Ω × Option A) × D) :=
  Meas.bind (p.2.elim (R.act p.1) Meas.pure) fun a =>
    Meas.map (fun q => (carryOption read a q.1, q.2)) (R.run a p.1)

/-- **The weighted kernel of reality at a rate.**

* `K`, `D`, `A`, `Ω`, `X`, `[Semiring K]`, `R`, `read`: as in `step`
* `δ`: the weight of a waiting time at the rate

The result is a kernel on the real states with the option in progress. -/
noncomputable def kern (δ : D → K) : Kern K (Ω × Option A) (Ω × Option A) :=
  fun p => Meas.landWeight δ (R.step read p)

/-- **Every real move lowers the rank**, under every option: play ends.

* `K`, `D`, `A`, `Ω`, `[Semiring K]`, `R`: as in `step`
* `rank`: a number for each real state

The result is a proposition. -/
def RankLaw (rank : Ω → ℕ) : Prop := ∀ a s, ∀ q ∈ (R.run a s).support, rank q.1 < rank s

variable {R}

/-- the kernel of reality, with the weights inside.

* `K`, `D`, `A`, `Ω`, `X`, `[Semiring K]`, `R`, `read`: as in `step`
* `δ`: the weight of a waiting time at the rate
* `p`: the real state with the option in progress, if any

The result is the equation. -/
theorem kern_eq (δ : D → K) (p : Ω × Option A) :
    R.kern read δ p = Meas.bind (p.2.elim (R.act p.1) Meas.pure) fun a =>
      Meas.map (carryOption read a) (Meas.landWeight δ (R.run a p.1)) := by
  rw [kern, step, Meas.landWeight_bind]
  exact Meas.expect_congr fun a _ => Meas.landWeight_map δ (carryOption read a) _

/-- a weighted landing law charges only landing states of the joint law.

* `K`, `Ω`, `D`, `[Semiring K]`: as in `step`
* `δ`: the weight of a waiting time
* `m`: the joint law of the landing state and the waiting time
* `s`, `hs`: a state that the weighted law charges

The result is an outcome of the joint law with this landing state. -/
theorem _root_.SafeAgents.Meas.mem_support_landWeight (δ : D → K) {m : Meas K (Ω × D)} {s : Ω}
    (hs : s ∈ (Meas.landWeight δ m).support) : ∃ q ∈ m.support, q.1 = s := by
  classical
  obtain ⟨q, hq, h⟩ := Finsupp.mem_support_finsetSum s hs
  exact ⟨q, hq, (Finset.mem_singleton.1
    (Finsupp.support_single_subset (Finsupp.support_smul h))).symm⟩

variable {rank : Ω → ℕ}

/-- the weighted moves under one option lower the rank.

* `K`, `D`, `A`, `Ω`, `[Semiring K]`, `R`, `rank`, `hR`: as in `RankLaw`
* `δ`: the weight of a waiting time
* `a`: the option

The result is the rank law of the kernel. -/
theorem run_rank (hR : R.RankLaw rank) (δ : D → K) (a : A) :
    RankDecreasing rank fun s => Meas.landWeight δ (R.run a s) := fun s s' hs' => by
  obtain ⟨q, hq, rfl⟩ := Meas.mem_support_landWeight δ hs'
  exact hR a s q hq

/-- the moves of reality with the option in progress lower the rank.

* `K`, `D`, `A`, `Ω`, `X`, `[Semiring K]`, `R`, `read`, `rank`, `hR`: as in `RankLaw`
* `δ`: the weight of a waiting time

The result is the rank law of the kernel. -/
theorem kern_rank (hR : R.RankLaw rank) (δ : D → K) :
    RankDecreasing (fun p : Ω × Option A => rank p.1) (R.kern read δ) := by
  classical
  intro p q hq
  rw [kern_eq] at hq
  obtain ⟨a, -, h⟩ := Finsupp.mem_support_finsetSum q hq
  obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.support_smul h))
  exact run_rank hR δ a p.1 s' hs'

/-- while an option is in progress, the first described state is reached as under this option alone.

* `K`, `D`, `A`, `Ω`, `X`, `[Semiring K]`, `R`, `read`, `rank`, `hR`: as in `RankLaw`
* `δ`: the weight of a waiting time
* `a`, `s`: the option in progress and the real state

The result is the equation of the two weighted laws. -/
theorem elimKernel_run (hR : R.RankLaw rank) (δ : D → K) (a : A) (s : Ω) :
    elimKernel (fun p : Ω × Option A => rank p.1) (R.kern read δ) {p | readFree read p = none}
        (s, some a) =
      Meas.map (fun s' => (s', (none : Option A)))
        (elimKernel rank (fun s => Meas.landWeight δ (R.run a s)) {s | read s = none} s) := by
  induction hn : rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rw [elimKernel_eq _ (kern_rank read hR δ), elimKernel_eq _ (run_rank hR δ a), Meas.map_bind,
      kern_eq]
    simp only [Option.elim_some, Meas.pure_bind]
    rw [Meas.bind_map]
    refine Meas.expect_congr fun s' hs' => ?_
    have hlt : rank s' < n := hn ▸ run_rank hR δ a s s' hs'
    by_cases h : read s' = none
    · have e : carryOption read a s' = (s', some a) := by simp [carryOption, h]
      have h1 : (s', some a) ∈ {p : Ω × Option A | readFree read p = none} := rfl
      have h2 : s' ∈ {s | read s = none} := h
      rw [e, ite_eq_left h1, ite_eq_left h2]
      exact ih _ hlt s' rfl
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
      have e : carryOption read a s' = (s', none) := by simp [carryOption, hx]
      have h1 : (s', (none : Option A)) ∉ {p : Ω × Option A | readFree read p = none} := h
      have h2 : s' ∉ {s | read s = none} := h
      rw [e, ite_eq_right h1, ite_eq_right h2]
      simp [Meas.map, Meas.pure]

/-- **The summary of reality, option by option**: the weighted law of the next described state is
the mixture, over the option that is chosen, of those under each option.

* `K`, `D`, `A`, `Ω`, `X`, `[Semiring K]`, `R`, `read`, `rank`, `hR`: as in `RankLaw`
* `δ`: the weight of a waiting time
* `s`: the real state, at which no option is in progress

The result is the equation. -/
theorem summaryKern_run (hR : R.RankLaw rank) (δ : D → K) (s : Ω) :
    summaryKern (fun p : Ω × Option A => rank p.1) (R.kern read δ) (readFree read) (s, none) =
      Meas.bind (R.act s) fun a => Meas.partImage read
        (elimKernel rank (fun s => Meas.landWeight δ (R.run a s)) {s | read s = none} s) := by
  have key : elimKernel (fun p : Ω × Option A => rank p.1) (R.kern read δ)
      {p | readFree read p = none} (s, none) = Meas.bind (R.act s) fun a =>
        elimKernel (fun p : Ω × Option A => rank p.1) (R.kern read δ)
          {p | readFree read p = none} (s, some a) := by
    rw [elimKernel_eq _ (kern_rank read hR δ), kern_eq]
    simp only [Option.elim_none]
    rw [Meas.bind_assoc]
    refine Meas.expect_congr fun a _ => ?_
    rw [elimKernel_eq _ (kern_rank read hR δ) (s, some a), kern_eq]
    simp only [Option.elim_some, Meas.pure_bind]
  rw [summaryKern, key, Meas.partImage, Meas.bind_assoc]
  refine Meas.expect_congr fun a _ => ?_
  rw [elimKernel_run read hR δ a s, Meas.bind_map]
  rfl

end Semiring

end RealData

end SafeAgents

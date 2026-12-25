import SafeAgents.Power.Axioms.TickPowMono

/-!
# A gadget with a side branch, for (I6a) on the Tick domain

(I6a) on the Tick domain (`AxiomI6aTick`) compares two states `x₁`, `x₂` of one situation whose
capabilities differ by a common factor; it does not ask that `x₁` is a wait before `x₂`.  So the
scaled profile may be realised afresh, at a state that does not lead to the state with the
profile.  This file has the situations for that, over the gadgets with chains
(`SafeAgents/Power/Axioms/TickFirstGACGadgets.lean`):

* `I6aMono.tgs`, `I6aMono.gsit`: over any specification `s`, the situation with `k` goals of the
  target `tA` (the states `goal j`) and `m` goals of the target `tE` (the states `goal j` and
  `dead j`); it is admissible when `0 < m` (`gsit_adm`).
* The mean discount `LevelCEndPow.tickDisc a` of the hitting time: at `node j 0` it is `s.q j`
  for `tA` and 1 for `tE` (`disc_node_A`, `disc_node_E`); at `root` it is
  `∑ j, s.p j * (s.q j * a ^ s.k j)` for `tA` and `∑ j, s.p j * a ^ s.k j` for `tE`
  (`disc_root_A`, `disc_root_E`).
* `I6aMono.sspec p n r u`: three branches.  The branches `some true` (probability `p`, a chain of
  `n` ticks) and `some false` (probability `1 − p`, no chain) end in the goal with the
  probability `r`; the side branch `none` has the probability 0 and ends in the goal with the
  probability `u`.  At `node none 0` the mean discounts are `u` and 1; at `root` they are
  `(p a^n + (1 − p)) r` and `p a^n + (1 − p)` (`sum_sspec_A`, `sum_sspec_E`).  The two states are
  not related by a wait, and the four numbers are free.
* `ipv_gsit`: an individual power with the sum form (A-I), in these situations.
-/

namespace SafeAgents

namespace I6aMono

open Set
open SMGadget (sig Mv)
open TickGadget (Spec St world pol)
open TickPowMono (tA tE tdisc)

variable {ι : Type}

/-- **the targets**: `k` goals with the target `tA` (the states `goal j`), then `m` with the
target `tE` (the states `goal j` and `dead j`); as `TickPowMono.tg`, over any type of branches.

* `ι`: the type of the branches (implicit)
* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE`

The result is the targets of the goals `Fin (k + m)`. -/
def tgs (k m : ℕ) : Fin (k + m) → St ι → Bool := Fin.append (fun _ => tA) (fun _ => tE)

/-- The first `k` goals have the target `tA`.

* `ι`: the type of the branches (implicit)
* `k`, `m`: the numbers of goals
* `i`: the index

The result is `tgs k m (Fin.castAdd m i) = tA`. -/
theorem tgs_left (k m : ℕ) (i : Fin k) : tgs k m (Fin.castAdd m i) = (tA : St ι → Bool) :=
  Fin.append_left _ _ i

/-- The last `m` goals have the target `tE`.

* `ι`: the type of the branches (implicit)
* `k`, `m`: the numbers of goals
* `i`: the index

The result is `tgs k m (Fin.natAdd k i) = tE`. -/
theorem tgs_right (k m : ℕ) (i : Fin m) : tgs k m (Fin.natAdd k i) = (tE : St ι → Bool) :=
  Fin.append_right _ _ i

variable [Fintype ι] [DecidableEq ι]

/-- **the situation over a specification**: `TickScaled.sit` over `s`, with `k` goals of the
target `tA` and `m` of the target `tE`; every state is a start state.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE`

The result is the situation of the Tick domain. -/
@[reducible] noncomputable def gsit (s : Spec ι) (k m : ℕ) : TickSit ℝ :=
  TickScaled.sit s (k + m) (tgs k m)

/-- **The situation is admissible** when it has a goal of the target `tE`, which covers every
state (`TickPowMono.gac_tE`).

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE` (implicit)
* `hm`: `0 < m`

The result is `(gsit s k m).Adm`. -/
theorem gsit_adm {s : Spec ι} (hs : s.WF) (k : ℕ) {m : ℕ} (hm : 0 < m) : (gsit s k m).Adm := by
  refine ⟨TickScaled.isTick hs, TickGadget.isPolicy s, ?_⟩
  intro h _ x _
  refine ⟨Fin.natAdd k ⟨0, hm⟩, (List.mem_finRange _ : _ ∈ List.finRange (k + m)), ?_⟩
  rw [TickScaled.cap_eq, tgs_right, TickPowMono.gac_tE _ hs x]
  exact one_pos

/-- Every `g` is a goal of the human in the situation.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `k`, `m`: the numbers of goals
* `g`: the goal

The result is `(gsit s k m).IsGoal human g`. -/
theorem gsit_isGoal (s : Spec ι) (k m : ℕ) (g : Fin (k + m)) :
    (gsit s k m).IsGoal Mv.human g :=
  ⟨List.mem_singleton.2 rfl, (List.mem_finRange g : g ∈ List.finRange (k + m))⟩

/-- The expectation over the law of the hitting time in the situation, as one over the histories
under `pol`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `k`, `m`: the numbers of goals
* `g`: the goal
* `x`: the state
* `φ`: the function of the hitting time

The result is the equality of the two expectations. -/
theorem expect_gsit (s : Spec ι) (k m : ℕ) (g : Fin (k + m)) (x : St ι) (φ : Option ℤ → ℝ) :
    ((gsit s k m).hitTimeLaw Mv.human g x).expect φ =
      ((world s).pathLawFrom pol x).expect
        (fun hist => φ ((world s).hitTime s.time (tgs k m g) x hist)) := by
  rw [TickSit.hitTimeLaw, FinDist.expect_map]
  rfl

/-- **The mean discount of a goal with the target `tA` at `node j 0`** is `s.q j`: the event
there ends at once, in `goal j` with the probability `s.q j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `a`: the factor per tick
* `s`: the specification
* `k`, `m`: the numbers of goals
* `i`: the index of the goal
* `j`: the branch

The result is `tickDisc a (gsit s k m) human (Fin.castAdd m i) (node j 0) = s.q j`. -/
theorem disc_node_A (a : ℝ) (s : Spec ι) (k m : ℕ) (i : Fin k) (j : ι) :
    LevelCEndPow.tickDisc a (gsit s k m) Mv.human (Fin.castAdd m i) (St.node j 0) = s.q j := by
  show ((gsit s k m).hitTimeLaw Mv.human (Fin.castAdd m i) (St.node j 0)).expect (tdisc a) = _
  rw [expect_gsit, tgs_left, TickPowMono.expect_hit_node s tA (fun _ _ => rfl)]
  simp [tdisc, tA]

/-- **The mean discount of a goal with the target `tE` at `node j 0`** is 1: the event there
ends at once, in `goal j` or `dead j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `a`: the factor per tick
* `s`: the specification
* `k`, `m`: the numbers of goals
* `i`: the index of the goal
* `j`: the branch

The result is `tickDisc a (gsit s k m) human (Fin.natAdd k i) (node j 0) = 1`. -/
theorem disc_node_E (a : ℝ) (s : Spec ι) (k m : ℕ) (i : Fin m) (j : ι) :
    LevelCEndPow.tickDisc a (gsit s k m) Mv.human (Fin.natAdd k i) (St.node j 0) = 1 := by
  show ((gsit s k m).hitTimeLaw Mv.human (Fin.natAdd k i) (St.node j 0)).expect (tdisc a) = _
  rw [expect_gsit, tgs_right, TickPowMono.expect_hit_node s tE (fun _ _ => rfl)]
  simp [tdisc, tE]

/-- **The mean discount of a goal with the target `tA` at `root`**: the branch `j` ends at the
time `s.k j`, in `goal j` with the probability `s.q j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `a`: the factor per tick
* `s`: the specification
* `k`, `m`: the numbers of goals
* `i`: the index of the goal

The result is `tickDisc a (gsit s k m) human (Fin.castAdd m i) root = ∑ j, p j (q j a^(k j))`. -/
theorem disc_root_A (a : ℝ) (s : Spec ι) (k m : ℕ) (i : Fin k) :
    LevelCEndPow.tickDisc a (gsit s k m) Mv.human (Fin.castAdd m i) St.root =
      ∑ j, s.p j * (s.q j * a ^ s.k j) := by
  show ((gsit s k m).hitTimeLaw Mv.human (Fin.castAdd m i) St.root).expect (tdisc a) = _
  rw [expect_gsit, tgs_left, TickPowMono.expect_hit_root s tA (fun _ _ => rfl) rfl]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : tdisc a (if (tA (St.goal j) : Bool) = true then some (s.k j : ℤ) else none) =
      a ^ s.k j := by
    simp [tdisc, tA]
  have h2 : tdisc a (if (tA (St.dead j) : Bool) = true then some (s.k j : ℤ) else none) = 0 := by
    simp [tdisc, tA]
  show s.p j * (s.q j * tdisc a (if (tA (St.goal j) : Bool) = true then some (s.k j : ℤ)
      else none) + (1 - s.q j) * tdisc a (if (tA (St.dead j) : Bool) = true then
      some (s.k j : ℤ) else none)) = _
  rw [h1, h2]
  ring

/-- **The mean discount of a goal with the target `tE` at `root`**: the branch `j` ends at the
time `s.k j`, in `goal j` or `dead j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `a`: the factor per tick
* `s`: the specification
* `k`, `m`: the numbers of goals
* `i`: the index of the goal

The result is `tickDisc a (gsit s k m) human (Fin.natAdd k i) root = ∑ j, p j a^(k j)`. -/
theorem disc_root_E (a : ℝ) (s : Spec ι) (k m : ℕ) (i : Fin m) :
    LevelCEndPow.tickDisc a (gsit s k m) Mv.human (Fin.natAdd k i) St.root =
      ∑ j, s.p j * a ^ s.k j := by
  show ((gsit s k m).hitTimeLaw Mv.human (Fin.natAdd k i) St.root).expect (tdisc a) = _
  rw [expect_gsit, tgs_right, TickPowMono.expect_hit_root s tE (fun _ _ => rfl) rfl]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : tdisc a (if (tE (St.goal j) : Bool) = true then some (s.k j : ℤ) else none) =
      a ^ s.k j := by
    simp [tdisc, tE]
  have h2 : tdisc a (if (tE (St.dead j) : Bool) = true then some (s.k j : ℤ) else none) =
      a ^ s.k j := by
    simp [tdisc, tE]
  show s.p j * (s.q j * tdisc a (if (tE (St.goal j) : Bool) = true then some (s.k j : ℤ)
      else none) + (1 - s.q j) * tdisc a (if (tE (St.dead j) : Bool) = true then
      some (s.k j : ℤ) else none)) = _
  rw [h1, h2]
  ring

/-- **An individual power with the sum form in the situation**, split into the goals of `tA` and
of `tE`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `hsum`: `I` has the sum form with `f` and `F`
* `s`: the specification (implicit)
* `k`, `m`: the numbers of goals (implicit)
* `hA`: the situation is admissible
* `x`: the state

The result is `I(x) = F (∑_tA f C + ∑_tE f C)`. -/
theorem ipv_gsit {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ}
    (hsum : TickIPSumForm C I f F) {s : Spec ι} {k m : ℕ} (hA : (gsit s k m).Adm) (x : St ι) :
    (gsit s k m).ipv I Mv.human x =
      F (∑ i : Fin k, f ((gsit s k m).capv C Mv.human (Fin.castAdd m i) x) +
        ∑ i : Fin m, f ((gsit s k m).capv C Mv.human (Fin.natAdd k i) x)) := by
  rw [hsum.2.2.2.2 _ _ ⟨gsit s k m, Mv.human, x, List.finRange (k + m), tgs k m,
    fun _ => 1, hA, List.mem_singleton.2 rfl, rfl, List.nodup_finRange _, rfl, rfl, rfl⟩]
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn,
    Fin.sum_univ_add]
  rfl

/-! ### The specification with a side branch -/

/-- **the specification with a side branch**: the branch `some true`, with the probability `p`,
has a chain of `n` ticks; the branch `some false`, with `1 − p`, has none; both end in `goal b`
with the probability `r`.  The side branch `none` has the probability 0 and no chain, and ends in
`goal none` with the probability `u`: `root` does not reach it, so the state `node none 0` and
`root` are not related by a wait.

* `p`: the probability of the wait
* `n`: the length of the wait, in ticks
* `r`: the probability of the goal at the ends that `root` reaches
* `u`: the probability of the goal at the end of the side branch

The result is the specification over the branches `Option Bool`. -/
def sspec (p : ℝ) (n : ℕ) (r u : ℝ) : Spec (Option Bool) :=
  ⟨fun b => match b with
      | some true => p
      | some false => 1 - p
      | none => 0,
    fun b => match b with
      | some true => n
      | _ => 0,
    fun b => match b with
      | some _ => r
      | none => u⟩

/-- The specification meets its laws, for probabilities `p`, `r` and `u`.

* `p`: the probability of the wait (implicit)
* `r`: the probability of the goal at the ends that `root` reaches (implicit)
* `u`: the probability of the goal at the end of the side branch (implicit)
* `hp`: `p ∈ [0, 1]`
* `n`: the length of the wait
* `hr`: `r ∈ [0, 1]`
* `hu`: `u ∈ [0, 1]`

The result is `(sspec p n r u).WF`. -/
theorem sspec_wf {p r u : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) (hr : r ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) : (sspec p n r u).WF where
  p_nonneg := by
    intro b
    rcases b with _ | _ | _
    · exact le_rfl
    · exact sub_nonneg.2 hp.2
    · exact hp.1
  p_sum := by
    rw [Fintype.sum_option, Fintype.sum_bool]
    show (0 : ℝ) + (p + (1 - p)) = 1
    ring
  q_nonneg := by
    intro b
    rcases b with _ | _
    · exact hu.1
    · exact hr.1
  q_le_one := by
    intro b
    rcases b with _ | _
    · exact hu.2
    · exact hr.2

/-- The mean discount of the ends at `root` of the specification with a side branch.

* `a`: the factor per tick
* `p`: the probability of the wait
* `n`: the length of the wait
* `r`, `u`: the probabilities of the goal

The result is `∑ j, p j a^(k j) = p a^n + (1 − p)`. -/
theorem sum_sspec_E (a p : ℝ) (n : ℕ) (r u : ℝ) :
    ∑ j, (sspec p n r u).p j * a ^ (sspec p n r u).k j = p * a ^ n + (1 - p) := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  show (0 : ℝ) * a ^ 0 + (p * a ^ n + (1 - p) * a ^ 0) = p * a ^ n + (1 - p)
  ring

/-- The mean discount of the goal at `root` of the specification with a side branch.

* `a`: the factor per tick
* `p`: the probability of the wait
* `n`: the length of the wait
* `r`, `u`: the probabilities of the goal

The result is `∑ j, p j (q j a^(k j)) = (p a^n + (1 − p)) r`. -/
theorem sum_sspec_A (a p : ℝ) (n : ℕ) (r u : ℝ) :
    ∑ j, (sspec p n r u).p j * ((sspec p n r u).q j * a ^ (sspec p n r u).k j) =
      (p * a ^ n + (1 - p)) * r := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  show (0 : ℝ) * (u * a ^ 0) + (p * (r * a ^ n) + (1 - p) * (r * a ^ 0)) =
    (p * a ^ n + (1 - p)) * r
  ring

end I6aMono

end SafeAgents

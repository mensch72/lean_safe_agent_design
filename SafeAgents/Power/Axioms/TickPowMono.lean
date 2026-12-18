import SafeAgents.Power.Axioms.TickScaledReal
import SafeAgents.Power.Axioms.SMPowMono

/-!
# The power form of the inner function from (I6a) on the Tick domain

The repair `FindingI6aPowerWCMono` of `Trial/Power/I6Verdicts.lean` (ruling 112) holds: under the
form `TickGACPowForm` (here `TFormOn C s a`), the sum form (A-I) with `f` strictly increasing on
`[0, 1]`, and (I6a) on the Tick domain, `f` is a power on `[0, 1]` (`TickPowMono.power_of_i6a`).

In the gadgets of `TickFirstGACGadgets.lean` only `root` has a random future, so the argument of
`SMPowMono.lean` with pairs does not carry over.  Here the state with the profile is
`node false 0`, where the event ends at once, and `root` waits `n` ticks with the probability `p`
before an identical chain (`TickPowMono.wspec`, `TickPowMono.wsit`):

* at `node false 0` the profile is `k · {u^s} + m · {1}` (`capv_node_A`, `capv_node_E`), and at
  `root` every entry is scaled by `c = (p a^n + (1 − p))^s` (`capv_root_scale`), which takes every
  value in `(0, 1)`;
* (I6a) then keeps the strict order of `k f(x) + m f(1)` under the scaling (`step_lt`), so the
  ratios `f x / f 1` and `f (c x) / f c` agree with the same rationals (`ratio_eq`), and
  `f (c x) = f c / f 1 · f x` (`mul_of_i6a`);
* F3 gives the power (`SMPowMono.power_of_mul`).
-/

namespace SafeAgents

namespace TickPowMono

open Set
open SMGadget (sig Mv)
open TickGadget (Spec St world mRoot mStep mGoal mDead chain pol pol_onMenu rankLaw)

/-- **the specification of the gadget with a random wait**: the branch `true`, with the
probability `p`, has a chain of `n` ticks; the branch `false`, with `1 − p`, has none; each ends
in `goal b` with the probability `u`, else in `dead b`.

* `p`: the probability of the wait
* `n`: the length of the wait, in ticks
* `u`: the probability of `goal b` at the end of each chain

The result is the specification over the branches `Bool`. -/
def wspec (p : ℝ) (n : ℕ) (u : ℝ) : Spec Bool :=
  ⟨fun b => if b then p else 1 - p, fun b => if b then n else 0, fun _ => u⟩

/-- The specification meets its laws, for probabilities `p` and `u`.

* `p`: the probability of the wait (implicit)
* `u`: the probability of the goal (implicit)
* `hp`: `p ∈ [0, 1]`
* `n`: the length of the wait
* `hu`: `u ∈ [0, 1]`

The result is `(wspec p n u).WF`. -/
theorem wspec_wf {p u : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) (hu : u ∈ Icc (0 : ℝ) 1) :
    (wspec p n u).WF :=
  ⟨fun b => by cases b <;> simp [wspec, hp.1, hp.2], by simp [wspec], fun _ => hu.1,
    fun _ => hu.2⟩

/-- **the target of the goal**: the states `goal b`.

* `ι`: the type of the branches (implicit)

The result is the target, a predicate on the states. -/
def tA {ι : Type} : St ι → Bool
  | .goal _ => true
  | _ => false

/-- **the target of the end**: the states `goal b` and `dead b`.

* `ι`: the type of the branches (implicit)

The result is the target, a predicate on the states. -/
def tE {ι : Type} : St ι → Bool
  | .goal _ => true
  | .dead _ => true
  | _ => false

/-- **the targets of the gadget**: `k` goals with the target `tA`, then `m` with `tE`.

* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE`

The result is the targets of the goals `Fin (k + m)`. -/
def tg (k m : ℕ) : Fin (k + m) → St Bool → Bool := Fin.append (fun _ => tA) (fun _ => tE)

variable {ι : Type} [Fintype ι]

/-- **The capability along a chain**, for any probability of the goal: if every step of the
chain has the weight `c` and the target contains no state `node j m` with `m < n`, then at
`node j n` it is `c^n` times the weighted indicators of the two ends.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `w`: the weights of the moves
* `T`: the target
* `j`: the branch
* `c`: the weight of a step
* `hstep`: every step `mStep j m` has the weight `c`
* `n`: the index of the state

The result is the formula at every `node j n` whose chain avoids the target. -/
theorem gacBelow_chain (s : Spec ι) (w : Move sig (St ι) → ℝ) (T : St ι → Bool) (j : ι)
    (c : ℝ) (hstep : ∀ m, w (mStep j m) = c) :
    ∀ n, (∀ m < n, T (St.node j m) = false) →
      (world s).gacBelow w pol T (fun _ => 0) (St.node j n) =
        c ^ n * (s.q j * (w (mGoal j) * if T (St.goal j) then 1 else 0) +
          (1 - s.q j) * (w (mDead j) * if T (St.dead j) then 1 else 0)) := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s), EventGameForm.moveLawAt,
      FinDist.expect_reweight, TickGadget.expect_moveLaw_node_zero]
    have hT : (world s).isTerminal (St.node j 0) = false := rfl
    have h1 : (mGoal j).dst = St.goal j := rfl
    have h2 : (mDead j).dst = St.dead j := rfl
    have hh : (world s).hit T (mGoal j) = T (St.goal j) := TickScaled.hit_eq s T _
    have hd : (world s).hit T (mDead j) = T (St.dead j) := TickScaled.hit_eq s T _
    simp only [hT, hh, hd, h1, h2, TickScaled.gacBelow_leaf s w T ⟨j, Or.inl rfl⟩,
      TickScaled.gacBelow_leaf s w T ⟨j, Or.inr rfl⟩, Bool.false_eq_true, ↓reduceIte,
      zero_add, smul_eq_mul, pow_zero, one_mul]
  | succ n ih =>
    intro hn
    rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s), EventGameForm.moveLawAt,
      FinDist.expect_reweight, TickGadget.expect_moveLaw_node_succ]
    have hT : (world s).isTerminal (St.node j (n + 1)) = false := rfl
    have h1 : (mStep j n).dst = St.node j n := rfl
    have hh : (world s).hit T (mStep j n) = false := by
      rw [TickScaled.hit_eq, h1]; exact hn n (Nat.lt_succ_self n)
    simp only [hT, hh, h1, Bool.false_eq_true, ↓reduceIte, zero_add, smul_eq_mul, hstep,
      ih fun m hm => hn m (Nat.lt_succ_of_lt hm)]
    ring

/-- **The capability with the weight 1 of `tE` is 1 everywhere**: every history ends in
`goal b` or `dead b`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `hs`: the laws of `s`
* `x`: the state

The result is `(world s).gac (fun _ => 1) pol tE (fun _ => 0) x = 1`. -/
theorem gac_tE (s : Spec ι) (hs : s.WF) (x : St ι) :
    (world s).gac (fun _ => 1) pol tE (fun _ => 0) x = 1 := by
  have hnode : ∀ b m, (world s).gac (fun _ => 1) pol tE (fun _ => 0) (St.node b m) = 1 := by
    intro b m
    rw [EventGameForm.gac]
    simp only [tE, Bool.false_eq_true, ↓reduceIte]
    rw [gacBelow_chain s _ tE b 1 (fun _ => rfl) m (fun _ _ => rfl)]
    simp [tE]
  cases x with
  | root =>
    rw [EventGameForm.gac]
    simp only [tE, Bool.false_eq_true, ↓reduceIte]
    rw [EventGameForm.gacBelow_eq _ (rankLaw _) _ pol (pol_onMenu _), EventGameForm.moveLawAt,
      FinDist.expect_reweight, TickGadget.expect_moveLaw_root]
    have hT : (world s).isTerminal St.root = false := rfl
    have hv : ∀ b, (if (world s).hit tE (mRoot b (s.k b)) = true
        then (1 : ℝ) else (world s).gacBelow (fun _ => 1) pol tE (fun _ => 0)
          (mRoot b (s.k b)).dst) = 1 := by
      intro b
      have h := hnode b (s.k b)
      rw [EventGameForm.gac] at h
      rw [TickScaled.hit_eq]
      exact h
    simp only [hT, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, zero_add, hv]
    exact hs.p_sum
  | node b m => exact hnode b m
  | goal b => simp [EventGameForm.gac, tE]
  | dead b => simp [EventGameForm.gac, tE]

omit [Fintype ι] in
/-- Along the chain of the branch `j` and then a state `y`, the first state in a target with no
`node` is `y` if it is in the target, and there is none otherwise.

* `ι`: the type of the branches (implicit)
* `T`: the target
* `hT`: no state `node j m` is in `T`
* `j`: the branch
* `n`: the length of the chain
* `y`: the last state

The result is `((chain j n).map Move.dst ++ [y]).find? T = if T y then some y else none`. -/
theorem find_chain (T : St ι → Bool) (hT : ∀ j m, T (St.node j m) = false) (j : ι) (n : ℕ)
    (y : St ι) :
    ((chain j n).map Move.dst ++ [y]).find? T = if T y then some y else none := by
  induction n with
  | zero => by_cases hy : T y <;> simp [chain, hy]
  | succ n ih => simpa [chain, mStep, hT] using ih

/-- **The expectation over the hitting time at `node j n`** of a target with no `node`: the
time `n`, at `goal j` with the probability `s.q j` and at `dead j` otherwise.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `T`: the target
* `hT`: no state `node j m` is in `T`
* `j`: the branch
* `n`: the index of the state
* `φ`: the function of the hitting time

The result is the expectation, as the sum over the two ends. -/
theorem expect_hit_node (s : Spec ι) (T : St ι → Bool) (hT : ∀ j m, T (St.node j m) = false)
    (j : ι) (n : ℕ) (φ : Option ℤ → ℝ) :
    ((world s).pathLawFrom pol (St.node j n)).expect
        (fun hist => φ ((world s).hitTime s.time T (St.node j n) hist)) =
      s.q j * φ (if T (St.goal j) then some (n : ℤ) else none) +
        (1 - s.q j) * φ (if T (St.dead j) then some (n : ℤ) else none) := by
  rw [TickGadget.expect_pathLawFrom_node]
  have e : ∀ y, (world s).hitTime s.time T (St.node j n) (chain j n ++
      [⟨St.node j 0, (), St.node j 0, (), y⟩]) =
        if T y then some (s.time y - s.time (St.node j n)) else none := by
    intro y
    rw [EventGameForm.hitTime, TickGadget.startSeq_eq, List.map_append, List.map_cons,
      List.map_nil, List.find?_cons_of_neg (by simp [hT]), find_chain T hT]
    split_ifs <;> rfl
  simp only [mGoal, mDead, e, smul_eq_mul]
  congr 2 <;> split_ifs <;> simp [TickGadget.Spec.time]

/-- **The expectation over the hitting time at `root`** of a target with neither `root` nor a
`node`: the branch `j` ends at the time `s.k j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `T`: the target
* `hT`: no state `node j m` is in `T`
* `hr`: `root` is not in `T`
* `φ`: the function of the hitting time

The result is the expectation, as the sum over the branches and the two ends. -/
theorem expect_hit_root (s : Spec ι) (T : St ι → Bool) (hT : ∀ j m, T (St.node j m) = false)
    (hr : T St.root = false) (φ : Option ℤ → ℝ) :
    ((world s).pathLawFrom pol St.root).expect
        (fun hist => φ ((world s).hitTime s.time T St.root hist)) =
      ∑ j, s.p j * (s.q j * φ (if T (St.goal j) then some (s.k j : ℤ) else none) +
        (1 - s.q j) * φ (if T (St.dead j) then some (s.k j : ℤ) else none)) := by
  rw [TickGadget.expect_pathLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ y, (world s).hitTime s.time T St.root (mRoot j (s.k j) :: (chain j (s.k j) ++
      [⟨St.node j 0, (), St.node j 0, (), y⟩])) =
        if T y then some (s.time y - s.time St.root) else none := by
    intro y
    rw [EventGameForm.hitTime, TickGadget.startSeq_eq, List.map_cons, List.map_append,
      List.map_cons, List.map_nil, List.find?_cons_of_neg (by simp [hr]),
      List.find?_cons_of_neg (by simp [mRoot, hT]), find_chain T hT]
    split_ifs <;> rfl
  simp only [mGoal, mDead, e, smul_eq_mul]
  congr 3

section Level

/-- **the discount of a hitting time on the Tick domain**: `a^k` for a hit at `k`, 0 for no hit.

* `a`: the base

The result is the function of the hitting time. -/
noncomputable def tdisc (a : ℝ) : Option ℤ → ℝ := fun o => match o with
  | some k => a ^ k.toNat
  | none => 0

/-- **the form `TickGACPowForm` with given `s` and `a`**: on every admissible situation of the Tick
domain, at the start states, `C = (E a^τ)^s` for the hitting time `τ`.

* `C`: the capability object
* `s`: the exponent
* `a`: the base

The result is the proposition. -/
def TFormOn (C : GACObject ℝ) (s a : ℝ) : Prop :=
  ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true → σ.capv C h g x = ((σ.hitTimeLaw h g x).expect (tdisc a)) ^ s

/-- **the situation of the gadget with a random wait**: `TickScaled.sit` over `wspec p n u`,
with `k` goals of the target `tA` and `m` of the target `tE`; every state is a start state.

* `p`: the probability of the wait
* `n`: the length of the wait, in ticks
* `u`: the probability of `goal b` at the end of each chain
* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE`

The result is the situation of the Tick domain. -/
@[reducible] noncomputable def wsit (p : ℝ) (n : ℕ) (u : ℝ) (k m : ℕ) : TickSit ℝ :=
  TickScaled.sit (wspec p n u) (k + m) (tg k m)

/-- The first `k` goals have the target `tA`.

* `k`, `m`: the numbers of goals
* `i`: the index

The result is `tg k m (Fin.castAdd m i) = tA`. -/
theorem tg_left (k m : ℕ) (i : Fin k) : tg k m (Fin.castAdd m i) = tA :=
  Fin.append_left _ _ i

/-- The last `m` goals have the target `tE`.

* `k`, `m`: the numbers of goals
* `i`: the index

The result is `tg k m (Fin.natAdd k i) = tE`. -/
theorem tg_right (k m : ℕ) (i : Fin m) : tg k m (Fin.natAdd k i) = tE :=
  Fin.append_right _ _ i

/-- Every goal has the target `tA` or `tE`.

* `k`, `m`: the numbers of goals
* `g`: the goal

The result is `tg k m g = tA ∨ tg k m g = tE`. -/
theorem tg_cases (k m : ℕ) (g : Fin (k + m)) : tg k m g = tA ∨ tg k m g = tE :=
  Fin.addCases (motive := fun g => tg k m g = tA ∨ tg k m g = tE)
    (fun i => Or.inl (tg_left k m i)) (fun i => Or.inr (tg_right k m i)) g

/-- **The gadget is admissible** when it has a goal of the target `tE` (`gac_tE`).

* `p`: the probability of the wait (implicit)
* `hp`: `p ∈ [0, 1]`
* `n`: the length of the wait, in ticks
* `u`: the probability of the goal at the end (implicit)
* `hu`: `u ∈ [0, 1]`
* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE` (implicit)
* `hm`: `0 < m`

The result is `(wsit p n u k m).Adm`. -/
theorem wsit_adm {p u : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) (hu : u ∈ Icc (0 : ℝ) 1) (k : ℕ)
    {m : ℕ} (hm : 0 < m) : (wsit p n u k m).Adm := by
  refine ⟨TickScaled.isTick (wspec_wf hp n hu), TickGadget.isPolicy (wspec p n u), ?_⟩
  intro h _ x _
  refine ⟨Fin.natAdd k ⟨0, hm⟩, (List.mem_finRange _ : _ ∈ List.finRange (k + m)), ?_⟩
  rw [TickScaled.cap_eq, tg_right, gac_tE _ (wspec_wf hp n hu) x]
  exact one_pos

/-- Every `g` is a goal of the human in the gadget.

* `p`: the probability of the wait
* `n`: the length of the wait, in ticks
* `u`: the probability of `goal b` at the end of each chain
* `k`, `m`: the numbers of goals
* `g`: the goal

The result is `(wsit p n u k m).IsGoal human g`. -/
theorem wsit_isGoal (p : ℝ) (n : ℕ) (u : ℝ) (k m : ℕ) (g : Fin (k + m)) :
    (wsit p n u k m).IsGoal Mv.human g :=
  ⟨List.mem_singleton.2 rfl, (List.mem_finRange g : g ∈ List.finRange (k + m))⟩

/-- The expectation over the law of the hitting time in the gadget, as one over the histories
under `pol`.

* `p`: the probability of the wait (implicit)
* `u`: the probability of the goal (implicit)
* `n`: the length of the wait (implicit)
* `k`, `m`: the numbers of goals (implicit)
* `g`: the goal
* `x`: the state
* `φ`: the function of the hitting time

The result is the equality of the two expectations. -/
theorem expect_wsit {p u : ℝ} {n k m : ℕ} (g : Fin (k + m)) (x : St Bool) (φ : Option ℤ → ℝ) :
    ((wsit p n u k m).hitTimeLaw Mv.human g x).expect φ =
      ((world (wspec p n u)).pathLawFrom pol x).expect
        (fun hist => φ ((world (wspec p n u)).hitTime (wspec p n u).time (tg k m g) x hist)) := by
  rw [TickSit.hitTimeLaw, FinDist.expect_map]
  rfl

/-- **The capability at `node false 0`** under `TFormOn C s a`: the event there ends at once.

* `C`: the capability object (implicit)
* `s`: the exponent (implicit)
* `a`: the base (implicit)
* `hform`: `TFormOn C s a`
* `p`: the probability of the wait (implicit)
* `hp`: `p ∈ [0, 1]`
* `n`: the length of the wait, in ticks
* `u`: the probability of the goal at the end (implicit)
* `hu`: `u ∈ [0, 1]`
* `k`, `m`: the numbers of goals (implicit)
* `hm`: `0 < m`
* `g`: the goal

The result is the `s`-th power of the weighted indicators of the two ends. -/
theorem capv_node {C : GACObject ℝ} {s a : ℝ} (hform : TFormOn C s a) {p u : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) (hu : u ∈ Icc (0 : ℝ) 1) {k m : ℕ} (hm : 0 < m)
    (g : Fin (k + m)) :
    (wsit p n u k m).capv C Mv.human g (St.node false 0) =
      (((wspec p n u).q false * (if tg k m g (St.goal false) then 1 else 0) +
        (1 - (wspec p n u).q false) * (if tg k m g (St.dead false) then 1 else 0))) ^ s := by
  rw [hform _ _ _ _ (wsit_adm hp n hu k hm) (wsit_isGoal _ _ _ _ _ g) rfl, expect_wsit,
    expect_hit_node _ _ (fun _ _ => ?_)]
  · congr 1
    congr 1 <;> split_ifs <;> simp [tdisc]
  · rcases tg_cases k m g with h | h <;> rw [h] <;> rfl

/-- **The capability at `root`** under `TFormOn C s a`: that at `node false 0` with the expected
discount `p a^n + (1 − p)` of the wait.

* `C`: the capability object (implicit)
* `s`: the exponent (implicit)
* `a`: the base (implicit)
* `hform`: `TFormOn C s a`
* `p`: the probability of the wait (implicit)
* `hp`: `p ∈ [0, 1]`
* `n`: the length of the wait, in ticks
* `u`: the probability of the goal at the end (implicit)
* `hu`: `u ∈ [0, 1]`
* `k`, `m`: the numbers of goals (implicit)
* `hm`: `0 < m`
* `g`: the goal

The result is the `s`-th power of the product. -/
theorem capv_root {C : GACObject ℝ} {s a : ℝ} (hform : TFormOn C s a) {p u : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) (hu : u ∈ Icc (0 : ℝ) 1) {k m : ℕ} (hm : 0 < m)
    (g : Fin (k + m)) :
    (wsit p n u k m).capv C Mv.human g St.root =
      ((p * a ^ n + (1 - p)) * ((wspec p n u).q false * (if tg k m g (St.goal false) then 1 else 0)
        + (1 - (wspec p n u).q false) * (if tg k m g (St.dead false) then 1 else 0))) ^ s := by
  have hnode : ∀ j m', tg k m g (St.node j m') = false := by
    intro j m'
    rcases tg_cases k m g with h | h <;> rw [h] <;> rfl
  have hgd : tg k m g (St.goal true) = tg k m g (St.goal false) ∧
      tg k m g (St.dead true) = tg k m g (St.dead false) := by
    rcases tg_cases k m g with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
  have hr : tg k m g St.root = false := by
    rcases tg_cases k m g with h | h <;> rw [h] <;> rfl
  rw [hform _ _ _ _ (wsit_adm hp n hu k hm) (wsit_isGoal _ _ _ _ _ g) rfl, expect_wsit,
    expect_hit_root _ _ hnode hr, Fintype.sum_bool, hgd.1, hgd.2]
  congr 1
  split_ifs <;> simp only [tdisc, wspec, ↓reduceIte, Bool.false_eq_true, Int.toNat_natCast,
    pow_zero] <;> ring

/-- The capability of a goal with the target `tA` at `node false 0` is `u^s`.

* `C`: the capability object (implicit)
* `s`: the exponent (implicit)
* `a`: the base (implicit)
* `hform`: `TFormOn C s a`
* `p`: the probability of the wait (implicit)
* `hp`: `p ∈ [0, 1]`
* `n`: the length of the wait, in ticks
* `u`: the probability of the goal at the end (implicit)
* `hu`: `u ∈ [0, 1]`
* `k`, `m`: the numbers of goals (implicit)
* `hm`: `0 < m`
* `i`: the index of the goal

The result is `u ^ s`. -/
theorem capv_node_A {C : GACObject ℝ} {s a : ℝ} (hform : TFormOn C s a) {p u : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) (hu : u ∈ Icc (0 : ℝ) 1) {k m : ℕ} (hm : 0 < m)
    (i : Fin k) :
    (wsit p n u k m).capv C Mv.human (Fin.castAdd m i) (St.node false 0) = u ^ s := by
  rw [capv_node hform hp n hu hm, tg_left]
  simp [tA, wspec]

/-- The capability of a goal with the target `tE` at `node false 0` is 1.

* `C`: the capability object (implicit)
* `s`: the exponent (implicit)
* `a`: the base (implicit)
* `hform`: `TFormOn C s a`
* `p`: the probability of the wait (implicit)
* `hp`: `p ∈ [0, 1]`
* `n`: the length of the wait, in ticks
* `u`: the probability of the goal at the end (implicit)
* `hu`: `u ∈ [0, 1]`
* `k`, `m`: the numbers of goals (implicit)
* `hm`: `0 < m`
* `i`: the index of the goal

The result is 1. -/
theorem capv_node_E {C : GACObject ℝ} {s a : ℝ} (hform : TFormOn C s a) {p u : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) (hu : u ∈ Icc (0 : ℝ) 1) {k m : ℕ} (hm : 0 < m)
    (i : Fin m) :
    (wsit p n u k m).capv C Mv.human (Fin.natAdd k i) (St.node false 0) = 1 := by
  rw [capv_node hform hp n hu hm, tg_right]
  simp [tE, wspec]

/-- **The wait scales every capability alike**: at `root` it is `(p a^n + (1 − p))^s` times that
at `node false 0`.

* `C`: the capability object (implicit)
* `s`: the exponent (implicit)
* `a`: the base (implicit)
* `hform`: `TFormOn C s a`
* `ha0`: `0 < a`
* `p`: the probability of the wait (implicit)
* `hp`: `p ∈ [0, 1]`
* `n`: the length of the wait, in ticks
* `u`: the probability of the goal at the end (implicit)
* `hu`: `u ∈ [0, 1]`
* `k`, `m`: the numbers of goals (implicit)
* `hm`: `0 < m`
* `g`: the goal

The result is the scaling. -/
theorem capv_root_scale {C : GACObject ℝ} {s a : ℝ} (hform : TFormOn C s a) (ha0 : 0 < a)
    {p u : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) (hu : u ∈ Icc (0 : ℝ) 1) {k m : ℕ} (hm : 0 < m)
    (g : Fin (k + m)) :
    (wsit p n u k m).capv C Mv.human g St.root =
      (p * a ^ n + (1 - p)) ^ s * (wsit p n u k m).capv C Mv.human g (St.node false 0) := by
  have hw : 0 ≤ p * a ^ n + (1 - p) :=
    add_nonneg (mul_nonneg hp.1 (pow_nonneg ha0.le n)) (sub_nonneg.2 hp.2)
  have hB : 0 ≤ (wspec p n u).q false * (if tg k m g (St.goal false) then 1 else 0) +
      (1 - (wspec p n u).q false) * (if tg k m g (St.dead false) then 1 else 0) := by
    have h1 : 0 ≤ (wspec p n u).q false := hu.1
    have h2 : 0 ≤ 1 - (wspec p n u).q false := sub_nonneg.2 hu.2
    refine add_nonneg (mul_nonneg h1 ?_) (mul_nonneg h2 ?_) <;> split_ifs <;> norm_num
  rw [capv_root hform hp n hu hm, capv_node hform hp n hu hm, Real.mul_rpow hw hB]

/-- **The power in the gadget has the sum form**, split into the goals of `tA` and of `tE`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `hsum`: `I` has the sum form with `f` and `F`
* `p`: the probability of the wait (implicit)
* `hp`: `p ∈ [0, 1]`
* `n`: the length of the wait, in ticks
* `u`: the probability of the goal at the end (implicit)
* `hu`: `u ∈ [0, 1]`
* `k`: the number of goals with the target `tA`
* `m`: the number of goals with the target `tE` (implicit)
* `hm`: `0 < m`
* `x`: the state

The result is `I(x) = F (∑_tA f C + ∑_tE f C)`. -/
theorem ipv_wsit {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ}
    (hsum : TickIPSumForm C I f F) {p u : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ)
    (hu : u ∈ Icc (0 : ℝ) 1) (k : ℕ) {m : ℕ} (hm : 0 < m) (x : St Bool) :
    (wsit p n u k m).ipv I Mv.human x =
      F (∑ i : Fin k, f ((wsit p n u k m).capv C Mv.human (Fin.castAdd m i) x) +
        ∑ i : Fin m, f ((wsit p n u k m).capv C Mv.human (Fin.natAdd k i) x)) := by
  rw [hsum.2.2.2.2 _ _ ⟨wsit p n u k m, Mv.human, x, List.finRange (k + m), tg k m,
    fun _ => 1, wsit_adm hp n hu k hm, List.mem_singleton.2 rfl, rfl,
    List.nodup_finRange _, rfl, rfl, rfl⟩]
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn,
    Fin.sum_univ_add]
  rfl

/-- The expected discount of the wait is positive.

* `a`: the base (implicit)
* `p`: the probability of the wait (implicit)
* `ha0`: `0 < a`
* `hp`: `p ∈ [0, 1]`
* `n`: the length of the wait

The result is `0 < p * a ^ n + (1 − p)`. -/
theorem w_pos {a p : ℝ} (ha0 : 0 < a) (hp : p ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    0 < p * a ^ n + (1 - p) := by
  rcases eq_or_lt_of_le hp.2 with h | h
  · rw [h, sub_self, add_zero, one_mul]; exact pow_pos ha0 n
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hp.1 (pow_pos ha0 n).le) (sub_pos.2 h)

/-- **(I6a) on the gadgets**: with `c = (p a^n + (1 − p))^s < 1`, the strict order of the sums
`k f(u^s) + m f(1)` at `node false 0` is kept at `root`, where every entry is scaled by `c`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `s`: the exponent of the form (implicit)
* `a`: the base of the form (implicit)
* `hs`: `0 < s`
* `ha0`: `0 < a`
* `hform`: `TFormOn C s a`
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6a) on the Tick domain
* `p`: the probability of the wait (implicit)
* `hp`: `p ∈ [0, 1]`
* `n`: the length of the wait (implicit)
* `hw1`: `p * a ^ n + (1 − p) < 1`
* `u`, `u'`: the probabilities of the goal in the two gadgets (implicit)
* `hu`, `hu'`: they lie in `[0, 1]`
* `k`, `m`, `k'`, `m'`: the numbers of goals of the two gadgets (implicit)
* `hm`, `hm'`: `0 < m`, `0 < m'`
* `hlt`: the strict order at `node false 0`

The result is the strict order of the scaled sums. -/
theorem step_lt {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ} {s a : ℝ} (hs : 0 < s)
    (ha0 : 0 < a) (hform : TFormOn C s a) (hsum : TickIPSumForm C I f F)
    (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6aTick C I) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {n : ℕ} (hw1 : p * a ^ n + (1 - p) < 1) {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hu' : u' ∈ Icc (0 : ℝ) 1) {k m k' m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (hlt : k * f (u ^ s) + m * f 1 < k' * f (u' ^ s) + m' * f 1) :
    k * f ((p * a ^ n + (1 - p)) ^ s * u ^ s) + m * f ((p * a ^ n + (1 - p)) ^ s) <
      k' * f ((p * a ^ n + (1 - p)) ^ s * u' ^ s) + m' * f ((p * a ^ n + (1 - p)) ^ s) := by
  have hf0 := hsum.2.1
  have hFm := hsum.2.2.2.1
  have hw0 := w_pos ha0 hp n
  set c := (p * a ^ n + (1 - p)) ^ s with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hw0 s
  have hc1 : c < 1 := Real.rpow_lt_one hw0.le hw1 hs
  have hpow : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → v ^ s ∈ Icc (0 : ℝ) 1 := fun hv =>
    ⟨Real.rpow_nonneg hv.1 s, Real.rpow_le_one hv.1 hv.2 hs.le⟩
  have hcm : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → c * v ∈ Icc (0 : ℝ) 1 := fun hv =>
    ⟨mul_nonneg hc0.le hv.1, (mul_le_of_le_one_right hc0.le hv.2).trans hc1.le⟩
  have hf1 : 0 < f 1 := SMPowMono.f_pos hfm hf0 one_pos le_rfl
  have hfc : 0 < f c := SMPowMono.f_pos hfm hf0 hc0 hc1.le
  have hnode : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → ∀ {k m : ℕ}, 0 < m →
      (wsit p n v k m).ipv I Mv.human (St.node false 0) = F (k * f (v ^ s) + m * f 1) := by
    intro v hv k m hm
    rw [ipv_wsit hsum hp n hv k hm]
    simp only [capv_node_A hform hp n hv hm, capv_node_E hform hp n hv hm, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hroot : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) 1 → ∀ {k m : ℕ}, 0 < m →
      (wsit p n v k m).ipv I Mv.human St.root = F (k * f (c * v ^ s) + m * f c) := by
    intro v hv k m hm
    rw [ipv_wsit hsum hp n hv k hm]
    simp only [capv_root_scale hform ha0 hp n hv hm, capv_node_A hform hp n hv hm,
      capv_node_E hform hp n hv hm, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hpos : ∀ {x y : ℝ} {k m : ℕ}, 0 ≤ f x → 0 < f y → 0 < m →
      (k : ℝ) * f x + m * f y ∈ Ioi (0 : ℝ) := fun hx hy hm =>
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) hx)
      (mul_pos (Nat.cast_pos.2 hm) hy)
  have h6 := hI6 (wsit p n u k m) Mv.human St.root (St.node false 0) (wsit p n u' k' m')
    Mv.human St.root (St.node false 0) c (wsit_adm hp n hu k hm) (wsit_adm hp n hu' k' hm')
    (List.mem_singleton.2 rfl) (List.mem_singleton.2 rfl) hc0 hc1
    (fun g _ => capv_root_scale hform ha0 hp n hu hm g)
    (fun g _ => capv_root_scale hform ha0 hp n hu' hm' g)
    (by
      rw [hnode hu hm, hnode hu' hm']
      exact hFm (hpos (SMPowMono.f_nonneg hfm hf0 (hpow hu)) hf1 hm)
        (hpos (SMPowMono.f_nonneg hfm hf0 (hpow hu')) hf1 hm') hlt)
  rw [hroot hu hm, hroot hu' hm'] at h6
  exact (hFm.lt_iff_lt (hpos (SMPowMono.f_nonneg hfm hf0 (hcm (hpow hu))) hfc hm)
    (hpos (SMPowMono.f_nonneg hfm hf0 (hcm (hpow hu'))) hfc hm')).1 h6

/-- A positive rational is a quotient `j / k` of naturals with `k > 0`.

* `q`: the rational (implicit)
* `hq`: `0 < q`

The result is the existence of `j` and `k`. -/
theorem rat_eq_div {q : ℚ} (hq : 0 < (q : ℝ)) : ∃ j k : ℕ, 0 < k ∧ (q : ℝ) = j / k := by
  have hn : 0 < q.num := Rat.num_pos.2 (by exact_mod_cast hq)
  refine ⟨q.num.toNat, q.den, q.den_pos, ?_⟩
  rw [Rat.cast_def]
  congr 1
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le]

/-- **Two ratios agree if every rational comparison with them agrees**: if `k x < j y` gives
`k X < j Y`, and `j y < k x` gives `j Y < k X`, then `X / Y = x / y`.

* `x`, `y`, `X`, `Y`: the reals (implicit)
* `hx`: `0 ≤ x`
* `hy`: `0 < y`
* `hX`: `0 ≤ X`
* `hY`: `0 < Y`
* `hL`: the comparisons from below
* `hR`: the comparisons from above

The result is `X / Y = x / y`. -/
theorem ratio_eq {x y X Y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hX : 0 ≤ X) (hY : 0 < Y)
    (hL : ∀ k j : ℕ, 0 < k → (k : ℝ) * x < j * y → (k : ℝ) * X < j * Y)
    (hR : ∀ k j : ℕ, 0 < k → (j : ℝ) * y < k * x → (j : ℝ) * Y < k * X) : X / Y = x / y := by
  apply le_antisymm
  · refine le_of_forall_lt_rat_imp_le fun q hq => ?_
    obtain ⟨j, k, hk, hqe⟩ := rat_eq_div ((div_nonneg hx hy.le).trans_lt hq)
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    rw [hqe] at hq ⊢
    rw [div_lt_div_iff₀ hy hk'] at hq
    have := hL k j hk (by linarith)
    rw [div_le_div_iff₀ hY hk']
    linarith
  · refine le_of_forall_rat_lt_imp_le fun q hq => ?_
    rcases le_or_gt (q : ℝ) 0 with h0 | h0
    · exact h0.trans (div_nonneg hX hY.le)
    obtain ⟨j, k, hk, hqe⟩ := rat_eq_div h0
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    rw [hqe] at hq ⊢
    rw [div_lt_div_iff₀ hk' hy] at hq
    have := hR k j hk (by linarith)
    rw [div_le_div_iff₀ hk' hY]
    linarith

/-- **(I6a) makes every scaling multiply `f`**: `c` is `(p a^n + (1 − p))^s` for some `n` and `p`,
and `step_lt` with the profiles `k · {x} + {1}` and `(j + 1) · {1}` gives the rational comparisons
of `ratio_eq`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `s`: the exponent of the form (implicit)
* `a`: the base of the form (implicit)
* `hs`: `0 < s`
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `hform`: `TFormOn C s a`
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6a) on the Tick domain
* `c`: the factor (implicit)
* `hc0`: `0 < c`
* `hc1`: `c < 1`
* `x`: the point

The result is `f (c x) = f c / f 1 * f x` on `[0, 1]`. -/
theorem mul_of_i6a {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ} {s a : ℝ} (hs : 0 < s)
    (ha0 : 0 < a) (ha1 : a < 1) (hform : TFormOn C s a) (hsum : TickIPSumForm C I f F)
    (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6aTick C I) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 1) : ∀ x ∈ Icc (0 : ℝ) 1, f (c * x) = f c / f 1 * f x := by
  have hf0 := hsum.2.1
  set w := c ^ s⁻¹ with hwdef
  have hw0 : 0 < w := Real.rpow_pos_of_pos hc0 _
  have hw1 : w < 1 := Real.rpow_lt_one hc0.le hc1 (inv_pos.2 hs)
  have hwc : w ^ s = c := Real.rpow_inv_rpow hc0.le hs.ne'
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hw0 ha1
  have han : a ^ n < 1 := hn.trans hw1
  set p := (1 - w) / (1 - a ^ n) with hpdef
  have hden : 0 < 1 - a ^ n := sub_pos.2 han
  have hp : p ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hw1.le) hden.le, (div_le_one hden).2 (by linarith)⟩
  have hpw : p * a ^ n + (1 - p) = w := by
    rw [hpdef]
    field_simp
    ring
  intro x hx
  set u := x ^ s⁻¹ with hudef
  have hu : u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 (inv_pos.2 hs).le⟩
  have hux : u ^ s = x := Real.rpow_inv_rpow hx.1 hs.ne'
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hone : (1 : ℝ) ^ s = 1 := Real.one_rpow s
  have hstep := fun {u u' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hu' : u' ∈ Icc (0 : ℝ) 1)
      {k m k' m' : ℕ} (hm : 0 < m) (hm' : 0 < m') =>
    step_lt (k := k) (m := m) (k' := k') (m' := m') hs ha0 hform hsum hfm hI6 hp
      (hpw.symm ▸ hw1) hu hu' hm hm'
  have hx0 : 0 ≤ f x := SMPowMono.f_nonneg hfm hf0 hx
  have hf1 : 0 < f 1 := SMPowMono.f_pos hfm hf0 one_pos le_rfl
  have hcx : c * x ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hc0.le hx.1, (mul_le_of_le_one_right hc0.le hx.2).trans hc1.le⟩
  have hX0 : 0 ≤ f (c * x) := SMPowMono.f_nonneg hfm hf0 hcx
  have hfc : 0 < f c := SMPowMono.f_pos hfm hf0 hc0 hc1.le
  have hr := ratio_eq hx0 hf1 hX0 hfc (fun k j hk hlt => by
      have := hstep hu h1 (k := k) (m := 1) (k' := 0) (m' := j + 1) one_pos (Nat.succ_pos j)
        (by rw [hux]; push_cast; linarith)
      rw [hpw, hwc, hux] at this
      push_cast at this
      linarith)
    (fun k j hk hlt => by
      have := hstep h1 hu (k := 0) (m := j + 1) (k' := k) (m' := 1) (Nat.succ_pos j) one_pos
        (by rw [hux]; push_cast; linarith)
      rw [hpw, hwc, hux] at this
      push_cast at this
      linarith)
  field_simp at hr
  field_simp
  linarith

/-- **(I6a) with the form and an increasing inner function gives a power on the Tick domain**:
`SMPowMono.power_of_mul` with `mul_of_i6a`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `f`: the inner function (implicit)
* `F`: the outer function (implicit)
* `s`: the exponent of the form (implicit)
* `a`: the base of the form (implicit)
* `hs`: `0 < s`
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `hform`: `TFormOn C s a`
* `hsum`: `I` has the sum form with `f` and `F`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hI6`: (I6a) on the Tick domain

The result is some `α` and `ζ > 0` with `f x = α * x ^ ζ` on `[0, 1]`. -/
theorem power_of_i6a {C : GACObject ℝ} {I : IPObject ℝ} {f F : ℝ → ℝ} {s a : ℝ} (hs : 0 < s)
    (ha0 : 0 < a) (ha1 : a < 1) (hform : TFormOn C s a) (hsum : TickIPSumForm C I f F)
    (hfm : StrictMonoOn f (Icc 0 1)) (hI6 : AxiomI6aTick C I) :
    ∃ α ζ : ℝ, 0 < ζ ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x = α * x ^ ζ :=
  SMPowMono.power_of_mul hsum.1 hfm hsum.2.1 fun _ hc0 hc1 =>
    ⟨_, mul_of_i6a hs ha0 ha1 hform hsum hfm hI6 hc0 hc1⟩

end Level

end TickPowMono

end SafeAgents

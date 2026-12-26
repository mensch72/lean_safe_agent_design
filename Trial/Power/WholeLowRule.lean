import Trial.Power.CertEquiv
import Trial.Power.CompoundLevels

/-!
# Trial: the axioms on long-term power, for one move

Definitions for review (plan rule 37). Part C of the package "one list of axioms for the complete
weighted metric": which long-term powers `L` over an aggregate power `P` meet the axioms (L0) to
(L6) below? This file states the axioms (L1) to (L6) about one move; (L0) and the models are in
`WholeLowHier.lean`.

**The setting.** By (L0), *local*, the long-term power of a situation is a function of two things:
the present power `p = P(s)`, and the joint law of the wait `d` until the move ends and of the
long-term power `x` of the situation where it lands. Such a function is a **rule for one move**
(`MoveRule`). Two special cases have names: a sure wait and a sure landing (`valueSure R p d x`),
and a chance move that takes no time (`valueChance R p μ`).

**The axioms** (predicates; none is required, ruling 46).

* (L1) `AxiomNoTime`: *no time, no power*. In a move that takes no time the present power plays no
  role.
* (L2) `AxiomCut`: *cuts*. A process at constant power may be cut into two moves anywhere: the
  long-term power at the cut is all that is needed of what comes after it. The axiom is the
  conjunction of four clauses (`axiomCut_iff`, `WholeLowCut.lean`), each asked at one and the same
  present power: two chance moves without a wait are one (`AxiomTwoChances`), a wait may be cut in
  two (`AxiomCutWait`), chance may be resolved before a wait (`AxiomChanceBefore`) and after it
  (`AxiomChanceAfter`).
* (L3) `AxiomShift`: *common shift*. Adding `c` to the present power and to all later values adds
  `c`.
* (L4) *increasing*: strictly in a later value that has a positive probability (`AxiomMonoLater`),
  and in the present power if the move takes time (`AxiomMonoPower`).
* (L5) `AxiomSteady`: *steady state*. Power `p` now and long-term power `p` later give `p`.
* (L6) `AxiomNoComp`: *no compensation*. There are a wait and a later value for which no present
  power, however large, raises the long-term power above some bound.

**The rules of the note** (`lowRule η a`):
`2^(−η L) = E[(1 − a(D)) 2^(−η P) + a(D) 2^(−η L′)]`, with an exponent `η > 0` and a discount `a`
(`IsDisc`): `a(d + d′) = a(d) a(d′)`, `0 < a(d) < 1` for `d > 0`. The theorem `lowAxioms_iff`
(`WholeLowSat.lean`) says that the axioms hold exactly for these rules. No axiom, and no clause of
(L2) or (L4), follows from the others (`exists_onlyFails`, `WholeLowIndep.lean`). (L3) and (L5) have
readings on whole hierarchies (`WholeLowGlobal.lean`).

**Durations.** The waits are elements of an ordered additive monoid `D`, and the law of a move
gives no weight to negative waits (`IsMoveLaw`). So the axioms are the same for real waits and for
ticks. For real waits `a(d) = γ^d` (`isDisc_real`), without a hypothesis of continuity.

**Status**: definitions only.
-/

namespace SafeAgents

namespace WholeLow

variable {D : Type}

/-! ### Rules for one move -/

/-- **A rule for one move**: the long-term power of a situation as a function of the present power
and of the joint law of the wait until the move ends and of the long-term power after the landing.

* `D`: the durations

The result is the type of such functions. -/
abbrev MoveRule (D : Type) : Type := ℝ → Meas ℝ (D × ℝ) → ℝ

/-- **The law of one move**: a probability on the pairs (wait, later value) that gives no weight to
negative waits.

* `D`: the durations of waits (implicit)
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `lam`: the law

The result is a proposition, the conjunction of the fields. -/
structure IsMoveLaw [Zero D] [LE D] (lam : Meas ℝ (D × ℝ)) : Prop where
  /-- the law is a probability -/
  prob : Meas.IsProb lam
  /-- no wait with positive probability is negative -/
  wait_nonneg : ∀ m ∈ lam.support, 0 ≤ m.1

/-- the law of a move with the sure wait `d`, after which the landing is drawn.

* `D`: the durations of waits (implicit)
* `d`: the wait
* `μ`: the law of the later value

The result is the law of the pair. -/
noncomputable def afterWait (d : D) (μ : Meas ℝ ℝ) : Meas ℝ (D × ℝ) :=
  Meas.map (fun x => (d, x)) μ

/-- **The value of a sure move**: a sure wait and a sure landing.

* `D`: the durations of waits (implicit)
* `R`: the rule
* `p`: the present power
* `d`: the wait
* `x`: the later value

The result is the long-term power before the move. -/
noncomputable def valueSure (R : MoveRule D) (p : ℝ) (d : D) (x : ℝ) : ℝ := R p (Meas.pure (d, x))

/-- **The value of a chance move that takes no time.**

* `D`: the durations of waits (implicit)
* `[Zero D]`: the wait 0
* `R`: the rule
* `p`: the present power
* `μ`: the law of the later value

The result is the long-term power before the move. -/
noncomputable def valueChance [Zero D] (R : MoveRule D) (p : ℝ) (μ : Meas ℝ ℝ) : ℝ :=
  R p (afterWait 0 μ)

/-- **Two moves as one**: the joint law of the total wait and of the value after the second move,
if the first move draws a wait and the law of the second move.

* `D`: the durations of waits (implicit)
* `[Add D]`: the sum of two waits
* `M`: the law of the first wait and of the law of the second move

The result is the law of one move. -/
noncomputable def twoMoves [Add D] (M : Meas ℝ (D × Meas ℝ (D × ℝ))) : Meas ℝ (D × ℝ) :=
  Meas.bind M fun m => Meas.map (fun n => (m.1 + n.1, n.2)) m.2

/-! ### The axioms -/

/-- **(L1), no time, no power**: in a move that takes no time the present power plays no role.
Why it is asked: a situation in which nobody stays has no weight of its own.

* `D`: the durations of waits (implicit)
* `[Zero D]`: the wait 0
* `R`: the rule

The result is that proposition: `p`, `p'` are two present powers, `μ` is the law of the landing. -/
def AxiomNoTime [Zero D] (R : MoveRule D) : Prop :=
  ∀ (p p' : ℝ) (μ : Meas ℝ ℝ), Meas.IsProb μ → valueChance R p μ = valueChance R p' μ

/-- **(L2), cuts**: two moves at the same present power `p`, one after the other, have the
long-term power of the one move that they make up. The left side reads the joint law of the total
wait and of the value at the end; the right side reads the first move and, at the cut, only the
long-term power there.

* `D`: the durations of waits (implicit)
* `[Add D]`, `[Zero D]`, `[LE D]`: the durations
* `R`: the rule

The result is that proposition: `M` is the law of the first wait and of the law of the second
move. -/
def AxiomCut [Add D] [Zero D] [LE D] (R : MoveRule D) : Prop :=
  ∀ (p : ℝ) (M : Meas ℝ (D × Meas ℝ (D × ℝ))), Meas.IsProb M →
    (∀ m ∈ M.support, 0 ≤ m.1 ∧ IsMoveLaw m.2) →
    R p (twoMoves M) = R p (Meas.map (fun m => (m.1, R p m.2)) M)

/-- **(L2), first clause: two chance moves without a wait are one**, at one present power.

* `D`: the durations of moves (implicit)
* `[Zero D]`: the wait 0
* `R`: the rule

The result is that proposition: `M` is the law of the law that the first chance move draws. -/
def AxiomTwoChances [Zero D] (R : MoveRule D) : Prop :=
  ∀ (p : ℝ) (M : Meas ℝ (Meas ℝ ℝ)), Meas.IsProb M → (∀ μ ∈ M.support, Meas.IsProb μ) →
    valueChance R p (Meas.bind M id) = valueChance R p (Meas.map (valueChance R p) M)

/-- **(L2), second clause: a wait at constant power may be cut in two.**

* `D`: the durations of moves (implicit)
* `[Add D]`, `[Zero D]`, `[LE D]`: the durations
* `R`: the rule

The result is that proposition: `d`, `d'` are the two parts of the wait, `x` is the later value. -/
def AxiomCutWait [Add D] [Zero D] [LE D] (R : MoveRule D) : Prop :=
  ∀ (p : ℝ) (d d' : D) (x : ℝ), 0 ≤ d → 0 ≤ d' →
    valueSure R p (d + d') x = valueSure R p d (valueSure R p d' x)

/-- **(L2), third clause: chance before a wait**. A move with a random wait and a random landing
has the value of the chance move without a wait that draws which sure move follows.

* `D`: the durations of moves (implicit)
* `[Zero D]`, `[LE D]`: the durations
* `R`: the rule

The result is that proposition: `lam` is the law of the move. -/
def AxiomChanceBefore [Zero D] [LE D] (R : MoveRule D) : Prop :=
  ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam →
    R p lam = valueChance R p (Meas.map (fun m => valueSure R p m.1 m.2) lam)

/-- **(L2), fourth clause: chance after a wait**. A move with a sure wait and a random landing has
the value of the sure wait after which a chance move without a wait draws the landing.

* `D`: the durations of moves (implicit)
* `[Zero D]`, `[LE D]`: the durations
* `R`: the rule

The result is that proposition: `d` is the wait, `μ` the law of the landing. -/
def AxiomChanceAfter [Zero D] [LE D] (R : MoveRule D) : Prop :=
  ∀ (p : ℝ) (d : D) (μ : Meas ℝ ℝ), 0 ≤ d → Meas.IsProb μ →
    R p (afterWait d μ) = valueSure R p d (valueChance R p μ)

/-- **(L3), common shift**: adding `c` to the present power and to every later value adds `c`.

* `D`: the durations of waits (implicit)
* `[Zero D]`, `[LE D]`: the durations
* `R`: the rule

The result is that proposition: `p` is the present power, `lam` the law of the move. -/
def AxiomShift [Zero D] [LE D] (R : MoveRule D) : Prop :=
  ∀ (p c : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam →
    R (p + c) (Meas.map (fun m => (m.1, m.2 + c)) lam) = R p lam + c

/-- **(L4), increasing in the later value**: raising the later value on a branch that has a
positive probability raises the value.

* `D`: the durations of waits (implicit)
* `[Zero D]`, `[LE D]`: the durations
* `R`: the rule

The result is that proposition: `ν` is the rest of the law, `q` the probability of the branch, `d`
its wait, and `x < y` are the two later values. -/
def AxiomMonoLater [Zero D] [LE D] (R : MoveRule D) : Prop :=
  ∀ (p : ℝ) (ν : Meas ℝ (D × ℝ)) (q : ℝ) (d : D) (x y : ℝ), 0 < q → x < y →
    IsMoveLaw (ν + q • Meas.pure (d, x)) → IsMoveLaw (ν + q • Meas.pure (d, y)) →
    R p (ν + q • Meas.pure (d, x)) < R p (ν + q • Meas.pure (d, y))

/-- **(L4), increasing in the present power**: raising the present power raises the value of a
sure move that takes time.

* `D`: the durations of waits (implicit)
* `[Zero D]`, `[LT D]`: the durations
* `R`: the rule

The result is that proposition: `p < p'` are the two powers, `d` is the wait, `x` the later
value. -/
def AxiomMonoPower [Zero D] [LT D] (R : MoveRule D) : Prop :=
  ∀ (p p' : ℝ) (d : D) (x : ℝ), p < p' → 0 < d → valueSure R p d x < valueSure R p' d x

/-- **(L5), steady state**: power `p` for a while and then the long-term power `p` have the
long-term power `p`. This fixes the unit and the zero of long-term power by those of power.

* `D`: the durations of moves (implicit)
* `[Zero D]`, `[LE D]`: the durations
* `R`: the rule

The result is that proposition: `d` is the wait. -/
def AxiomSteady [Zero D] [LE D] (R : MoveRule D) : Prop :=
  ∀ (p : ℝ) (d : D), 0 ≤ d → valueSure R p d p = p

/-- **(L6), no compensation**: for some positive wait `d` and some later value `x`, the value of the
sure move stays below a bound, however large the present power is. In words: no amount of power
for the time `d` makes up for a later value.

* `D`: the durations of waits (implicit)
* `[Zero D]`, `[LT D]`: the durations
* `R`: the rule

The result is that proposition: `B` is the bound. -/
def AxiomNoComp [Zero D] [LT D] (R : MoveRule D) : Prop :=
  ∃ d : D, 0 < d ∧ ∃ x B : ℝ, ∀ p : ℝ, valueSure R p d x ≤ B

/-- **The axioms (L1) to (L6) on a rule for one move.**

* `D`: the durations of moves (implicit)
* `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule

The result is a proposition, the conjunction of the fields. -/
structure LowAxioms [AddCommMonoid D] [PartialOrder D] (R : MoveRule D) : Prop where
  /-- (L1): in a move that takes no time the present power plays no role -/
  noTime : AxiomNoTime R
  /-- (L2): a process at constant power may be cut into two moves anywhere -/
  cut : AxiomCut R
  /-- (L3): a common shift of all powers shifts the value -/
  shift : AxiomShift R
  /-- (L4): the value increases with a later value that has a positive probability -/
  monoLater : AxiomMonoLater R
  /-- (L4): the value of a move that takes time increases with the present power -/
  monoPower : AxiomMonoPower R
  /-- (L5): power `p` now and `p` later give `p` -/
  steady : AxiomSteady R
  /-- (L6): present power does not make up for a later value without a bound -/
  noComp : AxiomNoComp R

/-! ### The rules of the note -/

/-- **A discount**: a function of the wait that turns sums into products, is 1 at the wait 0 and
lies strictly between 0 and 1 at every positive wait. For real waits it is `γ^d` with `0 < γ < 1`
(`isDisc_real`).

* `D`: the durations (implicit)
* `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `a`: the function

The result is a proposition, the conjunction of the fields. -/
structure IsDisc [AddCommMonoid D] [PartialOrder D] (a : D → ℝ) : Prop where
  /-- no wait, no discount -/
  zero : a 0 = 1
  /-- the discount of two waits in a row is the product -/
  add : ∀ d d' : D, 0 ≤ d → 0 ≤ d' → a (d + d') = a d * a d'
  /-- the discount of a positive wait is positive -/
  pos : ∀ d : D, 0 < d → 0 < a d
  /-- the discount of a positive wait is below 1 -/
  lt_one : ∀ d : D, 0 < d → a d < 1

/-- **The powerlessness** `2^(−η x)` of a power `x`: for `η > 0` it is 1 at the power 0 and falls
when power rises.

* `η`: the exponent
* `x`: the power

The result is a positive real number. -/
noncomputable def lowOf (η x : ℝ) : ℝ := (2 : ℝ) ^ (-(η * x))

/-- **The powerlessness after one move**: the expectation of
`(1 − a(d)) 2^(−η p) + a(d) 2^(−η x)` over the wait `d` and the later value `x`.

* `D`: the durations (implicit)
* `η`: the exponent
* `a`: the discount of a wait
* `p`: the present power
* `lam`: the law of the move

The result is a real number, large when power is low. -/
noncomputable def lowMean (η : ℝ) (a : D → ℝ) (p : ℝ) (lam : Meas ℝ (D × ℝ)) : ℝ :=
  Meas.expect lam fun m => (1 - a m.1) * lowOf η p + a m.1 * lowOf η m.2

/-- **The rule of the note**: `L = −(1/η) log₂ E[(1 − a(D)) 2^(−η P) + a(D) 2^(−η L′)]`.

* `D`: the durations of moves (implicit)
* `η`: the exponent
* `a`: the discount of a wait

The result is the rule. -/
noncomputable def lowRule (η : ℝ) (a : D → ℝ) : MoveRule D := fun p lam =>
  levelL η (lowMean η a p lam)

end WholeLow

end SafeAgents

# Two rates: how fast the future fades for a person, and for the robot

*30 December 2026, revised on 2 January 2027. A proposal, written down after a question of the
user. **[Lean]** marks what is proved in Lean (Section 10 says where), **[by hand]** what is derived
here only, and **[computed]** the numbers of `tools/rates/two_rates.py`. The axioms are stated for
the test situations of this note, not yet for a general model. They are versions side by side; none
is chosen (rulings 46 and 119).*

## 1. The question

The metric of the main theorem has two rates. A person's power counts what lies ahead at the rate
`ω_H` (`γ_h = e^(−ω_H)`), and `V_L` counts later moments at the rate `ω_r` (`γ_r = e^(−ω_r)`). So a
later option counts twice: in the power of every moment before it, and at its own moment. This makes
two risks.

* *Everything is decided at the start.* The robot binds itself early, because a promise raises power
  at every moment until it is due. Later power pays for it.
* *Nothing may be used.* The robot holds a resource back, because what lies ahead counts as power
  and what has been used does not. Present power pays for it.

What there is so far:

* No axiom ties the two rates. The main theorem leaves `ω_H ≥ 0` and `ω_r > 0` free.
* The note on dynamic consistency (`literature/dynamic-consistency/`) finds on small trees that the
  pull towards binding stays bounded if `γ_h^ζ < γ_r`. `power-axiomatics.md` has the user's argument
  of 3 December for the same inequality, "to be made precise". Section 3 does this.
* `bindingGainsNothing` (`Trial/Power/PolicyModelBinding.lean`): if power is computed under a policy
  model that reads no metric, binding gains nothing, whatever the rates are. Under the robot's real
  policy it can gain (`not_bindingGainsNothingActual`).

## 2. The test situation

In a *mere wait* nobody has a choice for `K` stays of the length `d`. Per stay let

* `a = e^(−ζ ω_H d)`, the factor by which what lies ahead counts less in `V_h`;
* `g = e^(−ω_r d)`, the factor by which later moments count less in `V_L`.

So `V = 1 + a V′` and `V_L = κ (1 − g) 2^(−ηP) + g V_L′`. For one person of weight 1 the loss of a
moment is `2^(−ηP) = c(V) = V^(−θ)` with `θ = η/ζ`. For several persons it is a smooth function of
all counts that falls in each of them, and Theorems A and B stay the same.

Something that adds `x` to the count after `K` stays adds `a^(K−t) x` to the count of the moment
`t`, and this moment has the weight `g^t`. So `g^t a^(K−t)` is the *say* of the moment `t`. If
`a > g`, the first moment has the greatest say, if `a < g` the last one. If `a = g`, all have the
same say.

## 3. Axiom A: not every promise pays

A *promise* is a pair of behaviours `x`, `y` of the robot in a model, such that people have more
power at the start of the model under `y`. The robot can bind itself to `y` before a mere wait of
`K` stays. The promise *pays* if `V_L` at the start of the wait is smaller under `y`.

**Axiom A.** Some promise never pays, however long the wait before it is.

**Theorem A [by hand].** Axiom A holds exactly if `ζ ω_H > ω_r`, that is `γ_h^ζ < γ_r`. Otherwise
every promise pays if it is made early enough, also one that costs all power from then on.

*Why.* Let `V_j` be the count `j` stays before the end of the wait, so `V_j = 1 + a V_(j−1)`. The
wait adds `S(K) = κ (1 − g) Σ_(j=1..K) g^(−j) (c(V_j^x) − c(V_j^y))` to the case for `y`, and
against it stands the later loss, which is at most `κ`. The counts differ by `a^j Δ` with
`Δ = V_0^y − V_0^x`, and all of them lie between 1 and some `M`. So each bracket lies between
`θ M^(−θ−1) a^j Δ` and `θ a^j Δ`. If `a < g`, then `S(K) ≤ κ θ Δ (1 − g) a/(g − a)`, and there are
promises with a small `Δ` and a greater later loss. If `a ≥ g`, then `S(K)` has no bound.

* If `a = g`, `S(K)` grows in proportion to the wait. Call this weaker demand **A′**: it holds
  exactly if `ζ ω_H ≥ ω_r`. If `a > g`, `S(K)` grows exponentially.
* With short stays and `ρ = ζ ω_H − ω_r > 0`, a promise counts at most as much as having the thing
  for the time `1/ρ`.
* **[computed]** One option more, `η = ζ`, stays of length 1, `ω_r = 0.3`. The later loss that is
  accepted, where 1 is all power for ever:

  | `ζ ω_H` | `K = 10` | 40 | 160 | 640 |
  |---|---|---|---|---|
  | 0.4 | 0.24 | 0.33 | 0.34 | 0.34 |
  | 0.3 | 0.28 | 0.80 | 2.9 | 11 |
  | 0.2 | 0.32 | 5.0 | 8·10⁵ | 6·10²⁶ |

* *Random stays.* Then `a = (E e^(−ω_H D))^ζ` and `g = E e^(−ω_r D)`. Axiom A holds for stays of all
  laws exactly if `ζ ω_H > ω_r` and `ζ ≥ 1` **[by hand]**. For `ζ ≥ 1` this is Jensen's inequality.
  For `ζ < 1` take a stay that is very short with the probability `p` and else very long: `a` is
  near `p^ζ`, and `g` near `p < p^ζ`. So Axiom A is also a reason for `ζ ≥ 1`.
* *One hazard.* If both rates only express the chance per unit of time that everything ends, then
  `ω_H = ω_r`, and Axiom A says `ζ > 1`.
* *Choices during the wait.* Let a person have `m` choices in each stay, and let the promise hold
  whatever they choose. If goals are courses of events, `m a` takes the place of `a`, so for
  `m a < 1` Axiom A asks `ζ ω_H > ω_r + ln(m)/d`. If goals are states, as in the EMPO paper, `a`
  stays. For `m a > 1` the bound exists exactly if `(m a)^θ g > 1` **[by hand; computed]**.

## 4. Axiom B: no waiting without end

An *asset* can be released once. After `K` stays it adds `ε R^K` to the count of the state in which
it is released, and then it is gone. So it grows by the factor `R` per stay. If `a R < 1`, waiting
lowers the person's power: at every moment before the release they would have more power if it were
released at that moment.

**Axiom B.** For each `R` with `a R < 1` there is a `K₀` such that for no `ε ≤ 1` a release after
more than `K₀` stays is better for `V_L` than the release at once.

**Theorem B [by hand].** Axiom B holds exactly if `ζ ω_H ≤ ω_r`, that is `γ_h^ζ ≥ γ_r`.

*Why.* For small `ε`, a release after `K` stays is worth `R^K w(K)` times a release at once, with
`w(K) = Σ_(t=0..K) g^t a^(K−t)`. If `g ≤ a`, then `g R ≤ a R < 1`, and `R^K w(K)` tends to 0. If
`g > a`, take `R = 1/g`. Then `a R < 1`, but `R^K w(K) = Σ_(j=0..K) (a/g)^j > 1` for all `K ≥ 1`.

* The assets that are held back without end grow at a rate `r` with `ω_r ≤ r < ζ ω_H`.
* If `r` is below both rates, the best release for a small `ε` and short stays is after the time
  `ln((ζ ω_H − r)/(ω_r − r)) / (ζ ω_H − ω_r)`.
* **[computed]** `ζ ω_H = 0.2`, `ω_r = 0.1`. For `r = 0.15` the best release is after 38, 52, 67,
  82, 98 stays if `ε` is `10⁻¹, …, 10⁻⁵`. For `r = 0.05` it is after 10 stays for all of them.

**What B assumes about how an asset turns into power.** `R` is the growth of the *options* that the
asset opens, not of its amount. So Axiom B does not depend on how an amount turns into options. Nor
does it depend on the form of the robot's loss `c`: for a small `ε` only the slope of `c` counts,
and it is the same at all moments of the wait. B does depend on two other assumptions: the asset is
small beside the person's other options, and their number stays the same during the wait. **[by
hand; numbers: `tools/rates/asset_variants.py`]**

| What is changed | Axiom B then holds |
|---|---|
| The options grow like the power `α` of the amount. | exactly if `ζ ω_H ≤ ω_r`, as before; an amount that grows at the rate `r_x` counts with `r = α r_x` |
| The resource opens independent bits in proportion to its amount. | below about one bit: as before; with many bits: never (last part of this section) |
| The asset stays open after its release, or its options level off. | exactly if `ζ ω_H ≤ ω_r`, as before |
| B is asked only for assets whose options grow at most at the rate `r̄`. | exactly if `r̄ < ω_r` or `ζ ω_H ≤ ω_r` |
| The count of the other options grows at the rate `β` by itself. | exactly if `ζ ω_H ≤ ω_r + (1 + η/ζ) β` |
| The asset is large and is gone after one use. | never |
| It is the person's only source of power and is used in portions. | always |

* *Other options that grow.* The slope of `c` then falls at the rate `(1 + η/ζ) β`, so
  `ω_r + (1 + η/ζ) β` takes the place of `ω_r` in the proof. This is the growth term of Ramsey's
  formula for discounting. If the person's other power grows by `b` bits per unit of time, then
  `β = ζ b ln 2`, and B asks `γ_h^ζ ≥ γ_r · 2^(−(ζ+η) b)`.
* *Large assets.* An asset that opens `N` times as many options as the person has otherwise is best
  released after about `θ ln N / (ω_r + θ (ζ ω_H − r))`, if `N` is large. This grows with `N` for
  all rates. For `r = 0` it is `η ln 2 / (ω_r + η ω_H)` per bit: 46 years for `η = 2` and
  `1/ω_r = 1/ω_H = 100` years.
* *The only source.* A stock that grows at a rate `r < ζ ω_H` is opened after the time
  `ln(1 + (ω_r + η ω_H)/(ζ ω_H − r)) / (ω_r + η ω_H)`, however large it is. Section 6 treats
  `r = 0`.
* **[computed]** `η = ζ`, `ζ ω_H = 0.2`, `ω_r = 0.1`, `r = 0.15`, and `ε = 10⁻¹, 10⁻³, 10⁻⁵, 10⁻⁷`.
  The best release is after 38, 67, 98, 129 stays for `β = 0`, after 31, 60, 95, 130 for `β = 0.02`,
  and after 27, 38, 39, 39 for `β = 0.03`. The limit is `β = 0.025`.

**A resource that opens independent bits.** Suppose that each unit of the resource lets people set
one more independent bit of the state, until further bits are no longer independent. (The user finds
this more realistic than a power law, 30 December.) Bits that may be used in a stay can be combined
with everything else, so `b` of them multiply the count: `V_t = 1 + a 2^b V_(t+1)`. Below about one
bit this is the small asset from above, and `r` is the growth rate of the resource. Many bits behave
differently **[by hand; numbers: `tools/rates/bits.py`]**:

* *A delay costs a fixed number of bits*, `ζ ω_H / ln 2` per unit of time, however many there are.
  For `ζ = 2` and `ω_H` = 1 % a year, 1000 bits in 100 years count as 997 bits today.
  [Lean, the factor: `delay_cost_bits` in `TwoRates.lean`: `e^(−ζ ω_H d) · 2^b = 1` iff
  `b = ζ ω_H d / ln 2`.]
* *The wait grows in proportion to the number of bits, for all rates.* Suppose people use what they
  may use, and everything becomes free on one date. Then the best date is after the time
  `(θ b ln 2 + ln(1 + ω_r/(η ω_H))) / (ω_r + η ω_H)`. For `η = ζ = 2` and two rates of 1 % a year
  these are 245, 2324 and 23118 years for 10, 100 and 1000 bits. So no rates meet Axiom B.
* *Use in portions.* An earlier version said that portions never help; that was wrong. The
  checked statement is local, and the global one-date claim remains open.
  * *The local endpoint theorem.* **Question:** can splitting the bits of two neighbouring stays
    beat both endpoint splits? **Answer and formula:** for `0 ≤ θ ≤ 1`, no. Write
    `L(x,y) = (1 + a*x*(1 + a*y*V))^(-θ) + g*(1 + a*y*V)^(-θ)`. For positive `a,V`,
    nonnegative `g`, `c ≥ 1` and `x ∈ [1,c]`,
    `min(L(1,c),L(c,1)) ≤ L(x,c/x)`.
    The same concavity argument covers the module's abstract normalized finite prefixes. At
    `θ = 1`, `a = g = 1`, `c = 2` and `V = 1/2`, the checked values are `L(1,2) = 5/6`,
    `L(3/2,4/3) = 31/35` and `L(2,1) = 11/12`. This is not the still-open global
    infinite-horizon one-date reduction for actual plans. *Names:*
    `min_twoStayLoss_endpoints_le`, `min_twoStayLoss_endpoints_le_of_eta_le_zeta`,
    `concaveOn_normalizedLossFrom`, `min_normalizedLossFrom_le`, `endpoint_attained_example`.
  * *The endpoint claim fails at `θ = 2`.* At `θ = 2`, `a = 1/4`, `g = 1/3`, `c = 16` and `V = 1`,
    the interior split `x = y = 4` beats both endpoints. Including the common tail `(1/3)^2`,
    the interior value is `11/36`, while the `(x,y) = (16,1)` and `(1,16)` values are
    `317/900` and `652/2025`. In the report's parameters this example has `η = 2ζ`; it does
    not prove an asymptotic portions theorem for every `η > ζ`. A rerun of
    `tools/rates/bits_portions.py` also reproduced its numerical growth example: for `a = 0.8`,
    `g = 0.9`, `θ = 2` and 32 bits, half were used by stay 49 and the best single date was 79.
    These script values are numerical evidence, not Lean theorems. *Name:*
    `portions_counterexample_theta_two`.
  * *For all `η` and `ζ` the bits are used at most at a constant rate* **[Lean:
    `usedBits_le_of_best_rates`, `leastLoss_holds_back`; `IndependentBitsWait.lean`]**. In every plan
    that is not worse than the best single date, at most `(ζ ω_H + ω_r ζ/η) t/ln 2 + c` bits are
    used before the time `t`, where `c` does not depend on the number of bits. So even with use in
    portions the mean wait grows in proportion to the number of bits, and no rates meet Axiom B.
    *Why.* Let `Λ` be minus the logarithm of the loss. Each term of the loss is at most the loss,
    so `ln V_t ≥ (Λ − ω_r d t)/θ` at each stay `t`. Since `2^(b_t) = (V_t − 1)/(a V_(t+1))`, the
    bits used from stay `t` on are, times `ln 2`, at least `ln V_t + ζ ω_H d (T − t)` minus a constant,
    where `T = Λ/(ω_r d)`. And `Λ` is at least `b ln 2` divided by `1/θ + ζ ω_H/ω_r`, minus a
    constant, since the best single date has a loss that small.
* *Levelling off* (numbers only for `η = ζ`). If the bits level off with the amount that is used at
  a time, the use at the end is spread out, after a ban that still grows with the total. If they
  level off in all, at `b̄` bits, the wait is the one for `b̄` bits.
* *Growth.* If the resource grows at the rate `r_x`, waiting raises even the power now as soon as
  the resource has more than `ζ ω_H/(r_x ln 2)` bits (1.4 bits if both rates are 2 % a year), until
  the bits level off.
* *What the rates still decide* is `ρ = η ω_H/ω_r`. At the start the least-loss plan holds back the share
  `ρ/(1 + ρ)` of the bits. And a promise that is made early enough pays at the price of all later
  power as soon as it has about `ρ` times as many bits as the other options. So "at most the share
  `β` is held back" and "no promise of up to `q` times the other power is worth all later power"
  hold together for `q ≤ η ω_H/ω_r ≤ β/(1 − β)`.
* *These are plans.* How long a robot waits that decides in each stay anew is another question, with
  another answer: a bounded time if `β < η`, and often an exponential one otherwise (Section 8).
* *But the rest is power on paper:* it is the promise of a release in the far future. So a wait in
  years has to be limited by the rule, not by the rates, for example by a limit on the loss of what
  people can do within a fixed time, such as the next year.
* *Other measures.* If bits faded instead of options, or if the robot's loss were linear in `P`, the
  wait would grow only like `ln b` (495 and 585 years for 1000 bits). With both changes it would not
  depend on `b`, and Axiom B would hold exactly if `ω_H ≤ ω_r`, for resources of all sizes.

## 5. Exactly one of the two holds, if nothing else changes

Axiom A asks `ζ ω_H > ω_r` and Axiom B `ζ ω_H ≤ ω_r`. So in the test situation every choice of the
rates has exactly one of the two faults. With two of the changes of Section 4 both axioms can hold
together **[by hand]**:

* *Other options that grow at the rate `β > 0`:* both hold if `ω_r < ζ ω_H ≤ ω_r + (1 + η/ζ) β`.
  Axiom A asks no more than before, because more other options only make an early promise count for
  less.
* *B only for assets whose options grow at most at the rate `r̄`:* both hold exactly if
  `r̄ < ω_r < ζ ω_H`, that is `γ_h^ζ < γ_r < e^(−r̄)`. So B then limits how far the robot may look
  ahead: if options grow by at most 2 % a year, `1/ω_r` must be less than 50 years. For a resource
  of many independent bits this is out of reach: `b` bits that grow at the rate `r_x` open options
  that grow at the rate `r_x b ln 2`.

In the test situation itself:

* A′ and B hold together exactly if **`ζ ω_H = ω_r`, that is `γ_r = γ_h^ζ`**. Then all moments have
  the same say.
* This choice also makes the greater one of the two excesses least, for a wait of any length: for
  `K ≥ 1` the greater one of `Σ_(j=0..K) (a/g)^j` and `Σ_(j=0..K) (g/a)^j` is at least `K + 1`, with
  equality only for `a = g`. The first says how much more a thing counts at the start than through
  its own moment alone, the second how much more it counts in `V_L` than in the person's power now.
* One fault can be exchanged for the other. With `ρ = ζ ω_H − ω_r > 0` a promise counts for the time
  `1/ρ` at most, and the growth rates that break B fill an interval of the length `ρ`.

## 6. Axiom C: at most `β` bits are held back

Now take a *stock*: `R` options that are gone when they are used. A plan uses `n(t) ≥ 0` of them per
unit of time, with `∫ n ≤ R`. So `V(t) = ∫_t^∞ e^(−ζω_H(s−t)) n(s) ds`, and the loss is
`∫ e^(−ω_r t) V(t)^(−θ) dt`. (The stock is large, so the 1 in the count is left out.)

**Theorem C [Lean: `theoremC_continuous`, `theoremC_bits`; `TheoremCStock.lean`].** In the
least-loss plan nothing is used before the time

    T₀ = ln(1 + η/ζ + ω_r/(ζω_H)) / (ω_r + ηω_H).

From then on the part `ζω_r/(ζ+η)` of what is left is used per unit of time, and people have

    (1/ζ) log₂(1 + (ζ+η) ω_H/ω_r)

bits less power than if they could use everything that is left at once. (The plan is compared with
all plans that use at most `R`, always leave people some options and have a finite loss.)

*Why.* Let `A = ζω_H`, and let `M(t) = ∫_0^t e^(−A(t−s)) e^(−ω_r s) θ V(s)^(−θ−1) ds` be what one
more option at the time `t` is worth. The problem is convex, so a plan has least loss if `M ≤ λ` for some
`λ`, with equality where something is used. `M′ = −A M + e^(−ω_r t) θ V^(−θ−1)`. So where `M = λ`,
`V` falls at the rate `b = ω_r/(1+θ)`, `n = (A + b) V`, and `(A + b) V/b` is left. Before `T₀`
nothing is used, `V` grows at the rate `A`, and `M` rises until it reaches `λ` at `T₀`.

**The least-loss plan is a comparison object of the metric, not a rule for the robot.** `V_L` is a candidate power metric. To test what the metric itself rewards, one looks at the plan of a fixed stock that makes the metric’s loss `∫ e^(−ω_r t) V(t)^(−θ) dt` as small as possible. This is a counterfactual variational benchmark (like a maximal element of a preference relation), not a policy that any rule prescribes; the robot’s rules decide step by step (`notes/proposed-rule.md`, Section 9 below). The same distinction holds for the rounds version below.

**Axiom C(β).** After the start at most `β` bits are held back. It holds exactly if
`ω_H/ω_r ≤ (2^(ζβ) − 1)/(ζ + η)`.

**In rounds [Lean: `theoremC_rounds`, `roundFirstBanCrossing_eq_floor`].** Let `a = γ_h^ζ`,
`b = γ_r γ_h^η` and `k = γ_r^(ζ/(ζ+η))`. For each number `K` of rounds exactly one plan has the
least loss. It uses nothing in the first

    min(⌊ln((1 − ab)/(1 − a)) / ln(1/b)⌋, K − 1)

stays, and something in each stay after them. From the stay after the first use on, the counts fall
by the factor `k` per stay, and for many rounds `V` tends to the share `(1 − k)/(1 − ak)` of what is
left **[Lean: `roundShare_tendsto`]**. So, with at least two rounds, nothing is used at the first
date exactly if `a + ab ≥ 1`, that is `γ_h^ζ + γ_r γ_h^(ζ+η) ≥ 1`. If the stays become short, the
waiting time tends to `T₀` **[Lean: `tendsto_mul_floor_holdBack`]**.

## 7. A narrow range

Axioms A and C(β) together say

    1/ζ < ω_H/ω_r ≤ (2^(ζβ) − 1)/(ζ+η),   or   γ_h^ζ < γ_r ≤ γ_h^((ζ+η)/(2^(ζβ) − 1)).

This is possible exactly if `β > (1/ζ) log₂(2 + η/ζ)`. For `ζ = η = 2`:

| `ω_H/ω_r` | Axiom A | bits held back | |
|---|---|---|---|
| 1/2 | just fails | 0.79 | A′ and B hold |
| 3/4 | holds | 1 | |
| 1 | holds | 1.16 | one rate for all |
| 2 | holds | 1.58 | |
| 10 | holds | 2.68 | |

So "not every promise pays" and "at most one bit is held back" leave `1/2 < ω_H/ω_r ≤ 3/4`, that is
`γ_h² < γ_r ≤ γ_h^(4/3)`.

*A margin in A is cheap in C.* Let a promise count for the time `τ` at most, so `ζω_H = ω_r + 1/τ`.
Then `(1/ζ) log₂(1 + (1 + η/ζ)(1 + 1/(ω_r τ)))` bits are held back. Each doubling of the robot's
horizon `1/ω_r` costs less than `1/ζ` bits.

## 8. What no choice of the rates does

*Question.* Which incentives survive every choice of the two rates `ω_H` and `ω_r`? When the
robot decides again in each stay under the soft rule, how long does it hold a resource that opens
`b` independent bits?

*Answer.* The least-loss stock plan and the repeated soft rule are different calculations. For
positive `ζ`, `η`, `ω_H`, `ω_r` and stock `R > 0`, the continuous stock plan has

    T₀ = ln(1 + η/ζ + ω_r/(ζω_H))/(ω_r + ηω_H) > 0,
    Δbits = (1/ζ) log₂(1 + (ζ+η)ω_H/ω_r) > 0.

At every `t ≥ T₀`, `Δbits` is the free-use-minus-plan difference in bits. The plan is least loss
among plans using at most `R`, with positive value at every `t > 0` and integrable loss; no
continuous uniqueness assertion is made **[Lean]**. These formulas do not describe the repeated
soft rule below.

For that rule's exact finite-horizon recurrence, with positive `β`, `η`, `ζ`, `ω_H`, `ω_r`, `d`
and `s = β/η`:

* If `β < η`, one explicit bound holds for every nonnegative real `b` and every finite horizon,
  independently of both, and also for the supremum over horizons **[Lean]**.
* If `β > η` and `A(g,s) = g^s(s−1)^(s−1)/s^s < 1−g`, strict scalar contraction has an explicit
  uniform factor. No bound is uniform over natural bit counts and finite horizons; linear wait
  tails follow in the iterated limit below **[Lean]**.
* At each fixed finite horizon, no lower bound `c 2^(kb)` with `c,k > 0` holds eventually as
  natural `b → ∞` **[Lean]**.

Thus the quoted scale `2^(βb/(ζ(1+β)))` needs a horizon growing with `b`, a long-horizon limit,
or a suitable supremum. Matching lower and upper bounds at that scale remain **open**. The
fixed-horizon obstruction does not refute such a long-horizon theorem and says nothing about an
upper bound. **Which limit ends the waiting is the question of Section 8.5**: none on long-term
power, but one on what people can do soon. What follows from a lower bound on the log-odds of a
release is in `notes/soft-wait-limits.md`.

### 8.1 The repeated soft rule: exact model and formulas

Put

    a = exp(−ζω_H d),    g = exp(−ω_r d),    θ = η/ζ,    s = β/η,    X = 2^b.

A backward state is `(W_n, M_n, V_n, L_n, D_n)`, initially
`(1, 1, 1, 1, 0)`. At state `n`, define

    v^r_n = 1 + aXW_n,       v^h_n = 1 + aV_n,
    ℓ^r_n = (v^r_n)^(−θ) + gM_n,
    ℓ^h_n = (v^h_n)^(−θ) + gL_n,       R_n = ℓ^h_n/ℓ^r_n.

The release probability `p_n` and holding probability `h_n` are

    p_n = R_n^s/(1 + R_n^s),    h_n = 1/(1 + R_n^s),    p_n + h_n = 1.

The next backward state is

    W_(n+1) = 1 + aW_n,
    M_(n+1) = W_(n+1)^(−θ) + gM_n,
    V_(n+1) = p_n^ζ v^r_n + h_n^ζ v^h_n,
    L_(n+1) = p_n ℓ^r_n + h_n ℓ^h_n,
    D_(n+1) = h_n(1 + D_n).

`D_n` is the mean-wait functional after `n` prepended stays in this finite-horizon backward
induction. These are the real-arithmetic equations computed by the soft-wait script, without its
floating-point cutoffs. They are not, by themselves, a path-space expectation theorem for an
infinite play or for the full path-dependent stock metric **[Lean scope]**.

### 8.2 Bounded wait when `β < η`

*Answer and formula.* Assume valid recurrence parameters, `0 < s < 1` and `X ≥ 1`. Define

    φ_s(R) = (R + R^s)/(1 + R^s),
    κ = g/(2(2+g)),    r_* = κ^(1/(1−s)),    q = 1/(1 + r_*^s).

Then `0 < r_* ≤ 1`, `0 < q < 1`, and for every finite horizon `n`,

    D_n ≤ q/(1−q) = 1/r_*^s.

The right-hand side contains only `g` and `s`. In rate notation, positive `β`, `η`, `ζ`, `ω_H`,
`ω_r` and `d` with `β < η` therefore give one bound for all nonnegative real `b` and all natural
`n`. The same explicit bound applies to the supremum of the finite-horizon waits; no convergence
of those waits is assumed **[Lean]**.

### 8.3 Long stays when `β > η`: criterion, witness and wait tails

*Exact criterion.* For `g > 0` and `s > 1`, put

    δ(g,s) = 1 − g − A(g,s),    H(X) = 1 − g + X^s − gX^(s−1).

Then

    (∀ X > 0, g φ_s(X) < X)    iff    δ(g,s) > 0.

If moreover `g < 1` and `δ(g,s) > 0`, the explicit factor

    ρ(g,s) = max{g, 1 − δ(g,s)/2}

satisfies `0 < ρ < 1` and `g φ_s(X) ≤ ρX` for every `X > 0` **[Lean]**. The minimum of `H` is
attained at `c(g,s) = g(s−1)/s`, where `H(c(g,s)) = δ(g,s)`. In the small case `g = 1/2`, `s = 2`,

    A = 1/16,    δ = 7/16,    ρ = 25/32,    c = 1/4.

*Wait consequence.* Under the standing valid-parameter hypotheses, `s > 1` and `A(g,s) < 1−g`,

    for every B : ℝ there are b n : ℕ such that B < D_n(b)    **[Lean]**.

Here `D_n(b)` uses the natural-power specialization `X = 2^b`. The rate-and-stay form substitutes
`g = exp(−ω_rd)` and `s = β/η`, with `η < β` and the same inequality **[Lean]**.

*The order of limits matters.* For each fixed `n`, the actual waits converge as natural `b → ∞`
to a finite scalar sequence `D*_n` **[Lean]**. Under the long-stay hypothesis there is a tail `L`,
independent of `j` and `b`, such that

    j/2 ≤ D*_(L+j)    for every j,

and for every `j > 0` there is a natural `b` such that `j/4 < D_(L+j)(b)`. The order is **tail
first, then `j`, then `b`**, with `b` allowed to depend on `j` **[Lean]**. This linear lower bound
in the iterated limit “bits first, then horizon” is not exponential in `b`, chooses `b` after `j`
rather than giving one bit threshold for all `j`, and does not assert a limit as `n → ∞` for fixed
`b`.

*Fixed-horizon obstruction.* For every fixed `n` and every `c,k > 0`,

    not eventually in b:    c 2^(kb) ≤ D_n(b)    **[Lean]**.

Indeed `D_n(b)` converges to the finite `D*_n`, while `c2^(kb)` tends to infinity. Any eventual
exponential lower-bound theorem in `b` must therefore specify its horizon growth or limit order.

### 8.4 Other cautions, with their evidence separated

* *Binding during a wait is conditional.* The formal results separate non-payment when `a < g`
  and the later loss is large enough from eventual payment when `g ≤ a < 1`; they do not justify
  one unqualified binding slogan **[Lean scope]**.
* *The initial-ban interpretation is separate.* Positivity of `T₀` and `Δbits` is checked.
  Continual re-planning never opening the stock and the one-stay deferral argument remain hand
  interpretations, not consequences of the stock-plan theorem **[by hand]**. Chronology and
  bibliography are in the separate log.
* *Options that are hardly ever used.* An option used with probability `p` counts in full before,
  while its later loss counts with weight `p`; the loss conditional on use can be `1/p` times as
  great **[by hand]**. No dedicated Lean theorem for this summary was found.
* *Limits within limits do not replace Axiom A.* A promise that pays raises `L`, so it need not
  touch a limit on the loss of `L` **[by hand]**. The concrete account/metric integration of the rule variants
  remains open; the rule-level table is in `notes/soft-wait-limits.md`.
* *A fixed policy model does not by itself answer the question.* Its checked binding theorem gives
  an aggregate inequality under explicit hypotheses **[Lean]**. The always-release stock reading
  that withheld power remains “on paper” is **[by hand]**, not a consequence stated by that theorem.

*Boundary `s = 1`.* At `s = 1`, pointwise strict scalar contraction is exactly `2g ≤ 1`, while a
uniform factor `ρ < 1` exists exactly when `2g < 1` (`strict_contraction_one_iff`,
`uniform_contraction_one_iff`), with `g = 1/2` as the sharp equality witness; the rate criterion is
`log 2 < ωr*d`. Under `2g < 1`, mean waits are unbounded over jointly chosen bits and horizons
(`exists_meanWait_gt_of_boundary_of_two_g_lt`, `exists_meanWait_rate_gt_of_boundary_of_log_lt`);
the equality case is not decided. See `notes/soft-wait-boundary.md`.

*Still open.* Matching exponential lower and upper bounds in a specified long-horizon regime,
path-space convergence, the boundary equality case `log 2 = ωr*d`, general short-stay bistability,
and concrete integration of the rule variants with the intended carried-account increments,
`OpenHier.hoursScore`/`hours_promise`, and present-power and fixed-time metrics. The rule-level
existence/uniqueness/promise/failure table is now in `notes/soft-wait-limits.md`; it is not that
concrete integration. Least-loss plan results must not be relabelled as theorems about the
repeated robot rule.

### 8.5 Which limit ends the waiting?

*Question.* If `β > η` and the stays are long, the soft rule holds back `b` independent bits for a
time that grows without bound in `b`. Which limit makes this time independent of `b`?

*Answer* **[by hand; computed for about 25 sets of numbers with up to 300 bits]**. What counts is
the number that is limited, more than the strength of the limit. A limit on the long-term level `L`
does not help at all: waiting raises `L`, and this is why the robot waits. A limit on what people
can do *soon* ends the waiting with any strength, and so does any account that remembers what the
waiting has already cost.

Write the log-odds of a release as `s ln R + c`, where `c` is what the limit adds, and let
`v^r, v^h, R, a, g, s, X` be as in Section 8.1.

| limit on | `c` | is the mean wait bounded for all `b`? |
|---|---|---|
| nothing | 0 | no; it grows about like `2^(β b/(ζ (1 + β)))` |
| the loss of the long-term level `L` | `(b_L/η) log₂ max(1, R)` | no, whatever `b_L` |
| the loss of what people can do within the present stay | `(b_P/ζ) log₂ ((1 + aX)/(1 + a))` | yes, for every `b_P > 0` |
| the loss of present power `P`, in bits | `(b_P/ζ) log₂ (v^r/v^h)` | no if `b_P < (β/η − 1) ln 2`; only the exponent falls, to `β/(ζ (1 + β + b_P/ln 2))`. Yes if `b_P > (β/η − 1) ln 2 · max(1, ω_r/ω_H)`. In between it grows at most linearly |
| a soft account of the present power that the waiting has cost so far | `κ` times the sum of these losses | yes, for every `κ > 0` |
| a hard account of `A` bits of it | no waiting when it is empty | yes: for `ζ ≥ 1` and many bits about `A ln 2/ω_H` of time at most, whatever `β`, `η` and `b` |

*Why.* (i) *Level.* Where waiting pays, `R < 1`, and the limit adds nothing. (ii) *Present stay.* By
waiting people lose all `b` bits for this stay, so `c` grows like `b_P b/ζ`. As long as the robot
releases with at least the chance 1/2 later on, `R` is at least about `g/2`. So for many bits the
chance now is at least 1/2, too, and this goes on backwards over all stays. (iii) *Present power.*
Let a release have the small chance `p` in each stay. Then `R` is about `g p/(1 − g)` and `v^h/v^r`
about `a p^ζ/(1 − a)`, so `p = C · p^(s − b_P/ln 2)`. If the exponent is above 1, `p` can fall to 0;
if it is below 1, it cannot. The factor `max(1, ω_r/ω_H)` is there because, with each stay more
that is still to come, `R` can fall by the factor `g`, while `v^h/v^r` falls only by the factor
`a`. With `q = ln(1/p)`, `α = ln(1/R)` and `υ = ln(v^r/v^h)` the quantity
`(β/η − 1) α − b_P υ/(ζ ln 2)` falls with each stay as long as it is positive, and once it is
negative it stays so; then `q` is bounded. (iv) *Accounts.*
For `ζ ≥ 1` and many bits each stay of waiting costs at least about `(1/ζ) log₂(1/a) = ω_H d/ln 2`
bits. So a hard account is empty after `A ln 2/(ω_H d)` stays. A soft one adds more with each stay,
and from a stay on that does not depend on `b` a release has at least the chance 1/2.

*Consequence.* Hoarding passes each limit on long-term power, however strong it is. A rule that is
meant to exclude it needs a limit, or an account, for the power that people have *now*.

*To be proved* (file `Trial/Power/Axioms/RoughSoftWaitWhichLimit.lean`): each row with the `c` that
stands in it, on the recurrence of Section 8.1 and for all values of the parameters. The theorems of
`RoughSoftWaitLimits.lean` are the frame for this: they say what follows once the log-odds have a
lower bound. There `c` is any function, so they do not yet say which limit gives such a bound.

*Long horizons.* For `β < 1` the two-sided bound
`c 2^(β b/(ζ (1 + β))) ≤ D_n ≤ C 2^(β b/(ζ (1 + β)))` for all large `n` should follow from `limsup`
and `liminf` of `R_n` alone: with `r = liminf R_n`, `r̄ = limsup R_n` and `x = X^(−θ)` the
recurrence gives `r̄ ≤ C x r^(−β)` and `r ≥ c x r̄^(−β)`, so `r̄^(1 − β²) ≤ C' x^(1 − β)`. For
`β > 1` the chances `p_n` do not settle: in computations they go round in cycles as the horizon
grows (`β = 8`, `η = ζ = 2`, `a = g = 0.1`, 20 bits: `R_n` between 0.02 and 2), while the mean wait
keeps its order of size. So `R_n` does not converge in general, and the theorem for `β ≥ 1` has to
be about the mean wait.

### 8.6 Lean declarations and their exact scopes (names last)

* *Stock plan.* `Trial/Power/Axioms/TwoRates.lean`: `theoremC_T0_pos`, `bits_held_pos`.
  `Trial/Power/Axioms/TheoremCStock.lean`: `ban_rates`, `theoremC_continuous`, `theoremC_bits`;
  the comparison class and `t ≥ T₀` scope are as stated above.
* *Recurrence and bounded case.* `Trial/Power/Axioms/RoughSoftWaitRecurrence.lean`:
  `meanWait_le_inv_softFixedLower_rpow`, `meanWait_rate_independentBits_bounded`,
  `meanWaitSup_independentBits_bounded`. The model definitions and supporting ratio lemmas are
  inventoried in the audit.
* *Iterated limit and explicit contraction.* `Trial/Power/Axioms/RoughSoftWaitObstruction.lean`:
  `tendsto_state_E`, `exists_meanWait_gt_of_uniform_long`.
  `Trial/Power/Axioms/RoughSoftWaitContraction.lean`:
  `strict_contraction_iff_longStayMargin_pos`, `longStayMargin_le_expression`,
  `expression_critical_eq_longStayMargin`, `g_phi_le_longStayRho_mul`,
  `exists_meanWait_gt_of_longStay`, `exists_meanWait_rate_gt_of_longStay`,
  `exists_limitE_linear_tail_of_longStayMargin_pos`, `exists_meanWait_gt_quarter_of_longStay`,
  `not_eventually_exponential_lower_bound_fixed_horizon`, `longStayRho_half_two`.
* *Boundary `β = η`.* `Trial/Power/Axioms/RoughSoftWaitBoundary.lean`: `phi_one_eq`,
  `strict_contraction_one_iff`, `uniform_contraction_one_iff`, `strict_contraction_one_half`,
  `not_uniform_contraction_one_half`, `two_exp_neg_lt_one_iff`,
  `exists_meanWait_gt_of_uniform_long_of_pos`, `exists_meanWait_gt_of_boundary_of_two_g_lt`,
  `rateParams_s_eq_one_of_eq`, `rate_boundary_uniform_contraction_iff`,
  `exists_meanWait_rate_gt_of_boundary_of_log_lt`; scope in `notes/soft-wait-boundary.md`.
* *Rule limits and portions.* `Trial/Power/Axioms/RoughSoftWaitLimits.lean`:
  `follows_existsUnique`, `meanWaitWithSup_le_exp_of_logOdds_ge`, `meanWaitWith_const_closed`,
  `tendsto_meanWaitWith_const_neg`, `uniform_const_wait_bound_iff`,
  `carriedAccount_existsUnique`, `carriedAccountRule_waitSup_le_exp_of_credit_ge`,
  `corrected_offsetCredit`, `countedOnRule_waitSup_le_exp`, `presentLimitRule_waitSup_le_exp`,
  `fixedTimeLimitRule_waitSup_le_exp`, `portionsRule_waitSup_le_exp`, and the explicit
  zero-credit/zero-loss/original failure cases; scope in `notes/soft-wait-limits.md`.
* *Stationary continuation equations.* `Trial/Power/Axioms/RoughSoftWaitStationary.lean`:
  `continuationStep`, `IsStationary`, `stationary_V`, `stationary_L`, `stationary_E`,
  `stationary_holdCount_eq`, `stationary_lossRatio_eq`, `stationary_meanWait_eq`,
  `exists_waitScale_bounds_of_scalarStationary`; these solve the horizon-first scalar balance with
  its positive finite-bit correction and give two-sided wait-scale bounds, without identifying
  `limitE` or asserting convergence; scope in `notes/soft-wait-stationary.md`.
* *Other formal companions.* `Trial/Power/Axioms/TwoRatesWait.lean`:
  `waitHier_promise_not_pays`, `waitHier_promise_pays_eventually`, `waitHier_axiomA_witness`.
  `Trial/Power/PolicyModelBinding.lean`: `bindingGainsNothing`,
  `bindingGainsNothing_of_ignoresMetrics`; neither is specifically an always-release stock theorem.
## 9. A rule that keeps its promises step by step (an idea, not checked)

The wish to bind and the ban at the start have the same reason: when the robot decides, it does not
look at what people have counted on before. So let it carry an account `m` along the play. If a step
from `s` to `s′` has the weight `w` in the count, the probability `p` in the forecast and the time
`D`, then

    m(s′) = u(s′) + m(s) · w/(e^(−ω_r D) p),

where `u(s′)` is what one more option at `s′` is worth through the power at `s′` itself. An action
that opens options at `s′` gets the credit `m(s′)` for each of them, and not only `u(s′)`.

* To first order the robot then does step by step what the least-loss binding plan does. So nothing has to
  be decided at the start. This is the idea of recursive contracts (Marcet and Marimon 2019).
* On a mere wait the account stays bounded exactly if Axiom A holds.
* On a finite graph with `u > 0` it stays bounded exactly if each simple cycle that can be reached
  weighs less in the count than its discount times its probability **[Lean:
  `TwoRatesCycleAccountExact.lean`, `account_bounded_iff_weight_lt`; for `u ≥ 0` see
  `account_bounded_iff_cycles`]**.
* If the account starts as if the plan of Theorem C had always been running, there is no ban at the
  start: the stock is used at the rate of Theorem C from the first moment **[by hand]**. If it
  starts with nothing from before (`m = u` in the first state), there is the ban of Theorem C.
* Unlikely steps do no harm if goals are courses of events and `ζ ≥ 1`: a step by chance then has
  the factor `e^(−(ζ ω_H − ω_r) D) p^(ζ − 1)`, and Axiom A bounds the account on every play. For
  `ζ < 1` a step that is unlikely enough has a factor above one **[Lean: `account_le_of_chance`,
  `exists_one_lt_chanceFactor`]**.

A simpler way is one more limit in the rule within limits, on the loss of the *present* power `P`.

On main (31 December 2026): `Trial/Power/Axioms/TwoRatesStepAccount.lean` formalises the account
for a one-option-per-step mere wait (`stepFactor`, `mereWaitFactor`, `constantAccount`):
`m_n = u ∑_{k≤n} r^k` (`constantAccount_eq_geomSum`), bounded exactly for `r < 1`
(`constantAccount_boundedAbove_iff`), and the mere-wait factor is below one exactly when
`γ_h^ζ < γ_r` iff `ωr < ζ ω_H` (Axiom A; `mereWaitFactor_lt_one_iff_axiomA`), with exact matches
to `promiseSum_bounded_iff` and `waitB_iff`. `Trial/Power/Axioms/TwoRatesInitialAccount.lean`
formalises the initial account `requiredInitial` and the recursion `accountFrom`
(`requiredInitial_succ`, `feasible_iff_requiredInitial_le`, `accountFrom_requiredInitial`).
Further: `Trial/Power/Axioms/TwoRatesVaryingAccount.lean` — arbitrary sequences `r_k`, `u_k`:
product-sum solution of `m_{n+1} = u_{n+1} + m_n r_n`, a uniform contraction bound for
`0 ≤ r_k ≤ ρ < 1`, `0 ≤ u_k ≤ M`, and divergence at `r_k = 1` with positive `u`;
`TwoRatesRequiredFloor.lean` — finite-horizon required-floor duality for arbitrary positive factors
and date-dependent lower bounds, the infinite-horizon requirement as the supremum;
`TwoRatesStatePath.lean` — the account along paths, well-defined on trees, a diamond obstruction
and a finite-DAG criterion; `TwoRatesStoppingChoice.lean` — the finite-horizon Bellman choice
`V_n = max(u_n, r_n V_{n+1})` equals the best stopping-plan value; `TwoRatesStepRule.lean` — a
local-to-global telescoping principle for the step account rule.

## 10. What could be done in Lean

What is in Lean is marked **[Lean]**; the files are under `Trial/Power/Axioms/` (the own-reference fixed-point and homotopy files under `Trial/Power/OwnReference/`).

1. **[Lean, in part]** The sums: `S(K)` and `R^K w(K)`, bounded or not (`TwoRates.lean`:
   `geomSum`, `waitWeight`, `promiseSum`, the criteria `promiseSum_bounded_iff`, `waitB_iff`,
   `waitB_restricted_iff`, `waitB_growth_exp_iff`, the ranges `waitA_and_waitB_growth_iff`,
   `waitA_and_waitB_restricted_iff`, the equality case at `a = g` `promiseSum_at_eq_bounds`; A′
   `promiseSum_linear_iff` in `TwoRatesChoices.lean`). The mere wait in the metric of the main
   theorem (`TwoRatesWait.lean`: `waitHier_metricV`, `waitHier_metricVL`, `waitHier_metricVL_sub`,
   the criteria for one promise `waitHier_promise_not_pays`, `waitHier_promise_pays_eventually`,
   also for a general unit of volume `p₀`; the value of an asset at the edge
   `waitHier_metricVL_sub_le`, `waitHier_metricVL_sub_ge`, `waitHier_asset_value_tendsto_zero`;
   the level `L`: `waitHier_metricL_lt_of_metricVL_lt`). Axiom B on the metric for `g ≤ a < 1` is
   `waitHier_axiomB_bound`: a release of `ε R^K` after `K` stays lowers `V_L` at the start by at
   most what a release at once lowers it (`waitHier_axiomB_strict`: strictly worse for large `K`
   when `ε > 0`). For `a < g` Axiom B fails on the metric too: at the growth rate
   `R = e^((ζω_H + ω_r)d/2)` a release of `ε R^K` after `K` stays beats a release at once for
   arbitrarily large `K` and some `ε` (`waitHier_axiomB_fails`), through the value of an asset at
   the edge written as a sum over the moments before its release
   (`waitHier_metricVL_sub_const_sum`); the same for a general unit of volume `p₀ > 0`
   (`waitHier_axiomB_fails_gen`); the statement that a release after `K` stays is worth `R^K w(K)`
   times one at once is only in the sums.
2. **[Lean, the factor condition]** Stays of all laws (`TwoRatesLaws.lean`): Jensen's inequality
   `disc_rpow_le`, and `disc_rpow_lt_disc_all_iff`: `(disc ω_H d)^ζ < disc ω_r d` for every stay
   that is not sure zero exactly if `ζ ≥ 1` and `ω_r < ζ ω_H`, with the counterexamples
   `not_disc_rpow_lt_disc_sure` and `exists_twoPoint_not_lt`.
3. **[Lean]** Theorem C: `TheoremCStock.lean` states it once in rounds (`theoremC_rounds`), once in
   continuous time (`theoremC_continuous`, `theoremC_bits`) and connects the two
   (`tendsto_mul_floor_holdBack`). Its parts: `TwoRatesRounds.lean` (a little use is exchanged
   between two neighbouring dates; the shares of what is left), `TwoRatesBanned.lean` and
   `TwoRatesBanPlan.lean` (the plan with a waiting time, and the certificate that it has the least
   loss), `TwoRatesOptimalBan.lean` (which waiting time; only one plan), `TwoRatesPlanStatics.lean`
   (when something is used), `TwoRatesOptimalHorizon.lean` (many rounds) and
   `TwoRatesContinuousLeastLossFinal.lean` (continuous time). The thresholds of Axiom C(β) and of
   Section 7 are `bits_held_iff`, `range_nonempty_iff`, `bits_held_margin` and
   `bits_held_margin_doubling` in `TwoRates.lean`.
4. **[Lean, in part]** Choices during the wait: the first case (`choices_course_A_iff`) and, for
   `m a > 1`, the criterion `promiseSum_waitCount_bounded_iff` (`(m a)^θ g > 1`,
   `TwoRatesChoices.lean`). In `TwoRatesChoiceWait.lean` the wait with `m` choices at every stay
   is a hierarchy of one model: with goals as courses of events (the `m` choices are `m`
   waypoints of the next state) its count is `waitCount (m a)` (`choiceWaitHier_count`); with
   goals as states (the landing state is the only waypoint) it is `waitCount a`
   (`stateWaitHier_count`). The two criteria are `choiceWait_course_A_iff` and
   `stateWait_state_A_iff`.
5. **[Lean, on a mere wait]** The rule of Section 9: `TwoRatesAccount.lean` (`account_closed`,
   `account_bounded_iff`, `account_mere_wait_bounded_iff`: the account stays bounded exactly if
   `a < g`). Along a finite play and on finite hierarchies the account is bounded by
   `TwoRatesAccountFinite.lean` (Section 11).
6. **[Lean]** The changes of Section 4: other options that grow at a rate `β`
   (`waitB_growth_exp_iff`), a bound `r̄` on the growth of the asset
   (`waitB_restricted_exp_iff`), and the ranges in which A and B then hold together
   (`waitA_and_waitB_growth_iff`, `waitA_and_waitB_restricted_iff`).
7. **[Lean, in part]** What the candidate rules do on the stock (Section 11;
   `TwoRatesPolicy.lean`, `TwoRatesChoice.lean`, `TwoRatesMetric.lean`): the rule never bans an
   action (`obey_pos`, `obey_lt_one`, `obey_odds`); the long-term power of a plan in bits is
   `roundL g θ K V = −logb 2 (roundLoss g θ K V)`, which is the paper's `paperLP` on a pure
   trajectory for `ξ = 1/ζ`, `ρ = 1` (`paperLP_eq_neg_logb_discSum_of_restLaw_pure`,
   `discSum_range_roundLoss`); the two-round choice between holding and using (`roundTwoV`,
   `roundChoice`, `roundSoftPolicy`, `roundChoice_law_use_expanded`, `twoRoundChoice_net_sub`,
   `twoRoundChoice_odds`, `twoRoundChoice_ban_le`, `twoRoundChoice_use_le`), with worked numbers.
   Done since: a full `Proposal` instance on the stock chain (`StockChain.lean`) and the
   own-reference fixed point on the stock (`StockOwn.lean` and the files beside it; all in
   `Trial/Power/OwnReference/`, see `notes/own-reference-homotopy.md`). Not done: the policy for general `K`.

## 11. What the candidate rules do on the stock

The least-loss plans of Section 6 are the comparison objects of the metric, not rules for the
robot. The project's candidate rules decide step by step: the soft formula of
`notes/proposed-rule.md` (`Proposal.Obeys`) and the earlier one-state family with a reference
(`Par.rule`, `notes/constrained-rules.md`). What they do on the two-rates stock is computed in
`Trial/Power/Axioms/TwoRatesPolicy.lean`, `TwoRatesChoice.lean` and `TwoRatesMetric.lean`. The
paper draft in the private sandbox has the two rates as Section 15 (`drafts/paper-power`,
`parts/10z-two-rates.tex`, claims N1--N9; sandbox commits `ea7a5fa0a`, `55968de37`, `a94ad893f`, `5bb5e5910`, `137079935`, `60484616e`).

**The rule never bans an action** [Lean]. Under `Proposal.Obeys` every action of the robot's menu
at a state that is not terminal has a strictly positive probability (`obey_pos`), since the softmax
is an exponential over a positive sum; where two actions are available no action is certain
(`obey_lt_one`); and the odds of two actions are `exp` of the difference of their scores
(`obey_odds`). If all the other parts of the score agree and the strength of the restraint of power
is not negative, the rule never gives the action of lower long-term power the higher probability
(`obey_power_pref`); and shifting use from date 1 to date 0 always lowers the long-term power from
date 1 on (`roundTailL`, `roundTailL_shiftUse_lt`). So on the stock the rule never reproduces the
ban of a least-loss plan: it makes use unlikely, it does not exclude it, and its power term always
works against using early.

**The long-term power of a plan is the candidate metric's own `L`** [Lean]. Put
`roundL g θ K V = −logb 2 (roundLoss g θ K V)` in bits (`TwoRatesPolicy.lean`); it falls as the
loss rises (`roundL_le_iff`), so a least-loss plan maximises it: some plan does in every `K`-round
stock (`exists_roundL_max`), and the candidates do in their regimes (`roundCandV_roundL`,
`roundBanV2_roundL`). For one counted human with `ξ = 1/ζ` and `ρ = 1`, the paper's `paperLP` on a
pure trajectory is `−logb 2` of the discounted sum of `V(s)^(−η/ζ)` with `g = γ_r` and
`θ = η/ζ` (`paperLP_eq_neg_logb_discSum_of_restLaw_pure`, `discSum_range_roundLoss`,
`TwoRatesMetric.lean`), and the step cost `2^(−η P)` is `V^(−η/ζ)` (`twoRates_presentCost`).

**The choice at date 0 of a two-round stock** [Lean]. For `0 ≤ x < R` let `roundTwoV a R x` be the
plan that uses `x` at date 0 and `R − x` at date 1: `V_0 = x + a (R − x)`, `V_1 = R − x`; it is a
plan (`roundTwoV_plan`), its loss is `(x + a (R − x))^(−θ) + g (R − x)^(−θ)`
(`roundLoss_roundTwoV`), and `x = 0` is the ban plan `roundBanV2` (`roundTwoV_hold`). At the choice
point `roundChoice a g θ R x qH qU` the two actions `hold` and `use` have the long-term powers of
these plans and the assistance values `qH`, `qU`. The family `Par` with the soft-maximum reference
gives the probabilities in closed form (`roundChoice_law_use_expanded`), and they are strictly
mixed: `0 < p(use) < 1` (`roundSoftPolicy_use_pos`, `roundSoftPolicy_use_lt_one`,
`ban_benchmark_but_soft_use_pos`, `noBan_benchmark_and_soft_use_pos`). With equal assistance and a
reference `r` at least both powers the net score difference is
`(B(r) + (1 − w(r)) β_P) (ℓ_hold − ℓ_use)` (`twoRoundChoice_net_sub`), so the rule prefers the
action with the greater long-term power: in the ban regime (`1 ≤ a + g a^(θ+1)`, where the hold
plan has least loss) it weakly prefers holding (`twoRoundChoice_ban_le`), and when there is no ban
(`a + g a^(θ+1) < 1`, where `roundCandV` has least loss) it weakly prefers using as `roundCandV`
does (`twoRoundChoice_use_le`). With arbitrary assistance values `qH`, `qU` the difference is
`w(r) β_A (qH − qU) + (B(r) + (1 − w(r)) β_P) (ℓ_hold − ℓ_use)` (`roundChoice_net_sub`): the rule
trades assistance against long-term power at the rate `(B(r) + (1 − w(r)) β_P)/(w(r) β_A)` per
unit of assistance (compare (K10) of `notes/constrained-rules.md`). At the soft-maximum reference
`r = softMax β menu after`, which is at least both powers, the odds are `exp` of that coefficient
times the difference of the powers (`roundSoftPolicy_odds`), and the two comparisons hold at that
reference too (`roundSoftPolicy_ban_le`, `roundSoftPolicy_noBan_le`; for the least-loss plan as
the use action, `roundCandV_two_eq_roundTwoV`). With a strict ban condition `1 < a + g a^(θ+1)`
the holding plan has strictly smaller loss than any plan with use at date 0
(`roundLoss_roundTwoV_lt`), so the preference for holding is strict (`roundSoftPolicy_ban_lt`,
and `twoRoundChoice_ban_lt` at any reference at least both powers). Without a ban
(`a + g a^(θ+1) < 1`) the least-loss plan `roundCandV` has strictly smaller loss than holding
(`roundCandV_two_loss_lt`, from the strictly convex mixture `rpow_mix_lt`), so at the
soft-maximum reference the rule gives holding strictly smaller probability than using
(`roundSoftPolicy_noBan_lt`); and `roundCandV_roundL_lt_ban`, `twoRoundChoice_noBan_lt` give the
same strict preference at any reference at least both powers. For general `K`, at any date
of a `K`-round stock the rule weakly prefers not to shift use to date 0 (`shiftUse_pref`, from
`roundTailL_shiftUse_lt`), and with equal assistance it prefers the action of greater long-term
power at any reference at least both powers (`twoRoundChoice_le_of_le`, `twoRoundChoice_lt_of_lt`).

**How far the explicit candidates go at general `K`** [Lean]. `TwoRatesCandFeasibility.lean`:
for `0 < a < 1`, `0 < g < 1`, `θ > 0`, `R > 0` and `K ≥ 2`, the no-ban candidate
`roundCandV K a g θ R` is a `RoundPlan` exactly when `a + g a^(θ+1) ≤ 1`
(`roundCandV_plan_iff_threshold_le`, with `a * roundC0 a g θ ≤ 1 ↔ a + g a^(θ+1) ≤ 1`), so it
is still feasible at equality but not in a strict ban regime
(`not_roundCandV_plan_of_strict_ban`); in one round it is always feasible
(`roundCandV_plan_one_of_strict_ban`). Examples witness the boundary (`a = 3/4`, `g = 4/9`,
`θ = 1`) and strict-ban infeasibility (`a = 3/4`, `g = 1/2`, `θ = 1`). `TwoRatesHoldFirst.lean`:
the hold-first profile `roundHoldSucc a W` (counts `a W 0, W 0, W 1, …`), with date-zero use
zero, total use unchanged, loss `(a W 0)^(−θ) + g · roundLoss g θ K W` and the same for
`roundL`, and feasibility transfer (`roundHoldSucc_plan`); `roundHoldCandV K a g θ R` (hold at
date 0, then the no-ban candidate for the remaining dates) is feasible in the no-ban regime,
uses exactly `R`, and has exact loss and power at `K + 1` (`roundHoldCandV_plan`,
`roundHoldCandV_totalUse`, `roundLoss_roundHoldCandV_succ`, `roundL_roundHoldCandV_succ`); at
`K = 2` it coincides with `roundBanV2` and with `roundTwoV a R 0`, with loss
`(a R)^(−θ) + g R^(−θ)` (`roundHoldCandV_two`, `roundHoldCandV_two_eq_roundTwoV`,
`roundLoss_roundHoldCandV_two`).

**Closed forms of the candidate losses at general `K`** [Lean]. `TwoRatesRoundClosedForms.lean`
(namespace `SafeAgents.TwoRates`): for the no-ban candidate,
`roundLoss g θ K (roundCandV K a g θ R) = (R / roundD K a g θ)^(−θ) * roundD K a g θ
= R^(−θ) * roundD K a g θ^(θ+1)` (`roundLoss_roundCandV`, `roundLoss_roundCandV_eq_rpow`), with
`roundD` in the rational geometric-sum form `1 + (1 − a) c0 (1 − k^(K−1))/(1 − k)`
(`roundD_eq_closed`, `geomSum_eq_div`), so the long-term power is
`θ logb 2 R − (θ + 1) logb 2 (roundD K a g θ)` (`roundL_roundCandV`). For the ban candidate the
loss is the two geometric blocks
`(R/roundPeakD)^(−θ) ((a^s)^(−θ) geomSum (g a^θ) (s + 1) + g^(s+1) roundBanRho^(−θ)
geomSum (roundK g θ) (K − s − 1))` (`roundLoss_roundBanCandV`, fully closed with
`(1 − r^N)/(1 − r)` in `roundLoss_roundBanCandV_closed` and `roundPeakD_eq_closed`), with the
power `roundL_roundBanCandV`; at `s = 0` the prefix ratio is the no-ban first ratio
(`roundBanRho_zero`).

**The date-0 choice between two plans on a `K`-round stock** [Lean]. `TwoRatesRoundKChoice.lean`
(namespace `SafeAgents.TwoRates`): `roundPlanChoice g θ K V W : ChoicePoint Bool` is
`twoRoundChoice (roundL g θ K V) (roundL g θ K W)`, the general-horizon form of the two-round
choice; its net-score difference at a reference at least both powers is
`(B(r) + (1 − w(r)) β_P) (roundL V − roundL W)` (`roundPlanChoice_net_sub`). For positive losses
and `P.Ok` the rule weakly prefers the plan of smaller loss
(`roundPlanChoice_law_false_le_true_iff`: `law false ≤ law true ↔ roundLoss V ≤ roundLoss W`),
strictly for strictly smaller loss (`roundPlanChoice_law_false_lt_true_iff`), with the
complementary directions and equal probabilities for equal losses. Instances:
`roundCandV_choice_le`/`_lt` against any `RoundPlan K a R W` in the no-ban regime,
`roundBanCandV_choice_le`/`_lt` for the ban candidate, `exists_roundPlanChoice_max`/`_strict`
(some least-loss plan is preferred to every plan with no smaller loss), and
`roundBanCandV_choice_roundCandV` with feasibility kept explicit. At the soft-maximum reference
the probabilities are the Boltzmann form `exp(C ℓ)/(exp(C ℓ₁) + exp(C ℓ₂))` with
`C = B(r) + (1 − w(r)) β_P` (`roundPlanChoice_softPolicy_true`/`_false`); and at `K = 2` the
`roundChoice` probabilities coincide with `roundPlanChoice` (`roundChoice_law_use_eq_roundPlanChoice`
and the `hold` and soft-policy versions).

**The account along a finite play** [Lean]. `TwoRatesAccountFinite.lean` (namespace
`SafeAgents.TwoRates.FiniteHeightAccount`): for an endpoint-indexed `FinitePlay` with increments
`u ≤ M` and edge factors `ρ ≤ R`, the account `m₀ = u s`, `m' = u v + ρ t v · m` is at most
`horizonBound M R n = M ∑_{i<N+1} R^i` in the length `n` (`FinitePlay.account_le_horizonBound`);
a strict height function (`HeightStrict`) rules out cycles and bounds the length
(`FinitePlay.length_le_height`, `FinitePlay.length_eq_zero_of_cycle`), so a hierarchy of height
at most `N` has every play's account at most `horizonBound M R N`
(`FinitePlay.account_le_horizonBound_of_height_le`); if `0 ≤ R < 1` the bound `M/(1 − R)` is
independent of the length (`FinitePlay.account_le_inv`). A branching diamond with `u = 1`,
`ρ = 2` attains the bound `7`.

**The account along a general play** [Lean]. `TwoRatesPlayAccount.lean` and
`TwoRatesGeneralAccount.lean` (namespace `SafeAgents.TwoRates`): for a factor sequence `ρ` and
increments `u`, the recursion `m 0 = u 0`, `m (n+1) = u (n+1) + ρ n * m n` has the closed form
`m N = ∑_{k ≤ N} u k * ∏_{j < N − k} ρ (k + j)` (`playAccount_closed`; with prefix products for
nonzero factors, `playAccount_closed_prefProd`: `u k * prefProd ρ N / prefProd ρ k`;
`accountAlong_closed` with `accountWeight`), and constant factors recover the mere-wait
`account` (`playAccount_const`, `accountAlong_const`). Note the factor of `u k` is the product
of the steps after `k`, not before: the prefix-product formula fails (`accountAlong_prefix_formula_not_valid`).
Boundedness: uniform contraction `0 ≤ ρ n ≤ θ < 1` with `0 ≤ u n ≤ M` gives `m N ≤ M/(1 − θ)`
(`accountAlong_le_of_uniform_contraction`, `playAccount_bounded_of_contracting`); `ρ n ≥ 1`
eventually with `u n ≥ c > 0` gives unboundedness (`accountAlong_unbounded_of_eventually_one_le`,
`playAccount_unbounded_of_eventually_one_le`, even `→ +∞`: `playAccount_tendsto_atTop_of_eventually_one_le`);
for strictly positive `L`-periodic factors, period product `q < 1` gives boundedness
(`accountAlong_le_of_periodic`) and `q ≥ 1` unboundedness
(`accountAlong_unbounded_of_periodic_one_le`); explicit two-cycle with factors `2` and `1/4`
(product `1/2`, first factor above `1`): bound `24` (`twoCycleAccount_bounded`).
`TwoRatesAccountAcyclic.lean` (namespace `SafeAgents.TwoRatesFinite`): a play is a list of
states with `pathAccount`; `|pathAccount| ≤ M geomSum R (length)` (`pathAccount_bound`); in a
finite acyclic graph (`Acyclic`, `Follows`) a play repeats no state
(`follows_nodup_of_acyclic`) and has length at most `|V|` (`follows_length_le_card_of_acyclic`),
so every play's account is at most `M geomSum R |V|` (`pathAccount_bound_of_acyclic`) and at
most `M |V| (max 1 R)^|V|` (`pathAccount_bound_of_acyclic_simple`); a strict rank gives
acyclicity (`acyclic_of_rank`).

**Worked numbers** [numerically]: `tools/rates/rule_on_stock.py`, `θ = 1`, `R = 1`, and the
strengths `β = β_A = β_L = β_P = band = floor = scale = 1`, `crit = 0` of `workedPar`, at the
soft-maximum reference:

| case | `a = g` | `a + g a^(θ+1)` | `x` | loss hold, use | `p(use)`, `p(hold)` |
|---|---|---|---|---|---|
| ban | `3/4` | `75/64 ≥ 1` | `1/2` | `25/12`, `37/14` | `0.335`, `0.665` |
| no ban | `1/2` | `5/8 < 1` | `1/3` (= `roundCandV`) | `5/2`, `9/4` | `0.575`, `0.425` |

The losses are exact in Lean (`worked_ban_losses`, `worked_noBan_losses`) and so are the
`roundL` values `−logb 2` of them (`worked_ban_roundL`, `worked_noBan_roundL`); the
probabilities in the last column are floating point.

So the rule tilts the way the least-loss plan does — hold when the ban criterion holds, use when
it does not — but stays strictly mixed: the ban is a likelihood, not a prohibition.

**A full `Proposal` instance on a stock chain** [Lean]. `Trial/Power/OwnReference/StockChain.lean` builds a
five-state deterministic `RoundModel` with one human, two robot actions at the start (`hold`,
`use`) and two goals. Its `Proposal` `stockData` obeys the laws (`stockData_ok`), with the paper's
long-term power `stockLP γh ζ γr η = paperLP γh ζ (1/ζ) γr η 1` and the soft-maximum reference
`stockData.refOf (stockLP …) (fun c => softMax 1 c.menu c.after)`. The capability count is
`1 + γh^ζ` at `s0` and at `s1hold` and `1` at `s1use` (`stock_count_s0`, `stock_count_s1hold`,
`stock_count_s1use`, also at the two end states), and the long-term power at `s1hold` and `s1use`
is `−logb 2` of the two-date discounted loss sum (`stock_lp_s1hold`, `stock_lp_s1use`). Existence
and uniqueness of the behaviour that follows the rule hold there (`stock_obeys_exactly_one`), and
the probabilities at `s0` are explicit: the reference cancels and `p s0 hold` is `exp ℓ_hold`
over `exp ℓ_hold + exp ℓ_use` (`stock_obeys_s0_hold`, `stock_obeys_s0_use`). The loss at `s1hold`,
`(1 + γh^ζ)^(−η/ζ) + γr 2^(−η/ζ)`, is strictly below the loss at `s1use`, `1 + γr`, for `γh > 0`,
`η/ζ > 0` (`stock_loss_s1hold_lt_s1use`), so the rule strictly prefers holding at the start
(`stock_obeys_s0_use_lt_hold`). `Trial/Rules/ProposalEval.lean` gives the closed form of the soft
rule at a two-action state (`obeys_power_apply`: `p s x = exp(β ℓ x) / (exp(β ℓ a) + exp(β ℓ b))`,
the reference cancels; `obeys_power_strict_pref`), and `Trial/Rules/ProposalZero.lean` the
vanishing of the overseer and harm terms where there are no cells and no harmful states
(`unprevented_eq_zero_of_cells_nil`, `leastHarm_eq_zero_of_harmful_false`,
`score_eq_power_of_zero_terms`, `standardVersions`). With the own reference `r(s) = L(s)` (the
user's formula) the stock chain has a behaviour that follows the rule (`stock_obeys_own_exists`),
and with the project's measures for steerability and harm and a `Pick` exactly one picked
behaviour follows it (`stock_own_picked_exactly_one`; `stockVersionsOwn`,
`stockVersionsOwnMeasure`). The fixed point at `s0` is a scalar equation: `stockData.refOwn` at
`s0` is `−logb 2 (x·Lh + (1−x)·Lu)` where `x = p s0 hold` and `Lh`, `Lu` are the two
full-trajectory discounted loss sums (`stock_refOwn_s0`, `stock_refOwn_s0_discSum`,
`StockOwn.lean`); a behaviour that satisfies the menu laws follows the own-reference rule
with constant power strength `β` exactly iff `x` solves `stockOwnFixedPoint γh ζ γr η β x`, that is
`x = stockOwnNext γh ζ γr η β x` (`stock_obeys_own_iff_fixedPoint`, `stock_score_hold`,
`stock_score_use`). The two-trajectory losses in closed form and their strict order are in
`StockOwnConstants.lean` (`stockOwnHoldLoss`, `stockOwnUseLoss`, `stockOwnStartHoldLoss`,
`stockOwnStartUseLoss`, `stockOwn_holdLoss_lt_useLoss`). Every solution of the own-reference
equation lies strictly between `0` and `1` (`stockOwnFixedPoint_bounds`), and when `γh > 0`,
`η/ζ > 0`, `γr ≥ 0` and `β ≥ 0` it has `x ≥ 1/2` (`stockOwnFixedPoint_ge_half`), because the
long-term power after `hold` is greater than after `use` (`stockHoldAfter_gt_stockUseAfter`,
`stockHoldTailLoss_lt_useTailLoss`): the power term of the rule favours holding at the start
whatever the reference is. Such an `x` exists (`exists_stockOwnFixedPoint`: a fixed point of
`stockOwnNext` lies in `[1/2, 1)`). Every solution also lies below the logistic bound
`1/(1 + exp(−β (ℓ_hold − ℓ_use)))` (`stockOwnFixedPoint_le`), so the fixed points lie in
`[1/2, 1/(1 + exp(−β (ℓ_hold − ℓ_use)))]` (`stockOwnFixedPoint_range`). Two special fixed points
are explicit: `1/2` is one when the own reference of the mixture `1/2` is at most `ℓ_use`
(`stockOwnFixedPoint_half`), and the soft-maximum value `1/(1 + exp(−β (ℓ_hold − ℓ_use)))` is one
when the own reference of that mixture is at least `ℓ_hold` (`stockOwnFixedPoint_soft`). So the
own-reference equation can have several solutions [numerically, `tools/rates/rule_own_stock.py`]:
at `γh = 0.7, ζ = 2, γr = 0.8, θ = 1, β = 100` the computation finds three (1/2 exactly,
about 0.537, and one within `10⁻³²` of 1). For smaller `β` it finds one fixed point, strictly
between `1/2` and the soft-maximum value: with `γh = 1/2, ζ = 1, γr = 1/2, θ = 1` it is `0.565`
for `β = 1` (soft-maximum value `0.671`) and `0.860` for `β = 5` (`0.972`).


The own-reference fixed point of this instance, its regularity, branches and parameter homotopies,
and the own-reference questions for the candidate rules (`Par`, steerability, softmax policies)
now have their own note: `notes/own-reference-homotopy.md`. The two-rates stock chain and the
comparison with the least-loss plans stay here.

**What is not done.** In the stock chain the two-rates least-loss identities hold at `s0` only up
to the terminal count of `2` or `1` (the `1` in `V = 1 + a V′`), not exactly as `roundLoss`; the
chain has fixed counts (`1 + γh^ζ` against `1`), so the no-ban regime is not represented there;
`roundChoice` is the one-state family at the soft-maximum reference, with `present` a dummy; the
policy for general `K` is not computed. The choice between two suffix plans at an arbitrary
date `t` of the `K`-round model is analysed in `Trial/Power/Axioms/TwoRatesRoundSuffixChoice.lean`:
the suffix `roundSuffix t V` reindexes the counts from date `t`, loss and total use split exactly
into prefix and suffix, the suffix of a feasible plan is feasible, and the date-`t` preference,
odds and least-loss statements (`roundPlanChoiceAt_net_sub`,
`roundPlanChoiceAt_law_false_le_true_iff`, `roundPlanChoiceAt_leastLoss_le`,
`exists_roundPlanChoiceAt_max`, `roundPlanChoiceAt_softPolicy_true`,
`roundPlanChoiceAt_softPolicy_false`, `roundCandV_choiceAt_le`,
`roundPlanChoiceAt_roundSuffix_leastLoss_le`) have the same form as the date-zero ones.
Hold-first feasibility: prepending a dormant date preserves every tail constraint, so the extended
plan is feasible exactly when its positive-length tail is, giving a sharp threshold statement for
the explicit no-ban candidate (including equality) and closed forms at every positive tail horizon
(`Trial/Power/Axioms/TwoRatesHoldFirstFeasibility.lean`: `roundHoldSucc_plan_iff`,
`roundHoldCandV_plan_iff_threshold_le`, `roundHoldCandV_plan_two`,
`roundLoss_roundHoldCandV_succ_closed`). Unbounded-horizon limits: with the shifted horizons
`N + 1` (no-ban candidate) and `N + s + 1` (fixed initial ban length `s`) the truncated
subtrahends disappear and the geometric tail lengths are exactly `N`; the closed forms converge as
`N → ∞` (`tendsto_roundD_succ`, `tendsto_roundPeakD_add_ban`, `tendsto_roundK_horizon`,
`tendsto_roundBanRho_horizon`), are strictly monotone in the horizon
(`strictMono_roundD_succ`, `strictMono_roundPeakD_add_ban`), and the tail difference is explicit
(`roundDInf_sub_roundD_succ`, `dist_roundD_succ_eq_tail`) in
`Trial/Power/Axioms/TwoRatesHorizonTail.lean`. Ban comparisons: the normalised peak weight
`b^s / roundPeakH a b s` strictly decreases with the ban length `s`, hence `roundBanRho` strictly
decreases (`roundPeakH_pow_div_succ_lt`, `strictAnti_roundBanRho`) and stays below the no-ban
constants (`roundBanRho_lt_roundC0`, `roundK_lt_roundC0`) in
`Trial/Power/Axioms/TwoRatesBanComparison.lean`. Date statics: restarting the suffix clock at each
date, the prefix loss, the discounted remaining loss and the remaining use are monotone in the
prefix length while the undiscounted suffix loss need not be; the date-one continuation after
holding first is the fresh tail problem and compares strictly with the longer no-ban candidate
(`Trial/Power/Axioms/TwoRatesDateStatics.lean`: `roundSuffix_one_roundHoldSucc`,
`roundPlanChoiceAt_one`, `roundLoss_mono_prefix`, `roundTotalUse_roundSuffix_antitone`,
`roundLoss_roundSuffix_discounted_antitone`). Discount boundary limits: the round quantities have
explicit one-sided limits as the discount `g` tends to `0⁺` and to `1⁻` (equivalently in the ratio
`k = g^(1/(θ+1))`), for `roundK`, `roundC0`, `roundPeakB`, `roundPeakH`, `roundD`, `roundBanRho`
and the geometric sums (`Trial/Power/Axioms/TwoRatesDiscountLimits.lean`:
`tendsto_roundK_zero`, `tendsto_roundK_one`, `tendsto_roundD_zero`, `tendsto_roundD_one`,
`tendsto_roundBanRho_zero`, `tendsto_roundBanRho_one`). Convexity of the round loss: the map
`x ↦ x^(−θ)` is strictly convex on positive reals, hence the round loss is convex (strictly when
the mixed plan differs on the relevant dates) and the feasible set is convex under mixing
(`Trial/Power/Axioms/TwoRatesConvexity.lean`: `rpow_neg_strictConvexOn`, `roundPlan_roundMix`,
`roundLoss_roundMix_le`, `roundLoss_roundMix_lt`). The own-reference fixed point, its branches and its
parameter homotopies are in `notes/own-reference-homotopy.md`. On a finite graph with cycles
the account has boundedness and unboundedness criteria: if every reachable simple cycle has
product below one the accounts of all plays from the start are uniformly bounded (`TwoRatesCycleAccountBounded.lean`), and if
every reachable simple cycle has product at most one and every reachable positive-length cycle of
product one has zero gain, they are bounded too (`TwoRatesCycleAccountCriticalBounded.lean`,
`account_bounded_of_reachable_simpleCycles_le_one_of_cycleGain_eq_zero`); a reachable cycle of
product above one with positive account, or product one with positive gain, makes them unbounded
(`TwoRatesCycleAccount.lean`, `TwoRatesCycleAccountUnbounded.lean`). The cycle-erasure
decomposition, the uniform simple-cycle maximum and the Bellman potential are in
`TwoRatesCycleErasure.lean` and `TwoRatesCycleAccountBellman.lean`.

Scale invariance: multiplying every count by a positive constant scales total use by that
constant, the loss by `c^(−θ)`, and the feasible set accordingly; least-loss plans are exactly
scaled copies (`Trial/Power/Axioms/TwoRatesScaleInvariance.lean`: `roundScale`,
`roundTotalUse_roundScale`, `roundPlan_roundScale`, `roundPlan_roundScale_iff`,
`roundLoss_roundScale`, `roundLeastLoss_roundScale_iff`, `roundLeastLoss_eq_roundScale`), and at
a fixed positive horizon a larger stock has strictly smaller optimal loss
(`roundLeastLoss_loss_lt_of_stock_lt`, `roundLeastLoss_roundL_lt_of_stock_lt`); the explicit
no-ban and initial-ban candidates are linear in the stock (`roundCandV_roundScale`,
`roundBanCandV_roundScale`). Horizon and discount statics of the candidates: the no-ban
candidate's loss is strictly increasing and its long-term power strictly decreasing in the
horizon (`Trial/Power/Axioms/TwoRatesCandidateStatics.lean`:
`strictMono_roundLoss_roundCandV_succ`, `strictAnti_roundL_roundCandV_succ`), with explicit limits
at `g → 0⁺` and `g → 1⁻` for the no-ban and initial-ban candidates
(`tendsto_roundLoss_roundCandV_zero`, `tendsto_roundLoss_roundCandV_one`,
`tendsto_roundLoss_roundBanCandV_one`, and the `roundL` versions); at zero discount the fixed-ban candidate's loss tends to the prefix
contribution `(a^s R)^(−θ)` while its active tail vanishes (`roundBan_tail_factor_eq`,
`tendsto_roundBan_tail_factor_zero`, `tendsto_roundLoss_roundBanCandV_zero`,
`tendsto_roundL_roundBanCandV_zero`).

Ban-plan optimality: for the explicit initial-ban candidate `roundBanCandV`, feasibility is
equivalent to the first active crossing term being nonpositive (`TwoRatesBanOptimality.lean`:
`roundBanCandV_plan_iff`), and the candidate is least-loss exactly when all crossing terms on
its ban prefix are nonnegative and the first active one is nonpositive
(`roundBanCandV_leastLoss_iff`), equivalently its prefix exchange brackets are nonnegative, its
tail brackets vanish and its first active use is nonnegative
(`roundBanCandV_leastLoss_iff_brackets`); a negative prefix crossing makes the candidate
feasible but strictly suboptimal (`exists_roundPlan_lt_roundBanCandV_of_roundBanD_neg`). The
canonical optimal ban length `roundOptimalBan` is the first negative crossing capped at `K − 1`
(`roundOptimalBan_spec`), its candidate is a least-loss plan
(`roundBanCandV_optimalBan_leastLoss`) and every least-loss plan agrees with it through the
terminal date (`roundPlan_eq_roundBanCandV_optimalBan_of_leastLoss`); the no-ban candidate is
least-loss at the non-strict threshold `a + g a^(θ+1) ≤ 1`
(`roundCandV_leastLoss_of_threshold_le`, uniqueness `roundCandV_unique_of_leastLoss_of_threshold_le`);
in the strict no-ban regime the canonical ban is zero (`roundOptimalBan_eq_zero_of_threshold_lt`)
and a strict ban with at least two rounds gives a positive ban
(`roundOptimalBan_pos_of_strict_ban`). Complementary slackness: every least-loss plan uses the
whole stock (`roundTotalUse_eq_of_leastLoss` in `TwoRatesOptimalBan.lean`), and
`roundLoss_optimalBan_lt_iff` says the canonical optimum is strictly better than a feasible plan
exactly when they differ somewhere in the horizon. Optimal-value statics
(`TwoRatesOptimalStatics.lean`): truncating a profile shows that a longer horizon has strictly
smaller least-loss optimal loss and strictly greater optimal long-term power
(`roundLeastLoss_loss_lt_of_horizon_lt`, `roundLeastLoss_roundL_lt_of_horizon_lt`); increasing
the discount increases every plan's loss and the least-loss value strictly when there are at
least two rounds (`roundLeastLoss_loss_lt_of_discount_lt`,
`roundLeastLoss_roundL_lt_of_discount_lt`), and the one-round optimal values are explicit
(`roundLeastLoss_loss_eq_one`, `roundLeastLoss_roundL_eq_one`).

General marginal optimality (`TwoRatesGeneralOptimality.lean`): for an arbitrary feasible round
plan `V` with full stock use, being least-loss is equivalent to the existence of a nonnegative
price `lam` bounding every cumulative marginal value and attained wherever the plan uses stock
(`RoundMarginalCertificate`), equivalently to marginal dominance (`RoundMarginalDominance`) and
to global exchange-bracket balance (`RoundExchangeBalance`)
(`roundPlan_leastLoss_iff_exists_marginalCertificate`,
`roundMarginalDominance_iff_exchangeBalance`, `roundMarginalCertificate_iff_dominance`), and
the canonical ban candidate satisfies the certificate. Plan-level statics in the count discount
`a`: raising `a` at fixed dated uses (counts raised by `roundRaiseA`) preserves total use and
feasibility and makes the optimal loss antitone, strictly so with at least two rounds
(`roundLeastLoss_loss_lt_of_a_lt`, `roundLeastLoss_roundL_lt_of_a_lt`; in `TwoRatesAStatics.lean`).
Suffix splicing (`TwoRatesSuffixDP.lean`): `roundReplaceSuffix` replaces the tail from date `t`
by a reindexed profile `U`, with exact loss and total-use splits (`roundLoss_replaceSuffix`,
`roundTotalUse_replaceSuffix`), feasibility under a matching count and budget
(`roundPlan_replaceSuffix`), and the Bellman principle that the suffix of a least-loss plan is
least-loss among admissible replacements, hence weakly preferred by the date-`t` choice rule
(`roundLoss_suffix_le_of_leastLoss_of_replaceSuffix`,
`roundPlanChoiceAt_replaceSuffix_le_of_leastLoss`,
`roundLoss_tail_le_of_roundHoldSucc_leastLoss`). Wait-metric asset value
(`TwoRatesAssetValue.lean`): the one-moment release value is `waitMomentReleaseValue`, the
one-stay increment has a closed form (`waitWeight_one_sub_terminal`), and the linear scaling by
`waitWeight` does not hold for the metric value at a fixed release: explicit nonlinear
counterexamples `assetCounter_exact_scaling_ne`, `assetCounter_truncated_scaling_ne`,
`assetCounter_full_scaling_ne`, `waitMomentReleaseValue_not_linear` show it holds only in the
sums.

Unbounded-horizon optimal value and plan (`TwoRatesOptimalHorizon.lean`): the canonical ban
length stabilises at the first negative crossing `s0` once `K > s0`
(`roundOptimalBan_eq_firstBanCrossing_of_lt`, `roundOptimalBan_add_firstBanCrossing`, exactly on
horizons `N + s0 + 1`), the fixed-`s0` ban candidate is least-loss with loss equal to the finite
optimal value (`roundBanCandV_add_firstBanCrossing_leastLoss`,
`roundLoss_optimalBan_add_firstBanCrossing`), the optimal loss and its long-term power converge
as `N → ∞` (`tendsto_roundLoss_optimalBan_add_firstBanCrossing`,
`tendsto_roundL_optimalBan_add_firstBanCrossing`), the candidate converges pointwise
(`tendsto_roundBanCandV_add_ban_date`,
`tendsto_roundBanCandV_optimalBan_add_firstBanCrossing_date`) and every least-loss plan
converges pointwise to the explicit infinite plan
(`tendsto_leastLoss_roundPlan_add_firstBanCrossing_date`). Plan-level statics
(`TwoRatesPlanStatics.lean`): the first negative crossing and the canonical ban length are
monotone in the discount and in the horizon (`roundFirstBanCrossing_mono_of_discount_le`,
`roundOptimalBan_mono_of_discount_le`, `roundOptimalBan_mono_of_horizon_le`), the least-loss
plan uses zero stock before the optimal ban, positive use at the first active date, and
`roundUse_pos_iff_optimalBan_le_of_leastLoss` identifies the active dates with the dates at or
after the optimal ban (`roundUse_optimalBan_eq_zero_of_lt`,
`roundUse_eq_optimalBan_of_leastLoss`, `roundUse_roundBanCandV_pos_of_terminal`).

Converse Bellman splice (`TwoRatesSuffixDPConverse.lean`): if a replacement suffix matches the
boundary count, fits the residual budget and is least-loss among admissible replacement suffixes,
then the spliced plan is feasible and least-loss among full plans with the same prefix
(`roundPlan_replaceSuffix_of_suffix_leastLoss`, with `roundReplaceSuffix_roundSuffix_of_prefix`
and `roundPlan_roundSuffix_exactBudget`). Canonical infinite-horizon optimum
(`TwoRatesOptimalHorizonStatics.lean`): names the canonical finite and infinite optimal plans
and values (`roundOptimalPlan`, `roundOptimalLoss`, `roundOptimalL`, `roundOptimalPlanInf`,
`roundOptimalLossInf`, `roundOptimalLInf`), removes the shift from the convergence statements
(`tendsto_roundOptimalLoss`, `tendsto_roundOptimalL`, `tendsto_roundOptimalPlan_date`,
`tendsto_leastLoss_roundPlan_date`), and gives their statics: monotone in the horizon and
bounded by the infinite value (`roundOptimalLoss_le_roundOptimalLossInf`,
`roundOptimalLoss_lt_roundOptimalLossInf`), antitone in the discount and in `a`, scale
invariant, and strictly decreasing in stock (`roundOptimalLossInf_le_of_discount_le`,
`roundOptimalLossInf_anti_of_a_le`, `roundOptimalLossInf_scale`,
`roundOptimalLossInf_lt_of_stock_lt`).

Short-stay optimal release time (`TwoRatesReleaseTime.lean`): for `B = ωr − r > 0` and
`D = A − ωr > 0` the exponential objective `(exp (−B t) − exp (−(B + D) t)) / D`
(`shortStayReleaseValue`) has the unique global maximiser `log (1 + D / B) / D`
(`shortStayReleaseTime`), proved without derivatives via the Bernoulli inequality
(`shortStayReleaseValue_lt_of_ne`, `isGreatest_range_shortStayReleaseValue`,
`shortStayBestReleaseTime_eq`, `shortStayRateValue_le`).

The canonical optimal plan in the general-horizon choice rule (`TwoRatesOptimalPolicy.lean`):
for a two-action Boltzmann law, preferring `true` to `false` is equivalent to giving `true`
probability at least `1/2` (`law_bool_add`, `half_le_law_true_iff`, `half_lt_law_true_iff`).
Consequently the canonical least-loss plan has probability at least `1/2` against every
feasible alternative at every reference above both powers and at every residual date
(`roundOptimalPlan_choice_half_le`, `roundOptimalPlan_choiceAt_half_le`,
`roundOptimalPlan_softPolicy_half_le`, `roundOptimalPlan_softPolicyAt_half_le`, and their
strict/iff forms), and it dominates the soft-maximum comparison (`roundPlanChoice_true_le_softMax`).

Bounded promise sums for contracting choice counts (`TwoRatesChoiceBounded.lean`): for
`0 < A < 1` the wait counts are uniformly bounded (`promiseSum_waitCount_le_of_lt_of_lt_one`,
`tendsto_promiseSum_waitCount_atTop_of_le_of_lt_one`), and the promise sum is bounded exactly
when `A < g`, independently of `θ` (`promiseSum_waitCount_bounded_iff_of_lt_one`,
`choiceWait_promiseSum_bounded_iff_of_count_lt_one`).

Marginal certificates at the unbounded horizon (`TwoRatesInfMarginal.lean`): the finite canonical
plans converge pointwise to `roundOptimalPlanInf` and every cumulative marginal value and use
converges at each fixed date (`tendsto_roundMarginal_optimalPlan`, `tendsto_roundUse_optimalPlan`);
the infinite optimal plan and the infinite ban candidate are positive, have explicit disjoint
and tail uses (`roundBanCandVInf_of_ban`, `roundBanCandVInf_at_s`,
`roundUse_roundBanCandVInf_at_s_pos`, `roundUse_optimalPlanInf_firstBanCrossing_pos`), and satisfy
the infinite-horizon dominance and marginal price certificate (`RoundMarginalDominanceInf`,
`RoundMarginalPriceCertificateInf`, `roundOptimalPlanInf_marginalDominance`,
`roundOptimalPlanInf_marginalPriceCertificate`), with uniqueness of the price
(`roundMarginalPriceCertificateInf_unique`, `roundMarginalCertificate_price_unique`). First-order
marginal value of a delayed release (`TwoRatesAssetMarginal.lean`): the derivative of the
one-moment release value (`hasDerivAt_waitMomentReleaseValue`,
`hasDerivAt_waitMomentReleaseValue_zero`) and of the delayed-release value, which agrees near
zero with the sum of the moment-wise marginal values (`hasDerivAt_waitDelayedReleaseSum`,
`waitDelayedReleaseValue_eventuallyEq_sum`, `hasDerivAt_waitDelayedReleaseValue`).

Exact finite-horizon stock-choice probabilities (`TwoRatesOptimalPolicyMixing.lean`): on the
Boolean menu the policy at an arbitrary reference is the sigmoid of the net-score gap, hence,
when the reference dominates both continuation powers, the sigmoid of the positive power
coefficient times the power gap (`roundPlanChoice_law_true_eq_sigmoid`,
`roundPlanChoice_law_true_eq_sigmoid_power`, `roundPlanChoiceAt_law_true_eq_sigmoid_power`); the
probability lies strictly between 0 and 1 (`roundPlanChoice_law_pos`, `roundPlanChoice_law_lt_one`),
with the canonical-plan and soft-policy forms, their half-equality and strict-bound criteria at
date 0 and at a residual date (`roundOptimalPlan_choice_law_true_eq_sigmoid`,
`roundOptimalPlan_choice_eq_half_iff`, `roundOptimalPlan_choiceAt_law_true_eq_sigmoid`,
`roundOptimalPlan_softPolicyAt_eq_half_iff`), giving the general-`K` policy characterisation.

State-based Bellman recursion (`TwoRatesGeneralHorizonBellman.lean`): prepending an arbitrary
initial count `roundCons` splits loss and total use (`roundLoss_roundCons`,
`roundTotalUse_roundCons`, `roundCons_plan_iff`), `RoundPlanFrom`, `RoundContinuation` and
`RoundLeastLossFrom` record the state and the residual stock budget, and a least-loss plan from a
fixed state is characterised by optimality of its date-one tail over all admissible
continuations (`roundPlanFrom_succ_iff`, `roundLeastLossFrom_succ_iff`,
`roundLoss_continuation_le_of_leastLossFrom`, `roundLeastLossFrom_of_continuation_le`,
`roundPlanChoice_continuation_le_of_leastLossFrom`). Terminal-inclusive losses
(`StockChainTerminalLoss.lean`): `roundLossThrough` adds the terminal term
(`roundLossThrough_eq_roundLoss_succ`, `roundLossThrough_eq_roundLoss_add_terminal`), the two
pure stock-chain profiles `stockChainHoldProfile` and `stockChainUseProfile` have
terminal-inclusive losses equal to the discounted sums of the chain
(`roundLossThrough_stockChainHoldProfile`, `roundLossThrough_stockChainUseProfile`,
`stockOwn_discSum_s0_hold_eq_roundLossThrough`, `stockOwn_discSum_s0_use_eq_roundLossThrough`),
and with terminal counts `2` and `1` they are not `RoundPlan 2` profiles
(`not_roundPlan_stockChainHoldProfile`, `not_roundPlan_stockChainUseProfile`).

Quantitative large-horizon asymptotics (`TwoRatesHorizonAsymptotics.lean`): the finite-horizon
optimal value differs from the infinite-horizon optimum by an explicit geometric tail with
prefix and tail weights (`roundBanPrefixWeight`, `roundBanTailWeight`,
`roundBanCandVLossInf_eq_weights`, `roundLoss_roundBanCandV_weights`,
`roundOptimalLossInf_sub_roundOptimalLoss`), giving the first-order asymptotic constant and an
explicit geometric error bound.

Independent bits under delay and growth (`TwoRatesIndependentBits.lean`): a count of `b`
independent bits is `2^b`, and after `K` stays of length `d` the discount multiplies it by
`exp(−ζ ω_H d K)`, so every stay costs the same number of bits independently of `b`
(`independentBitCount`, `independentBits`, `independentBits_eq`,
`independentBitCount_one_delayCost`). The growth comparison is explicit
(`independentBits_add_growth`, `independentBits_growth_gt_initial_iff`,
`one_lt_independentBitGrowthRatio_iff`, `independentBitGrowthRatio`) with the thousand-bit
example (`independentBits_thousand_example`) and the two-percent threshold between 1.4 and 1.5
bits (`independentBitGrowthRatio_threshold_two_percent`). Backward induction for a
finite-horizon release/wait asset (`TwoRatesReleaseBackward.lean`): the state is a positive count
and a Boolean recording whether the asset is available, waiting preserves it and releasing adds
`Δ` once; the value recursion is the maximum over the menu (`value`, `menu`, `bestTagged`,
`policy_spec`, `value_succ_eq_actionCost_policy`), the policy is feasible and optimal
(`actions_feasible`, `pathCost_actions`, `value_le_pathCost`, `length_actions`).

Wait dominance in the finite-horizon release/wait recursion (`TwoRatesReleaseWaitDominance.lean`):
the value at an unavailable state equals the value at the successor state
(`value_unavailable_succ`), the available value is at most the unavailable one and is (strictly)
antitone in the count (`value_available_le_unavailable`, `value_antitone_count`,
`value_strictAnti_count`); waiting is (strictly) better than releasing
(`actionCost_wait_le_release`, `actionCost_wait_lt_release`), so the optimal policy is all-wait
(`policy_unavailable_eq_wait`, `policy_available_eq_wait`, `policy_eq_wait`,
`actions_eq_replicate_wait`), with an explicit geometric value (`value_eq_geomSum_mul`) and the
matching feasibility and path-cost comparisons (`feasible_replicate_wait`,
`pathCost_replicate_wait_le`).

Recursive finite-horizon Bellman certificates (`TwoRatesGeneralHorizonRecursion.lean`): the
inductive predicate `RoundBellmanFrom` records the optimal first continuation and a Bellman
certificate for its tail through the whole horizon (`roundBellmanFrom_zero_iff`,
`roundBellmanFrom_succ_iff`), equivalently the least-loss plan from a fixed state
(`roundBellmanFrom_iff_leastLossFrom`), compatible with prepending a count
(`roundBellmanFrom_roundCons`, `roundLeastLossFrom_roundCons_iff`) and with tail optimality
(`roundBellmanFrom_tail_and_least`).

Discount endpoints and round-optimum statics (`TwoRatesOptimalDiscountEndpoints.lean`, namespace
`SafeAgents.TwoRates`): on a fixed finite horizon the optimal ban is monotone in the discount and
bounded by `K − 1`, so it is eventually constant at the unit-discount endpoint
(`roundOptimalBanLeftOne`, `eventually_roundOptimalBan_eq_leftOne`,
`roundOptimalBanLeftOne_lt`), while at zero discount the strict no-ban threshold holds eventually
(`eventually_round_noBan_threshold_zero`, `eventually_roundOptimalBan_eq_zero`). These observations
transfer the fixed-candidate boundary limits to the canonical optimal value and plan
(`tendsto_roundOptimalLoss_zero`, `tendsto_roundOptimalL_zero`, `tendsto_roundOptimalLoss_one`,
`tendsto_roundOptimalL_one`, `tendsto_roundOptimalPlan_zero_date`,
`tendsto_roundOptimalPlan_one_date`), with strict comparisons in the discount and in `a`
(`roundOptimalLoss_lt_of_discount_lt`, `roundOptimalL_lt_of_discount_lt`,
`roundOptimalLoss_lt_of_a_lt`, `roundOptimalL_lt_of_a_lt`).

The piecewise-exponential plan of the continuous-stock model (`TwoRatesContinuousTheoremC.lean`,
namespace `SafeAgents.TwoRates.ContinuousStock`): the combined discount rate `rateSum`, the initial
ban `ban`, the tail rate `tailRate`, the count `count` and use rate `use`, the integrand
`integrand`, the cumulative marginal value `marginal` and the constant price `price`, with their
elementary properties (`ban_pos`, `ban_exp`, `ban_exp_alt`, `tailRate_mul_succ`, `count_pos`,
`count_eq_before`, `count_eq_after`) and two calculus lemmas used in the marginal calculation
(`exp_sub_one_le_mul_exp`, `integral_exp_mul`).

Constant-increment accounts (`TwoRatesAccountRegimes.lean`, namespace
`SafeAgents.TwoRates.AccountConstant`): for a constant increment `c` the account is
`c · geomSum r (K + 1)` (`account_const_eq_geomSum`), with the rational closed form away from
`r = 1` (`account_const_eq_div`) and the exact residual `c r^(K+1)/(1 − r)` from the infinite sum
(`account_const_limit_sub`). The account tends to `c/(1 − r)` for `0 ≤ r < 1`
(`tendsto_account_const_of_lt_one`), is exactly linear `c(K + 1)` at ratio one
(`account_const_one`) and tends to infinity for `r ≥ 1` and `c > 0`
(`tendsto_account_const_of_one_le`); for a mere wait the ratio is one exactly at `ζ ω_H = ω_r`
(`mereWaitRatio_eq_one_iff`), giving the explicit linear law at rate equality
(`account_mereWait_const_eq_linear_of_rate_eq`), the finite limit for `ω_r < ζ ω_H`
(`tendsto_account_mereWait_const_of_rate_lt`) and divergence for `ζ ω_H ≤ ω_r`
(`tendsto_account_mereWait_const_atTop_of_rate_le`).

`TwoRatesHorizonTruncation.lean` (namespace `SafeAgents.TwoRates`): explicit geometric truncation
bound for the fixed-ban candidate on shifted horizons. A Lipschitz estimate for positive real powers
on `[1, M]` (`rpow_sub_le_of_one_le`) and the exact infinite-minus-finite gap
(`roundBanCandVLossInf_sub_roundLoss_add_ban`) give, with the explicit positive constants
`roundBanTailNormCoeff`, `roundBanInfWeight`, `roundBanPowLipConst`, `roundBanTruncationConst`,
the bound
`roundBanCandVLossInf a g θ R s − roundLoss g θ (N + s + 1) (roundBanCandV (N + s + 1) a g θ R s) ≤
roundBanTruncationConst a g θ R s · roundK g θ ^ N`
(`roundBanCandVLossInf_sub_roundLoss_add_ban_le`).

`TwoRatesContinuousMarginal.lean` (namespace `SafeAgents.TwoRates.ContinuousStock`): evaluation of
the continuous-stock marginal integral. The negative powers of the count before and after the ban
are explicit exponentials (`count_rpow_before`, `count_rpow_after`), the integrand factors on each
side (`integrand_eq_before`, `integrand_eq_after`), the exponential identities at the ban hold
(`exp_neg_rateSum_ban`, `mul_exp_theta_ban`), the integrals over a prefix of the ban and over the
active tail are evaluated (`integral_integrand_before`, `integral_integrand_after`), giving that
the cumulative marginal value equals the constant price at the ban (`marginal_ban_eq_price`) and on
the initial ban is an explicit difference of two exponentials (`marginal_eq_before`).

`TwoRatesOptimalHorizonTruncation.lean` (namespace `SafeAgents.TwoRates`): geometric truncation for
the canonical optimal value and plan. On positive horizons the canonical optimal loss is monotone
in the horizon and converges to the explicit infinite-horizon optimal loss
(`monotone_roundOptimalLoss_succ_and_tendsto`). Beyond the first negative crossing (with
`s₀ = roundFirstBanCrossing`), the canonical optimal value equals the fixed-ban candidate at `s₀`,
so the merged fixed-ban estimate gives the same explicit geometric bound
(`roundOptimalLossInf_sub_roundOptimalLoss_add_firstBanCrossing_le`,
`roundOptimalLossInf_sub_roundOptimalLoss_le_geometric`, `dist_roundOptimalLoss_le_geometric`).
For every positive tolerance there is a finite-horizon plan that is exactly optimal on its horizon
and within that tolerance of the infinite-horizon optimum (`exists_epsilon_optimal_roundPlan`).

`TwoRatesGammaRange.lean` (namespace `SafeAgents.TwoRates`): the A–C range in discount factors and
in the ratio `ωH / ωr`. For `ζ, η, ωr > 0` and `q = 2^(ζβ) − 1 > 0` the discount-factor upper
inequality is equivalent to `ωH / ωr ≤ q/(ζ + η)` (`gamma_upper_range_iff_ratio_upper`), hence
the two forms of the A–C range agree (`gamma_range_iff_ratio_range`); positive strength gives the
positive denominator (`zero_lt_two_rpow_zeta_mul_beta_sub_one`,
`gamma_range_iff_ratio_range_of_pos`), and the range is nonempty exactly above the Section 7
threshold (`gamma_range_nonempty_iff`).

`TwoRatesSharpTruncation.lean` (namespace `SafeAgents.TwoRates`): sharp and uniform truncation
asymptotics of the canonical optimal value. The normalised gap of the infinite and finite
normalisation powers converges to the derivative term times the exact tail coefficient
(`tendsto_roundPeakDInf_rpow_sub_div_roundK_pow`); the exact canonical error divided by the
geometric tail is computed (`roundOptimalLossInf_sub_roundOptimalLoss_div_pow_add_firstBanCrossing`)
and its limit is the explicit positive constant `roundOptimalLossTruncationAsymptoticConst`
(`tendsto_roundOptimalLossInf_sub_div_roundK_pow_add_firstBanCrossing`,
`roundOptimalLossTruncationAsymptoticConst_pos`). A single explicit positive constant
`roundOptimalLossUniformTruncationConst` yields a geometric bound on every positive horizon,
including those before the first negative crossing
(`roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_geometric`,
`dist_roundOptimalLoss_le_uniform_geometric`,
`roundOptimalLossUniformTruncationConst_pos`).

`IndependentBitReleaseTime.lean` (namespace `SafeAgents.TwoRates`): the large-bit short-stay
release time as the unique global minimiser of the explicit short-stay objective. For
`expPairObjective C p D r t = C exp(p t) + D exp(−r t)` (`expPair_ratio_pos`,
`exp_expPairMinTime`, `expPair_critical`), the critical time `expPairMinTime` is the unique
global minimiser (`expPairObjective_lt_of_ne`, `expPairObjective_min`, `expPairObjective_eq_iff`);
specialised to the short-stay loss (`independentBitShortStayLoss_eq`), this gives the explicit
release time (`independentBitReleaseTime_eq_expPairMinTime`, `independentBitReleaseTime_pos`,
`independentBitShortStayLoss_min`, `independentBitShortStayLoss_lt_of_ne`,
`independentBitShortStayLoss_eq_iff`, `isLeast_range_independentBitShortStayLoss`) and its
rate form (`independentBitRateReleaseTime`, `independentBitRateReleaseTime_eq`,
`independentBitRateReleaseTime_pos`).

`RoughIndependentBitSoftWait.lean` (namespace `SafeAgents.TwoRates.RoughIndependentBitSoftWait`):
the one-shot soft-rule mean wait in the same explicit short-stay model. If `use` releases at once
and `hold` releases at the minimiser `T(b)`, the mean wait is `p(hold) T(b)` with a logistic formula
for a general two-action choice (`oneShotMeanWait_eq_sigmoid_mul`); in the independent-bit model it
depends on `b` through `independentBitSoftMeanWait_eq_sigmoid_mul`, lies strictly between `T(b)/2`
and `T(b)` (`independentBitSoftMeanWait_strict_bounds`), and is unbounded as `b` grows
(`independentBitSoftMeanWait_unbounded`). This is a one-shot calculation on the short-stay objective,
not a theorem about repeated choices or the full discrete stock metric.

`Trial/Power/Axioms/RoughIndependentBitRepeatedWait.lean` (namespace
`SafeAgents.TwoRates.RoughIndependentBitRepeatedWait`) adds two explicitly reduced repeated-choice
models: stationary hold-then-rechoose has `E_{n+1} = q(T + E_n)`, `E_n = q T geomSum q n` and limit
`qT/(1−q)` (`repeatedHoldMeanWait_eq_geomSum`, `tendsto_repeatedHoldMeanWait`), unbounded in `b`
for every fixed horizon and for the limit; finite-stock depletion sums the one-shot waits with
strict `S_n/2 < W_n < S_n` and quadratic bounds `s n²/4 < W_n < (B₀ + s) n²`
(`sequentialBitMeanWait_quadratic_bounds`, `sequentialBitMeanWait_unbounded`). The scope and the
remaining full path-dependent stock gap are in `notes/independent-bits-repeated-wait.md`. In both
models the chances are those of a one-shot choice. In the rule itself they depend on the robot's own
later choices, and then the wait is bounded for `β < η` (Section 8).

`Trial/Power/Axioms/RoughSoftWaitRecurrence.lean` (namespace
`SafeAgents.TwoRates.RoughSoftWaitRecurrence`) formalizes the five-field backward recurrence above
and proves the `β < η` bound with the explicit constant `2 + g` in place of the displayed `C`:
`releaseLoss_step_le`, `lossRatio_step_ge`, `meanWait_le_inv_softFixedLower_rpow`,
`meanWaitSup_le_softHoldBound_div`, and `meanWait_rate_independentBits_bounded`. Full scope and
formulas are in `notes/soft-wait-recurrence.md`. The `β > η` exponential scale, convergence and
path-space claims remain open.

`Trial/Power/Axioms/RoughSoftWaitObstruction.lean` (namespace
`SafeAgents.TwoRates.RoughSoftWaitObstruction`) proves the long-stay obstruction: under a uniform
contraction witness `0 < ρ < 1` with `g φ_s(X) ≤ ρ X` for all `X > 0`, the mean wait is unbounded
over finite bit counts and finite horizons (`exists_meanWait_gt_of_uniform_long`), via the iterated
large-bit limit (`tendsto_state_E`, `tendsto_limitR_of_uniform_long`). Scope and proof outline are
in `notes/soft-wait-obstruction.md`.

`TwoRatesBindingGain.lean` (namespace `SafeAgents.TwoRates`): a small later loss still makes a
promise pay. The one-stay promise sum is strictly positive whenever the promised continuation
count is strictly larger, with no ordering of `a` and `g` (`promiseSum_one_pos`); for constant
continuations a promise pays in `V_L` exactly when the later-loss difference is below the promise
sum (`waitHier_promise_pays_iff`); and for every finite-rate parameter tuple with `p₀ = 1` there
are positive continuation losses giving a strict `V_L` decrease and strict long-term-power
increase (`waitHier_exists_binding_gain_one`).

`TwoRatesPlanTruncation.lean` (namespace `SafeAgents.TwoRates`): geometric truncation bounds for
optimal plan coordinates. A coordinate-wise reciprocal-normalisation estimate
(`dist_mul_div_le_normalisation_gap`), the common coordinate weight `roundBanPlanWeight` and the
positive constant `roundBanPlanTruncationConst` give explicit geometric bounds for every in-horizon
coordinate of the fixed-ban candidate (`dist_roundBanCandV_add_ban_le`, `dist_roundBanCandV_le`)
and of the canonical optimal plan beyond the first negative crossing
(`dist_roundOptimalPlan_le`).

`TwoRatesPlanDynamics.lean` (namespace `SafeAgents.TwoRates`): plan-level dynamics and first-order
coordinate asymptotics. The canonical optimal ban is eventually constant at the first negative
crossing and hence convergent (`eventuallyEq_roundOptimalBan_firstBanCrossing`,
`tendsto_roundOptimalBan_firstBanCrossing`). With the explicit positive asymptotic constant
`roundBanPlanTruncationAsymptoticConst`, the exact coordinate differences are computed and divided
by the geometric tail (`roundBanCandV_sub_roundBanCandVInf_add_ban`,
`roundBanCandVInf_lt_roundBanCandV_add_ban`,
`roundBanCandV_sub_roundBanCandVInf_div_pow_add_ban`,
`tendsto_roundBanCandV_sub_roundBanCandVInf_div_pow_add_ban`), and the canonical optimal plan
satisfies the corresponding identities and limit
(`roundOptimalPlan_sub_roundOptimalPlanInf_add_firstBanCrossing`,
`roundOptimalPlanInf_lt_roundOptimalPlan_add_firstBanCrossing`,
`tendsto_roundOptimalPlan_sub_roundOptimalPlanInf_div_pow_add_firstBanCrossing`).

`TwoRatesContinuousCertificate.lean` (namespace `SafeAgents.TwoRates.ContinuousStock`): the global
marginal-price certificate for the continuous-stock plan. The marginal integrand is interval
integrable on each side (`intervalIntegrable_integrand_before`, `intervalIntegrable_integrand_after`),
the cumulative marginal value equals the price throughout the active tail
(`marginal_eq_price_after`), is strictly increasing before the ban
(`strictMonoOn_exp_sub_exp_of_exp_eq`, `strictMonoOn_marginal_before`) and strictly below the
price there (`marginal_lt_price_before`). The price bounds every nonnegative-date marginal value
(`marginal_le_price`) and is attained exactly from the initial ban onward (`marginal_eq_price_iff`,
`isLeast_ban_marginal_eq_price`); stock use is zero before the ban and positive from it on
(`use_eq_zero_of_lt_ban`, `use_pos_of_ban_le`, `use_pos_iff_ban_le`), so the price is attained
exactly where stock use is positive (`marginal_eq_price_iff_use_pos`,
`marginal_price_certificate`).

`TwoRatesReleaseWaitStrict.lean` (namespace `SafeAgents.TwoRates.AssetRelease`): strict global
optimality and uniqueness of the all-wait plan in the finite-horizon asset-release recursion.
Every feasible action list other than the all-wait list has strictly larger path cost
(`value_lt_pathCost_of_ne_replicate_wait`), the all-wait list strictly beats every other feasible
list of the same length (`pathCost_replicate_wait_lt_of_ne`), and hence is the unique minimiser
(`eq_replicate_wait_of_pathCost_le`), obtained by propagating the one-step strict wait-dominance
estimate through arbitrary feasible lists.

`ReciprocalGeomSum.lean` (namespace `SafeAgents.TwoRates`): quantitative reciprocal geometric
say-sum surplus. On the side with ratio at least one the linear summand gives
`K + r ≤ geomSum r (K + 1)` (`geomSum_ge_nat_add_of_one_le`), strictly for `r > 1` and `K ≥ 2`
(`geomSum_gt_nat_add_of_one_lt`); hence the larger of `geomSum r (K + 1)` and
`geomSum r⁻¹ (K + 1)` is at least `K + max r r⁻¹` (`geomSum_max_ge_nat_add_max`), strictly when
`r ≠ 1` and `K ≥ 2` (`geomSum_max_gt_nat_add_max_of_ne`), which in the two-rate ratios `a/g` and
`g/a` reads `K + max (a/g) (g/a) ≤ max (geomSum (a/g) (K + 1)) (geomSum (g/a) (K + 1))`
(`geomSum_ratio_max_ge_nat_add_max`).

`TwoRatesFixedStateExistence.lean` (namespace `SafeAgents.TwoRates`): existence of a fixed-state
least-loss plan, the construction missing from the certificate predicate. Clipping to the horizon
(`roundClip`) preserves feasibility and loss; the feasible set is cut out by the compact box
`roundFixedBox` and the closed step constraints `roundStepConstraints`
(`isCompact_roundFixedBox`, `isClosed_roundStepConstraints`, `isCompact_roundFixedCompactSet`), loss
is continuous on the positive orthant (`continuousOn_roundLoss_of_pos`) and blows up near zero
(`roundLossFloor`), so the extreme value theorem gives
`exists_roundLeastLossFrom_of_feasible_pos` and `exists_roundLeastLossFrom_of_feasible`: from any
feasible fixed-state plan a least-loss plan exists. The constant plan is feasible when
`0 < a ≤ 1`, `x > 0` and `K x ≤ R`, giving `exists_roundLeastLossFrom_of_large_stock`, and the
zero horizon is `exists_roundLeastLossFrom_zero`. Every feasible fixed-state problem therefore has
a recursively certified optimum (`exists_roundBellmanFrom_of_feasible`).

`TwoRatesBindingGainGeneral.lean` (namespace `SafeAgents.TwoRates`): binding gain for a general unit
volume and every positive horizon. For constant continuations and any unit volume `p₀ > 0` a
promise pays in `V_L` exactly when the later-loss difference is below the `K`-stay promise sum
(`waitHier_promise_pays_iff_gen`); every term of the promise sum is strictly positive when the
promised continuation count is strictly larger (`promiseSum_pos_of_waitCount_lt`); raising the
continuation count strictly lowers `V_L` and raises long-term power at every positive horizon
(`waitHier_binding_gain_of_lt_gen`, `waitHier_binding_gain_gen`,
`waitHier_exists_binding_gain_gen`, `waitHier_exists_binding_gain_small_loss_gen`).

`TwoRatesFixedStateFeasibility.lean` (namespace `SafeAgents.TwoRates`): sharp feasibility
boundaries for fixed-state round plans. The explicit two-level witness `roundTwoLevelPlan` has
total use `roundTotalUse_twoLevelPlan` and is feasible whenever
(`roundPlanFrom_twoLevelPlan`); a plan with initial count `x` and a later positive count has total
use strictly above `x` when `a < 1` (`roundPlanFrom_totalUse_gt`). Hence for `K ≥ 2` and `a < 1`
feasibility is exactly `0 < x ∧ x < R` (`exists_roundPlanFrom_ge_two_iff_of_lt_one`); for one round
or `a = 1` the boundary is non-strict `0 < x ∧ x ≤ R` (`exists_roundPlanFrom_one_iff`,
`exists_roundPlanFrom_iff_of_eq_one`), and the zero horizon is handled by
`exists_roundPlanFrom_zero_iff`. Feasibility is monotone in the stock bound
(`roundPlanFrom_mono_stock`) and the least-loss value is antitone in it
(`roundLeastLossFrom_loss_le_of_stock_le`).

`TwoRatesContinuousStatics.lean` (namespace `SafeAgents.TwoRates.ContinuousStock`): comparative
statics of the continuous-stock threshold. The marginal price is positive for positive parameters
(`price_pos`); writing `x = 1 + θ + ωr/A`, the initial ban is `log x/(x − 1)`
(`ban_eq_log_div_sub_one`), where `log x/(x − 1)` is strictly decreasing for `x > 1`
(`log_div_sub_one_strictAnti`); hence the initial ban is strictly decreasing in `A`, in `ωr` and
in `θ` (`ban_strictAnti_in_A`, `ban_strictAnti_in_ωr`, `ban_strictAnti_in_θ`).

`TwoRatesUniformStockTruncation.lean` (namespace `SafeAgents.TwoRates`): uniform stock-scale
truncation bounds. The canonical finite-horizon optimal loss has exact stock homogeneity
(`roundOptimalLoss_scale`), the truncation constants scale accordingly
(`roundBanTruncationConst_scale`, `roundOptimalLossUniformTruncationConst_scale`), and the uniform
constant is antitone in the stock (`roundOptimalLossUniformTruncationConst_le_of_stock_le`). Hence
a single geometric bound computed at a lower stock bound serves every larger stock
(`roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_geometric_of_stock_le`,
`dist_roundOptimalLoss_le_uniform_geometric_of_stock_le`); the error scales
(`roundOptimalLossInf_sub_roundOptimalLoss_scale`,
`roundOptimalLossInf_sub_roundOptimalLoss_div_scale`) and the relative truncation error is
independent of the stock scale (`roundOptimalLoss_relativeTruncation_eq_of_pos`,
`roundOptimalLoss_relativeTruncation_le_uniform_geometric`).

`TwoRatesFixedStateStructure.lean` (namespace `SafeAgents.TwoRates`): structure of least-loss plans
with a fixed initial count. The fixed-state feasible set is convex (`roundPlanFrom_roundMix`), so
strict convexity of the loss gives uniqueness through the terminal date
(`roundLeastLossFrom_unique`, `roundLeastLossFrom_lt_of_ne`, `roundLeastLossFrom_loss_eq_iff`,
`exists_roundLeastLossFrom_unique_of_feasible`). The feasible set and the least-loss property are
preserved by simultaneously scaling the initial count and stock bound
(`roundPlanFrom_roundScale`, `roundPlanFrom_of_roundScale`, `roundLeastLossFrom_roundScale`,
`roundLeastLossFrom_roundScale_iff`, `roundLeastLossFrom_loss_roundScale`), giving exact value
homogeneity and strict loss decrease along positive scaling rays
(`roundLeastLossFrom_loss_lt_of_one_lt_scale`). One-round
(`roundLoss_roundPlanFrom_one`, `roundLeastLossFrom_one_iff`) and two-round
(`roundFixedTwoNext`, `roundLoss_two_of_initial`, `roundLeastLossFrom_two`,
`roundLoss_roundFixedTwo`, `roundLeastLossFrom_two_date_one_eq`, `roundLeastLossFrom_two_loss_eq`)
closed forms are recorded.

`TwoRatesFixedStateRegimes.lean` (namespace `SafeAgents.TwoRates`): the two regimes of the two-round
fixed-state optimum. The largest feasible date-one count `roundFixedTwoNext` is the minimum of the
step bound `x/a` and the stock bound `(R − x)/(1 − a)`, which cross at `x = a·R`
(`roundFixedTwo_div_le_iff`, `roundFixedTwoNext_eq_div_of_le`,
`roundFixedTwoNext_eq_stock_div_of_ge`, `roundFixedTwoNext_eq_of_eq`); the tight constraint is
identified on each side (`roundFixedTwo_step_eq_of_le`, `roundFixedTwo_stock_eq_of_ge`,
`roundTotalUse_roundFixedTwo_lt_of_lt`, `roundFixedTwo_step_lt_of_gt`,
`roundFixedTwo_boundary_tight`), and the optimal two-round loss has closed forms in both regimes
(`roundLoss_roundFixedTwo_of_le`, `roundLoss_roundFixedTwo_of_ge`). Two numerical instances are
evaluated exactly (step-limited loss `9/4`, stock-limited loss `11/12`, with tight constraints).

`TwoRatesFixedStateValueConvexity.lean` (namespace `SafeAgents.TwoRates`): regularity of the
fixed-state least-loss value in the initial count. It defines `roundFixedStateValue`
(`roundFixedStateValue_eq`) and proves mixing convexity (`roundFixedStateValue_mix_le`) and strict
convexity (`roundFixedStateValue_mix_lt`) in the initial count, positivity
(`roundFixedStateValue_pos`), convexity and strict convexity on any convex feasible domain
(`convexOn_roundFixedStateValue_of_feasible`, `strictConvexOn_roundFixedStateValue_of_feasible`),
local Lipschitzness and continuity on open convex feasible domains
(`locallyLipschitzOn_roundFixedStateValue_of_feasible`,
`continuousOn_roundFixedStateValue_of_feasible`, `continuousAt_roundFixedStateValue_of_feasible`),
and continuity on `Ioo 0 R` for `a < 1` and `K ≥ 2`
(`continuousOn_roundFixedStateValue_Ioo_of_lt_one`).

`TwoRatesWorkedProbabilities.lean` (namespace `SafeAgents.TwoRates`): exact probabilities for the
two worked two-rates choices. A loss above two gives long-term power below `−1`
(`roundL_lt_neg_one_of_two_lt_loss`), a soft maximum below `−1` is negative
(`softMax_two_neg_of_lt_neg_one`), the worked Par weight vanishes for nonpositive parameter
(`workedPar_weight_eq_zero_of_nonpos`) and its penalty is one there
(`workedPar_penalty_eq_one_of_nonpos`), giving that the soft policy picks use
(`roundSoftPolicy_workedPar_use_of_softMax_nonpos`) and the worked Par, worked ban and worked
no-ban soft maxima are negative (`workedPar_softMax_roundChoice_neg_of_two_lt_loss`,
`workedBan_softMax_neg`, `workedNoBan_softMax_neg`), with exact closed forms for the use
probabilities (`worked_ban_use_probability`, `worked_noBan_use_probability`).

`TwoRatesFixedStateGrowing.lean` (namespace `SafeAgents.TwoRates`): fixed-state plans with a growing
count-discount factor `a ≥ 1`. The profile saturating every one-step constraint is
`roundDecayPlan` (`x / a^t`), with total use `roundTotalUse_roundDecayPlan` and feasibility
`roundPlanFrom_roundDecayPlan`. Every plan has total use at least `x / a^(K−1)`
(`roundPlanFrom_totalUse_ge_div_pow_of_one_le`), so on a positive horizon feasibility is exactly
`0 < x ∧ x / a^(K−1) ≤ R` (`exists_roundPlanFrom_iff_of_one_le`, `exists_roundPlanFrom_iff_of_one_lt`).
Whenever feasible, the decay profile is globally least-loss
(`roundLeastLossFrom_roundDecayPlan`, `roundLeastLossFrom_roundDecayPlan_of_one_le`,
`roundLeastLossFrom_eq_roundDecayPlan`, `roundLeastLossFrom_loss_eq_roundDecayPlan`), with explicit
two-round loss formulas (`roundLoss_roundDecayPlan_two`, `roundLoss_roundDecayPlan_two_eq`,
`roundLeastLossFrom_two_loss_eq_of_one_lt`).

`TwoRatesFixedStateBoundary.lean` (namespace `SafeAgents.TwoRates`): behaviour of the fixed-state
value at the feasibility boundary. On a positive horizon the value vanishes exactly outside the
feasible set (`roundFixedStateValue_eq_zero_iff_not_feasible`,
`roundFixedStateValue_eq_zero_iff_of_lt_one`); for two rounds the explicit regime formulas give
strict comparative statics in the initial count and in the stock bound
(`roundFixedStateValue_two_eq_of_le`, `roundFixedStateValue_two_eq_of_ge`,
`roundFixedStateValue_two_lt_of_lt_of_le`, `roundFixedStateValue_two_lt_of_stock_lt_of_ge`,
`roundFixedStateValue_two_eq_of_stock_le_of_le`) and divergence at the stock feasibility boundary
(`tendsto_roundFixedStateValue_two_nhdsLT`).

`TwoRatesAccountFiniteSharpness.lean` (namespace `SafeAgents.TwoRates.FiniteHeightAccount.Sharpness`):
sharpness of the finite-play account bounds. The canonical chain `constantPlay` attains
`horizonBound M R N` exactly (`constantPlay_account`) and no smaller `N`-edge bound suffices
(`horizonBound_le_of_forall_account_le`); for `0 ≤ R < 1` its accounts converge
(`tendsto_constantPlay_account`) and the contracting uniform bound `M/(1 − R)` is the least
constant valid for all chains and horizons (`mul_inv_le_of_forall_constantPlay_account_le`,
`mul_inv_le_of_forall_chain_account_le`).

`TwoRatesAccountComparison.lean` (namespace `SafeAgents.TwoRates`): comparison principles for the
step-by-step account. The account is monotone in every new increment when the step factors are
nonnegative (`accountAlong_le_of_increments_le`) and in every step factor when the original factors
and increments are nonnegative (`accountAlong_le_of_factors_le`), and a strict increase at one
increment with positive remaining weight makes the account strictly larger
(`accountAlong_lt_of_increments_lt`).

`TwoRatesFixedStateStockValue.lean` (namespace `SafeAgents.TwoRates`): the fixed-state least-loss
value as a function of the stock bound. Mixing feasible plans across stock bounds
(`roundPlanFrom_roundMix_stock`) gives value convexity in the stock
(`roundFixedStateValue_stock_mix_le`, `convexOn_roundFixedStateValue_stock_of_feasible`), and
enlarging the stock gives antitonicity (`roundFixedStateValue_le_of_stock_le`,
`antitoneOn_roundFixedStateValue_stock_of_feasible`); on open feasible stock domains the value is
locally Lipschitz and continuous (`locallyLipschitzOn_roundFixedStateValue_stock_of_feasible`,
`continuousOn_roundFixedStateValue_stock_of_feasible`,
`continuousAt_roundFixedStateValue_stock_of_feasible`), in particular on `Ioi (K x)` for `a < 1`
(`convexOn_roundFixedStateValue_stock_Ioi_of_lt_one`,
`antitoneOn_roundFixedStateValue_stock_Ioi_of_lt_one`,
`continuousOn_roundFixedStateValue_stock_Ioi_of_lt_one`).

`TwoRatesPlanScaleTruncation.lean` (namespace `SafeAgents.TwoRates`): stock-scale invariance of
optimal-plan truncation. The finite and infinite canonical optimal plan coordinates are linear in the
stock (`roundOptimalPlan_sub_roundOptimalPlanInf_scale`, `dist_roundOptimalPlan_scale`,
`dist_roundOptimalPlan_div_inf_scale`), the plan truncation constants and asymptotic constant scale
accordingly (`roundBanPlanTruncationConst_scale`,
`roundBanPlanTruncationAsymptoticConst_scale`), and the relative coordinate error is scale invariant
(`dist_roundOptimalPlan_div_inf_eq_of_pos`) and obeys a bound uniform over all positive stock levels
(`dist_roundOptimalPlan_div_inf_le_uniform_geometric_of_pos`).

`PlanHorizonMonotonicity.lean` (namespace `SafeAgents.TwoRates`): strict horizon monotonicity of
the canonical two-rates plan. Geometric-sum and peak monotonicity
(`geomSum_lt_of_pos_of_lt`, `roundPeakD_lt_of_horizon_lt`, `one_lt_roundPeakD_of_stable`,
`roundPeakD_lt_roundPeakDInf_of_stable`) and the explicit plan formulas
(`roundOptimalPlan_eq_cap`, `roundOptimalPlan_eq_stable`) give that each fixed date of the canonical
optimal plan is strictly decreasing as the horizon grows (`roundOptimalPlan_lt_of_horizon_lt`,
`roundOptimalPlan_le_of_horizon_le`, `roundOptimalPlan_succ_lt`), that the same holds for every
pair of least-loss plans (`leastLoss_roundPlan_lt_of_horizon_lt`), that every finite-horizon value
lies strictly above its infinite-horizon limit (`roundOptimalPlanInf_lt_roundOptimalPlan_of_lt`),
and hence that the absolute truncation error at a fixed date is strictly decreasing in the horizon
(`dist_roundOptimalPlan_lt_of_horizon_lt`).

`PlanValueMonotonicity.lean` (namespace `SafeAgents.TwoRates`): strict horizon dynamics of the
canonical ban and optimal value. For positive horizons `K < L` the canonical ban strictly lengthens
exactly when `K` has not yet passed the first negative crossing
(`roundOptimalBan_lt_of_horizon_lt_iff`), and is unchanged afterwards
(`roundOptimalBan_eq_of_horizon_le_of_crossing_lt`). The finite-horizon optimal loss is positive
(`roundOptimalLoss_pos`), the optimal long-term power strictly decreases with the horizon and lies
strictly above its infinite-horizon limit (`roundOptimalL_lt_of_horizon_lt`,
`roundOptimalL_anti_of_horizon_le`, `roundOptimalLInf_lt_roundOptimalL`,
`roundOptimalLInf_le_roundOptimalL`), and the optimal-loss truncation error, its relative version
and the optimal-power truncation error strictly decrease in the horizon
(`roundOptimalLossInf_sub_roundOptimalLoss_lt_of_horizon_lt`,
`dist_roundOptimalLoss_lt_of_horizon_lt`, `roundOptimalLoss_relativeTruncation_lt_of_horizon_lt`,
`dist_roundOptimalL_lt_of_horizon_lt`).

`TwoRatesFixedStateValueGeometry.lean` (namespace `SafeAgents.TwoRates`): endpoint geometry of the
fixed-state least-loss value. Whenever the maximal decay profile fits the stock bound (only
`0 < a` is required), it is least-loss and determines the value exactly
(`roundFixedStateValue_eq_roundLoss_roundDecayPlan`), and the date-zero term bounds it below by
`x^(-θ)` (`roundFixedStateValue_initial_rpow_neg_le`). For every positive horizon and stock, the
value is eventually exactly the decay-plan loss as the initial count tends to zero from above
(`eventually_roundFixedStateValue_eq_roundLoss_roundDecayPlan_of_nhdsGT_zero`) and diverges to
`+∞` (`tendsto_roundFixedStateValue_nhdsGT_zero`); for fixed positive `x` the decay profile is
eventually least-loss as `R → ∞` (`eventually_roundFixedStateValue_eq_roundLoss_roundDecayPlan_of_stock_atTop`)
and the value converges to its loss (`tendsto_roundFixedStateValue_stock_atTop`). In two rounds the
step plateau holds for every `a > 0`
(`roundFixedStateValue_two_eq_stepPlateau_of_le`) with large-stock limit `(1 + g a^θ) x^(-θ)`
(`tendsto_roundFixedStateValue_two_stock_atTop`).

`WorkedSharpTruncation.lean` (namespace `SafeAgents.TwoRates`): a worked rational instance of the
sharp truncation theorem at `a = 3/4`, `g = 1/16`, `θ = 1`, `R = 1`. Here `roundK = 1/4`
(`worked_roundK`), the first tail ratio is `1/2` (`worked_roundBanRho_zero`), the instance is in
the strict no-ban regime with first crossing zero (`worked_roundFirstBanCrossing`), the peak
normalisation is `7/6` (`worked_roundPeakDInf`) with finite-horizon form
`7/6 − (1/6) 4^(-N)` (`worked_roundPeakD`), the infinite-horizon optimal loss is `49/36`
(`worked_roundOptimalLossInf`) and the finite-horizon optimal loss is
`(7/6 − (1/6) 4^(-N))^2` (`worked_roundOptimalLoss`). The normalised truncation error equals
`7/18 − (1/36) 4^(-N)` (`worked_roundOptimalLoss_error_div`) and tends to `7/18`
(`tendsto_worked_roundOptimalLoss_error_div`), the asymptotic constant evaluates to `7/18`
(`worked_roundOptimalLossTruncationAsymptoticConst`), and `7/18` is sharp: every quotient is below
it and every smaller constant is exceeded on some horizon
(`worked_roundOptimalLossTruncationAsymptoticConst_sharp`).

`ContinuousStockQuadrature.lean` (namespace `SafeAgents.TwoRates.ContinuousStock`): quadrature and
stock conservation for the explicit piecewise-exponential continuous-stock plan. The count
factors into exponentials before the ban, after it, at time zero and at the end of the ban
(`count_eq_before_exp`, `count_eq_after_exp`, `count_zero`, `count_at_ban`), and the tail
decay rate is positive (`tailRate_pos`). The count and the stock-use rate are integrated exactly
on a ban prefix and on an active-tail interval (`integral_count_before`, `integral_count_after`,
`integral_use_before`, `integral_use_after`), are interval integrable on both pieces
(`intervalIntegrable_count_before`, `intervalIntegrable_count_after`,
`intervalIntegrable_use_before`, `intervalIntegrable_use_after`), and obey the conservation
identity `∫₀ᵘ use = A ∫₀ᵘ count + count 0 − count u` on the active tail and from time zero through
any date (`integral_use_after_conservation`, `integral_use_to_conservation_before`,
`integral_use_to_conservation_after`, `integral_use_to_conservation`), with the total count and
use quadratures from time zero (`integral_count_to_of_ban_le`, `integral_use_to_of_ban_le`).

`PlanUseStatics.lean` (namespace `SafeAgents.TwoRates`): stock-bound comparative statics of the
canonical plan's coordinates and dated use. Dated use is linear in a plan's scale
(`roundUse_roundScale`), the canonical plan has strictly positive counts inside the horizon
(`roundOptimalPlan_pos`) and dated use nonnegative there (`roundUse_roundOptimalPlan_nonneg`);
dated use of the canonical finite- and infinite-horizon plans is linear in the stock bound
(`roundUse_roundOptimalPlan_scale`, `roundUse_roundOptimalPlanInf_scale`), and a larger stock
strictly raises every in-horizon count of the canonical finite-horizon plan
(`roundOptimalPlan_lt_of_stock_lt`) and every coordinate of the canonical infinite-horizon plan
(`roundOptimalPlanInf_lt_of_stock_lt`).

`StockFixedStateStockStrict.lean` (namespace `SafeAgents.TwoRates`): exact stock monotonicity of
the fixed-state value. Mixing two least-loss plans that differ at some date gives strict
convexity of the value in the stock bound (`roundFixedStateValue_stock_mix_lt_of_ne`); once the
maximal decay profile fits, the value is on the plateau determined by its loss
(`roundFixedStateValue_stock_plateau_of_decayUse_le`); below that threshold it is strictly
decreasing in the stock whenever a least-loss plan exists
(`roundFixedStateValue_stock_lt_of_lt_decayUse`, `roundFixedStateValue_stock_lt_of_active`,
`roundFixedStateValue_stock_lt_of_active_of_lt_one`) and strictly antitone on the whole active
interval `(x, x / a^(K−1))` in the `a < 1`, `K ≥ 2` regime
(`strictAntiOn_roundFixedStateValue_stock_active_of_lt_one`).

`TwoRatesFixedStateMinimizer.lean` (namespace `SafeAgents.TwoRates`): the exact fixed-stock
minimiser of the two-round value at `θ = 1`. With `c = √(g (1 − a))` the stock-limited branch is
`x⁻¹ + c² / (R − x)`, whose square identity puts its unconstrained minimum at `R/(1 + c)` with
value `(1 + c)² / R` (`twoRoundStockLoss_sub_minimum`, `roundFixedStateValue_two_eq_stockLimited_inv`,
`twoRoundStockLoss_critical`); this lower bound holds on both branches
(`roundFixedStateValue_two_lower_bound`). If `a (1 + c) ≤ 1` the point `R/(1 + c)` is the global
minimiser on `(0, R)` (`roundFixedStateValue_two_isMinOn_critical`); otherwise the global
minimiser is the regime crossing `a R` (`roundFixedStateValue_two_isMinOn_cross`), with the
supporting brackets `twoRoundStockLoss_sub_stockLoss` and `twoRoundCrossBracket_nonneg`.

`FixedStateValueScale.lean` (namespace `SafeAgents.TwoRates`): scale and one-round formulas at
the level of the fixed-state value. Simultaneously scaling the stock bound and the fixed initial
count by `c > 0` scales the value by `c^(-θ)` (`roundFixedStateValue_roundScale`), scaling both by
a factor greater than one strictly decreases it (`roundFixedStateValue_lt_of_one_lt_scale`), and in
one round every feasible plan is optimal and the value is exactly `x^(-θ)`
(`roundFixedStateValue_one`).

`PlanSupportAndUseDynamics.lean` (namespace `SafeAgents.TwoRates`): active support and dated-use
dynamics of the canonical plan. On a positive horizon the dates with positive dated use are
exactly the interval `[roundOptimalBan, K − 1]` (`roundUse_roundOptimalPlan_support_eq_Icc`),
which is the singleton `{K − 1}` before the first negative crossing
(`roundUse_roundOptimalPlan_support_eq_singleton_of_cap`) and the interval `[s₀, K − 1]` after it
(`roundUse_roundOptimalPlan_support_eq_Icc_of_stable`). Its cardinality is `K − ban`
(`roundUse_roundOptimalPlan_support_card`) and `max 1 (K − s₀)`
(`roundUse_roundOptimalPlan_support_card_eq_max`), is nondecreasing in the horizon
(`roundUse_roundOptimalPlan_support_card_le`), and grows strictly between horizons `K < L`
exactly when `s₀ + 2 ≤ L` (`roundUse_roundOptimalPlan_support_card_lt_iff`,
`roundUse_roundOptimalPlan_support_card_succ_lt_iff`). Dated use is positive exactly on the
active dates (`roundUse_roundOptimalPlan_pos_iff`, `roundUse_roundOptimalPlan_pos_of_le`,
`roundUse_roundOptimalPlan_eq_zero_of_lt`), strictly increases in the stock bound on the support
(`roundUse_roundOptimalPlan_lt_of_stock_lt`), and every least-loss plan is the canonical plan
scaled by the stock ratio (`leastLoss_eq_scaled_roundOptimalPlan`). Supporting lemmas give the
peak comparisons and ban bounds (`one_le_roundPeakD`, `roundPeakD_eq_one_of_ge`,
`roundPeakD_cap_eq_one`, `one_lt_roundPeakDInf`, `one_sub_a_mul_roundBanRho_pos_of_firstCrossing`,
`one_sub_a_mul_roundK_pos`, `roundOptimalBan_le_pred`, `roundOptimalBan_lt_of_pos`).

`TwoRatesFixedStateGeneralMinimizer.lean` (namespace `SafeAgents.TwoRates`): the stock-limited
two-round loss for every `θ > 0`. Weighted-AM-GM gives the tangent bounds at `1` for `z ↦ z^θ`
and `z ↦ z^(−θ)` (`rpow_mul_one_sub_mul_le`, `rpow_mul_one_sub_mul_lt`,
`one_sub_mul_le_rpow_neg`, `one_sub_mul_lt_rpow_neg`, and the comparison forms
`rpow_neg_sub_ge`, `rpow_neg_sub_gt`). With `C = g (1−a)^θ` and `d = C^(1/(θ+1))`
(`twoRoundStockRoot`, `twoRoundStockCriticalPoint`), the unconstrained critical point `R/(1+d)`
lies in `(0, R)`, satisfies the critical-point equation and has the critical value
`(1+d)^(θ+1)/R^θ` (`twoRoundStockRoot_pos`, `twoRoundStockRoot_pow`,
`twoRoundStockCriticalPoint_pos`, `twoRoundStockCriticalPoint_lt`,
`twoRoundStockCriticalPoint_sub`, `twoRoundStockCriticalPoint_crit`,
`twoRoundStockCriticalPoint_value`). The stock-limited loss `x^(−θ) + C (R − x)^(−θ)` (with
`C = g(1−a)^θ`) is bounded below by the critical value
(`twoRoundStockLoss_rpow_lower_bound`, `twoRoundStockLoss_rpow_lower_bound_lt`), the coefficient
of its derivative on the right of the critical point is nonnegative
(`twoRoundStockCoef_nonneg`), and the loss is strictly monotone on `[R/(1+d), R)`
(`twoRoundStockLoss_rpow_monotoneOn`).

`TwoRatesFixedStateGeneralGlobal.lean` (namespace `SafeAgents.TwoRates`): the global fixed-stock
minimiser of the two-round value for general `θ > 0`. The stock-limited branch is the real-power
loss `x^(−θ) + g (1 − a)^θ (R − x)^(−θ)` (`roundFixedStateValue_two_eq_stockLimited_rpow`), whose
critical-point value is `(1 + d)^(θ+1) / R^θ` with `d = (g (1 − a)^θ)^(1/(θ+1))`
(`roundFixedStateValue_two_critical_rpow`). If `a (1 + d) ≤ 1` the unconstrained critical point is
the global minimiser on `(0, R)` (`roundFixedStateValue_two_isMinOn_critical_rpow`); otherwise the
regime crossing `a R` is the global minimiser (`roundFixedStateValue_two_isMinOn_cross_rpow`).

`ContinuousStockInfiniteHorizon.lean` (namespace `SafeAgents.TwoRates.ContinuousStock`):
infinite-horizon quadrature and conservation for the continuous-stock plan. The infinite-horizon
integrals of the normalised count and of stock use are `totalCountIntegral` and `totalUseIntegral`;
the count vanishes along the active tail (`tendsto_count_atTop`,
`tendsto_exp_neg_mul_sub_atTop`) and the finite-horizon integrals converge to the infinite-horizon
values (`tendsto_integral_count_to_atTop`, `tendsto_integral_use_to_atTop`). After the ban the
missing integrals are explicit geometric tails
(`totalCountIntegral_sub_integral_count_to`, `totalUseIntegral_sub_integral_use_to`), so every
finite active-tail horizon uses strictly less than the infinite-horizon stock integral
(`integral_use_to_lt_totalUseIntegral`); in the original rates the stock integral is
`1 + A (1 + θ) / ωr` (`totalUseIntegral_eq_one_add`) and infinite-horizon stock conservation is
`totalUseIntegral = A * totalCountIntegral + count 0` (`totalUseIntegral_conservation`).

`TwoRatesGeneralMinimizerGlobal.lean` (namespace `SafeAgents.TwoRates`): completion of the
general-`θ` fixed-stock minimiser. The stock-limited value is rewritten as the abstract real-power
loss (`roundFixedStateValue_two_eq_of_ge_rpow`), the critical point lies in the stock-limited
regime exactly under the stated threshold (`twoRoundStockCriticalPoint_regime_iff`), and the
critical value and crossing value are explicit (`roundFixedStateValue_two_critical_eq_rpow`,
`roundFixedStateValue_two_cross_value`). The critical value bounds the two-round value on all of
`(0, R)`, strictly away from the critical point
(`roundFixedStateValue_two_lower_bound_rpow`,
`roundFixedStateValue_two_lower_bound_lt_rpow`), with strict monotonicity of the stock-limited
loss (`twoRoundStockLoss_rpow_monotoneOn_lt`) and the step-limited comparisons against the crossing
(`roundFixedStateValue_two_step_ge_cross`, `roundFixedStateValue_two_step_lt_cross`,
`roundFixedStateValue_two_stock_ge_cross_rpow`, `roundFixedStateValue_two_stock_lt_cross_rpow`).
Minimiser uniqueness is recorded in both regimes
(`roundFixedStateValue_two_eq_critical_iff`, `roundFixedStateValue_two_eq_cross_iff`); the two
`IsMinOn` statements themselves are those of `TwoRatesFixedStateGeneralGlobal.lean` and are not
duplicated here.

`AccountFactorComparison.lean` (namespace `SafeAgents.TwoRates`): strict comparison of the
step-by-step accounts in their step factors. Suffix products are monotone in the factors when the
original factors are nonnegative (`accountWeight_le_of_factors_le`) and strictly increase when a
factor inside the interval is strictly increased while all original factors are positive
(`accountWeight_lt_of_factors_lt`); the account strictly increases when the changed factor belongs
to the suffix weight of a positive increment, no factor decreases and all increments are
nonnegative (`accountAlong_lt_of_factors_lt`). The two general-account recursions agree
(`playAccount_eq_accountAlong`), with the weak and strict comparisons in the `playAccount`
formulation (`playAccount_le_of_factors_le`, `playAccount_lt_of_factors_lt`).

`PlanUseHorizonMonotonicity.lean` (namespace `SafeAgents.TwoRates`): horizon monotonicity of dated
use. Exact formulas give dated use at the terminal date, before the first crossing, at the first
active date after the crossing and strictly after it, for both the finite and infinite canonical
plans (`roundUse_roundOptimalPlan_of_succ_eq`, `roundUse_roundOptimalPlan_cap_terminal`,
`roundUse_roundOptimalPlan_at_firstCrossing`, `roundUse_roundOptimalPlan_of_tail`,
`roundUse_roundOptimalPlanInf_at_firstCrossing`, `roundUse_roundOptimalPlanInf_of_tail`). If `t`
is active in the shorter horizon then its dated use is strictly smaller on every longer horizon
(`roundUse_roundOptimalPlan_lt_of_horizon_lt`, `roundUse_roundOptimalPlan_succ_lt`), assembled
from the terminal and stable-tail cases (`roundUse_roundOptimalPlan_lt_of_horizon_lt_of_terminal`,
`roundUse_roundOptimalPlan_lt_of_horizon_lt_of_stable`); finite-horizon dated use is strictly above
its infinite-horizon limit on the active dates and weakly above it everywhere
(`roundUse_roundOptimalPlanInf_lt_of_active`, `roundUse_roundOptimalPlanInf_le_of_lt`,
`roundUse_roundOptimalPlanInf_lt_of_terminal`, `roundUse_roundOptimalPlanInf_lt_of_stable`), and
the dated-use truncation error strictly decreases with the horizon
(`dist_roundUse_roundOptimalPlan_lt_of_horizon_lt`).

`PlanUseDynamics.lean` (namespace `SafeAgents.TwoRates`): sharp first-order geometric truncation
asymptotics of dated use. With `roundUseTruncationAsymptoticConst` the difference of the adjacent
coordinate asymptotic constants, the dated-use error divided by `roundK ^ N` along horizons
`N + s₀ + 1` converges to that constant
(`tendsto_roundUse_roundOptimalPlan_sub_roundOptimalPlanInf_div_pow_add_firstBanCrossing`); the
file also records the exact tail recurrences for dated use of the finite and infinite plans
(`roundUse_roundOptimalPlan_succ_eq_tail`, `roundUse_roundOptimalPlanInf_succ_eq_tail`,
`roundUse_roundOptimalPlan_mul_roundPeakD_eq_of_stable`), the positivity and vanishing criteria for
the dated-use asymptotic constant (`roundUseTruncationAsymptoticConst_pos_of_active`,
`roundUseTruncationAsymptoticConst_eq_zero_of_lt`, `roundBanPlanWeight_sub_a_succ_pos`,
`roundBanPlanWeight_sub_a_succ_eq_zero_of_lt`).

`TwoRoundMinimizerStatics.lean` (namespace `SafeAgents.TwoRates`): comparative statics of the
explicit two-round fixed-stock minimiser. The minimiser and its value are defined piecewise by the
regime condition (`twoRoundMinimizer`, `twoRoundMinimumValue`), which is independent of the stock
`R`; they realise the fixed-state value (`twoRoundMinimizer_isMinOn`,
`roundFixedStateValue_two_minimizer`), lie in `(0, R)` and scale linearly with `R`
(`twoRoundMinimizer_pos`, `twoRoundMinimizer_lt_stock`, `twoRoundMinimizer_scale`), and are strictly
increasing in the stock (`twoRoundMinimizer_lt_of_stock_lt`,
`twoRoundMinimumValue_lt_of_stock_lt`). The minimiser strictly decreases in `a`
(`twoRoundMinimizer_lt_of_a_lt`), is monotone in `g` and strictly increases inside the critical
regime (`twoRoundMinimizer_le_of_g_le`, `twoRoundMinimizer_lt_of_g_lt_of_critical`), while the
critical value, the crossing value and the minimum value strictly increase in `g`
(`twoRoundCriticalValue_lt_of_g_lt`, `twoRoundCrossValue_lt_of_g_lt`,
`twoRoundMinimumValue_lt_of_g_lt`), with the root comparisons `twoRoundStockRoot_le_of_le`,
`twoRoundStockRoot_lt_of_lt`, `twoRoundStockRoot_lt_of_a_lt`, `twoRoundStockRoot_lt_of_g_lt`,
`twoRoundStockRoot_le_of_g_le`.

`PlanTruncationSharpness.lean` (namespace `SafeAgents.TwoRates`): sharpness of the plan-coordinate
truncation asymptotic constant as a lower bound. Every finite-horizon normalised coordinate error
of a fixed-ban plan is strictly larger than its asymptotic constant
(`roundBanPlanTruncationAsymptoticConst_lt_error_div`), and a constant bounds every normalised
error from below exactly when it is at most the asymptotic constant
(`roundBanPlanTruncationAsymptoticConst_le_iff_forall_le`); the asymptotic constant is strictly
smaller than the geometric upper-bound constant
(`roundBanPlanTruncationAsymptoticConst_lt_truncationConst`).

`PlanHorizonComparison.lean` (namespace `SafeAgents.TwoRates`): exact common-date comparisons of
canonical plans across horizons. On stable horizons the coordinate normalisation and ratio laws
(`roundOptimalPlan_mul_roundPeakD_eq_of_stable`,
`roundOptimalPlan_div_roundOptimalPlan_eq_of_stable`) carry all horizon change in `roundPeakD`;
at dates before the shorter ban dated use agrees across horizons
(`roundUse_roundOptimalPlan_eq_of_horizon_lt_of_lt_optimalBan`), dated use is weakly decreasing
with the horizon (`roundUse_roundOptimalPlan_le_of_horizon_lt`), strictly decreasing exactly on the
shorter plan's active support (`roundUse_roundOptimalPlan_lt_of_horizon_lt_iff`) and equal exactly
before the shorter ban (`roundUse_roundOptimalPlan_eq_of_horizon_lt_iff`); the active support and
its cardinality are independent of the positive stock bound
(`roundUse_roundOptimalPlan_support_eq_of_stock`,
`roundUse_roundOptimalPlan_support_card_eq_of_stock`).

`TwoRoundMinimizerStockStatics.lean` (namespace `SafeAgents.TwoRates.StockStatics`): stock
comparative statics of the packaged two-round minimiser. The minimiser and the minimum value
(`twoRoundMinimizer`, `twoRoundMinimumValue`) are feasible and globally optimal
(`twoRoundMinimizer_mem`, `twoRoundMinimizer_isMinOn`), characterise the fixed-state value
(`roundFixedStateValue_two_eq_twoRoundMinimumValue_iff`), are homogeneous of degree one and of
degree `−θ` in the stock bound (`twoRoundMinimizer_scale`, `twoRoundMinimumValue_scale`,
`twoRoundStockCriticalPoint_scale`), and strictly increase with the stock
(`twoRoundStockCriticalPoint_lt_of_stock_lt`, `twoRoundMinimizer_lt_of_stock_lt`,
`twoRoundCriticalValue_lt_of_stock_lt`, `twoRoundCrossValue_lt_of_stock_lt`,
`twoRoundMinimumValue_lt_of_stock_lt`).

`PlanCumulativeUse.lean` (namespace `SafeAgents.TwoRates`): cumulative stock use across horizons.
With `roundPrefixUse` the sum of dated use over the first `n` dates, prefix use over a horizon is
the total use (`roundPrefixUse_eq_roundTotalUse`) and a canonical plan uses the whole stock over its
own horizon (`roundPrefixUse_roundOptimalPlan_self`). Lengthening the horizon weakly decreases every
common prefix (`roundPrefixUse_le_of_horizon_lt`); the longer-horizon prefix is strictly smaller
exactly when the prefix contains a date at or after the shorter ban
(`roundPrefixUse_lt_of_horizon_lt_iff`), and equals it exactly before the shorter ban
(`roundPrefixUse_eq_of_horizon_lt_iff`). Splitting at a date (`roundPrefixUse_add_sum_Ico`) shows
that during the shorter horizon the longer plan uses strictly less than the whole stock
(`roundPrefixUse_lt_stock_of_horizon_lt`), the stock left over is exactly its use on the additional
dates (`roundStock_sub_roundPrefixUse_eq_sum_Ico`,
`roundSum_Ico_roundUse_roundOptimalPlan_pos_of_horizon_lt`), and the prefix truncation error
`roundPrefixUseTruncationError` is nonnegative, weakly decreasing with the horizon and strictly
decreasing exactly when the prefix contains an active date of the shorter plan
(`roundPrefixUseTruncationError_nonneg`, `roundPrefixUseTruncationError_le_of_horizon_lt`,
`roundPrefixUseTruncationError_lt_of_horizon_lt_iff`).

`PlanCumulativeStockStatics.lean` (namespace `SafeAgents.TwoRates`): stock statics of cumulative
canonical-plan use. Prefix use and the prefix truncation error scale linearly in the stock bound
(`roundPrefixUse_roundOptimalPlan_scale`, `roundPrefixUse_roundOptimalPlanInf_scale`,
`roundPrefixUseTruncationError_scale`); before the canonical ban every prefix use and every
finite-minus-infinite prefix truncation error vanishes, and after it the prefix use is positive
(`roundPrefixUse_roundOptimalPlan_eq_zero_of_le_optimalBan`,
`roundPrefixUse_roundOptimalPlan_pos_of_optimalBan_lt`); increasing the stock strictly increases a
finite prefix exactly when the prefix contains an active date
(`roundPrefixUse_lt_of_stock_lt_iff`), and the prefix truncation error is positive and strictly
increased by a stock increase exactly under the same condition
(`roundPrefixUseTruncationError_pos_iff`, `roundPrefixUseTruncationError_lt_of_stock_lt_iff`).

`UniformBoxTruncation.lean` (namespace `SafeAgents.TwoRates.UniformBox`): a uniform truncation
bound on the explicit box `a ∈ [1/2, 3/4]` with `g = 1/16`, `θ = 1`, `R = 1`. On the whole box the
geometric ratio is `1/4` (`roundK_eq`), the first negative crossing is zero
(`roundFirstBanCrossing_eq_zero`), the no-ban first ratio is at most `1/2`
(`roundC0_le_half`), and the infinite and finite optimal losses are the squares of their
normalisations (`roundOptimalLossInf_eq_sq`, `roundOptimalLoss_eq_sq`) with the explicit
normalisation gap (`roundDInf_sub_roundD_eq`, `roundDInf_eq`). Hence one bound `(1/4)^N` works for
every `a` in the box on horizon `N + 1`
(`roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_box`), with the geometric horizon form
`4 (1/4)^K` (`roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_box_geometric`) and the
absolute-distance form (`dist_roundOptimalLoss_le_uniform_box_geometric`).

`PlanSupportDiscountStatics.lean` (namespace `SafeAgents.TwoRates`): discount statics of the
canonical active support. Increasing the discount (`g ≤ h < 1`) moves the canonical ban later and
contains the active support in the smaller-discount one
(`roundUse_roundOptimalPlan_support_subset_of_discount_le`), strictly when the ban moves strictly
(`roundUse_roundOptimalPlan_support_ssubset_of_optimalBan_lt`); the support cardinality is antitone
in the discount and strictly smaller exactly under the same strict ban condition
(`roundUse_roundOptimalPlan_support_card_le_of_discount_le`,
`roundUse_roundOptimalPlan_support_card_lt_of_optimalBan_lt`,
`roundUse_roundOptimalPlan_support_card_lt_iff_of_discount`), with the rational example at
discounts `4/5` and `9/10` in five rounds
(`roundUse_roundOptimalPlan_support_card_discount_lt_example`).

`WorkedSharpTruncationFifteenSixteenths.lean` (namespace `SafeAgents.TwoRates.WorkedFifteenSixteenths`):
a second rational worked instance of sharp plan truncation, at `a = 15/16`, `g = 1/16`,
`θ = 1`, `R = 1`. The geometric ratio is `1/4` (`fifteenSixteenths_roundK`), the instance is in
the no-ban regime with first crossing zero (`fifteenSixteenths_roundBanRho_zero`,
`fifteenSixteenths_roundFirstBanCrossing`), the peak normalisation is explicit
(`fifteenSixteenths_roundPeakDInf`, `fifteenSixteenths_roundPeakD`), the infinite and finite
optimal losses are explicit (`fifteenSixteenths_roundOptimalLossInf`,
`fifteenSixteenths_roundOptimalLoss`), the normalised truncation error has the closed form
`fifteenSixteenths_roundOptimalLoss_error_div` with limit
`fifteenSixteenths_roundOptimalLossTruncationAsymptoticConst`,
`tendsto_fifteenSixteenths_roundOptimalLoss_error_div`, and the asymptotic constant `13/72` is
sharp (`fifteenSixteenths_roundOptimalLossTruncationAsymptoticConst_sharp`).

`PlanCumulativeDiscountStatics.lean` (namespace `SafeAgents.TwoRates.CumulativeDiscountExample`):
cumulative stock use across two discount parameters on a rational three-round slice (`a = 3/4`,
`θ = 1`, `R = 1`, discounts `1/16` and `1/4`). Both are in the no-ban regime with explicit ban,
peaks and prefix uses (`roundK_one_quarter`, `roundBanRho_zero_one_quarter`,
`roundFirstBanCrossing_one_quarter`, `roundOptimalBan_low`, `roundOptimalBan_high`,
`roundPeakD_low_three`, `roundPeakD_high_three`, the `roundPrefixUse_{low,high}_{one,two,three}`
evaluations), and every proper nonempty prefix uses strictly less stock at the larger discount
while both plans consume the whole stock over all three rounds
(`roundPrefixUse_discount_lt_example`).

`UniformNoBanBox.lean` (namespace `SafeAgents.TwoRates.UniformNoBanBox`): a uniform truncation
bound throughout the strict no-ban regime at `θ = 1`, `R = 1`. For `0 < a < 1` and `0 < g ≤ 1/16`
with `a + g a² < 1`, the geometric ratio satisfies `roundK ≤ 1/4`
(`roundK_mul_self`, `roundK_le_quarter`), the first crossing is zero
(`lt_one_of_strict_noBan`, `roundFirstBanCrossing_eq_zero`), the tail multiplier is at most `1/4`
(`roundC0_mul_self`, `tailMultiplier_mul_self`, `tailMultiplier_le_quarter`), the optimal losses
are squares of their normalisations (`roundOptimalLossInf_eq_sq`, `roundOptimalLoss_eq_sq`,
`roundDInf_sub_roundD_eq`, `roundDInf_eq`), and the bound `(1/4)^N` on horizon `N + 1` holds for
every parameter in the no-ban region
(`roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_noBan_box`), with the horizon form and the
absolute-distance form (`roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_noBan_box_geometric`,
`dist_roundOptimalLoss_le_uniform_noBan_box_geometric`).

`PlanHorizonGrowth.lean` (namespace `SafeAgents.TwoRates`): exact one-step horizon growth of the
canonical plan. Before the first negative crossing the canonical ban increases by exactly one per
step and afterwards stays fixed (`roundOptimalBan_succ_eq_add_one_of_le`,
`roundOptimalBan_succ_eq_of_crossing_lt`, `roundOptimalBan_succ_eq_add_one_iff`), so on
pre-crossing horizons it grows additively (`roundOptimalBan_eq_add_sub_of_le_of_le_succ`). The
active support follows the matching exact recurrence: the singleton terminal date before the
crossing (`roundUse_roundOptimalPlan_support_succ_eq_singleton_of_le`), insertion of the new
terminal date afterwards (`roundUse_roundOptimalPlan_support_succ_eq_insert_of_crossing_lt`,
`roundUse_roundOptimalPlan_support_succ_eq`), with cardinality unchanged through the crossing step
and increasing by one at every later step (`roundUse_roundOptimalPlan_support_card_succ_eq`).

`TwoRoundMinimumValueAStatics.lean` (namespace `SafeAgents.TwoRates`): the two-round minimum value
and its count-discount statics. The fixed-state value is bounded by the loss of every feasible plan
with the same initial state (`roundFixedStateValue_le_roundLoss_of_plan`); minimising the fixed-state
value over the initial count at two rounds gives exactly the canonical optimal loss
(`twoRoundMinimumValue_eq_roundOptimalLoss`), and the explicit two-round minimum value strictly
decreases in the count discount `a`, including across a change of minimiser regime
(`twoRoundMinimumValue_lt_of_a_lt`).

`WaitWeightGapAudit.lean` (namespace `SafeAgents.TwoRates.WaitWeightGapAudit`): scaling and
order-free bounds for `waitWeight`. Multiplying both rates by `R` multiplies the `K`-th wait weight
by `R^K` (`waitWeight_scale`); the wait weight is jointly monotone in the two rates
(`waitWeight_mono`) and at a positive index strictly increases in either rate while the other
changes weakly (`waitWeight_lt_of_a_lt`, `waitWeight_lt_of_g_lt`); it obeys the max-rate bound
`R^K waitWeight a g K ≤ (K + 1) (max a g R)^K` (`waitWeight_R_le_max`), and if both rates are
nonnegative and `max a g R < 1` then `R^K waitWeight a g K → 0`
(`waitWeight_R_tendsto_zero_of_max_mul_lt_one`).

`WaitWeightSecondOrder.lean` (namespace `SafeAgents.TwoRates.WaitWeightSecondOrder`): the
second-order recurrence for wait weights, with characteristic roots `a` and `g`
(`waitWeight_succ_succ`), and the uniqueness theorem that this recurrence together with its first
two values determines the wait-weight sequence (`eq_waitWeight_of_succ_succ`).

`WaitWeightMinMax.lean` (namespace `SafeAgents.TwoRates.WaitWeightMinMax`): min–max envelopes for
wait weights. Any common nonnegative lower rate gives a termwise lower bound
(`waitWeight_ge_of_ge`), hence the order-free sandwich
`(K + 1) min(a,g)^K ≤ waitWeight a g K ≤ (K + 1) max(a,g)^K`
(`waitWeight_min_le`, `waitWeight_min_max_sandwich`); at a positive index distinct rates make both
bounds strict (`waitWeight_min_lt_of_ne`, `waitWeight_lt_max_of_ne`,
`waitWeight_strict_min_max_sandwich_of_ne`).

`WorkedSharpTruncationEightNinths.lean` (namespace `SafeAgents.TwoRates.WorkedEightNinths`): a
third rational worked instance of sharp plan truncation, at `a = 8/9`, `g = 1/16`, `θ = 1`,
`R = 1`. The geometric ratio is `1/4` (`eightNinths_roundK`), the tail ratio `3/4`
(`eightNinths_roundBanRho_zero`), the instance is in the no-ban regime
(`eightNinths_roundFirstBanCrossing`), the peak normalisations are `10/9`
(`eightNinths_roundPeakDInf`) and `10/9 − (1/9) 4^(−N)` (`eightNinths_roundPeakD`), the infinite
and finite optimal losses are `100/81` and `(10/9 − (1/9) 4^(−N))^2`
(`eightNinths_roundOptimalLossInf`, `eightNinths_roundOptimalLoss`), and the normalised truncation
error equals `20/81 − (1/81) 4^(−N)` (`eightNinths_roundOptimalLoss_error_div`), tends to `20/81`
(`tendsto_eightNinths_roundOptimalLoss_error_div`), which is the evaluated general asymptotic
constant (`eightNinths_roundOptimalLossTruncationAsymptoticConst`) and is sharp
(`eightNinths_roundOptimalLossTruncationAsymptoticConst_sharp`).

`WaitWeightCasoratian.lean` (namespace `SafeAgents.TwoRates.WaitWeightCasoratian`): the exact
Casoratian of the wait-weight recurrence,
`w(K+1)^2 − w(K) w(K+2) = (a g)^(K+1)` for all real `a, g` (`waitWeight_casoratian`), via the
merged second-order recurrence `waitWeight_succ_succ`; for nonnegative rates this is the
log-concavity inequality (`waitWeight_mul_add_two_le_sq`) and for positive rates it is strict at
every index (`waitWeight_mul_add_two_lt_sq`).

`PlanCumulativeGainStatics.lean` (namespace `SafeAgents.TwoRates.CumulativeGainExample`):
cumulative stock use across two gain parameters on a three-round rational slice. The larger-gain
canonical plan has zero optimal ban (`roundOptimalBan_highGain`), explicit peak and prefix uses
(`roundPeakD_highGain_three`, the `roundPrefixUse_highGain_{one,two,three}` evaluations), and every
proper nonempty prefix uses strictly less stock at the larger gain while both plans consume the
whole stock over all three rounds (`roundPrefixUse_gain_lt_example`).

`WaitWeightDecomposition.lean` (namespace `SafeAgents.TwoRates.WaitWeightDecomposition`): the exact
two-block decomposition of a wait weight at an arbitrary split,
`w(m+n+1) = a^(n+1) w(m) + g^(m+1) w(n)` for all real `a, g` and naturals `m, n`
(`waitWeight_add_add_one`), and its symmetric odd-index factorisation
`w(2K+1) = (a^(K+1) + g^(K+1)) w(K)` (`waitWeight_two_mul_add_one`).

`TwoRatesFixedStateValueNotMonotone.lean` (namespace `SafeAgents.TwoRates`): an explicit
counterexample to global monotonicity of the fixed-stock two-round value in the initial count. At
`a = 1/2`, `R = 2`, `g = 1/4`, `θ = 1` the values at `x = 1/2`, `3/2`, `7/4` are `9/4`, `11/12`,
`15/14` (`roundFixedStateValue_two_stepLimited_half_value`,
`roundFixedStateValue_two_stockLimited_threeHalves_value`,
`roundFixedStateValue_two_stockLimited_sevenQuarters_value`), so the value strictly increases
between `3/2` and `7/4` (`roundFixedStateValue_two_stockLimited_explicit_increase`); hence the value
on `(0, 2)` is neither monotone nor antitone
(`not_monotoneOn_roundFixedStateValue_two_fixed_stock`,
`not_antitoneOn_roundFixedStateValue_two_fixed_stock`).

`UniformBanBox.lean` (namespace `SafeAgents.TwoRates.UniformBanBox`): a uniform truncation bound on
a compact strict-ban box (`a ∈ [3/4, 4/5]`, `g = 1/2`, `θ = 1`, `R = 1`). On this slice the
geometric ratio has square `1/2` and lies between `1/2` and `3/4` (`roundK_mul_self`,
`roundK_bounds`), the first negative crossing is always index one (`roundBanD_zero_pos`,
`roundBanD_one_neg`, `roundFirstBanCrossing_eq_one`), so every horizon `K ≥ 2` is strictly banning
(`strictBan_of_mem_box`, `roundOptimalBan_eq_one`), and the first tail ratio, peaks and truncation
constants are explicitly bounded (`roundBanRho_one_bounds`, `roundPeakDInf_one_le_two`,
`roundBanInfWeight_one_le_four`, `roundBanTailNormCoeff_one_le_one`,
`roundBanTruncationConst_one_le_twelve`); hence one uniform bound holds for the canonical optimal
loss on every horizon `K ≥ 2` and every `a` in the box
(`roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_strictBan_box`,
`dist_roundOptimalLoss_le_uniform_strictBan_box`).

`TwoRatesThetaStatics.lean` (namespace `SafeAgents.TwoRates`): `θ`-comparative statics on
small-stock round problems. For `a ≤ 1`, every count of a feasible round plan is bounded by its
total use and hence by the stock bound (`roundPlan_zero_le_totalUse`,
`roundPlan_count_le_totalUse`, `roundPlan_count_le_stock`), and if the stock is at most one,
increasing `θ` increases every term `V t ^ (−θ)` (`roundPlan_zero_lt_one_of_stock_le_one`).
Consequently the round loss is monotone in `θ`
(`roundLoss_le_of_theta_le_of_stock_le_one`, `roundLoss_lt_of_theta_lt_of_stock_le_one`), and so
are the least-loss and canonical optimal losses
(`roundLeastLoss_loss_le_of_theta_le_of_stock_le_one`,
`roundLeastLoss_loss_lt_of_theta_lt_of_stock_le_one`,
`roundOptimalLoss_le_of_theta_le_of_stock_le_one`,
`roundOptimalLoss_lt_of_theta_lt_of_stock_le_one`) and the two-round minimum value
(`twoRoundMinimumValue_le_of_theta_le_of_stock_le_one`,
`twoRoundMinimumValue_lt_of_theta_lt_of_stock_le_one`), with no ban/no-ban or critical/crossing
regime hypothesis.

`UniformDiscountStockTruncation.lean` (namespace `SafeAgents.TwoRates.NoBanDiscountStock`): uniform
no-ban truncation with varying discount and stock. At zero ban the prefix weight is one for every
exponent, the tail weight and infinite peak normalisation have closed forms, the first crossing is
zero in the strict no-ban regime and the optimal losses have closed forms
(`roundBanPrefixWeight_zero_eq_one`, `roundBanTailWeight_zero_eq`,
`roundPeakDInf_zero_eq`, `roundFirstBanCrossing_eq_zero_of_strict_noBan`,
`roundOptimalLossInf_eq_rpow_of_strict_noBan`, `roundOptimalLoss_eq_rpow_of_strict_noBan`,
`roundOptimalLossInf_sub_roundOptimalLoss_eq_of_strict_noBan`). On a box where the discount, gain,
exponent and stock all vary (`strict_noBan_of_mem_box`) with `roundK ≤ 1/4`
(`roundK_le_quarter_of_discount_mem`), `roundC0 ≤ 1` (`roundC0_le_one_of_mem_box`) and tail
multiplier at most `1/2` (`tailMultiplier_le_half_of_mem_box`),
`roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_discountStock_box` gives one explicit
geometric truncation bound uniform over the whole box.

`WaitWeightRatioAudit.lean` (namespace `SafeAgents.TwoRates.WaitWeightRatioAudit`): exact one-step
residuals and successive ratios of the wait weights. With no sign hypothesis
`w(K+1) - max a g * w K = (min a g)^(K+1)` (`waitWeight_sub_max_mul`); for nonnegative rates the
larger rate times a wait weight is at most the next wait weight (`max_mul_waitWeight_le`), strictly
so for positive rates (`max_mul_waitWeight_lt`). The residual divided by the current wait weight is
the exact ratio defect (`waitWeight_succ_div_sub_max`), so every successive ratio exceeds `max a g`
(`max_lt_waitWeight_succ_div`) and the ratios strictly decrease (`waitWeight_succ_div_lt`).

`AccountScaleComparison.lean` (namespace `SafeAgents.TwoRates`): gauge scaling of step-by-step
accounts. Scaling every step factor by `c` and the increment at time `n` by `c^n` scales the suffix
weight by `c^(N-k)` and both the `accountAlong` and `playAccount` accounts by `c^N`
(`accountWeight_scale`, `accountAlong_scale`, `playAccount_scale`); positive increments make the
account positive (`accountAlong_pos_of_pos`), and the scaled accounts compare weakly, and strictly at
positive horizon, according to the gauge parameter (`accountAlong_scale_le_of_le`,
`accountAlong_scale_lt_of_lt`, `playAccount_scale_lt_of_lt`).

`TwoRoundBoundaryDerivatives.lean` (namespace `SafeAgents.TwoRates`): the two-round minimiser at a
regime boundary `a * (1 + d) = 1`. The critical denominator is `1/a`, the critical point coincides
with the crossing point `a * R` and the packaged minimiser equals `a * R` there
(`boundary_one_add_twoRoundStockRoot_eq_div`, `boundary_criticalPoint_eq_cross`,
`twoRoundMinimizer_eq_cross_at_boundary`); the critical root `x ↦ twoRoundStockRoot θ (x * (1-a)^θ)`
has derivative `twoRoundStockRoot θ (g * (1-a)^θ) / ((θ+1) * g)` at `g`
(`hasDerivAt_twoRoundStockRoot_mul_rpow`).

`WorkedGeneralThetaMinimiser.lean` (namespace `SafeAgents.TwoRates.WorkedThetaThree`): two worked
`θ = 3` instances of the general minimiser. At `a = 1/2`, `g = 8/81`, `θ = 3`, `R = 1` the critical
regime holds strictly and the minimiser is `3/4`, with minimum value and canonical two-round optimal
loss `256/81` (`twoRoundStockRoot_three_oneOverEightyOne`, `critical_C`, `critical_root`,
`critical_condition`, `critical_point`, `critical_value`, `critical_isMinOn`, `critical_eq_iff`,
`critical_minimiser`, `critical_minimumValue`, `critical_roundOptimalLoss`); at `a = 4/5`,
`g = 125/81` the crossing regime holds, the minimiser is `4/5` with value `18125/5184`, and the
universal lower bound is strict there (`cross_C`, `cross_root`, `cross_condition`,
`cross_not_condition`, `cross_value`, `cross_isMinOn`, `cross_eq_iff`, `cross_minimiser`,
`cross_minimumValue`, `cross_lower_bound_strict`).

`GeneralNoBanBoxTruncation.lean` (namespace `SafeAgents.TwoRates.GeneralNoBanBox`): uniform sharp-rate
truncation throughout the whole strict no-ban region. The cap `a ≤ 3/4` and the lower exponent bound
`θ ≥ 1/2` of the discount-and-stock box are both dropped: for `0 < a < 1`, `0 < g ≤ 1/16`,
`0 < θ ≤ 1`, `R ≥ 1` with `a + g * a^(θ+1) < 1`, the horizon-`N` truncation error is at most
`(8/9) * (1/4)^N` (`roundOptimalLossInf_sub_roundOptimalLoss_le_general_noBan_box`), and
`dist_roundOptimalLoss_le_general_noBan_box` gives the same bound on the absolute distance. Auxiliary
lemmas: the sharp Lipschitz estimate `rpow_sub_le_mul_rpow_of_one_le`,
`lt_one_of_strict_noBan_general`, the tail-multiplier bound `(1-a) * c₀ ≤ k = g^(1/(θ+1))`
(`tailMultiplier_le_roundK`) and `(1-a) * c₀ ≤ 1/4` (`tailMultiplier_le_quarter_general`).

`WaitWeightResidualIdentities.lean` (namespace `SafeAgents.TwoRates.WaitWeightResidualIdentities`):
residual factorisations and lagged Casoratians for wait weights. The two ordered one-step residuals
are `w(K+1) - a w(K) = g^(K+1)` and `w(K+1) - g w(K) = a^(K+1)`
(`waitWeight_sub_mul_left`, `waitWeight_sub_mul_right`); the consecutive Casoratian factors as their
product (`waitWeight_casoratian_factor`) and that product is `(a g)^(K+1)` (`waitWeight_residual_mul`).
The Casoratian extends to an arbitrary lag,
`w(K+1) w(K+n+1) - w(K) w(K+n+2) = (a g)^(K+1) w(n)` for all real rates
(`waitWeight_casoratian_add`), and dividing gives the exact ratio drop
(`waitWeight_ratio_sub_ratio_add`, `waitWeight_ratio_sub_ratio`: the drop between consecutive ratios
is `(a g)^(K+1) / (w(K) w(K+1))` for positive rates).

`TwoRoundBoundaryMinimizerOneSided.lean` (namespace `SafeAgents.TwoRates.BoundaryMinimizerOneSided`):
one-sided derivatives of the packaged two-round minimiser at the regime boundary. In the discount
variable the critical branch lies to the left and has derivative `-R d a^2 / ((θ+1) g)` while the
constant crossing branch lies to the right with derivative zero
(`hasDerivAt_twoRoundStockCriticalPoint_g`, `twoRoundMinimizer_eq_critical_on_left_g`,
`twoRoundMinimizer_eq_cross_on_right_g`, `hasDerivWithinAt_twoRoundMinimizer_left_g`,
`hasDerivWithinAt_twoRoundMinimizer_right_g`, `boundary_critical_g_deriv_neg`). In the exponent
variable the root derivative is `d (log (1-a) - log g) / (θ+1)^2`
(`twoRoundStockRoot_eq_exp_theta`, `hasDerivAt_twoRoundStockRoot_theta`,
`hasDerivAt_twoRoundStockCriticalPoint_theta`, with root monotonicity in θ split by `g` against
`1-a`: `twoRoundStockRoot_theta_lt_of_lt_of_g_lt`, `twoRoundStockRoot_theta_lt_of_lt_of_lt_g`,
`twoRoundStockRoot_theta_le_of_le_of_g_lt`, `twoRoundStockRoot_theta_le_of_le_of_lt_g`); the critical
branch occupies the left exponent ray when `g < 1-a` and the right ray when `1-a < g`, the crossing
branch the other side (`twoRoundMinimizer_eq_critical_of_root_le_boundary`,
`twoRoundMinimizer_eq_cross_of_boundary_root_lt`,
`twoRoundMinimizer_eq_critical_on_left_theta_of_g_lt`,
`twoRoundMinimizer_eq_cross_on_right_theta_of_g_lt`,
`twoRoundMinimizer_eq_cross_on_left_theta_of_lt_g`,
`twoRoundMinimizer_eq_critical_on_right_theta_of_lt_g`), and the exact one-sided exponent derivatives
of the packaged minimiser are the critical one, `-R d a^2 (log (1-a) - log g) / (θ+1)^2`, on the
critical side and zero on the crossing side (`boundary_critical_theta_deriv_eq`,
`hasDerivWithinAt_twoRoundMinimizer_left_theta_of_g_lt`,
`hasDerivWithinAt_twoRoundMinimizer_right_theta_of_g_lt`,
`hasDerivWithinAt_twoRoundMinimizer_left_theta_of_lt_g`,
`hasDerivWithinAt_twoRoundMinimizer_right_theta_of_lt_g`), strictly negative respectively positive at
positive stock (`boundary_critical_theta_deriv_neg_of_g_lt`,
`boundary_critical_theta_deriv_pos_of_lt_g`).

`WorkedGeneralNoBanFiftyFiveSixtyFourths.lean` (namespace `SafeAgents.TwoRates.WorkedFiftyFiveSixtyFourths`):
a rational worked instance in the general strict-no-ban box. At `a = 55/64`, `g = 1/16`, `θ = 1`,
`R = 1` the geometric ratio is `1/4`, the first tail ratio is `2/3`, the instance is in the strict
no-ban regime, the infinite-horizon normalisation is `9/8`, the finite-horizon one is
`9/8 - (1/8) 4^(-N)`, the optimal losses are explicit squares, the sharp asymptotic constant of the
normalised truncation error evaluates to `9/32` and is sharp, and the newest uniform general-no-ban
bound specialises here (`fiftyFiveSixtyFourths_roundK`,
`fiftyFiveSixtyFourths_roundBanRho_zero`, `fiftyFiveSixtyFourths_roundFirstBanCrossing`,
`fiftyFiveSixtyFourths_roundPeakDInf`, `fiftyFiveSixtyFourths_roundPeakD`,
`fiftyFiveSixtyFourths_roundOptimalLossInf`, `fiftyFiveSixtyFourths_roundOptimalLoss`,
`fiftyFiveSixtyFourths_roundOptimalLoss_error_div`,
`fiftyFiveSixtyFourths_roundOptimalLossTruncationAsymptoticConst`,
`tendsto_fiftyFiveSixtyFourths_roundOptimalLoss_error_div`,
`fiftyFiveSixtyFourths_roundOptimalLossTruncationAsymptoticConst_sharp`,
`fiftyFiveSixtyFourths_roundOptimalLossInf_sub_roundOptimalLoss_le_general_noBan_box`).

`WaitWeightNewIdentities.lean` (namespace `SafeAgents.TwoRates.WaitWeightNewIdentities`): further
wait-weight identities. Reciprocal scaling `w_{a,g}(K) = (a g)^K w_{g^{-1},a^{-1}}(K)` for nonzero
rates (`waitWeight_reciprocal`) and sign parity `w_{-a,-g}(K) = (-1)^K w_{a,g}(K)` (`waitWeight_neg`);
binomial comparisons: `w_{a,g}(K) ≤ (a+g)^K` for nonnegative rates, strict for positive rates and
`K ≥ 2`, and `(a+g)^K ≤ 2^K w_{a,g}(K)` (`waitWeight_le_add_pow`, `waitWeight_lt_add_pow`,
`add_pow_le_two_pow_mul_waitWeight`). The exact first-moment identity
`(a - g) * sum_{t ≤ K} t g^t a^(K-t) = g * (w(K) - (K+1) g^K)` (`waitWeight_firstMoment`) has the
diagonal closed form `K (K+1) / 2 * a^K` (`waitWeight_firstMoment_diag`).

`CrossTupleCumulativeUse.lean` (namespaces `SafeAgents.TwoRates.CrossTupleCumulativeUse` and
`SafeAgents.TwoRates.CrossThetaCumulativeUse`): cross-tuple plan comparisons changing horizon and
stock. In the canonical round plan, a longer horizon with no more stock uses at most as much at every
prefix date, weakly, with strictness and equality characterised
(`roundUse_roundOptimalPlan_le_of_horizon_lt_of_stock_le`,
`roundUse_roundOptimalPlan_lt_of_horizon_lt_of_stock_le_iff`,
`roundPrefixUse_roundOptimalPlan_le_of_horizon_lt_of_stock_le`,
`roundPrefixUse_roundOptimalPlan_lt_of_horizon_lt_of_stock_le_iff`,
`roundPrefixUse_roundOptimalPlan_eq_of_horizon_lt_of_stock_le_iff`,
`roundPrefixUse_roundOptimalPlan_lt_stock_of_horizon_lt_of_stock_le`), and the prefix truncation error
is weakly decreasing, again with strict and equality characterisations
(`roundPrefixUseTruncationError_le_of_horizon_lt_of_stock_le`,
`roundPrefixUseTruncationError_lt_of_horizon_lt_of_stock_le_iff`,
`roundPrefixUseTruncationError_eq_of_horizon_lt_of_stock_le_iff`). On the worked three-round slice
`a = 15/16`, `g = 1/16`, changing exponent and stock together: explicit ratio, normalisation,
threshold, ban, plan and prefix values at exponents one and three (`k_theta_one`, `k_theta_three`,
`c0_theta_one`, `c0_theta_three`, `D_theta_one`, `D_theta_three`, `threshold_theta_one`,
`threshold_theta_three`, `ban_theta_one`, `ban_theta_three`, `plan_theta_one`, `plan_theta_three`,
`prefix_theta_one_one`, `prefix_theta_one_two`, `prefix_theta_one_three`, `prefix_theta_three_one`,
`prefix_theta_three_two`, `prefix_theta_three_three`), the stock scalings
(`prefix_theta_one_one_mul`, `prefix_theta_one_two_mul`, `prefix_theta_three_one_mul`,
`prefix_theta_three_two_mul`), the cross-exponent-stock prefix comparisons
(`crossThetaStock_prefix_one_iff`: `69 S < 70 R`; `crossThetaStock_prefix_two_iff`:
`1311 S < 1855 R`) and the stock-doubling reversal of the first-prefix comparison
(`crossThetaStock_reversal`).

`WaitWeightRatioLimits.lean` (namespace `SafeAgents.TwoRates.WaitWeightRatioLimits`): division-free
wait-weight factorisation and ratio limits. For all real rates `(a - g) w(K) = a^(K+1) - g^(K+1)`
(`waitWeight_mul_sub`), covering the diagonal; for positive rates the exact ratio excess over
`max a g` is at most `min a g / (K+1)` (`waitWeight_ratio_defect_le`), an equality on the diagonal
(`waitWeight_ratio_defect_diag`), so successive wait-weight ratios converge to `max a g`
(`tendsto_waitWeight_succ_div`).

`PlanPrefixAccounting.lean` (namespace `SafeAgents.TwoRates.PlanPrefixAccounting`): exact
single-tuple accounting identities for the canonical round plan in count form. A positive-length
prefix has an exact count form with the terminal factor (`roundPrefixUse_eq_count_form`), the total
use of a suffix has an exact count form (`roundTotalUse_roundSuffix_eq_count_form`), total use minus
prefix use is the count-form remaining use
(`roundTotalUse_sub_roundPrefixUse_eq_count_form`), and the canonical-plan stock after the first `n`
steps equals the count form (`roundStock_sub_roundPrefixUse_eq_count_form`).

`WaitWeightHorizonMonotonicity.lean` (namespace `SafeAgents.TwoRates.WaitWeightHorizonMonotonicity`):
horizon monotonicity of wait weights corrected and refuted. Nonnegative rates give nonnegative wait
weights (`waitWeight_nonneg_of_nonneg`); under `a + g ≤ 1` the wait weights decrease from every index
onward and form an antitone sequence
(`waitWeight_succ_succ_le_of_sum_le_one`, `waitWeight_succ_le_of_sum_le_one`,
`antitone_waitWeight_of_sum_le_one`). At `a = g = 3/4` the values `w(0)`, `w(1)`, `w(3)`, `w(4)` are
explicit and show `w(0) < w(1)` and `w(4) < w(3)`, so the sequence is neither monotone nor antitone
(`waitWeight_threeQuarters_zero`, `waitWeight_threeQuarters_one`,
`waitWeight_threeQuarters_three`, `waitWeight_threeQuarters_four`,
`waitWeight_threeQuarters_zero_lt_one`, `waitWeight_threeQuarters_four_lt_three`,
`not_monotone_waitWeight_threeQuarters`, `not_antitone_waitWeight_threeQuarters`).

`WaitWeightConvexityAudit.lean` (namespace `SafeAgents.TwoRates.WaitWeightConvexityAudit`): horizon
convexity of wait weights: counterexamples and a sharp repair. The general second difference of the
wait-weight sequence is `(a + g - 2) w(K+1) + (1 - a g) w(K)` (`waitWeight_secondDifference_eq`);
on the diagonal it factors as `a^K (1 - a) ((K+1) - (K+3) a)` (`diagSecondDifference`,
`diagSecondDifference_eq_factor`), giving nonnegativity of every second difference for nonnegative
diagonal rates exactly when `a ≤ 1/3` or `1 ≤ a` (`diagSecondDifference_nonneg_of_le_oneThird`,
`diagSecondDifference_nonneg_of_one_le`, `forall_diagSecondDifference_nonneg_iff`). At `a = 1/2` the
initial second difference is `-1/4` and at `a = 1/4` it is `3/16`, so global horizon convexity and
concavity both fail, even on the diagonal
(`diagSecondDifference_half_zero`, `diagSecondDifference_quarter_zero`,
`not_forall_diagSecondDifference_nonneg_half`, `not_forall_diagSecondDifference_nonpos_quarter`).

`PlanResidualAccounting.lean` (namespace `SafeAgents.TwoRates.PlanResidualAccounting`): residual-stock
accounting for the canonical round plan. With `roundResidualStock R a V n = R - roundPrefixUse a V n`
the residual obeys the one-step recursion `residual (n+1) = residual n - use n`, splits over an
intermediate interval, equals the suffix total use on a plan exhausting the stock, and is a reindexed
sum of adjacent count differences (`roundResidualStock_zero`, `roundResidualStock_succ`,
`roundResidualStock_eq_sum_Ico_add`, `roundResidualStock_eq_roundTotalUse_roundSuffix`,
`roundResidualStock_eq_sum_range`). For the canonical plan the residual equals the suffix use, is
`R` through the ban date, vanishes at `K`, is positive exactly before `K`, strictly decreases exactly
on the active dates, and after the ban has the explicit geometric-tail closed form in the last plan
coordinate (`roundResidualStock_roundOptimalPlan_eq_suffix`,
`roundResidualStock_roundOptimalPlan_eq_stock_of_le_optimalBan`,
`roundResidualStock_roundOptimalPlan_self`,
`roundResidualStock_roundOptimalPlan_succ_lt_iff`,
`roundResidualStock_roundOptimalPlan_pos_iff`,
`roundResidualStock_roundOptimalPlan_eq_geometric_tail`).

`PlanSuffixAccounting.lean` (namespace `SafeAgents.TwoRates.PlanSuffixAccounting`): suffix accounting
of the canonical round plan in terminal-corrected count form. Total use and the total use of a
suffix have count forms with the terminal-count correction (`roundTotalUse_eq_count_form_terminal`,
`roundTotalUse_roundSuffix_eq_count_form_terminal`); the residual use `roundResidualUse` from date
`n` on equals the full total use at `0`, vanishes at the terminal date, is the sum of dated use from
`n` to the end, satisfies the recursion `residual n = use n + residual (n+1)`, has the
terminal-corrected count form, and equals total use minus prefix use
(`roundResidualUse_eq_sum_Ico_roundUse`, `roundResidualUse_succ`,
`roundResidualUse_eq_count_form_terminal`, `roundResidualUse_eq_totalUse_sub_prefixUse`).

`PlanLossAccounting.lean` (namespace `SafeAgents.TwoRates.PlanLossAccounting`): loss accounting by
dated use for the canonical round plan. The part of the loss attributed to stock used at date `s` is
`roundMarginalLossContribution a g θ V s = roundMarginal a g θ V s * roundUse a V s`, and for every
feasible plan the loss is the sum of these contributions (`roundLoss_eq_sum_roundMarginalLossContribution`,
`roundLoss_eq_prefix_add_residual_roundMarginalLossContribution`). For a least-loss plan the
pointwise complementary-slackness form holds, including zero-use dates: each contribution is the
optimal price `roundLoss g θ K V / R` times the dated use
(`roundMarginalLossContribution_eq_loss_div_mul_use_of_leastLoss`), so prefix and residual
contributions are the price times prefix use, respectively residual stock
(`roundPrefix_roundMarginalLossContribution_eq_loss_div_mul_prefixUse`,
`roundResidual_roundMarginalLossContribution_eq_loss_div_mul_residualStock`). For the canonical plan
this gives prefix and residual-stock accounting for marginal loss contributions and the canonical
loss conservation law at an arbitrary stock-accounting cut: the optimal loss is the price times stock
already used plus the price times stock still residual
(`roundOptimalPlan_prefix_roundMarginalLossContribution_accounting`,
`roundOptimalPlan_residual_roundMarginalLossContribution_accounting`,
`roundOptimalLoss_eq_price_prefixUse_add_price_residualStock`).

`PlanPriceCoordinateAccounting.lean` (namespace `SafeAgents.TwoRates.PlanPriceCoordinateAccounting`):
price-coordinate accounting for the canonical round plan. The optimal loss is the cumulative marginal
at the optimal ban date times the stock (`roundOptimalLoss_eq_optimalBan_marginal_mul_stock`). On
every date after the canonical ban the discounted tail weight equals `(1 - a)` times the optimal
price `loss / R` (`roundOptimalPlan_tail_weight_eq_price_mul_one_sub_a`), so the tail loss term is the
price times the plan coordinate (`roundOptimalPlan_tail_loss_term_eq_price_mul_coordinate`) and the
optimal loss decomposes as the prefix loss up to the first post-ban date plus `(1 - a) (loss / R)`
times the sum of the remaining plan coordinates
(`roundOptimalLoss_eq_prefix_add_price_mul_tail_coordinates`); in suffix form, restarting the
discount clock at the first post-ban date multiplies the remaining loss by `g ^ (s + 1)` and that
scaled suffix loss is the price-coordinate sum
(`roundOptimalPlan_scaled_suffix_loss_eq_price_mul_tail_coordinates`).

`PlanHorizonExchangePrice.lean` (namespace `SafeAgents.TwoRates.PlanHorizonExchangePrice`): exact
exchange-bracket and price-extension identities for the canonical round plan. On a prefix before the
ban, the exchange bracket of a ban candidate has the exact value
`(a^s (R / roundPeakD K a g θ s))^(-(θ+1)) * (a^t roundBanD a g θ t)`, not merely a sign
(`roundBracket_roundBanCandV_prefix_eq`), and normalizing by the initial count to the power `θ + 1`
removes the stock normalization (`roundBanCandV_prefix_bracket_mul_initial_pow`,
`roundOptimalPlan_prefix_bracket_mul_initial_pow`). The optimal price `loss / R` times the initial
coordinate to the power `θ + 1` equals the ban-prefix cumulative weight `roundBanH` at the canonical
ban (`roundOptimalLoss_div_stock_mul_initial_coordinate_pow`). On stable horizons (first crossing
before `K`), a one-step horizon extension leaves both the normalized prefix bracket and the
normalized optimal price unchanged
(`roundOptimalPlan_prefix_bracket_mul_initial_pow_succ_eq_of_stable`,
`roundOptimalLoss_div_stock_mul_initial_coordinate_pow_succ_eq_of_stable`).

`WaitWeightCrossRatio.lean` (namespace `SafeAgents.TwoRates.WaitWeightCrossRatio`): telescoping sum
and cross-ratio product laws for wait weights. The successive-ratio drops telescope over any finite
interval (`waitWeight_ratio_drop_sum`), the product of normalised consecutive Casoratians telescopes
to the four-weight cross-ratio `w(K) w(K+n+1) / (w(K+1) w(K+n))` (`waitWeight_casoratian_ratio_prod`),
and the product of the explicit one-minus-Casoratian defects equals the same cross-ratio
(`waitWeight_casoratian_defect_prod`). Every nontrivial telescoped cross-ratio is strictly below one
for positive rates (`waitWeight_crossRatio_lt_one`).

`WaitWeightMomentsAndProduct.lean` (namespace `SafeAgents.TwoRates.WaitWeightMomentsAndProduct`):
product convolutions and moments of wait weights. The shifted product identity and the product
convolution
`w(m) w(n) = sum_{k ≤ min m n} (a g)^k w(m + n - 2k)` hold for all real rates
(`waitWeight_mul_shift`, `waitWeight_sq_eq_sum`, `waitWeight_mul_eq_sum`), giving
supermultiplicativity of wait weights for nonnegative rates and strict supermultiplicativity for
positive rates (`waitWeight_le_mul_shift`, `waitWeight_lt_mul_shift`). The exact second-moment
identity and its diagonal closed form are `waitWeight_secondMoment` and
`waitWeight_secondMoment_diag`.

`WaitWeightThirdMoment.lean` (namespace `SafeAgents.TwoRates.WaitWeightThirdMoment`): exact
third-moment identities for wait weights. For all real `a, g` and every `K`,
`(a - g)^3 * sum_{t ≤ K} t^3 g^t a^(K-t)` equals `g (a^2 + 4 a g + g^2) w(K)` minus an explicit
top-power polynomial correction (`waitWeight_thirdMoment`, proven by induction without any
nonzero-denominator hypothesis), and on the diagonal the third moment is the square of the
triangular number times `a^K` (`waitWeight_thirdMoment_diag`).

`WaitWeightSumConvolution.lean` (namespace `SafeAgents.TwoRates.WaitWeightSumConvolution`): weighted
sums and self-convolution of wait weights. The finite generating identity
`sum_{j ≤ N} w(j) x^j * (x - a)(x - g)` has the explicit closed form (`waitWeight_range_sum_mul`);
at `x = 1` this gives the cumulative-sum law, at `x = -1` the alternating-sum law, and the cumulative
sum is also the difference of the geometric sums of the two rates (`waitWeight_sum_eq`,
`waitWeight_alt_sum_eq`, `waitWeight_sum_eq_geomSum`). A wait weight is `a^K` times the
constant-increment account with ratio `g / a` (`waitWeight_eq_pow_mul_account_const`), the exact
self-convolution is `waitWeight_convolution_sum`, and for nonnegative rates the convolution gives the
two-sided AM-GM bounds, strict at positive distinct rates (`waitWeight_amgm_le`,
`waitWeight_amgm_lt_of_ne`).

`WaitWeightFoldBridge.lean` (namespace `SafeAgents.StockChain.OwnFixedPoint.WaitWeightFoldBridge`):
the fold thresholds in wait-weight coordinates. Pure-hold and pure-use losses are expressed through
the unit-rate wait weights `w(1, g; 1)` and `w(1, g; 2)`
(`waitWeight_unit_left_one`, `waitWeight_unit_left_two`,
`stockHoldLoss_eq_waitWeight_coordinates`, `stockUseLoss_eq_waitWeight_coordinates`,
`stockOwnLoss_eq_waitWeight_coordinates`), and the loss ratio driving the fold thresholds is
expressed entirely through them (`stockOwnLossRatio_eq_waitWeight_coordinates`). At the rational
wait-weight tuple `(3, 1, 8/23, 1)` the coordinates are explicit, the pure losses are `(29/46)^2` and
`(39/46)^2`, the loss ratio is explicit, and the upper and lower fold thresholds and their gap are
exact (`waitWeight_eight_twentythirds_one`, `waitWeight_eight_twentythirds_two`,
`stockHoldLoss_three_one_eight_twentythirds_one`,
`stockUseLoss_three_one_eight_twentythirds_one`,
`stockOwnLossRatio_three_one_eight_twentythirds_one`,
`sqrt_stockHoldLoss_three_one_eight_twentythirds_one`,
`sqrt_stockUseLoss_three_one_eight_twentythirds_one`,
`stockOwnFoldStrengthThreshold_three_one_eight_twentythirds_one`,
`stockOwnFoldLowerStrengthThreshold_three_one_eight_twentythirds_one`,
`stockOwnFoldThresholdGap_three_one_eight_twentythirds_one`).

`WaitWeightCrossConvolution.lean` (namespace `SafeAgents.TwoRates.WaitWeightCrossConvolution`):
cross and alternating convolutions of wait weights. For two independent rate pairs the convolution
expands exactly (`waitWeight_cross_convolution`); negating one rate pair turns it into the
alternating convolution (`waitWeight_alternating_convolution`), on the signed diagonal even-indexed
wait weights are pure powers (`waitWeight_neg_self_even`), swapping and negating rates gives the sign
parity law (`waitWeight_swap_neg`), the even-order alternating self-convolution has a one-signed
closed form (`waitWeight_alternating_convolution_even`) and every odd-order alternating
self-convolution vanishes, including on the diagonal (`waitWeight_alternating_convolution_odd`).

`WaitWeightFourthMoment.lean` (namespace `SafeAgents.TwoRates.WaitWeightFourthMoment`): higher
moments and index-weighted sums of wait weights. The exact fourth- and fifth-moment identities hold
for all real rates with diagonal sum-of-powers closed forms (`waitWeight_fourthMoment`,
`waitWeight_fourthMoment_diag`, `waitWeight_fifthMoment`, `waitWeight_fifthMoment_diag`); the
index-weighted cumulative-sum law, obtained by differentiating the generating identity, has a fully
closed denominator-free form (`waitWeight_weighted_sum_eq`, `waitWeight_weighted_sum_closed`), and
the second index-weighted cumulative-sum law is `waitWeight_weighted_sq_sum_eq`.

`WaitWeightSixthMoment.lean` (namespace `SafeAgents.TwoRates.WaitWeightSixthMoment`): the sixth
wait-weight moment and further index-weighted alternating sums. The exact sixth-moment identity
holds for all real rates, with diagonal sum-of-sixth-powers closed form
(`waitWeight_sixthMoment`, `waitWeight_sixthMoment_diag`); the first and second index-weighted
alternating cumulative-sum laws and the denominator-free closed form of the first are
`waitWeight_alt_weighted_sum_eq`, `waitWeight_alt_weighted_sum_closed`,
`waitWeight_alt_weighted_sq_sum_eq`, and the third index-weighted cumulative-sum law at `x = 1` is
`waitWeight_weighted_cube_sum_eq`.

`CrossThetaFixedStock.lean` (namespace `SafeAgents.TwoRates.CrossThetaFixedStock`): closed forms for
no-ban candidates and explicit cross-discount values on the worked three-round slice. The interior
counts of a no-ban candidate over any prefix form a geometric sum
(`roundCandV_sum_Ico_prefix`), a positive-length proper prefix of a no-ban candidate has an exact
closed form (`roundPrefixUse_roundCandV_of_lt`), and on the slice `a = 15/16`, `g = 1/16` the
discount `θ = 1/3` instance has explicit ratio `1/8`, normalisation `1`, threshold, ban and plan,
with prefix values at all three dates (`k_theta_one_third`, `c0_theta_one_third`,
`D_theta_one_third`, `threshold_theta_one_third`, `ban_theta_one_third`, `plan_theta_one_third`,
`prefix_theta_one_third_one`, `prefix_theta_one_third_two`, `prefix_theta_one_third_three`); the
dated uses at exponents one and three are explicit at every date
(`use_theta_one_third_zero`, `use_theta_one_third_one`, `use_theta_one_third_two`,
`use_theta_one_zero`, `use_theta_one_one`, `use_theta_one_two`, `use_theta_three_zero`,
`use_theta_three_one`, `use_theta_three_two`).

`WaitWeightSeventhMoment.lean` (namespace `SafeAgents.TwoRates.WaitWeightSeventhMoment`): the exact
seventh-moment identity for wait weights, valid for all real rates and every horizon without
denominator hypotheses (Eulerian coefficients `1, 120, 1191, 2416, 1191, 120, 1`), with the diagonal
Faulhaber closed form (`waitWeight_seventhMoment`, `waitWeight_seventhMoment_diag`).

`CrossThetaSuffixUse.lean` (namespace `SafeAgents.TwoRates.CrossThetaSuffixUse`): suffix use of the
canonical round plan and cross-discount comparisons on the worked slice. With `suffixUse a V n K`
the dated stock use on `[n, K)`, suffix use scales linearly with stock, equals stock minus prefix
use for positive stock (`suffixUse_scale`, `suffixUse_eq_stock_sub_prefix`), and its values at
exponents `1/3`, `1`, `3` on the worked three-round slice are explicit at both proper suffixes,
with their stock-scaled forms and cross-theta gap identities
(`suffixUse_theta_one_third_one`, `suffixUse_theta_one_third_two`, `suffixUse_theta_one_one`,
`suffixUse_theta_one_two`, `suffixUse_theta_three_one`, `suffixUse_theta_three_two`,
`suffixUse_theta_one_third_one_mul`, `suffixUse_theta_one_third_two_mul`,
`suffixUse_theta_one_one_mul`, `suffixUse_theta_one_two_mul`,
`suffixUse_theta_three_one_mul`, `suffixUse_theta_three_two_mul`,
`crossTheta_suffix_prefix_one_gap_one_third`, `crossTheta_suffix_prefix_one_gap_three_one`,
`crossTheta_suffix_prefix_two_gap_one_third`, `crossTheta_suffix_prefix_two_gap_three_one`). At
every positive fixed stock both proper suffixes strictly increase along the exponent chain
(`crossTheta_suffix_chains_of_stock_pos`); the cross-theta-stock suffix comparisons have explicit
rational thresholds at suffixes one and two, with a sharp first-suffix boundary and reversal
(`crossThetaStock_suffix_prefix_one_one_third_iff`,
`crossThetaStock_suffix_prefix_two_third_one_iff`,
`crossThetaStock_suffix_prefix_one_boundary_and_reversal`).

`CrossThetaFreshFourRoundSlice.lean` (namespace `SafeAgents.TwoRates.CrossThetaFreshSlice`): a fresh
four-round rational slice for cross-exponent comparisons. On `a = 63/64`, `g = 1/64`, `K = 4` and
exponents `θ ∈ {1, 2, 5}` (`1 - a = g`, so `roundC0 = 1` and the no-ban threshold is strict) the
interior ratios are `1/8`, `1/4`, `1/2`, the three canonical plans have explicit values, bans,
prefix, suffix and dated uses at every date, with stock-scaled forms, and the file proves the
cross-exponent comparisons: proper prefix use strictly decreases and proper suffix use strictly
increases along `1 → 2 → 5`, the dated-use order changes sign at the middle dates, and all
stock-scaled comparison laws are recorded (`k_fresh_one`, `k_fresh_two`, `k_fresh_five`,
`c0_fresh_one`, `c0_fresh_two`, `c0_fresh_five`, `D_fresh_one`, `D_fresh_two`, `D_fresh_five`,
`threshold_fresh_one`, `threshold_fresh_two`, `threshold_fresh_five`, `ban_fresh_one`,
`ban_fresh_two`, `ban_fresh_five`, `plan_fresh_one`, `plan_fresh_two`, `plan_fresh_five` and the
`use_fresh_*`, `prefix_fresh_*`, `suffix_fresh_*`, `*_mul` families).

`CrossThetaFreshThreeRoundSlice.lean` (namespace `SafeAgents.TwoRates.CrossThetaFreshSlice`): a fresh
three-round rational slice `a = 65/81`, `g = 1/16` with exponents `1/3`, `1`, `3`. The three
canonical plans, their ratios, normalisations, thresholds, bans, dated, prefix and suffix uses are
explicit (`freshC0_one_third`, `freshC0_one`, `freshC0_three`, `freshD_one_third`, `freshD_one`,
`freshD_three`, `fresh_threshold_one_third`, `fresh_threshold_one`, `fresh_threshold_three`,
`fresh_ban_one_third`, `fresh_ban_one`, `fresh_ban_three`, `fresh_plan_one_third`,
`fresh_plan_one`, `fresh_plan_three`, `fresh_use_*`, `fresh_prefix_*`, `fresh_suffix_*`), the
cross-exponent strict prefix and suffix chains, gaps and full comparison laws hold at every positive
stock (`fresh_crossTheta_prefix_chains`, `fresh_crossTheta_suffix_chains`,
`fresh_crossTheta_prefix_gaps`, `fresh_crossTheta_suffix_gaps`, `fresh_crossTheta_prefix_full`),
the initial and terminal dated-use chains and the rise-then-fall of the middle dated use show that
the middle dated use is not monotone along the exponent chain
(`fresh_initial_datedUse_chain`, `fresh_middle_datedUse_rise_then_fall`,
`fresh_terminal_datedUse_chain`, `fresh_middle_datedUse_not_monotone`), and the cross-theta-stock
prefix and suffix comparisons have sharp iff thresholds with a boundary and reversal witness
(`fresh_crossThetaStock_prefix_one_three_one_iff`,
`fresh_crossThetaStock_prefix_one_one_third_iff`,
`fresh_crossThetaStock_suffix_one_one_three_iff`,
`fresh_crossThetaStock_suffix_one_third_one_iff`,
`fresh_crossThetaStock_prefix_one_boundary_and_reversal`).

`WaitWeightEighthMomentAndWeightedConvolutions.lean` (namespace
`SafeAgents.TwoRates.WaitWeightEighthMomentAndWeightedConvolutions`): the eighth wait-weight moment
with its diagonal form, the weighted self-convolution identity and the even-order alternating
weighted convolution (`waitWeight_eighthMoment`, `waitWeight_eighthMoment_diag`,
`waitWeight_weighted_self_convolution`, `waitWeight_alt_weighted_convolution_even`).

The two fresh slices were later expanded: `CrossThetaFreshFourRoundSlice.lean` adds general-exponent
values (`D_fresh_general`, `ban_fresh_general`, `c0_fresh_general`), the prefix and suffix chains
for the chain `1 → 2 → 5`, dated-gap laws at the middle dates, full prefix comparison and the
cross-theta-stock boundary and reversal witnesses
(`crossThetaStock_fresh_prefix_one_boundary_and_reversal`,
`crossThetaStock_fresh_suffix_one_boundary_and_reversal`,
`crossThetaStock_fresh_prefix_one_five_one_iff`,
`crossThetaStock_fresh_prefix_one_two_one_iff`,
`crossThetaStock_fresh_suffix_one_five_two_iff`,
`crossThetaStock_fresh_suffix_two_two_one_iff`), and
`CrossThetaFreshThreeRoundSlice.lean` adds further dated-use values at exponents one and three so
that every dated use of the three plans is explicit.

`WaitWeightNinthMoment.lean` (namespace `SafeAgents.TwoRates.WaitWeightNinthMoment`): the exact
ninth-moment identity for wait weights, valid for all real rates and every horizon without
denominator hypotheses, with the diagonal Faulhaber closed form (`waitWeight_ninthMoment`,
`waitWeight_ninthMoment_diag`).

`WaitWeightWeightedSelfConvolution.lean` (namespace
`SafeAgents.TwoRates.WaitWeightNinthMomentAndWeightedConvolutions`): two further weighted identities
of wait weights: the closed form of the first index-weighted geometric mixed sum
`(A - B) * sum_{k ≤ K} k A^k B^(K-k) = (K+1) A^(K+1) - A w_{A,B}(K)`
(`waitWeight_mixed_weighted_sum_mul_sub`) and the second index-weighted self-convolution, cleared of
denominators by a fourth power of `a - g` (`waitWeight_weighted_self_convolution_sq`).

`WaitWeightBinomialConvolutions.lean` (namespace `SafeAgents.TwoRates.WaitWeightBinomialConvolutions`):
all-order binomial generating identities for wait weights. The binomial generating transform, its
values at `x = 1` and `x = -1`, the binomial cross-generating identity for two independent rate
pairs, its `x = 1` and `x = -1` specialisations, the binomial self-convolution, the power and
binomial moments with their recurrences, the shifted generating identity, the double-rate sum
identity and the zero-rate law are proved (`waitWeight_binomial_generating`,
`waitWeight_binomial_sum`, `waitWeight_alt_binomial_sum`,
`waitWeight_binomial_cross_generating`, `waitWeight_binomial_cross_convolution`,
`waitWeight_alt_binomial_cross_convolution`, `waitWeight_binomial_self_convolution`,
`waitWeight_binomial_self_convolution_one`, `waitWeightPowerMoment`,
`waitWeightBinomialMoment`, `waitWeight_shift_eq_binomialMoment`,
`waitWeight_double_rate_eq_sum_binomialMoment`, `waitWeight_zero_rate` and the remaining lemmas of
the file).

`CrossThetaFreshFiveRoundSlice.lean` (namespace `SafeAgents.TwoRates.CrossThetaFreshFiveRoundSlice`):
a fresh five-round rational slice `a = 255/256`, `g = 1/256`, `K = 5` with exponents
`θ ∈ {1, 3, 7}`. The three plans have explicit ratios `1/16`, `1/4`, `1/2`, normalisations, bans,
dated, prefix and suffix uses at every date; strict cross-exponent prefix and suffix chains and gaps
hold at every proper prefix and suffix, the initial dated uses strictly decrease and the last three
strictly increase along the chain, the full prefix comparison holds, and the cross-theta-stock
prefix and suffix comparisons have sharp iff thresholds with boundary and reversal witnesses
(`k5_one`, `k5_three`, `k5_seven`, `c0_5_one`, `c0_5_three`, `c0_5_seven`, `D5_one`, `D5_three`,
`D5_seven`, `fresh5_crossTheta_prefix_chains`, `fresh5_crossTheta_suffix_chains`,
`fresh5_prefix_full`, `fresh5_initial_datedUse_chain`, `fresh5_later_datedUse_chains`,
`fresh5_prefix_gaps`, `fresh5_suffix_gaps`, `fresh5_crossThetaStock_prefix_one_three_one_iff`,
`fresh5_crossThetaStock_prefix_one_seven_three_iff`,
`fresh5_crossThetaStock_suffix_four_one_three_iff`,
`fresh5_crossThetaStock_prefix_one_boundary_and_reversal`,
`fresh5_crossThetaStock_suffix_four_boundary_and_reversal` and the remaining lemmas).

`WaitWeightTenthMomentAndWeightedBinomials.lean` (namespace
`SafeAgents.TwoRates.WaitWeightTenthMomentAndWeightedBinomials`): the exact tenth wait-weight moment
with its diagonal form (`waitWeight_tenthMoment`, `waitWeight_tenthMoment_diag`) and four
binomial-index generating and convolution laws:
`waitWeight_binomial_cross_index_generating`, `waitWeight_binomial_index_generating`,
`waitWeight_binomial_index_sum` and `waitWeight_binomial_cross_index_sum`.


`WaitWeightEleventhMoment.lean` (namespace `SafeAgents.TwoRates.WaitWeightEleventhMoment`): the
exact eleventh wait-weight moment with its correction polynomial `waitWeightEleventhQ` and
recursion `waitWeightEleventhQ_rec`, the division-free identity for arbitrary real rates
`waitWeight_eleventhMoment`, and its diagonal Faulhaber form `waitWeight_eleventhMoment_diag`.

`WaitWeightSecondBinomialIndexMoments.lean` (namespace
`SafeAgents.TwoRates.WaitWeightSecondBinomialIndexMoments`): all-order division-free binomial
transform identities weighted by the square of the index, for a single wait-weight sequence
(`waitWeight_binomial_sq_index_generating`, `waitWeight_binomial_sq_index_sum`) and for
cross-convolutions of two independent rate pairs
(`waitWeight_binomial_cross_sq_index_generating`, `waitWeight_binomial_cross_sq_index_sum`).

`CrossThetaBalancedGeneral.lean` (namespace `SafeAgents.TwoRates.CrossThetaBalancedGeneral`): on
every balanced three-round slice `a + g = 1` with `0 < a < 1`, `0 < g` and any exponent `θ > -1`,
the first interior ratio is one (`balanced_roundC0_eq_one`), the strict no-ban regime holds
(`balanced_threshold`, `balanced_ban_eq_zero`, `balanced_plan_eq_roundCandV`), the normalisation is
`1 + g (1 + g^(1/(θ+1)))` (`balanced_roundD_three`), initial use is `g R / roundD 3 a g θ`
(`balanced_use_zero`, `balanced_prefixOne_eq_use_zero`), and for `0 < θ < θ'` initial and
first-prefix use strictly decrease (`balanced_use_zero_strictAnti`,
`balanced_prefixOne_strictAnti`) while the suffix strictly increases
(`balanced_suffixOne_strictMono`).


`CrossThetaNonBalancedGeneral.lean` (namespace `SafeAgents.TwoRates.CrossThetaNonBalancedGeneral`):
general-exponent cross-discount comparisons on the fresh non-balanced three-round slice
`a = 15/16`, `g = 1/256`, keeping `θ > 0` arbitrary. The first-interior base is `1/16` and the
geometric ratio `k = (1/256)^(1/(θ+1))`; both strictly increase with `θ`
(`nb_roundK_strictMono`, `nb_roundC0_strictMono`, `nb_roundD_strictMono`), the no-ban regime holds
for every `θ > 0` (`nb_threshold`, `nb_ban_eq_zero`, `nb_plan_eq_cand`) and both proper prefixes
strictly decrease and both proper suffixes strictly increase between arbitrary `0 < θ < θ'` at
every positive stock (`nb_use_zero_formula`, `nb_use_one_formula`, `nb_use_two_formula`,
`nb_prefix_one_strictAnti`, `nb_prefix_two_strictAnti`, `nb_suffix_one_strictMono`,
`nb_suffix_two_strictMono`, `nb_prefix_full`). At `θ = 1` and `θ = 3` the exact values are
`k_1 = 1/16`, `k_3 = 1/4`, `c0_1 = 1/4`, `c0_3 = 1/2`, `D_1 = 1041/1024`, `D_3 = 133/128`
(`nb_k_one`, `nb_k_three`, `nb_c0_one`, `nb_c0_three`, `nb_D_one`, `nb_D_three`), with exact
cross-theta-stock if-and-only-if thresholds for prefixes and suffixes and boundary/reversal
witnesses (`nb_crossThetaStock_prefix_one_three_one_iff`,
`nb_crossThetaStock_prefix_two_three_one_iff`,
`nb_crossThetaStock_suffix_one_one_three_iff`,
`nb_crossThetaStock_suffix_two_one_three_iff`, `nb_prefix_one_boundary_and_reversal`,
`nb_prefix_two_boundary_and_reversal`, `nb_suffix_one_boundary_and_reversal`,
`nb_suffix_two_boundary_and_reversal`).

`WaitWeightTwelfthMomentAndThirdBinomialIndexMoments.lean` (namespace
`SafeAgents.TwoRates.WaitWeightTwelfthMomentAndThirdBinomialIndexMoments`): the exact twelfth
wait-weight moment with correction polynomial `waitWeightTwelfthQ` and recursion
`waitWeightTwelfthQ_rec`, the division-free identity `waitWeight_twelfthMoment` for arbitrary real
rates and every horizon, its diagonal Faulhaber form `waitWeight_twelfthMoment_diag`, and the
all-order division-free binomial transforms weighted by the cube of the index for a single
wait-weight sequence and for cross-convolutions, with their `x = 1` specialisations
(`waitWeight_binomial_cube_index_generating`, `waitWeight_binomial_cube_index_sum`,
`waitWeight_binomial_cross_cube_index_generating`,
`waitWeight_binomial_cross_cube_index_sum`).


`WaitWeightThirteenthMomentAndFourthBinomialIndexMoments.lean` (namespace
`SafeAgents.TwoRates.WaitWeightThirteenthMomentAndFourthBinomialIndexMoments`): the exact
thirteenth wait-weight moment with correction polynomial `waitWeightThirteenthQ` and recursion
`waitWeightThirteenthQ_rec`, the division-free identity `waitWeight_thirteenthMoment` for arbitrary
real rates and every horizon, its diagonal Faulhaber form `waitWeight_thirteenthMoment_diag`, and
the all-order division-free binomial transforms weighted by the fourth power of the index for a
single wait-weight sequence and for cross-convolutions, with their `x = 1` specialisations
(`waitWeight_binomial_quartic_index_generating`, `waitWeight_binomial_quartic_index_sum`,
`waitWeight_binomial_cross_quartic_index_generating`,
`waitWeight_binomial_cross_quartic_index_sum`).

`CrossThetaSevenEighthsGeneral.lean` (namespace `SafeAgents.TwoRates.CrossThetaSevenEighthsGeneral`):
general-exponent cross-discount comparisons on the fresh non-balanced three-round slice `a = 7/8`,
`g = 1/64`, keeping `theta > 0` arbitrary. The first-interior base is `1/8` and the geometric ratio
`k = (1/64)^(1/(theta+1))`, both strictly increasing in `theta` (`nb7_roundK_strictMono`,
`nb7_roundC0_strictMono`, `nb7_roundD_strictMono`), the no-ban regime holds for every `theta > 0`
(`nb7_threshold`, `nb7_ban_eq_zero`, `nb7_plan_eq_cand`), and both proper prefixes strictly decrease
and both proper suffixes strictly increase between arbitrary `0 < theta < theta'` at every positive
stock (`nb7_prefix_one_strictAnti`, `nb7_prefix_two_strictAnti`, `nb7_suffix_one_strictMono`,
`nb7_suffix_two_strictMono`, `nb7_prefix_full`). With `s = sqrt 2` and `t = sqrt s`, the exact
values at `theta = 1` are `k = 1/8`, `c0 = s/4`, `D = (256 + 9 s)/256`, and at `theta = 3` are
`k = s/4`, `c0 = t/2`, `D = (64 + 4 t + s t)/64` (`nb7_k_one`, `nb7_c0_one`, `nb7_D_one`,
`nb7_k_three`, `nb7_c0_three`, `nb7_D_three`), with exact algebraic cross-theta-stock
if-and-only-if thresholds and positive boundary and reversal witnesses
(`nb7_crossThetaStock_prefix_one_three_one_iff`,
`nb7_crossThetaStock_prefix_two_three_one_iff`,
`nb7_crossThetaStock_suffix_one_one_three_iff`,
`nb7_crossThetaStock_suffix_two_one_three_iff`, `nb7_prefix_one_boundary_and_reversal`,
`nb7_prefix_two_boundary_and_reversal`, `nb7_suffix_one_boundary_and_reversal`,
`nb7_suffix_two_boundary_and_reversal`).


`WaitWeightFourteenthMomentAndFifthBinomialIndexMoments.lean` (namespace
`SafeAgents.TwoRates.WaitWeightFourteenthMomentAndFifthBinomialIndexMoments`): the exact
fourteenth wait-weight moment with correction polynomial `waitWeightFourteenthQ` and recursion
`waitWeightFourteenthQ_rec`, the division-free identity `waitWeight_fourteenthMoment` for
arbitrary real rates and every horizon, its diagonal Faulhaber form
`waitWeight_fourteenthMoment_diag`, and the all-order division-free binomial transforms weighted by
the fifth power of the index for a single wait-weight sequence and for cross-convolutions, with
their `x = 1` specialisations (`waitWeight_binomial_quintic_index_generating`,
`waitWeight_binomial_quintic_index_sum`, `waitWeight_binomial_cross_quintic_index_generating`,
`waitWeight_binomial_cross_quintic_index_sum`).

`CrossThetaThreeQuartersSixteenthGeneral.lean` (namespace
`SafeAgents.TwoRates.CrossThetaThreeQuartersSixteenthGeneral`): general-exponent cross-discount
comparisons on the fresh non-balanced three-round slice `a = 3/4`, `g = 1/16`, keeping
`theta > 0` arbitrary. The first-interior base is `1/4` and the geometric ratio
`k = (1/16)^(1/(theta+1))`, both strictly increasing in `theta` (`nb34s_roundK_strictMono`,
`nb34s_roundC0_strictMono`, `nb34s_roundD_strictMono`), the no-ban regime holds for every
`theta > 0` (`nb34s_threshold`, `nb34s_ban_eq_zero`, `nb34s_plan_eq_cand`), and both proper
prefixes strictly decrease and both proper suffixes strictly increase between arbitrary
`0 < theta < theta'` at every positive stock (`nb34s_prefix_one_strictAnti`,
`nb34s_prefix_two_strictAnti`, `nb34s_suffix_one_strictMono`, `nb34s_suffix_two_strictMono`,
`nb34s_prefix_full`). With `s = sqrt 2`, the exact values at `theta = 1` are `k = 1/4`,
`c0 = 1/2`, `D = 37/32`, and at `theta = 3` are `k = 1/2`, `c0 = s/2`, `D = (16 + 3 s)/16`
(`nb34s_k_one`, `nb34s_c0_one`, `nb34s_D_one`, `nb34s_k_three`, `nb34s_c0_three`, `nb34s_D_three`),
with exact algebraic cross-theta-stock if-and-only-if thresholds and boundary and reversal witnesses
(`nb34s_crossThetaStock_prefix_one_three_one_iff`,
`nb34s_crossThetaStock_prefix_two_three_one_iff`,
`nb34s_crossThetaStock_suffix_one_one_three_iff`,
`nb34s_crossThetaStock_suffix_two_one_three_iff`, `nb34s_prefix_one_boundary_and_reversal`,
`nb34s_prefix_two_boundary_and_reversal`, `nb34s_suffix_one_boundary_and_reversal`,
`nb34s_suffix_two_boundary_and_reversal`).


`CrossThetaFiveEighthsThirtySecondGeneral.lean` (namespace
`SafeAgents.TwoRates.CrossThetaFiveEighthsThirtySecondGeneral`): general-exponent cross-discount
comparisons on the fresh non-balanced three-round slice `a = 5/8`, `g = 1/32`, keeping
`theta > 0` arbitrary. The first-interior base is `1/12` and the geometric ratio
`k = (1/32)^(1/(theta+1))`, both strictly increasing in `theta` (`nb58s_roundK_strictMono`,
`nb58s_roundC0_strictMono`, `nb58s_roundD_strictMono`), the strict no-ban regime holds for every
`theta > 0` (`nb58s_threshold`, `nb58s_ban_eq_zero`, `nb58s_plan_eq_cand`), and both proper
prefixes strictly decrease and both proper suffixes strictly increase between arbitrary
`0 < theta < theta'` at every positive stock (`nb58s_prefix_one_strictAnti`,
`nb58s_prefix_two_strictAnti`, `nb58s_suffix_one_strictMono`, `nb58s_suffix_two_strictMono`,
`nb58s_prefix_full`). With `S = sqrt 2`, `R = sqrt 3`, `T = sqrt S` and `U = sqrt R`, the exact
values at `theta = 1` are `k = S/8`, `c0 = R/6`, `D = (128 + 8 R + R S)/128`, and at `theta = 3`
they are `k = S T/4`, `c0 = S R U/6`, `D = (64 + 4 S R U + 2 R U T)/64` (`nb58s_k_one`,
`nb58s_c0_one`, `nb58s_D_one`, `nb58s_k_three`, `nb58s_c0_three`, `nb58s_D_three`), with exact
algebraic cross-theta-stock if-and-only-if thresholds and boundary and reversal witnesses
(`nb58s_crossThetaStock_prefix_one_three_one_iff`,
`nb58s_crossThetaStock_prefix_two_three_one_iff`,
`nb58s_crossThetaStock_suffix_one_one_three_iff`,
`nb58s_crossThetaStock_suffix_two_one_three_iff`, `nb58s_prefix_one_boundary_and_reversal`,
`nb58s_prefix_two_boundary_and_reversal`, `nb58s_suffix_one_boundary_and_reversal`,
`nb58s_suffix_two_boundary_and_reversal`).


`CrossThetaTwoThirdsSixteenthGeneral.lean` (namespace
`SafeAgents.TwoRates.CrossThetaTwoThirdsSixteenthGeneral`): general-exponent cross-discount
comparisons on the fresh non-balanced three-round slice `a = 2/3`, `g = 1/16`, keeping
`theta > 0` arbitrary. The first-interior base is `3/16` and the geometric base `1/16`; both
`k` and `c0` strictly increase with `theta` (`nb23s_roundK_strictMono`, `nb23s_roundC0_strictMono`,
`nb23s_roundD_strictMono`), the strict no-ban regime holds for every `theta > 0`
(`nb23s_threshold`, `nb23s_ban_eq_zero`, `nb23s_plan_eq_cand`), and both prefixes strictly
decrease and both suffixes strictly increase between arbitrary `0 < theta < theta'` at every
positive stock (`nb23s_prefix_one_strictAnti`, `nb23s_prefix_two_strictAnti`,
`nb23s_suffix_one_strictMono`, `nb23s_suffix_two_strictMono`, `nb23s_prefix_full`). With
`s = sqrt 3` and `t = sqrt s`, at `theta = 1` the values are `k = 1/4`, `c0 = s/4`,
`D = (48 + 5 s)/48`, and at `theta = 3` they are `k = 1/2`, `c0 = t/2`, `D = (4 + t)/4`
(`nb23s_k_one`, `nb23s_k_three`, `nb23s_c0_one`, `nb23s_c0_three`, `nb23s_D_one`,
`nb23s_D_three`), with exact cross-theta-stock if-and-only-if thresholds and positive boundary
stocks and reversal witnesses.

`CrossThetaThreeFifthsThirtySecondGeneral.lean` (namespace
`SafeAgents.TwoRates.CrossThetaThreeFifthsThirtySecondGeneral`): general-exponent cross-discount
comparisons on the fresh non-balanced three-round slice `a = 3/5`, `g = 1/32`, keeping
`theta > 0` arbitrary. The first-interior base is `5/64` and the geometric base `1/32`; with
`s = sqrt 5`, `r = sqrt 2`, `q = sqrt s` and `u = sqrt r`, at `theta = 1` the values are
`k = r/8`, `c0 = s/8`, `D = (320 + 16 s + 2 s r)/320`, and at `theta = 3` they are
`k = r u/4`, `c0 = q r/4`, `D = (40 + 4 q r + 2 q u)/40` (`nb35s_k_one`, `nb35s_k_three`,
`nb35s_c0_one`, `nb35s_c0_three`, `nb35s_D_one`, `nb35s_D_three`). The no-ban regime
(`nb35s_threshold`, `nb35s_ban_eq_zero`, `nb35s_plan_eq_cand`), strict prefix decrease and suffix
increase (`nb35s_prefix_one_strictAnti`, `nb35s_prefix_two_strictAnti`,
`nb35s_suffix_one_strictMono`, `nb35s_suffix_two_strictMono`, `nb35s_prefix_full`) and the exact
cross-theta-stock if-and-only-if thresholds are proved
(`nb35s_crossThetaStock_prefix_one_three_one_iff`,
`nb35s_crossThetaStock_prefix_two_three_one_iff`,
`nb35s_crossThetaStock_suffix_one_one_three_iff`,
`nb35s_crossThetaStock_suffix_two_one_three_iff`).

`WaitWeightFifteenthMomentAndSixthBinomialIndexMoments.lean` (namespace
`SafeAgents.TwoRates.WaitWeightFifteenthMomentAndSixthBinomialIndexMoments`): the exact fifteenth
wait-weight moment with its Eulerian and correction polynomials and recursion
`waitWeightFifteenthQ_rec`, the division-free identity `waitWeight_fifteenthMoment` for arbitrary
real rates and every horizon and its diagonal Faulhaber form `waitWeight_fifteenthMoment_diag`.
The sixth-index-weighted binomial development uses one general falling-factorial summation lemma
(`binomial_falling_pow_sum`) with Stirling coefficients `1, 31, 90, 65, 15, 1`, the sixth-power sum
`binomial_sixth_pow_sum` and the shifted sum `binomial_sixth_mul_pow_sum`, yielding the all-order
generating identities `waitWeight_binomial_sextic_index_generating`,
`waitWeight_binomial_sextic_index_sum`,
`waitWeight_binomial_cross_sextic_index_generating` and
`waitWeight_binomial_cross_sextic_index_sum`.


`CrossThetaFourFifthsThirtySecondGeneral.lean` (namespace
`SafeAgents.TwoRates.CrossThetaFourFifthsThirtySecondGeneral`): general-exponent cross-discount
comparisons on the fresh non-balanced three-round slice `a = 4/5`, `g = 1/32`, keeping
`theta > 0` arbitrary. The first-interior base is `5/32` and the geometric base `1/32`; with
`s = sqrt 5`, `r = sqrt 2`, `q = sqrt s` and `u = sqrt r`, at `theta = 1` the values are
`k = r/8`, `c0 = s r/8`, `D = (160 + s + 4 s r)/160`, and at `theta = 3` they are `k = r u/4`,
`c0 = q r u/4`, `D = (40 + q r + 2 q r u)/40` (`nb45s_k_one`, `nb45s_k_three`, `nb45s_c0_one`,
`nb45s_c0_three`, `nb45s_D_one`, `nb45s_D_three`). The strict no-ban regime, closed forms for
every dated use and for both prefixes and suffixes, strict prefix decrease and suffix increase
between arbitrary `0 < theta < theta'` at every positive stock, the exact algebraic
cross-theta-stock if-and-only-if thresholds and positive boundary stocks and reversal witnesses are
proved (`nb45s_threshold`, `nb45s_ban_eq_zero`, `nb45s_plan_eq_cand`,
`nb45s_prefix_one_strictAnti`, `nb45s_prefix_two_strictAnti`, `nb45s_suffix_one_strictMono`,
`nb45s_suffix_two_strictMono`, `nb45s_prefix_full`,
`nb45s_crossThetaStock_prefix_one_three_one_iff` and the remaining theorems).

`WaitWeightSixteenthMomentAndSeventhBinomialIndexMoments.lean` (namespace
`SafeAgents.TwoRates.WaitWeightSixteenthMomentAndSeventhBinomialIndexMoments`): the exact sixteenth
wait-weight moment with its Eulerian and correction polynomials and recursion
`waitWeightSixteenthQ_rec`, the division-free identity `waitWeight_sixteenthMoment` for arbitrary
real rates and every horizon and its diagonal Faulhaber form `waitWeight_sixteenthMoment_diag`. The
seventh-index-weighted binomial development uses the shifted falling-factorial power sums
`binomial_seventh_pow_sum` and `binomial_seventh_mul_pow_sum`, giving the all-order generating
identities `waitWeight_binomial_septic_index_generating`,
`waitWeight_binomial_septic_index_sum`,
`waitWeight_binomial_cross_septic_index_generating` and
`waitWeight_binomial_cross_septic_index_sum`.


`CrossThetaFiveSixthsSixteenthGeneral.lean` (namespace
`SafeAgents.TwoRates.CrossThetaFiveSixthsSixteenthGeneral`): general-exponent cross-discount
comparisons on the fresh non-balanced three-round slice `a = 5/6`, `g = 1/16`, keeping
`theta > 0` arbitrary. The first-interior base is `3/8` and the geometric base `1/16`; with
`s = sqrt 6` and `q = sqrt s`, at `theta = 1` the values are `k = 1/4`, `c0 = s/4`,
`D = (96 + 5 s)/96`, and at `theta = 3` they are `k = 1/2`, `c0 = q/2`, `D = (24 + 3 q)/24`
(`nb56s_k_one`, `nb56s_k_three`, `nb56s_c0_one`, `nb56s_c0_three`, `nb56s_D_one`, `nb56s_D_three`).
The strict no-ban regime, closed forms for every theta, strict prefix decrease and suffix increase
at every positive stock, and the exact cross-theta-stock if-and-only-if thresholds are proved under
the `nb56s_` prefix.

`WaitWeightSeventeenthMomentAndEighthBinomialIndexMoments.lean` (namespace
`SafeAgents.TwoRates.WaitWeightSeventeenthMomentAndEighthBinomialIndexMoments`): the exact
seventeenth wait-weight moment with its Eulerian and correction polynomials and recursion
`waitWeightSeventeenthQ_rec`, the division-free identity `waitWeight_seventeenthMoment` for
arbitrary real rates and every horizon and its diagonal Faulhaber form
`waitWeight_seventeenthMoment_diag`. The eighth-index-weighted binomial development uses the
shifted falling-factorial sums `binomial_eighth_pow_sum` and `binomial_eighth_mul_pow_sum`, giving
the all-order generating identities `waitWeight_binomial_octic_index_generating`,
`waitWeight_binomial_octic_index_sum`, `waitWeight_binomial_cross_octic_index_generating` and
`waitWeight_binomial_cross_octic_index_sum` (a parallel file with the same nine declarations in a
different namespace was left out).


`WaitWeightEighteenthMomentAndNinthBinomialIndexMoments.lean` (namespace
`SafeAgents.TwoRates.WaitWeightEighteenthMomentAndNinthBinomialIndexMoments`): the exact
eighteenth wait-weight moment with its Eulerian and correction polynomials and recursion
`waitWeightEighteenthQ_rec`, the division-free identity `waitWeight_eighteenthMoment` for arbitrary
real rates and every horizon and its diagonal Faulhaber form `waitWeight_eighteenthMoment_diag`.
The ninth-index-weighted binomial development uses the shifted falling-factorial sums
`binomial_ninth_pow_sum` and `binomial_ninth_mul_pow_sum`, giving the all-order generating
identities `waitWeight_binomial_ninth_index_generating`,
`waitWeight_binomial_ninth_index_sum`,
`waitWeight_binomial_cross_ninth_index_generating` and
`waitWeight_binomial_cross_ninth_index_sum`.

`CrossThetaEightNinthsEighteenthGeneral.lean` (namespace
`SafeAgents.TwoRates.CrossThetaEightNinthsEighteenthGeneral`): general-exponent cross-discount
comparisons on the fresh non-balanced three-round slice `a = 8/9`, `g = 1/18`, keeping
`theta > 0` arbitrary. The first-interior base is `1/2` and the geometric base `1/18`; with
`S = sqrt 2`, `Q = sqrt S` and `T = sqrt 3`, at `theta = 1` the values are `k = S/6`, `c0 = S/2`,
`D = (55 + 3 S)/54`, and at `theta = 3` they are `k = Q^3 T/6`, `c0 = Q^3/2`,
`D = (54 + 3 Q^3 + Q^2 T)/54` (`nb89s_k_one`, `nb89s_k_three`, `nb89s_c0_one`, `nb89s_c0_three`,
`nb89s_D_one`, `nb89s_D_three`). The strict no-ban regime, closed forms for every theta, strict
prefix decrease and suffix increase at every positive stock, and the exact cross-theta-stock
if-and-only-if thresholds are proved under the `nb89s_` prefix (96 theorems).

`WaitWeightNineteenthMomentAndTenthBinomialIndexMoments.lean` (namespace
`SafeAgents.TwoRates.WaitWeightNineteenthMomentAndTenthBinomialIndexMoments`): the exact
nineteenth wait-weight moment with its Eulerian and correction polynomials and recursion
`waitWeightNineteenthQ_rec`, the division-free identity `waitWeight_nineteenthMoment` for arbitrary
real rates and every horizon and its diagonal Faulhaber form `waitWeight_nineteenthMoment_diag`.
The tenth-index-weighted binomial development uses the shifted falling-factorial sums
`binomial_tenth_pow_sum` and `binomial_tenth_mul_pow_sum`, giving the all-order generating
identities `waitWeight_binomial_tenth_index_generating`,
`waitWeight_binomial_tenth_index_sum`,
`waitWeight_binomial_cross_tenth_index_generating` and
`waitWeight_binomial_cross_tenth_index_sum`.

`CrossThetaNineTenthsTwentiethGeneral.lean` (namespace
`SafeAgents.TwoRates.CrossThetaNineTenthsTwentiethGeneral`): general-exponent cross-discount
comparisons on the fresh non-balanced three-round slice `a = 9/10`, `g = 1/20`, `K = 3`, keeping
`theta > 0` arbitrary. The first-interior base is `g/(1-a) = 1/2`, so
`c0 = (1/2)^(1/(theta+1))`, `k = (1/20)^(1/(theta+1))` and `D = 1 + (1/10) c0 (1+k)`; with
`s = sqrt 2`, `t = sqrt 5`, `q = sqrt s = 2^(1/4)` and `u = (1/20)^(1/4)`, at `theta = 1` the
values are `k = t/10`, `c0 = s/2`, `D = (200 + 10 s + s t)/200`, and at `theta = 3` they are
`k = u`, `c0 = q^3/2`, `D = (20 + q^3 + q^3 u)/20` (`nb910s_k_one`, `nb910s_c0_one`,
`nb910s_D_one`, `nb910s_k_three`, `nb910s_c0_three`, `nb910s_D_three`). The strict no-ban regime,
closed forms for every theta, strict prefix decrease and suffix increase at every positive stock,
and the four exact cross-theta-stock if-and-only-if thresholds with boundary stocks and reversal
witnesses are proved under the `nb910s_` prefix (98 theorems; m7's parallel `M7` file was left
out).

`WaitWeightTwentiethMomentAndEleventhBinomialIndexMoments.lean` (namespace
`SafeAgents.TwoRates.WaitWeightTwentiethMomentAndEleventhBinomialIndexMoments`): the exact
twentieth wait-weight moment with explicit Eulerian polynomial `waitWeightTwentiethP(a, g)` and
correction polynomial `waitWeightTwentiethQ` built from nineteen homogeneous `(a - g)^j` blocks,
with recursion `waitWeightTwentiethQ_rec`, the division-free identity `waitWeight_twentiethMoment`
for arbitrary real rates and every horizon and its diagonal Faulhaber form
`waitWeight_twentiethMoment_diag` (denominator `6930`, leading polynomial
`165 K^18 + 1485 K^17 + 3465 K^16` and lower terms). The eleventh-index-weighted binomial
development uses the Stirling coefficients `1, 1023, 28501, 145750, 246730, 179487, 63987, 11880,
1155, 55, 1` and the shifted falling-factorial sums `binomial_eleventh_pow_sum` and
`binomial_eleventh_mul_pow_sum`, giving the single-sequence and cross-convolution generating
identities and their values at `x = 1` (`waitWeight_binomial_eleventh_index_generating`,
`waitWeight_binomial_eleventh_index_sum`,
`waitWeight_binomial_cross_eleventh_index_generating`,
`waitWeight_binomial_cross_eleventh_index_sum`).

`CrossThetaElevenTwelfthsTwentyFourthGeneral.lean` (namespace
`SafeAgents.TwoRates.CrossThetaElevenTwelfthsTwentyFourthGeneral`): general-exponent cross-discount
comparisons on the fresh non-balanced three-round slice `a = 11/12`, `g = 1/24`, `K = 3`, keeping
`theta > 0` arbitrary. The first-interior base is `1/2`; with `S = sqrt 2`, `T = sqrt 6`,
`Q = 2^(1/4)` and `U = (1/24)^(1/4)`, at `theta = 1` the values are `k = T/12`, `c0 = S/2`,
`D = (288 + 12 S + S T)/288`, and at `theta = 3` they are `k = U`, `c0 = Q^3/2`,
`D = (24 + Q^3 + Q^3 U)/24` (`nb1112s_k_one`, `nb1112s_c0_one`, `nb1112s_D_one`,
`nb1112s_k_three`, `nb1112s_c0_three`, `nb1112s_D_three`). The strict no-ban regime, closed forms
for dated, prefix and suffix use, strict prefix decrease and suffix increase at every positive
stock, all eight exact prefix and suffix specialisations, four exact cross-theta-stock
if-and-only-if thresholds, positive boundary stocks and reversal witnesses are proved under the
`nb1112s_` prefix (98 theorems).

`WaitWeightTwentyFirstMomentAndTwelfthBinomialIndexMoments.lean` (namespace
`SafeAgents.TwoRates.WaitWeightTwentyFirstMomentAndTwelfthBinomialIndexMoments`): the exact
twenty-first wait-weight moment with explicit degree-twenty Eulerian polynomial
`waitWeightTwentyFirstP(a, g)` and correction polynomial `waitWeightTwentyFirstQ` built from
twenty homogeneous `(a - g)^j` blocks, with recursion `waitWeightTwentyFirstQ_rec`, the
division-free identity `waitWeight_twentyFirstMoment` for arbitrary real rates and every horizon
and its diagonal Faulhaber form `waitWeight_twentyFirstMoment_diag` (denominator `660`, leading
polynomial `30 K^18 + 270 K^17 + 585 K^16` and lower terms). The twelfth-index-weighted binomial
development uses the Stirling coefficients `1, 2047, 86526, 611501, 1379400, 1323652, 627396,
159027, 22275, 1705, 66, 1` and the shifted falling-factorial sums `binomial_twelfth_pow_sum` and
`binomial_twelfth_mul_pow_sum`, giving the single-sequence and cross-convolution generating
identities and their values at `x = 1` (`waitWeight_binomial_twelfth_index_generating`,
`waitWeight_binomial_twelfth_index_sum`,
`waitWeight_binomial_cross_twelfth_index_generating`,
`waitWeight_binomial_cross_twelfth_index_sum`). A parallel file with the same nine declarations
in the same namespace was left out.

`CrossThetaThirteenFourteenthsTwentyEighthGeneral.lean` (namespace
`SafeAgents.TwoRates.CrossThetaThirteenFourteenthsTwentyEighthGeneral`): general-exponent
cross-discount comparisons on the fresh non-balanced three-round slice `a = 13/14`, `g = 1/28`,
`K = 3`, keeping `theta > 0` arbitrary. The first-interior base is `1/2`; with `S = sqrt 2`,
`T = sqrt 7`, `Q = 2^(1/4)` and `U = (1/28)^(1/4)`, at `theta = 1` the values are `k = T/14`,
`c0 = S/2`, `D = (392 + 14 S + S T)/392`, and at `theta = 3` they are `k = U`, `c0 = Q^3/2`,
`D = (28 + Q^3 + Q^3 U)/28` (`nb1314s_k_one`, `nb1314s_c0_one`, `nb1314s_D_one`,
`nb1314s_k_three`, `nb1314s_c0_three`, `nb1314s_D_three`). The strict no-ban regime, closed forms
for dated, prefix and suffix use, strict prefix decrease and suffix increase at every positive
stock, all eight exact prefix and suffix specialisations, four exact cross-theta-stock
if-and-only-if thresholds, positive boundary stocks and reversal witnesses are proved under the
`nb1314s_` prefix.

`CrossThetaFifteenSixteenthsThirtySecondGeneral.lean` (namespace
`SafeAgents.TwoRates.CrossThetaFifteenSixteenthsThirtySecondGeneral`): general-exponent
cross-discount comparisons on the fresh non-balanced three-round slice `a = 15/16`, `g = 1/32`,
`K = 3`, keeping `theta > 0` arbitrary. The first-interior base is `g/(1-a) = 1/2`; with
`S = sqrt 2`, `Q = 2^(1/4)` and `U = (1/32)^(1/4)`, at `theta = 1` the values are `k = S/8`,
`c0 = S/2`, `D = (129 + 4 S)/128`, and at `theta = 3` they are `k = U`, `c0 = Q^3/2`,
`D = (32 + Q^3 + Q^3 U)/32` (`nb1516s_k_one`,
`nb1516s_c0_one`, `nb1516s_D_one`, `nb1516s_k_three`, `nb1516s_c0_three`, `nb1516s_D_three`).
The strict no-ban regime, closed dated, prefix and suffix forms, strict prefix decrease and
suffix increase at every positive stock, all exact prefix and suffix specialisations, four
exact cross-theta-stock if-and-only-if thresholds, positive boundary stocks and reversal
witnesses are proved under the `nb1516s_` prefix (94 theorems).

`CrossThetaSeventeenEighteenthsThirtySixthGeneral.lean` (namespace
`SafeAgents.TwoRates.CrossThetaSeventeenEighteenthsThirtySixthGeneral`): general-exponent
cross-discount comparisons on the fresh non-balanced three-round slice `a = 17/18`, `g = 1/36`,
`K = 3`, keeping `theta > 0` arbitrary. The first-interior base is `g/(1-a) = 1/2`; with
`S = sqrt 2`, `T = sqrt 3` and `Q = 2^(1/4)`, at `theta = 1` the values are `k = 1/6`,
`c0 = S/2`, `D = (216 + 7 S)/216`, and at `theta = 3` they are `k = Q^2 T/6`, `c0 = Q^3/2`,
`D = (108 + 3 Q^3 + Q T)/108` (`nb1718s_k_one`, `nb1718s_c0_one`, `nb1718s_D_one`,
`nb1718s_k_three`, `nb1718s_c0_three`, `nb1718s_D_three`). The strict no-ban regime, closed
dated, prefix and suffix forms, strict prefix decrease and suffix increase at every positive
stock, all exact prefix and suffix specialisations, four exact cross-theta-stock
if-and-only-if thresholds, positive boundary stocks and reversal witnesses are proved under the
`nb1718s_` prefix (106 declarations).

**The account on finite graphs with cycles** [Lean]. `TwoRatesCycleAccount.lean` (namespace
`SafeAgents.TwoRates.CycleAccount`): `playProd`, `playTransfer`, `playAppend` and `playOffset`
with the affine law `playTransfer_eq_offset_add_mul`
(`playTransfer u ρ p m = playOffset u ρ p + playProd ρ p * m`, hence `account_eq_offset_add_prod`),
the monoid action `playTransfer_playAppend`, associativity `playAppend_assoc`, nonnegativity and
monotonicity (`playProd_nonneg`, `playOffset_nonneg`, `playTransfer_mono`), and the repetition
`playRepeat` with `playProd_playRepeat`, the iterate identity `playTransfer_playRepeat` and the
linear-growth lemma `playTransfer_playRepeat_ge_linear` (for product at least one,
`m + n * playOffset c ≤ playTransfer (playRepeat c n) m`); hence unboundedness from a reachable
cycle of positive length, product at least one and positive offset
(`unbounded_of_reachable_cycle_pos_offset`), positive account
(`unbounded_of_reachable_cycle_pos_account`) or positive terminal increment
(`unbounded_of_reachable_cycle_endpoint_pos`).

`TwoRatesCycleAccountUnbounded.lean` (namespace `SafeAgents.TwoRates.CycleAccountUnbounded`):
`prod`, `append`, `transfer` and the cycle gain `cycleGain u ρ c = account c − prod c * u v`
with the affine law `account_append_cycle` (`account (append p c) = prod c * account p +
cycleGain c`); exact linear growth at product one (`account_repeatCycle_of_prod_eq_one`), the
exponential lower bound `pow_mul_account_one_le_account_repeatCycle` and the two unboundedness
theorems `unbounded_of_one_lt_prod` and `unbounded_of_prod_eq_one`, with reachable-cycle wrappers
and corollaries when a visited vertex has positive increment and the cycle factors are positive
(`cycleGain_pos_of_visits`, `unbounded_of_one_lt_prod_of_visits`,
`unbounded_of_reachable_cycle_prod_eq_one_of_visits`).

`TwoRatesCycleErasure.lean` (namespace `SafeAgents.TwoRates.CycleErasure`): every finite walk in
a finite graph decomposes into a nodup residual path and simple cycles with the exact edge-product
and length identities (`edgeProd`, `closeCycle`, `IsSimpleCycle`, `PreDecomposition`,
`Decomposition`, `exists_decomposition`), and when every reachable simple cycle has product below
one the reachable simple-cycle products have a uniform bound `q < 1`
(`exists_reachable_cycle_max`); `exists_nodup_edgeProd_max` bounds products of nodup paths.

`TwoRatesCycleAccountBellman.lean` (namespace `SafeAgents.TwoRates.CycleAccountBellman`): a
nonnegative vertex potential satisfying the one-step Bellman inequality bounds the account of
every finite play (`Potential`, `account_le_of_potential`, `account_bounded_of_potential`) and
every finite-horizon value `horizonValue` (`account_le_horizonValue`,
`horizonValue_le_of_potential`), with no acyclicity assumption.

**The account on finite graphs with cycles: boundedness** [Lean]. `TwoRatesCycleAccountBounded.lean`
(namespace `SafeAgents.TwoRates.CycleAccountBounded`): target lists `targets`, `endpoint`,
`transfer`, `factorProd` and the identity `account_eq_transfer_targets`; a block contraction
`exists_long_block_contraction` (some uniform block length `L` has every block product at most
`Q < 1` when every reachable simple cycle has product below one) and `transfer_le_of_block_contraction`
give the affine recurrence bound; hence `account_bounded_of_reachable_simpleCycles_lt_one`:
for a finite vertex type, nonnegative `u ≤ M` and `ρ ≤ R`, if every reachable simple cycle has
`edgeProd ρ (closeCycle c) < 1` then there is `C` with `p.account u ρ ≤ C` for every play from `s₀`.

`TwoRatesCycleAccountBoundedAux.lean` (same namespace): a closed play acts as multiplication by
its product plus its gain (`transfer_cycle_eq_prod_mul_add_cycleGain`); a product-one zero-gain
cycle is the identity transfer (`transfer_cycle_eq_id_of_prod_eq_one_of_cycleGain_eq_zero`) and
has zero increments at every visited vertex (`increment_eq_zero_of_unit_cycle_of_cycleGain_eq_zero`,
`increment_eq_zero_of_visits_of_unit_cycle_of_cycleGain_eq_zero`); a product-one cycle has
positive factors on every edge (`edgeFactorsPos_of_prod_eq_one`).

`TwoRatesCycleAccountBoundedPaths.lean` (same namespace): a Quiver-path foundation for a
Floyd–Warshall closure: `pathProd`, `pathTransfer`, `pathOffset`, `pathAccount` with the affine
and composition laws (`pathTransfer_eq_offset_add_prod`, `pathOffset_comp`), target and internal
vertex lists (`pathTargets`, `pathInternal`, `PathInternalSubset`) and their composition and
insertion lemmas (`mem_pathInternal_comp_left`, `pathInternalSubset_insert_of_notMem`).

**The account on finite graphs with cycles: partial critical case** [Lean].
`TwoRatesCycleAccountCritical.lean` (namespace `SafeAgents.TwoRates.CycleAccountCritical`): a
reachable-edge Bellman certificate `account_le_of_reachable_potential`,
`account_bounded_of_reachable_potential`; closed walks `IsClosedWalk`, duplicate splitting
`duplicate_exists_split`, `isChain_erase_middle`, `edgeProd_erase_middle`, and the factorisation
of a closed walk into simple cycles (`exists_simpleCycle_factors`).
`TwoRatesCycleAccountCriticalAux.lean` (same namespace): list-account algebra (`contrib_nonneg`,
`contrib_eq_zero_of_not_mem`, `contrib_eq_zero_of_increment_eq_zero`, `exists_first_split`,
`contrib_append_of_not_mem`, `listAccount_eq_sum_contrib`, `listAccount_cons_eq_transfer`,
`account_eq_listAccount`), duplication splitting `duplicate_split` (its copy of the erase identity
is `edgeProd_erase_middle'`), the closed-residual
representation `closed_residual_rep`, and product bounds on closed walks from reachable simple
cycles (`edgeProd_closed_le_one`, `edgeProd_closed_le_of_lt_one`).

**The account on finite graphs with cycles: contribution algebra** [Lean].
`TwoRatesCriticalContribution.lean` (namespace `SafeAgents.TwoRates.CriticalContribution`):
play construction from a vertex chain (`consPlay`, `playOfChain`, `visits_of_mem_playOfChain`),
the transport lemmas `eqRec_target_length`, `eqRec_target_prod`, `eqRec_target_visits`, the
consequence that a unit-product closed chain has zero increment at every visited vertex
(`increment_eq_zero_of_mem_closed_of_prod_eq_one`), and the per-vertex contribution algebra:
`edgeProd_snoc` (edge product of a snoc), `contrib_snoc` (appending one vertex scales all old
contributions and adds the new one) and `contrib_append_scale` (appending a suffix scales all
earlier contributions by the suffix product and adds the suffix's own).

**The account on finite graphs with cycles: critical boundedness** [Lean].
`TwoRatesCycleAccountCriticalBounded.lean` (namespace `SafeAgents.TwoRates.CriticalBoundedDone`):
given a finite vertex type, `0 ≤ u ≤ M`, `0 ≤ ρ ≤ R`, if every reachable simple cycle has
`edgeProd ρ (closeCycle c) ≤ 1` and every reachable positive-length cycle `c` with `prod ρ c = 1`
has `cycleGain u ρ c = 0`, then there is `C` with `p.account u ρ ≤ C` for every finite play from
`s₀` (`account_bounded_of_reachable_simpleCycles_le_one_of_cycleGain_eq_zero`). The proof builds a
uniform `q < 1` for strict reachable simple cycles (`exists_strict_reachable_cycle_max`) and a
bound `D ≥ 1` on reachable products (`exists_reachable_edgeProd_max`), shows closed walks at a
vertex with `0 < u w` have product below one (`edgeProd_closed_lt_one_of_increment_pos`) and hence
at most `q` (`edgeProd_closed_le_of_increment_pos`), bounds each vertex contribution by a
last-occurrence geometric recurrence (`contrib_end_le`, `contrib_le`), and sums
`∑ w, D * (u w / (1 − q))` using `account_eq_listAccount` and `listAccount_eq_sum_contrib`.

**The continuous-stock plan: variational preliminaries** [Lean].
`TwoRatesContinuousOptimality.lean` (namespace `SafeAgents.TwoRates.ContinuousOptimality`):
`planValue A n t = ∫ s in Ioi t, exp(−A(s−t)) n s`, `planLoss A ωr θ n =
∫ t in Ioi 0, exp(−ωr t) (planValue A n t)^(−θ)`, finite-horizon `planLossTo`;
`convexOn_rpow_neg`, `rpow_neg_tangent`; `planValue_use` equals `count`
(`planValue_use_of_ban_le`, `planValue_use_of_lt_ban`, `planValue_use_pos`); the closed forms
`planLoss_use_eq`, `planLoss_use_eq_original_rates`, `planLoss_use_eq_totalUseIntegral_div`;
`integral_triangular_swap` and the first-variation identity `first_variation_identity`
(`∫ exp(−ωr t) θ count^(−θ−1) (planValue use − planValue n') = ∫ (use − n') marginal` under
integrability). `TwoRatesContinuousOptimalityAnalytic.lean` (same namespace): `IsPlan`, `value`,
`lossIntegrand`, `loss`, linearity and measurability (`value_add`, `value_const_mul`,
`continuousOn_value`, `aestronglyMeasurable_value`), `value_pos_iff_support_pos`, integrability
criteria (`integrableOn_lossIntegrand_of_lower_bound`, `integrableOn_lossIntegrand_of_plan`),
monotonicity of loss in the tail value (`loss_le_loss_of_value_le`). The full variational
optimality theorem combining these with the marginal-price certificate is not yet assembled.

**The continuous-stock plan: least-loss assembly pieces** [Lean].
`TwoRatesContinuousLeastLoss.lean` (namespace `SafeAgents.TwoRates.ContinuousLeastLoss`):
bridges `value_eq_planValue`, `loss_eq_planLoss`, `value_use_eq_count`, `loss_use_eq`,
`loss_use_eq_original_rates`, `loss_use_eq_totalUseIntegral_div`, integrability of the explicit
loss integrand and the claim predicates `PlanLossLeastLossClaim`, `AnalyticLeastLossClaim`.
`TwoRatesContinuousLeastLossAux.lean` (same namespace): `variationWeight_count_eq_after`,
`variationWeight_count_le`, `isPlan_use`, `integral_use_eq_totalUseIntegral`, tail integrability
`integrableOn_use_tailIntegrand`, `integrableOn_plan_tailIntegrand`, continuity and integrability
of the triangular kernels (`integrable_triangular_exp_mul_add`,
`integrable_triangular_variationKernel`). `TwoRatesContinuousLeastLossBounds.lean` (same
namespace): measurability and bounds for the variation weight, integrals
`integral_exp_neg_mul_sub`, and `integrable_triangular_mul_exp_of_bounded`.
`TwoRatesContinuousLeastLossAudit.lean` (namespace `.Audit`): down-scalings of the explicit plan
satisfy the analytic hypotheses and have strictly larger loss
(`scaled_use_satisfies_leastLoss_hypotheses`, `loss_use_lt_loss_scaled_use`,
`planLoss_use_lt_planLoss_scaled_use`, `planLoss_use_le_planLoss_scaled_use`). The general
least-loss inequality for an arbitrary admissible plan is still not assembled.

**The continuous-stock plan: least-loss optimality** [Lean].
`TwoRatesContinuousLeastLossFinal.lean` (namespace `SafeAgents.TwoRates.ContinuousLeastLossFinal`):
the pointwise tangent bound `lossIntegrand_use_add_variation_le`, integrability of the variation
weight times the value difference (`integrableOn_variationWeight_value_sub`), the marginal
integral lower bound `integral_use_sub_mul_marginal_nonneg`, and the least-loss theorems
`loss_use_le_loss` and `planLoss_use_le_planLoss`: for `A, ωr, θ > 0`, an admissible plan `n'`
(`IsPlan`), total use at most `totalUseIntegral A ωr θ`, positive tail values and integrable loss,
the explicit plan `use A ωr θ` has least loss.
`TwoRatesContinuousLeastLossFinalExplicit.lean` (namespace
`SafeAgents.TwoRates.ContinuousLeastLossFinal.ExplicitPlan`): explicit-plan consequences
(`explicit_isPlan_use`, `explicit_loss_use_eq`, `explicit_loss_use_eq_original_rates`,
`explicit_loss_use_eq_totalUseIntegral_div`, `use_mul_marginal_eq_price_mul_use`,
`integrableOn_use_mul_marginal`, `integral_use_mul_marginal_eq`).

## References

* Kydland, F. E. and Prescott, E. C. (1977) 'Rules Rather than Discretion: The Inconsistency of
  Optimal Plans', *Journal of Political Economy*, 85(3), pp. 473–491.
  https://doi.org/10.1086/260580
* Loewenstein, G. (1987) 'Anticipation and the Valuation of Delayed Consumption', *The Economic
  Journal*, 97(387), pp. 666–684. https://doi.org/10.2307/2232929
* Marcet, A. and Marimon, R. (2019) 'Recursive Contracts', *Econometrica*, 87(5), pp. 1589–1631.
  https://doi.org/10.3982/ECTA9902

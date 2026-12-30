# Two rates: how fast the future fades for a person, and for the robot

*30 December 2026. A proposal, written down after a question of the user. The sums, the loss-sum bounds, the `a < g` / `g ≤ a` sum criteria, the equality case, the bound on the growth of assets and the first case of choices during the wait are in Lean
(`Trial/Power/Axioms/TwoRates.lean`), as are the ranges in which A and B hold together; the mere wait in the metric of the main theorem is in
`Trial/Power/Axioms/TwoRatesWait.lean` (`V` and `V_L` of a wait, the difference of `V_L` as
`g^K` times the `promiseSum`, and the two criteria for one promise: never pays if `a < g` and
the later loss is above the bound, pays from some `K₀` on if `g ≤ a < 1`; Axiom B on the mere
wait holds for `g ≤ a < 1` and fails for `a < g`), and Theorem C in rounds in
`Trial/Power/Axioms/TwoRatesRounds.lean` (the exchange condition). The axioms are not
yet stated on a model; waits of all laws are begun in `Trial/Power/Axioms/TwoRatesLaws.lean`
(Jensen's inequality `(disc ω_H d)^ζ ≤ disc (ζ ω_H) d` for `ζ ≥ 1`; `a < g` for every law if
`ω_r < ζ ω_H`; and a sure or two-point stay with `a ≥ g` if `ζ ω_H ≤ ω_r` or `ζ < 1`; so the
factor condition for stays of all laws holds exactly if `ζ ≥ 1` and `ω_r < ζ ω_H`; for
`m a > 1` the loss sum is bounded exactly if `(m a)^θ g > 1`, and A′ (at most linear growth)
holds exactly if `a ≤ g`, that is `ω_r ≤ ζ ω_H`; equal rates give `ζ > 1`; the account of Section 9 on a
mere wait is bounded exactly if `a < g`).
**[by hand]** marks what is derived here, **[computed]** the numbers of `tools/rates/two_rates.py`.
The axioms are versions side by side; none is chosen (rulings 46 and 119).*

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
* *The wait grows in proportion to the number of bits, for all rates.* If people use what they may
  use, the least-loss plan allows nothing at first and then everything on one date, after the time
  `(θ b ln 2 + ln(1 + ω_r/(η ω_H))) / (ω_r + η ω_H)`. For `η = ζ = 2` and two rates of 1 % a year
  these are 245, 2324 and 23118 years for 10, 100 and 1000 bits. So no rates meet Axiom B. Use in
  portions does not help here: a part that is used earlier raises the power at no moment and lowers
  it from then on until the last date.
* *Levelling off.* If the bits level off with the amount that is used at a time, the use at the end
  is spread out, after a ban that still grows with the total. If they level off in all, at `b̄`
  bits, the wait is the one for `b̄` bits.
* *Growth.* If the resource grows at the rate `r_x`, waiting raises even the power now as soon as
  the resource has more than `ζ ω_H/(r_x ln 2)` bits (1.4 bits if both rates are 2 % a year), until
  the bits level off.
* *What the rates still decide* is `ρ = η ω_H/ω_r`. At the start the least-loss plan holds back the share
  `ρ/(1 + ρ)` of the bits. And a promise that is made early enough pays at the price of all later
  power as soon as it has about `ρ` times as many bits as the other options. So "at most the share
  `β` is held back" and "no promise of up to `q` times the other power is worth all later power"
  hold together for `q ≤ η ω_H/ω_r ≤ β/(1 − β)`.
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

**Theorem C [by hand; the plan checked by computation].** In the least-loss plan nothing may be used
before the time

    T₀ = ln(1 + η/ζ + ω_r/(ζω_H)) / (ω_r + ηω_H).

From then on the part `ζω_r/(ζ+η)` of what is left is used per unit of time, and people have

    (1/ζ) log₂(1 + (ζ+η) ω_H/ω_r)

bits less power than if they could use everything that is left at once.

*Why.* Let `A = ζω_H`, and let `M(t) = ∫_0^t e^(−A(t−s)) e^(−ω_r s) θ V(s)^(−θ−1) ds` be what one
more option at the time `t` is worth. The problem is convex, so a plan has least loss if `M ≤ λ` for some
`λ`, with equality where something is used. `M′ = −A M + e^(−ω_r t) θ V^(−θ−1)`. So where `M = λ`,
`V` falls at the rate `b = ω_r/(1+θ)`, `n = (A + b) V`, and `(A + b) V/b` is left. Before `T₀`
nothing is used, `V` grows at the rate `A`, and `M` rises until it reaches `λ` at `T₀`.

**The least-loss plan is a comparison object of the metric, not a rule for the robot.** `V_L` is a candidate power metric. To test what the metric itself rewards, one looks at the plan of a fixed stock that makes the metric’s loss `∫ e^(−ω_r t) V(t)^(−θ) dt` as small as possible. This is a counterfactual variational benchmark (like a maximal element of a preference relation), not a policy that any rule prescribes; the robot’s rules decide step by step (`notes/proposed-rule.md`, Section 9 below). The same distinction holds for the rounds version below.

**Axiom C(β).** After the start at most `β` bits are held back. It holds exactly if
`ω_H/ω_r ≤ (2^(ζβ) − 1)/(ζ + η)`.

In rounds let `k = γ_r^(ζ/(ζ+η))`. If from some date on something is used at every date in the least-loss plan, `V` is the
share `(1 − k)/(1 − γ_h^ζ k)` of what is left. Nothing is used at the first date exactly if
`γ_h^ζ + γ_r γ_h^(ζ+η) ≥ 1` **[by hand; computed for one case]**.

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

* *Some gain from binding stays.* For every finite `ω_H` a promise pays if its later loss is small
  enough. Only its growth with the wait can be excluded.
* *The ban at the start stays.* `T₀ > 0` for all rates. For `ζ = η = 2` and `1/ω_r = 100` years
  **[computed]**:

  | `1/ω_H` in years | 133 | 100 | 46 | 20 |
  |---|---|---|---|---|
  | ban in years | 39 | 30 | 15 | 7 |
  | a promise counts for at most … years | 200 | 100 | 30 | 11 |
  | bits held back afterwards | 1 | 1.16 | 1.64 | 2.2 |

  At the start nobody has counted on anything yet, so a release has no merit from the past. A robot
  that makes a new plan at each moment never opens the stock. Our rules decide step by step and
  foresee their own later choices. If `a + g > 1`, so for all short stays, such a robot puts off the
  release of a small asset by one stay whenever it expects to release it then **[by hand]**. How
  long the asset then stays closed is open. For a single person's pleasures this is known: people
  put them off, because looking forward to them is worth something (Loewenstein 1987).
* *Options that are hardly ever used.* An option that is used with the probability `p` counts in
  full before, and its later loss counts with the weight `p` only. So the loss in the case of use
  can be `1/p` times as great.
* *The limits of the rule within limits do not stand in for A.* A promise that pays raises `L`, so
  it touches no limit on the loss of `L`.
* *A fixed policy model does not help either.* If power is computed as if the robot always released
  everything, A costs nothing (`bindingGainsNothing`). But then the metric does not see that
  something is withheld. The stock is never opened, and people have their power on paper.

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
* If the account starts as if people had always been able to count on what they have now, there is
  no ban at the start: the stock is used at the rate of Theorem C from the first moment **[by
  hand]**.

A simpler way is one more limit in the rule within limits, on the loss of the *present* power `P`.

## 10. What could be done in Lean

What is in Lean is marked **[Lean]**; the files are under `Trial/Power/Axioms/`.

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
3. **[Lean, in part]** Theorem C in rounds: exchange a little use between two neighbouring dates.
   In Lean are the arithmetic thresholds of Axiom C(β) and of Section 7 (`bits_held_iff`,
   `range_nonempty_iff`, `bits_held_margin`, `bits_held_margin_doubling`, `theoremC_T0_pos`,
   `bits_held_pos` in `TwoRates.lean`) and the share of the count under constant use
   (`rounds_share`, `rounds_share_gamma`: `(1 − k)/(1 − γ_h^ζ k)` with `k = γ_r^(ζ/(ζ+η))`).
   The exchange argument on a finite stock is in `TwoRatesRounds.lean`: `roundLoss` and
   `RoundPlan`, the shift `shiftUse` between neighbouring dates (`roundPlan_shiftUse_pos`,
   `roundPlan_shiftUse_neg`), the exchange bracket `roundBracket` and the change of the loss under
   a shift (`roundLoss_shiftUse_le`, `roundLoss_shiftUse_neg_le`); in a plan that no other plan
   beats, `B_t ≥ 0` if something is used at date `t + 1` and `B_t ≤ 0` if something is used at
   `t` (`roundExchange_nonneg`, `roundExchange_nonpos`). So nothing is used at the first date only
   if `a + g a^(θ+1) ≥ 1` (`roundBan_first`), and where something is used at three successive
   dates the counts fall by the factor `k = g^(1/(θ+1))` (`roundGeom_of_exchange`), and from any
   date `s` on from which something is used at every date (`roundGeom_tail`,
   `roundStock_tail_geom`); at the first date, when something is used there and at date 1,
   `V_1 = (g/(1 − a))^(1/(θ+1)) V_0` (`roundFirstRatio`). The ban and the geometric counts are
   also in the discount factors of the note (`roundBan_first_gamma`,
   `roundGeom_of_exchange_gamma`: `γ_h^ζ + γ_r γ_h^(ζ+η) ≥ 1`, `V_(t+1) = γ_r^(ζ/(ζ+η)) V_t`).
   The share factor `((1 − a k) geomSum k M + k^M)⁻¹` tends to `(1 − k)/(1 − a k)`
   (`roundShare_tendsto`). When there is no ban at the start (`a + g a^(θ+1) < 1`) the explicit
   plan `roundCandV` (`V_0 = C`, `V_t = c0 C k^(t−1)` with `c0 = (g/(1 − a))^(1/(θ+1))`) is in
   Lean a plan with least loss (`roundCandV_leastLoss`, `exists_leastLossRoundPlan_of_noBan`); every date
   uses something (`roundCandV_use_pos`), the stock left from date `1` is
   `V_1 ((1 − a k) geomSum k (K − 2) + k^(K − 2))` (`roundCandV_stock_tail`), and its share tends
   to `(1 − k)/(1 − a k)` as the horizon grows (`roundCandV_share_tendsto`). In two rounds the
   ban criterion is complete: the plan with `V_0 = a R`, `V_1 = R` has least loss exactly if
   `1 ≤ a + g a^(θ+1)` (`roundBanV2_leastLoss_iff`); in one round `roundCandV_leastLoss_one`. The
   ban regime for general `K` is complete too (`TwoRatesBanPlan.lean`,
   `TwoRatesBanned.lean`): the dual certificate (`roundMarginal`,
   `roundLeastLoss_of_roundMarginal_le`, `roundLeastLoss_of_initialBan_brackets`) and the crossing
   sequence `roundBanD` (`roundBanD_succ`, `exists_roundBanD_crossing`) show that with the first
   active date `s` chosen from the first negative crossing (truncated at `K − 1`) the candidate
   `roundBanCandV` — an initial ban of `s` dates, then the geometric tail — is a plan
   (`roundBanCandV_plan`, `roundBanCandV_totalUse`) whenever `a * roundBanRho a g θ s ≤ 1`, i.e. the
   peak condition `roundPeakH a b (s + 1) ≤ roundPeakH a b s` (`roundBan_step_iff`), and has least
   loss (`roundBanCandV_leastLoss`, `exists_leastLossRoundPlan_ban`); its exchange brackets are
   nonnegative on the ban prefix (`roundBracket_roundBanCandV_prefix`) and vanish on the active
   tail (`roundBracket_roundBanCandV_tail`).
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
   Done since: a full `Proposal` instance on the stock chain (`TwoRatesStockChain.lean`) and the
   own-reference fixed point on the stock (`TwoRatesStockOwn.lean` and the files beside it,
   Section 11 below). Not done: the policy for general `K`.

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

**A full `Proposal` instance on a stock chain** [Lean]. `TwoRatesStockChain.lean` builds a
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
`TwoRatesStockOwn.lean`); a behaviour that satisfies the menu laws follows the own-reference rule
with constant power strength `β` exactly iff `x` solves `stockOwnFixedPoint γh ζ γr η β x`, that is
`x = stockOwnNext γh ζ γr η β x` (`stock_obeys_own_iff_fixedPoint`, `stock_score_hold`,
`stock_score_use`). The two-trajectory losses in closed form and their strict order are in
`TwoRatesStockOwnConstants.lean` (`stockOwnHoldLoss`, `stockOwnUseLoss`, `stockOwnStartHoldLoss`,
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

When there is no robot discounting (`γr = 0`) the equation is solved in closed form
(`Trial/Power/Axioms/TwoRatesStockOwnNoDiscount.lean`): the two full-trajectory losses coincide
(`stockOwnLoss_zero_discount`), the own reference is `ℓ_hold` (`stockOwnRef_zero_discount`,
`stockUseAfter_zero`), so the map is constant in `x` and equal to `1/(1 + exp(−β ℓ_hold))`
(`stockOwnNext_zero_discount`, `stockLogistic`), the fixed point is unique
(`stockOwnFixedPoint_zero_discount_unique`) and explicit; compared with the soft-maximum value
`1/(1 + exp(−ℓ_hold))` it lies below for `β < 1` and above for `β > 1`
(`stockOwnFixedPoint_zero_discount_lt_soft`, `soft_lt_stockOwnFixedPoint_zero_discount`), the
two rules give the same hold probability at `β = 1`
(`stock_obeys_own_hold_eq_soft_zero_discount`), so neither rule dominates the other globally
(`own_soft_ordering_depends_on_beta`), and the fixed point tends to `1` as `β → ∞`
(`stockOwnNext_zero_discount_tendsto_one`). The own reference itself is strictly below the
soft-maximum reference for the same policy (`stock_refOwn_lt_softMax_zero_discount`).

**Regularity and order of the own-reference map** [Lean]. `TwoRatesStockOwnRegularity.lean`:
the two full losses and the mixed loss on `[0,1]` are positive, the own-reference loss is
(strictly) antitone in `x` and the own reference `r(x)` is (strictly) monotone on `[0,1]`; the
map `x ↦ stockOwnNext` is continuous in `x` at every point of `[0,1]`
(`continuousOn_stockOwnNext_unit`) and continuous in `β` (`continuous_stockOwnNext_beta`). The
difference of the two power scores is `β * min (max 0 (r − ℓ_use)) (ℓ_hold − ℓ_use)`
(`stockPowerScore_gap_eq_min`, a clamped shortfall), which yields the monotonicity of the map:
nondecreasing in `x` on `[0,1]` for `β ≥ 0` (`stockOwnNext_monotoneOn_unit`) and nondecreasing
in `β` (`stockOwnNext_monotone_beta`). In `TwoRatesStockOwnOrder.lean` the fixed points therefore
have a least and a greatest element (`exists_least_stockOwnFixedPoint`,
`exists_greatest_stockOwnFixedPoint`): the least, `stockOwnLeast`, is the limit of the map
iterated from `1/2` (`stockOwnIterHalf_tendsto`), the greatest, `stockOwnGreatest`, the limit
from `1` (`stockOwnIterOne_tendsto`); every fixed point lies between them
(`stockOwnLeast_le_of_fixedPoint`, `le_stockOwnGreatest_of_fixedPoint`), and the fixed point is
unique exactly when the two extreme ones coincide (`stockOwnFixedPoint_unique_iff`). Both
extreme fixed points are nondecreasing in the strength `β` (`stockOwnLeast_mono_beta`,
`stockOwnGreatest_mono_beta`), because the map is pointwise nondecreasing in `β`. Every orbit
started in `[1/2, 1]` converges to a fixed point between the least and the greatest
(`stockOwnIterFrom`, `exists_stockOwnIterFrom_tendsto`: nondecreasing when `x₀ ≤ f x₀`,
nonincreasing when `f x₀ ≤ x₀`).

**Continuity in the strength** [Lean]. `TwoRatesStockOwnContinuity.lean` (namespace
`…OwnFixedPoint.BetaContinuity`): the limit of fixed points is a fixed point
(`stockOwnFixedPoint_of_tendsto_of_tendsto`, from joint continuity of the map in `(β, x)`); the
least fixed point is left-continuous at every `β > 0` (`continuousWithinAt_stockOwnLeast_left`)
and the greatest right-continuous at every `β ≥ 0` (`continuousWithinAt_stockOwnGreatest_right`),
each without uniqueness assumptions; at a parameter with a unique fixed point both maps are
continuous on `[0, ∞)` (`continuousWithinAt_stockOwnLeast_of_unique`,
`continuousWithinAt_stockOwnGreatest_of_unique`), in particular at every parameter satisfying
the small-strength bound (`…_of_small_beta`).

**Comparative statics in the parameters** [Lean]. `TwoRatesStockOwnComparativeStatics.lean`
(namespace `…OwnFixedPoint.ComparativeStatics`): for `x ∈ [0,1]` and `β ≥ 0` the own-reference
map is pointwise nondecreasing in `γh` (`stockOwnNext_le_of_gammah_le`) and in `η`
(`stockOwnNext_le_of_eta_le`) and pointwise nonincreasing in `ζ` (`stockOwnNext_le_of_zeta_le`)
and in `γr` (`stockOwnNext_le_of_gammar_le`); the iteration comparison lemmas
(`stockOwnLeast_le_of_next_le`, `stockOwnGreatest_le_of_next_le`) lift each to both extremes:
`stockOwnLeast` and `stockOwnGreatest` are nondecreasing in `γh` and `η` and nonincreasing in
`ζ` and `γr` (all eight theorems are in the file).

**Local continuation** [Lean]. `TwoRatesStockOwnContinuation.lean` (namespace
`…OwnFixedPoint.Continuation`): the scalar implicit-function statement
`exists_local_continuous_branch_of_hasDerivAt` — if `F β₀ x₀ = 0`, both partial derivatives
exist near `(β₀, x₀)` and are continuous there, and `∂ₓF` at `(β₀, x₀)` is nonzero, then there
is a continuous local zero branch through `x₀`, locally unique. For `γr = 0`,
`∂ₓ stockOwnPhi = 1/(1 − x) + 1/x > 0`, so every interior fixed point lies on a locally unique
continuous branch in `β` (`exists_local_stockOwnFixedPoint_branch_zero_discount`), and the
explicit logistic branch is recovered.

**The `γr` endpoints and a sufficient threshold** [Lean]. `TwoRatesStockOwnGammaR.lean`
(namespace `…OwnFixedPoint.GammaRHomotopy`): at `γr = 0` both extremes equal
`stockLogistic (β * stockHoldAfter γh ζ 0 η)` (`stockOwnLeast_zero_discount`,
`stockOwnGreatest_zero_discount`); if `r(1) ≤ ℓu` both equal `1/2`
(`stockOwnLeast_eq_half_of_ref_one_le`, `stockOwnGreatest_eq_half_of_ref_one_le`). Since
`γr² 2^(−η/ζ) ≤ stockHoldLoss` (`sq_mul_two_rpow_neg_le_stockHoldLoss`), the explicit threshold
`γr ≥ max 1 (2 / 2^(−η/ζ))` makes `r(1) ≤ ℓu` (`stockOwnRef_one_le_useAfter_of_threshold`),
hence the fixed point is uniquely `1/2` for every real `β`
(`stockOwnFixedPoint_iff_half_of_threshold`) and both extremes are `1/2`
(`stockOwnExtremes_eq_half_of_threshold`); at `γh = 3, ζ = 1, η = 3` the threshold is `γr ≥ 16`
(`stockOwnFixedPoint_iff_half_of_sixteen_le`). A caveat proved in the same file: the closure
of the graph of a monotone function need not be connected
(`not_isConnected_closure_monotoneStepGraph`: at a jump the vertical segment is missing), so a
connected-branch statement must use the filled-in graph or the fixed-point set itself.

**Discontinuity of the least branch in `β`** [Lean]. `TwoRatesStockOwnSaddleNode.lean`
(namespace `…OwnFixedPoint.SaddleNode`): at `ζ = 1`, `γr = 17/10`,
`θ = −logb 2 (81/850)`, `γh = (9/100)^(−1/θ) − 1` and `β₀ = 2 log 2` all losses are rational
(`stockOwnLoss … x = 9 (325 − 289 x)/625`), and the middle-regime equation is the cubic
`4x(325 − 289x)² − 140625(1 − x) = 4·289² (x − 25/34)² (x − 225/289)`. So `25/34` and `225/289`
are fixed points at `β₀` (`saddle_fixed_double_root`, `saddle_fixed_high_root`) and the least
fixed point at `β₀` is `25/34` (`saddle_least_critical`); for every `β > β₀` there is no fixed
point at or below `3/4` (`saddle_not_fixed_of_beta_gt`) and the least fixed point is `> 3/4`
(`saddle_least_gt_three_quarters`); the jump exceeds `1/68` (`saddle_least_jump_bound`) and
the least branch is not continuous at `β₀` (`not_continuousAt_stockOwnLeast_saddle`).

**Jumps of the extreme branches** [Lean]. `TwoRatesStockOwnJumps.lean` (namespace
`…OwnFixedPoint.Jumps`): the right limit of `stockOwnLeast` at `b ≥ 0` and the left limit of
`stockOwnGreatest` at `b > 0` are fixed points at `b`
(`stockOwnFixedPoint_rightLim_stockOwnLeast`, `stockOwnFixedPoint_leftLim_stockOwnGreatest`);
the other sides do not jump (`leftLim_stockOwnLeast`, `rightLim_stockOwnGreatest`); a strict
jump (equivalently failure of one-sided continuity, or any discontinuity at `b > 0`) gives two
distinct fixed points at `b` (`exists_two_fixedPoints_of_stockOwnLeast_lt_rightLim`,
`exists_two_fixedPoints_of_not_continuousAt_stockOwnLeast`, …); the discontinuity sets are
countable (`countable_not_continuousWithinAt_stockOwnLeast`, … from Mathlib's
`MonotoneOn.countable_not_continuousWithinAt`); the explicit saddle-node yields two fixed
points (`saddle_two_fixedPoints_of_least_discontinuity`).

**Filled graph not inside the fixed-point set** [Lean]. `TwoRatesStockOwnFilledGraph.lean`
(namespace `…M9FilledGraph`): with one-sided limits defined by sSup/sInf, at the saddle node
`(β₀, 3/4)` belongs to the completed graph of `stockOwnLeast` (`saddle_completedGraph_membership`)
while `3/4` is not a fixed point at `β₀` (`saddle_not_fixed_three_quarters`); hence filling the
vertical jump does not stay in the fixed-point set (`saddle_completedGraph_not_subset_stockOwnS`).

**Crossing structure of `φ`** [Lean]. `TwoRatesStockOwnCrossing.lean` (namespace
`…CrossingAnalysis`): `stockOwnPhi x < 0 ↔ stockOwnNext x < x` and `> 0 ↔ x < stockOwnNext x`
(`stockOwnPhi_neg_iff_lt_stockOwnNext`, `stockOwnPhi_pos_iff_stockOwnNext_lt`); a continuous
function without zeros on an open interval has constant sign
(`sign_eq_neg_or_pos_of_continuousOn_of_ne_zero_on_Ioo`), so `stockOwnNext x − x` has constant
sign between consecutive fixed points (`stockOwnNext_sign_between_consecutive_fixedPoints`)
and alternates across the three fixed points of the explicit example
(`stockOwnNext_alternates_between_three_intermediate_fixedPoints`).

**Endpoints in `γh`, `ζ`, `η`** [Lean]. `TwoRatesStockOwnParameterEndpoints.lean` (namespace
`…ParameterEndpoints`): the exact gap `H − (1 + γr) = γr² 2^(−η/ζ) − (1 + γr)(1 − (1 + γh^ζ)^(−η/ζ))`
(`stockHoldLoss_sub_useTailLoss_eq`) gives the power bound
`(1 + γr)(η/ζ) γh^ζ ≤ γr² 2^(−η/ζ)` for `r(1) ≤ ℓu`
(`stockUseTailLoss_le_stockHoldLoss_of_power_bound`,
`stockOwnRef_one_le_useAfter_of_power_bound`), hence `1/2` is the only fixed point for every
real `β` under that bound (`stockOwnFixedPoint_iff_half_of_power_bound`), and both extremes
are `1/2` (`stockOwnExtremes_eq_half_of_power_bound`). Corollaries: `θ ≤ 1` with
`(1 + γr) θ γh^ζ ≤ γr²/2` (`stockOwnFixedPoint_iff_half_of_small_theta`); small `γh`, below
`stockOwnSmallGammaHThreshold ζ γr η = (γr² 2^(−η/ζ)/((1 + γr)(η/ζ)))^(1/ζ)`
(`stockOwnFixedPoint_iff_half_of_small_gammah`, `exists_small_gammah_unique_half`); large `ζ`
for `0 < γh ≤ 1` with `2(1 + γr) η ≤ γr² ζ` (`stockOwnFixedPoint_iff_half_of_large_zeta`);
small `η` (`stockOwnFixedPoint_iff_half_of_small_eta`, `exists_small_eta_unique_half`);
e.g. `γh = 1/4`, `ζ = 1`, `γr = 1`, `η = 1` has unique fixed point `1/2`
(`stockOwnFixedPoint_iff_half_of_quarter_example`). Limits: both extreme branches tend to
`1/2` as `γh → 0⁺` (`tendsto_stockOwnExtremes_small_gammah`), as `η → 0⁺`
(`tendsto_stockOwnExtremes_small_eta`), and as `ζ → ∞` for `0 < γh ≤ 1`
(`tendsto_stockOwnExtremes_large_zeta`).

**The connected fixed-point branch through `(0, 1/2)`** [Lean].
`TwoRatesStockOwnConnectedBranch.lean` (namespace `…M3ConnectedBranch`): for `0 < γh`, `0 < ζ`,
`0 < η/ζ`, `0 ≤ γr`, the connected component of `stockOwnS = {(β,x) : β ≥ 0, 1/2 ≤ x ≤ 1,
fixed point}` through `(0, 1/2)` has strength projection exactly `[0, ∞)`
(`fst_connectedComponentIn_stockOwnS`). Proof: if `r(1/2) > ℓu` then `stockOwnDelta < 0` on
`[1/2, 1)` (`delta_neg_of_mem_Ico`), and solving the logarithmic fixed-point equation for `β`
gives the explicit preconnected branch
`fixedPointBranch = {(log ((1−x)/x)/Δ(x), x) : x ∈ [1/2, 1)}` inside `stockOwnS` through
`(0, 1/2)` (`isPreconnected_fixedPointBranch`, `fixedPointBranch_subset_stockOwnS`,
`zero_half_mem_fixedPointBranch`), and `exists_stockOwnFixedPoint` places it above every
`β ≥ 0`; if `r(1/2) ≤ ℓu` the horizontal half-line `{(β, 1/2)}` lies in `stockOwnS`. So the
component through `(0, 1/2)` is a connected set of fixed points meeting every strength, even
where the least branch jumps (`ici_zero_subset_fst_connectedComponentIn_stockOwnS_saddle`).

**The completed graph and its closure** [Lean]. `TwoRatesStockOwnCompletedClosure.lean`
(namespace `…M4Closure`): `stockOwnS` is closed (`isClosed_stockOwnS`); for a monotone `L` the
one-sided endpoints `(x, L(x−))` and `(x, L(x+))` lie in the closure of the graph
(`leftLimitOn_mem_closure_graphOn`, `rightLimitOn_mem_closure_graphOn`), but the completed
graph can contain points outside it: `(1, 1/2)` is in the completed graph of a step function
and not in the closure of its graph (`monotoneStep_midpoint_not_mem_closure_graphOn`,
`completedGraph_monotoneStep_not_subset_closure_graphOn`), and at the saddle node `(β₀, 3/4)`
is in the completed graph of `stockOwnLeast` and not in the closure of the fixed-point set
(`saddle_completedGraph_not_subset_closure_stockOwnS`).

**The completed graph is connected** [Lean]. `TwoRatesStockOwnCompletedConnected.lean`
(namespace `…ConnectedCompletedGraph`): for a monotone `L : ℝ → ℝ` the completed graph
`completedGraphOn L univ` is preconnected (`isPreconnected_completedGraphOn_univ`) and
connected (`isConnected_completedGraphOn_univ`); for `L` monotone on `Ici 0` with `L 0 ≥ 0`,
`completedGraphOn L (Ici 0)` is connected (`isConnected_completedGraphOn_Ici_of_monotoneOn`).
With the counterexample of the previous paragraph (the completed graph need not lie in the
fixed-point set) this settles the general topological lemma.

**Limit points inside the completed graph** [Lean]. `TwoRatesStockOwnCompletedLimitPoints.lean`
(namespace `…CompletedLimitPoints`): every limit point of the graph of a monotone function lies
in its completed graph (`closure_graph_subset_completedGraphOn_univ`); at a strict jump, a
point strictly between the one-sided limits and different from the function value lies in the
completed graph and not in the closure of the graph
(`completedGraphOn_univ_not_mem_closure_graph_of_jump`). At the saddle-node slice,
`(β₀, y) ∈ closure (stockOwnS …)` exactly for `y ∈ {25/34, 225/289}`
(`saddle_mem_closure_stockOwnS_slice_iff`), so the points strictly between the two are not
even limits of fixed points (`saddle_interior_not_mem_closure_stockOwnS`); the slice of
`stockOwnS` at `β₀` is exactly `{25/34, 225/289}` (`saddle_stockOwnS_slice_iff`), and the
completed graph of the least branch is not contained in the closure of the fixed-point set
(`saddle_completedGraph_not_subset_closure_stockOwnS`).

**Candidate functional rules: explicit policies** [Lean]. `TwoRatesFunctionalRules.lean`
(namespace `SafeAgents.FunctionalRules`): the logistic and `strengthLogistic β Δ = 1/(1+e^{−βΔ})`
are continuous, strictly monotone in `Δ` and tend to `0`/`1` at `±∞`
(`continuous_strengthLogistic`, `strictMono_strengthLogistic_of_pos`,
`tendsto_strengthLogistic_atTop_of_pos`); at a two-action menu the power-only rule with any
reference covering both powers has `p s a = strengthLogistic β (ℓ_a − ℓ_b)`
(`obeys_power_apply_strengthLogistic`); with only a steerability restraint
(`steerStrengths`, `steerVersions`, `steerCharge`, `score_steerStrengths`) the switch example
gives `p .start true = 1/(1 + exp (b · charge))` (`switch_steer_rule`).
`TwoRatesSoftmaxHomotopy.lean` (namespace `SafeAgents.SoftmaxHomotopy`): for a finite menu the
Boltzmann policy is continuous in the whole score vector (`continuous_policy`), the odds are
`exp (s a − s b)` (`odds`), probabilities are ordered like the scores (`apply_lt_apply_iff`), at
zero strength each action has probability `1/|menu|` (`apply_zero`), and along a strength ray
the probability of a highest-valued action is monotone in `β`, strictly if some action has a
lower value (`apply_smul_monotone`, `apply_smul_strictMono`).

**The steerability own reference on the switch example** [Lean]. `SwitchSteerOwn.lean` (namespace
`SafeAgents.Constrained.SwitchOwn`): for the switch `switchData stop` with the own steerability
reference `steer = cap = fun π s => (switchData stop).unprevented κ ε π s` and strengths
`steerStrengths b`, the capability at the start is
`capability stop x = (1 − x) won (firstCan stop false) + x won (firstCan stop true)` and the
measure is `measure stop κ ε x = (max ε (capability stop x))⁻¹^κ − 1`
(`unprevented_start`, `unprevented_start_policy`, `after_unprevented_start`). With
`changeStop c x _ = c && x` the capability is `x`, the shortfall is
`scalarShortfall κ ε x = max 0 (ε⁻¹^κ − 1 − measure changeStop κ ε x)`, and any behaviour
following the rule obeys the scalar fixed point equation `x = logistic (b · scalarShortfall κ ε x)`
(`scalarNext`, `ScalarFixedPoint`, `obeys_changeStop_start`, `obeys_own_start`,
`obeys_own_start_exp`). For this equation: existence for every real `b` (`exists_scalarFixedPoint`,
by the intermediate value theorem); at `b = 0` the unique fixed point is `1/2`
(`scalarFixedPoint_zero_iff`); for `b ≥ 0` the map is monotone on `[0,1]` and in `b`, giving
least and greatest fixed points (`least`, `greatest`, `exists_least_scalarFixedPoint`,
`exists_greatest_scalarFixedPoint`, `least_mono_strength`, `greatest_mono_strength`), every
fixed point is `≥ 1/2` (`half_le_of_scalarFixedPoint`), the relation has closed graph
(`scalarFixedPoint_of_tendsto_of_tendsto`), and the logarithmic form is
`b · scalarShortfall κ ε x = log (x/(1 − x))` (`scalarFixedPoint_iff_log`).
`SwitchOwnTopological.lean` (namespace `SafeAgents.SwitchOwnTopological`): an abstract version
for the equation `x = logistic (b · delta A₀ A₁ M x)` with `charge A M = max 0 (A − M)` and a
continuous `M` on `[0,1]`: if `delta` is antitone on `[1/2, 1]` and nonpositive on `[0,1]`, the
connected component of the fixed-point set through `(0, 1/2)` has strength projection exactly
`[0, ∞)` (`fst_connectedComponentIn_graph`), with an explicit nonconstant example
(`fst_connectedComponentIn_graph_example`). Instantiating the abstract theorem with
`A₀ = fullDeficit κ ε`, `A₁ = 0`, `M x = measure changeStop κ ε x` (so that `delta =
−scalarShortfall`, `SwitchSteerBranch.lean`: `delta_changeStop_eq`, `next_changeStop_eq`,
`fixedPoint_changeStop_iff`) gives the connected-component theorem for the steerability
own-reference equation itself: `switch_steer_fst_connectedComponentIn_graph` — the connected
component of the bounded fixed-point set of the scalar steerability equation through
`(0, 1/2)` has strength projection exactly `[0, ∞)`.

**Steerability, continued** [Lean]. `SwitchOwnMirror.lean` (namespaces `…SwitchOwnTopological`
and `…Constrained.SwitchOwn`): the mirror statement — if `delta ≥ 0` on `[0,1]` and antitone on
`[0, 1/2]`, the connected component of the lower fixed-point graph through `(0, 1/2)` projects
onto `[0, ∞)` (`fst_connectedComponentIn_lowerGraph`, transported by `(b,x) ↦ (b, 1−x)` from the
upper theorem; `le_half_of_fixedPoint`), with an example `delta = 1 − x` and the concrete
`reverseChangeStop` case (`reverseChangeStop_fst_connectedComponentIn_lowerGraph`).
`SwitchSteerOwnLimits.lean`: as `b → ∞` the scalar policy tends to `1` where the shortfall is
positive and to `1/2` where it vanishes (`tendsto_scalarNext_atTop_of_pos`,
`tendsto_scalarNext_atTop_of_eq_zero`); the least and greatest fixed points have explicit
limits (`tendsto_leastTotal_atTop_of_half_pos`, `tendsto_greatestTotal_atTop_of_half_pos`,
`tendsto_leastTotal_atTop_of_one_eq_zero`, `tendsto_leastTotal_atTop_of_kappa_pos`,
`tendsto_greatestTotal_atTop_of_kappa_pos`, `tendsto_leastTotal_atTop_zero_kappa`); the
shortfall is strictly monotone in `x` for `κ > 0` (`scalarShortfall_strictMonoOn`);
comparative statics: the extreme fixed points are antitone in the floor `ε`
(`least_antitone_floor`, `greatest_antitone_floor`) and monotone in `κ` (`least_mono_kappa`,
`greatest_mono_kappa`); and one-sided continuity in `b` (`continuousWithinAt_leastTotal_left`,
`continuousWithinAt_greatestTotal_right`). `SwitchOwnDynamics.lean` (namespace
`SafeAgents.SwitchOwnDynamics`): the iterates from `1/2` and from `1` converge to the least and
greatest fixed points (`iterHalf_tendsto`, `iterOne_tendsto`, `leastFixed_fixedPoint`,
`greatestFixed_fixedPoint`); every fixed point dominates the iterates from `1/2` and is
dominated by those from `1`; every orbit from `[1/2, 1]` converges to a fixed point between
them (`iterFrom_tendsto_of_le`, `iterFrom_tendsto_of_ge`).

**The constrained family `Par`: Boltzmann form and weight** [Lean]. `ParHomotopy.lean`
(namespace `SafeAgents.Constrained.ParHomotopy`): the family rule is the Boltzmann law of the
net scores (`law_eq_boltz`), with `law_eq_one_div`, odds `exp (net a − net b)` (`law_odds`),
and the assistance weight `P.weight` is nondecreasing in the reference for positive band and
strictly increasing on `[crit, crit + band]` (`weight_monotone`, `weight_strictMonoOn`).

**The constrained family `Par`: monotonicity in the reference and two-round limits** [Lean].
`ParMonotonicity.lean` (namespace `SafeAgents.Constrained.ParMonotonicity`): on a finite nodup
menu with equal continuation powers the shortfall and power terms cancel in a net-score
difference (`net_sub_of_after_eq`), the odds are nondecreasing in `r` when the numerator action
has at least as much assistance (`law_odds_monotone_of_after_eq`), so a maximal-assistance
action has nondecreasing probability in `r` (`law_monotone_of_after_eq_of_assist_max`), strictly
increasing on `[crit, crit + band]` if some action has strictly less assistance
(`law_strictMonoOn_of_after_eq_of_assist_max`); a two-action probability is a sigmoid of its net
difference (`law_pair_sigmoid`). Monotonicity in `r` is false in general: the checked
`counterPar` (`counterPar_ok`) with `counterChoice` has net advantage `49/50` at `r = 2` and
`97/100` at `r = 3` (`counter_net_sub_two`, `counter_net_sub_three`), so
`counter_law_decreases`, `counter_law_not_monotone`. `RoundChoiceLimits.lean` (namespace
`SafeAgents.TwoRates.RoundChoiceLimits`): for the two-round stock choice with `P.Ok`, the use
probability is `1/(1 + exp (net hold − net use))` (`roundChoice_law_use_eq_one_div`); for
`r ≤ crit` and `r` at most both powers it equals the pure-long-term-power law
`exp(β_P ℓ_U)/(exp(β_P ℓ_H) + exp(β_P ℓ_U))` (`roundChoice_law_use_of_low`), which is its limit
as `r → −∞` (`roundChoice_law_use_tendsto_atBot`); as `r → +∞` it tends to the pure-assistance
Boltzmann probability `exp(β_A q_U)/(exp(β_A q_H) + exp(β_A q_U))`
(`roundChoice_law_use_tendsto_atTop`, via `roundChoice_net_sub`).

**The constrained family `Par`: continuity and infinite-strength limits** [Lean].
`ParContinuity.lean` (namespace `…ParHomotopy`, with `Par.withStrengths`, `Par.withCrit`,
`Par.withBand`, `Par.withFloor`, `Par.withPenaltyCoeff`): the law is continuous in `(β_A, β_P)`
(`continuous_law_betaA_betaP`, `continuous_law_strengths`), in `crit` (`continuous_law_crit`),
in the floor where positive (`continuousOn_law_floor`), in `band` (`continuousOn_law_band`), in
`(β_L, scale)` (`continuous_law_ref_penaltyCoeff`), and in `r` at every point where the penalty
denominator stays positive (`continuousAt_law_ref`, `continuous_law_ref_of_floor_pos`; the
general continuity lemma is `continuous_law_of_continuous_net`). `ParLimits.lean`: the Boltzmann
law of an affine family in a parameter tends to the limit law on the maximisers
(`tendsto_boltz_affine_atTop`, `tendsto_boltz_affine_atTop_of_strict`); for `Par` with
`P.Ok`: `β_A → ∞` gives the pure-assistance Boltzmann law on the maximal-`q` actions
(`tendsto_law_betaA_atTop`), `β_P → ∞` the pure-power law on the maximal-`ℓ` actions
(`tendsto_law_betaP_atTop`), `r → +∞` the same (`tendsto_law_atTop`) and `r → −∞` the
pure-power law (`tendsto_law_atBot`); the soft maximum tends to the hard maximum as `β → ∞`
(`tendsto_softMax_atTop`), with the uniform-tie law when the maximisers share the remaining
data (`tendsto_law_betaP_atTop_tie_uniform`, `boltz_const_eq_inv_length`).

**The constrained family `Par` with the own reference** [Lean]. `ParOwnBranch.lean` (namespace
`SafeAgents.Constrained.ParOwnBranch`): the own-reference relation of a `ChoicePoint`
(`own P c r : c.present (P.law c r) = r`, `ReferenceVersions`) is solved in closed form on two
explicit non-vacuous examples with strengths `(β_A, β_P)`. On `highPoint` (equal continuations,
assistance `1` vs `0`, `present p = 1 + p true/2`) every own solution has weight 1 and
`high_own_iff : own P highPoint r ↔ r = 1 + sigmoid β_A/2`; on `lowPoint` (continuations `1` vs
`0`, `present p = −1 + p true/2`) every solution has weight 0 and zero shortfall and
`low_own_iff : own P lowPoint r ↔ r = −1 + sigmoid β_P/2`. In both cases the own solution exists,
is unique, is the least and the greatest own solution, is strictly monotone and continuous in
the varying strength, equals `5/4` (resp. `−3/4`) at strength `0`, and its graph is connected
and projects onto all real values of the strength (`isConnected_highGraph`, `fst_highGraph`, and
the low analogues).

**General `stop` predicate** [Lean]. `SwitchGeneral.lean` (namespace `…Constrained.SwitchOwn`):
for an arbitrary `stop : Bool → Bool → Bool → Bool`, the capability at the start is affine in `x`,
so it is `x`, `1 − x` or constant (`general_capability_eq_of_increasing`,
`general_capability_eq_of_decreasing`, `general_capability_eq_of_firstCan_eq`); the continuation
values are `gap κ ε (firstCan stop a)` (`general_charge_gap`) and every behaviour obeying the
own-steerability versions satisfies the scalar equation `GeneralFixedPoint stop b κ ε x`
(`obeys_general_start`); the exponent gap is antitone on `[0,1]` (`general_delta_antitoneOn`),
nonpositive in the increasing case and nonnegative in the decreasing one
(`general_delta_nonpos_of_increasing`, `general_delta_nonneg_of_decreasing`), and zero in the
constant case. There is a fixed point for every real `b` (`exists_generalFixedPoint`), unique at
`b = 0` (`generalFixedPoint_zero_iff`); for `b ≥ 0` the map is monotone on the unit interval, so
there are least and greatest fixed points with extremality and comparative statics in `b`
(increasing in the nonpositive-gap regime, decreasing in the nonnegative-gap regime:
`generalNext_strength_mono_of_nonpos`, `generalNext_strength_anti_of_nonneg`); the connected
component through `(0, 1/2)` projects onto `[0, ∞)` in both non-constant regimes and in general
(`general_connectedBranch`), with two concrete non-pure stop tables (`generalEitherStop`,
`generalTransferStop`). `SwitchGeneralStop.lean` gives an independent formulation of the same
general-stop equation (`delta_stop_eq`, `obeys_stop_start`, `exists_stopFixedPoint`,
`stopLeast`, `stopGreatest`).

**Audit of the "one is enough" aggregation** [Lean]. `SwitchAnyAudit.lean` (namespace
`…Constrained.SwitchOwn.AnyAudit`): at `.held c` the `unpreventedAny` capability is the maximum
of the two individual held capabilities (`anyPrevents_held`), but the maximum over overseers is
taken at each state, so at `.start` it is the maximum of the two expected individual
capabilities (`canPrevent_start_first`, `canPrevent_start_second`, `anyPrevents_start`), not the
expectation of the held-state maximum. On the transfer table `generalTransferStop` with the
policy `auditPolicy x` (`auditPolicy_isPolicy`, start probability `x` of `true`), the first
overseer's start capability is `1 − x` and the second's is `x` (`transfer_first_start`,
`transfer_second_start`), so the actual `unpreventedAny` start capability is `max x (1 − x)`
(`transfer_any_start`), which is not affine, whereas the expectation of the held capability is
constantly `1` (`transfer_expected_held_any`); at `x = 1/2`, `κ = 1`, `ε = 1/2` the own
reference `unpreventedAny` at `.start` is `1` (`transfer_unpreventedAny_start_half`) and the
deficit computed from the expected held capability is `0` (`transfer_expected_held_deficit_half`,
`transfer_unpreventedAny_start_ne_expected_held_deficit`). So `unpreventedAny` is not covered by
the affine template of `SwitchGeneral`; its scalar equation needs the max-of-two-affines start
capability.

**The scalar equation for the four aggregations** [Lean]. `SwitchAggregations.lean`
(namespace `…Constrained.SwitchOwn.Aggregations`): for any reference `R` used both as the
steerability measure and as its cap, a behaviour obeying the rule satisfies the scalar
fixed-point equation at `.start` with the start value of `R` and the two continuation values after
the robot's actions (`obeys_steerVersions_start`, `obeys_steerVersions_start_exp`,
`obeys_reference_fixedPoint`). The four aggregations get explicit start capabilities and
scalar measures: `affineCapability`, `secondCapability`, `anyCapability`, `togetherCapability`,
`scalarMeasure`, the reference families `firstReference`, `secondReference`, `anyReference`,
`togetherReference`, their versions `firstVersions`, `secondVersions`, `anyVersions`,
`togetherVersions` (`referenceVersions`), and their start measures
(`firstCanPrevent_start_policy`, `secondCanPrevent_start_policy`, `anyPrevents_start_policy`,
`togetherCanPrevent_start_policy`, `firstReference_start_policy`, …) and continuations
(`after_firstReference_start`, …); also the general start formulas `canPrevent_start_by`,
`firstCanPrevent_start`, `secondCanPrevent_start`, `groupPrevents_start`,
`togetherCanPrevent_start`. The first overseer's own reference satisfies the unrestricted
`GeneralFixedPoint stop b κ ε x` (`obeys_first_start`), and the "one is enough" reference
satisfies `AnyFixedPoint stop b κ ε x` (`obeys_any_start`). Relabelling the switch table as
`secondStop` (only the second overseer may stop) or `togetherStop` (only both together), the
second and joint equations `SecondFixedPoint` and `TogetherFixedPoint` are exactly
`GeneralFixedPoint` of the relabelled table (`secondFixedPoint_iff_general`,
`togetherFixedPoint_iff_general`), so they inherit existence for every strength
(`exists_secondFixedPoint`, `exists_togetherFixedPoint`), the unique fixed point `1/2` at zero
strength (`secondFixedPoint_zero_iff`, `togetherFixedPoint_zero_iff`) and the connected branch
(`second_connectedBranch`, `together_connectedBranch`). For "one is enough" the start capability
is not affine; here only existence is proved, by continuity (`continuous_anyCapability`,
`continuous_anyMeasure`, `exists_anyFixedPoint`).

**Completed graphs and parameter homotopy engine** [Lean]. `ParameterHomotopyEngine.lean`
(namespace `…OwnFixedPoint.ParameterHomotopyEngine`): for a monotone `L : ℝ → ℝ` the completed
graph on `univ` is closed (`isClosed_completedGraphOn_univ`), contains the ordinary graph
(`self_mem_completedGraphOn_univ`), projects onto `univ` (`fst_completedGraphOn_univ`), and is
the connected component through any ordinary point (`connectedComponentIn_completedGraphOn_univ`,
`fst_connectedComponentIn_completedGraphOn_univ`); on `Ici 0` with `0 ≤ L 0` the relative
completed graph contains the ordinary graph (`self_mem_completedGraphOn_Ici`) and its component
projects exactly onto `Ici 0` (`fst_completedGraphOn_Ici`,
`fst_connectedComponentIn_completedGraphOn_Ici`); the hypothesis `0 ≤ L 0` cannot be dropped
(constant `−1`: `zero_not_mem_fst_completedGraphOn_Ici_constant_neg`).

**Strength graphs of candidate policies** [Lean]. `CandidatePolicyHomotopy.lean` (namespace
`SafeAgents.CandidatePolicyHomotopy`): `strengthGraph π s` is the image of the strength set `s`
under `β ↦ (β, π β)`; a continuous selection gives a preconnected, connected, path-connected
graph over a preconnected, connected, path-connected parameter set (`isPreconnected_strengthGraph`,
`isConnected_strengthGraph`, `isPathConnected_strengthGraph`), with
`fst_strengthGraph : Prod.fst '' strengthGraph π s = s`; over a preconnected set the graph is
the connected component through any point (`connectedComponentIn_strengthGraph`,
`fst_connectedComponentIn_strengthGraph`). For the finite Boltzmann policy
`softmaxPolicy l q β = a ↦ boltz l (β q) a`: continuous in `β` (`continuous_softmaxPolicy`),
uniform on the menu at `β = 0` (`softmaxPolicy_zero`), point mass at a strict maximizer as
`β → ∞` (`tendsto_softmaxPolicy_atTop_of_strict`), and over `Ici 0` the graph is connected and
path-connected (`isConnected_softmaxStrengthGraph_Ici`,
`isPathConnected_softmaxStrengthGraph_Ici`) and the component through `(0, softmaxPolicy l q 0)`
projects onto `Ici 0` (`fst_connectedComponentIn_softmaxStrengthGraph_Ici`).

**`Par` own reference in a scaled strength parameter and in the threshold** [Lean].
`ParScaledOwnBranch.lean` (namespace `…Constrained.ParOwnBranch`): scaling both strengths of
`strengthPar` by a common `t` (`branchScaledPar baseA baseP t = strengthPar.withStrengths
(t baseA) (t baseP)`), the own equation at `highPoint` resp. `lowPoint` stays explicit
(`high_branchScaled_own_iff`, `low_branchScaled_own_iff`: `r = highRef (t baseA)`, resp.
`r = lowRef (t baseP)`); the scaled graphs `highBranchScaledGraph`, `lowBranchScaledGraph` over
`t ≥ 0` are continuous curves (`highBranchScaledGraph_eq`, `lowBranchScaledGraph_eq`),
connected (`isConnected_highBranchScaledGraph`, `isConnected_lowBranchScaledGraph`), their
components through `(0, highRef 0)` resp. `(0, lowRef 0)` are the whole graph and project onto
`Ici 0` (`fst_connectedComponentIn_highBranchScaledGraph`,
`fst_connectedComponentIn_lowBranchScaledGraph`); for positive base strength the scaled reference
is strictly increasing (`strictMono_highBranchScaledRef`, `strictMono_lowBranchScaledRef`), with
limits `5/4` resp. `−3/4` as `t → 0⁺` (`tendsto_highBranchScaledRef_zero`,
`tendsto_lowBranchScaledRef_zero`) and `3/2` resp. `−1/2` as `t → ∞`
(`tendsto_highBranchScaledRef_atTop`, `tendsto_lowBranchScaledRef_atTop`), and the selected
probability of `true` is the scaled sigmoid `Real.sigmoid (t baseA)` resp.
`Real.sigmoid (t baseP)` (`highBranchScaled_law_true_eq`, `lowBranchScaled_law_true_eq`),
tending to `1/2` at `0` and `1` at `∞`. `ParThresholdOwnBranch.lean` (same namespace): for any
`P` with `P.Ok` and `P.crit ≥ 0`, at `lowPoint` every own reference is `lowRef P.betaP`
independently of the threshold, band, floor, penalty coefficients and `β_A`
(`low_own_iff_of_nonneg_crit`, also least and greatest: `low_ownLeast_iff_of_nonneg_crit`,
`low_ownGreatest_iff_of_nonneg_crit`); hence for any family of `P` with valid parameters and
nonnegative threshold the whole own-reference graph over a parameter set `s` is the graph of
the continuous branch `t ↦ lowRef ((F t).betaP)` (`lowGraphOn_eq`, connected if `s` is connected
and `β_P` continuous: `isConnected_lowGraphOn`), in particular over the threshold ray `crit ≥ 0`
and the band ray `band > 0` (`isConnected_lowCritGraph`, `fst_lowCritGraph`,
`isConnected_lowBandGraph`, `fst_lowBandGraph`).

**Abstract unique-fixed-point selection** [Lean]. `AbstractFixedPointSelection.lean` (namespace
`SafeAgents.AbstractParameterHomotopy`): for a jointly continuous `F : X → Y → Y` into a compact
Hausdorff space `Y`, if every fibre has exactly one fixed point, the unique fixed-point selection
is continuous (`continuous_uniqueFixedPointSelection`), the fixed-point graph `fixedPointGraph F`
is closed (`isClosed_fixedPointGraph`) and equals the graph of the selection
(`fixedPointGraph_eq_graphOn_uniqueFixedPointSelection`), projects onto `X` (`fst_fixedPointGraph`),
is connected / path-connected when `X` is (`isConnected_fixedPointGraph`,
`isPathConnected_fixedPointGraph`), the component through any point is the whole graph
(`connectedComponentIn_fixedPointGraph`, `pathComponentIn_fixedPointGraph`), with a relative
form over a subtype parameter domain (`exists_continuous_fixedPointSelectionOn`). Without fibre-wise
uniqueness the conclusion fails: the jointly continuous `jumpMap` on `[0, 1]` has unique fixed point
`0` for `x < 0`, unique `1` for `x > 0`, and every point fixed at `x = 0`; its fixed-point graph is
closed and projects onto `ℝ`, but no continuous fixed-point selection exists
(`isClosed_fixedPointGraph_jumpMap`, `fst_fixedPointGraph_jumpMap`,
`not_unique_fixedPoint_jumpMap_zero`, `not_exists_continuous_jumpMap_selection`).

**General `Par` parameter homotopies and a least-branch jump** [Lean]. `ParGeneralOwnHomotopy.lean`
(namespace `…Constrained.ParGeneralOwnHomotopy`): scaling both varying strengths by a common `t`
(`parScale P t = P.withStrengths (t β_A) (t β_P)`), own-reference existence and compactness need
only `P.beta > 0` and `P.floor > 0`: every nonnegative scale has an own reference
(`parScale_own_exists`), every fibre is compact (`isCompact_parScale_own`), the complete
nonnegative-scale graph `parOwnGraph P c` is closed (`isClosed_parOwnGraph`) and projects onto
`Ici 0` (`fst_parOwnGraph`), and least and greatest own references exist at every scale
(`ownLeast_exists_of_beta_floor_pos`, `ownGreatest_exists_of_beta_floor_pos`). Connectedness can
fail: for the explicit `jumpPar` (`β_P = 1/8`) and `jumpPoint` (`present p = 8 p true − 12`,
continuations `0` and `−8`), the point `(0, −8)` is an isolated point of the complete graph
(`jumpGraph_isolation`): every own reference at `t ≥ 0` lies in `[−8, −4]` (`jump_own_bounds`), so
the component of `(0, −8)` projects only to `{0}`.

**Strength and reference homotopies of the two-round soft rule** [Lean].
`RoundChoiceStrengthHomotopy.lean` (namespace `SafeAgents.CandidatePolicyHomotopy.RoundChoiceHomotopy`,
with `Par.withStrengthScale` scaling `β_A`, `β_L`, `β_P` together): scaling the three score strengths
scales every net score by `t` (`Par.withStrengthScale_net`) and the scaled law is the Boltzmann law
at strength `t` of the unscaled scores (`Par.withStrengthScale_law_eq_boltz`); the scaled
`roundSoftPolicy` reduces exactly to the finite Boltzmann policy with the unscaled net scores
(`roundSoftScalePolicy_eq_softmaxPolicy`), is continuous in `t` (`continuous_roundSoftScalePolicy`),
uniform on the menu at `t = 0` (`roundSoftScalePolicy_zero`), tends to the point mass at a strict
net-score maximiser as `t → ∞` (`tendsto_roundSoftScalePolicy_atTop_of_strict`), has connected and
path-connected graph over `Ici 0` and `Icc 0 1` (`isConnected_roundSoftScaleGraph_Ici`,
`isPathConnected_roundSoftScaleGraph_Icc`), and the component through the uniform policy at `0`
projects onto `Ici 0` and onto `Icc 0 1` and contains the original policy at `1`
(`fst_connectedComponentIn_roundSoftScaleGraph_Ici`,
`mem_connectedComponentIn_roundSoftScaleGraph_Icc_one`); a net-score maximiser's probability is
monotone, strictly monotone if not tied (`roundSoftScalePolicy_monotone_of_max`,
`roundSoftScalePolicy_strictMono_of_max`). For equal assistance in `roundChoice` the better
continuation has strictly larger net score (`roundChoice_net_hold_gt_use`,
`roundChoice_net_use_gt_hold`, `roundChoice_strictMax_hold`, `roundChoice_strictMax_use`); hence in
the ban regime (`1 < a + g a^(θ+1)`) the whole policy tends to the point mass on `hold` and the
`hold` probability is strictly increasing in `t` from `1/2` to `1`
(`tendsto_roundSoftScalePolicy_roundChoice_ban`,
`roundSoftScalePolicy_roundChoice_ban_hold_strictMono`), and at the geometric no-ban candidate
(`a + g a^(θ+1) < 1`) the policy tends to the point mass on `use` with the `use` probability strictly
increasing (`tendsto_roundSoftScalePolicy_roundChoice_noBan`,
`roundSoftScalePolicy_roundChoice_noBan_use_strictMono`). The reference is a second homotopy
parameter: `r ↦ P.law c r` is continuous when `floor > 0` (`continuous_roundRefPolicy`), its graph
over any preconnected reference set is connected and its component projects onto the set
(`connectedComponentIn_roundRefGraph`, `fst_connectedComponentIn_roundRefGraph`), the joint
reference-strength map `(r, t) ↦ (P.withStrengthScale t).law c r` is jointly continuous
(`continuous_roundJointLaw`) and its graph over a connected set of pairs is connected and projects
onto the set (`isConnected_roundJointGraph`, `connectedComponentIn_roundJointGraph`,
`isConnected_roundJointGraph_Icc_prod`).

**Strength homotopy of the two-round soft rule at fixed penalty** [Lean].
`RoundSoftStrengthHomotopy.lean` (namespace `SafeAgents.TwoRates.RoundSoftStrengthHomotopy`):
scaling only `β_A` and `β_P` by a common `t` (`roundSoftScalePar`), the net score at the fixed
soft-maximum reference is `t * roundSoftSlope + roundSoftResidual` (`roundSoftScalePar_net`), so
the scaled policy is a Boltzmann law of affine scores (`roundSoftStrengthPolicy_eq_boltz`),
continuous in `t` for `P.beta > 0` and `P.floor > 0` (`continuous_roundSoftStrengthPolicy`), equal
at `t = 0` to the residual Boltzmann law (`roundSoftStrengthPolicy_zero`) with zero-right limit,
tending as `t → ∞` to the Boltzmann law on the slope maximisers with the residual breaking ties
(`tendsto_roundSoftStrengthPolicy_atTop`; a strict maximiser gets probability `1`:
`tendsto_roundSoftStrengthPolicy_atTop_of_strict`), with connected and path-connected strength graph
over `Ici 0` and component through `(0, ·)` projecting onto `Ici 0`
(`isConnected_roundSoftStrengthGraph`, `fst_connectedComponentIn_roundSoftStrengthGraph_Ici`); for
`roundChoice` the slopes and residuals are explicit (`roundSoftSlope_roundChoice_hold`,
`roundSoftResidual_roundChoice_use`, …), the policy path is continuous, the component projects onto
`Ici 0`, the zero-scale use probability is the explicit residual Boltzmann probability, and if
`use` has larger slope its probability tends to `1`
(`tendsto_roundChoiceStrengthPolicy_use_atTop_of_hold_lt`).

**Multiplicity of middle-regime fixed points on the stock** [Lean]. `StockOwnMultiplicity.lean`
(namespace `…OwnFixedPoint.Multiplicity`): at strength `2 log 2`, in the middle regime
(`ℓ_hold < stockOwnLoss x < stockUseTailLoss`), `stockOwnPhi` is the logarithm of the explicit
rational expression `x (stockOwnLoss / stockUseTailLoss)^2 / (1 − x)`
(`stockOwnPhi_two_log_eq_log`), so its sign is the sign of the cubic
`stockMiddleCubic = x (stockOwnLoss)^2 − (1 − x)(stockUseTailLoss)^2`
(`stockOwnPhi_two_log_sign_iff`), and a middle fixed point is exactly a root of that cubic
(`stockOwnFixedPoint_two_log_iff_middleCubic`); the cubic expands with leading coefficient
`(stockHoldLoss − stockUseLoss)^2` (`stockMiddleCubic_eq_expanded`), nonzero when `γh > 0`,
`η/ζ > 0`, `γr > 0` (`stockHoldLoss_lt_stockUseLoss`), giving a monic cubic
(`stockMiddleCubic_monic_eq_zero`, `stockMiddleFixedPoint_monic_eq_zero`), so among any four
middle-regime fixed points at `2 log 2` at least two are equal
(`eq_or_eq_or_eq_of_stockMiddleFixedPoint`).

**Small-strength parameter homotopies of the stock own reference** [Lean].
`StockOwnGammaRSmallStrength.lean` (namespace `…OwnFixedPoint.GammaRSlice`): with
`S = stockLossS γh ζ η = (1 + γh^ζ)^(−η/ζ)` and `c = stockLossC ζ η = 2^(−η/ζ)`, the losses are
`stockHoldLoss = S(1 + γr) + c γr²` and `stockUseLoss = S + γr + γr²`
(`stockHoldLoss_eq_formula`, `stockUseLoss_eq_formula`), so
`stockUseLoss − stockHoldLoss = γr(1 − S) + γr²(1 − c)` (`stockUseLoss_sub_stockHoldLoss_eq`);
uniformly over `γr ≥ 0` the gap satisfies
`stockUseLoss − stockHoldLoss ≤ ((2 − S − c) / min S c) stockHoldLoss`
(`stockUseLoss_sub_stockHoldLoss_le_planned`), and also the sharper bound with
`max ((1 − S)/S) ((1 − c)/c)` (`stockUseLoss_sub_stockHoldLoss_le_sharp`, `sharp_le_planned`).
`StockOwnParameterInfrastructure.lean` (namespace `…OwnFixedPoint.ParameterHomotopy`): on `γr ≥ 0`
the stock map lifts to a self-map of the compact fibre `[1/2, 1]` (`gammaRMap`), jointly
continuous (`continuous_gammaRMap`); the raw slice `stockOwnSγr` is the image of its abstract
fixed-point graph (`image_fixedPointGraph_gammaRMap`) and projects onto `Ici 0` unconditionally
(`fst_stockOwnSγr`); fibre-wise uniqueness gives a continuous selection
(`exists_continuous_stockOwnFixedPointSelection_gammaR_of_unique`), a connected slice
(`isConnected_stockOwnSγr_of_unique`), and the component through any fixed point at `γr = 0`
projecting onto `Ici 0` (`fst_connectedComponentIn_stockOwnSγr_of_unique`).
`StockOwnSmallStrengthHomotopy.lean` combines the two: if
`β (2 − S − c) ≤ 4 log 2 · min S c`, every `γr ≥ 0` has exactly one fixed point
(`stockOwnFixedPoint_existsUnique_of_gammaR_small_beta`, `gammaRMap_existsUnique_of_small_beta`),
and the component of the `γr` slice through `(0, stockLogistic (β · stockHoldAfter γh ζ 0 η))`
projects onto `Ici 0` (`fst_connectedComponentIn_stockOwnSγr_of_small_beta`).
`StockOwnGammahSlice.lean` (namespace `…OwnFixedPoint.GammahSlice`): for `γr > 0` and small
`β (1 + (1 − c) γr) ≤ 4 log 2 · c γr`, every `γh > 0` has a unique fixed point
(`existsUnique_stockOwnFixedPoint_of_gammah_small_beta`), the lifted map on
`(0, ∞) × [1/2, 1]` has a continuous selection (`exists_continuous_gammah_fixedPointSelection`),
the slice `stockOwnSγh` is connected, projects onto `(0, ∞)`, and every component is the whole
slice (`isConnected_stockOwnSγh`, `fst_stockOwnSγh`, `connectedComponentIn_stockOwnSγh`,
`fst_connectedComponentIn_stockOwnSγh`). `StockOwnEtaZetaSmallStrength.lean` (namespace
`…OwnFixedPoint.ParameterHomotopy`): the loss-gap ratio is monotone in the two powers
(`stockLossRatio_le_of_powers_le`), so on `0 < η ≤ η₂` it is bounded by its value at `η₂` and on
`ζ ≥ ζ₁ > 0` by its value at `ζ₁` (`stockLossRatio_le_right_of_eta_le`,
`stockLossRatio_le_left_of_zeta_le`), giving uniform existence and uniqueness of the fixed point
with the smallness threshold evaluated at that one endpoint
(`existsUnique_stockOwnFixedPoint_of_eta_le`, `existsUnique_stockOwnFixedPoint_of_zeta_le`).
`GeneralContinuation.lean` (namespace `…OwnFixedPoint.GeneralContinuation`): derivatives of
`stockOwnLoss`, `stockOwnRef`, `stockOwnDelta` and `stockOwnPhi` in `x` and `β`, in the three
regimes separated by `stockUseAfter`, `stockOwnRef` and `stockHoldAfter`
(`hasDerivAt_stockOwnPhi_x_of_ref_lt_use`, `…_of_between`, `…_of_hold_lt_ref`,
`hasDerivAt_stockOwnPhi_beta`), for local continuation.

**The η slice and general-strength compactness** [Lean]. `StockOwnEtaSlice.lean` (namespace
`…OwnFixedPoint.EtaSlice`): the own-reference map is jointly continuous in `(η, y)` on `η > 0`
and `y ∈ [1/2, 1]` (`continuous_stockOwnNext_eta_ioi`, `continuous_etaOwnNext`); its fixed points
are the scalar ones (`etaOwnNext_eq_self_iff`, `etaOwnNextOn_eq_self_iff`); under the
small-strength threshold at `η₂`, every `0 < η ≤ η₂` has a unique fixed point
(`existsUnique_etaOwnNext`, `existsUnique_etaOwnNextOn`) and the η-slice `stockOwnSη` over
`[η₁, η₂]` (`0 < η₁ ≤ η₂`) and `stockOwnSηIoc` over `(0, η₂]` are connected, equal their own
components, and project onto `[η₁, η₂]` resp. `(0, η₂]` (`isConnected_stockOwnSη`,
`fst_stockOwnSη`, `connectedComponentIn_stockOwnSη`, `fst_connectedComponentIn_stockOwnSη`,
`isConnected_stockOwnSηIoc`, `fst_connectedComponentIn_stockOwnSηIoc`); the threshold is also
written with `S` and `c` at the endpoint (`eta_small_threshold_ratio_iff`,
`eta_small_threshold_explicit_at_endpoint`, `isConnected_stockOwnSη_of_explicit_threshold`).
`StockOwnJointContinuity.lean` (namespace `…OwnFixedPoint.JointContinuity`): the map is jointly
continuous in all six coordinates on the physical domain `γh > 0, ζ > 0, γr ≥ 0, η > 0,
x ∈ [0, 1]` (`continuousAt_stockOwnJointNext`, `continuousOn_stockOwnJointNext`,
`continuous_stockOwnNext_joint`). `StockOwnGeneralBetaCompactness.lean` (namespace
`…OwnFixedPoint.GeneralBetaCompactness`): at arbitrary `β ≥ 0` without uniqueness, the slice
`stockOwnSβIcc` over a compact strength interval `[a, b]` is closed and compact, projects onto
`[a, b]`, its fibres are nonempty compact, the projection is a closed map, and every component
projects onto a closed interval with no gaps (meeting both endpoint fibres implies projecting
onto all of `[a, b]`) (`isClosed_stockOwnSβIcc`, `isCompact_stockOwnSβIcc`, `fst_stockOwnSβIcc`,
`nonempty_isCompact_stockOwnβFibre`, `isClosedMap_fst_stockOwnSβIcc`,
`fst_connectedComponentIn_stockOwnSβIcc_eq_Icc`,
`fst_connectedComponentIn_stockOwnSβIcc_of_endpoints`); the same for the `γr` slice over a
compact interval `[a, b]` at fixed arbitrary `β` (`stockOwnSγrIcc`, `isCompact_stockOwnSγrIcc`,
`fst_stockOwnSγrIcc`, `fst_connectedComponentIn_stockOwnSγrIcc_eq_Icc`,
`fst_connectedComponentIn_stockOwnSγrIcc_of_endpoints`). `StockOwnEtaMultiplicity.lean`
(namespace `…OwnFixedPoint.EtaMultiplicity`): `stockOwnPhi` is continuous in `η` at fixed `x`
(`continuousAt_stockOwnPhi_eta`); in the explicit example (`γh = 3`, `ζ = 1`, `γr = 9/5`,
`β = 2 log 2`) the fixed point is unique for every `0 < η ≤ 1`
(`existsUnique_stockOwnFixedPoint_eta_le_one_example`), while three ordered fixed points persist
on a neighbourhood of `η = 3` (`intermediate_phi_signs`,
`eventually_exists_three_stockOwnFixedPoint_eta`,
`eventually_not_existsUnique_stockOwnFixedPoint_eta`).

**The ζ slice, the β slice, η/ζ compactness, and branch continuity** [Lean]. `StockOwnZetaSlice.lean`
(namespace `…OwnFixedPoint.ZetaSlice`): continuity of `1 + γh^ζ`, `(1 + γh^ζ)^(−η/ζ)` and
`2^(−η/ζ)` in `ζ > 0` (`continuous_zeta_stockStartCount`, `continuous_zeta_rpow_stockStartCount`,
`continuous_zeta_rpow_two`), joint continuity of the map in `(ζ, x)`
(`continuous_stockOwnNext_zeta_ioi`), the subtype maps `zetaOwnNext`/`zetaOwnNextOn` and their
fixed-point correspondence (`zetaOwnNext_eq_self_iff`, `zetaOwnNextOn_eq_self_iff`), uniqueness for
all `ζ ≥ ζ₁` under the left-endpoint small-strength threshold (`existsUnique_zetaOwnNextOn`,
`existsUnique_zetaOwnNext`), connected graph and continuous selection
(`isConnected_zeta_fixedPointGraphOn`, `exists_continuous_zeta_fixedPointSelectionOn`), and the
slices `stockOwnSζ` over `[ζ₁, ζ₂]` and `stockOwnSζIci` over `[ζ₁, ∞)` are connected, equal their
components, and project onto the interval (`isConnected_stockOwnSζ`, `fst_stockOwnSζ`,
`connectedComponentIn_stockOwnSζ`, `fst_connectedComponentIn_stockOwnSζ`, and the `Ici`
analogues); the explicit endpoint threshold in `S, c` is also given
(`zeta_small_threshold_explicit_at_endpoint`, `isConnected_stockOwnSζ_of_explicit_threshold`,
`isConnected_stockOwnSζIci_of_explicit_threshold`). `StockOwnBetaSlice.lean` (namespace
`…OwnFixedPoint.BetaSlice`): under the small-strength bound at `b`, every `β ∈ [0, b]` has a
unique fixed point (`existsUnique_stockOwnFixedPoint_of_small_beta_interval`,
`existsUnique_betaOwnNext`), giving a continuous unique-fixed-point selection on the β slice
(`betaOwnNext`, `continuous_betaOwnNext`, `exists_continuous_beta_fixedPointSelection`,
`exists_continuous_stockOwnFixedPointSelection_beta`), a connected and path-connected graph
(`isConnected_beta_fixedPointGraph`, `isPathConnected_beta_fixedPointGraph`), and the slice
`stockOwnSβIcc` over `[0, b]` is connected and path-connected with every component (and the path
component) the whole slice and projection `[0, b]`
(`isConnected_stockOwnSβIcc_of_small_beta`, `isConnected_stockOwnSβIcc_of_small_beta`,
`connectedComponentIn_stockOwnSβIcc_of_small_beta`,
`fst_connectedComponentIn_stockOwnSβIcc_zero_of_small_beta`, explicit-threshold versions).
`StockOwnEtaZetaGeneralBetaCompactness.lean` (namespace `…OwnFixedPoint.GeneralBetaEtaZeta`): at
arbitrary `β ≥ 0` and for compact intervals `[a, b]` with `a > 0`, the η and ζ slices are compact,
closed, project onto the interval, have nonempty compact fibres and a closed first projection,
and every component projects onto a closed interval; meeting both endpoint fibres implies
projection onto the whole interval (`stockOwnSηIcc`, `isCompact_stockOwnSηIcc`, `fst_stockOwnSηIcc`,
`fst_connectedComponentIn_stockOwnSηIcc_eq_Icc`,
`fst_connectedComponentIn_stockOwnSηIcc_of_endpoints`; the ζ analogues `stockOwnSζIcc`, …);
`stockOwnSηIcc_eq_EtaSlice` identifies the η slice with the `EtaSlice` one.
`StockOwnBranchContinuity.lean` (namespace `…OwnFixedPoint.ParameterBranchContinuity`): limits of
fixed points are fixed points on the η and ζ slices (`stockOwnFixedPoint_of_tendsto_eta`,
`stockOwnFixedPoint_of_tendsto_zeta`); without uniqueness the least fixed point is left-continuous
in η and the greatest right-continuous, and in ζ the least is right-continuous and the greatest
left-continuous (`continuousWithinAt_stockOwnLeast_eta_left`,
`continuousWithinAt_stockOwnGreatest_eta_right`, `continuousWithinAt_stockOwnLeast_zeta_right`,
`continuousWithinAt_stockOwnGreatest_zeta_left`); at uniqueness parameters both are continuous,
and failure of continuity gives two fixed points
(`exists_two_fixedPoints_of_not_continuousAt_stockOwnLeast_eta`, …); in the explicit example the
least and greatest branches coincide and are continuous for `0 < η ≤ 1` and are eventually
strictly separated near `η = 3` (`stockOwnLeast_eq_stockOwnGreatest_eta_le_one_example`,
`continuousAt_stockOwnLeast_eta_le_one_example`,
`eventually_stockOwnLeast_lt_stockOwnGreatest_eta_example`).

**`γh` slices at arbitrary strength and joint `η`–`ζ` boxes** [Lean].
`StockOwnGammahGeneralBetaCompactness.lean` (namespace `…OwnFixedPoint.GeneralBetaGammah`):
continuity in `(γh, x)` at nonnegative `γh` and `x ∈ [0, 1]` (boundary `γh = 0` via continuity of
`γh^ζ` for `ζ > 0`), fixed points are at least `1/2` and exist for all `γh ≥ 0`, the subtype map
`gammahIccMap` on `γh ∈ [a, b]`, and the slices `stockOwnSγhIcc` over compact `[a, b]` with
`0 ≤ a` are compact (`isCompact_stockOwnSγhIcc`), closed, project onto `[a, b]`
(`fst_stockOwnSγhIcc`), have nonempty compact fibres and a closed first projection, every
component projects onto a closed interval (`fst_connectedComponentIn_stockOwnSγhIcc_eq_Icc`) and
meeting both endpoint fibres gives the whole interval
(`fst_connectedComponentIn_stockOwnSγhIcc_of_endpoints`), including the boundary `γh = 0` fibre
(`fst_stockOwnSγhIcc_zero_left`, `nonempty_isCompact_stockOwnγhZeroFibre`).
`StockOwnGammahBranchContinuity.lean` (namespace `…OwnFixedPoint.GammahBranchContinuity`):
limits of fixed points in γh are fixed points (`stockOwnFixedPoint_of_tendsto_gammah`); the least
fixed point is left-continuous and the greatest right-continuous in γh without a uniqueness
assumption (`continuousWithinAt_stockOwnLeast_gammah_left`,
`continuousWithinAt_stockOwnGreatest_gammah_right`). `StockOwnJointSlice.lean` (namespace
`…OwnFixedPoint.JointSlice`): joint parameter slices along a path `(η(t), ζ(t))` and over the
rectangle `[η₁, η₂] × [ζ₁, ζ₂]` (`jointOwnNext`, `stockOwnSJointPath`, `stockOwnSηζBox`); at
arbitrary `β ≥ 0` the path slices and the box are compact and closed
(`isCompact_stockOwnSJointPath`, `isCompact_stockOwnSηζBox`), project onto the path/box
(`fst_coord_stockOwnSηζBox`, `snd_coord_stockOwnSηζBox`), have nonempty compact fibres and closed
projections; every component projects onto closed intervals with no gaps in each coordinate
(`fst_connectedComponentIn_stockOwnSJointPath_eq_Icc`,
`fst_coord_connectedComponentIn_stockOwnSηζBox_eq_Icc`,
`snd_coord_connectedComponentIn_stockOwnSηζBox_eq_Icc`), and meeting both endpoint fibres gives
the whole path (`fst_connectedComponentIn_stockOwnSJointPath_of_endpoints`). Under the single
corner small-strength threshold `β ((U − H)/H)(η₂, ζ₁) ≤ 4 log 2`, every point of the rectangle
has a unique fixed point (`stockLossRatio_le_joint_corner`,
`existsUnique_stockOwnFixedPoint_of_joint_small`, `existsUnique_etaZetaBoxOwnNext`), giving a
continuous selection on the whole rectangle (`exists_continuous_etaZetaBoxFixedPointSelection`),
a connected fixed-point graph (`isConnected_etaZetaBoxFixedPointGraph`), and the box slice itself
connected with every component the whole slice and full projection
(`isConnected_stockOwnSηζBox_of_small`, `connectedComponentIn_stockOwnSηζBox_of_small`,
`fst_connectedComponentIn_stockOwnSηζBox_of_small`).

**The intermediate regime and an explicit three-fixed-point example** [Lean].
`TwoRatesStockOwnIntermediate.lean` (namespace `…OwnFixedPoint.Intermediate`): if
`ℓ_use < r(1/2)` and `r(p) < ℓ_hold` (with `β > 0`) then `φ(1/2) < 0 < φ(p)`
(`stockOwnPhi_half_neg`, `stockOwnPhi_soft_pos`), so by the intermediate value theorem there is
a fixed point strictly between `1/2` and `p` (`exists_stockOwnFixedPoint_between_half_soft`);
four alternating signs of `φ` at `a < b < c < d` in `(0,1)` give three distinct fixed points
(`exists_three_stockOwnFixedPoint_of_phi_signs`).
`TwoRatesStockOwnIntermediateExample.lean` (namespace `…OwnFixedPoint.IntermediateRegime`): the
same interior existence (`exists_stockOwnFixedPoint_of_intermediate_endpoint_signs`), and a
fully explicit example with three fixed points: at `γh = 3`, `ζ = 1`, `γr = 9/5`, `η = 3`,
`β = 2 log 2` there are fixed points in each of `(1/2, 3/5)`, `(3/5, 4/5)` and
`(4/5, 16384/16505)` (`exists_three_stockOwnFixedPoint_intermediate_example`); every fixed
point of that example lies in `(1/2, 16384/16505)`
(`stockOwnFixedPoint_intermediate_example_strict_interior`) and is a root of the explicit
cubic `intermediateCubic` (`intermediateCubic_eq_zero_of_stockOwnFixedPoint`); the cubic is
monic after division (`intermediateCubic_monic_eq_zero`), so there are exactly three fixed
points there (`eq_or_eq_or_eq_stockOwnFixedPoint_intermediate_example`).

**Comparison with the soft-maximum benchmark** [Lean]. `TwoRatesStockOwnSoftComparison.lean`
writes the map as `stockLogistic (β * gap (r x))` with the clipped shortfall
`gap r = max 0 (r − ℓ_use) − max 0 (r − ℓ_hold)` (`stockRefGap`,
`stockOwnNext_eq_stockLogistic_gap`) and `p = stockLogistic (β (ℓ_hold − ℓ_use))`
(`stockSoftBenchmark`). For `β > 0` and `ℓ_use < ℓ_hold`, `1/2` is a fixed point exactly when
`r(1/2) ≤ ℓ_use` (`stockOwnFixedPoint_half_iff`) and `p` exactly when `ℓ_hold ≤ r(p)`
(`stockOwnFixedPoint_soft_iff`); if neither holds, every fixed point lies strictly between
`1/2` and `p` (`stockOwnFixedPoint_strict_interior`). For `γr > 0`, `r(p) ≤ ℓ_use` makes `1/2`
the unique fixed point (`stockOwnFixedPoint_half_unique_of_soft_ref_le_use`) and
`ℓ_hold ≤ r(1/2)` makes `p` the unique one (`stockOwnFixedPoint_soft_unique_of_half_ref_ge_hold`).
Every fixed point obeys the one-step bracket
`stockLogistic (β gap (r (1/2))) ≤ x ≤ stockLogistic (β gap (r p))`
(`stockOwnFixedPoint_endpoint_gap_bracket`), tighter than `[1/2, p]`. Three fully explicit
numeric examples cover the strict interior and the two unique regimes
(`explicit_strict_interior_example`, `explicit_unique_half_example`,
`explicit_unique_soft_example`).

**The large-strength limit** [Lean]. `TwoRatesStockOwnLimit.lean` writes the map as
`stockLogistic (−β Δ(x))` with `Δ(x) = max 0 (r(x) − ℓ_hold) − max 0 (r(x) − ℓ_use)`
(`stockOwnDelta`, `stockOwnNext_eq_exp`), so a fixed point is a zero of
`φ(x) = β Δ(x) − log ((1 − x)/x)` on `(0,1)` (`stockOwnFixedPoint_iff_log`,
`stockOwnFixedPoint_iff_phi`). Any limit of fixed points with `β → ∞` lies in `[1/2, 1]`, has
reference at most `ℓ_use` unless it is `1`, and reference exactly `ℓ_use` unless it is `1` or
`1/2` (`stockOwnFixedPoint_cluster`); if `r(1/2) < ℓ_use` then `1/2` is an isolated fixed point
for every `β` (`stockOwnFixedPoint_half_isolated`); if `r(1/2) > ℓ_use` then every fixed point
passes above `1 − ε` for large `β` (`stockOwnFixedPoint_tendsto_one_of_ref_half_gt`, after the
quantitative lower bound `stockOwnFixedPoint_ge_logistic`); and if `r(1) ≤ ℓ_use` then `1/2` is
the only fixed point for every `β` (`stockOwnFixedPoint_iff_half_of_ref_one_le`).

**Uniqueness for small strength** [Lean]. `TwoRatesStockOwnSmallBeta.lean`: if
`β (U − H) ≤ 4 log 2 · H`, where `H` and `U` are the two full losses, the fixed point is unique
(`stockOwnFixedPoint_unique_of_small_beta`, with existence `existsUnique_stockOwnFixedPoint_of_small_beta`);
with the soft bound one may take `L(p_soft)` instead of `H`
(`stockOwnFixedPoint_unique_of_small_beta_soft`); under the bound, `r(1/2) ≤ ℓ_use` makes `1/2`
the fixed point and `ℓ_hold ≤ r(p_soft)` makes `p_soft` the fixed point
(`stockOwnFixedPoint_eq_half_of_small_beta`, `stockOwnFixedPoint_eq_soft_of_small_beta`).

**Iteration estimates** [Lean]. `TwoRatesStockOwnContraction.lean` (namespace
`…OwnFixedPoint.Contraction`): `stockLogistic` is quarter-Lipschitz
(`abs_stockLogistic_sub_le_quarter`, from the sigmoid derivative), so the own-reference map is
Lipschitz on `[0,1]` with constant `K = β (U − H)/(4 log 2 · H)` (`stockOwnNext_sub_le_of_le`,
`dist_stockOwnNext_le`); the distance to any fixed point contracts by `K` per step
(`dist_stockOwnNext_fixedPoint_le`), the error of the iteration from `1/2` (from `1`) is at
most `K^n/2` (`dist_stockOwnIterHalf_le_half_mul_pow`, `dist_stockOwnIterOne_le_half_mul_pow`)
and tends to `0` when `K < 1`, that is `β (U − H) < 4 log 2 · H`
(`stockOwnContractionConstant_lt_one_iff`), with an explicit example.

**The reference root and the branches at large strength** [Lean]. `TwoRatesStockOwnRoot.lean`
(namespace `…OwnFixedPoint.RootAnalysis`): if `r(1/2) < ℓ_use < r(1)` there is a root
`x₀ ∈ (1/2, 1)` of `r(x₀) = ℓ_use` (`exists_stockOwnRef_eq_useAfter_half_one`), unique on `[0,1]`
by strict monotonicity (`stockOwnRef_eq_useAfter_unique_on_unit`). A root above `1/2` is never a
fixed point (`stockOwnFixedPoint_root_not_fixed_of_half_lt`); every fixed point is `1/2` or lies
strictly above `x₀` (`stockOwnFixedPoint_eq_half_or_root_lt`); a cluster point of fixed points as
`β → ∞` other than `1` and `1/2` equals `x₀` (`stockOwnFixedPoint_cluster_eq_root`), and a
convergent sequence of fixed points all different from `1/2` with `x₀ > 1/2` has limit `x₀` or
`1` (`stockOwnFixedPoint_cluster_eq_root_or_one_of_ne_half`); explicit example `γh = ζ = η = 1`,
`γr = 3/2` (`explicit_reference_root_example`).

**Comparative statics and endpoints in the strength** [Lean]. `TwoRatesStockOwnBetaStatics.lean`
(namespace `…OwnFixedPoint.BetaStatics`): at `β = 0` the map is constantly `1/2`
(`stockOwnNext_zero_beta`, `stockOwnFixedPoint_zero_beta_iff`) and both extreme fixed points
equal `1/2` (`stockOwnLeast_zero`, `stockOwnGreatest_zero`), continuously as `β → 0⁺`
(`continuousWithinAt_stockOwnLeast_zero`, `continuousWithinAt_stockOwnGreatest_zero`). `1/2` is
the least fixed point for all `β ≥ 0` exactly when `r(1/2) ≤ ℓ_use`
(`stockOwnLeast_eq_half_of_ref_half_le`, `stockOwnLeast_eq_half_iff` for `β > 0`); if
`r(1/2) > ℓ_use` every fixed point is strictly above `1/2` for positive strength
(`stockOwnFixedPoint_gt_half_of_ref_half_gt`) and both extreme fixed points are strictly
increasing in `β` (`stockOwnLeast_strictMonoOn_beta_of_ref_half_gt`,
`stockOwnGreatest_strictMonoOn_beta_of_ref_half_gt`); in that case both tend to `1` as
`β → ∞` (`tendsto_stockOwnLeast_atTop_one_of_ref_half_gt`,
`tendsto_stockOwnGreatest_atTop_one_of_ref_half_gt`). Whenever `ℓ_use < r(1)` the greatest
fixed point tends to `1` (`stockOwnGreatest_tendsto_one_of_ref_one_gt`), in particular in the
boundary case `r(1/2) = ℓ_use` (`stockOwnGreatest_tendsto_one_of_ref_half_eq`); and when
`r(1/2) ≤ ℓ_use < r(1)` or `r(1/2) = ℓ_use` there are at least two distinct fixed points for
all sufficiently large `β` (`exists_two_stockOwnFixedPoint_of_ref_half_le_of_ref_one_gt`,
`exists_two_stockOwnFixedPoint_of_ref_half_eq`), so multiplicity really occurs.

**What is not done.** In the stock chain the two-rates least-loss identities hold at `s0` only up
to the terminal count of `2` or `1` (the `1` in `V = 1 + a V′`), not exactly as `roundLoss`; the
chain has fixed counts (`1 + γh^ζ` against `1`), so the no-ban regime is not represented there;
`roundChoice` is the one-state family at the soft-maximum reference, with `present` a dummy. The
own-reference equation is explicit (`stockOwnFixedPoint`); its solution is in closed form only
when `γr = 0`; for `γr > 0` its solutions are located and ordered (the paragraphs above) but no
closed form is known, and the policy for general `K` is not computed.

## References

* Kydland, F. E. and Prescott, E. C. (1977) 'Rules Rather than Discretion: The Inconsistency of
  Optimal Plans', *Journal of Political Economy*, 85(3), pp. 473–491.
  https://doi.org/10.1086/260580
* Loewenstein, G. (1987) 'Anticipation and the Valuation of Delayed Consumption', *The Economic
  Journal*, 97(387), pp. 666–684. https://doi.org/10.2307/2232929
* Marcet, A. and Marimon, R. (2019) 'Recursive Contracts', *Econometrica*, 87(5), pp. 1589–1631.
  https://doi.org/10.3982/ECTA9902

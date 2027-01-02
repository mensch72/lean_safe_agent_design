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
* *Nonlocal endpoints do not inherit the local theorem.* **Question:** can the adjacent-stay endpoint argument be applied across an arbitrary gap? **Answer:** no, even at `θ = 1`, although this does not refute the global one-date conjecture. For the actual infinite-horizon `bitsLoss`, take `a = 1/5`, `g = 1/2` and the six-bit plan `twoDate 5 1`, which releases five bits at stay zero and one at stay two. Then

      bitsLoss (1/5) (1/2) 1 (twoDate 5 1) = 78019/90870,
      bitsLoss (1/5) (1/2) 1 (twoDate 6 0) = 73/85,
      bitsLoss (1/5) (1/2) 1 (twoDate 0 6) = 37804/43945,

  and the split is strictly better than both endpoints. The evaluations use the actual infinite-sum identity: for a feasible plan vanishing from stay `N`,

      bitsLoss a g θ b = (∑ t ∈ range N, g^t * bitsCount a b t ^ (-θ)) +
        (g^N * (1-g)⁻¹) * ((1-a)⁻¹) ^ (-θ).

  This compares only stays zero and two, not every possible one-date plan. *Names:* `bitsLoss_eq_prefix_add_tail`, `nonlocal_endpoint_counterexample`.
* *The global one-date reduction fails outside the stated exponent range.* **Question:** does the local `θ = 2` counterexample also beat every one-date plan for the actual infinite sum? **Answer:** yes. At `a = 1/4`, `g = 1/3` and `θ = 2`, the feasible four-bit plan `splitPlan = firstTwo 2 2` releases two bits in each of stays zero and one and has

      bitsLoss (1/4) (1/3) 2 splitPlan = 9603/39200
      < bitsLoss (1/4) (1/3) 2 (oneDate 4 T)

  for every natural `T`. The first two one-date losses are `3537/11552` at `T = 0` and `2796507/11101472` at `T = 1`; for `T ≥ 2`, termwise history comparison makes the stay-zero term alone at least `2304/6241`, already strictly above `9603/39200`. Thus the global reduction is false at `θ = 2` (the rate case `η = 2ζ`); the requested range `0 ≤ θ ≤ 1` remains open. *Names:* `global_oneDate_counterexample_theta_two`, `bitsLoss_splitPlan_lt_oneDate`, `not_global_oneDate_reduction_theta_two`.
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
* *Two reduced repeated-choice models.* **Question:** what follows if the one-shot soft choice is repeated, rather than using the five-field recurrence of Section 8.1? **Answer:** there are two distinct conditional models. In the stationary hold-then-choose-again model, a hold costs `T_b` and returns to the same choice point. With `q_b` the holding probability and `E₀ = 0`, `E_(n+1) = q_b(T_b + E_n)`, so

      E_n = q_b T_b geomSum q_b n  →  q_b T_b/(1 − q_b)     (0 ≤ q_b < 1).

  For `P.Ok`, positive `A`, `ωr`, `θ` and nonnegative `b`, `1/2 < q_b < 1`; every fixed positive horizon and the limit have no upper bound uniform in `b`. In the finite-stock depletion model, at remaining stock `k` the one-shot choice releases one bit immediately on `use` or after `T_k` on `hold`, then continues at stock `k−1`. Writing `w_k` for the one-shot mean wait, `W₀ = 0` and `W_(n+1) = w_(n+1) + W_n`. The one-shot bounds `T_k/2 < w_k < T_k` add to `S_n/2 < W_n < S_n` for `n > 0`, where `S_n = Σ_(k=1..n) T_k`. The release time is affine, `T_b = B₀ + sb`, with

      B₀ = log(1 + ωr/(θA))/(ωr + θA),     s = θ log 2/(ωr + θA).

  Hence `S_n = nB₀ + s n(n+1)/2`, and for every `n ≥ 1`,

      (s/4)n² < W_n < (B₀+s)n².

  These are reduced repeated-choice and stock-depletion calculations, not the Section 8.1 recurrence and not path-space expectation theorems for the full path-dependent stock metric. *Names:* `repeatedHoldMeanWait_eq_geomSum`, `tendsto_independentBitRepeatedHoldMeanWait`, `independentBitRepeatedHoldMeanWait_unbounded_fixed_horizon`, `independentBitRepeatedHoldMeanWaitLimit_unbounded`, `sequentialBitMeanWait_strict_bounds`, `sequentialBitReleaseTimeSum_eq`, `sequentialBitMeanWait_quadratic_bounds`.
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

Thus the quoted scale`, through the end of that paragraph, with:

Thus the quoted scale `2^(βb/(ζ(1+β)))` needs a horizon growing with `b`, a long-horizon limit, or a suitable supremum. Matching lower and upper bounds at that scale remain **open** for the actual recurrence. The fixed-horizon obstruction does not refute such a long-horizon theorem and says nothing about an upper bound. **Which limit ends the waiting is the question of Section 8.5**: none on long-term power, but one on what people can do soon. The generic log-odds criterion in Section 8.4 supplies a bound only after a concrete correction proves the required floor; the six concrete rows in Section 8.5 remain by hand.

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

*Why the bound is uniform.* The state comparison `releaseLoss P (step P σ) ≤ (2+g) releaseLoss P σ` and the mean-loss update give the indexed ratio recurrence

    R' ≥ (g/(2+g)) · (R + R^s)/(1 + R^s).

At the initial state, `X ≥ 1` implies `R₀ ≥ 1`. With `κ = g/(2(2+g))` and `r_* = κ^(1/(1−s))`, the scalar identity `κ r_*^s = r_*` and induction give `R_n ≥ r_*` for every `n`. Consequently `hold_n ≤ q < 1`, and the wait recurrence yields the displayed bound, independently of `X`, `b` and `n`. *Names:* `releaseLoss_step_le`, `initial_lossRatio_ge_one`, `lossRatio_step_ge`, `softFixedLower_le_lossRatio_state`, `meanWait_le_inv_softFixedLower_rpow`.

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

*Proof order.* For each fixed horizon, the actual waits converge as natural `b → ∞` to the finite scalar `limitE n`. Under the uniform contraction hypothesis, the limiting ratios tend geometrically to zero, the limiting holding probabilities tend to one, and `limitE n` is unbounded. Given `B`, first choose a horizon `n` with `B < limitE n`, then choose a sufficiently large finite `b` by fixed-horizon convergence. This is why `b` may depend on the chosen horizon and why the argument gives no eventual exponential lower bound at fixed horizon. *Names:* `tendsto_state_E`, `tendsto_limitR_of_uniform_long`, `unbounded_limitE_of_uniform_long`.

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
* *A log-odds floor is sufficient, but is not yet derived from the concrete metrics.* **Question:** what does a corrected release rule prove once its reachable log-odds are bounded below? **Answer and formula:** if every reachable corrected log-odds `x_n` satisfies `-M ≤ x_n`, then

      hold_n ≤ exp M/(1 + exp M),     E_n ≤ exp M,     sup_n E_n ≤ exp M.

  No convergence of `E_n` is assumed. Every deterministic corrected log-odds rule has exactly one whole backward behaviour; this is finite-horizon backward induction, not a general endless-play selection theorem. For a family with constant log-odds `x_i`, a bound uniform in both `i` and finite horizon holds **iff** there is one `M` with `-M ≤ x_i` for every `i`; no such converse is claimed for nonstationary rules. The explicit certificate

      offsetCredit M base = max 0 (-M − base)
      corrected base (offsetCredit M base) = floorLogOdds M base

  attains the floor, but does not derive it from `OpenHier.hoursScore`, a present-power metric or a fixed-time metric. The present-loss, fixed-time-loss and portion wrappers are applications of this same criterion, not independent integrations. *Names:* `follows_existsUnique`, `meanWaitWithSup_le_exp_of_logOdds_ge`, `uniform_const_wait_bound_iff`, `corrected_offsetCredit`.
* *Constant log-odds show where the bound is sharp.* For constant `x`,

      E_n = exp(-x) * (1 − holdOfLogOdds x ^ n).

  Thus `x = 0` gives `E_n = 1 − (1/2)^n`, while `x = −M` gives `E_n → exp M`; the general `exp M` bound is therefore sharp in the long-horizon constant-log-odds case. This is separate from the sufficient floor condition for nonstationary rules. *Names:* `meanWaitWith_const_closed`, `meanWaitWith_const_zero`, `tendsto_meanWaitWith_const_neg`.
* *The carried-account recursion is checked; its intended increments are not integrated.* For arbitrary `ρ,u`, the account `m₀ = u₀`, `m_(n+1) = u_(n+1) + ρ_n m_n` exists and is unique. If its dated credit satisfies `κm_t ≥ −M − originalLogOdds` on every reachable state, the same `sup_n E_n ≤ exp M` bound follows. This does not show that the intended counted-on increments, or any concrete present/fixed-time loss, supply that inequality. *Names:* `carriedAccount_existsUnique`, `carriedAccountRule_waitSup_le_exp_of_credit_ge`.
* *Stationary continuation equations are horizon-first.* **Question:** what equations does a fixed point of the continuation fields satisfy? **Answer and formula:** write `p = releaseProb`, `h = holdProb`, `v^r = releaseCount`, `v^h = holdCount` and `ℓ^r = releaseLoss`. At a fixed point with `W,M` held fixed,

      V = p^ζ v^r + h^ζ v^h,     L = p ℓ^r + h ℓ^h,     E = h(1+E).

  For valid parameters and an invariant state, `1 − a h^ζ > 0`, and solving these equations gives

      v^h = (1 + a p^ζ v^r)/(1 − a h^ζ),
      R = g φ_s(R) + (v^h)^(-θ)/ℓ^r,     E = 1/R^s.

  These are continuation fixed-point equations, not an identification with the finite-horizon sequence `state P n` or the bits-first `limitE`. *Names:* `stationary_V`, `stationary_L`, `stationary_E`, `stationary_holdCount_eq`, `stationary_lossRatio_eq`, `stationary_meanWait_eq`.
* *The stationary exponential scale is not the actual long-horizon theorem.* Under the scalar theorem's explicit stationary, contraction, `R ≤ 1` and dominant-release-count hypotheses, there are positive `c,C`, independent of `X` and `R`, such that

      c · waitScale X s ζ θ ≤ 1/R^s ≤ C · waitScale X s ζ θ,
      waitScale X s ζ θ = X^(sθ/(1+sζθ)).

  With `X = 2^b`, `s = β/η` and `θ = η/ζ`, the exponent is `β/(ζ(1+β))`, so the scale is `2^(βb/(ζ(1+β)))`. **Scope:** the theorem asserts no convergence and does not identify this fixed point with `state P n` or `limitE`; it therefore does not prove matching long-horizon bounds for the actual recurrence. *Names:* `exists_waitScale_bounds_of_scalarStationary`.
* *A fixed policy model does not by itself answer the question.* Its checked binding theorem gives
  an aggregate inequality under explicit hypotheses **[Lean]**. The always-release stock reading
  that withheld power remains “on paper” is **[by hand]**, not a consequence stated by that theorem.

*Boundary `s = 1`.* **Answer and formula:** `φ(1,R) = 2R/(1+R)`; pointwise strict scalar contraction at every positive ratio holds exactly when `2g ≤ 1`; one uniform factor `ρ < 1` exists exactly when `2g < 1`. Thus `g = 1/2` is the sharp equality witness: every positive ratio contracts strictly, but no single uniform factor works. For `g = exp(−ωr d)`, the uniform criterion is `log 2 < ωr d`. If `β = η` and `log 2 < ωr d`, then for every real `B` there are finite natural `b,n` with `B < meanWait (rateParams β η ζ ωH ωr d b) n`; the proof uses the iterated bits-first/horizon-second order. The equality case `log 2 = ωr d` is undecided, and no eventual exponential lower bound at fixed horizon follows. *Names:* `phi_one_eq`, `strict_contraction_one_iff`, `uniform_contraction_one_iff`, `exists_meanWait_rate_gt_of_boundary_of_log_lt`.

*Still open.* For the actual Section 8.1 recurrence: matching exponential lower and upper bounds in a specified long-horizon regime, path-space convergence, the boundary equality case `log 2 = ωr d`, and general short-stay bistability. For rule changes: derive the reachable log-odds floor from the intended account increments and from concrete `OpenHier.hoursScore`/`hours_promise`, present-power and fixed-time metrics. The six rows and the limsup/liminf and mean-wait proposals in Section 8.5 remain by hand until `Trial/Power/Axioms/RoughSoftWaitWhichLimit.lean` proves them; the stationary scale result above does not close those gaps.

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

* *Stock plan.* `Trial/Power/Axioms/TwoRates.lean`: `theoremC_T0_pos`, `bits_held_pos`. `Trial/Power/Axioms/TheoremCStock.lean`: `ban_rates`, `theoremC_continuous`, `theoremC_bits`; the comparison class and `t ≥ T₀` scope are as stated above.
* *Recurrence and bounded case.* `Trial/Power/Axioms/RoughSoftWaitRecurrence.lean`: `releaseLoss_step_le`, `initial_lossRatio_ge_one`, `lossRatio_step_ge`, `softFixedLower_le_lossRatio_state`, `meanWait_le_inv_softFixedLower_rpow`, `meanWait_independentBits_bounded`, `meanWaitSup_independentBits_bounded`, `meanWait_rate_independentBits_bounded`.
* *Long stays and fixed horizons.* `Trial/Power/Axioms/RoughSoftWaitObstruction.lean`: `tendsto_state_E`, `tendsto_limitR_of_uniform_long`, `unbounded_limitE_of_uniform_long`, `exists_meanWait_gt_of_uniform_long`. `Trial/Power/Axioms/RoughSoftWaitContraction.lean`: `strict_contraction_iff_longStayMargin_pos`, `g_phi_le_longStayRho_mul`, `exists_meanWait_gt_of_longStay`, `exists_meanWait_rate_gt_of_longStay`, `exists_limitE_linear_tail_of_longStayMargin_pos`, `exists_meanWait_gt_quarter_of_longStay`, `not_eventually_exponential_lower_bound_fixed_horizon`.
* *Boundary.* `Trial/Power/Axioms/RoughSoftWaitBoundary.lean`: `phi_one_eq`, `strict_contraction_one_iff`, `uniform_contraction_one_iff`, `rate_boundary_uniform_contraction_iff`, `exists_meanWait_rate_gt_of_boundary_of_log_lt`; scope in Section 8.4.
* *Rule corrections.* `Trial/Power/Axioms/RoughSoftWaitLimits.lean`: `follows_existsUnique`, `meanWaitWithSup_le_exp_of_logOdds_ge`, `uniform_const_wait_bound_iff`, `meanWaitWith_const_closed`, `meanWaitWith_const_zero`, `tendsto_meanWaitWith_const_neg`, `corrected_offsetCredit`, `carriedAccount_existsUnique`, `carriedAccountRule_waitSup_le_exp_of_credit_ge`; scope in Section 8.4.
* *Stationary continuation balance.* `Trial/Power/Axioms/RoughSoftWaitStationary.lean`: `stationary_V`, `stationary_L`, `stationary_E`, `stationary_holdCount_eq`, `stationary_lossRatio_eq`, `stationary_meanWait_eq`, `exists_waitScale_bounds_of_scalarStationary`; these are horizon-first scalar results, not convergence or actual long-horizon theorems.
* *Other formal companions.* `Trial/Power/Axioms/TwoRatesWait.lean`: `waitHier_promise_not_pays`, `waitHier_promise_pays_eventually`, `waitHier_axiomA_witness`. `Trial/Power/PolicyModelBinding.lean`: `bindingGainsNothing`, `bindingGainsNothing_of_ignoresMetrics`; neither is specifically an always-release stock theorem.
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

*Question.* The least-loss plans of Section 6 are the comparison objects of the metric, not rules
for the robot. The project's candidate rules decide step by step: the soft formula of
`notes/proposed-rule.md` (`Proposal.Obeys`) and the earlier one-state family with a reference
(`Par.rule`, `notes/constrained-rules.md`). What do they do on the two-rates stock: do they ban
actions, which plans do they favour, what closed forms and choice probabilities result, and how
does the step-by-step account of Section 9 behave along plays and on finite graphs?

*Answer.* The rule never excludes an action; it makes use unlikely, not impossible. Its
long-term power is the metric's own `L = −logb 2 (loss)`, so a least-loss plan maximises it. On a
two-round stock the choice between holding and using is governed by the difference of two
closed-form losses; with equal assistance and a reference at least both powers the net-score
difference is `(B(r) + (1 − w(r)) β_P) (ℓ_hold − ℓ_use)`, and the odds are `exp` of that. The
rule weakly prefers holding in the ban regime and using in the no-ban regime, strictly under the
strict inequalities, while both probabilities stay in `(0, 1)`. For general `K` the explicit
no-ban candidate is feasible exactly when `a + g a^(θ+1) ≤ 1` (for `K ≥ 2`), with closed forms
for candidate losses; the explicit hold-first candidate is feasible in the no-ban regime, uses
the whole stock and coincides with the ban plan at two rounds. The canonical least-loss plan is
an initial-ban candidate whose ban length is the first negative crossing capped at `K − 1`; every
least-loss plan agrees with it through the terminal date, uses the whole stock, and converges
pointwise to the explicit infinite-horizon plan as the horizon grows. The finite-horizon optimal
loss approaches the infinite-horizon value with an explicit geometric error bound.

On the five-state stock chain, under `γh ≥ 0`, `ζ > 0` and `γr ≥ 0` there is a unique
behaviour that follows the soft-maximum-reference rule (`stock_obeys_exactly_one`), and under
`γh > 0`, `ζ > 0`, `η/ζ > 0`, `γr ≥ 0` holding at the start is strictly preferred to using
(`stock_obeys_s0_use_lt_hold`). With the own reference `r(s) = L(s)` the behaviour is
governed by one scalar fixed-point equation `x = stockOwnNext … x`; under positive `γh`, `ζ`,
`η/ζ` and nonnegative `γr`, `β`, every fixed point lies in `[1/2, logistic soft maximum]`, one
exists, and numerically there can be several. Along a finite
play the account of Section 9 is bounded by `M ∑_{i=0}^{N} R^i` in the height `N`; along a general
play it has a product-sum closed form, with contraction, unboundedness, periodic and acyclic
criteria. On a finite graph with cycles, reachable simple cycles of product below one give a
uniform bound; in the critical case product at most one with zero gain on unit-product cycles
also bounds every play, while a reachable cycle of product above one with positive account, or
product one with positive gain, makes the account unbounded. The explicit continuous-stock plan
is least-loss among admissible plans with total use at most `totalUseIntegral`, positive tail
values and integrable loss. The older series of wait-weight moments, binomial-index moments and
general-exponent cross-discount slices is retained in the module catalogue (`MAP.md`,
`tools/map/kinds.tsv`) and in the source modules; no single theorem for all orders is asserted in
Lean.

### 11.1 The rule at one state and on two rounds

Under `Proposal.Obeys` every action of the robot's menu at a nonterminal state has strictly
positive probability, and where two actions are available neither is certain. The odds of two
actions are `exp` of the difference of their scores. If all other parts of the score agree and
the strength of the restraint of power is not negative, the rule never gives the action of lower
long-term power the higher probability; for `K ≥ 2` with positive counts, shifting use from date 1
to date 0 always lowers the long-term power from date 1 on. Thus on the stock the rule never
reproduces the ban of a least-loss plan.

Put `roundL g θ K V = −logb 2 (roundLoss g θ K V)`. It is antitone in the loss, so a least-loss
plan maximises it: some plan does in every positive-length `K`-round stock, and the explicit
candidates do in their regimes. For one counted human with `ξ = 1/ζ` and `ρ = 1`, on a pure
trajectory with positive step counts and `γr ≥ 0`, the paper's `paperLP` is `−logb 2` of the
discounted sum of `V(s)^(−η/ζ)` with `g = γ_r` and `θ = η/ζ`; the step cost `2^(−η P)` is
`V^(−η/ζ)`.

For `a > 0`, `R > 0` and `0 ≤ x < R` let `roundTwoV a R x` be the plan that uses `x` at date 0 and
`R − x` at date 1: `V_0 = x + a (R − x)`, `V_1 = R − x`. It is a feasible plan, its loss is
`(x + a (R − x))^(−θ) + g (R − x)^(−θ)`, and `x = 0` is the ban plan `roundBanV2`. At the choice
point `roundChoice a g θ R x qH qU` the two actions `hold` and `use` have the long-term powers of
these plans and the assistance values `qH`, `qU`. Under `P.Ok` the `Par` family gives the
probabilities in closed form; they are strictly mixed, and with equal assistance and a reference
`r` at least both powers the net score difference is `(B(r) + (1 − w(r)) β_P) (ℓ_hold − ℓ_use)`.
Hence, under `P.Ok`, the rule weakly prefers the action with the greater long-term power: holding
in the ban regime (`1 ≤ a + g a^(θ+1)`, where the hold plan has least loss) and using as the
no-ban candidate does when there is no ban (`a + g a^(θ+1) < 1`). With arbitrary assistance the
net difference is `w(r) β_A (qH − qU) + (B(r) + (1 − w(r)) β_P) (ℓ_hold − ℓ_use)`, so the rule
trades assistance against long-term power at the rate `(B(r) + (1 − w(r)) β_P)/(w(r) β_A)` per unit
of assistance. At the soft-maximum reference `r = softMax β menu after` (with `β > 0`) the odds
are `exp` of that coefficient times the difference of the powers. With a strict ban condition
`1 < a + g a^(θ+1)` the holding plan has strictly smaller loss than every `roundTwoV a R x` with
`0 < x < R`, and the preference for holding is strict; without a ban the no-ban candidate has
strictly smaller loss than holding (by strict convexity of the mixture `rpow_mix_lt`), so the rule
gives holding strictly smaller probability than using. For general `K`, the date-`t` suffix choice
has the same net-score formula and, with equal assistance, prefers the action of greater
remaining-horizon power at any reference at least both powers; `roundTailL_shiftUse_lt` gives the
same direction against shifting use from date 1 to date 0.

### 11.2 Explicit candidates and the choice rule at general `K`

For `0 < a < 1`, `0 < g < 1`, `θ > 0`, `R > 0` and `K ≥ 2` the no-ban candidate
`roundCandV K a g θ R` is a feasible plan exactly when `a + g a^(θ+1) ≤ 1`; it is still
feasible at equality but not in a strict ban regime. In one round
`roundCandV_leastLoss_one` gives feasibility and least-loss without any ban condition.
The hold-first profile `roundHoldSucc a W` has counts `a W 0, W 0, W 1, …`, date-zero use zero,
total use unchanged and loss `(a W 0)^(−θ) + g · roundLoss g θ K W`. The candidate
`roundHoldCandV` (hold at date 0, then the no-ban candidate) is feasible in the no-ban regime,
uses exactly `R`, and has exact loss and power at `K + 1`; at `K = 2` it coincides with
`roundBanV2` and with `roundTwoV a R 0`.

For the no-ban candidate the loss and power have the closed forms

    roundLoss g θ K (roundCandV K a g θ R) = R^(−θ) * roundD K a g θ^(θ + 1),
    roundL g θ K (roundCandV K a g θ R) = θ * logb 2 R − (θ + 1) * logb 2 (roundD K a g θ),

where `roundD K a g θ = 1 + (1 − a) roundC0 a g θ (1 − roundK g θ^(K − 1))/(1 − roundK g θ)`;
the rational-denominator form is `roundLoss_roundCandV_closed`.
For the initial-ban candidate the loss is the two geometric blocks

    (R / roundPeakD)^(−θ) · ((a^s)^(−θ) geomSum (g a^θ) (s + 1)
      + g^(s + 1) roundBanRho^(−θ) geomSum (roundK g θ) (K − s − 1)),

fully closed with `(1 − r^N)/(1 − r)` in `roundLoss_roundBanCandV_closed` and
`roundPeakD_eq_closed`, with the power `roundL_roundBanCandV`; at `s = 0` the prefix ratio is the
no-ban first ratio.

The date-0 choice between two plans is `roundPlanChoice g θ K V W`, with net-score difference
`(B(r) + (1 − w(r)) β_P) (roundL g θ K V − roundL g θ K W)` at a reference at least both powers.
For positive losses and `P.Ok` the rule weakly prefers the plan of smaller loss, strictly for
strictly smaller loss, with equal probabilities for equal losses. The explicit candidates are
weakly preferred to every alternative in their regimes; some least-loss plan is preferred to
every plan with no smaller loss. At the soft-maximum reference the probabilities are the
Boltzmann form `exp(C ℓ)/(exp(C ℓ₁) + exp(C ℓ₂))` with `C = B(r) + (1 − w(r)) β_P`; at `K = 2`
the `roundChoice` probabilities coincide with `roundPlanChoice`. The suffix `roundSuffix t V`
reindexes counts from date `t`; `roundLoss_add_roundSuffix` and `roundTotalUse_add_roundSuffix`
split loss and total use exactly into prefix and suffix, and `roundPlan_roundSuffix` keeps a suffix
feasible. The date-`t` preference, odds and least-loss statements (`roundPlanChoiceAt_net_sub`,
`roundPlanChoiceAt_odds`, `roundPlanChoiceAt_law_false_le_true_iff`) have the same form; hold-first
feasibility gives a sharp threshold statement for the explicit no-ban candidate, including
equality. Horizon and discount limits, strict monotonicity in the horizon, ban-length comparisons,
discount endpoints and convexity of the round loss are tabulated in the declaration list below.

### 11.3 Optimal plans, horizon limits and truncation

For the explicit initial-ban candidate `roundBanCandV` with `s < K`, feasibility is equivalent to
the active crossing term `roundBanD a g θ s` being nonpositive when `s + 1 < K` (vacuously when
`s = K − 1`), and the candidate is least-loss exactly when all crossing terms on its ban prefix are
nonnegative and, when `s + 1 < K`, its first active crossing term is nonpositive (equivalently its
prefix exchange brackets are nonnegative, its tail brackets vanish and its first active use is
nonnegative). A negative prefix crossing makes it feasible but strictly suboptimal. The canonical
optimal ban length `roundOptimalBan` is the first negative crossing capped at `K − 1`; its candidate
is least-loss, and every least-loss plan agrees with it through the terminal date. The no-ban
candidate is least-loss at the non-strict threshold `a + g a^(θ+1) ≤ 1` (uniquely); in the strict
no-ban regime the canonical ban is zero and a strict ban with at least two rounds gives a positive
ban. Every least-loss plan uses the whole stock, and the canonical optimum is strictly better than
a feasible plan exactly when they differ somewhere in the horizon.

For an arbitrary feasible round plan with full stock use, being least-loss is equivalent to the
existence of a nonnegative marginal certificate, equivalently marginal dominance and global
exchange-bracket balance; the canonical ban candidate satisfies the certificate. Scale
invariance: multiplying every count by a positive constant scales total use by that constant and
the loss by `c^(−θ)`, and least-loss plans are exactly scaled copies; at fixed positive horizon a
larger stock has strictly smaller optimal loss. A longer horizon has strictly smaller optimal
loss and strictly greater optimal power; increasing the discount increases every plan's loss and
the least-loss value strictly when there are at least two rounds.

The canonical ban length stabilises at the first negative crossing once the horizon passes it;
the finite optimal loss and its long-term power converge to the explicit infinite-horizon values,
and every least-loss plan converges pointwise to the explicit infinite plan. Beyond the first
crossing the canonical optimal value equals the fixed-ban candidate, giving an explicit geometric
truncation bound; one explicit positive constant bounds every positive horizon, and for every
positive tolerance a finite-horizon plan is exactly optimal on its horizon and within that
tolerance of the infinite optimum. The fixed-state problem has a least-loss plan whenever a
feasible plan exists, a unique one through the terminal date, with exact two-round regime
formulas, convexity and continuity in the initial count and stock, and closed forms also for a
growing count discount `a ≥ 1`. For `0 < a < 1`, `g > 0`, `θ > 0` and `R > 0`, the global
fixed-stock minimiser of the two-round value on `0 < x < R` is explicit: if
`a (1 + d) ≤ 1` with `d = (g (1 − a)^θ)^(1/(θ+1))` it is the critical point `x = R / (1 + d)`
with value `(1 + d)^(θ+1)/R^θ`; otherwise it is `x = a R` with value
`(a^(−θ) + g) R^(−θ)`. At equality the two descriptions coincide, and in both cases it is unique.

### 11.4 The account along plays and on finite graphs

For an endpoint-indexed `FinitePlay` with nonnegative increments `u ≤ M` and edge factors
`0 ≤ ρ ≤ R`, the account `m₀ = u s`, `m' = u v + ρ t v · m` is at most
`horizonBound M R n = M ∑_{i < n+1} R^i` in the length `n`; a strict height function rules out
cycles and bounds the length, so a hierarchy of height at most `N` has every play's account at
most `horizonBound M R N`. If `0 ≤ R < 1` the bound `M/(1 − R)` is independent of the length; a
canonical chain attains `horizonBound` exactly at every horizon and the contracting bound is
least possible.

For a factor sequence `ρ` and increments `u`, the recursion `m 0 = u 0`,
`m (n+1) = u (n+1) + ρ n * m n` has the closed form
`m N = ∑_{k ≤ N} u k * ∏_{j < N − k} ρ (k + j)`. Uniform contraction `0 ≤ ρ n ≤ θ < 1` with
`0 ≤ u n ≤ M` gives `m N ≤ M/(1 − θ)`; `ρ n ≥ 1` eventually with `u n ≥ c > 0` gives
unboundedness (and for `playAccount` divergence to `+∞`). For strictly positive `L`-periodic
factors with `0 ≤ u n ≤ M` and `0 ≤ ρ n ≤ R` for some `R ≥ 1`, period product `q < 1` gives a
uniform bound; with `u n ≥ c > 0`, `q ≥ 1` gives unboundedness. For a finite acyclic graph every
play repeats no state and has length at most `|V|`, so every nonnegative account is at most
`M geomSum R |V|` and at most `M |V| (max 1 R)^|V|`. Constant increments give
`c · geomSum r (K + 1)`, with limits `c/(1 − r)` for `0 ≤ r < 1`, linear growth at `r = 1`, and
divergence for `r ≥ 1`, `c > 0`; on a mere wait `r = 1` exactly at `ζ ω_H = ω_r`.

On a finite graph with cycles (finite state space, nonnegative increments and factors bounded by a
uniform constant), if every reachable simple cycle has edge product below one, then every play
from the start has an account bounded by one uniform constant. In the critical case, if every
reachable simple cycle has product at most one and every reachable positive-length cycle of product
one has zero gain, all accounts are still uniformly bounded. A reachable cycle of product above one
with positive account, or of product one with positive gain, makes the accounts unbounded. The
proof uses cycle erasure, a uniform simple-cycle bound, a Bellman potential and a per-vertex
contribution geometric recurrence.

### 11.5 The stock chain and its own-reference fixed point

`Trial/Power/OwnReference/StockChain.lean` builds a five-state deterministic `RoundModel` with
one human, two robot actions at the start (`hold`, `use`) and two goals. For `γh ≥ 0`, `ζ > 0`
and `γr ≥ 0`, its `Proposal` obeys the laws, with long-term power `stockLP` and the soft-maximum
reference; the capability count is `1 + γh^ζ` at `s0` and at `s1hold` and `1` at `s1use`, and
the long-term power at `s1hold` and `s1use` is `−logb 2` of the two-date discounted loss sum.
Existence and uniqueness of the behaviour that follows the rule hold there; the probabilities at
`s0` are explicit, the reference cancels, and under `γh > 0`, `ζ > 0`, `η/ζ > 0`, `γr ≥ 0`
holding is strictly preferred at the start. With the own reference `r(s) = L(s)` and a continuous
power strength, `ζ > 0`, `γh ≥ 0`, `γr ≥ 0`, `ε > 0` and an `Ok` picker there is a behaviour that
follows the rule, and with the project's measures for steerability and harm a `Pick` picks exactly
one. At `s0` the fixed point is the scalar equation
`x = stockOwnNext γh ζ γr η β x`; every solution lies strictly between 0 and 1, lies in
`[1/2, 1/(1 + exp(−β (ℓ_hold − ℓ_use)))]` under `γh > 0`, `η/ζ > 0`, `γr ≥ 0`, `β ≥ 0`, and one
exists under `γh > 0`, `ζ > 0`, `η/ζ > 0`, `γr ≥ 0`, `β ≥ 0`. Under the same positivity and order
assumptions, the two special endpoints `1/2` and the logistic soft maximum are fixed points under
their respective reference inequalities. Numerically the own-reference equation can have
several solutions (`tools/rates/rule_own_stock.py`; for example three at
`γh = 0.7, ζ = 2, γr = 0.8, θ = 1, β = 100`), and for
smaller `β` one fixed point strictly between `1/2` and the soft-maximum value.

### 11.6 The continuous-stock least-loss plan

The explicit piecewise-exponential plan `use A ωr θ` has closed loss
`exp(−ωr ban) (1/A + (1 + θ)/ωr)` (equivalently `exp(−ωr ban) totalUseIntegral/A`) and
cumulative marginal value equal to the constant price at the ban. The variational preliminaries
define `planValue`, `planLoss`, the variation weight, the triangular variation kernel and the
first-variation identity; the assembly lemmas identify the plan-level and analytic loss and give
integrability of the variation kernel. The final tangent-inequality argument proves that for
`A, ωr, θ > 0`, a nonnegative integrable plan `n'` (`IsPlan`, i.e. `n' ≥ 0` and integrable on
`(0, ∞)`) with total use at most `totalUseIntegral`, positive tail values and integrable loss
satisfies `loss (use) ≤ loss n'` (and the `planLoss` form). The explicit-plan consequences evaluate
the equality case and the marginal identities. The initial ban is strictly decreasing in `A`,
`ωr` and `θ`; the stock-scale truncation bounds and uniform boxes are in the modules catalogued in
`MAP.md` and `tools/map/kinds.tsv`.

### 11.7 Related results and what is not done

Related two-rates developments are recorded here as module entries: independent-bit release time
and one-shot soft wait, repeated-choice reduced models, the `β < η` bounded recurrence and the
long-stay obstruction, binding gain (one-stay and general unit volume), plan and marginal
truncation, and the wait-weight/cross-discount series. The latter series checks moments of the
wait weights orders 2 to 21, binomial-index moments and general-exponent cross-discount slices
file by file; the module inventory is in `MAP.md` and `tools/map/kinds.tsv`, and the declarations
are in the source modules.

*What is not done.* In the stock chain the two-rates least-loss identities hold at `s0` only up
to the terminal count of `2` or `1` (the `1` in `V = 1 + a V′`), not exactly as `roundLoss`; the
chain has fixed counts (`1 + γh^ζ` against `1`), so the no-ban regime is not represented there;
`roundChoice` is the one-state family at the soft-maximum reference, with `present` a dummy; the
full general-`K` policy is not computed. The fixed-state continuation has the Bellman recursion
`roundBellmanFrom_iff_leastLossFrom` and the plan choice has the sigmoid forms; no closed-form
full policy is given. For the continuous-stock plan the least-loss theorem is assembled; the
path-space and infinite-play interpretations of Section 8 remain separate. No single theorem for
all orders of the wait-weight moment series is asserted in Lean. The source modules and `MAP.md`
are the inventory.

### 11.8 Lean declarations and exact scopes (names last)

* *The rule at one state and on two rounds.* `Trial/Power/Axioms/TwoRatesPolicy.lean`:
  `obey_pos`, `obey_lt_one`, `obey_odds`, `obey_power_pref`, `roundL`, `roundL_le_iff`,
  `exists_roundL_max`, `roundCandV_roundL`, `roundBanV2_roundL`, `roundTailL`,
  `roundTailL_shiftUse_lt`, `twoRoundChoice_net_sub`, `twoRoundChoice_odds`,
  `twoRoundChoice_le_of_le`, `twoRoundChoice_lt_of_lt`, `twoRoundChoice_ban_le`,
  `twoRoundChoice_use_le`, `shiftUse_pref`.
  `Trial/Power/Axioms/TwoRatesMetric.lean`: `paperLP_eq_neg_logb_discSum_of_restLaw_pure`,
  `discSum_range_roundLoss`, `twoRates_presentCost`. `Trial/Power/Axioms/TwoRatesChoice.lean`:
  `roundTwoV`, `roundTwoV_plan`, `roundLoss_roundTwoV`, `roundTwoV_hold`, `roundChoice`,
  `roundChoice_law_use_expanded`, `roundSoftPolicy_use_pos`, `roundSoftPolicy_use_lt_one`,
  `ban_benchmark_but_soft_use_pos`, `noBan_benchmark_and_soft_use_pos`, `roundChoice_net_sub`,
  `roundSoftPolicy_odds`, `roundSoftPolicy_ban_le`, `roundSoftPolicy_noBan_le`,
  `roundCandV_two_eq_roundTwoV`, `roundLoss_roundTwoV_lt`, `roundSoftPolicy_ban_lt`,
  `twoRoundChoice_ban_lt`, `roundCandV_two_loss_lt`, `rpow_mix_lt`, `roundSoftPolicy_noBan_lt`,
  `roundCandV_roundL_lt_ban`, `twoRoundChoice_noBan_lt`.
* *General-`K` candidates and choices.* `Trial/Power/Axioms/TwoRatesRounds.lean`:
  `roundCandV_leastLoss_one`. `Trial/Power/Axioms/TwoRatesCandFeasibility.lean`:
  `roundCandV_plan_iff_threshold_le`, `not_roundCandV_plan_of_strict_ban`,
  `roundCandV_plan_one_of_strict_ban`. `Trial/Power/Axioms/TwoRatesHoldFirst.lean`:
  `roundHoldSucc`, `roundHoldSucc_plan`, `roundHoldCandV`, `roundHoldCandV_plan`,
  `roundHoldCandV_totalUse`, `roundLoss_roundHoldCandV_succ`, `roundL_roundHoldCandV_succ`,
  `roundHoldCandV_two`, `roundHoldCandV_two_eq_roundTwoV`, `roundLoss_roundHoldCandV_two`.
  `Trial/Power/Axioms/TwoRatesRoundClosedForms.lean`: `roundLoss_roundCandV`,
  `roundLoss_roundCandV_eq_rpow`, `roundLoss_roundCandV_closed`, `roundD_eq_closed`,
  `geomSum_eq_div`, `roundL_roundCandV`,
  `roundLoss_roundBanCandV`, `roundLoss_roundBanCandV_closed`, `roundPeakD_eq_closed`,
  `roundL_roundBanCandV`, `roundBanRho_zero`. `Trial/Power/Axioms/TwoRatesRoundKChoice.lean`:
  `roundPlanChoice`, `roundPlanChoice_net_sub`, `roundPlanChoice_law_false_le_true_iff`,
  `roundPlanChoice_law_false_lt_true_iff`, `roundCandV_choice_le`, `roundBanCandV_choice_le`,
  `exists_roundPlanChoice_max`, `roundBanCandV_choice_roundCandV`,
  `roundPlanChoice_softPolicy_true`, `roundPlanChoice_softPolicy_false`,
  `roundChoice_law_use_eq_roundPlanChoice`. `Trial/Power/Axioms/TwoRatesRoundSuffixChoice.lean`:
  `roundSuffix`, `roundLoss_add_roundSuffix`, `roundTotalUse_add_roundSuffix`,
  `roundPlan_roundSuffix`, `roundPlanChoiceAt_net_sub`, `roundPlanChoiceAt_odds`,
  `roundPlanChoiceAt_law_false_le_true_iff`,
  `roundPlanChoiceAt_leastLoss_le`, `exists_roundPlanChoiceAt_max`,
  `roundPlanChoiceAt_softPolicy_true`, `roundPlanChoiceAt_softPolicy_false`,
  `roundCandV_choiceAt_le`, `roundPlanChoiceAt_roundSuffix_leastLoss_le`.
  `Trial/Power/Axioms/TwoRatesHoldFirstFeasibility.lean`: `roundHoldSucc_plan_iff`,
  `roundHoldCandV_plan_iff_threshold_le`, `roundHoldCandV_plan_two`,
  `roundLoss_roundHoldCandV_succ_closed`. `Trial/Power/Axioms/TwoRatesHorizonTail.lean`:
  `tendsto_roundD_succ`, `tendsto_roundPeakD_add_ban`, `tendsto_roundK_horizon`,
  `tendsto_roundBanRho_horizon`, `strictMono_roundD_succ`, `strictMono_roundPeakD_add_ban`,
  `roundDInf_sub_roundD_succ`, `dist_roundD_succ_eq_tail`.
  `Trial/Power/Axioms/TwoRatesBanComparison.lean`: `roundPeakH_pow_div_succ_lt`,
  `strictAnti_roundBanRho`, `roundBanRho_lt_roundC0`, `roundK_lt_roundC0`.
  `Trial/Power/Axioms/TwoRatesDateStatics.lean`: `roundSuffix_one_roundHoldSucc`,
  `roundPlanChoiceAt_one`, `roundLoss_mono_prefix`, `roundTotalUse_roundSuffix_antitone`,
  `roundLoss_roundSuffix_discounted_antitone`. `Trial/Power/Axioms/TwoRatesDiscountLimits.lean`:
  `tendsto_roundK_zero`, `tendsto_roundK_one`, `tendsto_roundD_zero`, `tendsto_roundD_one`,
  `tendsto_roundBanRho_zero`, `tendsto_roundBanRho_one`. `Trial/Power/Axioms/TwoRatesConvexity.lean`:
  `rpow_neg_strictConvexOn`, `roundPlan_roundMix`, `roundLoss_roundMix_le`, `roundLoss_roundMix_lt`.
* *Optimal plans and truncation.* `Trial/Power/Axioms/TwoRatesBanOptimality.lean`:
  `roundBanCandV_plan_iff`, `roundBanCandV_leastLoss_iff`, `roundBanCandV_leastLoss_iff_brackets`,
  `exists_roundPlan_lt_roundBanCandV_of_roundBanD_neg`. `Trial/Power/Axioms/TwoRatesOptimalBan.lean`:
  `roundOptimalBan_spec`, `roundBanCandV_optimalBan_leastLoss`,
  `roundPlan_eq_roundBanCandV_optimalBan_of_leastLoss`, `roundCandV_leastLoss_of_threshold_le`,
  `roundCandV_unique_of_leastLoss_of_threshold_le`, `roundOptimalBan_eq_zero_of_threshold_lt`,
  `roundOptimalBan_pos_of_strict_ban`, `roundTotalUse_eq_of_leastLoss`,
  `roundLoss_optimalBan_lt_iff`. `Trial/Power/Axioms/TwoRatesGeneralOptimality.lean`:
  `roundPlan_leastLoss_iff_exists_marginalCertificate`, `roundMarginalDominance_iff_exchangeBalance`,
  `roundMarginalCertificate_iff_dominance`. `Trial/Power/Axioms/TwoRatesScaleInvariance.lean`:
  `roundScale`, `roundTotalUse_roundScale`, `roundPlan_roundScale`, `roundPlan_roundScale_iff`,
  `roundLoss_roundScale`, `roundLeastLoss_roundScale_iff`, `roundLeastLoss_eq_roundScale`,
  `roundLeastLoss_loss_lt_of_stock_lt`, `roundLeastLoss_roundL_lt_of_stock_lt`.
  `Trial/Power/Axioms/TwoRatesOptimalStatics.lean`: `roundLeastLoss_loss_lt_of_horizon_lt`,
  `roundLeastLoss_roundL_lt_of_horizon_lt`, `roundLeastLoss_loss_lt_of_discount_lt`,
  `roundLeastLoss_roundL_lt_of_discount_lt`, `roundLeastLoss_loss_eq_one`,
  `roundLeastLoss_roundL_eq_one`. `Trial/Power/Axioms/TwoRatesOptimalHorizon.lean`:
  `roundLoss_optimalBan_add_firstBanCrossing`, `tendsto_roundLoss_optimalBan_add_firstBanCrossing`,
  `tendsto_roundL_optimalBan_add_firstBanCrossing`, `tendsto_leastLoss_roundPlan_add_firstBanCrossing_date`.
  `Trial/Power/Axioms/TwoRatesOptimalHorizonStatics.lean`: `roundOptimalPlan`, `roundOptimalLoss`,
  `roundOptimalL`, `roundOptimalPlanInf`, `roundOptimalLossInf`, `roundOptimalLInf`,
  `tendsto_roundOptimalLoss`, `tendsto_roundOptimalL`, `tendsto_roundOptimalPlan_date`,
  `tendsto_leastLoss_roundPlan_date`. `Trial/Power/Axioms/TwoRatesHorizonTruncation.lean`:
  `roundBanCandVLossInf_sub_roundLoss_add_ban_le`. `Trial/Power/Axioms/TwoRatesOptimalHorizonTruncation.lean`:
  `roundOptimalLossInf_sub_roundOptimalLoss_add_firstBanCrossing_le`, `exists_epsilon_optimal_roundPlan`.
  `Trial/Power/Axioms/TwoRatesSharpTruncation.lean`:
  `roundOptimalLossInf_sub_roundOptimalLoss_le_uniform_geometric`,
  `roundOptimalLossUniformTruncationConst_pos`. `Trial/Power/Axioms/TwoRatesOptimalPolicy.lean`:
  `roundOptimalPlan_choice_half_le`, `roundOptimalPlan_choiceAt_half_le`.
  `Trial/Power/Axioms/TwoRatesOptimalPolicyMixing.lean`:
  `roundPlanChoice_law_true_eq_sigmoid`, `roundPlanChoice_law_true_eq_sigmoid_power`,
  `roundPlanChoiceAt_law_true_eq_sigmoid_power`, `roundOptimalPlan_choice_eq_half_iff`. `Trial/Power/Axioms/TwoRatesGeneralHorizonBellman.lean`:
  `roundPlanFrom_succ_iff`, `roundLeastLossFrom_succ_iff`,
  `roundLeastLossFrom_of_continuation_le`. `Trial/Power/Axioms/TwoRatesGeneralHorizonRecursion.lean`:
  `roundBellmanFrom_iff_leastLossFrom`. `Trial/Power/Axioms/TwoRatesFixedStateGeneralMinimizer.lean`:
  `twoRoundStockRoot`, `twoRoundStockCriticalPoint`. `Trial/Power/Axioms/TwoRatesFixedStateGeneralGlobal.lean`:
  `roundFixedStateValue_two_isMinOn_critical_rpow`, `roundFixedStateValue_two_isMinOn_cross_rpow`.
  `Trial/Power/Axioms/TwoRatesGeneralMinimizerGlobal.lean`:
  `roundFixedStateValue_two_cross_value`, `roundFixedStateValue_two_critical_eq_rpow`,
  `roundFixedStateValue_two_eq_critical_iff`, `roundFixedStateValue_two_eq_cross_iff`.
  `Trial/Power/Axioms/TwoRatesFixedStateExistence.lean`:
  `exists_roundLeastLossFrom_of_feasible`. `Trial/Power/Axioms/TwoRatesFixedStateStructure.lean`:
  `roundLeastLossFrom_unique`. The remaining fixed-state,
  two-round, plan-statistic, uniform-box, wait-weight-moment and cross-discount modules are
  catalogued in `MAP.md` and `tools/map/kinds.tsv`; their declarations are in the source modules.
* *The account.* `Trial/Power/Axioms/TwoRatesAccountFinite.lean`:
  `FinitePlay.account_le_horizonBound`, `FinitePlay.length_le_height`,
  `FinitePlay.length_eq_zero_of_cycle`, `FinitePlay.account_le_horizonBound_of_height_le`,
  `FinitePlay.account_le_inv`. `Trial/Power/Axioms/TwoRatesPlayAccount.lean`:
  `playAccount_closed`, `playAccount_closed_prefProd`, `playAccount_const`,
  `playAccount_bounded_of_contracting`, `playAccount_unbounded_of_eventually_one_le`,
  `playAccount_tendsto_atTop_of_eventually_one_le`. `Trial/Power/Axioms/TwoRatesGeneralAccount.lean`:
  `accountAlong_closed`, `accountWeight`, `accountAlong_const`,
  `accountAlong_prefix_formula_not_valid`, `accountAlong_le_of_uniform_contraction`,
  `accountAlong_unbounded_of_eventually_one_le`, `accountAlong_le_of_periodic`,
  `accountAlong_unbounded_of_periodic_one_le`, `twoCycleAccount_bounded`.
  `Trial/Power/Axioms/TwoRatesAccountAcyclic.lean`: `pathAccount`, `pathAccount_bound`,
  `follows_nodup_of_acyclic`, `follows_length_le_card_of_acyclic`,
  `pathAccount_bound_of_acyclic`, `pathAccount_bound_of_acyclic_simple`, `acyclic_of_rank`.
  `Trial/Power/Axioms/TwoRatesAccountRegimes.lean`: `account_const_eq_geomSum`,
  `account_const_eq_div`, `account_const_limit_sub`, `tendsto_account_const_of_lt_one`,
  `account_const_one`, `tendsto_account_const_of_one_le`, `mereWaitRatio_eq_one_iff`.
  `Trial/Power/Axioms/TwoRatesAccountFiniteSharpness.lean`: `constantPlay_account`,
  `horizonBound_le_of_forall_account_le`, `tendsto_constantPlay_account`,
  `mul_inv_le_of_forall_constantPlay_account_le`. `Trial/Power/Axioms/TwoRatesCycleAccount.lean`:
  `playTransfer_eq_offset_add_mul`, `account_eq_offset_add_prod`,
  `unbounded_of_reachable_cycle_pos_offset`, `unbounded_of_reachable_cycle_pos_account`.
  `Trial/Power/Axioms/TwoRatesCycleAccountUnbounded.lean`: `account_append_cycle`,
  `account_repeatCycle_of_prod_eq_one`, `unbounded_of_one_lt_prod`, `unbounded_of_prod_eq_one`.
  `Trial/Power/Axioms/TwoRatesCycleErasure.lean`: `exists_decomposition`,
  `exists_reachable_cycle_max`. `Trial/Power/Axioms/TwoRatesCycleAccountBellman.lean`:
  `account_le_of_potential`, `account_bounded_of_potential`, `account_le_horizonValue`.
  `Trial/Power/Axioms/TwoRatesCycleAccountBounded.lean`:
  `account_bounded_of_reachable_simpleCycles_lt_one`.
  `Trial/Power/Axioms/TwoRatesCycleAccountCriticalBounded.lean`:
  `account_bounded_of_reachable_simpleCycles_le_one_of_cycleGain_eq_zero`.
* *The stock chain and own reference.* `Trial/Power/OwnReference/StockChain.lean`:
  `stockData_ok`, `stock_count_s0`, `stock_count_s1hold`, `stock_count_s1use`,
  `stock_lp_s1hold`, `stock_lp_s1use`, `stock_obeys_exactly_one`, `stock_obeys_s0_hold`,
  `stock_obeys_s0_use`, `stock_loss_s1hold_lt_s1use`, `stock_obeys_s0_use_lt_hold`,
  `stock_obeys_own_exists`, `stock_own_picked_exactly_one`, `stockVersionsOwn`,
  `stockVersionsOwnMeasure`. `Trial/Power/OwnReference/StockOwn.lean`: `stock_refOwn_s0`,
  `stock_refOwn_s0_discSum`, `stock_obeys_own_iff_fixedPoint`, `stock_score_hold`,
  `stock_score_use`, `stockOwnNext`, `stockOwnFixedPoint`, `stockOwnFixedPoint_bounds`,
  `stockOwnFixedPoint_ge_half`, `exists_stockOwnFixedPoint`, `stockOwnFixedPoint_le`,
  `stockOwnFixedPoint_range`, `stockOwnFixedPoint_half`, `stockOwnFixedPoint_soft`,
  `stockHoldAfter_gt_stockUseAfter`, `stockHoldTailLoss_lt_useTailLoss`.
  `Trial/Power/OwnReference/StockOwnConstants.lean`: `stockOwnHoldLoss`, `stockOwnUseLoss`,
  `stockOwnStartHoldLoss`, `stockOwnStartUseLoss`, `stockOwn_holdLoss_lt_useLoss`.
  `Trial/Rules/ProposalEval.lean`: `obeys_power_apply`, `obeys_power_strict_pref`.
  `Trial/Rules/ProposalZero.lean`: `unprevented_eq_zero_of_cells_nil`,
  `leastHarm_eq_zero_of_harmful_false`, `score_eq_power_of_zero_terms`, `standardVersions`.
* *The continuous-stock plan.* `Trial/Power/Axioms/TwoRatesContinuousOptimality.lean`:
  `planValue_use`, `planLoss_use_eq`, `planLoss_use_eq_original_rates`,
  `planLoss_use_eq_totalUseIntegral_div`, `first_variation_identity`.
  `Trial/Power/Axioms/TwoRatesContinuousOptimalityAnalytic.lean`: `IsPlan`, `value`,
  `lossIntegrand`, `loss`. `Trial/Power/Axioms/TwoRatesContinuousLeastLossFinal.lean`:
  `loss_use_le_loss`, `planLoss_use_le_planLoss`, `lossIntegrand_use_add_variation_le`,
  `integrableOn_variationWeight_value_sub`, `integral_use_sub_mul_marginal_nonneg`.
  `Trial/Power/Axioms/TwoRatesContinuousLeastLossFinalExplicit.lean`: `explicit_isPlan_use`,
  `explicit_loss_use_eq`, `explicit_loss_use_eq_original_rates`,
  `explicit_loss_use_eq_totalUseIntegral_div`, `use_mul_marginal_eq_price_mul_use`,
  `integral_use_mul_marginal_eq`. `Trial/Power/Axioms/TwoRatesContinuousTheoremC.lean`:
  `ban`, `tailRate`, `count`, `use`, `marginal`, `price`.
  `Trial/Power/Axioms/TwoRatesContinuousMarginal.lean`: `marginal_ban_eq_price`,
  `marginal_eq_before`. `Trial/Power/Axioms/TwoRatesContinuousStatics.lean`: `price_pos`,
  `ban_eq_log_div_sub_one`, `log_div_sub_one_strictAnti`, `ban_strictAnti_in_A`,
  `ban_strictAnti_in_ωr`, `ban_strictAnti_in_θ`. The assembly and audit modules are
  in `Trial/Power/Axioms` and catalogued in `MAP.md`; their declarations are in the source modules.

## References

* Kydland, F. E. and Prescott, E. C. (1977) 'Rules Rather than Discretion: The Inconsistency of
  Optimal Plans', *Journal of Political Economy*, 85(3), pp. 473–491.
  https://doi.org/10.1086/260580
* Loewenstein, G. (1987) 'Anticipation and the Valuation of Delayed Consumption', *The Economic
  Journal*, 97(387), pp. 666–684. https://doi.org/10.2307/2232929
* Marcet, A. and Marimon, R. (2019) 'Recursive Contracts', *Econometrica*, 87(5), pp. 1589–1631.
  https://doi.org/10.3982/ECTA9902

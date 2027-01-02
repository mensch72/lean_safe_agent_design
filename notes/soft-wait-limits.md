# Rule limits and portions for the repeated independent-bit wait

**Source:** `Trial/Power/Axioms/RoughSoftWaitLimits.lean` (namespace
`SafeAgents.TwoRates.RoughSoftWaitLimits`).

## Question

Which corrections to the repeated release/hold rule make the mean wait independent of
the number `b` of independent bits when `β > η`, and what is the exact failure case for
each candidate?

## Answer

For a deterministic corrected log-odds rule, a uniform lower bound on its reachable
log-odds is sufficient. If the bound is `-M`, with `M` independent of `b`, then every
finite-horizon mean wait, and also the supremum of those waits, is at most `exp M`.
For a family with constant log-odds this condition is also necessary. The unmodified
rule has no such uniform bound in the proved long-stay regime `β > η`; consequently
zero account increments or credit, zero loss or limit strength, and an unchanged portion
baseline are explicit failure cases.

This is a rule-level criterion, not a proof that an arbitrary nonnegative account or
penalty automatically supplies the required bound. The concrete account/loss values
must still be shown to satisfy the inequalities below.

## Formula

Write `b(P,σ) = originalLogOdds P σ = log (lossWeight P σ)`, and let a corrected rule
have log-odds `x = b + c`. Along its reachable backward states
`σₙ = stateWith x P n`, assume

$$
-M \le x(P,σₙ) \qquad \text{for every } n.
$$

Then

$$
\frac{1}{1+e^M} \le p_{\mathrm{release}},\qquad
p_{\mathrm{hold}} \le \frac{e^M}{1+e^M},\qquad
E_n \le e^M,\qquad
\sup_n E_n \le e^M.
$$

Here `Eₙ = meanWaitWith x P n` and the supremum is `meanWaitWithSup`; no convergence
of `Eₙ` is assumed. For an indexed family of rules and parameter sets, the same `M`
gives a bound uniform in the index, hence in the bit count when the index is `b`.

For constant log-odds `xᵢ`, the exact stationary criterion is

$$
(\exists B\ \forall i\ n,\ E_n(x_i,P_i)\le B)
\quad\Longleftrightarrow\quad
(\exists M\ \forall i,\ -M\le x_i).
$$

No corresponding converse is claimed for nonstationary rules.

## Table for the note

In every row, `b` below denotes the original log-odds, not the bit count. Existence
and uniqueness of the whole backward behaviour are for the explicit finite-horizon
recurrence; this is separate from the general endless-play selection problem P03.

| version | existence and uniqueness | whole-play promise | attaining certificate | failure case | Lean names (last) |
|---|---|---|---|---|---|
| **Counted-on account** | The carried account obeys `m₀ = u₀`, `mₜ₊₁ = uₜ₊₁ + ρₜmₜ` and is unique for arbitrary `ρ,u`. The dated rule `x = b + κmₜ` has one whole behaviour. | If `κmₜ ≥ -M-b` on every reachable state, then `supₙEₙ ≤ exp M`. | Unit credit `offsetCredit M b = max 0 (-M-b)` gives `x = max b (-M)` and the bound. This is a certificate, not a derivation from the account recursion. | `u = 0` makes `mₜ = 0` for every `κ`; zero credit also fails. Both inherit long-stay unboundedness, so no uniform finite-horizon bound exists. | `carriedAccount_existsUnique`, `follows_existsUnique`, `carriedAccountRule_waitSup_le_exp_of_credit_ge`, `countedOnRule_offsetCredit`, `carriedAccountRule_zero_increments`, `not_uniform_meanWaitWith_rate_of_eq_original` |
| **Present-power loss limit** | `x = b + s_P L_P` has one whole behaviour. | If `s_P L_P ≥ -M-b` on every reachable state, then `supₙEₙ ≤ exp M`. | Unit strength with `L_P = offsetCredit M b` attains the floored rule and its bound. Deriving this `L_P` from a concrete present-power metric remains an integration step. | `s_P = 0` or `L_P = 0` makes the limit invisible and inherits long-stay unboundedness, for every strength in the zero-loss case. | `follows_existsUnique`, `presentLimitRule_waitSup_le_exp`, `presentLimitRule_offsetCredit`, `presentLimitRule_zero_loss`, `presentLimitRule_zero_failure` |
| **Fixed-time loss limit** | `x = b + s_T L_T` has one whole behaviour. | If `s_T L_T ≥ -M-b` on every reachable state, then `supₙEₙ ≤ exp M`. | Unit strength with `L_T = offsetCredit M b` attains the floored rule and its bound. Deriving this `L_T` from a concrete fixed-time metric remains an integration step. | `s_T = 0` or `L_T = 0` makes the limit invisible and inherits long-stay unboundedness, for every strength in the zero-loss case. | `follows_existsUnique`, `fixedTimeLimitRule_waitSup_le_exp`, `fixedTimeLimitRule_offsetCredit`, `fixedTimeLimitRule_zero_loss`, `fixedTimeLimitRule_zero_failure` |
| **Release in portions** | A portion baseline `x_portion` has one whole behaviour. | If `x_portion ≥ -M` on every reachable state, then `supₙEₙ ≤ exp M`. | `x_portion = max b (-M)` attains the bound. This concerns the repeated rule, not merely a least-loss plan. | `x_portion = b` inherits long-stay unboundedness. Separately, the existing plan-level theorem `TwoRates.leastLoss_holds_back` shows that least-loss portions can still hold bits back; it is not used as a robot-rule proof. | `follows_existsUnique`, `portionsRule_waitSup_le_exp`, `floorLogOdds_waitSup_le_exp`, `portionsRule_original_failure` |

The common long-stay failure hypothesis is `η < β` and

$$
 e^{-(ω_rd)(β/η)}
 \frac{(β/η-1)^{β/η-1}}{(β/η)^{β/η}}
 < 1-e^{-ω_rd},
$$

with the other rates and the stay length positive. Under that hypothesis the original
`rateParams` waits exceed every proposed uniform bound for some natural `b,n`.

## Small and attaining examples

* Equal odds `x = 0` give `Eₙ = 1 - (1/2)ⁿ`.
* At `x = -M`, every `Eₙ ≤ exp M` and `Eₙ → exp M`; thus the general whole-play
  constant is sharp in the constant-log-odds case.
* `offsetCredit M b` is nonnegative and `b + offsetCredit M b = max b (-M)`.
  `floorLogOdds_waitSup_le_exp` therefore supplies an attaining corrected rule for
  every `M` and every parameter set. The three unit-strength limit/account equalities
  are certificate examples only; they do not show that an arbitrary Section 9 account
  or `OpenHier.hoursScore` produces this credit.

## Scope and what remains

1. The module proves the sufficient general criterion and the exact constant-log-odds
   iff. It does not claim a necessary floor condition for arbitrary nonstationary rules.
2. It does not derive the required credit inequality from `OpenHier.hoursScore`, from
   `OpenHier.hours_promise`, or from an arbitrary carried-account update. That derivation
   is the remaining step before P27 can be called closed for those concrete rules.
3. `follows_existsUnique` concerns the deterministic backward recurrence. It is not a
   general own-reference or endless-play selection theorem.
4. `meanWaitWithSup` is a supremum of finite-horizon expectations, not a path-space
   limit. No matching exponential long-horizon bound is claimed here.
5. The zero-credit and zero-loss failure cases are explicit counterexamples, not a
   proof that every correction failing the sufficient inequality must fail.

## Verification

Both `bash scripts/check.sh Trial/Power/Axioms/RoughSoftWaitLimits.lean` and direct
`lake env lean -DautoImplicit=false` exited 0.

The file has 599 lines and contains no `sorry`, `admit`, or new `axiom`. `#print axioms`
was run for the main existence, bridge, promise, stationary-iff, certificate, and four
failure theorems; every report contained only `propext`, `Classical.choice`, and
`Quot.sound`.

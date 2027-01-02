# Long-stay contraction for the repeated soft rule

Source: `Trial/Power/Axioms/RoughSoftWaitContraction.lean` (namespace
`SafeAgents.TwoRates.RoughSoftWaitContraction`).

**Question.** Does the explicit long-stay inequality for the repeated soft rule supply the uniform contraction witness assumed by the large-bit obstruction? What quantitative wait estimate follows, and can the heuristic exponential lower bound be stated at a fixed horizon?

**Answer.** Yes to the first question. Put

$$
A(g,s)=\frac{g^s(s-1)^{s-1}}{s^s},\qquad
\delta(g,s)=1-g-A(g,s),\qquad
\varphi_s(X)=\frac{X+X^s}{1+X^s}.
$$

For $g>0$ and $s>1$, strict scalar contraction is **exactly** $\delta(g,s)>0$:

$$
(\forall X>0,\ g\varphi_s(X)<X)\quad\Longleftrightarrow\quad 0<\delta(g,s).
$$

If moreover $g<1$, then

$$
\rho(g,s)=\max\left\{g,\ 1-\frac{\delta(g,s)}2\right\}
$$

satisfies $0<\rho<1$ and $g\varphi_s(X)\le\rho X$ for every $X>0$. Thus the note's inequality $A(g,s)<1-g$ needs no extra contraction hypothesis.

The minimum is attained, not merely approached. At

$$
c(g,s)=\frac{g(s-1)}s,\qquad
H(X)=1-g+X^s-gX^{s-1},
$$

we have $H(X)\ge\delta(g,s)$ for every $X>0$ and $H(c(g,s))=\delta(g,s)$. In the checked small case $g=1/2$, $s=2$,

$$
A=\frac1{16},\qquad \delta=\frac7{16},\qquad \rho=\frac{25}{32},\qquad c=\frac14.
$$

### Quantitative wait consequence

Assume $0<a<1$, $0<g<1$, $\theta,\zeta>0$, $s>1$, and $A(g,s)<1-g$. There is a tail $L$, independent of $j$ and of the bit count, such that the iterated large-bit limit satisfies

$$
\frac j2\le \operatorname{limitE}(a,g,\theta,s,L+j)
\qquad\text{for every }j.
$$

For the actual finite-bit recurrence, for every $j>0$ there is a natural $b$ such that

$$
\frac j4<\operatorname{meanWait}(\operatorname{natParams}(a,g,\theta,\zeta,s,b),L+j).
$$

Here $b$ may depend on $j$. This is a linear lower bound with the order of quantifiers “tail first, then $j$, then $b$”; it is **not** an exponential-in-$b$ theorem and does not assert the estimate for every sufficiently large $b$.

The same long-stay hypothesis also gives unboundedness: for every real $B$, there are natural $b,n$ with $B<\operatorname{meanWait}(\operatorname{natParams}(a,g,\theta,\zeta,s,b),n)$. A rate-and-stay corollary states this for $\operatorname{rateParams}(\beta,\eta,\zeta,\omega_H,\omega_r,d,b)$ when $\eta<\beta$ and

$$
\exp\!\left(-(\omega_rd)\frac\beta\eta\right)
\frac{(\beta/\eta-1)^{\beta/\eta-1}}{(\beta/\eta)^{\beta/\eta}}
<1-\exp(-\omega_rd).
$$

### Why the exponential claim needs an order of limits

For every fixed horizon $n$, the actual waits converge as $b\to\infty$ to the finite value $\operatorname{limitE}(a,g,\theta,s,n)$. Consequently, for any $c,k>0$,

$$
\neg\left(\forall^\infty b,\quad
 c\,2^{kb}\le\operatorname{meanWait}(\operatorname{natParams}(a,g,\theta,\zeta,s,b),n)\right).
$$

So no positive exponential lower bound can hold eventually in $b$ at a fixed horizon. A theorem about the heuristic scale $2^{\beta b/(\zeta(1+\beta))}$ must therefore specify a horizon growing with $b$, a long-horizon limit, or an appropriate supremum. This obstruction does **not** refute such a long-horizon theorem and does not address an upper bound.

## What remains undone

* No matching lower and upper bounds of order $2^{\beta b/(\zeta(1+\beta))}$ are proved for the real repeated rule in a long-horizon regime. In particular, the linear estimate above chooses $b$ after $j$ and cannot be repackaged as that asymptotic.
* No matching exponential upper bound, path-space convergence theorem, boundary case $s=1$, or general short-stay bistability theorem is proved.
* The counted-on account, present-power loss limit, fixed-time loss limit, and release-in-portions variants are not formalized here. Their existence, uniqueness, whole-play promise, failure cases, and final comparison table remain open; this draft does not treat least-loss plan results as theorems about the repeated robot rule.
* Floating-point recurrence runs were used only to check scope and small cases, not as proof. One small-$\zeta$ run saturated at the finite horizon cutoff, and other traces had release probabilities far below their settled value during a transient. Thus the horizon order cannot be omitted, and stationary algebra alone does not prove the real recurrence's asymptotic.

## Verification

`bash scripts/check.sh Trial/Power/Axioms/RoughSoftWaitContraction.lean` and
`lake env lean -DautoImplicit=false Trial/Power/Axioms/RoughSoftWaitContraction.lean` both exit 0;
the file contains no `sorry`, `admit` or new `axiom`.

## Draft declaration names and report use (names last)

* **Exact criterion and attainment:** `strict_contraction_iff_longStayMargin_pos`, `longStayMargin_le_expression`, `expression_critical_eq_longStayMargin`, and `strict_contraction_iff_expression_pos`.
* **Explicit witness:** `longStayCritical`, `longStayPenalty`, `longStayMargin`, `longStayRho`, `longStayMargin_pos`, `longStayRho_pos`, `longStayRho_lt_one`, `g_phi_le_longStayRho_mul`, and `exists_uniform_contraction_of_longStay`.
* **Small case:** `longStayMargin_half_two` and `longStayRho_half_two`.
* **Quantitative tails:** `exists_eventual_geometric_of_contracting_recurrence`, `exists_limitR_eventual_geometric`, `softRelease_limitR_le_geometric`, `wait_product_lower_bound`, `wait_sum_lower_bound`, `exists_linear_tail_of_geometric_release`, `exists_limitE_linear_tail_of_uniform_long`, `exists_limitE_linear_tail_of_longStayMargin_pos`, and `exists_meanWait_gt_quarter_of_longStay`.
* **Unboundedness and rates:** `exists_meanWait_gt_of_longStay` and `exists_meanWait_rate_gt_of_longStay`.
* **Fixed-horizon obstruction:** `not_eventually_le_of_tendsto_atTop_of_tendsto_nhds` and `not_eventually_exponential_lower_bound_fixed_horizon`.

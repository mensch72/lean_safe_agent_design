# Background bundle: dynamic consistency of the EMPO power-law policy

Material from a chat (Nov–Dec 2026) analysing whether the robot policy of
Heitzig and Potham (2026) is dynamically consistent, what it does with commitments,
and whether it seeks information. The analysis is published as a working note:
https://mensch72.github.io/posts/2026-11-empo-dynamic-consistency/
(source repo: github.com/mensch72/mensch72.github.io, commit b83d1d8 on `main`).

Status: AI-assisted sketch. Nothing is proved; all numbers come from the included
script on small one-human trees; not checked by a human.

## Contents

- `note/index.qmd` – the note (Quarto, one sentence per line, British spelling). Start here.
- `note/index.html` – rendered version (MathJax from CDN).
- `note/consistency_checks.py` – pure Python 3, no dependencies, ~1 s. Reproduces every number in the note.
  Run `python3 consistency_checks.py`; output is `note/consistency_checks_output.txt`.
- `note/tree1.svg`, `note/tree2.svg` – figures of the toy trees.
- `verification/verify_note.py` – cross-checks every number written in `index.qmd` against recomputation.
  Run it from inside `note/` (it imports `consistency_checks`); it should print `ALL OK`, `ADDITIONS OK`, `TREE 3 OK`.
- `scratch/` – exploratory scripts, not cleaned up, kept for provenance:
  - `check*.py` – early checks (softness, promise effect, front-loading, parameters).
  - `hazard_explore.py` – faulty later self (defunct / random / hostile); `literal=True` variant shows the
    sign-flip reading of the 2026 appendix gives counterintuitive results (see open issues).
  - `info_explore.py` – fixed vs contingent plans when information arrives later.
  - `voi_explore.py`, `voi_B.py` – first value-of-information experiments (superseded by tree 3).
  - `voi/voi2.py`, `voi/explore1-4.py` – development of tree 3 (now section 12 of the main script).

## Framework (Heitzig and Potham 2026, arXiv:2608.08240)

- Goal-attainment capability: `C_h^g(s) = 1[s in g] + 1[s not in g, not terminal] * gamma_h * E C_h^g(s')`,
  computed under the robot's actual policy and a goal-conditioned human model.
- Individual power `I_h = log2 sum_g C_h^g^zeta` (zeta > 1, typically 2).
- Present aggregate `P = -log2 sum_h 2^(-xi I_h)`.
- Long-term `L(s_t) = -log2 E (sum_u gamma_r^(u-t) 2^(-eta P(s_u)))^rho`.
- Cost notation used in the note and code: `c = 2^(-eta P)`, `D = 2^(-L)`; for rho = 1, `D(s) = c(s) + gamma_r E D(s')`.
  One human: `c = X_h^(-xi eta)` with `X_h = 2^I_h`.
- Robot rule: `pi_r(s)(a) ∝ q(s,a)^(-beta_r)`, `q = E[D(s') | s, a]`, i.e. Boltzmann in `Q_r = -log2 q` (bits).

Terminology the author insists on: EMPO power is NOT Klyubin–Polani channel-capacity "empowerment"
(call that "Klyubin-empowerment") and must not be written as mutual information. Do not phrase it as
"we optimise for X": the robot is not an optimiser; the power-law rule is one example of a policy and L is
primarily a constraint. Use "response", not "reply". Gender-neutral language.
Avoid the words "honest(ly)", "straightforward", "load-bearing", "race/racial".

## Main findings (see the note for details and numbers)

1. Consistent planning (Strotz sense): yes by construction (backward computation with the robot's own later policy).
2. Commitment sense (Kydland–Prescott): no. Three wedges:
   - softness of the rule (finite beta_r);
   - "an option is a promise": present human power depends on what the robot will do later, so the earlier
     self would like to bind the later self (raises current power at the cost of later power) – occurs with
     singleton goals, path goals, deeper trees, not an artefact of overlapping goals;
   - rho ≠ 1 (non-recursive; Kreps–Porteus recursion would violate axiom L1).
   Self-modification odds: `(q_keep/q_alt)^beta_r = 2^(beta_r ΔQ_r)`.
3. Full commitment ability: one moment rules, softness collapses, over-promising, front-loading
   (break-even depends on lead-up K; ratio gamma_h^zeta / gamma_r). Relation to Proposition 9 of the paper:
   its proof identifies the L-maximising committed policy with what the robot would do uncommitted,
   which the toy contradicts (unchecked reading).
4. Parameters: rho = 1; gamma_h^zeta < gamma_r; avoid middle gamma_r; larger eta damps front-loading;
   no magic beta_r (beta_r = 1 special: on-policy Lehmer mean = KL-charged power mean = harmonic mean).
5. Hazard of a faulty later self makes binding more valuable only if it binds the faulty self too.
   Later information makes contingent plans better than fixed ones (Kreps 1979).
6. Information seeking (tree 3, section 12 of the script): with the robot's uncertainty inside the
   world model, no VoI term is needed for the decision value, but two further effects appear:
   a pending result makes the robot unpredictable (cost via zeta > 1), and with shared uncertainty
   news moves measured power (convexity of c in the belief once uncertain goals exceed a share
   (zeta-1)/(zeta(1+xi eta)) of X_h). The decisive robot sometimes declines a free test
   (strategic ignorance). Durations decide. One-step estimate `V = log2(q0/q1)` can be zero or
   negative where the full value is positive. beta_r = 1 tests ~50 % regardless of usefulness.
   Requirement on the world model: a weighted set of >= 2 candidate worlds with predictive
   probabilities (ensemble or Bayesian posterior over theories), plus who shares the uncertainty;
   a single stochastic model is not enough.

## Code conventions (consistency_checks.py)

Trees are dicts: `state -> ('T',)` terminal | `('H', {action: child})` human | `('R', {action: child})` robot |
`('C', {label: (prob, child)})` chance. In tree 3 chance moves carry one probability per world:
`('C', {label: ((p_world1, p_world2), child)})`. Key functions: `eval_state_goals`, `eval_trajectory_goals`,
`eval_faulty`, `eval_worlds` (readings 'shared' and 'robot-only', `horizon` = how far the robot's choices
use observed outcomes), `robot_policy` (beta = inf -> argmin, ties uniform), `bits(d_keep, d_alt)`.
Defaults: zeta = 2, xi*eta = 1, gamma_h = gamma_r = 0.99.

## Open issues

- Appendix of the 2026 paper ("Hedging against the robot becoming defunct or corrupted") says to flip the
  signs of L and P (log units); read literally this makes corruption look attractive. The 2025 version
  (arXiv:2508.00159, App. I.3) flips linear quantities, which gives the intended effect; the script uses that.
- Whether the measure should charge for a pending result at all, and whether early news should count
  against power, is undecided.
- Unchecked readings: proof of Proposition 9; mapping of tree 3's two cases onto App. C of the 2025 paper.
- Path-goal recursion `X_h(s) = 1 + sum_s' q(s,s')^zeta X_h(s')` is a variant under development.

## References

Carrillo, J.D. and Mariotti, T. (2000) 'Strategic ignorance as a self-disciplining device', The Review of Economic Studies, 67(3), pp. 529–544. https://doi.org/10.1111/1467-937X.00142
Frazier, P.I. and Powell, W.B. (2010) 'Paradoxes in learning and the marginal value of information', Decision Analysis, 7(4), pp. 378–403. https://doi.org/10.1287/deca.1100.0190
Heitzig, J. and Potham, R. (2025) 'Model-based soft maximization of suitable metrics of long-term human power', arXiv:2508.00159. https://doi.org/10.48550/arXiv.2508.00159
Heitzig, J. and Potham, R. (2026) 'A fair objective for human-empowerment-preserving AI: desiderata, design, and likely behavioral consequences', arXiv:2608.08240. https://doi.org/10.48550/arXiv.2608.08240
Howard, R.A. (1966) 'Information value theory', IEEE Transactions on Systems Science and Cybernetics, 2(1), pp. 22–26. https://doi.org/10.1109/TSSC.1966.300074
Kreps, D.M. (1979) 'A representation theorem for "preference for flexibility"', Econometrica, 47(3), pp. 565–577. https://doi.org/10.2307/1910406
Kreps, D.M. and Porteus, E.L. (1978) 'Temporal resolution of uncertainty and dynamic choice theory', Econometrica, 46(1), pp. 185–200. https://doi.org/10.2307/1913656
Kydland, F.E. and Prescott, E.C. (1977) 'Rules rather than discretion: the inconsistency of optimal plans', Journal of Political Economy, 85(3), pp. 473–491. https://doi.org/10.1086/260580
Strotz, R.H. (1955) 'Myopia and inconsistency in dynamic utility maximization', The Review of Economic Studies, 23(3), pp. 165–180. https://doi.org/10.2307/2295722

# Normative parameters and other normative choices

Started on 10 December 2026 at the user's request. **Kept current:** whenever a theorem proves a
functional form that leaves a parameter, a function or another choice free, its row is added or
updated in the same commit, and the column "Left free by" names the theorem (its Lean name once it
is proved in Lean). The same holds when a result on paper does so; its status says how far it is
established.

This note lists the choices *beyond the choice of axioms*. Axioms are ultimately society's to
choose; the theory says which functional forms each choice of axioms forces, and which parameters
and functions those forms still leave free (ruling 46). Those free parameters and functions, and
the other choices a metric or a decision rule needs, are what this note records. Nothing here is
adopted: a value in the column "Range; values in use" is the paper's or a working default, marked
as such.

## 1. How to read the tables

- **Where** names the equation of the paper's candidate (the introduction,
  `model-design-summary.md`, Section 2, numbers them (1) to (5)) or the section of the
  specification `model-design.md`.
- **Left free by** names the result whose form leaves the parameter free, and its status, in the
  words of Section 1.5 of the introduction: *proved in Lean* (with the declaration), *proved on
  paper*, *derived once*, *checked by computation*; or *claimed by the paper* (with the paper's
  proposition, numbered as in the paper: 1 C, 2 I, 3 Klyubin's empowerment, 4 P, 5 T, 6 L), or
  *none* where no result leaves it free and it is a choice of the candidate.
- **Similar elsewhere** gives parameters of other theories, welfare economics first, that play a
  similar role. It is an analogy of role unless the cell says "exactly", in which case the change
  of variables is given; each was derived once by hand and checked numerically (floating point,
  1000 random cases each). References are listed at the end.
- No functional form of the power metrics is proved in Lean yet: the axiomatics enters Lean with
  part (e) of task 2.1 (statements) and Stage 3 (proofs). The paper's derivations of the forms of
  Propositions 2, 4, 5 and 6 are under review (`questions.md`, E2; ruling 44), so "claimed by the
  paper" is not "proved".

## 2. Parameters of the paper's candidate, equations (1) to (5)

| # | Symbol | Where | What it expresses | Range; values in use | Left free by (status) | Similar elsewhere |
|---|---|---|---|---|---|---|
| N1 | γ_h | (1), capability | How much a goal reached one round later counts: the human's impatience in reaching goals. A hazard that ends the world at rate λ adds λ to the rate (specification Section 2.9). | (0, 1) in the paper; (C3) excludes 1 | None: the paper sets the transforms of Proposition 1 to f^G = id, F^G = γ_h · id as a "pragmatic" choice (N2). Axioms that would select this choice are sought (`power-axiomatics.md`). Goal-free axioms tell γ_h = 1 from γ_h < 1: for the paper's form with singleton end-state goals, product additivity over several rounds and end-state sufficiency hold iff γ_h = 1, strict impatience under an idle round iff γ_h < 1 (private catalogue part IT, IT-13, IT-15, IT-29; proved on paper, checked independently). | The discount factor of discounted utility (Samuelson 1937); stationarity and impatience (Koopmans 1960); for the hazard reading, survival-weighted discounting under an uncertain lifetime (Yaari 1965). |
| N2 | f^G, F^G | (1) | How the probability of reaching a goal, and the time it takes, enter the capability. | The paper: f^G = id, F^G = γ_h · id | Claimed by the paper: Proposition 1 gives a form with the two transforms free; the choice is not derived. | f^G = id makes the capability an expected (discounted) indicator of success, linear in probabilities as in expected utility (von Neumann and Morgenstern 1944). |
| N3 | ζ | (2), individual power | Preference for reliable over unreliable goal attainment: with the same total, concentrated capabilities count more for ζ > 1. | ζ > 1; the paper argues for ζ = 2 | Claimed by the paper: Proposition 2, f(x) = αx^ζ from (I1)–(I6); under review (E2; ruling 44). Weaker forms (Section 3a, same status): under R1 the delay forms of (I6), or the form of (I7) for plays of one length, give f a power, and ζ stays the only free parameter at the level I; the static form of (I7) alone leaves the function φ (N17); under R2 see N18 and N19. Goal-free (private catalogue part IT, Theorem S; proved on paper, checked independently and corrected): on one round, a metric that is a non-decreasing function of a sum over outcomes of a non-decreasing function of each outcome's best probability, additive over independent products, and that tells a free binary choice from no choice, is c ld Σ_y m_y^ζ with c > 0 and ζ ∈ [0, ∞] (without the last condition there is one degenerate solution more); adding data processing, invariance under independent splits, or "no influence gives zero power" fixes ζ = 1 (maximal leakage), adding the strict reliability preference of (I5) leaves ζ ∈ (1, ∞). With menus (part FC, FC-9, failure-mixing homotheticity, with (A-I); checked independently): φ = x^ζ, ζ free; under (G1) the axiom holds on the menus that do not reach the failure state, and whether these force x^ζ is open. | The power sum Σ p^q of Hill numbers (Hill 1973) and of Rényi entropy of order q (Rényi 1961), where the weights sum to 1; capabilities need not. Where every capability is 0 or 1, 2^(I_h) is the number of goals reached for sure, whatever ζ: the cardinality ranking of opportunity sets (Pattanaik and Xu 1990). |
| N4 | ξ | (3), aggregate power | Aversion to inequality of power between humans: the least powerful count most. | ξ > 0 | Claimed by the paper: Proposition 4, f^P(x) = −α2^(−ξx) from (P0)–(P5) with (P6) or (P7); under review (E2; ruling 44). | Exactly an equally distributed equivalent: with n humans and W_h = 2^(I_h), P = ξ · log₂ E_A − log₂ n, where E_A is Atkinson's (1970) equally distributed equivalent of the W_h with inequality aversion ε = 1 + ξ; equivalently, of the I_h, the Kolm–Pollak form (Kolm 1976; Pollak 1971) with κ = ξ ln 2. The term −log₂ n: P is a total, not a mean, so adding a human lowers P (row C5). In form a priority view (Parfit 1997). |
| N5 | η | (4), the term 2^(−ηP) of each state | Aversion to inequality of aggregate power over time. | η > 0 (a sign the paper chooses) | Claimed by the paper: Proposition 5 (three forms; the paper takes the third). Weaker forms (Section 3a, same status): the form of (T8) with a static component leaves the second or the third form, η of either sign; (T4), as the paper's appendix reads it, selects the third, η > 0; the forms of (T8) for constant plays of the same length and for full additivity force the first form (no aversion to inequality over time), which (T4) excludes. Several humans (private review of the proposals on three gaps of the review on weaker forms, 11 December 2026; proved on paper and checked by computation; checked independently on 12 December 2026): read with one outer and one inner function for every number of humans, as the paper's appendix states, the cardinal form of (T7) with a static component for every number of humans, together with the form of (T8) with a static component or with the normalisation "a play of one state with P = 0 has T = 0", leaves the second or the third form without additive constant for every number of humans; η and its sign as for one human. Read for each number of humans separately, the constant for two or more humans is left free. | Exactly: T = η · P* − log₂ Σ_u γ_r^u, where P* is the constant power with the same discounted sum of 2^(−ηP), a discounted Kolm–Pollak equivalent with κ = η ln 2; in W = 2^P a constant relative aversion 1 + η, the role of the elasticity of marginal utility in the Ramsey rule, also written η (Ramsey 1928; Stern 2007). Its pairing with ρ resembles intertemporal substitution against risk aversion (Epstein and Zin 1989), by analogy only (specification Section 6.7). |
| N6 | γ_r | (4) | The robot's discounting of later states' powerlessness: social time preference. | (0, 1) | Claimed by the paper: a parameter of the forms of Proposition 5. The weaker forms of (T7) and (T8), for one human and for several, leave γ_r free (private reviews of 10 and 11 December 2026; proved on paper). | The pure rate of social time preference (Ramsey 1928, who rejected discounting later generations' welfare on ethical grounds; Koopmans 1960; Stern 2007). |
| N7 | ρ | (4), outside the expectation | Aversion to uncertainty across trajectories. | ρ > 0; ρ = 1 is the user's default, and the candidates meant to satisfy truncation have ρ = 1 (ruling 41) | Claimed by the paper: Proposition 6 (three forms). Proved on paper and checked by computation, not in Lean: in the paper's ranges the paper's L satisfies the truncation axiom exactly when ρ = 1 (specification Section 8.7). Weaker forms (private review of 11 December 2026; proved on paper and checked by computation; checked independently on 12 December 2026): with the first claim of Proposition 6 and the form of (L5) with a static component (or the ordinal form of (L4) with a static shift, then with the outer transform free), one comparison separates the three forms: a fair lottery between two plays with T-values a < b against the sure play with T = (a + b)/2. A lower L for the lottery holds exactly for the paper's form (every ρ > 0), equality for the linear form, a higher L for the convex form (ρ < 0); the comparison separates the forms when made on the T-values of the plays themselves, which share their first state, and not when made on the plays that follow that state. "A branch of fixed probability whose T tends to +∞ leaves L bounded" holds for the paper's form and for neither of the others. Each leaves ρ free within its sign. With the first claim of Proposition 6 alone, the comparison forces a strictly concave (affine, strictly convex) inner function on a ray of T-values and holds for every inner function that is so on the whole range of T, and the boundedness holds exactly when the inner function or the outer transform is bounded above. | Exactly: L/ρ is the certainty equivalent of T under exponential utility with absolute risk aversion ρ ln 2 (Pratt 1964; Arrow 1965); ρ = 1 is risk neutrality on the scale 2^(−T). Separating risk attitude from time attitude: Kreps and Porteus (1978); Epstein and Zin (1989). |
| N8 | β_r | (5), the robot's policy | How decidedly the robot prefers actions after which long-term power is higher; β_r = ∞ is maximisation. | β_r > 0; the paper also uses β_r = ∞ | None: the policy is not derived from axioms (plan Section 3.3). | Exactly a logit rule: with a = −log₂ E 2^(−L(x′)) for the action, π_r ∝ e^(β_r ln 2 · a), precision β_r ln 2: logit choice (Luce 1959), quantal response (McKelvey and Palfrey 1995). Alternatives to maximising: satisficing (Simon 1955), aspiration-based rules (Dima et al. 2025). |
| N9 | tie rule | (5) at β_r = ∞ | Which of several best actions is taken. | Working default: uniform on the best actions (question D10) | None. | Tie-breaking in social choice; for β_r → ∞ the logit rule tends to the uniform rule on the maximisers. |

## 3. Parameters of the other candidates in the framework

| # | Symbol | Where | What it expresses | Range; values in use | Left free by (status) | Similar elsewhere |
|---|---|---|---|---|---|---|
| N10 | η₁ | Y_h, a human's own discounted powerlessness in the orders through lives (specification Section 6.7) | One human's aversion to inequality of their own power over time. | Open | None (ruling 36 types the orders; no form is derived). | As N5 for one person: a person's intertemporal substitution (Epstein and Zin 1989). |
| N11 | ρ₁ | ILP_h = −log₂ E Y_h^(ρ₁), order (t u h) | One human's aversion to uncertainty across trajectories, judged for each person before aggregating (ex ante). | Open; truncation with one value per human needs ρ₁ = 1; with chance, the direction of a trade between equal lives (AG-24) needs ρ₁ ≥ 1 besides ρ₁ξ₂ > 1 (private catalogue of candidate axioms, part AG; checked independently) | None. | Each person's expected utility first, as in Harsanyi (1955); the critique of Diamond (1967). |
| N12 | ξ₂ | L′ across the humans' lifetime quantities, order (t u h); in (t h u) on each human's lifetime sum | Aversion to inequality of lifetime powerlessness across persons: ξ₂ > 1 separates a trade within one life from a trade between cohorts (checked by computation, specification Section 6.7). | Open; the direction of the trade fixes only a sign, ρ₁ξ₂ > 1 in (t u h) and ξ₂ > 1 in (t h u), and truncation with one value per human (ρ₁ = 1) leaves ξ₂ free (part AG, checked independently) | None. | Equality or priority between complete lives (McKerlie 1989; Kappel 1997; Adler 2012). |
| N13 | ρ₂ | L″ = −log₂ E (Σ_h Y_h^(ξ₂))^(ρ₂), order (t h u) | Aversion to uncertainty after aggregating across persons (ex post). | Open | None. | Ex ante against ex post (Hammond 1981; Fleurbaey 2010). |
| N14 | the rate in Y_h | Y_h (Section 6.7) | Whose discounting counts in a human's own trajectory quantity: the robot's γ_r or the human's γ_h. | Open: a choice of the candidate | None. | Aggregating people with different discount rates (Jackson and Yariv 2015). |
| N15 | rate rule | Every metric (ruling 27; ruling 20 (ii)) | Discount rates may depend on the human and the state; one rate rule for all models of one modeller. | Per candidate | None. | As N14. |
| N16 | I° | The term of a human who is not alive in the sum (3), rule FIX(I°) (private catalogue part AG, Section 4.2) | The power at which someone not alive is counted. | Open; "no gain from a death" (bystander form) holds under (A) and (C) with FIX(I°) exactly when I° ≤ 0; "no sadistic conclusion" with a neutral level I⁰ (N21) holds under (A) with FIX(I°) exactly when I° = I⁰ (part AG, checked independently) | None. | Exactly a critical level: (A) with FIX(I°) adds the living from the level I° (critical-level utilitarianism, Blackorby, Bossert and Donaldson 1995, 2005). |
| N21 | I⁰ | The axiom "no sadistic conclusion" (Arrhenius 2000), stated with a neutral level (private catalogue part AG, AG-13, as restated after its independent check) | The power of a life that counts as neither good nor bad: additions below it may not be better than additions above it. | Open | The axiom itself: it is a parameter of the axiom, not of a metric; (A) with FIX(I°) satisfies it exactly when I° = I⁰ (checked independently). | The neutral level of population ethics (Broome 2004), which differs from a critical level (Blackorby, Bossert and Donaldson 2005); for Arrhenius the two are independent. |
| N22 | α | The goal-free capacities C_α of the human's strategy channel, the Sibson capacities of order α (private catalogue part IT, Section 4) | How an observed chance move that decides which game is played enters power: power before the move is a certainty equivalent of the powers of the games, averse to the spread for α < 1, neutral for α = 1 (Shannon), seeking for α > 1. | α ∈ [0, ∞]. Klyubin's empowerment is α = 1; the paper's I with singleton end-state goals, ζ = γ_h = 1 and rational aim is α = ∞ (maximal leakage); none in use. Among metrics that read the menu of plans only, the five goal-free axioms of `notes/goal-free.md` leave α = ∞ (`goalFree_menuOnly_iff`). | The chance law of the Sibson capacities (part IT, IT-24; proved on paper, checked independently): over an observed chance move with probabilities p_x, 2^(βC_α) = Σ_x p_x 2^(βC_α(m_x)), β = (α − 1)/α. So the order is fixed by which chance law is asked; that this law with product additivity, the sum-channel law and data processing characterises C_α is a conjecture (part IT, Section 3). Convexity in the kernel holds iff α ≤ 1 (IT-23). | Exactly the certainty equivalent under exponential utility (Pratt 1964; Arrow 1965) of the powers C_α(m_x), in bits, with absolute risk aversion (1 − α) ln 2 / α: risk neutral at α = 1, the minimum at α = 0. The order of Rényi entropy and divergence (Rényi 1961; Sibson 1969). |
| N23 | p̃ | The expected free energy of an AI player's own policy, risk term (task 2.7; `notes/active-inference.md`, Section 6.3) | Which readings of its own moves the AI player prefers, where the EFE drives its rule. For a human it is descriptive (K4). | Positive weights on the readings, the same at every move, not normalised; zero weights are question C39 | None: a choice of the candidate (planned trial statements of task 2.7). | The preference prior of active inference (Da Costa et al. 2020; Friston et al. 2021). |
| N24 | ex, with the precision | The soft rule `efeSoftmax` on the EFE (task 2.7; ruling 88) | How decidedly the AI player prefers actions of lower EFE; with the soft rule the base of the logarithm and the precision are one parameter. | Positive; `Real.exp` over ℝ, 2^(−t) in the example | None. | As N8. |

## 3a. Parameters and functions left free by weaker forms of the paper's axioms (ruling 44)

The paper's axioms (I7), (P8), (T8), (L5) (composition) and (I6), (P5) (delay) fail as printed
(`questions.md`, E2). A private review of 10 December 2026 states weaker forms of each, as axioms
of their own (none is required, ruling 46), and derives what each forces together with the first
claim of the paper's proposition at its level. Where a form leaves something free, it is listed
here. Status of every row: *proved on paper* in that review, its proofs re-derived by an
independent check, its numbers *checked by computation*; none is in Lean. Two readings of "across
all games" matter: R1, one function per level for all games while γ_h varies between them (the
paper's reading); R2, one γ_h for all games.

| # | Symbol | Where | What it expresses | Range; values in use | Left free by (status) | Similar elsewhere |
|---|---|---|---|---|---|---|
| N17 | φ | (2): I_h = λ log₂ Σ_g φ(C^g) | How one goal's capability counts in a human's power. | Continuous, strictly increasing, φ(0) = 0, φ(1) = 1; strictly convex with (I5). The paper: φ(x) = x^ζ (N3) | The form of (I7) with a static component (one in which nothing moves), with the first claim of Proposition 2: it fixes the outer transform for every φ and leaves φ free. In the paper's discrete models none of the composition forms examined (static component, replication, one length, ordinal, undiscounted) fixes φ on a domain of (G1) models with γ_h < 1 (ruling 47 removed the sequential and the serial forms; other weakenings of (I7) there are not examined); the delay forms of (I6) do. In the user's world model (continuous time, events of duration 0) the form of (I7) for the independent parallel evolution with a component decided at once fixes φ(x) = x^ζ (private review of weaker forms, Section 2.10; by hand, checked by computation and independently, with the check's corrections applied). Fixed (private review of 11 December 2026; proved on paper and checked by computation; checked independently on 12 December 2026): under R2, invariance under a common risk (a chance move to the next state with probability p and to a dead end otherwise, the new state and the dead end in new goals), with the first claim of Proposition 2, gives φ(x) = x^ζ on all capabilities, without sure delays; in the user's world model a delay by a wait of any real duration, with either placement, gives φ(x) = x^ζ on [0, 1] without events of duration 0, beside the form of (I7) with a component decided at once. | The transform g of generalised utilitarianism, Σ_i g(u_i) (Blackorby, Bossert and Donaldson 2005), here summed over goals, not persons; x^ζ is its member with constant elasticity, as in Atkinson (1970). |
| N18 | κ | (2): 2^(I_h/λ) = m + κ Σ_(g ∌ s) C^g^ζ, with m the number of goals that contain the current state s | How goals still to be reached weigh against goals reached now, beyond discounting. | κ > 0; κ = 1 under R1 (the paper's). Under R2 free; the delay form with the same goals bounds it, κ < κ_max (κ_max = 4/3 at γ_h = 1/2, ζ = 2) | Under R2: the form of (I7) for plays of one length, corrected by the delay, leaves f(1) and an additive constant free; with the static form of (I7) the constant is fixed and κ = α/f(1) remains. Likewise the delay form of (I6) with the same goals, under random delays. Not left free (private review of 11 December 2026; proved on paper and checked by computation; checked independently on 12 December 2026) by invariance under a common risk under R2: a chance move to the next state with probability p and to a dead end otherwise, the new state and the dead end in new goals, keeps the order of I; with the first claim of Proposition 2 this gives f = αx^ζ on all capabilities without sure delays, so κ = 1. With the new state in the goals of the next state instead, the next states lying in equally many goals, κ stays free. In the user's world model a delay by a wait of any real duration, with either placement, gives f = αx^ζ on [0, 1], and κ does not arise. | The present-bias factor β of quasi-hyperbolic discounting, which weighs every later period against the present by one extra factor (Phelps and Pollak 1968; Laibson 1997); the certainty effect (Allais 1953; Kahneman and Tversky 1979). Analogies of role. |
| N19 | Θ | (2) and (3): f(x) = x^ζ · Θ(log_(γ_h) x) at the level I; f^P(x) = −2^(−ξx) · Θ(x) at the level P | A factor that repeats in every band between successive powers of γ_h (level I) or with period 1 (level P). | Θ > 0, periodic with period 1, such that f stays increasing; Θ constant gives the paper's forms. Strict convexity (I5) forces ζ > 1 here too but leaves a neighbourhood of the constant Θ; likewise strict concavity of f^P (needed by (P6)) leaves one, and (P7) holds for every member (derived once, after the check; not checked independently) | Under R2 with sure delays only: the delay forms of (I6) (new goals) and of (P5) (printed form on models with weakened coverage). Random delays, or R1, make Θ constant. At the level I, Θ is constant also under invariance under a common risk (chance moves on with probability p or to a dead end) under R2, without sure delays; under the sure delay together with that invariance for one p with log_(γ_h)(γ_h p) irrational (for rational values a family with the common period remains); and in the user's world model under a delay by a wait of any real duration (private review of 11 December 2026; proved on paper and checked by computation; checked independently on 12 December 2026). | No normative counterpart known: the familiar non-constant solutions of a functional equation restricted to a discrete set of shifts (Aczél 1966). |
| N20 | F^P, F^T, F^L | The outer transforms at the levels P, T and L | How the aggregate is scaled where it feeds the next level (P enters T, T enters L, L enters the policy (5) with β_r). | Strictly increasing; the paper's forms are affine in log₂ | The ordinal forms: of (P5) (a static shift, or the printed form on models with weakened coverage), of (T7) (a static shift) and of (L4) (a static shift) fix the inner function and leave the outer transform free; the form of (T8) for plays of one state fixes F^T only on a discrete set. The cardinal forms fix it up to a constant (K2). Fixed without constant (private review of 11 December 2026; proved on paper; checked independently on 12 December 2026): F^T and F^L by the normalisations "T of a play of one state is proportional to its P" and "L where the play is sure is proportional to its T", read with one outer and one inner function for every number of humans: the outer transform is ν times the inverse of the inner function: at level L for every inner function; at level T for every inner function that is unbounded above or bounded above by 0, and unbounded below or bounded below by 0 (no other inner function admits an outer transform); at level T this needs several humans, and for one human it fixes F^T on a discrete set only. Read so, the cardinal forms of (T7) and (L4) with a static shift for every number of humans, with the one-human forms of (T8) and (L5) or with "T = 0 for a play of one state with P = 0" and "L = 0 where the play is sure with T = 0", fix F^T and F^L without constant for every number of humans. | Ordinal against cardinal welfare: an increasing transform of a welfare function keeps its ordering but changes how it trades off in a further aggregation, across time or risk (Kreps and Porteus 1978; Epstein and Zin 1989). |

Scales and additive constants that these forms leave free are conventions (K1, K2).

## 4. Normative choices that are not numbers

| # | Choice | Where | What it settles | State | Similar elsewhere |
|---|---|---|---|---|---|
| C1 | The goal sets 𝒢_h | (1), (2); specification Section 5 | Which goals a human could have, and so what counts as power; coverage (G1) is a named property. | Per modeller (rulings 9 and 25); one definition for all kinds of goal (rulings 8 and 21). Results that depend on it (private catalogue): attainment goals and their complements (prevention) rank situations differently for ζ > 1 (part FC, FC-22, computed, checked independently; the same split as Coleman's (1971) power to initiate and to prevent); at ζ = 1 a goal set closed under complements makes the paper's power difference-making (FC-40, proved, checked independently); goal-free axioms separate the singletons of the end states from all reach goals (part IT, Section 1). | The capability set as the space of what a person could achieve (Sen 1985); opportunity sets (Pattanaik and Xu 1990). |
| C2 | The kind of goal | Specification Section 5 | State-set goals, sequence (waypoint) goals, trajectory goals. | Both reach-type and sequence goals from the start (decision 1; ruling 21). Goal-free axioms separate goals on end states from goals on plays: the value of observing chance, a longer horizon and invariance under bisimulation go opposite ways for the two (private catalogue part IT, IT-10, IT-13, IT-28, IT-30, IT-33; checked independently; for IT-28 the metric on end states sees the value of observing chance when γ_h = 1 or every end state is reached at one depth). | — |
| C3 | Volumes of goals; the weight on states | (2) with Definition 8.3 of the introduction; rulings 3 and 12 | How much a goal stands for, so that splitting or merging goals changes nothing it should not. | Volumes given with the goal set (Answer 1); the weight on states is a finite measure of the world model (ruling 12, Answer 2) | Valuing a set of options by its diversity (Weitzman 1992; Nehring and Puppe 2002). |
| C4 | Who counts | An argument of every metric that aggregates over humans (ruling 12) | Whose power enters (3); whether animals can count (plan Section 4.1). | Per evaluation and per state | The extent of the population whose well-being counts (Blackorby, Bossert and Donaldson 2005). |
| C5 | Who is counted when people are born or die | (3) and (4); rulings 28, 42 and 46; specification Section 6.6 | The candidates (A) everyone ever, (B) alive where the sum is taken, (C) alive at the state of evaluation; and the term of someone not alive (rules PASS, FIX, OUT, AVG, LAST). Goals do not end at death, so a dead human's capabilities follow from (1) (ruling 46). | Open; the verdicts on four axioms are in specification Section 6.6 | Total, critical-level and average principles of population ethics (Blackorby, Bossert and Donaldson 2005); person-affecting views (Narveson 1973) for (C). |
| C6 | The order of aggregation | (h t u), (t h u), (t u h); specification Section 6.7 (ruling 36) | Whether each human's power is aggregated over time and trajectories before aggregating across humans. | Open | Complete lives against simultaneous segments (McKerlie 1989; Temkin 1993; Kappel 1997; Adler 2012); ex ante against ex post (Harsanyi 1955; Diamond 1967; Hammond 1981; Fleurbaey 2010). |
| C7 | The rule for ambiguity | Specification Section 7.4 (ruling 24) | How a metric or a policy treats the moves of the ambiguity agent (worst case, best case, a mixture, a given resolution). | None fixed; each metric states its own | Maxmin expected utility (Gilboa and Schmeidler 1989); α-maxmin (Ghirardato, Maccheroni and Marinacci 2004). |
| C8 | The decision rule of each robot | (5); specification Sections 6.6 and 7.5 (rulings 10 and 35) | How a robot acts on the metrics: rule (5), an aspiration-based rule, or another. | Per robot | Satisficing (Simon 1955); aspiration-based rules (Dima et al. 2025); N8. |
| C9 | Weights on humans and on actions | Plan, step G6 of the path of generalisation (`power-axiomatics.md`, Section 3) | Whether, and how, some humans or actions count more. | Not yet; candidates from the user's private draft | Weighted utilitarianism (Harsanyi 1955); generalised social marginal welfare weights (Saez and Stantcheva 2016). |
| C10 | Combining the strands | Power, steerability, responsibility, assistance games | How metrics of different strands enter one decision. | Not yet | — |
| C11 | Which behaviour the capability reads | (1); ruling 22; specification Section 4 | For the human itself: the believed behaviour given the goal (the paper; ruling 22) or the best behaviour (rational aim), over which Klyubin's empowerment, the capacities and Turner et al.'s POWER maximise. For the others: their believed behaviour (the expected reading), the worst case (what h can guarantee, the α-reading) or a best response to their known choice (the β-reading). | The paper: the believed behaviour of all (ruling 22). The other readings are candidates with axioms of their own: power depends only on the kernel, more rational is not less powerful (private catalogue part IT, IT-34 to IT-36); power does not depend on the others' believed behaviour, others losing options does not lower power (part FC, FC-27, FC-28; C_α ≤ C_β ≤ C under rational aim with mixed strategies, proved there and checked independently; with pure strategies C_β ≤ C fails). | Rights as game forms (Gaertner, Pattanaik and Suzumura 1992); α- and β-effectivity (Moulin and Peleg 1982); capability against achieved functioning (Sen 1985). For one goal, each of these readings is now characterised by axioms of its own (`notes/weighted-metric.md`, Section 7.3). |
| C12 | The updating rule of an agent's mind | `SafeAgents/Mind/Belief.lean` (`UpdateRule`); ruling 54; tasks 2.5 and 2.7 | How an AI player's memory changes with what it sees: Bayes, no update, prediction only, a reset, a partial update, or another candidate. For a human it is descriptive (K4). | Per agent; the results say which candidate axioms on rules each result needs (`notes/updating-axioms.md`) | Non-Bayesian updating, axiomatically (Epstein 2006). |
| C13 | An AI player's self-model | Its part of the state policy σ passed to its updating rule (task 2.7; `notes/active-inference.md`, Sections 6.1 and 8) | What the AI player believes about its own later actions, read by the rules that read it; with `bayes`, a self-model that excludes an action makes the belief after it the zero measure. Alternatively the own action is an input of the update (`UpdateRule.ownInput`). | Per agent; default (a) of question C19 | Sophisticated against naive planning (Strotz 1955; O'Donoghue and Rabin 1999). |

## 5. Conventions that are not normative, and parameters that are not normative

| # | Item | Why it is not normative here |
|---|---|---|
| K1 | The scale constants λ of Propositions 2, 4, 5 and 6, set to 1 to measure in bits; the base 2 of the logarithm | They change units, not orderings. |
| K2 | Additive constants in a form ("the form plus a constant") | They change no ordering within one metric. |
| K3 | The proposed factors 1/ζ, 1/ξ and 1/(ηρ) in front of I_h, P and L (question B1; `normalisation.md`) | A change of scale; it matters only where quantities of several levels are compared or combined, or where a scale enters a decision rule, as L does in (5) together with β_r. |
| K4 | The believed behaviour of the humans, given a goal or without one (rulings 4, 22 and 26), and any rationality parameter of a behaviour model | Descriptive: what the modeller believes the humans do, not what is valued. |
| K5 | The world model: states, moves, laws, durations | Descriptive (rulings 1, 2, 7 and 34). |
| K6 | The tick length Δ of a model sampled at ticks k·Δ (the synchronous product read as the sampled parallel evolution, ruling 47 (d)) | A parameter of the sampled model, not of the metrics. With the factor e^(−ωΔ) per tick, the capability of a persistent goal tends to the continuous one as Δ → 0 and grows when Δ is divided by an integer (another refinement can lower it); a sum over ticks with the weight Δ tends to the time integral, and with the weight 1 it differs from that by exactly log₂ Δ (L by ρ log₂ Δ); goals read at ticks are dated late by less than Δ (persistent goals) or missed (goals held between ticks), and a goal held on a short interval is seen or missed depending on Δ, not monotonically (private review of weaker forms, Section 2.10; checked independently). |

## 6. Changes and pending entries

- 10 December 2026: started, from the paper's equations, the plan (Section 3.3), the
  specification and the rulings up to 46. No row yet names a theorem proved in Lean.
- 10 December 2026: Section 3a (rows N17 to N20) and the cells of N3 and N5, from the private
  review on weaker forms of the paper's composition and delay axioms (ruling 44), after its
  independent check.
- 11 December 2026: row N17 notes that (I7) for the serial product fixes φ and κ (notes of the
  replaced session, private; re-derived by the main session). No new free parameter. Withdrawn
  the same day: ruling 47 rejects the serial product.
- 11 December 2026: after the independent check of the private catalogue part AG, the cells of
  N11, N12 and N16 are marked as checked and say what the trade axioms fix (a sign only); row
  N21 (the neutral level I⁰ of the restated "no sadistic conclusion") is new.
- 11 December 2026: from the private catalogue parts IT (goal-free axioms) and FC (freedom of
  choice): row N22 (the order α of the Sibson capacities; exactly an exponential certainty
  equivalent, checked numerically, 1000 random cases) and row C11 (which behaviour the
  capability reads) are new; the cells of N1 (γ_h = 1 against γ_h < 1), N3 (Theorem S, FC-9),
  C1 (attainment against prevention goals) and C2 (end states against plays) are extended. After the
  independent checks of parts IT and FC the same day, these cells are marked as checked; the cell of
  N3 states the corrected hypothesis of Theorem S, that of C11 the restriction to mixed strategies,
  that of C2 the condition of IT-28.
- 11 December 2026 (ruling 47): row N17 no longer cites the serial product; it says that in the
  paper's discrete models none of the composition forms examined fixes φ on (G1) models with
  γ_h < 1, and that the form for the independent parallel evolution with a component decided at once
  fixes φ = x^ζ in the user's world model. Row K6 (the tick length of a sampled model) is new. After
  the independent check of these results the same day, the cell of N17 names the forms examined, and
  the results are marked checked.
- 12 December 2026: the cells of N5, N6, N7, N17, N18, N19 and N20 extended from a private review
  (11 December 2026) of the user's proposals on three gaps of the review on weaker forms (proved on
  paper and checked by computation; checked independently on 12 December 2026). No new free
  parameter: κ (N18) and Θ (N19) do not arise under invariance under a common risk (R2) or under a
  delay by a wait of any real duration (the user's world model); the risk attitude of the level L is
  separated by one comparison of a fair lottery against its sure midpoint, ρ staying free within its
  sign.
- 19 December 2026 (specification of task 2.7, ported to any updating rule): rows N23 (the
  preference distribution p̃ of the expected free energy), N24 (the exponential and precision of its
  soft rule), C12 (the updating rule of an agent's mind, ruling 54) and C13 (an AI player's self-
  model) are new. None is proved in Lean yet; the trial file of task 2.7 is to state which results
  need which rule.

## References

- Aczél, J. (1966) *Lectures on Functional Equations and Their Applications*. New York: Academic
  Press.
- Adler, M.D. (2012) *Well-Being and Fair Distribution: Beyond Cost-Benefit Analysis*. Oxford
  University Press.
- Allais, M. (1953) 'Le comportement de l'homme rationnel devant le risque: critique des postulats
  et axiomes de l'école américaine', *Econometrica*, 21(4), pp. 503–546.
- Arrhenius, G. (2000) 'An impossibility theorem for welfarist axiologies', *Economics and
  Philosophy*, 16(2), pp. 247–266.
- Arrow, K.J. (1965) *Aspects of the Theory of Risk-Bearing*. Helsinki: Yrjö Jahnssonin Säätiö.
- Atkinson, A.B. (1970) 'On the measurement of inequality', *Journal of Economic Theory*, 2(3),
  pp. 244–263.
- Blackorby, C., Bossert, W. and Donaldson, D. (1995) 'Intertemporal population ethics:
  critical-level utilitarian principles', *Econometrica*, 63(6), pp. 1303–1320.
- Blackorby, C., Bossert, W. and Donaldson, D. (2005) *Population Issues in Social Choice Theory,
  Welfare Economics, and Ethics*. Econometric Society Monographs 39. Cambridge University Press.
- Broome, J. (2004) *Weighing Lives*. Oxford: Oxford University Press.
- Coleman, J.S. (1971) 'Control of collectivities and the power of a collectivity to act', in
  Liebermann, B. (ed.) *Social Choice*. New York: Gordon and Breach, pp. 192–225.
- Da Costa, L., Parr, T., Sajid, N., Veselic, S., Neacsu, V. and Friston, K. (2020) 'Active
  inference on discrete state-spaces: a synthesis', *Journal of Mathematical Psychology*, 99,
  102447.
- Diamond, P.A. (1967) 'Cardinal welfare, individualistic ethics, and interpersonal comparison of
  utility: comment', *Journal of Political Economy*, 75(5), pp. 765–766.
- Dima, S., Fischer, S., Heitzig, J. and Oliver, J. (2025) 'Non-maximizing policies that fulfill
  multi-criterion aspirations in expectation', in Freeman, R. and Mattei, N. (eds) *Algorithmic
  Decision Theory. ADT 2024*. Lecture Notes in Computer Science, 15248. Cham: Springer.
- Epstein, L.G. (2006) 'An axiomatic model of non-Bayesian updating', *Review of Economic
  Studies*, 73(2), pp. 413–436.
- Epstein, L.G. and Zin, S.E. (1989) 'Substitution, risk aversion, and the temporal behavior of
  consumption and asset returns: a theoretical framework', *Econometrica*, 57(4), pp. 937–969.
- Fleurbaey, M. (2010) 'Assessing risky social situations', *Journal of Political Economy*,
  118(4), pp. 649–680.
- Friston, K., Da Costa, L., Hafner, D., Hesp, C. and Parr, T. (2021) 'Sophisticated inference',
  *Neural Computation*, 33(3), pp. 713–763.
- Gaertner, W., Pattanaik, P.K. and Suzumura, K. (1992) 'Individual rights revisited',
  *Economica*, 59(234), pp. 161–177.
- Ghirardato, P., Maccheroni, F. and Marinacci, M. (2004) 'Differentiating ambiguity and
  ambiguity attitude', *Journal of Economic Theory*, 118(2), pp. 133–173.
- Gilboa, I. and Schmeidler, D. (1989) 'Maxmin expected utility with non-unique prior', *Journal
  of Mathematical Economics*, 18(2), pp. 141–153.
- Hammond, P.J. (1981) 'Ex-ante and ex-post welfare optimality under uncertainty', *Economica*,
  48(191), pp. 235–250.
- Harsanyi, J.C. (1955) 'Cardinal welfare, individualistic ethics, and interpersonal comparisons
  of utility', *Journal of Political Economy*, 63(4), pp. 309–321.
- Hill, M.O. (1973) 'Diversity and evenness: a unifying notation and its consequences', *Ecology*,
  54(2), pp. 427–432.
- Jackson, M.O. and Yariv, L. (2015) 'Collective dynamic choice: the necessity of time
  inconsistency', *American Economic Journal: Microeconomics*, 7(4), pp. 150–178.
- Kahneman, D. and Tversky, A. (1979) 'Prospect theory: an analysis of decision under risk',
  *Econometrica*, 47(2), pp. 263–291.
- Kappel, K. (1997) 'Equality, priority, and time', *Utilitas*, 9(2), pp. 203–225.
- Kolm, S.-C. (1976) 'Unequal inequalities. I', *Journal of Economic Theory*, 12(3), pp. 416–442.
- Koopmans, T.C. (1960) 'Stationary ordinal utility and impatience', *Econometrica*, 28(2),
  pp. 287–309.
- Kreps, D.M. and Porteus, E.L. (1978) 'Temporal resolution of uncertainty and dynamic choice
  theory', *Econometrica*, 46(1), pp. 185–200.
- Laibson, D. (1997) 'Golden eggs and hyperbolic discounting', *Quarterly Journal of Economics*,
  112(2), pp. 443–477.
- Luce, R.D. (1959) *Individual Choice Behavior: A Theoretical Analysis*. New York: Wiley.
- McKelvey, R.D. and Palfrey, T.R. (1995) 'Quantal response equilibria for normal form games',
  *Games and Economic Behavior*, 10(1), pp. 6–38.
- McKerlie, D. (1989) 'Equality and time', *Ethics*, 99(3), pp. 475–491.
- Moulin, H. and Peleg, B. (1982) 'Cores of effectivity functions and implementation theory',
  *Journal of Mathematical Economics*, 10(1), pp. 115–145.
- Narveson, J. (1973) 'Moral problems of population', *The Monist*, 57(1), pp. 62–86.
- Nehring, K. and Puppe, C. (2002) 'A theory of diversity', *Econometrica*, 70(3), pp. 1155–1198.
- O'Donoghue, T. and Rabin, M. (1999) 'Doing it now or later', *American Economic Review*, 89(1),
  pp. 103–124.
- Parfit, D. (1997) 'Equality and priority', *Ratio*, 10(3), pp. 202–221.
- Pattanaik, P.K. and Xu, Y. (1990) 'On ranking opportunity sets in terms of freedom of choice',
  *Recherches Économiques de Louvain*, 56(3–4), pp. 383–390.
- Phelps, E.S. and Pollak, R.A. (1968) 'On second-best national saving and game-equilibrium
  growth', *Review of Economic Studies*, 35(2), pp. 185–199.
- Pollak, R.A. (1971) 'Additive utility functions and linear Engel curves', *Review of Economic
  Studies*, 38(4), pp. 401–414.
- Pratt, J.W. (1964) 'Risk aversion in the small and in the large', *Econometrica*, 32(1–2),
  pp. 122–136.
- Ramsey, F.P. (1928) 'A mathematical theory of saving', *Economic Journal*, 38(152),
  pp. 543–559.
- Rényi, A. (1961) 'On measures of entropy and information', in *Proceedings of the Fourth
  Berkeley Symposium on Mathematical Statistics and Probability*, Volume 1. Berkeley: University
  of California Press, pp. 547–561.
- Saez, E. and Stantcheva, S. (2016) 'Generalized social marginal welfare weights for optimal tax
  theory', *American Economic Review*, 106(1), pp. 24–45.
- Samuelson, P.A. (1937) 'A note on measurement of utility', *Review of Economic Studies*, 4(2),
  pp. 155–161.
- Sen, A. (1985) *Commodities and Capabilities*. Amsterdam: North-Holland.
- Sibson, R. (1969) 'Information radius', *Zeitschrift für Wahrscheinlichkeitstheorie und
  verwandte Gebiete*, 14, pp. 149–160.
- Simon, H.A. (1955) 'A behavioral model of rational choice', *Quarterly Journal of Economics*,
  69(1), pp. 99–118.
- Stern, N. (2007) *The Economics of Climate Change: The Stern Review*. Cambridge University Press.
- Strotz, R.H. (1955) 'Myopia and inconsistency in dynamic utility maximization', *Review of
  Economic Studies*, 23(3), pp. 165–180.
- Temkin, L.S. (1993) *Inequality*. Oxford University Press.
- von Neumann, J. and Morgenstern, O. (1944) *Theory of Games and Economic Behavior*. Princeton
  University Press.
- Weitzman, M.L. (1992) 'On diversity', *Quarterly Journal of Economics*, 107(2), pp. 363–405.
- Yaari, M.E. (1965) 'Uncertain lifetime, life insurance, and the theory of the consumer', *Review
  of Economic Studies*, 32(2), pp. 137–150.

The reference details were written from the main session's knowledge and not checked by a search,
except where the specification or the introduction already cites the same work.

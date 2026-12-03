# Note on the proposed normalisation of the EMPO scales

Stage 0 working note for `plan.md` (Sections 3.3, 5.6, decision 7, task 3.7). It analyses a proposal; it
decides nothing.

## 0. Scope, sources, marks

**The proposal.** The user proposes ("probably") a factor 1/ζ in front of I_h(s), 1/ξ in front of P(s) and
1/(ηρ) in front of L(s_t) (framework repository, `HANDOVER.md`, Section 4). The EMPO paper (Heitzig and
Potham 2026) has no such factors. The paper is a mature source and is not changed by this note; `plan.md`
Section 3.3 agrees with it as it stands (gt-prob-D1, verification). The note says what the proposal means,
what it changes in the other materials, what it leaves open, and how the Lean library can be laid out so
that it does not depend on the decision.

**Sources.** MT, AP = main text and appendix of the EMPO paper; "MT:182" is line 182 of the source file;
equation numbers (1)–(7) are the paper's. N = trajectory-power note. SP, SN = steerability short paper and
note. DC = dynamic-consistency note. "plan:188" is line 188 of `plan.md`. Reports are the files
`stage0/reports/<name>.md`: "lit-empo-D15" is row D15 of the report's discrepancy table, "lit-empo-M5" is
missed point 5 of its verification, "lit-empo §3.3" a section, "lit-empo q2" a question. Where a
verification corrected a report, the corrected form is used and the correction is named.

**Marks on formulas.**

- `[paper …]` from the paper, with the line.
- `[report …]` derived in the named report. Unless a correction is stated, the report's verification
  confirmed the item.
- `[here]` derived in this note.

All formulas of Sections 2 and 3 were also re-derived by hand for this note and checked numerically
(Section 7); "rechecked" is not repeated at each formula.

**Notation.** ld = log₂. The paper's quantities are I_h, P, T, L, Q_r; where the two parameter sets must be
told apart, the paper's are (ζ, ξ₀, η₀, ρ, β₀). The normalised quantities are I°_h, P°, T°, L°, Q°_r with
parameters (ζ, ξ, η, ρ, β_r). The reports write I′, P′, …; the mark ° is used here because the steerability
sources use primes for their own parameters. The mark is not a proposal for a name. Count-level quantities
are X_h, Y, c, Z, W, q with exponents z, a, b, r, n (Section 2.2). These are working names: X_h, c and q are
the dynamic-consistency note's (DC:67, 84, 96), which writes D for W at ρ = 1; Y, Z, W are those of
lit-empo §3.1.

## 1. The paper's equations as they are

| No. | Quantity | Definition | Mark |
|---|---|---|---|
| (1) | goal-attainment capability | C_h^{g_h}(s) = 1(s ∈ g_h) + 1(s ∉ g_h ∪ 𝒮^⊤) γ_h E_{s′∼s, π_h(g_h), π_{−h}, π_r} C_h^{g_h}(s′) | `[paper MT:181]` |
| (2) | individual power | I_h(s) = ld Σ_{g_h∈𝒢_h} C_h^{g_h}(s)^ζ | `[paper MT:182]` |
| (3) | present aggregate power | P(s) = −ld Σ_{h∈ℋ} 2^{−ξ I_h(s)} | `[paper MT:183]` |
| – | trajectory-specific power | T(s_{≥t}) = −ld Σ_{u≥t} γ_r^{u−t} 2^{−η P(s_u)} (third case of Prop. 5, λ = 1) | `[paper MT:364–367]` |
| (4) | long-term power | L(s_t) = −ld E_{s_{≥t}∼s_t, π} (Σ_{u≥t} γ_r^{u−t} 2^{−η P(s_u)})^ρ = −ld E 2^{−ρ T(s_{≥t})} | `[paper MT:184, 380–384]` |
| (7) | Bellman equation, ρ = 1 only | −2^{−L(s)} = −2^{−η P(s)} + 1(s ∉ 𝒮^⊤) γ_r E_{s′∼s, π} (−2^{−L(s′)}) | `[paper MT:388]` |
| – | action value | Q_r(s, a_r) = −ld E_{s′∼s, a_r, π_ℋ} 2^{−L(s′)} | `[paper MT:398]` |
| (5) | robot policy | π_r(s)(a_r) ∝ (E_{s′∼s, a_r, π_ℋ} 2^{−L(s′)})^{−β_r} = 2^{β_r Q_r(s, a_r)} ("Boltzmann policy", base 2 "because Q_r is in bits") | `[paper MT:185, 399–403]` |

Equation (6) is the entropy-regularised channel capacity 𝔈^ζ of Prop. 3 (MT:285); it enters only through
that proposition (Section 2.6).

Parameters `[paper MT:390, 408]`: γ_h, γ_r ∈ (0, 1); ζ > 1; ξ, η, ρ > 0; β_r > 0.

**The scale constants.** Each of Props 2, 4, 5 and 6 fixes its form only up to a constant λ:
I_h = λ ld Σ_g C^ζ `[paper MT:264–265]`; P = −λ ld Σ_h 2^{−ξ I_h} `[paper MT:333–334]`;
T = −λ ld Σ_u γ_r^{u−t} 2^{−η P(s_u)} `[paper MT:364]`; L = −λ ld E 2^{−ρ T} `[paper MT:380]`. The paper sets
λ = 1 four times "to use bits as the unit" (MT:267, 336, 367, 382). Props 2, 4 and 5 state λ > 0; Prop. 6
says only "there is λ", and positivity follows from (L2) (lit-empo, verification, fact checks).

**What the paper's scales give in the simplest cases** `[report lit-empo §3.1]`, with the two shifts that
the paper states itself:

- one human: P = ξ I_h; a trajectory of one state: T = η P; no uncertainty: L = ρ T;
- k goals attainable for sure: I_h = ld k `[paper MT:269]`;
- all capabilities multiplied by γ ∈ (0, 1): I_h shifts by ζ ld γ `[paper AP:265]`, P by ξζ ld γ
  `[paper MT:356]`, T by ηξζ ld γ and L by ρηξζ ld γ `[report lit-empo §3.1]`.

So the four levels are on four different scales, although all are said to be "in units of net bits"
(MT:391).

## 2. The normalised equations

### 2.1 Definitions

Reading used throughout (reading A of lit-empo §3.1): each level uses the normalised level below, and T
receives the factor 1/η. Equation (1) is unchanged.

| Quantity | Normalised definition | Mark |
|---|---|---|
| individual power | I°_h(s) = (1/ζ) ld Σ_g C_h^g(s)^ζ | `[report lit-empo §3.1]`, the proposal |
| present aggregate power | P°(s) = −(1/ξ) ld Σ_h 2^{−ξ I°_h(s)} | `[report lit-empo §3.1]`, the proposal |
| trajectory-specific power | T°(s_{≥t}) = −(1/η) ld Σ_{u≥t} γ_r^{u−t} 2^{−η P°(s_u)} | `[report lit-empo §3.1, §3.6; lit-design-M4]`, not in the proposal |
| long-term power | L°(s_t) = −(1/(ηρ)) ld E (Σ_{u≥t} γ_r^{u−t} 2^{−η P°(s_u)})^ρ = −(1/(ηρ)) ld E 2^{−ηρ T°(s_{≥t})} | `[report lit-empo §3.1]`, the proposal |
| Bellman equation, ρ = 1 | −2^{−η L°(s)} = −2^{−η P°(s)} + 1(s ∉ 𝒮^⊤) γ_r E_{s′∼s, π} (−2^{−η L°(s′)}) | `[report lit-empo §3.1; lit-design §5]` |
| action value (option (b) of Section 2.7) | Q°_r(s, a_r) = −(1/(ηρ)) ld E_{s′∼s, a_r, π_ℋ} 2^{−ηρ L°(s′)} | `[report lit-empo §3.3]` |
| robot policy (option (b)) | π_r(s)(a_r) ∝ 2^{β_r Q°_r(s, a_r)} = (E 2^{−ηρ L°(s′)})^{−β_r/(ηρ)} | `[report lit-empo §3.3]` |

Two remarks on the reading.

- A prefactor in front of (2)–(4) gives this reading directly, because I_h in (3) and P in (4) are the
  quantities those equations define (lit-empo, verification, fact checks). The alternative in which the
  inner terms keep the paper's scale would give P° = ζ I°_h for one human and is not considered further
  (lit-empo §3.1).
- T has no numbered equation and the proposal does not name it. Without the factor 1/η a trajectory
  without uncertainty would give L° = T/η instead of L° = T° (lit-design-M4). The factor on T is assumed
  here and needs the user's confirmation (Section 5.5).

### 2.2 The same objects without logarithms

Define, for exponents z, a, b, r, n:

| Count-level quantity | Definition | Mark |
|---|---|---|
| X_h(s) | Σ_g C_h^g(s)^z | `[report lit-empo §3.1]` (DC:67) |
| Y(s) | Σ_h X_h(s)^{−a} | `[report lit-empo §3.1]` |
| c(s) | Y(s)^b | `[report lit-dyncon §4.2]` (DC:84) |
| Z(s_{≥t}) | Σ_{u≥t} γ_r^{u−t} c(s_u) | `[report lit-empo §3.1]` |
| W(s_t) | E_{s_{≥t}∼s_t, π} Z(s_{≥t})^r; for r = 1: W(s) = c(s) + 1(s ∉ 𝒮^⊤) γ_r E_{s′∼s, π} W(s′) | `[report lit-empo §3.1]` (DC:84–87) |
| q(s, a_r) | E_{s′∼s, a_r, π_ℋ} W(s′) | `[report lit-dyncon §4.2]` (DC:96) |
| policy | π_r(s)(a_r) ∝ q(s, a_r)^{−n} | `[report lit-dyncon §4.3]` |

Both scales are readings of these objects `[here]`, collected from lit-empo §3.1, lit-dyncon §4.2,
lit-design §5 and gt-prob-D1:

| Count level | Exponent | Paper's scale | Normalised scale |
|---|---|---|---|
| X_h | z | z = ζ; I_h = ld X_h | z = ζ; I°_h = (1/ζ) ld X_h |
| Y | a | a = ξ₀; P = −ld Y | a = ξ/ζ; P° = −(1/ξ) ld Y |
| c | b | b = η₀; c = 2^{−η₀ P} | b = η/ξ; c = 2^{−η P°} |
| Z | – | T = −ld Z | T° = −(1/η) ld Z |
| W | r | r = ρ; L = −ld W | r = ρ; L° = −(1/(ηρ)) ld W |
| q | – | Q_r = −ld q | Q°_r = −(1/(ηρ)) ld q |
| policy | n | n = β₀ | n = β_r/(ηρ) under option (b); n = β_r under option (c) |

### 2.3 Reparametrisation

**Statement** `[report lit-empo §3.1, lit-empo-D15; also lit-design §5, lit-namdp §1.7, gt-prob-D1]`. Write
I[·], P[·], T[·], L[·] for the paper's quantities with the parameters in brackets. For all ζ > 1 and
ξ, η, ρ > 0, on every game form and for every policy profile:

- I°_h = I_h / ζ;
- P° = P[ξ₀ = ξ/ζ] / ξ;
- T° = T[ξ₀ = ξ/ζ, η₀ = η/ξ] / η;
- L° = L[ξ₀ = ξ/ζ, η₀ = η/ξ, ρ] / (ηρ);
- Q°_r = Q_r[ξ₀ = ξ/ζ, η₀ = η/ξ, ρ] / (ηρ), and the policy of option (b) with β_r is the paper's policy (5)
  with β₀ = β_r/(ηρ) `[report lit-empo §3.3]`.

**Proof** `[here]`, three lines. (i) 2^{−ξ I°_h} = 2^{−(ξ/ζ) ld X_h} = X_h^{−ξ/ζ} = 2^{−(ξ/ζ) I_h}; summing over
h gives P° = (1/ξ) P[ξ/ζ]. (ii) 2^{−η P°} = 2^{−(η/ξ) P[ξ/ζ]}; so the discounted sum inside T° and L° is the
paper's sum with (ξ/ζ, η/ξ), which gives T° = (1/η) T[ξ/ζ, η/ξ] and L° = (1/(ηρ)) L[ξ/ζ, η/ξ, ρ].
(iii) 2^{−ηρ L°} = 2^{−L[ξ/ζ, η/ξ, ρ]} = W, so Q°_r = −(1/(ηρ)) ld q and 2^{β_r Q°_r} = q^{−β_r/(ηρ)}. Since C
depends on π_r and π_r on L at later states, (i)–(iii) are applied state by state in the backward
induction; the capabilities are then the same on both sides.

**Consequences.**

- The map (ζ, ξ₀, η₀, ρ, β₀) ↦ (ζ, ξ, η, ρ, β_r) = (ζ, ζ ξ₀, ζ ξ₀ η₀, ρ, ζ ξ₀ η₀ ρ β₀) is a bijection of the
  paper's parameter ranges onto themselves `[here]`. So every parameter choice of the paper has exactly
  one normalised label and conversely. Example: the paper's (ζ, ξ, η) = (2, 1, 1) is the normalised
  (2, 2, 2) (lit-empo §3.1).
- The output factors 1/ζ, 1/ξ, 1/η, 1/(ηρ) are positive. Hence every ordering of states, trajectories or
  actions by a normalised quantity is the ordering by the paper's quantity at the reparametrised values,
  and the policies are equal. **Every statement of the paper therefore transfers**: replace I by ζ I°, P by
  ξ P°, T by η T°, L and Q_r by ηρ L° and ηρ Q°_r, and the parameters ξ, η, β_r by ξ/ζ, η/ξ, β_r/(ηρ)
  `[here]`. Section 2.6 lists the statements whose wording contains a scale.
- No theorem is gained or lost. The proposal changes labels and units only (lit-design §5, item 2).

### 2.4 What the normalised scale has and the paper's scale lacks

| Property | Normalised | Paper | Mark |
|---|---|---|---|
| one human | P° = I°_h | P = ξ I_h | `[report lit-empo §3.1]` |
| trajectory of one state | T° = P° | T = η P | `[report lit-empo §3.1]` |
| no uncertainty | L° = T° | L = ρ T | `[report lit-empo §3.1]` |
| a single goal with capability C, one human, one state, no uncertainty | I° = P° = T° = L° = ld C | ζ ld C, ξζ ld C, ηξζ ld C, ρηξζ ld C | `[here]` (single-goal values of I and P: lit-steer §4.2) |
| all capabilities multiplied by γ | every level, and Q°_r, shifts by ld γ | shifts ζ ld γ, ξζ ld γ, ηξζ ld γ, ρηξζ ld γ | `[report lit-empo §3.1]`; Q°_r `[here]` |
| bounds for #ℋ humans | min_h I°_h − (1/ξ) ld #ℋ ≤ P° ≤ min_h I°_h | ξ min_h I_h − ld #ℋ ≤ P ≤ ξ min_h I_h | `[report lit-design §5; lit-steer §4.3]` |
| bounds along a trajectory, Γ = Σ_{u≥t} γ_r^{u−t} | min_u P°(s_u) − (1/η) ld Γ ≤ T° ≤ P°(s_t) | η min_u P − ld Γ ≤ T ≤ η P(s_t) | `[here]` |
| bounds under uncertainty | min T° ≤ L° ≤ E T° | ρ min T ≤ L ≤ ρ E T | `[here]` (certainty equivalent; Jensen) |
| k goals attainable for sure | I°_h = (1/ζ) ld k | I_h = ld k | `[report lit-empo §3.5]` |
| several equal humans | P° = I° − (1/ξ) ld #ℋ | P = ξ I − ld #ℋ | `[report lit-empo §3.1]` |

On the normalised scale every level is therefore an aggregate of the level below in the same unit: the
logarithm of a ζ-norm, two soft minima and a certainty equivalent. The price is the row "k goals": I°_h
is no longer the logarithm of the effective number of attainable goals. That number is X_h = 2^{ζ I°_h};
2^{I°_h} = X_h^{1/ζ} is the ζ-norm of the capability vector (lit-empo §3.5; lit-design §5).

### 2.5 The scale constants λ

Take the paper's forms with free constants, each level built on the level below as scaled `[here]`:
I^λ_h = λ_I ld Σ_g C^ζ; P^λ = −λ_P ld Σ_h 2^{−ξ I^λ_h}; T^λ = −λ_T ld Σ_u γ_r^{u−t} 2^{−η P^λ(s_u)};
L^λ = −λ_L ld E (Σ_u γ_r^{u−t} 2^{−η P^λ(s_u)})^ρ; Q^λ_r = −λ_Q ld E 2^{−L^λ(s′)/λ_L}; π_r ∝ 2^{β_r Q^λ_r}.

- The statement of Section 2.3 holds in general `[here]`: I^λ = λ_I I; P^λ = λ_P P[ξ λ_I];
  T^λ = λ_T T[ξ λ_I, η λ_P]; L^λ = λ_L L[ξ λ_I, η λ_P, ρ]; Q^λ_r = λ_Q Q_r[…]; the policy is the paper's with
  β₀ = λ_Q β_r. The count-level exponents are a = ξ λ_I, b = η λ_P, r = ρ, n = β_r λ_Q.
- The paper is λ_I = λ_P = λ_T = λ_L = λ_Q = 1 `[paper MT:267, 336, 367, 382]`.
- The normalised scale is λ_I = 1/ζ, λ_P = 1/ξ, λ_T = 1/η, λ_L = λ_Q = 1/(ηρ) `[report lit-empo §3.2]`.
  In each proposition's own terms this is "λ = 1/exponent": the exponent is ζ in Prop. 2, ξ in Prop. 4,
  η in Prop. 5, and ηρ in Prop. 6, whose exponent multiplies T° (L° = −(1/(ηρ)) ld E 2^{−ηρ T°}).
- No axiom depends on λ: the additivity axioms (I7), (P8), (T8), (L5) and the delay axioms are invariant
  under a positive rescaling, which is why the propositions leave λ free (lit-empo §3.2; lit-empo-D9).
  Whether the metrics satisfy the additivity axioms at all is a separate matter (lit-empo-D11).
- Uniqueness `[here]`: a common factor γ on all capabilities shifts I^λ, P^λ, T^λ, L^λ, Q^λ_r by
  λ_I ζ ld γ, λ_P ξ λ_I ζ ld γ, λ_T η λ_P ξ λ_I ζ ld γ, λ_L ρ η λ_P ξ λ_I ζ ld γ and λ_Q ρ η λ_P ξ λ_I ζ ld γ.
  All five shifts equal ld γ if and only if λ is the normalised scale with λ_Q = λ_L. The same condition
  says that a single goal of capability C gives ld C at every level. This is a characterisation of the
  proposal, and it selects option (b) for the policy (Section 5.1).

### 2.6 Statements of the paper whose wording contains a scale

All rows `[report lit-empo §3.5]` unless marked. The statements themselves are the paper's; the right
column is what they become, not a correction of the paper.

| Item | Paper | On the normalised scale |
|---|---|---|
| Prop. 2; MT:267 | λ = 1 | λ = 1/ζ |
| MT:268 | I_h ≥ 0 under (G1) | unchanged; range [0, (1/ζ) ld #𝒢_h] |
| MT:269 | k certain goals: ld k | (1/ζ) ld k |
| Prop. 3 | I_h(s₀) ≥ 𝔈^ζ | I°_h(s₀) ≥ 𝔈^ζ/ζ = max_π (MI(a; s′) − (1 − 1/ζ) H(s′)); unchanged for ζ = 1 |
| Prop. 4; MT:336 | λ = 1 | λ = 1/ξ; ξ multiplies I° |
| proof of Prop. 4, AP:265 | δ := ζ ld γ | δ = ld γ |
| source comment MT:175 | P ∈ [−ld #ℋ, −ld #ℋ + ξ ld #𝒢] | P° ∈ [−(1/ξ) ld #ℋ, −(1/ξ) ld #ℋ + (1/ζ) ld #𝒢] `[here]` |
| Cor. 1 | k ≤ 2^ξ − 1, "from 1 bit to 0" | two readings, Section 5.2 |
| (T7), MT:356 | δ = ξζ ld γ_h | δ = ld γ_h; the axiom is the same, since δ ranges over all negative numbers either way `[here]` |
| Prop. 5; MT:367 | λ = 1 | λ = 1/η |
| Prop. 6; MT:382–384 | −ld E 2^{−ρT} | −(1/(ηρ)) ld E 2^{−ηρ T°}; the Bellman case stays ρ = 1 |
| (7) | Section 1 | Section 2.1 |
| Q_r, (5); MT:398–405 | Section 1 | Section 2.7 |
| MT:391 | "units of net bits" | Section 5.3 |
| Prop. 7, AP:390 | I(s_k) = ld k + ζ ld e^{β_h} − ζ ld(e^{β_h} + k − 1) | divided by ζ; k* unchanged |
| Prop. 8, AP:410 | 2^{I} = 2(…)^ζ | 2^{ζ I°} = 2(…)^ζ; k* unchanged |
| Prop. 10, AP:492–497 | I_h values x, x+1, x+2, …; α = −ξη | the button adds 1/ζ and 2/ζ; with one human the exponent on X_h is −η/ζ. The open question about the proof's "−y^α" (lit-empo-D10, q6) does not depend on the scale |
| Appendix C, AP:568–580 | (i) ld k, (iii) (1 − ζ) ld k; symmetric iff ζ = 2 | (i) (1/ζ) ld k, (iii) ((1 − ζ)/ζ) ld k; still symmetric iff ζ = 2, with values ±½ ld k |
| (I6), (I7), (P4)–(P8), (T4), (T8), (L4), (L5) | – | unchanged |

Statements that compare parameters with numbers change through the substitution of Section 2.3 (for
example every use of "ξ = 1"), not through the output factors.

### 2.7 Q_r and the policy

The proposal is silent on (5). Three options `[report lit-empo §3.3; lit-dyncon §4.3; lit-namdp §1.7]`:

| Option | Policy | Relation to the paper's policy | Rational values |
|---|---|---|---|
| (a) (5) literally with L° | ∝ (E 2^{−L°(s′)})^{−β_r} = (E W(s′)^{1/(ηρ)})^{−β_r} | not in the paper's family, unless ηρ = 1 or every robot action has a deterministic successor (then it equals (b)) | no, in general |
| (b) Q_r normalised like L | Q°_r = −(1/(ηρ)) ld q; ∝ 2^{β_r Q°_r} = q^{−β_r/(ηρ)} | the paper's policy with β₀ = β_r/(ηρ) | iff β_r/(ηρ) ∈ ℕ, or β_r = ∞ |
| (c) the paper's policy unchanged at count level | ∝ q^{−β_r} = 2^{ηρ β_r Q°_r} | identical | iff β_r ∈ ℕ, or β_r = ∞ |

- (b) and (c) are the same family of policies; they differ in the label β_r only. Under (a) the transfer
  of Section 2.3 fails for statements about π_r wherever a robot action has random successors; in the
  dynamic-consistency note these are two computations (lit-dyncon §4.3). In the check of Section 7, the
  action probabilities of (a) differed from those of (b) by up to 0.011 at the same β_r `[here]`.
- For ρ = 1, q is the one-step expectation of the quantity W that obeys the linear Bellman equation. Under
  (a) the score E W^{1/η} is not (lit-namdp §1.7, item 5).
- All three options keep the ratios of action probabilities invariant under a common delay `[here]`.
  Only (b) keeps the paper's sentence "2^{β_r Q_r} … because Q_r is in bits" (MT:401–403) with Q°_r on the
  scale of L°.

## 3. Count-level quantities and exact arithmetic

### 3.1 The conditions

A generic ordered field has integer powers only. The quantities of Section 2.2 are built from the
capabilities, γ_r and the transition probabilities by sums, products and inverses exactly when the
exponents z, a, b, r, n are natural numbers; since the parameters are positive, positive integers
(gt-prob-D1, verification). In the two sets of labels:

| Quantity | Exact iff, paper's labels | Exact iff, normalised labels | Mark |
|---|---|---|---|
| X_h = Σ_g C^z | ζ ∈ ℕ | ζ ∈ ℕ | `[report lit-empo §3.4]` |
| several humans: Y = Σ_h X_h^{−a}, c = Y^b | ξ₀ ∈ ℕ and η₀ ∈ ℕ | ξ/ζ ∈ ℕ and η/ξ ∈ ℕ | `[report lit-empo-D15; gt-prob-D1; lit-dima §2.5]` |
| one human: c = X_h^{−ab} | ξ₀ η₀ ∈ ℕ | η/ζ ∈ ℕ; ξ drops out | `[report lit-empo-M5; lit-dyncon §4.1, §4.6]` |
| W = E Z^r | ρ ∈ ℕ | ρ ∈ ℕ | `[report lit-empo §3.4; gt-prob-D1, verification]` |
| policy ∝ q^{−n} | β₀ ∈ ℕ, or β₀ = ∞ | (b): β_r/(ηρ) ∈ ℕ; (c): β_r ∈ ℕ; or β_r = ∞ | `[report lit-empo §3.3]` |

Notes.

- "Exact iff" means: the value lies in the field for all inputs from the field. For rational exponents
  that are not integers this fails already at the input 2 `[here]`; lit-empo §3.4 states the same
  condition "for all rational inputs".
- The logarithm-free identities are 2^{ζ I°_h} = X_h, 2^{−ξ P°} = Y, 2^{−η P°} = c, 2^{−η T°} = Z,
  2^{−ηρ L°} = W `[report lit-empo §3.4; gt-prob-D1]`. In contrast 2^{I°_h} = X_h^{1/ζ}, 2^{−P°} = Y^{1/ξ} and
  2^{−L°} = W^{1/(ηρ)} are irrational in general. The recipe of plan:188–190 (2^(I_h), 2^(−P), 2^(−L)) is
  right for the paper's scale and wrong for the normalised one (lit-empo-D15; lit-design-D12).
- The admissible cases are the same on both scales: they are the natural (z, a, b, r, n). "No exact case
  is lost or gained; only the labels change" (lit-empo §3.4). What changes is which labels look natural:
  the normalised (ζ, ξ, η) = (2, 1, 1) has a = ½ and is not exact.
- X_h > 0 is needed for X_h^{−a}. It holds under (G1), where X_h ≥ 1; without (G1) it is a hypothesis
  (lit-empo-D2). The other inputs must lie in the field too: γ_h, γ_r, transition probabilities, human
  policies. A Boltzmann human model is rational only with e^{β_h} as its parameter (lit-empo-M3).
- ρ = 1 gives the linear recursion for W. For natural ρ ≥ 2, lit-empo §3.4 offers path enumeration. A
  recursion also exists `[here]`: with M_k(s) := E Z^k for k = 0, …, r, M_0 = 1,
  M_k(s) = c(s)^k at terminal s, and M_k(s) = Σ_{j=0}^{k} (k choose j) c(s)^{k−j} γ_r^j E_{s′∼s, π} M_j(s′)
  otherwise; W = M_r. It is a linear system with non-negative coefficients in (M_1, …, M_r) and is solved
  by the same backward induction.
- β_r = ∞ (the action with the smallest q, with a tie rule) needs the order only (lit-dyncon-D2).

### 3.2 Small admissible choices

Several humans. Any natural r (ρ = r on both scales) and any n ∈ ℕ ∪ {∞} can be added; β₀ = n, and
β_r = n ηρ under option (b). The last column is the bound of Cor. 1 in its binary-choice reading
(Section 5.2). All rows `[here]`, from Section 3.1.

| z = ζ | a | b | one-human exponent ab | paper's (ζ, ξ, η) | normalised (ζ, ξ, η) | largest protected k = 2^a − 1 |
|---|---|---|---|---|---|---|
| 2 | 1 | 1 | 1 | (2, 1, 1) | (2, 2, 2) | 1 |
| 2 | 1 | 2 | 2 | (2, 1, 2) | (2, 2, 4) | 1 |
| 2 | 1 | 3 | 3 | (2, 1, 3) | (2, 2, 6) | 1 |
| 2 | 2 | 1 | 2 | (2, 2, 1) | (2, 4, 4) | 3 |
| 2 | 2 | 2 | 4 | (2, 2, 2) | (2, 4, 8) | 3 |
| 2 | 3 | 1 | 3 | (2, 3, 1) | (2, 6, 6) | 7 |
| 3 | 1 | 1 | 1 | (3, 1, 1) | (3, 3, 3) | 1 |
| 3 | 2 | 1 | 2 | (3, 2, 1) | (3, 6, 6) | 3 |
| 1 | 1 | 1 | 1 | (1, 1, 1) | (1, 1, 1) | 1 |

The last row is the boundary ζ = 1, outside ζ > 1; the paper uses it in Prop. 3 (MT:281).

One human `[here]`: normalised (ζ, ξ, η) with ζ ∈ ℕ and η/ζ ∈ ℕ and any ξ > 0, for example (2, ·, 2),
(2, ·, 4), (3, ·, 3). So the normalised (2, 1, 2) is exact for one human (c = X_h^{−1}) and not for two
(c = (X₁^{−1/2} + X₂^{−1/2})², which contains (X₁X₂)^{−1/2}). Not exact for any number of humans: the
normalised (2, 1, 1) and (2, 2, 1).

### 3.3 What the examples of the materials used

The first two columns are from the reports named in the last column and in Section 4; the columns
"Count level" and "Normalised labels" are `[here]`, by Section 2.3.

| Material | Parameters as written (paper's scale) | Count level | Normalised labels | Exact over ℚ |
|---|---|---|---|---|
| dynamic-consistency note, main examples (DC:111–113) | ζ = 2, ξ = η = 1, ρ = 1, γ_h = γ_r = 99/100, one human; β_r = ∞ unless stated, else 1, 2, 5, 20 | z = 2, ab = 1, r = 1, n ∈ {1, 2, 5, 20, ∞} | η = 2, any ξ; β_r = 2, 4, 10, 40 under (b) | yes (lit-dyncon §4.6, §5.2) |
| the same, variants (DC:274, 549) | ξη = 2, 3 | ab = 2, 3 | η = 4, 6 | yes |
| the same, script comparison | ζ = 1.5, 2, 3 at ξη = 1 | z = 1.5, 2, 3 | η = 1.5, 2, 3, so not a comparison at fixed η (lit-dyncon §4.5) | for ζ = 2, 3 only |
| the same, Reason 3 (DC:285–287) | ρ = 2 | r = 2 | ρ = 2 | yes (lit-dyncon §5.3) |
| trajectory-power note, two humans (N:500) | ζ = 2, ξ ∈ {1, 2, 4, 8}; no η, ρ | z = 2, a ∈ {1, 2, 4, 8} | ξ ∈ {2, 4, 8, 16} | the exponents are natural; the count V needs a solve for a kernel that is not nilpotent (lit-traj-D2), which is a separate question |
| nested-model scripts (`empo_sg.py`:31, `empo_tree.py`:30, `empo_big.py`:23) | ζ = 2, ξ = 1, η = 1.1, ρ = 1, no discounting; β_r = 5, 10, 25 | z = 2, a = 1, b = 1.1, n = 5, 10, 25 | (2, 2, 2.2); β_r = 11, 22, 55 under (b) | no on either scale: b = 1.1; two of the scripts also use Boltzmann human policies |
| steerability sources | ζ′, ξ′ with S_r = −ζ′ ld(1 + Σ_c (q(c)^{−1/ζ′} − 1)) | κ = 1/ζ′, ξ′ζ′ | unchanged (Section 4.2) | iff κ ∈ ℕ and ξ′/κ ∈ ℕ (lit-steer-D8); ζ′ → 0 and ζ′ = ∞ need no powers (lit-steer-M2) |
| EMPO paper | ζ = 2 argued natural (MT:272; AP:562–587); otherwise symbolic | – | – | Props 7 and 8 need a bound on k, and Prop. 7 needs e^{β_h} as the parameter (lit-empo-M3) |

## 4. What changes in the other materials

In every material the count-level statements are untouched; only logarithmic values, parameter labels
and a few sentences change.

### 4.1 Trajectory-power note

Unchanged `[report lit-traj §3.3]`: everything stated for the count V and its kernel, that is (W1), (W2),
the weight W(p), k, k̂, K, c, K̃, K̄, the ζ-power mean, F(w), and Propositions 1–5, 10–28 and 33. A world
without events has V = 1 and I_h = 0 on both scales.

Changed (rows `[report lit-traj §3.3]` with the corrections of its verification; halved values `[here]`):

| Place | As written | Under the proposal |
|---|---|---|
| Definition 9 (N:212); equation (1) (N:55–57) | I_h = ld V | I_h = (1/ζ) ld V |
| N:37, 59, 193, 708 | "V := 2^{I_h}"; 2^{I_h} "is an effective number of goals" | V = 2^{ζ I_h}; 2^{I_h} = V^{1/ζ} |
| Remark 7, bandit (N:193) | 2^{I_h} = k^{1−ζ} | 2^{ζ I_h} = k^{1−ζ}, I_h = ((1 − ζ)/ζ) ld k |
| all values in bits (Tables 1–3 and text; ζ = 2) | 1.16, 1.44, 1.64, 1.73; 1.64, 2.17, 3.12 (N:498); gains of 0.07 to 0.25 and about 1.3 to 1.5 bits (N:493, 495) | halved: 0.58, 0.72, 0.82, about 0.87; 0.82, 1.09, 1.56; 0.035 to 0.125 and about 0.65 to 0.75; "diverges" stays |
| a common delay of all goals by n events | V is multiplied by γ_h^{ζn}; I_h shifts by ζ n ld γ_h | V as before; I_h shifts by n ld γ_h |
| two humans (N:500) | P is largest when the robot meets one human if ξ = 1, and when it splits its capacity if ξ ∈ {2, 4, 8} | the ordering depends on a = ξ/ζ. For ζ = 2: one human for ξ ∈ {1, 2}, split for ξ ∈ {4, 8, 16}. If the listed values of ξ are kept, **the case ξ = 2 changes side** |
| long-term power in Appendix A.4 (N:836) | −ld E (Σ_u γ_r^u 2^{−η P})^ρ | −(1/(ηρ)) ld E (Σ_u γ_r^u 2^{−η P°})^ρ |
| "κ can be absorbed into ζ" (N:812) | I_h is unchanged when ζ is replaced by κζ | I_h changes by the factor κ; orderings are unchanged |
| value of information with J = L(s₀) (N:618, 677) | sensitivities of the paper's L | J and its derivatives change by the prefactors and inner exponents; the relative error for J = ⟨V⟩ is unchanged |
| script output for two humans (`code/example.py`) | the argmax needs V^{−ξ} | it needs V^{−ξ/ζ}, rational iff ξ/ζ ∈ ℕ (lit-traj §5, item 11) |

Two corrections by the verification of lit-traj are built in: the summary's "only I_h and the reported
bits change" is too narrow (N:500 and N:836 change too); and N:225 speaks of one summand (γ_h^ζ)^n of V,
not of a factor on V, so the delay row above is the paper's (I6), not N:225.

The only threshold that moves is the one in ξ at N:500. For the plan: "trajectory count 2^(I_h)"
(plan:596, 707) would read 2^(ζ I_h); a name for the count that does not contain I_h avoids this
(lit-traj-D20).

### 4.2 Steerability

What the steerability sources already have `[report lit-steer §4.2; lit-steer-D14]`:

- S_r = −ζ′ ld(1 + Σ_c (q(c)^{−1/ζ′} − 1)) = (1/e) ld(1 + Σ_c (q(c)^e − 1)) with e = −1/ζ′ (SP:106). The
  prefactor is the reciprocal of the exponent, and a single goal with capability C gives ld C.
- F = −(1/ξ′) ld Σ_r 2^{−ξ′ S_r} and F⁰ = −(1/ξ′) ld(1 + Σ_r (2^{−ξ′ S_r} − 1)) (SP:172–175, 184), with
  min_r S_r − (1/ξ′) ld n ≤ F ≤ min_r S_r (SP:175). This is the bound of Section 2.4 for P°.
- The attainment variant follows the paper instead (λ = 1): S_r⁺ = ld Σ_g p(g)^{ζ′₊}, likewise S_R⁺ and
  form (a) of the note's Prop. 1.

So today S_r and F are on the normalised kind of scale, S_r⁺ and the paper's I_h, P are not. The proposal
removes the difference between I_h, P and S_r, F, and creates one between I_h and S_r⁺.

To keep the mirror complete if the proposal is adopted `[report lit-steer §4.3]`:

1. S_r, F, F⁰ and the weighted forms: no change.
2. Attainment: S_r⁺ = (1/ζ′₊) ld Σ_g p(g)^{ζ′₊}, S_R⁺ likewise, form (a) = (1/ζ′) ld Σ_g C_g^{ζ′}. F⁺ keeps its
   form; its ξ′ is then relative to the new unit (the same orderings arise for ξ′_new = ζ′₊ ξ′_old).
3. Constants that change, with ζ′₊ = ζ (each is the note's statement divided by ζ): Thm 1 becomes, with
   the rescaled S_R⁺, S_R⁺ − (1/ζ) ld m ≤ I°_h ≤ S_R⁺ + (1 − 1/ζ) ld m, Cor. 1 and 2 of the note likewise;
   Prop. 11(c) uses
   the effective numbers 2^{ζ I°_h}, 2^{ζ I_R}, 2^{ζ S_R⁺}; Prop. 12(b) becomes ld min_g t_g ≤ S^t ≤ 0; Remark 1:
   the shift under a common factor γ_h^T is T ld γ_h; Examples 1–3: ld k becomes (1/ζ′₊) ld k; Prop. 6(a)
   has the two readings of Section 5.2; Prop. 15: κ′ is unchanged if S_r⁺ and I_r are rescaled alike.
4. Unchanged: every statement that uses S_r, F or F⁰ only, and the additivity statements.
5. Time and uncertainty: the sources define no counterpart of T or L, so 1/(ηρ) has nothing to act on. If
   one is defined later with η′, ρ′, the mirror asks for the prefactors 1/η′ and 1/(η′ρ′).
6. Parameter: the mirror of ζ is the exponent e = −1/ζ′, not ζ′. With κ = 1/ζ′ (the note's auxiliary
   symbol), S_r = −(1/κ) ld(1 + Σ_c (q(c)^{−κ} − 1)); the count-level quantities are 1 + D_r = 2^{−κ S_r} and
   Σ_r (1 + D_r)^{ξ′/κ} = 2^{−ξ′ F} `[report lit-steer-D8]`; exact arithmetic needs κ ∈ ℕ and ξ′/κ ∈ ℕ, the
   counterpart of ζ ∈ ℕ and ξ/ζ ∈ ℕ.

Whether S_r⁺ gets the factor, and whether κ replaces ζ′ as the parameter, are questions for the user
(lit-steer q5). One caution is independent of the proposal: that the axioms (sP0–8) give F for the
standard S_r is not secured (lit-steer-D14).

### 4.3 Dynamic-consistency note

The note works with X_h, c, D and q, which do not depend on the scale. With one human
c = X_h^{−ξ₀η₀} on the paper's scale and c = X_h^{−η/ζ} on the normalised one `[report lit-dyncon §4.1]`.
So the note's examples (ζ = 2, ξ₀η₀ = 1) are the case η = 2 of the proposal, for any ξ; ξ₀η₀ = 2, 3 are
η = 4, 6. With this translation all cost quantities and probabilities are the same numbers.

**Meaning of β_r** `[report lit-dyncon §4.3; lit-dyncon-D10]`:

- Option (b): β_r = ηρ β₀. The note's results at β_r = 1, 2, 5, 20 belong to β_r = 2, 4, 10, 40. β_r is the
  exponent of the odds per bit of Q°_r, and one such bit is a cost ratio of 2^{ηρ}. The odds of
  self-modification keep their form 2^{β_r ΔQ°_r} with ΔQ°_r = (1/(ηρ)) ld(q_keep/q_alt). "β_r = 1 is special"
  (DC:556, 580) becomes a statement about β_r = ηρ; the property belongs to the exponent 1 on q.
- Option (c): no number changes, but "odds 2^{β_r ΔQ_r}" is false in the new units; the odds are
  2^{ηρ β_r ΔL°}.
- Option (a): a different policy at the two places where a robot action has random successors (the
  faulty later self and "only the robot is unsure"); these would have to be recomputed, even for β_r = ∞.

**Formulas of the note** `[report lit-dyncon §4.2]`:

| Note | Paper's scale | Under the proposal |
|---|---|---|
| X_h = Σ_g C^ζ (DC:67) | 2^{I_h} | 2^{ζ I°_h}; same number |
| one human (DC:75) | P = ξ I_h | P° = I°_h |
| present cost (DC:84, 90) | c = 2^{−ηP} = X_h^{−ξη} | c = 2^{−ηP°} = X_h^{−η/ζ} |
| long-term cost, ρ = 1 (DC:84–87) | D = 2^{−L}; D(s) = c(s) + γ_r E D(s′) | D = 2^{−ηL°}; recursion unchanged |
| q(s, a) (DC:96) | E 2^{−L(s′)} | E 2^{−ηρ L°(s′)} |
| convexity threshold (DC:472) | σ > (ζ − 1)/(ζ(1 + ξη)) | σ > (ζ − 1)/(ζ + η); still 1/4 for ζ = η = 2 |
| horizon condition (DC:524, 537) | γ_h^ζ < γ_r | unchanged |
| "only the product ξη enters" (DC:550) | – | only η/ζ enters; ξ does not enter at all |

**Numbers.** I_h in bits is divided by ζ = 2 (1.55 and 1.96 become 0.77 and 0.98; −0.06 becomes −0.03).
Gains in bits are divided by ηρ = 2 if stated in units of L°. All qualitative findings are statements
about orderings of D and are unchanged under (b) and (c) `[report lit-dyncon §4.4, §4.5]`.

**Which examples stay exact** `[report lit-dyncon §4.6, §5.3; lit-dyncon-M3]`:

- Read with η = 2: every example that is exact today stays exact, with the same fractions (ζ = 2;
  η/ζ ∈ {1, 2, 3}; γ_h = γ_r = 99/100 or 1/2; β_r = ∞, or β_r/(ηρ) ∈ {1, 2, 5, 20} under (b); ρ ∈ {1, 2}).
- Read with the note's table kept literally (ζ = 2, η = 1): c = X_h^{−1/2}; the values are irrational and
  the note does not compute this case. A re-run in lit-dyncon-M3 found the qualitative findings again,
  with moved thresholds (Tree 2 with single-outcome goals: binding first pays at K = 1 instead of 3).
- Not exact on either scale: the comparison at ζ = 1.5 and the random tree with floating-point costs.

If the proposal is adopted and the note is not recomputed, its parameter table has to read η = 2, and
β_r doubled under option (b) (lit-dyncon q6).

### 4.4 The aspiration threshold for a constraint L ≥ ℓ

For ρ = 1 and a policy model that does not depend on the aspiration (plan:723–727):

- paper's scale: L(x_t) ≥ ℓ ⟺ E Σ_u γ_r^{u−t} 2^{−η P(x_u)} ≤ 2^{−ℓ} `[report lit-dima §2.1]`, which confirms
  the algebra of plan:725–726;
- normalised scale: L°(x_t) ≥ ℓ ⟺ E Σ_u γ_r^{u−t} 2^{−η P°(x_u)} ≤ 2^{−ηℓ} `[report lit-dima-D16; lit-design §5]`;
- count level: W(x_t) ≤ w, with w = 2^{−ℓ} or w = 2^{−ηℓ} `[here]`.

The evaluation metric is c(x) = (Σ_h X_h(x)^{−ξ/ζ})^{η/ξ}, a field expression under the conditions of
Section 3.1 (lit-dima §2.5). The set {v ≤ w} is a half-line on either scale, so convexity and the argument
of plan:723–727 are unaffected. For ρ ≠ 1 the constraint reads W ≤ 2^{−ηρℓ} `[here]` and is not a constraint
on an expected total, with or without the proposal (lit-dima §2.5). Recommendation of lit-dima-D16, adopted
here: state the aspiration over the generic field with a bound w; the translation from ℓ belongs to the
layer over ℝ. The gaps named in lit-dima-D7 and lit-dima-D15 (where the guarantee holds; discounting) do
not depend on the scale.

A related constant: between the per-event and the time-integral form of L the paper's scale has the
additive constant −ρ ld((1 − γ_r)/ω_r) (lit-empo-D5, verification). On the normalised scale it is
−(1/η) ld((1 − γ_r)/ω_r), for every ρ `[here]`; lit-design §5 and lit-empo-D5 state it for ρ = 1.

### 4.5 Scripts of the nested-model draft

`[report lit-namdp §1.7]`, confirmed with the remark that it uses the reading of Section 2.1.

- The scripts compute on the paper's scale: IP = ld X, PP = −ld Σ_h 2^{−ξ·IP}, y = 2^{−η·PP},
  Y(s) = y(s) + E Y(s′) with ρ = 1 and γ_h = γ_r = 1, and π_r ∝ (E Y(s′))^{−β_r}. In the names of Section 2.2,
  their y, Y and Z_r are c, W and q.
- With the labels translated, nothing is recomputed: (ζ, ξ, η) = (2, 1, 1.1) is the normalised
  (2, 2, 2.2), and β_r = 5, 10, 25 become 11, 22, 55 under option (b) `[here]`. Printed values of IP are
  divided by ζ; values and bracket widths of LP by ηρ = 2.2.
- If the scripts' numbers ξ = 1, η = 1.1 were kept as normalised parameters, the model would be a
  different one (a = 0.5, b = 1.1) and the figures would have to be recomputed `[here]`.
- Soundness of the interval chain is unaffected: the factors are positive, so every link stays monotone
  in the same direction. The refinement test and the goal shares do not involve the scales.
- Open: the policy (lit-namdp q6). With (b) or (c), Z_r = E Y(s′) is kept. With (a), Z_r = E[Y(s′)^{1/(ηρ)}]
  is still monotone in Y, so interval bounds survive, but it is no longer the one-step expectation of the
  quantity that obeys the linear recursion.
- η = 1.1 keeps the scripts in the layer over ℝ on either scale (so do the Boltzmann human policies of
  two of the scripts).

### 4.6 Plan and design document

If the proposal is adopted, these lines change: plan:169–177 (formulas); plan:188–190 and decision 7
(plan:992–994) (recipe for exact arithmetic); plan:596, 707 ("trajectory count 2^(I_h)"); plan:725–726
(threshold); plan:1287–1289 (Cor. 1); design document lines 313, 373, 400, 490 (lit-empo §3.4;
lit-design-D12; lit-dima-D16; lit-empo-D16). Unchanged in form: the "powerlessness mass" Σ_h 2^{−ξ I_h}
(plan:463, 626), the per-step term 2^{−ηP} (plan:709) and the time integral of decision 2 (plan:973).
With the layout of Section 6, plan:188–190 and decision 7 can be worded once for both cases.

## 5. What the proposal leaves open

Each point has its options and a recommended default. None of the defaults is needed to start the Lean
work (Section 6); they concern labels and wording.

### 5.1 The scale of the robot policy

Options (a), (b), (c) of Section 2.7.

**Default: (b)**, Q_r normalised like L, π_r ∝ 2^{β_r Q°_r} = q^{−β_r/(ηρ)}. Reasons:

1. (b) and (c) are the paper's policy. (a) is another policy wherever a robot action has random
   successors, and statements about π_r then fall outside the transfer of Section 2.3.
2. (b) is the option selected by the characterisation of Section 2.5: Q°_r is on the scale of L° and shifts
   by ld γ like every other level. The paper's reason for the base 2 (MT:403) stays true.
3. β_r is then rescaled in the same way as ξ and η (β_r = ηρ β₀), which is consistent in kind.

Cost: every quoted β_r is multiplied by ηρ (a factor 2 in the dynamic-consistency note, 2.2 in the
nested-model scripts). lit-empo §3.3 recommends (b) as well and leaves the choice to the user
(lit-empo q2; lit-design q2; gt-prob q2; lit-namdp q6).

### 5.2 The meaning of "1 bit" in the corollary on the last bit of power

**Count-level form** `[here]`, generalising lit-empo §3.5. Let m ≥ 1 be a natural number, x > 1 and
k ≥ 0. Let X_h(s) = x for k + 1 humans h₀, …, h_k; let X_{h₀}(s′) = 1 and X_{h_i}(s′) > 0 be arbitrary for
i = 1, …, k; let all other humans be unchanged. If k + 1 ≤ x^m, then Σ_h X_h(s)^{−m} < Σ_h X_h(s′)^{−m}, that is, P(s) > P(s′) on either
scale. Proof: the k + 1 terms at s sum to (k + 1) x^{−m} ≤ 1; those at s′ sum to 1 + Σ_{i≥1} X_{h_i}(s′)^{−m},
which exceeds 1 if k ≥ 1; if k = 0 the terms at s sum to x^{−m} < 1. The bound is sharp: if k + 1 > x^m,
large enough values X_{h_i}(s′) reverse the inequality. The proof uses only m > 0: over ℝ the statement
holds for every real m > 0 (this is used below for ξ = 1, ζ = 2, where m = ½); the exact layer states
it for natural m.

Readings of the paper's sentence "if k ≤ 2^ξ − 1, reducing one human's power from 1 bit to 0 cannot be made
up by increasing k others' powers from 1 bit each to any values" `[paper MT:342]`:

| Reading | Instance | Bound in normalised labels | "1 bit" means | Mark |
|---|---|---|---|---|
| (B) binary choice | x = 2, m = a | k ≤ 2^{ξ/ζ} − 1; power falls from 1/ζ to 0 | X_h = 2, two options for sure; this is the paper's corollary with ξ₀ = ξ/ζ | `[report lit-empo §3.5; lit-empo-D16]` |
| (U) one unit of I° | x = 2^ζ, m = a | k ≤ 2^ξ − 1, the paper's sentence word for word | X_h = 2^ζ, four options for sure if ζ = 2 | `[report lit-empo §3.5; lit-empo-D16]` |

For ζ = 2 under (B): ξ = 1 protects nobody (k ≤ 0.41), ξ = 2 gives k ≤ 1, ξ = 4 gives k ≤ 3.

**Default:** prove the count-level form once; it covers both readings on both scales. In text, present
the paper's corollary as reading (B), "a person's last binary choice", because that is the content of
the mature result (MT:340: "a person's last bit of choice"). Reading (U) is a second true instance, not
the corollary. The wording is for the user (lit-empo q3). Prop. 6(a) of the steerability note follows
the same pattern (lit-steer §4.3).

### 5.3 The name of the unit

Facts. All levels stay logarithms to base 2. On the paper's scale the four levels are on four scales
(Section 1). On the normalised scale they share one: at every level one bit is the effect of halving
every capability, and a single goal with capability C gives ld C `[here]`, from Section 2.5. One bit of
I°_h is a doubling of the ζ-norm of the capability vector, not of the effective number of goals
X_h = 2^{ζ I°_h} (lit-empo §3.5).

Options: (i) "bits" without qualification; (ii) "bits" with the scale named wherever a number is
quoted; (iii) a new unit name for the normalised scale.

**Default: (ii).** "Bits (normalised scale)" and "bits (paper's scale)" in text and tables; no unit names
in Lean, where the scale is an argument. Sentences modelled on MT:195, 269 and 391 need rewording in
framework text, for example "k goals attainable for sure give (1/ζ) ld k bits" (lit-empo §3.5).

### 5.4 Whether ξ and η keep their symbols

Facts. In the proposal ξ and η keep their place in the formulas and change their numerical meaning:
ξ = ζ ξ₀, η = ζ ξ₀ η₀ (lit-empo §3.1). Every quoted value must be translated. Plan Section 8.1, rule 5,
asks that names from the literature keep their literal meaning and that modified versions get new
names; the names draft (`stage0/drafts/names.md`) lists this as open.

Options:

- (i) Keep ξ and η as the proposal has them, read as "the coefficient of the level below, as scaled, in
  the exponent".
- (ii) Keep the paper's numerical meaning and write the normalised quantities with it `[here]`:
  P° = −(1/(ζξ₀)) ld Σ_h 2^{−ζξ₀ I°_h}, T° = −(1/(ζξ₀η₀)) ld Σ_u γ_r^{u−t} 2^{−ζξ₀η₀ P°(s_u)},
  L° = −(1/(ζξ₀η₀ρ)) ld E 2^{−ζξ₀η₀ρ T°}. Values keep their meaning; the formulas are no longer the proposal's.
- (iii) New letters for the normalised exponents.

**Default: (i)**, with two safeguards. The exact layer does not use ξ and η at all; it uses the
count-level exponents (here a, b), which mean the same on both scales. The layer over ℝ takes the scale
as an argument, so that ξ is always the coefficient of I_h in the exponent of (3) at the scale in force.
With this reading the definition of the symbol is literally the paper's and only its values are
relative to the scale; `NAMES.md` records the translation, and every quoted value states its scale. The
decision is the user's (lit-empo q1; lit-design q2).

### 5.5 Further points raised by the reports

| Point | Options | Default | Ids |
|---|---|---|---|
| Factor on T | 1/η, or none | 1/η; needed for L° = T° without uncertainty and T° = P° on one state | lit-empo §3.6, q1; lit-design-M4 |
| Meaning of ρ | ρ stays the exponent on the discounted sum (count-level r), as 1/(ηρ) implies; or ρ̃ = ηρ in analogy with ξ and η, L° = −(1/ρ̃) ld E 2^{−ρ̃ T°} | as the proposal has it; then the Bellman case stays ρ = 1 (it would be ρ̃ = η) | lit-empo §3.6; lit-dyncon §4.2 |
| Symbols of the quantities | the paper's symbols for the normalised quantities; or a mark on one of the two | the scale is stated once per document; a mark only where both occur; fix in `NAMES.md` | plan Section 8.1, rule 5; lit-empo q1 |
| Attainment steerability S_r⁺, S_R⁺, form (a) | factor 1/ζ′₊, or as in the note | the factor, so that "prefactor = 1/exponent" holds once for both strands | lit-steer §4.3, q5; lit-steer-D14 |
| Restating the notes | recompute with the old numbers as new labels; or translate the labels | translate: η = 2 in the dynamic-consistency note, ξ ∈ {2, 4, 8, 16} in the trajectory-power note, (2, 2, 2.2) in the scripts | lit-dyncon q6; lit-traj (verification, questions); lit-namdp §1.7 |
| Adoption | adopt as a convention of the framework; or keep the paper's scale throughout | open; the paper itself stays as it is; Section 6 makes the library independent of the answer | gt-prob-D1, verification |

## 6. Recommendation for the Lean layers

In short: one exact layer on count-level quantities with natural exponents, and one layer over ℝ in
which the paper's logarithmic quantities carry the paper's constant λ as a scale argument. This is the
layout proposed in lit-design §5, lit-dyncon §4.7, gt-prob-D1 and lit-empo-D15 and recorded as C23 of the
design brief; the scale argument and the theorem lists are worked out `[here]`. The sketches below are
not compiled and all names are placeholders.

### 6.1 Layer E: exact, over the generic ordered field K

Data: the exponents z, a, b, r, n : ℕ (on C, on X_h⁻¹, on Y, on the discounted sum, on q⁻¹). Capabilities
come from the linear core (equation (1) is a linear metric; X_h is a pointwise non-linear aggregate of
them, lit-empo-D6).

```
powerCount   z C h s      := ∑ g, C h g s ^ z                       -- X_h
lackSum      a X s        := ∑ h, (X h s ^ a)⁻¹                     -- Y
stepCost     b Y s        := Y s ^ b                                -- c
longCost     (r = 1)      := the solution of  W = c + γ_r • K_π W   -- instance of V = c + KV
longCostMoment r          := M_r of the moment recursion (Section 3.1)
actionCost   W s a_r      := ∑ s', K s a_r s' * W s'                -- q
powerLawPolicy n q s a_r  := (q s a_r ^ n)⁻¹ / ∑ a', (q s a' ^ n)⁻¹
argminPolicy q s          := uniform on the minimisers of q         -- β_r = ∞
```

Laws are separate hypotheses (brief F8): 0 ≤ C ≤ 1; coverage (then X_h ≥ 1) or X_h > 0; positive
exponents.

Theorems, all over K `[here]`:

- E1 Positivity: X_h, Y, c, W, q > 0; the policy is a distribution.
- E2 Monotonicity: X_h rises with each C; Y falls with each X_h; c rises with Y; for a fixed kernel W
  rises with c (the monotonicity lemma of the linear core).
- E3 Homogeneity (delay): C ↦ γC gives X_h ↦ γ^z X_h, Y ↦ γ^{−za} Y, c ↦ γ^{−zab} c, and W, q are multiplied
  by γ^{−zabr}; the policy is unchanged.
- E4 One human: c = (X_h^{ab})⁻¹.
- E5 Bounds: (min_h X_h)^{−a} ≤ Y ≤ #ℋ · (min_h X_h)^{−a}.
- E6 The count-level form of Cor. 1 with its sharpness (Section 5.2).
- E7 The Bellman equation for r = 1 and the moment recursion for r ≥ 2.
- E8 The one-sided aspiration W(x) ≤ w (Section 4.4).
- E9 Transfer: every definition commutes with embeddings of ordered fields (plan Section 8.1,
  principle 4), so values computed over ℚ hold in every K.

Steerability fits the same pattern with natural κ and j: 1 + D_r = 1 + Σ_c ((q(c)^κ)⁻¹ − 1) and
Σ_r (1 + D_r)^j (Section 4.2).

### 6.2 Layer R: over ℝ, with a scale

First the count-level quantities with real exponents (`Real.rpow`), so that non-natural parameters such
as η = 1.1 have a home. Then the logarithmic quantities:

```
structure Params where ζ ξ η ρ β : ℝ                     -- 1 < ζ and 0 < ξ, η, ρ, β as hypotheses
structure Scale  where lamI lamP lamT lamL lamQ : ℝ      -- the paper's λ, one per level; positive
def Scale.paper : Scale := ⟨1, 1, 1, 1, 1⟩
def Scale.normalised (θ : Params) : Scale :=
  ⟨1/θ.ζ, 1/θ.ξ, 1/θ.η, 1/(θ.η*θ.ρ), 1/(θ.η*θ.ρ)⟩

I σ θ h s     :=  σ.lamI * logb 2 (∑ g, C h g s ^ θ.ζ)
P σ θ s       := -σ.lamP * logb 2 (∑ h, 2 ^ (-θ.ξ * I σ θ h s))
T σ θ path    := -σ.lamT * logb 2 (∑ u, γ_r ^ u * 2 ^ (-θ.η * P σ θ (path u)))
L σ θ s       := -σ.lamL * logb 2 (E_s  ((∑ u, γ_r ^ u * 2 ^ (-θ.η * P σ θ (s_u))) ^ θ.ρ))
Q σ θ s a_r   := -σ.lamQ * logb 2 (E_{s, a_r} (2 ^ (-(L σ θ s') / σ.lamL)))
π_r σ θ s a_r  ∝  2 ^ (θ.β * Q σ θ s a_r)
```

These are equations (2)–(5) and the paper's T and Q_r with the constant λ of Props 2, 4, 5, 6 written
out (Section 2.5). `Scale.paper` gives the paper's equations word for word. `Scale.normalised θ` gives
Section 2.1 with policy option (b); option (c) is the same with `lamQ := 1`; option (a) is not an
instance.

Theorems `[here]`:

- R1 Count form, for X_h > 0: I = lamI · ld X_h with z = ζ; P = −lamP · ld Y with a = ξ · lamI;
  T = −lamT · ld Z with b = η · lamP; L = −lamL · ld W with r = ρ; Q = −lamQ · ld q; π_r ∝ q^{−β · lamQ}.
- R2 Cast: for natural exponents the real count-level quantities are the casts of Layer E
  (`Real.rpow_natCast`).
- R3 Rescaling: each quantity at (σ, θ) is λ times the quantity at (`Scale.paper`, θ′) with
  θ′ = (ζ, ξ · lamI, η · lamP, ρ, β · lamQ), and the policies are equal. Section 2.3 is the instance
  σ = `Scale.normalised θ`.
- R4 Order: I σ θ h s ≤ I σ θ h s′ ↔ X_h(s) ≤ X_h(s′); P ≤ ↔ Y ≥; T ≤ ↔ Z ≥; L ≤ ↔ W ≥;
  L σ θ s ≥ ℓ ↔ W(s) ≤ 2^{−ℓ/lamL}. Through R1 and R4 each theorem of Layer E has its corollary on the
  paper's scale and on the normalised scale without a second proof.
- R5 At `Scale.paper`: equations (2), (3), (4), (7), (5); P = ξ I_h for one human; the shifts ζ ld γ,
  ξζ ld γ, …; Cor. 1 with k ≤ 2^ξ − 1.
- R6 At `Scale.normalised θ`: the rows of Section 2.4; every level shifts by ld γ; and the uniqueness
  statement of Section 2.5.

Mathlib has what R1–R4 need: `Real.logb`, `Real.rpow_natCast`, `Real.rpow_logb`,
`Real.logb_rpow_eq_mul_logb_of_pos`, `Real.logb_le_logb`, `Real.logb_lt_logb_iff`, `Real.rpow_mul`,
`Real.rpow_neg` (names found by text search in the pinned Mathlib; nothing was compiled).

### 6.3 Why this layout, and cautions

- The decisions of Section 5 touch no definition and no proof of Layer E. They select an instance of
  `Scale` and words in text. Adopting or dropping the proposal later costs no proof.
- The paper's equations stay provable word for word, as the maturity of the paper requires.
- Exact examples are stated once with natural (z, a, b, r, n) and are read on either scale through R1–R4.
- A free λ per level is what the paper's propositions state, so task 3.8 can quote them literally; the
  two conventions inside the steerability note are instances as well.
- ξ and η occur only in Layer R. The exponents a and b of Layer E need names in `NAMES.md`, and so do
  the count-level quantities (X_h clashes with the state type X, W with the weight function of the
  trajectory-power note: lit-traj-D20).
- In Lean `Real.logb 2 0 = 0` and `0⁻¹ = 0`. R1 and R4 therefore need X_h > 0 as an explicit hypothesis
  (coverage, or positivity where (G1) fails as in Props 3, 7, 8 of the paper: lit-empo-D2).
- plan:188–190 and decision 7 can then read: "the generic-field layer uses natural exponents on
  count-level quantities; logarithms, prefactors and the parameters ξ, η, β_r live in the layer over ℝ".
- Nothing here was compiled. The layout is a proposal for the trial definitions of Stage 2.

## 7. Checks made for this note, and what is not settled

**Checks** (own scripts, kept outside the literature directory; no source file was changed; no Lean).

- A random finite acyclic game form with two humans, simultaneous moves, goal-conditioned human
  policies and capabilities that depend on the robot's policy. Section 2.3 for real exponents: largest
  deviation 3·10⁻¹⁶ over all states, also for L° computed from T° path by path. Option (b) with
  β_r = ηρ β₀ reproduces the paper's policy (6·10⁻¹⁷); option (a) does not (0.011).
- The rows of Section 2.4, the shifts of Sections 1 and 2.5 and the rescaling for a general λ.
- Exact arithmetic over ℚ on a small model: the Bellman equation for r = 1, the moment recursion for
  r = 2, 3 and the argmin policy hold as equalities of fractions.
- The count-level form of Cor. 1 with its sharpness, for m ∈ {1, 2, 3}, x ∈ {3/2, 2, 4}, k ≤ 11.
- Trajectory-power note: with the functions of the note's example script (n = 20) the count-level
  ordering was recomputed for a ∈ {½, 1, 2, 4, 8}: one human for a ≤ 1, equal split for a ≥ 2. This
  agrees with lit-traj §3.3 and its verification.
- Paper lines read for this note: MT:130–420; AP:246–412, 486–500, 562–587. The scripts' formulas were
  read at `empo_sg.py` 1–31 and at the lines that compute IP, PP, Y and π_r.

**Taken from the reports without a further check:** the changed constants in the steerability note
(Section 4.2, item 3); the re-runs of the dynamic-consistency script (Section 4.3); the unchanged parts
of the trajectory-power note; the plan and design-document line numbers of Section 4.6 other than
plan:160–190, 718–727, 988–994, 1284–1290.

**Not settled.**

1. Whether the proposal is adopted, and the five points of Section 5 that only the user can decide: the
   factor on T, the policy option, the wording of Cor. 1, the unit and the symbols.
2. Whether attainment steerability follows (Section 4.2) and whether the notes are restated (Section 5.5).
3. Necessity of the natural-exponent conditions is shown here for rational exponents only. For irrational
   exponents it was not examined; the Lean layers do not need it.
4. The moment recursion, the uniqueness statement of Section 2.5 and the theorem lists E1–E9 and R1–R6
   are this note's; they were checked numerically where stated, not proved in Lean.
5. The open question about the proof of the paper's Prop. 10 (lit-empo q6) is independent of the scale
   and stays open.

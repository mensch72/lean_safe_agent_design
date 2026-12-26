# Phase A: the proofs of the findings of the levels C and I, and `FirstTheoremIP7S`

Draft of 15 December 2026, written before any proof (plan rule 35), for plan task 3.8, Phase A,
step (d): the specification of the proofs of the statements of the levels C and I in
`Trial/Power/Axioms/Findings.lean` that are still `sorry` or `def … : Prop`, and of
`FirstTheoremIP7S` (then in `Trial/Power/Axioms/FirstTheorems.lean`, ruling 97; proved in step
U14 and moved to `SafeAgents/Power/Axioms/FirstIP7S.lean`). The statements of the
levels P, T and L are left out (Section 9). Frame: rulings 46, 82 to 85, 96 and 97; plan rules 8a,
35, 37 and 39. Status marks, words and the names of the realisation lemmas (R1 to R4, `GACSim`,
V1 to V5, `γ_C = gacGap C`, `V₀ = [0, γ_C] ∪ {1}`) and of the steps F1 to F7, R0 to R3, T1 to T7
are those of `notes/phase-a-gac-ip.md`. This note puts no Lean file into the repository; nothing
in it was compiled.

**Notation.** `Φ(m)` is the power of a realised profile `m` (well defined under (I1a)). `1ᵏ` is
`k` entries 1, `k • m` is `k` copies of `m`, `c m` is `m` scaled by `c`, `+` is the sum of
multisets. "(I2a) monotone" is its first part, `IPIncreasing`; "(I2a) continuous" its second.
`Q1` is `QuasiArithRepSeq`. On the Round domain over ℝ, (C2a), (C3) and (C5a) give
`0 < γ_C < 1` (`gacGap_pos`, `gacGap_lt_one`); below `γ = γ_C` and `S = [0, γ]`.

## 1. Results in brief

| Statement | Status | Hypotheses used |
|---|---|---|
| `ConflictI7Coverage` | holds [proved in Lean, U8] | C2a, C3w, C4a, I1a, I2a, I7o |
| `ConflictI7CoverageArch` | holds [proved in Lean, U8]; docstring repaired | C1a, C2a, C3w, I1a, I2a, I7o |
| `ConflictC3I7` | holds [proved in Lean, U8] | `ConflictI7Coverage`; C3 ⇒ C3w |
| `ConflictC3I7Absorbing` | holds with Q1 [proved in Lean, U16, U17]; Q1 added (Section 8, point 2) | Q1, C2a to C5a, I1a to I4a, I7o |
| `FindingI6eEmpty` | holds [proved in Lean, U7] | C3w |
| `FindingIPPowerCounter` | holds [proved in Lean, U10] | `PaperCSatisfies` |
| `PaperISatisfies` | holds [proved in Lean, U10] | `PaperCSatisfies` |
| `PaperIFails` | holds [proved in Lean, U11] | `PaperCSatisfies`, `ConflictI7Coverage` |
| `PaperIFailsI6n` | holds [proved in Lean, U10] | `PaperCSatisfies` |
| `PaperICorrected` | holds [proved in Lean, U10] | `PaperCSatisfies` |
| `FindingC1aFromC4a` | holds [proved in Lean, U9] | C2a, C3w, C4a |
| `FirstTheoremIP7S` | holds [proved in Lean, U14] | Q1, C2a to C5a, I1a to I4a, I7-S |

"Holds" means holds as stated. In the conflicts of the first two rows only the monotone part of
(I2a) is used; (I4a), and for the second row `[Archimedean K]`, are not used. "C2a to C5a" are
(C2a), (C3), (C4a), (C5a); (C1a) is used by the second row only, (C6a) by none. No statement
is false, and `FirstTheoremIP7S` does not hold emptily (Section 6). For review (rule 37): the
docstring of `ConflictI7CoverageArch` (Section 2.4), the missing hypothesis of
`ConflictC3I7Absorbing` (Section 2.6), and the route of `FirstTheoremIP7S`, which differs from
its docstring's sketch (Section 6). All three are settled: points 1 and 2 of Section 8 are
applied, and since step U14 the docstring of `FirstTheoremIP7S` gives the route of Section 6.
The marks "[proved in Lean, U…]" give the step of Section 7 that proved a statement; the headings
of Sections 2 to 6 keep the marks of the arguments by hand, written before any proof.

## 2. The conflicts of (I7) under coverage

### 2.1 Two-state models

**The models** [by hand]. Over a linearly ordered field `K`: one human, one action for the robot
and one for the human, states `s` and `t`; `s` moves to `t` surely, `t` is terminal, ranks 1 and
0, every believed behaviour `pure [()]`, as in R1 (`succModel`). Goals: `A` has `{s, t}`; `B` has
`{s}` and `{t}`; `X` has `{s, t}` and `{t}`. Each lies in the Round domain (coverage holds), is
one-shot at `s` (`OneShotAt`: horizon 1 at `s`, 0 at `t`), and from `s` the law of the
trajectories is the point mass at `[t]`. In a product `M × M′` of two of them (`RoundModel.prod`,
`prodPolicy`) the pair `(s, s)` moves surely to `(t, t)`, which is terminal; a pair goal is
attained where both of its goals are. The products lie in the Round domain by `prod_wf`, proved
in `SafeAgents/Models/Domains/Operations.lean` (step U1 of Section 7).

**The profiles** [by hand], at `s` and at `(s, s)`, under (C2a) and (C3w). A goal that contains
the state has capability 1 ((C3w), first part); a pair goal in which neither `(s, s)` nor
`(t, t)` lies has 0 ((C2a)); a goal attained at the next state has a capability `≠ 0` ((C2a);
probability 1).

| Model | Goals | Profile |
|---|---|---|
| `B` | `{s}`, `{t}` | `{1, c_B}` |
| `X` | `{s, t}`, `{t}` | `{1, c_X}` |
| `B × B` | `({s}, {s})`, `({s}, {t})`, `({t}, {s})`, `({t}, {t})` | `{1, 0, 0, d}` |
| `B × X` | `({s}, {s, t})`, `({s}, {t})`, `({t}, {s, t})`, `({t}, {t})` | `{1, 0, e, d′}` |

with `c_B, c_X, d, d′, e ≠ 0`.

**Two equalities**, `c_B = c_X` and `d = d′`, follow from either reading of (C1) or (C4):
- (C4a): each of `c_B`, `c_X`, `d`, `d′`, `e` is the capability at a state outside its goal that is
  not terminal, where the law of the capability at the next state is the point mass at 1 (the
  next state lies in the goal). So all five are one value (over ℝ, `gacCurve C 1 = γ_C`).
- (C1a): `B` and `X` have the same states, their goals `{t}` the same target and the same law of
  the trajectories from `s`, so `c_B = c_X`; `B × B` and `B × X` have the same states, the goals
  `({t}, {t})` the same target `{(t, t)}` and the same law from `(s, s)`, so `d = d′`.

### 2.2 The core argument

**Lemma (core)** [by hand]. No `C`, `I` on `roundDomain K` satisfy (C2a), (C3w), (I1a), (I2a)
monotone and (I7o) with `c_B = c_X` and `d = d′`. Proof: by (I1a), `Φ(B) = Φ(X)`, since the two
profiles agree. By (I7o) at `(s, s)`, `Φ{1, 0, 0, d} = 2 Φ(B) = Φ(B) + Φ(X) = Φ{1, 0, e, d}`. The
two profiles are `0 ::ₘ r` and `e ::ₘ r` with `r = {1, 0, d}` and `e ≠ 0`; (I2a) monotone makes
their powers differ, whichever the sign of `e`.

### 2.3 `ConflictI7Coverage`: holds as stated [by hand]

(C4a) gives the two equalities, and the core lemma applies. The docstring's argument is also
correct [by hand]: `A × A` has the profile `{1}`, so (I7o) gives `Φ{1} = 0`; `B × B` has
`{1, 0, 0, c}`, and `B` with two goals of empty sets added (capability 0 by (C2a); the old goals
keep `c` by (C4a)) has the same profile, so (I1a) and (I4a) twice give `Φ{1, 0, 0, c} = Φ(B)`,
and (I7o) gives `Φ{1, c} = 0`; `A` with one empty goal gives `Φ{1, 0} = 0`; `c ≠ 0` then
contradicts (I2a) monotone. The core lemma does without `A`, (I4a) and the continuity part of
(I2a), and serves both conflicts; the Lean proof should take it. The statement need not change.

### 2.4 `ConflictI7CoverageArch`: holds as stated [by hand]; its docstring's argument is incomplete

(C1a) gives the two equalities, and the core lemma applies; `[Archimedean K]` and (I4a) are not
used. The docstring's argument ends with `n Φ(1, c) ≤ Φ(1, 1)` for all `n` and `Φ(1, c) > 0`.
Since `Φ(1, 0) = Φ(1) = 0` (by `A × A` and (I4a)), `Φ(1, c) > 0` holds exactly when `c > 0`, and
(C1a), (C2a) and (C3w) do not give `c > 0`: the capability that is 1 in the goal and minus the
probability of reaching the goal elsewhere satisfies all three [by hand]. For `c < 0` the
inequality says nothing. For review (rule 37): the statement need not change; the docstring
should give the argument of Section 2.2 (Section 8, point 1).

### 2.5 `ConflictC3I7`: holds as stated [by hand]

`ReadingRelationsC` gives (C3) ⇒ (C3w), and `ConflictI7Coverage ℝ` applies to (C2a), (C3w),
(C4a), (I1a), (I2a), (I4a) and (I7o). Not used: (C1a), (C5a), (C6a), (CM), (I3a), (I5a), (I6a),
and the strict part of (C3).

### 2.6 `ConflictC3I7Absorbing`: true with Q1 [a sketch]

On `absorbingDomain ℝ` (`WF` and `GoalsAbsorbing`) the model `B` is excluded (its goal `{s}` is
left), and the conflict of Section 2.2 does not arise [a sketch]: `paperC 1` with `ld ∑ C`
satisfies (C2a), (C3w), (C4a), (I1a), (I2a), (I4a) and (I7o) there, since at a one-shot pair both
components stop after one step, an absorbing goal is attained if and only if the next state lies
in it, and so the profile of the product is the multiset of the products `c c′`, with
`∑ c c′ = (∑ c) (∑ c′)`. With the strict part of (C3) the conflict returns:

1. The proof of Section 6 runs on the absorbing domain with (I7o) and the models `A_K` (`s → t`,
   `K` goals `{s, t}`, one-shot at `s`) in place of (I7-S) and R4: `R3 × A_K` at `(root, s)` has
   the profile `K • m` (a pair goal `(g, j)` is attained where `g` is), and `A_J × A_K` has
   `1^(JK)`. R1 to R4, `A_K` and `X` have absorbing goals. So `Φ(m) = F(∑ f(m))` with `f`, `F` as
   in `IPSeparable`.
2. `X × X` at `(s, s)` has the profile `{1, γ, γ, γ}`: the pair goals other than
   `({s, t}, {s, t})` are attained at `(t, t)` surely, so their capability is `gacCurve C 1 = γ`
   by (C4a). With `α = f 1` and `β = f γ`, (I7o) gives `F(α + 3β) = 2 F(α + β)`.
3. `R3 × A_K` and step 1 give `F(K X) = F(X) + F(K α)` for the realised sums `X ≥ α`, which fill
   `[α, ∞)` (`exists_list_sum_eq`). So `L(y) = F(α y)` on `[1, ∞)` has `L(1) = 0` and
   `L(K y) = L(y) + L(K)`; rational multipliers and continuity give `L(u v) = L(u) + L(v)` for
   `u, v ≥ 1` (step 3 of F4, before `AdditiveOuter` is used).
4. With `r = β / α`: `L(1 + 3r) = 2 L(1 + r) = L((1 + r)²)`, so `1 + 3r = (1 + r)²` and
   `r ∈ {0, 1}`. But `0 < γ < 1` (strict (C3)), `f` strictly increasing and `f 0 = 0` give
   `0 < r < 1`.

Used: Q1, (C2a), (C3) with its strict part, (C4a), (C5a), (I1a) to (I4a), (I7o). Not used: (C1a),
(C6a), (CM), (I5a), (I6a). Whether the statement holds without Q1 is open. For review (rule 8a):
the only argument found uses Q1, which the statement names since (Section 8, point 2). Lean:
the realisation lemmas (R1 to R3, `GACSim`, V1 to V5) are stated on `roundDomain ℝ`; this proof
needs them on a part of it that contains R1 to R4, `A_K`, `X` and their products, with the axioms
on that part, and `prod_stepLaw` for `R3 × A_K` (steps U16 and U17; proved by a transfer to the
Round domain instead, Section 7).

## 3. `FindingI6eEmpty`: holds as stated [by hand]

Let `0 < γ < 1`, and let `m` and `γ m` be realised. By `FindingProfileHasOne` the profile `γ m`
has an entry `1 = γ x` with `x ∈ m`, and `x ≤ 1` since `m` is realised; so `γ x ≤ γ < 1`, a
contradiction. The premises of (I6e) never hold together. Uses (C3w); about 20 lines beside
`FindingI6aEmpty`.

## 4. The EMPO paper's individual power and the counter-model `I′`

### 4.1 A lemma for `ldSumIP`

**Lemma (sum form)** [by hand]. Let `C` satisfy (C2a), (C3), (C4a) and (C5a) on the Round domain,
and `φ` be continuous and strictly increasing on `[0, 1]` with `φ 0 = 0`; let
`I = ldSumIP C φ`. Then (a) `I` satisfies (I1a) to (I4a); (b) if `φ` is strictly convex on
`[0, 1]`, `I` satisfies (I5a); (c) if `φ 1 = 1`, `I` satisfies (I7-S).

Proof. By `LemmaV4` every realised profile is `1 ::ₘ m′` with `m′` on `V₀ ⊆ [0, 1]`, so `∑ φ` is
at least `φ 1 > 0`. (I1a): `I` is `ld ∑ φ` of the profile. (I2a): `ld` is strictly increasing on
`(0, ∞)`; profiles within `δ` (`NearProfile`) have sums within `|m| η` (uniform continuity of `φ`
on `[0, 1]`), and `ld` is uniformly continuous on `[φ 1, ∞)`. (I3a): the common entry `z` adds
`φ z` to both sums. (I4a): `GACSim.addGoal` keeps the old capabilities, (C2a) gives 0 for the new
goal, and `φ 0 = 0`. (b): for `x < y`, `δ > 0` with `x − δ`, `y + δ ∈ [0, 1]`, `x` and `y` are
convex combinations of `x − δ` and `y + δ` with the weights `(λ, 1 − λ)` and `(1 − λ, λ)`, so
strict convexity gives `φ x + φ y < φ (x − δ) + φ (y + δ)`. (c): by `LemmaV5` the profile of the
product with a static component is `k • m` and entries 0, `k` the number of the goals that contain
the static state; the static component's own sum is `k` (as `convexCounter_sum_static`, with `φ`
in place of the inner function); and `ld (k X) = ld k + ld X`.

Reuse: the inline proofs in `FindingIP4SConvexCounter` (step T4) and the private helpers of
`Trial/Power/Axioms/Counters.lean` that it uses: `convexCounterIP_sumForm`, `convexCounter_ipAt`,
`convexCounter_mem_Icc`, `convexCounter_sum_near`, `convexCounter_sum_static`. They are stated for
the inner function of T4; the lemma states them for any `φ`, so they are to be made public and
generalised, and T4 may then use the lemma. Done in step U6 (Section 7): they are
`sumForm_ldSumIP`, `sumForm_ipAt`, `sumForm_mem_Icc`, `sumForm_sum_near` and
`sumForm_sum_static` in `Trial/Power/Axioms/SumForm.lean`.

### 4.2 `PaperISatisfies`: holds as stated [by hand]

The lemma with `C = paperC γh` (`PaperCSatisfies`, `0 < γh < 1`) and `φ x = x^ζ`, `ζ > 1`:
continuous and strictly increasing on `[0, 1]`, `0^ζ = 0`, and strictly convex on `[0, ∞)`
(Mathlib's `strictConvexOn_rpow`). As the docstring says, (I6a) is `FindingI6aEmpty`.

### 4.3 `FindingIPPowerCounter`: holds as stated [by hand]

`counterI (1/2) = ldSumIP (paperC (1/2)) φ` with `φ x = x + x²`, continuous, strictly increasing
and strictly convex on `[0, 1]`, `φ 0 = 0`. (I1a) to (I5a): the lemma, parts (a) and (b) (or
directly, `φ (x − δ) + φ (y + δ) − φ x − φ y = 2δ (y − x) + 2δ² > 0`). (I6a): `FindingI6aEmpty`
with (C3) ⇒ (C3w). Not of the power form: `gacCurve (paperC γh) q = γh q`, so `γ_C = 1/2`, and by
`LemmaV4` (R3) the docstring's profiles are realised: `P₁ = {1, 9/25, 0}`, `P₂ = {1, 1/5, 1/5}`,
`P₃ = {1, 9/50, 0}`, `P₄ = {1, 1/10, 1/10}` (the branches of R3 have `q = 18/25, 2/5, 9/25, 1/5`).
Their sums of `φ` are `2 + 306/625 > 2 + 300/625` and `2 + 531/2500 < 2 + 550/2500`, so
`Φ(P₁) > Φ(P₂)` and `Φ(P₃) < Φ(P₄)`. Under `IPSumForm` with `α x^ζ` and `F` strictly increasing
on `(0, ∞)` the first gives `(9/25)^ζ > 2 (1/5)^ζ`, the second `(9/50)^ζ < 2 (1/10)^ζ`; divided
by `(1/5)^ζ` and by `(1/10)^ζ`, both compare `(9/5)^ζ` with 2, a contradiction for every `ζ`.

### 4.4 `PaperIFails`: holds as stated [by hand]

Not (I1b): R4 with one and with two goals (`staticModel ℝ 1 1`, `staticModel ℝ 1 2`) realise
`{1}` and `{1, 1}` with powers `ld 1 = 0` and `ld 2 = 1`, and `2 • {1} = 1 • {1, 1}`. Not (I7o):
`ConflictI7Coverage ℝ` with (C2a), (C3) ⇒ (C3w), (C4a) from `PaperCSatisfies` and (I1a), (I2a),
(I4a) from `PaperISatisfies`. The docstring's direct argument is also correct (in `B` the power
is `ld(1 + γh^ζ)`, and in `B × B`, profile `{1, 0, 0, γh}`, the same, not twice it, since
`γh^ζ > 0`); the corollary needs no computation in the product beyond Section 2.

### 4.5 `PaperIFailsI6n`: holds as stated [by hand]

With the docstring's pairs: `k = 2`, `x = ∅`, and `k′ = 1`, `x′ = N • {a}` with `N a^ζ = 6/5` and
`a ≤ γh` (any `N ≥ 6 / (5 γh^ζ)`), so `a < 1`; and `γ = 2^(−1/ζ)`, so `(γ a)^ζ = a^ζ / 2`. The
four profiles `{1, 1}`, `{1} + x′`, `{1, 1}`, `{1} + γ x′` are realised (R3; the entries lie in
`[0, γh] = S`). Powers: `ld 2 = 1 < ld 2.2`, but `ld 2 = 1 > ld 1.6`; so (I6n) fails.

### 4.6 `PaperICorrected`: holds as stated [by hand]

(I7-S): part (c) of the lemma (`1^ζ = 1`). (I6-E), random version: by `capProfile_paperC_gadget`,
at the new state `inr 0` of the gadget with `0 < p`, `0 ≤ q`, `p + q ≤ 1` before `s₂` the profile
is `c m + {1, γh q, γh (1 − p − q)}`, with `c = γh (p + γh q) > 0` and `m` the profile at `s₂`.
Since `(c x)^ζ = c^ζ x^ζ` for `x ≥ 0` (`paperC_nonneg`), the sum is
`1 + (γh q)^ζ + (γh (1 − p − q))^ζ + c^ζ S` with `S = ∑ x^ζ` over `m`, strictly increasing in
`S`. `I(s₂) < I(s₂′)` means `S < S′` (`ld` strictly increasing, sums at least 1), so the powers at
the two new states are ordered alike; the two models may differ, as (I6-E) allows, and
`gadget_adm` puts the models with the gadget in the domain. (I-RK): `AxiomI6ERandom.irk`.

## 5. `FindingC1aFromC4a`: holds [by hand]

Over a linearly ordered field `K`. It is a `def` (a sketch); the proof is to be a theorem beside
it (as `firstTheoremGAC` beside `FirstTheoremGAC`), moved to the library with it. Let `M₁`, `M₂`
have the same states, goals `g₁`, `g₂` with the same target `t`, and `s` with the same law of the
trajectories `R₁(s) = R₂(s)` (as `toFinsupp`), under `πᵢ` and `Mᵢ.cond hᵢ gᵢ`. By induction on
`M₁.rank s`, for all `s`:

1. If `t s`: both capabilities are 1 ((C3w), first part).
2. Otherwise, if `s` is terminal in `M₁`: `R₁(s)` is the point mass at `[]`. Were `s` not terminal
   in `M₂`, `R₂(s)` would be a probability on non-empty lists (the step law of a well-formed model
   under a policy and a joint law is a probability). So `s` is terminal in both, the probability
   of reaching `t` is 0 in both (`reachProb_terminal`), and both capabilities are 0 ((C2a)).
3. Otherwise `s` is terminal in neither, and `R(s)` is the law of `y :: rest` with `y` drawn from
   the step law and `rest` from `R(y)` (`restLawAux_eq_restLaw`, `expect_restLaw_step`). The
   image under the head gives equal step laws; the weight of `y :: rest` is
   `step(y) · R(y)(rest)`, so `R₁(y) = R₂(y)` at every `y` the step law charges. There
   `M₁.rank y < M₁.rank s` (`stepLaw_rank_lt`), so the induction gives equal capabilities at those
   `y`, the laws of the capability at the next state (`valueLaw`) agree, and (C4a) gives equal
   capabilities at `s` (the premises of `GACStep` hold: `s` lies outside the goal and is not
   terminal).

Uses (C2a), (C3w) (first part) and (C4a). Reuse: the lemmas on the law of the trajectories in
`SafeAgents/Power/Axioms/PaperC.lean` (`rank_pos`, `restLaw_isProb`, `restLawAux_succ`,
`restLawAux_eq_restLaw`, `expect_restLaw_step`); they name no paper object, are stated over ℝ and
are needed over `K`, with a lemma for the conditioning (step U3).

## 6. `FirstTheoremIP7S`: holds as stated [by hand]

Hypotheses used: Q1, (C2a), (C3), (C4a), (C5a) (through V1 to V5 and `γ`), (I1a), (I2a), (I3a),
(I4a), (I7-S); not used: (C1a), (C6a). Fix `C`, `I` with these.

**P1. Profiles.** By `LemmaV4` the realised profiles are exactly `1ᵏ + x` with `k ≥ 1` and `x` a
multiset on `S`; `Φ` is well defined on them by (I1a).

**P2. Zeros.** `Φ(0 ::ₘ m) = Φ(m)`: realise `m` by R3 and add a goal with the empty set (`addGoal`
with `t ≡ false`, `σ = M.joint`; in the domain by `addGoal_wf`); the old capabilities stay
(`GACSim.addGoal`), the new one is 0 ((C2a)), and (I4a) keeps the power. This is (I4b) on realised
profiles; with it profiles are padded with zeros.

**P3. Level one.** There are `f`, continuous and strictly increasing on `S` with `f 0 = 0`, and
`F₁`, continuous and strictly increasing on `[0, ∞)`, with `Φ({1} + x) = F₁(∑ f(x))` for every
multiset `x` on `S`.
- For `n ≥ 3` let `Φₙ(x) = Φ({1} + x)` for `x ∈ Sⁿ` (realised, P1). It is continuous on `Sⁿ`
  ((I2a) continuous: points within `δ` in each entry give `NearProfile δ`), strictly increasing in
  each entry ((I2a) monotone, `r = {1} +` the other entries) and independent in each entry ((I3a)
  with `z = a`, `z′ = b`, `r₁ = {1} +` the other entries of `x`, `r₂` likewise for `y`; the sizes
  agree). Q1 gives `fₙ,ᵢ` and `Fₙ`.
- Symmetrise: `Φₙ` is symmetric and `Fₙ` is injective on the image, so
  `∑ᵢ fₙ,ᵢ(x_{σ i}) = ∑ᵢ fₙ,ᵢ(xᵢ)` for the cyclic shifts `σ`; then `f̄ₙ = (1/n) ∑ᵢ fₙ,ᵢ` has
  `∑ᵢ f̄ₙ(xᵢ) = ∑ᵢ fₙ,ᵢ(xᵢ)`, the same image and the same `Fₙ`. Subtracting `f̄ₙ(0)` (and shifting
  `Fₙ`) gives `f̄ₙ(0) = 0`.
- Glue the sizes: for `x, y, z ∈ S`, `f̄₃ x + f̄₃ y = 2 f̄₃ z` if and only if
  `Φ{1, x, y, 0} = Φ{1, z, z, 0}`, if and only if (P2) the same holds with `n − 3` more zeros, if
  and only if `f̄ₙ x + f̄ₙ y = 2 f̄ₙ z`. The uniqueness lemma (step U4: the private
  `ip34E_mul_of_pairs` of `Trial/Power/Axioms/FirstIP34E.lean` with any `g` in place of
  `f (c ·)`) gives `f̄ₙ = aₙ f̄₃` on `S`, `aₙ > 0`. Put `f = f̄₃` and rescale `Fₙ`. For `n < n′`
  and `u` a sum of `n` values of `f`, padding with zeros gives `Fₙ(u) = Fₙ′(u)`; the images are
  `[0, n f(γ)]`; so the `Fₙ` are one `F₁` on `[0, ∞)`, continuous and strictly increasing.
  Profiles with fewer than 3 entries besides the 1 are padded with zeros.

**P4. Equality under replacement.** If `r₁`, `r₂` have the same size and `z ::ₘ r₁`, `z ::ₘ r₂`,
`z′ ::ₘ r₁`, `z′ ::ₘ r₂` are realised, then `Φ(z ::ₘ r₁) = Φ(z ::ₘ r₂)` implies
`Φ(z′ ::ₘ r₁) = Φ(z′ ::ₘ r₂)`: (I3a) in both orders. Sizes are matched by zeros (P2).

**P5. The levels.** Let `ψ(k) = Φ(1ᵏ)`. (I7-S) at the product of R3 for `m` with R4 with `k`
goals, whose profile is `k • m` (`LemmaV5`; every goal of R4 contains its state), gives
`Φ(k • m) = Φ(m) + ψ(k)` for every realised `m` and `k ≥ 1`. So `ψ(1) = 0`,
`ψ(j k) = ψ(j) + ψ(k)` (with `m = 1ʲ`), and `ψ` is strictly increasing ((I2a) monotone: `1 ::ₘ 1ᵏ`
against `0 ::ₘ 1ᵏ`, and P2).

**P6. One exchange.** There are `K ≥ 1` and a multiset `y` on `S` with `Φ(1ᴷ + y) = ψ(K + 1)`.
Let `ε = Φ{1, γ} > Φ{1, 0} = ψ(1) = 0`. Since `ψ(2N) − ψ(N) = ψ(2)`, one of the `N` increments
`ψ(K + 1) − ψ(K)`, `N ≤ K < 2N`, is at most `ψ(2) / N < ε` for `N` large. By P5,
`Φ(K • {1, γ}) = ψ(K) + ε > ψ(K + 1)`, and `Φ(1ᴷ + K • {0}) = ψ(K) < ψ(K + 1)` (P2). Along
`τ ↦ 1ᴷ + K • {τ γ}`, `τ ∈ [0, 1]`, all profiles are realised and `Φ` is continuous ((I2a)
continuous); the intermediate value theorem gives `τ*`, and `y = K • {τ* γ}`.

**P7. Moving the exchange.** `Φ(1ᵏ + y) = ψ(k + 1)` for every `k ≥ 1`, and
`Φ(1ᵏ + y + x) = Φ(1ᵏ⁺¹ + x)` for every `k ≥ 1` and `x` on `S`. Down from `K`: P4 with `z = 1`,
`z′ = 0`, `r₁ = 1ᴷ⁻¹ + y` and `r₂ = 1ᴷ + (K − 1) • {0}` (both of size `2K − 1`) gives
`Φ(1ᴷ⁻¹ + y) = ψ(K)` (P2), and so on while the level is at least 1. Up: the same with `z = 0`,
`z′ = 1`. Then the entries
of `x` are added one at a time: P4 with `z = 0`, `z′ = c ∈ S`, on profiles padded with zeros.

**P8. Back to level one.** By P7 and induction on `k`, `Φ(1ᵏ + x) = Φ({1} + (k − 1) • y + x)` for
`k ≥ 1` and `x` on `S`; by P3 this is `F₁((k − 1) Y + ∑ f(x))` with `Y = ∑ f(y)`.

**P9. The separable form.** `Y > f(γ)`: `Φ{1, γ} < Φ{1, 1} = ψ(2) = Φ({1} + y)` ((I2a) monotone,
P7 with `k = 1`), and `F₁` is strictly increasing. Let `f̂ = f` on `S` and linear on `[γ, 1]`
from `(γ, f(γ))` to `(1, Y)`: continuous and strictly increasing on `[0, 1]`, `f̂ 0 = 0`. Let
`F(X) = F₁(X − Y)` for `X ≥ Y` and `F(X) = F₁(0) + X − Y` for `0 < X < Y`: continuous and strictly
increasing on `(0, ∞)`. For a realised `1ᵏ + x`, `∑ f̂ = k Y + ∑ f(x)` and
`F(∑ f̂) = F₁((k − 1) Y + ∑ f(x)) = Φ(1ᵏ + x)` (P8). With (I1a) and `sum_goals_eq_capProfile`
this is `IPSumForm C I (roundDomain ℝ) f̂ F`, hence `IPSeparable`.

**Departures from the docstring.** The docstring's sketch applies Q1 at every level `k` and relates
the levels by (I7-S). (I7-S) scales whole profiles and cannot by itself relate `1ᵏ + x` to
`1ᵏ′ + x′`. Here Q1 is applied at level 1 only, the levels are related by (I3a) with an entry 1
replaced by 0 (P7), and (I7-S) serves for `ψ` (P5) and for one exchange between an entry 1 and
entries in `S` (P6); the uniqueness lemma is the one the docstring names. The statement need not
change; its status (a sketch; open) becomes [by hand] with this note. It does not hold emptily:
`paperC γh` with `paperIP γh ζ` satisfies its hypotheses (`PaperCSatisfies`, Sections 4.2 and
4.6), and Q1 is true (plan task 2.1 (e)). Consistency: the convex counter-model of step T4
(`convexCounterIP`) satisfies (I1a) to (I4a) and (I7-S) and has the separable form; the
lexicographic one of step T2 fails (I7-S).

## 7. Lean steps

Format as in Section 9 of `notes/phase-a-gac-ip.md`; sizes are rough estimates of new lines.

| Step | Declarations | Needs | Lines |
|---|---|---|---|
| U1 | `RoundModel.prod_wf`, `RoundModel.prod_stepLaw` (trial `sorry`s) [proved] | `Models/` | 204 |
| U2 | `A`, `B`, `X`: `_wf`, `_adm`, one-shot, products at `(s, s)` (2.1) [proved] | U1 | 531 |
| U3 | trajectory laws over `K` (Section 5): trial lemmas, conditioning [proved] | `Models/` | 430 |
| U4 | `jensen_pairs_unique`: `ip34E_mul_of_pairs` for any `g` with `g 0 = 0` [proved] | F2 | 87 |
| U5 | `sumForm_common_generator`: common generator, 0 at a point (P3) [proved] | Mathlib | 102 |
| U6 | the lemma of 4.1 for `ldSumIP`; `gacCurve_paperC`, `gacGap_paperC` [proved] | R3, T5 | 399 |
| U7 | `FindingI6eEmpty`; `FindingDelayOpEmpty`, both parts [proved] | library | 40 |
| U8 | the core lemma `conflictI7Core`, the conflicts of 2.3 to 2.5 [proved] | U2 | 297 |
| U9 | `findingC1aFromC4a` [proved] | U3 | 66 |
| U10 | the statements of 4.2, 4.3, 4.5 and 4.6 [proved] | U6 | 239 |
| U11 | `PaperIFails` [proved] | U6, U8 | 33 |
| U12 | P1, P2, P4, P5 of Section 6 (`ip7SPhi`, zeros, replacement, `ψ`) [proved] | R3 | 545 |
| U13 | P3: the form at level one (`ip7SPhi_levelOne`) [proved] | U4, U5, U12 | 442 |
| U14 | P6 to P9, `firstTheoremIP7S`, `firstTheoremIPRound` [proved] | U12, U13 | 674 |
| U15 | `logOuter_extension_of_multipliers`: step 3 of F4; F4 through it [proved] | F4 | 40 |
| U16 | R1 to R3, V1 to V5 on the absorbing part of the domain [proved] | R3, U1 | 1 347 |
| U17 | `ConflictC3I7Absorbing`, with Q1 if point 2 so decides [proved] | U12 to U16 | 251 |

Order: U1, U3, U4, U5, U6, U7, U12 and U15 are independent and can run in parallel; then U2,
U9, U10 and U13; then U8 and U14; then U11. U16 and U17 wait for point 2 of Section 8. About 2 100
lines without U16 and U17. (All done by 17 December 2026; U16 and U17 by the user's choice
of that day.)

Where each lives (rule 37: trial while a declaration names `paperC`, `paperI`, `ldSumIP`, …, until
Phase B; library once proved otherwise):
- U1: `SafeAgents/Models/Domains/Operations.lean`, beside `prod`; the trial statements go.
- U2: `SafeAgents/Power/Axioms/TwoState.lean` (done).
- U7: `SafeAgents/Power/Axioms/Findings.lean` (done). U8: the new
  `SafeAgents/Power/Axioms/Conflicts.lean` (done). U9: `SafeAgents/Power/Axioms/Findings.lean`
  (done); the proved statements leave `Trial/Power/Axioms/Findings.lean`. U3 in
  `SafeAgents/Power/Axioms/Realise.lean`, beside `stepLaw_rank_lt`; the trial `PaperC.lean` then
  uses it.
- U4, U5, U15: `SafeAgents/Axiomatics/Steps.lean` (Mathlib only; Q1 is applied in U13). The
  private `ip34E_mul_of_pairs` of `Trial/Power/Axioms/FirstIP34E.lean` may then use U4.
- U6, U10, U11: the trial (`Trial/Power/Axioms/`, beside `SafeAgents/Power/Axioms/Paper.lean` and
  `PaperC.lean`); they name `ldSumIP`, `paperC`, `paperIP`, `counterI`. U6 makes public and
  generalises the private helpers of `Trial/Power/Axioms/Counters.lean` named in Section 4.1 (done:
  the new `Trial/Power/Axioms/SumForm.lean`).
- U12 to U14: `SafeAgents/Power/Axioms/FirstIP7S.lean` (done), with `FirstTheoremIP7S` moved
  there from the trial.

**Status of U4, U5 and U15** (17 December 2026) [proved in Lean, standard axioms only], in
`SafeAgents/Axiomatics/Steps.lean`. U4, `jensen_pairs_unique`: `f` continuous and strictly
increasing on `[0, γ₀]`, `g` continuous there, both 0 at 0, and `f x + f y = 2 f z` implying
`g x + g y = 2 g z` give `g = a f` on `[0, γ₀]` (any `γ₀`). U5, `sumForm_common_generator`: if
`F (∑ᵢ fᵢ (xᵢ))` is symmetric on `Sⁿ`, `n ≥ 1`, with the `fᵢ` and `F` as Q1 gives them, then for
every `x₀ ∈ S` it is `G (∑ᵢ h (xᵢ))` with `h` continuous and strictly increasing on `S`,
`h x₀ = 0`, and `G` continuous and strictly increasing on the sums of `h`; the proof exchanges
two entries (`fᵢ − f_{i₀}` is constant on `S`, as `F` is injective on the sums) instead of
averaging over the cyclic shifts as P3 says, so `h = f_{i₀} − f_{i₀} x₀` and
`G u = F (u + ∑ᵢ fᵢ x₀)`. In U13 the factor that U4 gives is positive (both generators are
strictly increasing). U15, `logOuter_extension_of_multipliers`: `G` continuous and strictly
increasing on `[1, ∞)` with integer multipliers extends to `L`, strictly increasing on
`(0, ∞)`, with `L (x y) = L x + L y` and `L = G` on `[1, ∞)`; `logOuter_of_multipliers_one`, and
so F4, go through it, their statements unchanged. `ip34E_mul_of_pairs` is not yet changed to use U4.

**Status of U12** (17 December 2026) [proved in Lean, standard axioms only], in the new file
`SafeAgents/Power/Axioms/FirstIP7S.lean` (imported by `SafeAgents/Power.lean`), under (C2a),
(C3), (C4a), (C5a). `ip7SPhi C I m` is `Φ(m)`, a power of a realised profile `m` (chosen) and 0
elsewhere, `ip7SPsi C I k = Φ(1ᵏ)`; with (I1a), `ip7SPhi_eq`. P1: `ip7S_realised_iff` (realised
if and only if `1 ∈ m` and `m` lies on `V₀`) and `ip7S_realised_iff_replicate` (the `1ᵏ + x`,
`k ≥ 1`, `x` on `S`); `ip7SPhi_lt` is (I2a) monotone for `Φ`. P2: `ip7S_ipAt_zero_cons` (an entry
0 keeps the power, with (I4a)), `ip7S_axiomI4b`, `ip7SPhi_zero_cons`, `ip7SPhi_add_zeros`. P4:
`ip7SPhi_replace`, for rests of any sizes (the zeros of P2 are added inside). P5:
`ip7SPhi_nsmul` (`Φ(k • m) = Φ(m) + ψ(k)`, with (I7-S)), `ip7SPsi_one`, `ip7SPsi_mul`,
`ip7SPsi_lt_succ` and `ip7SPsi_strictMonoOn` (on `k ≥ 1`; `ψ 0 = 0` lies outside the realised
profiles). The line count includes the docstrings of ruling 102.

**Status of U3 and U7** (17 December 2026) [proved in Lean, standard axioms only]. U3, in
`SafeAgents/Power/Axioms/Realise.lean` after the laws of the step, over an ordered semiring `K`
(`[Nontrivial K]` where a probability must charge a point): `RoundModel.trajRank_pos`,
`trajRestLawAux_isProb`, `trajRestLaw_isProb`, `trajRestLawAux_succ`,
`trajRestLawAux_eq_restLaw`, `trajExpect_restLaw_step` (the trial lemmas of `PaperC.lean`, with
`FinDist.trajExists_charges_of_isProb`); `trajRestLaw_terminal` (the point mass on `[]`),
`trajWeight_nil` and `trajWeight_cons` (`R(s)(y :: rest) = T(s)(y) R(y)(rest)` off the terminal
states); `trajTerminal_of_eq` (equal laws `R₁(s) = R₂(s)` carry terminality from `M₁` to `M₂`) and
the conditioning `trajCond` (`[IsDomain K]`: equal laws at `s`, terminal in neither, give
`T₁(s) = T₂(s)` and `R₁(y) = R₂(y)` wherever `T₁(s)(y) ≠ 0`), as in steps 2 and 3 of Section 5.
The trial lemmas of `PaperC.lean` stay unchanged; they could be replaced by these. U7, in
`SafeAgents/Power/Axioms/Findings.lean`: `FindingI6eEmpty` as in Section 3, and all of
`FindingDelayOpEmpty` (both parts, as Section 9 says) from `RoundModel.delay_not_wf`; the trial
copies are deleted. The line counts include the docstrings of ruling 102.

**Status of U1** (17 December 2026) [proved in Lean, standard axioms only], in
`SafeAgents/Models/Domains/Operations.lean` after the time horizon of the product; the trial
copies are deleted. `RoundModel.prod_wf`, over an ordered semiring: the menus of the product are
products of non-empty lists without repetitions, its transitions products of probabilities, its
rank the sum of the ranks, its goals pairs without repetitions, and coverage holds with a pair of
covering goals; with `RoundModel.prodJointLaw_isJoint` (public, for U2: the product of two joint
laws is a joint law of the product). `RoundModel.prod_stepLaw`, over a commutative semiring: at a
pair of states of which neither is terminal, the zip is undone at the charged pairs of joint
actions (both of length `n`), and two compositions are exchanged (Fubini; private helpers
`prodWF_…`). The line count
includes the docstrings of ruling 102.

**Status of U13** (17 December 2026) [proved in Lean, standard axioms only], in
`SafeAgents/Power/Axioms/FirstIP7S.lean` between P2 and P4, under Q1, (C2a), (C3), (C4a),
(C5a), (I1a) to (I4a); (I7-S), (C1a) and (C6a) are not used. `ip7SPhi_levelOne` is P3 as stated:
`f` continuous and strictly increasing on `S` with `f 0 = 0`, `F₁` continuous and strictly
increasing on `[0, ∞)` (`Ici 0`), and `Φ(1 ::ₘ x) = F₁(∑ f(x))` for every multiset `x` on `S`.
Public with it: `ip7S_realised_one_cons` (`1 ::ₘ x` is realised) and `ip7SPhi_one_cons_add_zeros`
(`Φ(1 ::ₘ (x + 0ʲ)) = Φ(1 ::ₘ x)`). The proof follows P3 with three departures: the generator is
made common by U5 (two entries exchanged), not by the mean over the cyclic shifts; of the glue
only the direction from the size 3 to the size `n` is used (U4's hypothesis); and `F₁` is not
glued from the `Fₙ`: `F₁ u = Φ(1 ::ₘ x)` for any `x` on `S` with `∑ f(x) = u`, well defined and
strictly increasing because two profiles padded with zeros to one size `n ≥ 3` compare as their
sums of `f` (P2), and continuous because on `[0, n f(γ)]` it is the outer function of the size
`n`. The line count includes the docstrings of ruling 102.

**Status of U2** (17 December 2026) [proved in Lean, standard axioms only], in the new file
`SafeAgents/Power/Axioms/TwoState.lean` (imported by `SafeAgents/Power.lean`), over any ordered
semiring. The states `TwoStateSt` (`s`, `t`) and the labels `TwoStateGoal` (`sOnly`, `tOnly`,
`both`: the goals `{s}`, `{t}`, `{s, t}`), with one map of their sets for all models
(`twoStateTarget`), so that the equal targets of (C1a) hold by `rfl`; `twoStateModel K goals`,
and `A`, `B`, `X` as the abbreviations `twoStateA`, `twoStateB`, `twoStateX`.
`twoStateModel_wf` and `twoStateModel_adm` (labels without repetition that cover both states),
`twoStateA_wf` to `twoStateX_adm`, `twoStateModel_oneShotAt`, `twoStateModel_mem_goals`; from
`s` under `unitPolicy` and `cond h g`: `twoStateModel_stepLaw` (the point mass at `t`),
`twoStateModel_restLaw` (at `[t]`), `twoStateModel_reachProb` (1 if `s` or `t` lies in the set,
0 otherwise) and `twoStateModel_valueLaw` (the point mass at the value at `t`, the form that
`GACStep` reads). For the product of two of them under `prodPolicy unitPolicy unitPolicy`:
`twoStateModel_prod_isPolicy`, `twoStateModel_prod_adm` (from the components' `WF`, by
`prod_wf`), `twoStateModel_prod_terminal`, `twoStateModel_prod_target` (a pair goal is attained
where both of its goals are), `twoStateModel_prod_mem_goals`, and at `(s, s)` the same four laws
with `(t, t)` for `t` (`twoStateModel_prod_stepLaw` to `twoStateModel_prod_valueLaw`), computed
directly, not through `prod_stepLaw`. Examples of the uses in U8 compile ((I7o) at `B × X`,
`GACStep` at `B` and at `B × X`, (C1a) for `B`, `X` and for `B × B`, `B × X`, (C2a) at the pair
goals, `capProfile` by `rfl`); they are not in the repository. The line count includes the
docstrings of ruling 102.

**Status of U8** (17 December 2026) [proved in Lean, standard axioms only], in the new file
`SafeAgents/Power/Axioms/Conflicts.lean` (imported by `SafeAgents/Power.lean`); the trial copies
are deleted. `conflictI7Core` is the core lemma of Section 2.2 over any linearly ordered field:
(C2a), (C3w), (I1a), (I2a) monotone (`IPIncreasing`) and (I7o) on `roundDomain K`, with the two
equalities as hypotheses `C.val … = C.val …`, the form that (C4a) and (C1a) each give (the goal
`tOnly` at `s` in `twoStateB K` and `twoStateX K`; the pair goal `(tOnly, tOnly)` at `(s, s)` in
`B × B` and `B × X`, under `prodPolicy unitPolicy unitPolicy`). `ConflictI7Coverage`: (C4a)
gives the equalities, as each capability is one recursion step (`GACStep`) from the point mass
at 1 (private helpers `conflictI7GACStep` and `conflictI7GACStepProd`, with (C3w) at `t` and at
`(t, t)`); `ConflictI7CoverageArch`: (C1a) gives them (the same target by `rfl`, the same law of
the trajectories by `twoStateModel_restLaw` and `twoStateModel_prod_restLaw`); `ConflictC3I7`:
`ReadingRelationsC` gives (C3w) from (C3), then `ConflictI7Coverage ℝ`. Not used: `A`, (I4a),
the continuity part of (I2a) and `[Archimedean K]`; in `ConflictC3I7` also (C1a), (C5a), (C6a),
(CM), (I3a), (I5a), (I6a) and the strict part of (C3), as Sections 2.3 to 2.5 say. The
statements are unchanged; their docstrings changed only in status, and that of
`ConflictI7Coverage` gained one sentence on its proof. The line count includes the docstrings of
ruling 102.

**Status of U14** (17 December 2026) [proved in Lean, standard axioms only], in
`SafeAgents/Power/Axioms/FirstIP7S.lean` after P5, under Q1, (C2a), (C3), (C4a), (C5a), (I1a) to
(I4a) and (I7-S); (C1a) and (C6a) are not used. P6, `ip7SPhi_exchange`: `K ≥ 1` and `y` on `S`
with `Φ(1ᴷ + y) = ψ(K + 1)`, without Q1 and (I3a). P7, `ip7SPhi_exchange_move`:
`Φ(1ᵏ + y + x) = Φ(1ᵏ⁺¹ + x)` for `k ≥ 1` and `x` on `S`. P8, `ip7SPhi_levels`:
`Φ(1ᵏ + x) = F₁((k − 1) Y + ∑ f(x))`, `Y = ∑ f(y)`, for any `f`, `F₁` with the form at level one.
P9, `ip7S_separable`: `Y > f(γ)`, `f̂` and `F` as P9 says, and `IPSeparable`. Private helpers:
the continuity of (I2a) at the profiles `{c, 1}`, a small increment of `ψ`, and P4 in the forms
used (an entry added to, or an entry 1 taken from, two profiles of equal power). `FirstTheoremIP7S`,
`FirstTheoremIPRound` and `firstTheoremIPRound_of_IP7S` moved there from
`Trial/Power/Axioms/FirstTheorems.lean` with their docstrings, only the statuses changed (the
old sketch of `FirstTheoremIP7S` gave way to the argument of Section 6); their trial copies are
deleted. Proved: `firstTheoremIP7S` and `firstTheoremIPRound` (by `firstTheoremIPRound_of_IP7S`;
it uses Q1, Q3, (C2a) to (C5a), (I1a) to (I4a), (I7-S) and, for its second part, (I5a)). The
proof follows P6 to P9 with three departures: in P6 the path is `c ↦ K • {c, 1}`, `c ∈ S` (the
note's `τ γ`), and the continuity of (I2a) is used at the profiles `{c, 1}` only, carried to
`K • {c, 1}` by P5 (`Φ(K • {c, 1}) = Φ{c, 1} + ψ(K)`); in P7 the exchange is moved down to the
level 1 only, and adding the entries of `1ᵏ⁻¹ + x` to both profiles (P4 with `z = 0`) moves it
up; in P9 `f̂` and `F` are written with `min` and `max`. The line count includes the moved
claims and the docstrings of ruling 102.

**Status of U6** (17 December 2026) [proved in Lean, standard axioms only], in the new trial
file `Trial/Power/Axioms/SumForm.lean` (it names `ldSumIP`; `Trial/Power/Axioms/Counters.lean`
imports it), for `C` with (C2a), (C3), (C4a), (C5a) on the Round domain and `φ` strictly
increasing on `[0, 1]` with `φ 0 = 0`. The lemma of Section 4.1 is three theorems: (a)
`ldSumIP_axiomI1aI4a`, with `φ` continuous on `[0, 1]`, (I1a) to (I4a); (b) `ldSumIP_axiomI5a`,
with `φ` strictly convex on `[0, 1]`, (I5a); (c) `ldSumIP_axiomI7S`, with `φ 1 = 1`, (I7-S). In
(b) and (c) the continuity of `φ` is not used, in (c) only its monotonicity. The proofs follow
Section 4.1, with one departure: in (b), `φ x + φ y < φ (x − δ) + φ (y + δ)` comes from the
increasing slopes of `φ` over the adjacent chords `[x − δ, x]`, `[x, y]`, `[y, y + δ]`, not from
convex combinations. The five private helpers of `Counters.lean` named in Section 4.1 moved there,
public and for any `φ`: `sumForm_ldSumIP`, `sumForm_ipAt` (the sum is at least `φ 1`),
`sumForm_mem_Icc`, `sumForm_sum_near` and `sumForm_sum_static` (at a state of a static model the
sum is `k φ 1`). `FindingIP4SConvexCounter` keeps its statement; it takes (I1a) to (I4a) and
(I7-S) from (a) and (c), and (I5a) and the failure of `IPLogFormConvex` from the helpers, since its
inner function is convex on `[0, γ_C]` only; its docstring now names the parts and the helpers.
`gacCurve_paperC`: `gacCurve (paperC γh) q = γh q` for all real `γh` and `q` (a computation at
the root of R1 that does not need `succModel q` in the domain); `gacGap_paperC`:
`gacGap (paperC γh) = γh`. `SafeAgents/Power/Axioms/PaperC.lean` is unchanged. The line count
includes the docstrings of ruling 102; `Trial/Power/Axioms/Counters.lean` is 193 lines shorter.

**Status of U9** (17 December 2026) [proved in Lean, standard axioms only], in
`SafeAgents/Power/Axioms/Findings.lean`, section `Relations` (the file now imports
`SafeAgents/Power/Axioms/Realise.lean`): the claim `FindingC1aFromC4a` moved there from
`Trial/Power/Axioms/Findings.lean` with its docstring, only the status changed; its trial copy is
deleted. `findingC1aFromC4a : FindingC1aFromC4a K`, for every linearly ordered field `K`, by
strong induction on `M₁.rank s` as in Section 5, with the lemmas of U3: in the goal (C3w), first
part; outside it, at a state terminal in `M₁`, `trajTerminal_of_eq`, `reachProb_terminal` and
(C2a); otherwise `trajTerminal_of_eq` the other way round (`s` is terminal in neither),
`trajCond`, `stepLaw_rank_lt` and the induction at the charged next states, so the laws
`valueLaw` agree (`Finsupp.mapDomain_congr`), and (C4a) on the two instances of `GACStep`. No
departure from Section 5, and no helper. The line count is the theorem with its docstring.

**Status of U11 and U10** (17 December 2026) [proved in Lean, standard axioms only], in place
in `Trial/Power/Axioms/Findings.lean` (they name `paperC`, `paperIP`, `counterI`; rule 37), which
now imports `SafeAgents/Power/Axioms/Conflicts.lean` and `Trial/Power/Axioms/SumForm.lean`; the
statements are unchanged, their docstrings changed only in status. U11, `PaperIFails`: not (I1b)
by R4 with one and with two goals (`{1}` with the power `ld 1 = 0`, `{1, 1}` with `ld 2 = 1`);
not (I7o) by `ConflictI7Coverage ℝ`, with (C2a), (C3) ⇒ (C3w), (C4a) from `PaperCSatisfies` and
(I1a), (I2a), (I4a) from `ldSumIP_axiomI1aI4a` for `φ x = x^ζ`. U10: `PaperISatisfies` from the
parts (a) and (b) of U6 (`strictConvexOn_rpow`); `FindingIPPowerCounter` from (a) and (b) for
`x + x²`, (I6a) by `FindingI6aEmpty`, and the four profiles of Section 4.3, realised by `LemmaV4`
with `gacGap_paperC` and compared under `counterI` and under a power form; `PaperIFailsI6n` with
the docstring's pairs (`N a^ζ = 6/5`, `a ≤ γ_h`, `γ = 2^(−1/ζ)`; `{1, 1}` by R4);
`PaperICorrected`: (I7-S) by the part (c), the random version of (I6-E) by
`capProfile_paperC_gadget` as in Section 4.6, (I-RK) by `AxiomI6ERandom.irk`. Private helpers,
each before its first use: `paperI_exists_ipAt` (R3 on `[0, γ_h]`), `paperI_rpow`,
`paperI_ipAt_static` (R4 for any `ldSumIP C φ`), `paperI_sum_scale`, `paperI_capProfile_nonneg`
and `paperI_axiomI6ERandom`. No departure from Section 4. The line counts include the helpers and
the docstrings of ruling 102; the two imports are not counted.

**Status of U16 and U17** (17 December 2026) [proved in Lean, standard axioms only]. U16, in the
new files `SafeAgents/Power/Axioms/AbsorbRealise.lean` (level C) and
`SafeAgents/Power/Axioms/AbsorbIP.lean` (level I), imported by `SafeAgents/Power.lean`, departs
from Section 2.6 in its route: R1 to R3 and V1 to V5 are not restated on the absorbing part; the
axioms are carried from a closed part to the Round domain, where those lemmas hold.
`AbsorbClosed 𝒟`: a part of the Round domain that contains the models `M.absorbModel h g` (the
states of `g` terminal; the goals `some ()`, the set of `g`, and `none`, all states), R3, the
products of two models R3 and the models with a goal of the empty set added; the Round domain and
`absorbingDomain ℝ` are closed (`absorbClosed_round`, `absorbClosed_absorbing`). On a closed `𝒟`,
`absorbExt C` (the capability of `g` in `M` is that of `some ()` in `M.absorbModel h g`) satisfies
(C2a), (C3), (C4a) and (C5a) on the Round domain where `C` does on `𝒟`, since each of its recursion
steps is one of `C` on `𝒟` (`absorbExt_gacStep`), and it agrees with `C` on the models of `𝒟`
(`absorbExt_val_eq`, by induction on the rank). `absorbIP C I 𝒟` gives at a model of the Round
domain the power on `𝒟` of its profile under `absorbExt C` (`absorbPhi`): (I1a) to (I4a) carry
over, as every such profile is realised on `𝒟` at the root of R3, and (I7-S) holds by (I7o) on
`𝒟` at the product of R3 for `vs` with R3 for `1ᵏ⁻¹`, both one-shot at the root
(`absorb_prod_val`), in place of the models `A_K` of step 1. So P1 to P9 apply as they stand:
`absorb_separable` (the separable form of the two extensions on the Round domain) and
`absorb_ipSeparable` (`IPSeparable C I 𝒟`). U17, in `SafeAgents/Power/Axioms/Conflicts.lean`:
`ConflictC3I7Absorbing` moved there from `Trial/Power/Axioms/Findings.lean` with its docstring,
only the status changed; its trial copy is deleted. `conflictC3I7Absorbing` follows steps 2 to 4
for the extensions: `X × X` gives `F(α + 3β) = 2 F(α + β)` by (I7o) on the absorbing part
(`absorb_twoState_val`, `absorb_twoState_prod_val`: one recursion step from the point mass at 1,
as `γ_C`); in step 3, `sepSum_mul_static` (R3 with R4, under (I7-S) for the extension) and
`exists_list_sum_eq` give `L(K y) = L(y) + L(K)` in place of `R3 × A_K`, and U15 gives
`L(u v) = L(u) + L(v)`. Used: Q1, (C2a), (C3) with its strict part, (C4a), (C5a), (I1a) to
(I4a) and (I7o); not used: (C1a), (C6a), (CM), (I5a), (I6a), as Section 2.6 says. No private
helper was made public. The line counts include the docstrings of ruling 102 and, for U17, the
moved statement; the two imports are not counted.

## 8. Points for the user

1. **The docstring of `ConflictI7CoverageArch`.** The statement holds, but the docstring's argument
   needs `c > 0`, which its hypotheses do not give (Section 2.4); a shorter argument uses neither
   `[Archimedean K]` nor (I4a). Options: (a) keep the statement, replace the docstring's argument by
   that of Section 2.2, and say that `[Archimedean K]` and (I4a) are not used; (b) as (a), and add
   beside it the statement without them (ruling 46: kept beside the original); (c) leave the
   docstring. Recommendation: (a). The statement is true, and the Lean proof shows which
   hypotheses it uses; a second statement adds nothing the proof does not show. The docstring of
   `ConflictP8CoverageArch` refers to this one and would follow.
   *Applied* (15 December 2026, under the standing rule of `HANDOVER.md`, Section 7): (a).
2. **`ConflictC3I7Absorbing`.** The only argument found (Section 2.6) uses Q1, which the statement
   does not name (rule 8a), and its Lean proof needs the realisation lemmas on the absorbing part
   of the Round domain (U16, U17, about 900 lines). Options: (a) add `QuasiArithRepSeq →` to the
   statement (a rewording, so for review), keep it a `def`, and defer its proof until the other
   findings are proved; (b) as (a), and schedule U16 and U17 in Phase A; (c) leave it as it is.
   Recommendation: (a). The hypothesis is what the argument uses; the generalisation of the
   realisation layer is large, and only this statement needs it now.
   *Applied* (15 December 2026, under the standing rule): (a); U16 and U17 are deferred.
   *Proved* (17 December 2026, steps U16 and U17, scheduled by the user that day):
   `conflictC3I7Absorbing`, the claim moved to `SafeAgents/Power/Axioms/Conflicts.lean`; standard
   axioms; by a transfer to the Round domain (`absorbModel`, `absorbExt`, `absorbIP`), about 1 600
   lines. Whether the statement holds without Q1 stays open.
3. **A combined first theorem on the Round domain.** `FirstTheoremIP7S` and the proved
   `FirstTheoremIP4SRound` together give: with Q1 and `AdditiveOuter`, the axioms of the level C,
   (I1a) to (I4a) and (I7-S), the individual power is `λ ld ∑ φ`, and with (I5a) `φ` is strictly
   convex on `[0, γ_C]`, without the separable form as a hypothesis. Options: (a) state it as a
   corollary (about 15 lines, library, after U14); (b) leave the two theorems apart.
   Recommendation: (a): it is the Round form of parts 1 and 4 of Proposition 2 from named
   hypotheses only.
   *Decided* (ruling 103, 15 December 2026): (a). Stated as `FirstTheoremIPRound`
   (`Trial/Power/Axioms/FirstTheorems.lean`), with `firstTheoremIPRound_of_IP7S`, its proof from
   `FirstTheoremIP7S`; it moves to the library with U14.
   *Proved* (17 December 2026, step U14): `firstTheoremIPRound`, with the statement moved to
   `SafeAgents/Power/Axioms/FirstIP7S.lean`; standard axioms; (C1a) and (C6a) not used.

## 9. Not covered: the statements of the levels P, T and L

One line each; to be specified with their level. All are proved since, except `FindingT8bForms`,
which is false as stated (`not_findingT8bForms`).
- `ConflictP8Coverage`: as Section 2.2 with `Ψ ∘ Φ` for `Φ`, after (P0a) to (P2a) give `Ψ`.
- `ConflictP8CoverageArch`: its docstring cited that of `ConflictI7CoverageArch`; the gap of
  Section 2.4 was expected there too, and the proof (`conflictP8Core`) does without the argument.
- `FindingP5aEmpty`, `FindingT7cEmpty`, `FindingL4bEmpty`: as `FindingI6aEmpty`.
- `FindingDelayOpEmpty` (levels I and P): both parts from `delay_not_wf` (for (I6d), `h : Fin n`
  gives `0 < n`; for (P5d), `who ≠ []`); in step U7.
- `FindingPPExpCounter`, `FindingP5eExcludesCounter`: the counter-model `P′`.
- `FindingT8aForms`, `FindingL5aForms`, `FindingT8bForms`, `FindingT4aForms`,
  `FindingT4aT8aNoForm`, `FindingT7aExcludesFirst`: the forms of Proposition 5.
- `PaperPSatisfies`, `PaperPFails`, `PaperPCorrected`: the paper's aggregate.
- `PaperTLFail`, `PaperTLTerminal`, `PaperTLCorrected`, `PaperL2bFails`, `PaperL3bFails`: the
  paper's trajectory-specific and long-term power.
- `ReadingRelationsTFirst`: (T1a) ⇒ (T1b).

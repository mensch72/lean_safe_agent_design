# Phase A, first step: the reductions of GAC and IP to Q1–Q3 (specification)

Draft of 14 December 2026, written before any proof (plan rule 35), for plan task 3.8 (d), first
step: the necessity statements of the levels C and I, reduced to the named hypotheses Q1 to Q3 (rule
8a; all of them proved in Lean since 25 December 2026, end of Section 1) and to realisation lemmas,
so that the proofs can be done one Lean step at a time (rule 39). The statements are those of the
trial of task 2.1 (e), as the user reviewed them at Checkpoint 2: `SafeAgents.FirstTheoremGAC`,
`SafeAgents.FirstTheoremIP`, `SafeAgents.FirstTheoremIP4S`, `SafeAgents.FirstTheoremIP34E` (in
`Trial/Power/Axioms/FirstTheorems.lean`; the first of them since step T1 in
`SafeAgents/Power/Axioms/FirstGAC.lean`) and `SafeAgents.FirstTheoremIPZ` (in
`Trial/Power/Axioms/Parallel.lean`); below, names are written without `SafeAgents.`. Codes (Mn)
refer to `notes/tick-domain.md`, codes (Sn) to `notes/semi-markov-domain.md`. The trial files move
into `SafeAgents/Power/Axioms` at the start of the phase without rewording (plan task 3.8, Phase A);
the names below are the trial's and stay. Frame: rulings 46 (no axiom is required), 82 to 85 (the
domains), 96 (the core is frozen); plan rules 8a, 37, 39 and 41. This note puts no Lean file into
the repository.

**Status marks** (as in `notes/semi-markov-domain.md`). [read off]: read off the cited declaration
on 14 December 2026, not compiled for this note; [stated in Lean]: a declaration with `sorry`;
[by hand]: a proof on paper in this note, not checked in Lean; [a sketch]: an argument whose steps
are named but not all written; [open]; [proposed].

**Words.** A *realised law* is a law `ℓ` of the next capability with `GACStep C 𝒟 ℓ c` for some
`c`; a *realised profile* is a multiset `m` with `IPAt C I 𝒟 m v` for some `v`. The Round domain is
`roundDomain ℝ` (`RoundModel.WF`, with coverage: every state lies in a goal of every human).

## 1. Results in brief

| Statement | Status on the Round domain (last row: on `coverageDomain`) | Uses |
|---|---|---|
| `FirstTheoremGAC` | holds as stated [proved in Lean: `firstTheoremGAC`] | Q1 for lotteries; (C1a) not used |
| `FirstTheoremIP` | false [proved in Lean: `not_firstTheoremIP_uncond`, no hypothesis]: parts 1 to 3 fail [proved in Lean: `FindingIPLexCounter`], part 4 holds emptily [proved in Lean: `ConflictI7Coverage`] | – |
| `FirstTheoremIP4S` | false [proved in Lean: `not_firstTheoremIP4S'`]: part 1 holds [proved in Lean]; part 2 fails as stated [proved in Lean: `FindingIP4SConvexCounter`], holds corrected [proved in Lean: `firstTheoremIP4SRound`] | Q3 |
| `FirstTheoremIP34E` | holds as stated [proved in Lean: `firstTheoremIP34E`]; its hypothesis Q2 (scaling) is not used | Q3 |
| `FirstTheoremIPZ` | holds emptily: its hypotheses contradict each other [proved in Lean: `FindingIPZEmpty`, `firstTheoremIPZ`] | – |

The common cause of the failures is a gap: on the Round domain the capabilities that occur are
`[0, γ_C] ∪ {1}` with `γ_C < 1` (Section 2), and every realised profile has an entry 1
(`FindingProfileHasOne`, [proved in Lean]). The representation results ask connected sets of
values; the gap lets the number of entries 1 dominate everything else (Section 4). On the
SemiMarkov and Tick domains the values fill `[0, 1]` (`notes/tick-domain.md`, (M6)), so this
cause does not arise there; on the SemiMarkov domain the separable form still fails without the
premise (C01), for another reason (Section 8).

The named hypotheses, as stated, against the proofs below: `QuasiArithRepLottery` is applied as
stated, after an extension of the realised laws to all lotteries on `[0, 1]` (Section 3, step
(H)); `AdditiveOuter` is applied as stated, after an extension of the multipliers (Section 5.1);
`QuasiArithRepSeq`, `InvariantGeneratorScale` and `InvariantGeneratorShift` are used by no proof of
this note (the first two are premises of the claim `FirstTheoremIP`, so its refutation uses them).
The restricted scaling result that `FirstTheoremIP34E` needs is proved directly
(Section 6, about 250 lines of Lean). Since 25 December 2026 all five are theorems
(`quasiArithRepSeq_holds`, `quasiArithRepLottery_holds`, `invariantGeneratorShift_holds`,
`invariantGeneratorScale_holds`, `additiveOuter_holds`;
`SafeAgents/Axiomatics/ClassicalProofs*.lean`); they stay as arguments of the statements, and the
versions without them have the suffix `_uncond`.

## 2. The values on the Round domain, and the realisation lemmas

Fix `C : RoundGACObject ℝ` with (C2a), (C3), (C4a) and (C5a) on the Round domain. By (C4a) a
realised law `ℓ` has one capability; call it `Φ ℓ`.

**Models** [proved in Lean, with their well-formedness: `SafeAgents/Power/Axioms/Realise.lean`;
the departures in Lean are listed in Section 9]. All have one human, one robot action, and a
goal `g₀` that contains every state, for coverage.

- R1, `succModel q` for `q ∈ [0, 1]`: a root `s` moves to the goal state `w` with probability `q`
  and to the terminal state `z` otherwise; the goal `g = {w}`. The law at `s` for `g` is
  `q δ₁ + (1 − q) δ₀` ((C3) at `w`; (C2a) at `z`, where the goal is not reached).
- R2, `lawModel`: for weights `p₁, …, p_k` and values `v₁, …, v_k` in `[0, γ_C] ∪ {1}`, the root
  moves to `tᵢ` with probability `pᵢ`; `tᵢ` is `w` if `vᵢ = 1`, `z` if `vᵢ = 0`, and otherwise the
  root of a branch as in R1 with the `qᵢ` of V1 below. The law at the root is `∑ pᵢ δ_{vᵢ}`.
- R3, `profileModel`: for values `v₁, …, v_n` in `[0, γ_C] ∪ {1}`, the human has `n` actions;
  action `i` at the root `s` leads to a goal state `wᵢ` of the goal `gᵢ` with probability `qᵢ`,
  otherwise to `z`; the believed behaviour under `gᵢ` is action `i`; `gᵢ` contains every state if
  `vᵢ = 1`. The profile at `s` is `{1, v₁, …, v_n}`.
- R4, `staticModel k`: one state `t`, terminal, in `k ≥ 1` goals. The profile at `t` is `k`
  entries 1.

**Closure lemmas** of the operations that the axioms use: `RoundModel.addGoal_wf`,
`RoundModel.prodStatic_wf` and `RoundModel.gadget_wf` [proved in Lean; the last two in
`Gadgets.lean`, beside their operations].

**Simulation lemma** `GACSim` [proved in Lean, in the form of Section 9]: if a map `ψ` from the states of `M` reachable from `s`
to those of `M'` keeps terminality, maps the goal `g` to `g'` (`target g' (ψ x) = target g x`) and
the step law under `cond h g` to that under `cond h' g'`, then the capabilities agree:
`C(M', g', ψ x) = C(M, g, x)`. Proof: by induction on the rank; (C3) in the goal, (C2a) at
terminal states outside it, (C4a) elsewhere, the two laws of the next capability being equal by
the induction hypothesis. Instances: the old goals under `addGoal` (identity), the pair goals of
`prodStatic` with a second state in the second goal (`ψ x = (x, t₂)`), the old states under
`gadget`, and the branches of R2 and R3 against R1.

**Lemma V** [proved in Lean: `LemmaV1` to `LemmaV5`].

- V1. `c(q) := Φ(q δ₁ + (1 − q) δ₀)`, realised by R1, has `c 0 = 0` ((C2a)), `c 1 =: γ_C < 1`
  (the strict part of (C3)), is strictly increasing (the monotone part of (C5a): mass `q′ − q`
  moves from 0 to 1) and continuous (the continuous part of (C5a): the two laws are within
  `|q − q′|` in the Lévy distance, `NearLaw`). So the values `c q` fill `[0, γ_C]`, and
  `γ_C > 0`.
- V2. Every law with finite support on `V₀ := [0, γ_C] ∪ {1}` is realised (R2 with V1 and
  `GACSim`).
- V3. Every capability lies in `V₀`. By induction on the rank: 1 in the goal, 0 at a terminal
  state outside it; elsewhere the law `ℓ` at the state lies on `V₀`, and finite chains of raises
  lead from `δ₀` to `ℓ` and from `ℓ` to `δ₁`, through laws on `V₀`, realised by V2; so
  `0 = Φ δ₀ ≤ Φ ℓ ≤ Φ δ₁ = γ_C`.
- V4. Every multiset `{1} + m` with `m` on `V₀` is a realised profile (R3), and every realised
  profile is of this form (V3, with the entry 1 from coverage and (C3); `FindingProfileHasOne`
  is not needed).
- V5. With a static second component in `k` goals of the human at its state, the profile of the
  product `prodStatic` at `(s, t₂)` is `k` copies of the profile at `s`, plus entries 0 (`GACSim`,
  and (C2a) for the pair goals whose second part does not hold at `t₂`).

## 3. `FirstTheoremGAC`: holds as stated [proved in Lean]

Hypotheses (C1a), (C2a), (C3), (C4a), (C5a), (C6a) on the Round domain, and
`QuasiArithRepLottery`. (C1a) is not used.

- (A) to (F) are Section 2 (R1, R2, `GACSim`, V1 to V3): `Φ` is defined on all laws on `V₀`,
  and every capability lies in `V₀`.
- (G) The hypotheses of the lottery theorem for `Φ` on the laws on `V₀`.
  Monotone on sure outcomes and continuous along mixtures: (C5a), since `α ℓ₁ + (1 − α) ℓ₂` and
  `α′ ℓ₁ + (1 − α′) ℓ₂` are within `|α − α′|` in the Lévy distance.
  Independence. First, *replacement of a common part*: if `μ₁ + ρ`, `μ₂ + ρ`, `μ₁ + ρ′`, `μ₂ + ρ′`
  are laws on `V₀` and `ρ`, `ρ′` have the same mass, the order of `Φ(μ₁ + ρ)`, `Φ(μ₂ + ρ)` is that
  of `Φ(μ₁ + ρ′)`, `Φ(μ₂ + ρ′)`. Split `ρ` and `ρ′` into atoms of common weights `w_ij` (a coupling
  of the two) and apply (C6a) to one atom at a time; every intermediate law lies on `V₀`, so is
  realised (V2). Second, for laws `ℓ₁`, `ℓ₂` on `V₀` let `M_t = t ℓ₂ + (1 − t) ℓ₁` and
  `u t = Φ M_t`, continuous on `[0, 1]`. For `s < t`, `M_t` and `M_s` share the part
  `s ℓ₂ + (1 − t) ℓ₁`; replacing it by `(1 − t + s) ℓ₁` gives `M_{t−s}` and `M_0`. So the sign of
  `u t − u s` is that of `u (t − s) − u 0`. *Lag-sign lemma*: then this sign `σ(d)` is the same
  for all `d ∈ (0, 1]`. Proof: the sets `P`, `N`, `Z` where `σ` is positive, negative, zero are
  closed under sums within `(0, 1]` (for `P`: `u(d + d′) > u d > u 0`), hence `σ(d / k) = σ(d)`,
  so each is closed under positive rational factors; `P` and `N` are open (continuity); a
  non-empty open subset of `(0, 1]` closed under rational factors is `(0, 1]`. Finally the order
  of `Φ ℓ₁`, `Φ ℓ₂` is `σ(1)`, and replacing the common part `(1 − α) ρ` of `α ℓ₁ + (1 − α) ρ`
  and `α ℓ₂ + (1 − α) ρ` by `(1 − α) ℓ₁` gives `M_0` and `M_α`, of order `σ(α) = σ(1)`: the
  independence of the lottery theorem.
- (H) *Extension.* `QuasiArithRepLottery` asks `S.OrdConnected`, and `V₀` is not. Let `T` send a
  lottery on `[0, 1]` to one on `V₀`, linearly, with `T δ_x = δ_x` on `V₀` and, for
  `x ∈ (γ_C, 1)`, `T δ_x = ((1 − x) δ_{γ_C} + (x − γ_C) δ₁) / (1 − γ_C)`. Then `Φ ∘ T` meets the
  hypotheses of `QuasiArithRepLottery` with `S = [0, 1]`: monotone on sure outcomes (raising `x`
  moves mass upwards), continuous on sure outcomes (on `[0, γ_C]` by (C5a), `δ_x` and `δ_y` being
  within `|x − y|`; on `[γ_C, 1]` along a mixture) and along mixtures (`T` commutes with
  mixtures), independent (likewise). The theorem as stated gives `f` and `F`;
  on `V₀`, `Φ ℓ = F(E_ℓ f)`.
- (I) *The form.* The expectations of `f` over the lotteries on `[0, 1]` fill `[f 0, f 1]`;
  `F (f 0) = Φ δ₀ = 0`, `F (f 1) = Φ δ₁ = γ_C < 1`; at a state outside the goal and not terminal,
  `C = Φ(valueLaw) = F (E f(C(s′)))`, by the identity of the expectation under `valueLaw` with that
  under the step law. This is `GACForm`.

## 4. `FirstTheoremIP`: parts 1 to 3 fail, part 4 holds emptily

**The lexicographic counter-model** [proved in Lean: `FindingIPLexCounter`]. For `C` with (C1a) to
(C6a) on the Round domain, let `k(m)` be the number of entries 1 of a profile `m`,
`S(m) = ∑_{x ∈ m, x ≠ 1} x²`, and `lexIP C` the individual power `k(m) + S(m) / (1 + S(m))` of the
profile at the state. Then:

- (I1a): a function of the profile.
- (I2a): raising an entry `x < y` within `[0, γ_C]` raises `S`; raising it to 1 adds 1 to `k` and
  changes `S / (1 + S)`, which lies in `[0, 1)`, by less than 1. Continuity: for `δ < 1 − γ_C`
  two profiles within `δ` (`NearProfile`) pair entries 1 with entries 1 (V3), so `k` stays and `S`
  is continuous.
- (I3a), and (I3b) by hand: the order of the powers is the lexicographic order of `(k, S)`, since
  `S / (1 + S) < 1`; replacing a common entry adds the same to both `k` or to both `S`.
- (I4a): with `GACSim` the old goals keep their capabilities under `addGoal`; an entry 0 changes
  neither `k` nor `S`.
- (I5a): a transfer within `[0, γ_C]` raises `S` (`x²` is strictly convex); a transfer that ends
  at 1 raises `k`; no other transfer stays in `V₀`.
- (I6a): holds for every individual power (`FindingI6aEmpty`, [proved in Lean]).
- Not separable: the profiles `{1, 1}` (power 2) and `{1, γ_C, …, γ_C}` with `n` entries `γ_C`
  (power below 2) are realised (V4). A separable form would give `2 f 1 > f 1 + n f γ_C` for all
  `n`, so `f γ_C ≤ 0 = f 0`, against `StrictMonoOn f`.

So the hypotheses of the first three parts hold and `IPSeparable` fails; `IPConvex` and `IPPower`
imply the separable form and fail too. Since Q1 for sequences, Q2 and Q3 are true (all proved),
`FirstTheoremIP` is false [proved in Lean, without a hypothesis: `not_firstTheoremIP_uncond`,
`Trial/Power/Axioms/FirstIPVerdictUncond.lean`]; the finding itself is stated without the claim
(Section 9, step T2). The third part also fails with
separability (`FindingIPPowerCounter`, [proved in Lean], at `γ_h = 1/2`); the fourth part holds
emptily (`ConflictI7Coverage`, [proved in Lean], step U8). The docstring of `FirstTheoremIP`
records these findings (Section 12).

**Why the paper's argument fails.** Debreu's theorem (Q1 for sequences) asks a product of
connected sets; the realised profiles of a size are `{1} × V₀ⁿ`, with `V₀` not connected.

**A corrected first part** (`FirstTheoremIP7S`, ruling 97) [proved in Lean from Q1 for sequences:
`firstTheoremIP7S`, by the route of `notes/phase-a-ip-findings.md`, Section 6]. The sketch made
here before that proof: with (I7-S) added, on the profiles with `k`
entries 1, Q1 for sequences on `[0, γ_C]ⁿ` (`n ≥ 3` by entries 0 and (I4a)) gives an additive form
for each `k`; a uniqueness lemma for additive generators (Q1 as stated has no uniqueness clause)
glues the sizes; (I7-S) with static components (V5) relates the forms for different `k`. The
lexicographic model fails (I7-S) (`k = 2`: `2 k(m) + T(2S) ≠ k(m) + T(S) + 2` in general,
`T(S) = S / (1 + S)`), so it does not refute this candidate. By ruling 97 the
candidate is stated on the Round domain.

## 5. `FirstTheoremIP4S`

### 5.1 Part 1 (`IPLogForm`): holds [proved in Lean]

Hypotheses used: (C2a), (C3), (C4a), (C5a), the separable form `f`, `F`, (I7-S), and
`AdditiveOuter`; (C1a), (C6a), (I1a) to (I4a) are not used. Let `α = f 1 > 0`.

1. By V5, (I7-S) at `(s, t₂)` with `t₂` in `k` goals reads `F(k X) = F(X) + F(k α)`, where
   `X = ∑ f` over the profile at `s`. By V4 the values `X` that occur are exactly `[α, ∞)`.
2. `G(y) := F(α y)` on `[1, ∞)`: `G(k y) = G(y) + G(k)` for integers `k ≥ 1`, and `G 1 = 0`.
3. Rational, then real multipliers: for integers `p, q ≥ 1` and `y ≥ q`,
   `G(p y / q) − G(y) = G p − G q`; with
   `G(r y) − G(y) = G(N r y) − G(N y)` for integers `N` this holds for every `y ≥ 1` with
   `r y ≥ 1`. By continuity of `F`, `L(r) := G(r y) − G(y)` is defined for real `r > 0`
   (any `y ≥ max(1, 1/r)`), strictly increasing, and `L(r r′) = L r + L r′`.
4. `AdditiveOuter` as stated gives `L = λ log₂`, `λ > 0`; so `F(X) = λ log₂(X / α)` on `[α, ∞)`,
   and `φ = f / α` gives `IPLogForm` (`φ 0 = 0`, `φ 1 = 1`).

### 5.2 Part 2 (`IPLogFormConvex` under (I5a)): fails as stated [proved in Lean:
`FindingIP4SConvexCounter`]

Counterexample. For `C` with (C1a) to (C6a), write `γ = γ_C`; take an integer
`k > max(1, γ / (1 − γ))`, `φ x = (x / γ)ᵏ / 2` on `[0, γ]`, affine from `1/2` to `1` on
`[γ, 1]`, and `I = log₂ ∑ φ(C)`. Every hypothesis holds: the separable form (`F = log₂`), (I1a) to
(I4a), (I7-S) (`log₂(k′ ∑φ) = log₂ ∑φ + log₂ k′`), and (I5a): a transfer within `[0, γ]` raises
`∑ φ` (strict convexity of `xᵏ`), one that ends at 1 also (`φ x + φ y < 1`), others leave `V₀`.
But the profiles `{1, 1}` and `{1, x}` force `λ = 1` and `φ′ = φ` on `[0, γ]` for any `λ`, `φ′`
of `IPLogFormConvex`; a convex `φ′` with these values has `φ′ 1 ≥ 1/2 + (k / 2γ)(1 − γ) > 1`,
against `φ′ 1 = 1`. With the paper's capability and `γ_h = 1/4`: `φ x = 8 x²` on `[0, 1/4]`.
Hence `¬ FirstTheoremIP4S`, without a hypothesis since Q3 is proved (`not_firstTheoremIP4S'`,
`Trial/Power/Axioms/FirstIPVerdictUncond.lean`, 24 December 2026).

### 5.3 Part 2 corrected [proved in Lean]

*Candidate conclusion* [adopted for the Round domain, ruling 98]: `IPLogForm` with `φ` strictly convex on `[0, c]` for every
capability `c < 1` that occurs (on the Round domain: on `[0, γ_C]`). Proof: (I5a) on the realised
profiles `{1, x, y}` and continuity give `φ(m − δ) + φ(m + δ) ≥ 2 φ m` on `[0, γ_C]`, so `φ` is
convex there; if it were affine on a subinterval, a transfer inside it would keep `∑ φ`, against
(I5a). On the SemiMarkov domain the printed part 2 holds with the premise (C01), that the
capabilities lie in `[0, 1]` (`smFirstTheoremIPC01`, [proved in Lean] from Q1 for sequences and
for lotteries and Q3).

## 6. `FirstTheoremIP34E`: holds as stated [proved in Lean: `firstTheoremIP34E`]

Hypotheses used: the paper's capability `paperC γ_h` with `0 < γ_h < 1`, the separable form,
(I5a), (I7-S), (I-RK) (from either disjunct, `AxiomI6ERandom.irk`, [proved in Lean]) and
`AdditiveOuter`. `InvariantGeneratorScale` is not used. Write `γ = γ_h`; here `γ_C = γ`.

1. *The gadget.* At the new state `inr 0` of `gadget M s₂ p 0` (`0 < p < 1`) the profile is that
   at `s₂` times `c = γ p ∈ (0, γ)`, together with `{1, 0, γ (1 − p)}` (the recursion of the
   paper's capability, `GACSim` on the old states, `gadget_wf`). (I-RK) and the separable form:
   `∑ f(m) < ∑ f(m′)` implies `∑ f(c m) < ∑ f(c m′)` for realised `m`, `m′`; the added entries
   cancel.
2. *Equalities are kept*: if `∑ f(m) = ∑ f(m′)`, perturb one entry in `(0, γ)` and pass to the
   limit (continuity of `f`).
3. *Jensen*: for `x, y, z, w ∈ [0, γ]` (profiles `{1, x, y}`, `{1, z, w}`), `f x + f y = f z + f w`
   implies the same after scaling by `c`. So `ψ_c := f(c · f⁻¹(·))` satisfies Jensen's equation on
   `[0, f γ]`, is continuous, hence affine; `ψ_c 0 = 0`. So `f(c x) = A(c) f(x)` on `[0, γ]`.
4. *A half-line Cauchy equation*: `H(u) = log f(γ e^{−u})`, `u ≥ 0`, satisfies
   `H(u + t) − H(u) = a(t)` for `t > s₀ = −log γ` (take `c = γ e^{−(t − s₀)}`). Shifting by
   `T > s₀` extends the independence of `u` to all `t ≥ 0`; continuity gives `H` affine. So
   `f x = β x^ζ` on `[0, γ]` with `ζ > 0`, `β = f(γ) / γ^ζ`.
5. *The entry 1*: choose `n` and `x ∈ (0, γ)` with `n f x = f 1`; the profiles `{1, 1}` and
   `{1, x, …, x}` (`n` entries `x`) have equal sums; after the gadget, `f c = n f(c x) = c^ζ f 1`,
   and `f c = β c^ζ`, so `f 1 = β`. Hence `f = β x^ζ` on `V₀`.
6. *The outer function*: Section 5.1 (it needs (C2a), (C3), (C4a), (C5a) for `paperC γ`, part of
   `PaperCSatisfies`, [proved in Lean, in the trial]) gives `F = λ log₂(· / β)`; so `I = λ log₂ ∑ C^ζ`.
7. `ζ > 1`: (I5a) on `{1, x, y}` within `[0, γ]` excludes `ζ ≤ 1`.

The docstring's remark that the sure version alone leaves a log-periodic family is not checked
here.

## 7. `FirstTheoremIPZ`: holds emptily [proved in Lean: `FindingIPZEmpty`, `firstTheoremIPZ`]

`IPSumFormGen` covers every human `h` of a member of `coverageDomain`, including one without goals
(value `F 0`); `coverageDomain` asks coverage only of relevant humans, and `HumanModel.par` makes a
human relevant in the product only where it is relevant in both components
(`SafeAgents/Models/Domains/Parallel/Product.lean`). Take component 1 with `h` relevant at a
terminal state `x₁` that lies in `k` goals, and component 2 with one terminal state `r` at which
`μ h` has no goals and is
not relevant. The side conditions of (I7-S) and (I7-Z) hold (for (I7-Z): the goal part of
`DecidedAtOnceFor` is empty, its event part holds if no draw starts at the terminal state `r`,
and no event is pending at the terminal state `x₁`). The pair has no goals for
`h`, so `F 0 = F(k f 1) + F 0` for every `k`, against `StrictMonoOn F (Set.Ioi 0)`. Hence the
separable form contradicts (I7-S) and (I7-Z) on `coverageDomain`, for every `I`; both parts hold
emptily. The instance (the two members, the matching, the times, and the product in
`coverageDomain`) is checked in Lean (`FindingIPZEmpty`). Also `Real.logb 2 0 = 0`, so the
paper's own power fails (I7-S) of the general layer at such a pair for `k ≥ 2`.

*Correction* (now the claim `FirstTheoremIPZRel`, Section 12, which holds emptily too; the repair
with content, `FirstTheoremIPZFaithful`, is proved, 25 December 2026): (I7-Z) and (I7-S) of the
general layer only for `h` relevant at `x₁` and
`μ h` relevant at `r`, as the SemiMarkov reading `AxiomI7ZSM` asks `h ∈ σ₁.humans`.

## 8. Domains

**Round** (the paper's claims, ruling 82 (c)): Sections 3 to 6.

**SemiMarkov.** The five statements are about the Round domain as a type (`RoundGACObject`,
`RoundIPObject` on `RoundModel`), except `FirstTheoremIPZ`, which is on the general layer. On the
SemiMarkov domain:

- GAC: the claim is `SMFirstTheoremGAC` ((S4), `Trial/Power/SemiMarkovReadings.lean`)
  with other readings, (C1c), (C2a), (C3-t), (C4-t), (C5a) for each duration, since (C1c) conflicts
  with (C3) read at states (M2) and (C4a) with (C3-t) (M3). As stated it holds emptily: no object
  meets (C1c), (C2a) and (C5a) there (`not_axiomsC1cC2aC5aSM`). With (C4-t) and (C5a) read on the
  steps at the end of the event it is `SMFirstTheoremGACEnd`, proved (`smFirstTheoremGACEnd`)
  without use of its two named hypotheses. The sketch: a step of duration 0 gives `f` [a
  sketch]: (C1c) makes compound steps of duration 0 equal to their reduced step, which with (C5a)
  gives the independence of the lottery theorem; the values fill `[0, 1]`, so
  `QuasiArithRepLottery` applies with `S = [0, 1]` and no extension. Sure steps of durations
  `d₁ + d₂` multiply the factors, and `AdditiveOuter` (after a change of variable) gives
  `a_d = aᵈ`.
- IP, first part: stated there as `SMFirstTheoremIPSep` and false under its named hypotheses
  (`not_smFirstTheoremIPSep`), since the axioms of the level C bind the values on the timed part
  only; with the premise (C01), that the capabilities lie in `[0, 1]`, it is proved, without
  (I7-S) (`smFirstTheoremIPSepC01`, from Q1 for sequences and for lotteries and Q3). The result
  differs from the Round domain (ruling 82 (c)). The second part without (I7-S) is not stated.
- `FirstTheoremIP4S`: with (C01), part 2 holds as printed (`smFirstTheoremIPC01`; Section 5.3).
- `FirstTheoremIP34E`: sure waits of every duration give the factors `e^{−ω d}`, which fill
  `(0, 1]`, so no random gadget is needed ((S5): `findingI6dPowerSMMono`, for the sum form with `f`
  strictly increasing on `[0, 1]`; `FindingI6dPowerSM`, without that premise, is false).
- Weights and readings: individual power is not weighted, and the forms sum over the goals of one
  human; the positive weights of the counted players (ruling 85 (b)) enter at level P, not here.
  Neither reading of T is read by GAC or IP. Durations of any law enter GAC only through the
  hitting-time law.

**Copying by round count, Tick.** Neither helps on the Round domain. A necessity statement does not
pass to a smaller domain: the axioms on the Round domain constrain fewer situations, so they are
weaker hypotheses; the failures of Sections 4 and 5 come from the gap that only the Round domain
has. The copy (ruling 84) carries statements on the Tick domain about objects of the general layer
(under `AxiomRoundCopy`), not statements about `RoundGACObject`. The Tick domain fills `[0, 1]` as
the SemiMarkov domain does (M6).

**Claims on the SemiMarkov and Tick domains to amend** (found while reading; [read off]; amended
as Section 12 records):

- `SMFirstTheoremGAC`, `FindingI6aPowerSM`, `FindingI6dPowerSM`, `SMZ2` and on the Tick domain
  `TickFirstTheoremGAC`, `FindingI6aPowerWC`, `TickZ2` take no named hypothesis, while their
  arguments cite Q1 to Q3 (quasi-arithmetic means, the scaling theorem, the logarithmic
  equation). By rule 8a a theorem that uses a named hypothesis takes it as an argument; as stated,
  their proofs would have to prove those theorems.
- `FindingI6dPowerSM` and `SMZ2` quantify over every `C : GACObject ℝ`, with no hypothesis at
  level C, while their arguments use the paper's capability (a wait multiplies it by the discount;
  the profile at the pair of a product). For `FindingI6dPowerSM` [a sketch]: with the paper's
  capability at rate 0 (the probability of reaching the goal), a sure wait changes no capability,
  so (I6d) holds for every `I` that is a function of the profile, `f x = x + x²` included, unless
  the profiles `{y}` that the claim asks are not realised (to check). Restate with `C` fixed to
  the paper's capability with a positive rate, or with level-C hypotheses.
- `SMZ2`: the sum form applies at admissible situations (`σ.Adm`), while `AxiomI7ZSM` asks only
  `ParAdm` of the product; whether the product is then admissible is to check.

## 9. Lean steps

Order: F (functional-equation steps on values, without models; plan task 3.8 (d)), R (realisation
on the Round domain), T (results). Sizes are rough estimates of new lines. Files [proposed]: the
named hypotheses in `SafeAgents/Axiomatics/Classical` (moved by the move of the trial); the F
steps, which need Mathlib only, in a file beside it, `SafeAgents/Axiomatics/Steps.lean`; the
closure lemmas of the operations in `SafeAgents/Models/` beside the operations; R and T in
`SafeAgents/Power/Axioms/` (`Realise.lean`, `FirstGAC.lean`, `FirstIP.lean`). The layout of the
move prevails.

| Step | Declarations | Needs | Lines |
|---|---|---|---|
| F1 | `lagSign`, `lagSign_le_iff`, `sign_sub_eq_of_lt_iff` (Section 3 (G)) [proved] | Mathlib | 145 |
| F2 | `jensen_affine_Icc`: continuous Jensen on an interval is affine [proved] | Mathlib | 35 |
| F3 | `halfLine_affine` (Section 6, step 4) [proved] | F2 | 40 |
| F4 | `logOuter_of_multipliers` (Section 5.1, steps 2 to 4) [proved] | `AdditiveOuter` | 140 |
| F5 | lotteries: `T` (`gapRetract`), `lotteryRep_gap` [proved] | `QuasiArithRepLottery` | 270 |
| F6 | `replace_common_part`, `lotteryIndep_of_replace` [proved] | F1, F5 | 270 |
| F7 | `strictConvexOn_Icc_of_transfer` (Section 5.3) [proved] | Mathlib | 55 |
| R0 | `prodStatic_wf`, `gadget_wf` [proved] | `Models/` | 350 |
| R1 | R1 to R4 and their well-formedness [proved] | R0 | 700 |
| R2 | `GACSim` and its four instances [proved] | R1 | 350 |
| R3 | V1 to V5 [proved] | R1, R2 | 300 |
| T1 | `FirstTheoremGAC`, the theorem `firstTheoremGAC` [proved] | F1, F5, F6, R3 | 266 |
| T2 | `FindingIPLexCounter`, with `lexIP`: Section 4 [proved] | R3, `FindingI6aEmpty` | 310 |
| T3 | `logOuter`: C axioms, separable form, (I7-S) give `IPLogForm` [proved] | F4, R3 | 170 |
| T4 | `FindingIP4SConvexCounter`, with `convexCounterIP`: Section 5.2 [proved] | R3 | 396 |
| T5 | `PaperCSatisfies`, the paper's capability on gadgets [proved] | R2 | 660 |
| T6 | `FirstTheoremIP34E`, the theorem `firstTheoremIP34E` [proved] | F2, F3, F7, T3, T5 | 407 |
| T7 | `FindingIPZEmpty`, `firstTheoremIPZ`: Section 7, general layer [proved] | the product | 180 |

F1 to F3 and F7 are in `SafeAgents/Axiomatics/Steps.lean` (15 December 2026; 474 lines with the
shared part: a maximum principle, the gap to the chord, and Jensen's theorem on an interval,
`convexOn_Icc_of_midpoint` and `strictConvexOn_Icc_of_midpoint`, which Mathlib lacks). F3 goes
through F2 (one shift by `T > max s₀ 0` gives Jensen's equation on every `[0, R]`); F7 takes one
transfer and one limit at the midpoint, then the strict maximum principle, not the route of
Section 5.3, and also gives step 7 of Section 6 (`ζ > 1`). Without continuity F7 fails (by hand:
`x² + A x` with `A` additive and not linear). Step T6, step 3, supplies the continuity of `ψ_c`
that F2 needs (the T6 paragraph below).

F4 is appended to `SafeAgents/Axiomatics/Steps.lean`, F5 and F6 are in
`SafeAgents/Axiomatics/Lotteries.lean` (15 December 2026; standard axioms; the named hypotheses
are arguments, rule 8a; `Lotteries.lean` has 705 lines, 110 of them shared lemmas on the mass,
the expectation and mixtures).

- F4, `logOuter_of_multipliers`: for `α > 0`, `F` continuous and strictly increasing on `[α, ∞)`
  with `F (k X) = F X + F (k α)` for integers `k ≥ 1` and `X ≥ α` is `λ log₂ (· / α)` there,
  `λ > 0`; `logOuter_of_multipliers_one` is the form in `G`. Step 3 is taken in the other order:
  the rational multipliers, then the real ones by density, give `G (a b) = G a + G b` on
  `[1, ∞)`, and then `L x = G (x m) − G m` (any `m ≥ 1` with `x m ≥ 1`). T3 applies it with
  `α = f 1`, the hypothesis being (I7-S) with V5 on the sums `X ≥ α` that V4 realises.
- F5, `lotteryRep_gap`: given `QuasiArithRepLottery`, for `a ≤ b < c` a `Φ` with its four
  hypotheses on `V = [a, b] ∪ {c}` (continuity on the sure outcomes asked on `[a, b]` only) has
  the form `Φ ℓ = F (E_ℓ f)` on the lotteries on `V`, with `f` on `[a, c]` and `F` on
  `[f a, f c]` (for `a = 0`, `b = γ_C`, `c = 1`, the sets of `GACForm`). `T` is `gapRetract`
  (linear, `gapRetract_eq_self`, `gapRetract_mem`), item (I) is `lotteryExp_image_Icc`. Unlike
  item (H), `Φ ∘ T` is increasing on `[γ_C, 1]` by the independence (`mix_strictMonoOn`), not by
  raising the mass on 1, so T1 needs the monotone part of (C5a) between sure outcomes only.
- F6, `replace_common_part`: the replacement of one atom, for non-negative `μ₁`, `μ₂` (the form
  of (C6a)), gives that of a common part by any part of the same mass; the coupling is built one
  atom at a time, the weight `min (ρ x) (ρ' y)` moving from `x` to `y`. Also proved, the second
  part of item (G), `lotteryIndep_of_replace`: with F1 and continuity along mixtures, the
  replacement gives the independence of `QuasiArithRepLottery`. So T1 supplies, for `Φ` the
  capability of a law on `V₀` (each realised, V2): the monotone part of (C5a) between sure
  outcomes, its continuous part on the sure outcomes in `[0, γ_C]` and along mixtures, and
  (C6a); F6 and F5 then give `f` and `F`.

R0 is in `SafeAgents/Power/Axioms/Gadgets.lean` (about 100 lines), beside `prodStatic` and
`gadget`, which the move placed there; `SafeAgents/Models/` cannot import that layer. R1 to R3
are in `SafeAgents/Power/Axioms/Realise.lean` (15 December 2026; standard axioms; 1 135 lines).
The axioms of the level C are arguments.

- R1: `succModel`, `lawModel`, `profileModel`, `staticModel`, each with `_wf` (and `_adm`, or
  `staticModel_isStatic`). The goal `g₀` is `none`. `lawModel ℓ qOf` takes a probability law `ℓ`
  with finite support; every value `v ≠ 1`, 0 included, leads to a branch `br q`, `q ∈ [0, 1]`,
  so every state has a probability law. `profileModel` gives the human one more action, `none`,
  believed under `g₀`, so that its menu is not empty when `n = 0`.
- R2: `GACSim` asks the agreement on a set `R` of states that contains the states charged by the
  step laws from `R`, and the step laws only at states outside the goal that are not terminal.
  Instances: `GACSim.addGoal`, `GACSim.prodStatic`, `GACSim.gadget`, and for the branches
  `GACSim.lawBranch` (R2) and `GACSim.profileBranch` (R3); each takes `R` all states.
- R3: `LemmaV1` to `LemmaV5`, with `gacCurve` (`c`), `gacGap` (`γ_C`), `gacValues` (`V₀`) and
  `gacInv`, a right inverse of `c` on `[0, γ_C]`. V1 uses (C2a), (C3) and (C5a), V5 (C2a), (C3)
  and (C4a), V2 to V4 all four. V4 takes the entry 1 from coverage and (C3), not from
  `FindingProfileHasOne`. V5 holds for every well-formed second component, static or not, with
  `k = goalCount h t₂`, since the product never moves it.

T1 is in `SafeAgents/Power/Axioms/FirstGAC.lean` (15 December 2026; standard axioms; 266 lines),
with `FirstTheoremGAC`, moved there from the trial unchanged (rule 37), and the theorem
`firstTheoremGAC : FirstTheoremGAC`; the proof follows Section 3, and (C1a) is not used. `Φ` is
`gacOfLaw`: the capability of a realised step with the law, the same for all steps by (C4a)
(`gacOfLaw_eq`), and 0 for a law not realised; every lottery on `V₀` is realised (V2).
`gacOfLaw_rep` checks the hypotheses of F5 for `Φ` on `V₀` (item (G)): the monotone part of (C5a)
between sure outcomes only, as F5 says; its continuous part through the Lévy distance, on the sure
outcomes in `[0, γ_C]` (`nearLaw_single`) and along mixtures, whose distribution functions differ
by at most `|α − α′|` (`nearLaw_mix`); and (C6a) on the four realised laws as the hypothesis of
F6. Item (I): `F (f 0) = Φ δ₀ = c 0 = 0` and `F (f 1) = Φ δ₁ = γ_C < 1` (V1); at a state outside
the goal that is not terminal the law of the next capability is a lottery on `V₀` (V3), and its
expectation of `f` is that under the step law (`valueLaw_sum_mul`). No departure from Section 3
beyond those of F5 recorded above.

T3 and the corrected part 2 of Section 5.3 are in `SafeAgents/Power/Axioms/FirstIP.lean` (15
December 2026; standard axioms; 330 lines), with `RealisedCap`, `IPLogFormConvexRealised` and
`FirstTheoremIP4SRound`, moved there from the trial unchanged (rule 37), and the theorem
`firstTheoremIP4SRound : FirstTheoremIP4SRound`; (C1a), (C6a) and (I1a) to (I4a) are not used.
`FirstTheoremIP4S` stays in the trial: its second part is false on the Round domain (Section 5.2).

- T3: `logOuter` takes (C2a), (C3), (C4a), (C5a) for any `C`, the inner and outer functions of a
  sum form with the properties of `IPSeparable` (as arguments, so that T6 keeps its `f`), (I7-S)
  and `AdditiveOuter`; it gives `F X = λ log₂ (X / f 1)` on `[f 1, ∞)` and the sum form with
  `φ = f / f 1` and the outer function `λ log₂`. `ipLogForm_of_separable` is the form `IPLogForm`.
  Section 5.1 is followed: step 1 is `sepSum_mul_static` ((I7-S) at the root of R3 composed with
  R4 in `k` goals, V5); every `X ≥ f 1` is a realised sum, with equal entries in `[0, γ_C]`
  (`exists_list_sum_eq`, by V1 and the intermediate value theorem); steps 2 to 4 are F4. The sums
  over the realised profiles are at least `f 1` (`le_sum_capProfile`, by V4).
- The corrected part 2: by `strictConvexOn_of_logForm`, with (I5a) the inner function of any
  `IPLogForm` is strictly convex on `[0, γ_C]`: F7 on the profiles `{1, x, y}` and
  `{1, x − δ, y + δ}` (V4), since `λ > 0` and `log₂` is strictly increasing;
  `ipLogFormConvexRealised_of_logForm` gives `IPLogFormConvexRealised`, as every capability
  `c < 1` that occurs lies in `[0, γ_C]` (V3). The route is that of F7 recorded above, not the
  limit and the affine pieces of Section 5.3; no other departure.

T5 is in the trial file `SafeAgents/Power/Axioms/PaperC.lean` (15 December 2026; standard axioms;
660 lines), with `PaperCSatisfies`, moved there from `Trial/Power/Axioms/Findings.lean` unchanged
(rule 37), and proved; it stays in the trial with the paper's formulas until Phase B
(`notes/phase-a-move.md`). `paperC` is the expectation of `limitIHit` (`γ_h^τ`, or 0) over the
trajectories; the law of the trajectories splits one step at a time
(`RoundModel.expect_restLaw_step`: a cut at the rank or beyond denotes the law), so `paperC_step`
gives `C(s) = γ_h E C(s′)` outside the goal and the terminal states, and a realised law `ℓ` is a
probability on `[0, 1]` with the capability `γ_h E_ℓ x` (`paperC_gacStep`). From this (C4a), the
monotone part of (C5a) and (C6a); (C1a) from the definition, (C2a) since `γ_h^τ > 0`, (C3) since
the capability is at most `γ_h` outside the goal. The continuous part of (C5a) is not read off:
two laws on `[0, 1]` within `δ ≤ 1/2` in the Lévy distance have means within `4 δ`
(`abs_expect_sub_le_of_nearLaw`, by integrating the distribution functions over `[-1, 2]`), so
`δ = min (1/2) (ε/8)` serves. For T6 (Section 6, step 1), `paperC_gadget_zero_old`,
`paperC_gadget_zero_new` and `capProfile_paperC_gadget` take `gadget M s₀ p q` with any `q`: the
profile at `inr 0` is that at `s₀` scaled by `γ_h (p + γ_h q)`, together with `1`, `γ_h q` and
`γ_h (1 − p − q)`; for `q = 0`, the scale `γ_h p` and `{1, 0, γ_h (1 − p)}` of step 1. The old
states keep their capabilities by `GACSim.gadget` with `PaperCSatisfies` (the only use of R2), and
the new goals have the capability 0 there ((C2a)). No other departure.

T2 is in `Trial/Power/Axioms/Counters.lean` (15 December 2026; standard axioms; about 310 lines),
with `FindingIPLexCounter` proved as stated (rule 37); (C1a) and (C6a) are not used. Section 4 is
followed, one helper per part (`lexI1a` to `lexI6a`, `lexNotSeparable`), on facts about
`lexPower` that hold for every profile: `k + S / (1 + S)` orders the pairs `(k, S)`
lexicographically, and a common entry adds the same to both `k` or to both `S`
(`lexPower_cons_lt_iff`; so (I3a) holds for profiles of any sizes, which is (I3b)). A realised
power is `lexPower` of the profile, whose entries lie in `V₀` (`LemmaV3`); `LemmaV4` realises
`{1, 1}` and `{1, γ_C, …, γ_C}`. The continuity in (I2a) takes `δ ≤ 1 − γ_C` with
`δ (2 n + 2) ≤ ε`, `n` the size of the profile: `k` stays, `S` moves by at most `2 δ` per entry
(`lexNear`), and `S ↦ S / (1 + S)` is 1-Lipschitz on `[0, ∞)`. (I5a) uses only that no entry
exceeds 1: a transfer that ends at 1 raises `k`, any other keeps `k` and raises `S` by
`2 δ (y − x) + 2 δ²`. (I4a) takes the joint law of the new goal, which `GACSim.addGoal` asks, from
the well-formedness of the model with it. No other departure.

T4 is in `Trial/Power/Axioms/Counters.lean` (15 December 2026; standard axioms; 396 lines),
with `FindingIP4SConvexCounter` proved as stated (rule 37); (C1a) and (C6a) are not used.
Section 5.2 is followed. The realised profiles are read off by `LemmaV4` (`sumForm_ipAt`, before
step U6 the private `convexCounter_ipAt`:
the entries lie in `V₀`, the power is `log₂ ∑ φ`, and the sum is at least `φ 1 = 1`). The
continuity in (I2a) is the uniform continuity of `φ` on `[0, 1]` with that of `log₂` at the sum;
(I4a) is `GACSim.addGoal`, the joint law of the new goal taken from the well-formedness of the
model with it; in (I7-S) `LemmaV5` gives `k′ X` at the pair, and the static component has the sum
`k′` ((C3) in its goals, (C2a) outside them). (I5a): within `[0, γ]` by two adjacent slopes of
the strictly convex `xᵏ` (`strictConvexOn_pow`), and a transfer that ends at 1 by
`φ x < φ y ≤ 1/2`. One departure, in the last part: in place of the slope `k / (2 γ)` of `φ` at
`γ` from the left, a limit, one chord serves: at `t = γ / (1 + a)`, `a = (k (1 − γ) − γ) / k`,
the slope of `φ` over `[t, γ]` exceeds `1 / (2 (1 − γ))`, the slope of `φ′` over `[γ, 1]`, by
Bernoulli's inequality `(1 + a)ᵏ ≥ 1 + k a` (`convexCounter_slope`); so the convexity of `φ′` is
used at `t`, `γ` and 1 only. No other departure.

T6 is in the trial file `Trial/Power/Axioms/FirstIP34E.lean` (15 December 2026; standard axioms;
407 lines), with the theorem `firstTheoremIP34E : FirstTheoremIP34E`; the claim stays in
`Trial/Power/Axioms/FirstTheorems.lean` with `paperC` until Phase B. `InvariantGeneratorScale` is
not used, nor (C1a) and (C6a); of the disjunction only (I-RK). Section 6 is followed. Step 1 is
the gadget with `q = 0` before the root of R3 for lists on `V₀`, with `capProfile_paperC_gadget`;
step 2 adds an entry `ε → 0` on one side instead of perturbing one; step 3 takes Jensen's equation
for `ψ_c` from the pairs `{x, y}`, `{z, z}`, and the continuity of `ψ_c` that F2 needs from the
inverse of `f` on `[0, γ_C]`, an order isomorphism onto `[0, f γ_C]` and so continuous
(`OrderIso.continuous`); step 4 is F3 with `s₀ = −log γ_h`. `γ_C = γ_h` is not used: steps 3 and
4 work on `[0, γ_C]`. Step 6 (T3) comes before step 7, which takes F7 through
`strictConvexOn_of_logForm` and one midpoint, `φ (γ_C / 2) < φ γ_C / 2`, so `2^ζ > 2`; step 5
compares `{1}` with the equal entries of `exists_list_sum_eq`. No other departure.

T7 is in `Trial/Power/Axioms/Counters.lean` (15 December 2026; standard axioms; about 180 lines),
with `FindingIPZEmpty` proved as stated (rule 37) and, below it, the theorem
`firstTheoremIPZ : FirstTheoremIPZ`, which holds emptily (`AdditiveOuter` and (I6-D) are not
used). The instance is that of Section 7 with the times 0, in one form: the signature has no
event types (`ipzEmptySig`), so no model over it, the product included, has a draw, and the
well-formedness of the product, its policy, the terminal states and the side conditions of (I7-Z)
and (I7-S) follow from the empty type of draws; `parA_wf`, a trial `sorry`, is not used. Both
components have one state; the human has the goals `0, …, k − 1` in the first, where it is
relevant, and no goal in the second, where it is not (`ipzEmptyRecord`); so the product has no
goal and no relevant human for it. `gac` is 1 in the goal, so the sums are `k f 1`, 0 and 0, and
`k = 1`, `k = 2` give the contradiction. No other departure.

Total about 5 000 lines; GAC (F1, F5, F6, R1 to R3, T1) about 2 100. T2 needs `FindingI6aEmpty` and
`FindingProfileHasOne` (both proved, 15 December 2026, and moved to
`SafeAgents/Power/Axioms/Findings.lean`). The statements of T2, T4 and T7 are in
`Trial/Power/Axioms/Counters.lean`, reviewed by the main session (15 December 2026, rule 37) and
proved as stated: they say what Sections 4, 5.2 and 7 mean, and none is vacuous (T2 and T4 hold for
every `C` with (C1a) to (C6a), the paper's capability among them by T5; T7's hypothesis holds for
some `I`). T7 is stated for every family of rules, which `FirstTheoremIPZ` is a case of. That the
statements T2 and T4 refute are false needs one such `C`, the paper's capability (T5). The corrected
part 2 of Section 5.3 is proved (about 65 lines with F7; the T3 paragraph above); the Round
candidate of Section 4 (ruling 97) is proved since (`firstTheoremIP7S`; Section 11, point 1).

**What would change the plan.** `RoundModel.WF` asks the laws of the form, goal lists without
repetition, joint laws for the believed behaviours (which may depend on the goal, as R3 uses) and
coverage [read off]; R1 to R4 are built to meet these. A model that is not well formed changes the
realisation, not a statement. `addGoal` keeps the targets and believed behaviours of the old goals
[read off], so `GACSim` applies to it; if it failed for another operation, V5 or step 1 of
Section 6 would need another argument. A gap in the hand proofs of Sections 3, 5.1 or 6 found in
Lean makes the statement go back to review with the reason (rule 37); no statement is reworded by
a proof.

## 10. For review (rule 37)

1. `FirstTheoremIP`: false as stated (Section 4); part 4 holds emptily. The finding T2 states why.
2. `FirstTheoremIP4S`: part 2 false as stated (Section 5.2); candidate correction in Section 5.3.
3. `FirstTheoremIPZ`: holds emptily (Section 7); candidate correction there.
4. `FirstTheoremIP34E` holds with `InvariantGeneratorScale` unused; the statement need not change.
5. The SemiMarkov and Tick claims of Section 8: named hypotheses as arguments; `C` fixed or
   constrained in `FindingI6dPowerSM` and `SMZ2`.

## 11. Points for the user

1. **Proposition 2, first part, on the Round domain.** The paper's claim that (I1) to (I4) give
   the separable form is false there (Section 4), because of the gap in the capabilities; on the
   SemiMarkov domain, where ruling 82 (c) asks it to be stated, it holds with the premise (C01)
   and fails without it (Section 8). Options:
   (a) on the Round domain, record the finding only; the corrected statements keep the separable
   form as a hypothesis, as `FirstTheoremIP4S` and `FirstTheoremIP34E` already do;
   (b) as (a), and also state a Round candidate in which (I7-S) is added to (I1) to (I4).
   Recommendation: (a). The Round statements that follow already assume the separable form, and
   the proof of (b) is not even sketched to the end.
   *Decided* (ruling 97, 15 December 2026): (b). The candidate is stated with the name
   `FirstTheoremIP7S`, a statement only (after step T2 of Section 9); it stays open until the
   gluing is checked. *Proved* (17 December 2026, steps U12 to U14 of
   `notes/phase-a-ip-findings.md`): `firstTheoremIP7S`, in `SafeAgents/Power/Axioms/FirstIP7S.lean`.
2. **The conclusion of part 2 of `FirstTheoremIP4S` on the Round domain.** The inner function
   cannot be strictly convex on all of `[0, 1]` (Section 5.2). Options: (a) strictly convex on
   `[0, c]` for every capability `c < 1` that occurs (Section 5.3; holds by hand); (b) no part 2
   on the Round domain, part 2 only on the SemiMarkov domain. Recommendation: (a): it keeps what
   (I5) says about the capabilities that occur, and its proof is short.
   *Decided* (ruling 98, 15 December 2026): (a).

## 12. Record: the statements repaired (15 December 2026)

*Status (25 December 2026).* `SMZ2` and `SMP8Z` hold only emptily (`Trial/Power/Z2Empty.lean`). With
(I7-Zm) and (P8-Zm), asked only of products at which the capabilities multiply
(`Trial/Power/Z2Match.lean`), the claims are proved with content: `smZ2MatchNonneg`, formula (2) on
the timed part, with `0 ≤ f` on `[0, 1]`; `smP8ZMatch`, `P = μ I` on the whole domain. So are their
forms at the end of the event with (CD-t) or (CF-t) (`smZ2CDtEndMatch`, `smP8ZCDtEndMatch`,
`smZ2CFtEndMatch`, `smP8ZCFtEndMatch`). On the general layer formula (2) does not meet (I7-Z), nor
its sum (P8-Z) (`not_axiomZGen_powIP`); (I7-Zf) and (P8-Zf) are the variants there; formula (2) and
its sum meet them (`firstTheoremIPZFaithful_nonempty`, `axiomP8ZGenFaithful_sumOf_genPaperIP`).

The trial statements of Sections 4 to 8 and of rulings 97 and 98, repaired as statements only (no
proof; a claim is a `def … : Prop` and adds no `sorry`). [checked], after each of the four
rounds below: `lake build Trial` completed; the warnings "declaration uses `sorry`" are 152, as
before. The other marks are those of this note.

**Repaired.**

- `FirstTheoremIP` (`Trial/Power/Axioms/FirstTheorems.lean`): the docstring says that the first
  and second parts fail too (Section 4), and names `FirstTheoremIP7S`; the statement is unchanged.
- `FirstTheoremIP7S` (new, ruling 97): `QuasiArithRepSeq`, (C1a) to (C6a), (I1a) to (I4a) and
  (I7-S) give `IPSeparable` on the Round domain; open on that day, proved since
  (`firstTheoremIP7S`). Q1 for sequences is its only named hypothesis.
- `FirstTheoremIP4S`: the docstring says that its second part is false on the Round domain
  (Section 5.2) and is kept for the SemiMarkov domain (ruling 98); the statement is unchanged.
  `FirstTheoremIP4SRound` (new, ruling 98): the same hypotheses, the first part unchanged, the
  second part `IPLogFormConvexRealised`: `φ` strictly convex on `[0, c]` for every `c < 1` with
  `RealisedCap C 𝒟 c` (a capability of a goal at a state of an admissible pair).
- `FirstTheoremIPZ` (`Trial/Power/Axioms/Parallel.lean`): the docstring says that it holds
  emptily (Section 7); the statement is unchanged. `AxiomI7ZGenRel`, `AxiomI7SGenRel` (new):
  `AxiomI7ZGen`, `AxiomI7SGen` with `h ∈ H₁.relevant x₁` and `μ h ∈ H₂.relevant r` (or `x₂`);
  `FirstTheoremIPZRel` (new): `FirstTheoremIPZ` with these two in place of the unrestricted ones.
- Named hypotheses (rule 8a, ruling 99) added as arguments: `SMFirstTheoremGAC`
  (`QuasiArithRepLottery`, `AdditiveOuter`; Section 8), `TickFirstTheoremGAC`
  (`QuasiArithRepLottery`; (M4), step 2; durations 0 and 1 need no logarithmic equation), `SMZ2`
  and `TickZ2` (`AdditiveOuter`; (M13), step 3). `Trial/Power/TickReadings.lean` now imports
  `SafeAgents.Axiomatics.Classical`.

**Choices put for review (rule 37)**, settled in the second round below.

1. *Q2 in `FindingI6aPowerSM`, `FindingI6aPowerWC`, `FindingI6dPowerSM`.* Their arguments ((M8),
   (S5)) cite the scaling theorem only; the separable form is a hypothesis and the outer function
   is not fixed, so neither Q1 nor Q3 enters. The trial's Q2, `InvariantGeneratorScale`, is no
   named hypothesis (rule 8a, ruling 99). Options: (a) take it as an argument, as `FirstTheoremIP`
   and `FirstTheoremIP34E` do; (b) none, the step to be proved directly, as steps 2 to 4 of
   Section 6 do on the Round domain with F2 and F3.
2. *Level C of `FindingI6dPowerSM` and `SMZ2`.* The readings of the level C on the SemiMarkov
   domain do not suffice [a sketch]: for `g` continuous and strictly increasing on `[0, 1]` with
   `g 0 = 0`, `g 1 = 1`, the capability `C = g⁻¹(E a^(τ_g − t))` satisfies (C1c), (C2a), (C3-t),
   (C4-t) and (C5a) (it has `SMGACForm` with `f = g`); a sure wait multiplies `g(C)`, not `C`, by
   `a^d`, so `I = ∑ g(C)²` meets the hypotheses of `FindingI6dPowerSM` with the inner function
   `g²`, which for `g x = (x + x²) / 2` is no power. For `SMZ2` the profile at a pair is likewise
   multiplicative in `g(C)`. Options: (a) `C` fixed to the paper's capability with a positive
   rate (Section 8); (b) those readings and `f` of `SMGACForm` a power. The same gap is in
   `TickZ2`, whose argument (M13) uses (1) in time, and, where the premise of (I6a) is realised
   only for special profiles ((M8), [open]), in `FindingI6aPowerSM` and `FindingI6aPowerWC`.
3. *`Adm` against `ParAdm` in `SMZ2`.* Step 2 of (M13) reads the sum form at the fresh pair of a
   product; `SMIPSumForm` gives it at situations with weak coverage at every `parStart` state,
   `AxiomI7ZSM` asks weak coverage only at `parFreshStart`. Options: (a) a further hypothesis, the
   sum form at the fresh pairs of the `ParAdm` products of (I7-Z); (b) a lemma that the products
   the proof uses are admissible (by hand for components with one draw at each start state, open
   in general: `notes/semi-markov-domain.md`, Section 10, item 1). `TickZ2` has the same gap.
4. *The outer function of `SMIPSumForm` and `TickIPSumForm`* [by hand]. Both ask `StrictMono F`
   on the whole line. With `f` continuous and `f 0 = 0`, `F (f y)` stays bounded for `y` near 0,
   while the conclusion of `SMZ2` and `TickZ2` gives the profile `{y}` the power `λ ζ ld y`;
   wherever such profiles are realised (under weak coverage, for the paper's capability), the
   conclusion contradicts the hypothesis, and the two claims can hold only where their hypotheses
   fail. A sum form with `F` strictly increasing on `(0, ∞)` only, as `IPSeparable` has, would
   avoid this; the two forms are library definitions (rule 37).
5. *`F 0` in `FirstTheoremIPZRel`* [a sketch]: the separable form leaves `F 0` free, the value at
   a mover without goals or with all its capabilities 0 (the robot among them), and the restricted
   (I7-Z) speaks only of humans relevant at both states; formula (2) gives such movers 0. A power
   equal to formula (2) where the sum is positive and to another constant elsewhere meets the
   hypotheses of part (a) if formula (2) does, and fails its conclusion. Options: the conclusion
   for relevant humans only, or `F 0 = 0` among the hypotheses.
6. *Names and codes.* `FirstTheoremIP7S` is ruling 97's; the other new names are chosen here. The
   restricted axioms have no code in Section 2 of `notes/power-axiomatics.md` yet.

**Repaired, second round (15 December 2026).** The choices above, settled by the main session
under the standing rule of `HANDOVER.md`, Section 7; item 4 by ruling 100.

- *Q2* (item 1, option (b)): `FindingI6aPowerSM`, `FindingI6aPowerWC` and `FindingI6dPowerSM`
  take no named hypothesis for the scaling step; their docstrings say that it is to be proved
  directly, as steps 2 to 4 of Section 6 do with F2 and F3 (`SafeAgents/Axiomatics/Steps.lean`).
  As stated the three are false, since their sum forms do not ask `f` increasing
  (`not_findingI6aPowerSM`, `not_findingI6aPowerWC`, `not_findingI6dPowerSM`); with `f` strictly
  increasing on `[0, 1]` they are proved (`findingI6aPowerSMMono`, `findingI6aPowerWCMono`,
  `findingI6dPowerSMMono`).
- *Level C* (item 2, option (b)): `SMGACPowForm` and `TickGACPowForm` (new):
  `C = (E a^(τ_g − t))^s` with `s > 0` and `0 < a < 1` at the start states of admissible
  situations, which is `SMGACForm` (`TickGACForm`) with `f x = x^(1/s)` [by hand]; `s = 1` is the
  EMPO paper's capability. `FindingI6aPowerSM`, `FindingI6dPowerSM`, `SMZ2`, `FindingI6aPowerWC`
  and `TickZ2` take it (plan task 3.8 (d): each level on the forms below it). "Fixed" is read as
  "a power": the counter-model of item 2 needs `f` not a power, and with `C` a power of formula
  (1) in time a wait scales `C` and the capabilities at a pair of (I7-Z) multiply [a sketch].
  `f = id` is the case `s = 1`, the form that (CF), (CR) and (CD) of
  `notes/power-axiomatics.md`, Section 2, select on the Round domain [by hand].
- *`Adm` against `ParAdm`* (item 3, option (a)): `SMIPSumFormPar` and `TickIPSumFormPar` (new):
  the sum form at the pairs of the proviso of every `ParAdm` product of (I7-Z), over the goals
  of the human in the product. `SMZ2` and `TickZ2` take it.
- *The outer function* (item 4): ruling 100 corrected `SMIPSumForm` and `TickIPSumForm` in the
  library; no trial statement changed for it.
- *`F 0`* (item 5, the first option): `IPPaperFormGenRel` (new), formula (2) for relevant humans
  only, is the conclusion of both parts of `FirstTheoremIPZRel`; `F 0 = 0` is not assumed. On
  `coverageDomain` a relevant human has a goal that contains the state, of capability 1 (`gac` is 1
  in the goal), so its sum is at least `f 1` [by hand]. A conclusion at every positive sum would
  fail [a sketch]: a human that is not relevant can have a sum in `(0, f 1)`, where (I7-Zr) and
  (I7-Sr) leave `F` free. *Doubt* (24 December 2026), settled in Lean on 25 December: on
  `coverageDomain`, which asks nothing of the record's own policies (`H.cond`, `H.joint`), every
  real number is a capability (`coverageDomain_cap_any`). The claim is proved all the same
  (`firstTheoremIPZRel`), but it holds emptily, like the repair that asks the laws of the record,
  `FirstTheoremIPZRelRec`: (I7-Zr) and (I7-Sr) contradict the separable form for the paper's
  capability (`FindingIPZRelEmpty`, `Trial/Power/Axioms/FirstIPVerdictZEmpty.lean`). The repair with
  content is in `notes/power-axiomatics.md`, Section 2, at (I7-Zr).
- *Codes* (item 6): (I7-Zr) for `AxiomI7ZGenRel` and (I7-Sr) for `AxiomI7SGenRel`, in
  `notes/power-axiomatics.md`, Section 2.

**Found in the second round** (level P, outside the first theorems of GAC and IP).
`FindingP5aExpSM` and `FindingP5aExpWC` cite the translation theorem, the named hypothesis
`InvariantGeneratorShift` (rule 8a), and do not take it; it asks `f` continuous and strictly
increasing on the line, which `SMPPSumForm` and `TickPPSumForm` do not give, so taking it needs a
choice of hypotheses on `f`. These two and `SMP8Z`, `TickP8Z` take no form of the levels below
(plan task 3.8 (d)); `SMP8Z` and `TickP8Z` ask `P = Ψ(I)` at `Adm` situations, while
`AxiomP8ZSM` and `AxiomP8Z` speak of `ParAdm` products, the gap of item 3.

**Repaired, third round (15 December 2026).** The level P as its counterpart at the level I was
settled in the second round, under the same standing rule.

- *No named hypothesis* (as Q2): `FindingP5aExpSM` and `FindingP5aExpWC` take none; their
  docstrings say that the translation step is to be proved directly, by the shift equation on a
  half-line (F3, `halfLine_affine`), as step 4 of Section 6 does, and that
  `InvariantGeneratorShift` is not taken since the forms of (A-P) do not give its hypotheses on
  `f`.
- *The forms below* (as the level C in the second round): `SMIPPaperForm` and `TickIPPaperForm`
  (new), formula (2) with `λ > 0` and `ζ > 1` on every realised profile, the conclusion of `SMZ2`
  and `TickZ2`. `FindingP5aExpSM`, `FindingP5aExpWC`, `SMP8Z` and `TickP8Z` take it with
  `SMGACPowForm` (`TickGACPowForm`). Under both, one wait moves every `I_h` by the same `δ < 0`
  ((M8)), and the powers at the states of the proviso fill the line ((M13)) [a sketch].
- *`Adm` against `ParAdm`* (as item 3): `SMPPOfIPPar` and `TickPPOfIPPar` (new), the relation
  `P = Ψ(I)` at the pairs of the proviso of every `ParAdm` product of (P8-Z); `SMP8Z` and
  `TickP8Z` take it.

**Open after the third round.** The direct translation step, like F3, needs `f` continuous, and
`SMPPSumForm` and `TickPPSumForm` gave no regularity of `f` (only `F` strictly increasing).

**Repaired, fourth round (15 December 2026)**, under the standing rule; the same slip as ruling
100, in the library forms of (A-P), which this round alone changes in `SafeAgents/`.

- *The slip* [by hand]: `SMPPSumForm` and `TickPPSumForm` asked `StrictMono F` on the whole line
  and nothing of `f`. Written with `F` increasing, the EMPO paper's `P = −ld ∑_h 2^(−ξ I_h)` has
  `f x = −2^(−ξ x)` and `F y = −ld(−y)` on the negative sums; that `F` is unbounded as `y → 0⁻`,
  so no `F` strictly increasing on the whole line agrees with it there. That the paper's `P` has
  no other such representation (`f` unique up to a positive factor, since the profiles have
  different sizes) is [a sketch].
- *The repair*: both forms now ask `Continuous f` (the individual powers range over the line,
  and Q1, `QuasiArithRepSeq`, delivers continuous inner functions) and `StrictMonoOn F S`, with
  `S` the set of the sums `(m.map f).sum` over the realised profiles (`SMPPAt`, `TickPPAt`). No
  ruling or plan passage prescribes another form of (A-P); the Round form `PPExpForm` fixes the
  inner function and asks `F` strictly decreasing on the positive reals.
- *The paper's `P` meets the repaired form* [by hand]: on the domain the counted humans are the
  relevant ones (`relevant_eq`), so `P = −ld ∑_h 2^(−ξ I_h)` over the profile. `f x = −2^(−ξ x)`
  is continuous; every realised profile is non-empty (`humans ≠ []`), so its sum is negative,
  `S ⊆ (−∞, 0)`; there `F y = −ld(−y)` is strictly increasing, and `F (∑_h f(I_h)) = P`.
- *Trial users*: `FindingP5aExpSM` and `FindingP5aExpWC` are unchanged as statements; their
  docstrings say that the continuity that F3 needs is now part of the form, and that
  `InvariantGeneratorShift` is still not taken, since the form does not give `f` strictly
  increasing. No other declaration uses the two forms. The change is listed in
  `notes/phase-a-move.md`, Section 10.

# Discrepancy register: `plan.md` against the sources (Stage 0)

Working list for correcting `/home/user/lean_safe_agent_design/plan.md`. It merges the tables
"Discrepancies with plan.md" of the sixteen Stage 0 reports (232 rows) and those missed points of
their verifications that are themselves discrepancies between the plan and a source.

*14 December 2026: renamed by ruling 83: "first domain" is now the Round domain, "main domain" the
Tick domain; `IsSync`, `IsMain` are now `IsRound`, `IsTick`.*

## 0. How to read this register

**Rules applied.**

- Where a verification corrected a row ("partly"), the corrected form is the one given here.
- No row was refuted as a whole. Claims inside rows that a verification refuted are listed in
  Section 13; rows and missed points that need no edit of the plan are listed in Section 12.
- Maturity. The responsibility material (Heitzig and Hiller's paper, the library
  `responsibility_theory`) and the designated mature version of the EMPO paper (Heitzig and Potham
  2026) win over the plan. Among the other materials (plan, design document, notes, drafts) the
  most coherent reading is chosen and the reason is given.
- The user's later decisions (`HISTORY.md` of the framework repository, Section 4; design brief,
  fixed points F1 to F13) count as decided and are cited as "HANDOVER" or "brief F…".
- Rows that describe the same discrepancy are merged; all their ids are kept. An id may occur in
  two entries when a row has two separable parts.

**Ids.** `lit-empo-D3` is row D3 of the report `lit-empo`. `lit-empo-M2` is missed point 2 of the
verification of that report. "q3" after a report name is a question of that report or of its
verification.

**Entry numbers.** S3 = Section 3 (with the few items on Section 2); GL = glossary; CO = Sections
5.1 to 5.4 and Appendix A; GO = 5.5; EM = 5.6; ST = 5.7; HX = 5.8 to 5.11; DR = decisions register
and L-items; WP = workplan; RU = Section 8 rules (and 9.1); RW = references and wording. Inside a
group the order is high, medium, low.

**Marks.**

- `[edit]` the correction is clear and can be made at once;
- `[default]` a choice is needed, an obvious default exists and is stated (confirm at Checkpoint 0);
- `[user]` only the user can decide.

**After the user's rulings of 3 to 10 December 2026** (`what-belongs-where.md`, Section 1; applied
to the plan and to the code with the batch of 9 and 10 December 2026, plan Section 1.6). The entries
stay as they were written at Stage 0, with the plan lines of that time. Eleven resolutions are
overtaken or restated, and each of these entries ends with a line "After the rulings": CO-3, CO-5,
CO-13, CO-18, GO-3, GO-5, EM-2, EM-3, EM-9, HX-1 and HX-3. Elsewhere "rate 0" (ST-11, DR-4) reads
"the weight 1 on every move" (ruling 1), and "stepwise" (EM-5) reads "under Assumption T" (ruling
19).

**Source keys.** `plan:n` = line n of `plan.md` (lines checked against the file). MT, AP = main
text and appendix of the EMPO paper in its mature version; LONG = the earlier long version.
N, S = main text and supplement of the trajectory-power note. SN, SP = steerability note and short
paper. DC = dynamic-consistency note. DD = design document. M = Dima et al. (2025). P2, NM = the
nested-model drafts (`paper2.tex`, `main.tex`). RP = the responsibility paper. RT =
`responsibility_theory`; GT = elazarg/GameTheory. Source line numbers are those of the reports;
a sample was re-opened for this register (N:77–85, 204–222; MT:179–186, 196–203, 210–213, 393–399;
RT `Results/Convention.lean:27–33`, `Tree.lean:222–240`; the framework's `lakefile.toml`,
`HANDOVER.md` and file list).

**Not said here.** This register may be published. Some rows of `rt-process` concern matters that
do not belong in a public file; their entries (DR-2, RU-1, RU-7) name the plan lines and the report
ids and leave the details to the reports.

---

## 1. Section 3 (and Section 2)

### S3-1. Exact arithmetic and the proposed normalisation of the EMPO scales
- **Severity / mark:** high (conditional on the proposal) · [user]
- **Ids:** lit-empo-D15, lit-empo-D16, lit-empo-M5, lit-design-D12, lit-design-M4, gt-prob-D1,
  lit-dyncon-D10, lit-dyncon-M3, lit-dima-D16, lit-steer-D14
- **Plan:** plan:188–190 and decision 7 (plan:992–994): over ℚ use natural ζ, ξ, η and
  2^(I_h) = Σ C^ζ, 2^(−P) = Σ_h (2^(I_h))^(−ξ), 2^(−L). Also "2^(I_h)" as the count (plan:596, 707),
  the threshold 2^(−ℓ) (plan:725–726), "1 bit" and k ≤ 2^ξ − 1 (task 3.7, plan:1287–1289).
- **Sources:** The paper has no normalising factors (MT:182–184); it chooses λ = 1, and λ is free in
  its propositions. So plan:188–190 agrees with the mature source as it stands. The factors 1/ζ,
  1/ξ, 1/(ηρ) are the user's proposal ("probably"; HANDOVER). If it is adopted, with each level
  built on the normalised level below: I′ = I/ζ, P′ = P[ξ/ζ]/ξ, T′ = T[ξ/ζ, η/ξ]/η,
  L′ = L[ξ/ζ, η/ξ, ρ]/(ηρ), where [·] are the paper's exponents. Log-free forms: 2^(ζI′) = Σ_g C^ζ;
  2^(−ξP′) = Σ_h (Σ_g C^ζ)^(−ξ/ζ); 2^(−ηρL′) = E(Σ_u γ_r^(u−t) (2^(−ξP′))^(η/ξ))^ρ. They stay in ℚ
  only if ξ/ζ and η/ξ are positive integers and ρ is natural; with one human only ζ and η/ζ matter
  (ξ drops out). Not covered by the proposal as worded: T (the chain is consistent only if T gets
  1/η); the policy (three options, lit-empo Section 3.3: eq. (5) literally with 2^(−L′), which is
  another policy unless ηρ = 1 or every robot action has a deterministic successor; Q_r
  normalised like L, which is the paper's policy with β_r rescaled by ηρ; or the paper's policy
  unchanged, stated through 2^(−ηρL′)); the wording of Cor. 1 (k ≤ 2^ξ − 1 for I′ = 1, but
  k ≤ 2^(ξ/ζ) − 1 for a binary choice);
  the one-sided aspiration bound (2^(−ηℓ)); the dynamic-consistency note's examples (exact over ℚ
  only if read with η = 2; with its ζ = 2, η = 1 kept the values are irrational); the trajectory note
  (bits divide by ζ; one statement at N:500 changes side for ζ = 2). Steerability: the note's S_r
  and F already carry the prefactors −ζ′ and 1/ξ′, while its S_r⁺ follows the paper; the proposal
  removes that difference for S_r and F and creates one for S_r⁺.
- **Resolution:** The user decides: adoption; the factor on T; the scale of the policy; the factor
  for S_r⁺. Independently of that decision, make the plan right in both cases: the generic-field
  layer is parametrised by count-level quantities X_h = Σ_g C^ζ, Y = Σ_h X_h^(−a),
  W = E Σ_u γ_r^(u−t) Y^b with natural exponents a, b and ρ = 1; logarithms and prefactors live only
  in the layer over ℝ. Reason: both scales are then wrappers of the same exact objects, and the
  paper's equations remain provable word for word. Record "prefactor = 1/exponent" once, for both
  strands, if adopted.
- **Edit:** plan:188–190; plan:992–994; plan:596, 707, 725–726; plan:1278–1279; plan:1287–1289.

### S3-2. "Stochastic game" names different objects
- **Severity / mark:** medium · [edit]
- **Ids:** gt-strands-D1
- **Plan:** plan:118–119 ("stochastic games with simultaneous moves"), 123, 766, 1126; decision 8
  (plan:995).
- **Sources:** The paper's object is a finite, acyclic stochastic game form with terminal states
  and state-dependent action sets (MT:140–143). GT's `Stochastic.Game` has no terminal states and
  no state-dependent action sets, and its theorems concern non-terminating play. The fitting GT
  objects are `ExecutionProtocol` and `FOSG.Game`. A naming hazard, not an error.
- **Resolution:** Write "stochastic game form (terminating)". Record in `NAMES.md` and
  `notes/gametheory.md`: bridges from `Views/SG` target `FOSG.Game`, never `Stochastic.Game`.
- **Edit:** plan:118–119, 123, 766, 1126.

### S3-3. The description of GameTheory is out of date
- **Severity / mark:** medium · [edit]
- **Ids:** gt-design-D1, gt-design-D2, gt-design-D9, gt-design-D10, gt-prob-D2, gt-protocol-D9,
  gt-tooling-D7, gt-tooling-D8, gt-tooling-M4, gt-design-M2, gt-design-M5, gt-prob-M2
- **Plan:** plan:147–150 ("finite game theory"; versions "must be checked"; "written without access
  to its repository page"); task 0.2 (plan:1148–1159: rewrite "begun on 27 February 2026",
  "probability is finitely supported", "about 1,250 Lean files", "no contribution guide").
- **Sources (commit `8aab006e`):** Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`), Apache-2.0,
  package version 4.36.0, release tag `v4.36.0`; the module system is required; one further
  dependency. Laws are general Mathlib `PMF`s, possibly with countably infinite support, since
  25 September 2026; `FinDist` no longer exists; finite support is a hypothesis of single theorems.
  Four scalar types: probabilities ℝ≥0∞; utilities and values ℝ (`expect` is 0 when not integrable);
  comparisons in the extended reals; an executable layer over ℚ. Two layers: a static form and a
  sequential pair (`ExecutionProtocol`, `InformationModel`), with arbitrary state types and
  well-founded rather than bounded play. The present architecture dates from 22 July 2026; what
  began on 27 February and the commit and pull-request counts cannot be checked from the clone.
  There is no `CONTRIBUTING` file, but contribution rules exist and are enforced by a script
  (module files only; no `sorry`, `axiom`, `native_decide`; fixed dependency boundaries). Of 1,247
  Lean files the default build has 158 modules; the roots we might import have 55 to 134. GT's own
  rules exclude a generic-field distribution type or sub-stochastic kernels inside it, and it has
  rejected a scalar-generic expectation layer; it accepts game-free ordered-field algebra. Its
  public semantics still changed in November 2026.
- **Resolution:** Correct the passages; pin a commit; move the figures to `notes/gametheory.md`. In
  task 0.2 the interface to propose is: (i) probability-free or generic-field mathematics with
  Mathlib-only imports, offered as module files; (ii) theorems about our models, stated over GT's
  `PMF` and protocol types, in our own bridge library (DR-4).
- **Edit:** plan:147–150; plan:1148–1159.

### S3-4. The paper does not require (G2)
- **Severity / mark:** medium · [edit]
- **Ids:** lit-empo-D2, lit-design-D15, lit-dyncon-D8
- **Plan:** plan:183–184: the goal sets "cover all states (G1) and are closed under intersection
  (G2)".
- **Sources:** (G2) is commented out (MT:202; LONG:335); only (G1) is stated (MT:201). (G1) itself
  is broken in the paper's Props 3, 7, 8 and in Appendix C; the dynamic-consistency note's
  single-outcome goal sets break it and give I_h < 0.
- **Resolution:** Delete (G2). Keep (G1) as an optional predicate, a hypothesis where needed
  (I_h ≥ 0; Σ_g C^ζ > 0 for the log-free forms), not part of the goal structure.
- **Edit:** plan:183–184.

### S3-5. The row "World-model updating" of Section 3.1
- **Severity / mark:** medium · [default]
- **Ids:** lit-namdp-D1, lit-namdp-D12, lit-namdp-D8
- **Plan:** plan:128: each state–action pair carries "a provisional ('prior') distribution", a finer
  model, or "a 'final' distribution"; brackets "only tighten"; "ask the user" for the draft.
  Section 3.2 and Section 11 have no entry; question 8 (plan:1673–1674).
- **Sources:** P2:125–128: a pair carries a refinable a-priori polytope of (successor distribution,
  expected reward) pairs (prior), a stored finer model (model), or a non-refinable polytope of the
  same kind (final); a single distribution is the singleton case. DD:30 has the correct form. Three
  documents are in the literature folder; the report takes `paper2.tex` as the current one, the
  folder's index does not say which is. "Only tighten" needs hypotheses: Consistency (an assumption
  on the oracle), non-emptiness and, for stored summaries, accumulation (WP-6).
- **Resolution:** Reword the row as in P2. Add the drafts to 3.2 and Section 11. Default: name
  `paper2.tex` as current; confirm with the user. Reword question 8 (HX-1).
- **Edit:** plan:128; Section 3.2 (after plan:139); plan:1673–1674; Section 11.

### S3-6. The row "Responsibility" of Section 3.1
- **Severity / mark:** medium · [edit]
- **Ids:** lit-resp-D19, rt-results-D9
- **Plan:** plan:126: "information sets given by labels; … a generic ordered field of scalars".
- **Sources:** This describes the library, not the paper (an equivalence relation on the agent's
  own decision nodes; real values; RP:352, 416). In the library the definitions are generic; of
  12,902 theorems, 2,026 non-computational ones mention ℚ (about 70 % are stated for `K`). Positive
  statements over ℚ cannot be lifted by cast transfer.
- **Resolution:** Add "in the Lean library". In task 4.2 choose theorems that are stated for `K`.
- **Edit:** plan:126; plan:1310–1312.

### S3-7. The EMPO row: "used mainly as a constraint"; "ρ = 1 suggested by …"
- **Severity / mark:** low · [edit]
- **Ids:** lit-empo-D8, lit-dyncon-D5, lit-traj-M5
- **Plan:** plan:123; decision 2 (plan:972–974).
- **Sources:** The paper softly maximises LP: it analyses policies that depend only on L
  (MT:396–399) and mentions use as a constraint as one possibility (MT:395); "mainly as a
  constraint" is the design document's intention (DD:25). ρ = 1 is the only value with a Bellman
  equation (paper, eq. (7)) and the only value at which successive selves rank lotteries alike
  (DC, Reason 3; Reasons 1 and 2 remain). The note is in discrete time, and the trajectory note
  puts aggregation over time for coarse steps of random duration outside its scope (N:750): the
  time integral of decision 2 is the plan's own extension.
- **Resolution:** Reword plan:123: "the paper softly maximises LP; use as a constraint is the
  user's later intention". Reword decision 2 with the two reasons for ρ = 1 and mark the integral
  form as a framework decision.
- **Edit:** plan:123; plan:972–974.

### S3-8. Material that the plan tells the reader to ask for; questions already answered
- **Severity / mark:** low · [edit]
- **Ids:** lit-traj-D18, lit-design-D21
- **Plan:** plan:136–137 (the reader is told to ask the user for the trajectory note); plan:128;
  task 3.4
  (plan:1281–1282); question 5 (plan:1668–1669, "definitions of q_h"); plan:1112 (root namespace
  "to be chosen"); questions 1 and 2 (plan:1660–1662); task 0.1 (plan:1143–1144).
- **Sources:** The note and the nested-model drafts are in the literature folder. The note has q
  and q^ω, no q_h. Whether that copy is the current version is not established (it carries draft
  marks). The package and root namespace are `SafeAgents`. HANDOVER records the repository, its
  licence, no continuous integration, and pull requests at checkpoints only.
- **Resolution:** Update the places; keep one question to the user: is the copy of the note current.
- **Edit:** plan:136–137, 1112, 1143–1144, 1281–1282, 1660–1662, 1668–1669.

### S3-9. `GTree.wfB` and `GTree.WF`
- **Severity / mark:** low · [edit]
- **Ids:** lit-design-D18, rt-core-D11
- **Plan:** plan:141–142, 1032, 1764–1765 cite `GTree.wfB` as the model for "laws as separate
  predicates"; rule 2 (plan:1433–1434) wants propositions as the reference.
- **Sources:** In RT the Boolean function `wfB` is the definition and `WF` is `wfB = true`
  (`Tree.lean:228`, `240`); `wf_*_iff` lemmas give the propositional form. `wfB` also contains a
  structural condition (ST-3), not only probability laws. The design document cites `GTree.WF`.
- **Resolution:** Cite `GTree.WF` with the `wf_*_iff` lemmas. In the framework define the
  propositions first and give Boolean checkers an agreement lemma; say so in L7.
- **Edit:** plan:141–142, 1032, 1045–1046, 1764–1765.

### S3-10. "Derives the functional forms from axioms"; the policy's name; Q_r
- **Severity / mark:** low · [edit]
- **Ids:** lit-empo-D7, lit-empo-D9
- **Plan:** plan:163–164, 174, 184–186.
- **Sources:** f^G = id, F^G = γ_h·id is called a "pragmatic choice" (MT:224); the signs of η, ρ
  and λ = 1 are choices; the policy is "motivated by similar axioms". The paper calls the policy a
  Boltzmann policy in Q_r(s, a_r) = −log₂ E 2^(−L(s′)) (MT:397–399); "power-law policy" is the
  dynamic-consistency note's name (DC:98). Q_r is missing from the plan.
- **Resolution:** Reword; enter both names and Q_r in `NAMES.md`.
- **Edit:** plan:163–164, 174, 184–186.

### S3-11. Sign convention of the LP recursion
- **Severity / mark:** low · [edit]
- **Ids:** lit-empo-D14
- **Plan:** plan:177 uses the paper's negative form −2^(−L); plan:598, 709, 726 use the positive sum.
- **Resolution:** Use the positive quantity in the linear core (it fits the monotonicity lemma of
  task 1.4); give the paper's form as a corollary.
- **Edit:** plan:177.

### S3-12. Brownian motion and the dependencies of `Instances/`
- **Severity / mark:** low · [edit]
- **Ids:** lit-design-D19
- **Plan:** plan:151–153 lists Brownian motion under Mathlib; plan:1123 gives `Instances/` no
  stochastic-calculus dependency.
- **Sources:** The pinned Mathlib has `Mathlib/Probability/BrownianMotion/Basic.lean`, so the
  listing is not wrong; whether an existence proof or stochastic integration is there was not
  established.
- **Resolution:** Nothing before task 7.6; add to task 7.6 the check of what the pinned Mathlib
  offers and the dependency of `Instances/`.
- **Edit:** plan:1123, 1381–1382.

---

## 2. Glossary (Section 4)

### GL-1. Move, event, sub-move, waypoint; the name of the post-event kernel
- **Severity / mark:** medium · [default]
- **Ids:** lit-design-D5, lit-design-D22
- **Plan:** plan:231–233 (an event is a point in time); plan:245–248 (the moves after the first one
  in an event are sub-moves); plan:249–251 (waypoints are never after sub-moves); plan:441–442
  (sub-moves have holding time zero and wp = 0); plan:242–244 ("post-event transition kernel").
  Old and new terms are mixed: "amb" (plan:417), "landing" (plan:530, 678, 702), `land` (plan:1778),
  "micro-model" (plan:131, 768), "robot", "human".
- **Sources:** DD:150–156, 229, 291. "Event" has two meanings: one move with a type and an owner,
  and a run of moves ending with wp = 1. In the synchronous round the chance landing is a sub-move
  by the glossary and not by Section 5.1; the first move of a round (holding time Δt, wp = 0) is
  neither sub-move nor waypoint in either document. "Post-event" is a misnomer after a move with
  wp = 0.
- **Resolution (default; brief C25):** move = one mover acts, and has a type e ∈ E; event = a
  maximal run of moves ending with wp = 1; sub-move = a move with wp = 0 and holding time zero; give
  the first move of a round a name or include it in the definition. Keep "landing kernel" (it
  matches `land`), or choose a name without "event". One pass over the plan once `NAMES.md` is fixed.
- **Edit:** plan:231–233, 242–251, 441–442; the pass over plan:131, 417, 530, 678, 702, 768.

### GL-2. Words with two meanings between the plan and the responsibility material
- **Severity / mark:** medium · [default]
- **Ids:** lit-resp-D16, rt-core-D9, rt-core-D12
- **Plan:** "event" (plan:231–234), "undesired event" (plan:779), "event outcomes" (plan:124), path
  law (plan:266), policy profile (plan:277).
- **Sources:** In H&H and in RT an event is a set of outcomes ε (RP:404; `Event O`); `Path` is a
  position; `Profile` is a pure profile; "outcome", "option", "likelihood", "scenario" and "world
  model" clash in the same way. RT's names cannot change. Opening the namespace `Responsibility`
  in framework files would make `Group` and `Path` ambiguous with Mathlib (not tested) and collide
  with likely framework names.
- **Resolution (default):** Keep "event" for the plan's meaning; call ε the "undesired outcome set"
  (as decision 10 does); "position" for `Path`; reserve "scenario" for H&H's notion. Never open
  `Responsibility` at file level; use qualified names and aliases listed in `NAMES.md`.
- **Edit:** plan:124, 779; a rule after plan:1527; `NAMES.md`.

### GL-3. Letters and labels with several meanings
- **Severity / mark:** medium · [default]
- **Ids:** lit-traj-D20, rt-core-D13, lit-design-D24, lit-design-M5, lit-empo-M4, lit-resp-D17,
  lit-resp-M5, lit-namdp-D15, lit-namdp-D11, lit-dima-D13, lit-dima-D17
- **Plan and sources:** K is the field (plan:376) and the kernel of V = c + KV (plan:303–306,
  574–584; K_h, K̃). X is the state space and, in X_h, a count (plan:641); "2^(I_h)" names the count
  (plan:596, 707). r is the robot and the rank. L is long-term power, the kernel L_e, the items
  L1–L9 and the paper's axioms L1–L5. T is trajectory-specific power and a horizon (plan:560). λ is
  the paper's scale constant and a hazard rate. ω_r is the plan's rate of LP and a symbol of the
  steerability note. q is three objects (ST-1). (W1), (W2) are the hypotheses of the weight
  theorem (plan:712, 1281) and RT's well-formedness conditions. E_t (plan:938) clashes with the
  event types E; Dima et al. write ℰ. "Metric" is a computed function in the plan and a component
  of the per-transition Delta in Dima et al. "Prior" has several attested meanings (a tag on a
  polytope; a prior on the current state of a level, plan:805; priors over hypotheses, plan:755;
  a distribution on unresolved leaves; "preference prior", plan:917). Further clashes with the
  design document (u, U, H, O, I, B, D, n), the nested-model drafts (ω, τ, P, L, C, ρ, η, κ) and
  H&H (ζ, ρ, γ, λ, μ, ω, π, σ, τ) are listed in the reports.
- **Resolution (default):** In Lean `K` is always the field, as in RT (brief C24), and kernels get
  descriptive names. In text two proposals stand: 𝕂 for the field with K kept for kernels
  (lit-traj-D20; the default of the names draft and of `questions.md`, D13), or K for the field
  with another letter for the kernel (rt-core-D13); only the Lean side is fixed. The count is V_h (the symbol of the note that defines it; X_h
  is the dynamic-consistency note's and clashes with X). In text that mixes strands keep the EMPO
  letters (rule 5) and write H&H's quantities by Lean names or operator strings. Write ℰ for
  aspirations and "evaluation metric" for Dima et al.'s sense. Reserve "prior" for probability
  distributions that are updated; call the drafts' σ0 the "entry distribution". Rename or list the
  pair (W1), (W2). All pairs go into `NAMES.md`.
- **Edit:** `NAMES.md`; plan:303–306, 574–584, 596, 641–642, 707, 712, 938, 1281.

### GL-4. Guarantee, ceiling, bracket; "pessimistically"
- **Severity / mark:** medium · [default]
- **Ids:** lit-resp-D15, lit-namdp-D10, lit-namdp-M1
- **Plan:** plan:215–219 (ambiguity is resolved "pessimistically (giving guarantees, i.e. lower
  bounds)"); plan:315–316 (bracket = guarantee and ceiling); plan:898–902 (brackets are taken "over
  unresolved choices rather than over the AI player's own").
- **Sources:** H&H's guaranteed likelihood γ(v) = min_σ min_ζ ℓ is a minimum, also over the group's
  own strategies; for the likelihood of an undesired outcome that is the best case ("guaranteed
  (best-case)", RP:759). The minimax likelihood is μ = min_σ max_ζ ℓ; γ and μ are not the two ends
  of one bracket. In P2 the guarantee is a maximum over implementations of a minimum over
  selections of a value, and both ends maximise over the agent's modelled choices. With value = −ℓ
  and perfect information P2's guarantee is −μ and its ceiling is −γ, so a partly refined model
  gives −Q_hi ≤ γ ≤ μ ≤ −Q_lo, and refinement does not move both ends to one number.
- **Resolution:** The mature source fixes the word: "guaranteed" is the minimum. Define guarantee
  and ceiling as the lower and upper bound over the unresolved choices, without "pessimistic" and
  "optimistic"; name the two operations by what they do (minimum and maximum over resolutions;
  brief C32); for a value operator list which choices are resolved by a maximum, which by a
  minimum. Add H&H's terms to the glossary. The library name for P2's value bound is a question
  for the user (lit-namdp q4).
- **Edit:** plan:215–219, 315–316, 898–902; `NAMES.md`.

### GL-5. Names attributed to the EMPO paper
- **Severity / mark:** low · [edit]
- **Ids:** lit-empo-D13, lit-design-D20
- **Plan:** rule 5 (plan:1443–1445) lists U_h among the paper's symbols; plan:317–318; plan:649–650;
  plan:918–919.
- **Sources:** U_h occurs nowhere in the paper, only in the design document; the gloss "the
  indicator of the goal" (plan:650) is the plan's own and presupposes goals that are sets of
  states. β_h (MT:420) is missing from the list. GAC, IP, PP, TP, LP are macro and label names in
  the source, not used in the paper's text.
- **Resolution:** Mark U_h and the abbreviations as framework names; add β_h.
- **Edit:** plan:1443–1445; `NAMES.md`.

### GL-6. Discount rate and the per-event discount
- **Severity / mark:** low · [edit]
- **Ids:** lit-traj-D14
- **Plan:** plan:259–260 gives only γ = e^(−ω Δt).
- **Sources:** N:114–115, 607: the per-event discount is γ_h(x) = E_x[e^(−ω_h τ)]; it depends on
  the state and separates from the hit probability only when the landing does not depend on τ.
- **Resolution:** Add one sentence; mention ν/(ν + ω) for exponential clocks.
- **Edit:** plan:259–260.

### GL-7. Information maps are total
- **Severity / mark:** low · [edit]
- **Ids:** lit-resp-D18
- **Plan:** plan:271–274, 438, 738, 1773: b_i is total on X.
- **Sources:** H&H's relation is defined on the agent's own decision nodes only (RP:352).
- **Resolution:** Say that the embedding of a tree gives b_i a dummy value where i does not move.
- **Edit:** plan:737–739.

---

## 3. Sections 5.1 to 5.4 (the core) and Appendix A

### CO-1. No law ties the available actions, or the event type, to the mover's information
- **Severity / mark:** high · [default]
- **Ids:** gt-design-D6, gt-protocol-D1, rt-core-D1, rt-results-D3, lit-resp-D7, lit-traj-D12,
  gt-design-M3
- **Plan:** plan:241, 434–439 (availability A_e(y) per event type and pre-event state; policies
  π_i(da | b) on B_i); task 1.2 (plan:1196–1200: "available actions where an owner must act");
  plan:1232–1233, 1306–1309 (labels (i, b_i(x))); Appendix A (plan:1773–1778).
- **Sources:** In RT the action shape is a function of the information-set label (`Sig.act : Y →
  Ix`; a decision node has one child per `S.Act y`; `Tree.lean:96–109`, `133`; RP:356); shapes are
  non-empty index types, so the unfolding also needs, per label, a shape and a bijection onto the
  available set. In GT the menu is a function of the information state (`menu_adequate`, on
  reachable traces), and legality rides on types. In the trajectory note the human observes the
  source of an event and acts differently at each type (N:235, 824–826). In the plan nothing ties
  availability to information: a policy can put mass on unavailable actions; two event types of
  one owner with equal b and different available sets make π_i ill-defined; the unfolding into
  `GTree` and any GT bridge do not exist in general.
- **Resolution (default; brief C1, C2; task 0.5 fixes the form):** (i) either store availability on
  information states (`menu e b`), or keep `avail e y` and add to the well-formedness of task 1.2
  the law "for the owner i of e, the available set at (e, y) is a function of b_i(y)", on reachable
  pre-event states; (ii) policies are supported on the available set; (iii) either policies read
  the event type, π_i(da | e, b), or the information state determines it; (iv) values of `land` at
  unavailable actions must not enter any metric (add to rule 3). Record under L3.
- **Edit:** plan:241, 434–439, 1037–1038, 1196–1200, 1435–1437, 1772–1778.

### CO-2. "No cyclic models" against cyclic examples in the sources
- **Severity / mark:** high · [user]
- **Ids:** lit-traj-D2, lit-traj-M1, lit-traj-M3, lit-empo-D10
- **Plan:** plan:102; plan:546–552; plan:576–577 (K nilpotent); tasks 1.4 and 1.8; R11
  (plan:1648–1649).
- **Sources:** The trajectory note's V is the minimal non-negative solution of V = 1 + KV and may
  diverge (N:215–221); its worked example is cyclic and stationary (row sums of K up to 97/64), so
  its numbers cannot be reproduced exactly in a rank-based core, only up to the error of an event
  cut (CO-12). Eq. (2) of the note is cyclic whenever a step keeps the state; its Remark 19 (the
  example of overstatement by lumping) is cyclic too. Props 8 and 10 of the EMPO paper are cyclic
  with infinite sums (WP-2). Certificates: "I − K invertible" is not one (K = (2), c = 1); a
  non-negative solution of V = c + KV with c > 0 on a finite state set is the only solution, over
  every ordered field (the verifier's derivation; to be proved). If cyclic models are admitted, the
  joint backward induction of decision 13 and the power-law policy become fixed-point problems.
- **Resolution:** The user decides (lit-traj q1). Until then R11 stands (it is a requirement, and
  the rank is the user's decision, brief F3): cyclic examples are stated with an event cut and the
  bound of CO-12. Possible extension, outside the core's backward induction: a lemma "a
  non-negative solution with c > 0 is the unique solution", with decision 13 restricted to acyclic
  models.
- **Edit:** plan:102, 546–552, 576–577, 1203–1205, 1648–1649 (only if the user admits cyclic models).

### CO-3. What a coarse step records for minimum and maximum metrics: sets, not brackets
- **Severity / mark:** high · [default]
- **Ids:** lit-namdp-D2, lit-namdp-D9, lit-namdp-D13
- **Plan:** plan:610–613 and 621–623 (minimum and maximum metrics "need guarantee and ceiling
  brackets"; coarse models "store brackets"); plan:779; plan:587–588 and task 6.5
  (plan:1358–1359: "a local refinement leaves the rest of a coarse model unchanged").
- **Sources:** The sentence comes from DD:317 ("coarse models store brackets, as in NAMDP"); the
  draft says the bracket is computed and never stored (P2:39, 266). A pair of numbers is computed
  for one vector of continuation values: it stays valid, but loose, only while the continuation
  bounds tighten, and it cannot be reused for another goal or metric. A stored set per pair that
  is replaced on refinement loses monotonicity (accumulation repairs that) and exactness. Under a
  fixed option the exact statistic for a minimum or maximum over ambiguity is one set (the convex
  hull of the option's annotation vectors); a growing list and a separate enclosure are needed
  only where a coarse action stands for several options. "Elimination holds at the level of
  monotone operators" agrees with the drafts. The drafts' set covers one undiscounted reward; the
  plan's data per metric and per rate is the better guide. Locality: for linear metrics under
  fixed policies a local refinement leaves the rest unchanged; for policy-optimised summaries a
  refinement downstream makes summaries upstream no longer optimal (still sound), and values
  change at all ancestors.
- **Resolution (default):** For minimum and maximum metrics a coarse step keeps either the finer
  model, or a set-valued annotation: finitely generated sets of (K̃-row, c̃) pairs per metric and
  rate. Brackets are computed from these, as functions of the continuation values. Restrict the
  locality sentence to linear metrics under fixed policies; for the others claim locality of the
  stored data only. Whether Stage 6 keeps the finer model, as P2 does, is lit-namdp q1.
- **Edit:** plan:587–588, 610–613, 621–623, 779, 1358–1359.
- **After the rulings (ruling 16):** the mathematics stands. What the entry calls a set-valued
  annotation of a coarse step is no datum of a model: it is an input of the metric's formula at that
  blind spot, computed from a finer model or estimated, and held by the robot next to the metric.
  "Per metric and rate" reads "per metric, with its weights" (ruling 1; plan Sections 5.4 and 5.9).

### CO-4. Kinds of movers and the representation of roles
- **Severity / mark:** medium · [default]
- **Ids:** rt-core-D5, gt-protocol-D8, gt-design-D14, lit-design-D14, lit-resp-D5
- **Plan:** plan:214–219, 417–418, 434–435 (chance and the ambiguity agent are agents in N);
  plan:738 ("ambiguity nodes are owned by the ambiguity agent"); Appendix A (plan:1769–1774: one
  undivided type `M`, with `B`, `info`, `A` for every mover).
- **Sources:** In both libraries chance and ambiguity are kinds of node or state, without owner,
  label or information set (`Tree.lean:126`, `131–135`; GT `Execution.lean:14–16`); GT has no
  ambiguity at all. The sketch gives no way to tell the kinds apart, which the unfolding and every
  bridge need. The tuple has four roles (H, R, chance, ambiguity) and no L-item says how they are
  represented. The role of the ambiguity agent's information map is unstated; a non-member's
  decision node with an information set is not equivalent to an ambiguity node (the printed (IOA)
  fails for variants 1–4, 6–8 and the main measure).
- **Resolution (default):** Add `kind : M → {player, chance, ambiguity}` (or split `M`; or a
  four-valued role that also separates AI from non-AI players, as lit-design-D14 suggests); chance
  has a one-point action type. The ambiguity agent stays an ordinary mover with finitely many
  actions (brief F6). In the responsibility view an ambiguity move with full information becomes
  an ambiguity node, and one with hidden information a decision node of a fictitious agent outside
  every group. Add an L-item for the representation of roles.
- **Edit:** plan:417–418, 434–435, 737–739, 1769–1774; a new L-item after plan:1038.

### CO-5. The undiscounted pre-event kernel (rate 0)
- **Severity / mark:** medium · [edit]
- **Ids:** gt-protocol-D4, gt-design-D3, lit-design-M2
- **Plan:** L4 (plan:1039–1040); L7 "normalisation" (plan:1045–1046); plan:266–267, 516–518,
  522–531; task 1.2 (plan:1198–1200); Appendix A (plan:1766, 1776: `Rate : Type*`, `pre : Rate →
  X → E → X → K`).
- **Sources:** `Rate` is opaque, with no rate 0 and no relation between rates. Path laws, the
  normalisation law, responsibility (rate 0) and the truncation bound all need the undiscounted
  kernel; a model whose rates are only ω_h and ω_r has none. The mass of R^ω at x is E_x[e^(−ωτ)],
  at most one, and one only where τ = 0 almost surely, so "normalisation" can hold only at rate 0.
- **Resolution (brief C8):** An undiscounted probability kernel as a separate field (or a
  distinguished `zero : Rate`), with normalisation required there and the law that every
  discounted kernel is pointwise at most the undiscounted one.
- **Edit:** plan:1039–1040, 1045–1046, 1198–1200, 1766, 1776; one sentence in plan:522–531.
- **After the rulings (rulings 1, 7 and 20):** the type `Rate` and the discounted kernels went with
  the batch. A game form stores the undiscounted kernel (`pre`) and, for each move, the law of its
  waiting time (`hold`); a metric computes a weight for each move. "Every discounted kernel is at
  most the undiscounted one" becomes "the weights lie in [0, 1]", a hypothesis of statements and no
  law of a model. "Rate 0" reads "the weight 1 on every move" (plan Section 5.3, L4).

### CO-6. The rank law
- **Severity / mark:** medium · [edit]
- **Ids:** gt-prob-D6, gt-protocol-D5, gt-protocol-M1
- **Plan:** plan:252–254, 443, 576, 1045–1046, 1780: "every move strictly decreases the rank".
- **Sources:** A move is a pre-event draw x → (e, y) followed by a landing y → x′, both in X; the
  plan does not say which half lowers the rank, nor whether transitions of weight 0 count. GT's
  certificates quantify over realised steps. The EMPO paper assumes acyclicity, not a rank.
- **Resolution (the user's decision; HANDOVER; brief F3, C9):** The only law is r(x′) < r(x) for
  the state x′ after a move from x, on transitions of non-zero weight of the undiscounted kernels;
  pre-event states need no rank. (The law and the sentence on pre-event states are the user's
  decision; the decision is silent on transitions of weight 0, and the restriction to non-zero
  weight is brief C9, from gt-prob-D6 and gt-protocol-D5.) In the Stage 3 embedding a rank is derived from acyclicity; for
  examples over ℚ it is supplied explicitly (GT's topological order is an existence statement). A
  GT bridge derives its own rank on pre-event states; its second rank theorem needs a strict drop
  only along realised steps from reachable histories.
- **Edit:** plan:252–254, 443, 1045–1046, 1198–1200, 1780.

### CO-7. The chain of a model is not displayed
- **Severity / mark:** medium · [edit]
- **Ids:** lit-design-D6
- **Plan:** plan:438–440, 473–476, 522 (T_n is used undefined), 682.
- **Sources:** DD:150–154, 232. The plan does not state that the owner acts on b_{o(e)}(y) at the
  pre-event state, and does not list the components of a path. plan:682 writes b(x), where the
  note reads the information at the pre-event state, b(φ_τ x) (N:234, 244).
- **Resolution:** Restore the display of the chain (state, holding time, event type, pre-event
  state, action, next state) and T_n = Σ_{k<n} τ_k in Section 5.1; correct plan:682.
- **Edit:** plan:438–444, 522, 682.

### CO-8. The model has no start state; views and bridges are rooted
- **Severity / mark:** medium · [edit]
- **Ids:** lit-resp-D9, gt-protocol-D7, lit-resp-M3
- **Plan:** plan:413 and Appendix A (no initial state); plan:740–741; tasks 4.1 and 4.3
  (plan:1306–1309, 1313).
- **Sources:** Responsibility values depend on the whole tree from the root, through the
  information classes (`Values.lean:44–46`; `InfoModel.lean:39–43`). Both targets are rooted (a
  rooted tree; GT's `toExecution (initial)`). Recall, absent-mindedness and menu adequacy are
  properties of the histories from a start state. RT's working main measure needs the probability
  of reaching each node from the root (cell masses built from path products, a division by the
  cell mass, value 0 for an empty cell), so the correctness of the unfolding must cover reach
  probabilities; the library's convention there (reachability needs positive probability) is fixed.
- **Resolution (brief C4, C27):** The unfolding and every bridge take a start state x₀ (or an
  initial chance or ambiguity move). Responsibility is a function of (root, history). History
  predicates are stated "from x₀" and, where wanted, "from every state".
- **Edit:** plan:737–743, 1306–1309, 1313.

### CO-9. "Every metric is a backward induction on r"
- **Severity / mark:** medium · [edit]
- **Ids:** lit-resp-D12
- **Plan:** plan:473–474; plan:621–623 ("elimination holds at the level of monotone operators").
- **Sources:** With non-trivial information sets the optima of responsibility range over
  information-consistent profiles of the whole tree (`Values.lean:153–154`, `177–181`, `200–203`).
  The first sentence is false as stated; the second is unsupported for responsibility.
- **Resolution:** Restrict both sentences to the likelihood under a fixed profile and resolution
  and to the linear metrics. Say that the core offers a generic recursion on the rank over the
  stages of a move, of which the linear solver is one instance (brief C28).
- **Edit:** plan:473–474, 621–623.

### CO-10. Optima taken state by state presuppose an optimiser who observes the state
- **Severity / mark:** medium · [default]
- **Ids:** lit-steer-M3, lit-dima-M2, lit-namdp-M2
- **Plan:** policies depend on the state only through b_i (plan:438–440); the set recursion takes
  conv ⋃_a at each x (plan:893); "this fits as it is" (plan:937); tasks 4.5, 6.4, 9.2 carry no
  hypothesis; plan:909–910 mentions information states.
- **Sources:** The steerability note's eqs (9) and (11) maximise state by state. Dima et al.'s
  agent observes the state and the successor (M:74, 236–239). The nested-model drafts have one
  maximising agent with perfect information. With imperfect information the maximum cannot be
  taken state by state (H&H's μ ranges over scenarios of the whole information set).
- **Resolution (default; brief C29):** State these theorems with the hypothesis that the
  optimising mover's information map determines the state, as the sources do; state separately
  that without it the state-wise value is only a bound. The user may ask for versions on
  information states (lit-steer q8, lit-dima q5, lit-namdp q5).
- **Edit:** plan:621–623, 731–736, 893–910; plan:1316–1317, 1357, 1411–1414.

### CO-11. Aggregation and lumpability
- **Severity / mark:** medium · [edit]
- **Ids:** lit-traj-D5, lit-design-D3, lit-traj-D6, lit-traj-M5, lit-traj-M1
- **Plan:** plan:124 ("where the human cannot tell states apart"); glossary (plan:310–312: "all
  states of a cell behave alike"); plan:604–606; plan:809–811; tasks 1.6 and 6.2 (plan:1208–1209,
  1353–1354).
- **Sources:** Exact aggregation needs a condition on targets (Assumption "Unresolvability": the
  target columns are proportional to the weights); Lemma 14 then gives equality of the Ψ-averages
  of V over cells, with ζ-power means over source cells (N:310–334). Pointwise equality needs in
  addition that q^ω(s′ | x) is constant on source cells (Proposition 33, "Strong lumpability",
  N:845–850). The note's condition is "cannot steer within target cells", not a condition on
  information. The one-sided bound for V (Prop. 20) needs that no part of a cell is harder to aim
  at than the cell; the one-event bounds (Prop. 18) need Assumptions A and B; Remark 19 shows
  overstatement otherwise, but it is cyclic. Cell averages inside PP and LP are "a computational
  approximation" in the note (N:744–745, 842): what aggregates exactly is the Ψ-average of V.
- **Resolution:** Two named notions and two lemmas: (a) unresolvability gives cell averages; (b)
  strong lumpability gives pointwise values. Quote the hypotheses of Props 18 and 20 in tasks 1.6
  and 6.2, and say in 6.2 for which quantity aggregation is exact. Correct plan:124 to "cannot
  steer within cells". For the counterexample build an acyclic one (CO-2).
- **Edit:** plan:124, 310–312, 604–606, 809–811, 1208–1209, 1353–1354.

### CO-12. Truncation bounds: the geometric form, and counts
- **Severity / mark:** medium · [edit]
- **Ids:** lit-traj-D7, lit-design-D13
- **Plan:** plan:554–561 (a bound for bounded metrics; forms with intensities Λ); decision 11
  (plan:1011–1012); task 7.4 (plan:1377–1378).
- **Sources:** The plan keeps the general bound in words (range times the probability of more than
  n events), which needs no intensities; missing is the geometric form q^(n+1) (DD:494), since the
  finite layer has no Λ. Counts are not bounded: the kernel may have more than unit mass and the
  count can diverge (N:400, 520). A bound for counts (the reporter's derivation, re-derived by the
  verifier; to be proved): if Ku ≤ ρu for some u ≥ 1 and ρ < 1, then V_M − V_N ≤ ρ^(N+1) u/(1 − ρ)
  for M > N; if a solution V is known, V − V_N = K^(N+1) V.
- **Resolution:** State the bound with q in the finite layer and derive the Λ and Poisson forms in
  the measurable layer; add the count bound as a task.
- **Edit:** plan:554–561, 1011–1012, 1377–1378.

### CO-13. Terminal hazards and counts
- **Severity / mark:** medium · [default]
- **Ids:** lit-traj-M4
- **Plan:** plan:554–556 ("for metrics that vanish at the end it acts as extra discounting");
  plan:768–770; decisions 1 and 11.
- **Sources (the verifier's derivation):** A count does not vanish at the end (the empty goal gives
  1). A hazard at constant rate λ_∂ still acts on it exactly as extra discounting (the count with
  hazard is the count at rate ω_h + λ_∂), provided the termination event is not a waypoint and the
  terminal count is 1. This is a systematic change, not an error that vanishes with the cut. If
  the termination event is a waypoint, as decision 1 read literally would make it, a further term
  appears.
- **Resolution (default):** Say that the termination event is not a waypoint and that the terminal
  count is 1; this is the only reading under which plan:555 extends to counts. Confirm with the
  user.
- **Edit:** plan:554–556, 970–971, 1011–1012.
- **After the rulings (rulings 1 and 38):** the resolution stands and is restated for weights: the
  hazard changes a metric's weight function from (ω, χ) to (ω + λ_∂, χθ), with the factor function χ
  and θ(d) = e^(−λ_∂ d). Proved for one piece of a law of a waiting time (`hazard_piece`,
  `Trial/Models/Discount.lean`); for whole laws and for moves still to be proved (plan Section 5.3,
  decision 11; question C25).

### CO-14. What an immediate contribution may depend on
- **Severity / mark:** medium · [edit]
- **Ids:** lit-namdp-D5
- **Plan:** plan:215–216, 434–435 (the ambiguity agent "selects among several possible probability
  distributions"); plan:303, 598; Appendix A has no contribution field.
- **Sources:** In the drafts a selection fixes kernel row and reward together, and the coupling
  matters for decisions (NM:296–306; P2:127). The game form needs no change if c may depend on the
  ambiguity agent's action or on the landing state; the plan says nowhere what c may depend on.
- **Resolution (brief C31):** Say in 5.1 and 5.4 that immediate contributions may depend on the
  whole move: the event type, the action (including the ambiguity agent's selection) and the
  landing state.
- **Edit:** plan:303–304, 434–435, 591–598.

### CO-15. Entities as players: responsibility under merging of members
- **Severity / mark:** low · [edit]
- **Ids:** rt-results-M3
- **Plan:** plan:467–469; task 6.6 (plan:1360–1363).
- **Sources:** Merging two members of a group into one agent leaves `clbodm`, `lbods`, `odrsuw`,
  `eodpsuw`, `eodksuw` unchanged, but not `eodpsuw_t`, `odrsuw_t`, `eodksuw_t`; for these only a
  one-sided statement holds: merging never raises the group's degree ((IGC⁻), (ASM); over every
  `K`).
- **Resolution:** Name these theorems in 5.1 and task 6.6 as the candidates, and say that for the
  last three measures only a bound is to be expected.
- **Edit:** plan:467–469, 1360–1363.

### CO-16. The uninformed correction F(w)
- **Severity / mark:** low · [edit]
- **Ids:** lit-traj-D15
- **Plan:** plan:607–608.
- **Sources:** N:577–582: F(w) = 1 for w ≤ 1, and the formula assumes that χ is uniform.
- **Resolution:** Complete the formula; note that F needs the logarithm, hence ℝ.
- **Edit:** plan:607–608.

### CO-17. "Two options with identical laws"
- **Severity / mark:** low · [edit]
- **Ids:** lit-traj-D17
- **Plan:** plan:614–616; task 2.12(a) (plan:1252–1253).
- **Sources:** The note compares two micro-models with the same attainable laws of return time
  and state (Proposition 21), not two options of one model.
- **Resolution:** Reword as in Proposition 21; use Remark 22 (acyclic) with ζ = 2 and rational data.
- **Edit:** plan:614–616, 1252–1253.

### CO-18. One discount rate per human, or one for all
- **Severity / mark:** low · [edit]
- **Ids:** lit-empo-D12
- **Plan:** plan:533 (ω_h per human).
- **Sources:** The paper has one γ_h for all humans (AP:49–53); (P5), (T7) and (L4) rely on the
  common factor.
- **Resolution:** Keep per-human rates in the core; state the paper's results for a common γ_h.
- **Edit:** plan:533–534; task 3.1.
- **After the rulings (ruling 27):** discount rates are no part of a world model, and a game form
  stores none; they enter only in metrics. The paper's candidate has one rate for the robot and one
  for all humans alike; other candidates may have a rate for each human, or for each state
  (`DiscountRule`, `SafeAgents/Power/Axioms/Objects.lean`). The paper's results are stated for the
  paper's rule.

---

## 4. Section 5.5 (goals)

### GO-1. Goals that are sets of states, attained at the first visit, are needed from Stage 2
- **Severity / mark:** high · [edit]
- **Ids:** lit-empo-D1, lit-design-D2, lit-dyncon-D6, lit-empo-M1
- **Plan:** plan:343 ("Reach set … Not used at first"); plan:632–634, 638–646; decision 10
  (plan:1006–1008); `GoalSpec.meaning : Goal → List G.X` (plan:1790). Against these: plan:123,
  160–162, 338–339, 595, 700–705, task 3.1 (plan:1276–1277), R8 (plan:1641–1643).
- **Sources:** The paper's goals are sets of states (MT:199) and its IP sums over them; GAC is a
  discounted first-hitting probability (eq. (1)). All three trees of the dynamic-consistency note
  use such goals. With the goal types "used now" the embedding theorem cannot be stated. A reach
  goal is a finite union of cylinders, not a cylinder set; and a set of complete histories does
  not fix the time of attainment (on a chain s₀ → s₁ → g every history from s₀ lies in the set,
  yet C(s₀) = γ_h²). The plan contradicts itself here. The user has decided that both reach-type
  goals and waypoint-sequence goals are supported from the start (HANDOVER; brief F9).
- **Resolution:** Amend decision 10 and Section 5.5: a meaning is a set of states with first-hit
  semantics, or a waypoint sequence (in general a set of finite history prefixes with first-hit
  semantics); the meaning map gets a sum type. Reword R8 so that the time of attainment is fixed.
- **Edit:** plan:343–345, 632–634, 638–646, 664–670, 1006–1008, 1228, 1641–1643, 1788–1791.

### GO-2. The count recursion is misquoted
- **Severity / mark:** high · [edit]
- **Ids:** lit-traj-D1, lit-design-D1, lit-dyncon-D9, lit-empo-D6
- **Plan:** plan:640–642: X_h(s) = 1 + γ_h Σ_{s′} q_h(s, s′ | π_{−h}) X_h(s′) "of the
  trajectory-power note … q_h is defined in the note"; question 5 (plan:1668).
- **Sources:** N:80–85, eq. (2): V(s) = 1 + 1[s ∉ 𝒮^⊤] γ_h^ζ Σ_{s′} q(s′ | s)^ζ V(s′), the minimal
  non-negative solution; the long version of the paper has the same with 2^(I_h); DC:253–255 has
  X_h(s) = 1 + Σ q(s, s′)^ζ X_h(s′) with γ_h inside q and terminal value 1. No source has q_h, and
  the note has no X_h; the plan's form is that of DD:493 and matches no source. plan:533–534 ("the
  ζ-th power is taken after the transform") agrees with γ_h^ζ. In general the count kernel is the
  note's K (N:208); the product form K(x, s′) = w(s′)^(1−ζ) q^ω(s′ | x)^ζ holds on a finite state
  set whose states are the finest targets, and for cells under the note's Assumption C.
- **Resolution:** Use the note's eq. (2); the three sources agree on the ζ-th powers. Names as in
  GL-3. The recursion is not in the mature version of the paper (EM-5).
- **Edit:** plan:640–642, 1668–1669.

### GO-3. Weights and measures on goals are two different objects
- **Severity / mark:** medium · [default]
- **Ids:** lit-traj-D4, lit-empo-D4, lit-empo-M2, lit-dyncon-D7
- **Plan:** plan:656–657 (the goal average E_{g_h}); plan:691–696 ("in the sum over goals in
  individual power, and in the paper's averages E_g … the measure on goal labels induced by Ψ,
  which is uniform in the flat case"); decision 6 (plan:989–991); task 2.1 (plan:1228).
- **Sources:** The paper has no operator E_g and gives no weights ("averaged", MT:212). Its sum
  over goals in IP is an unweighted sum: a uniform probability weight would shift I_h by −log₂ of
  the number of goals and break I_h ≥ 0 and the "1 bit" of Cor. 1. In the note the flat case is
  weight 1 per target; the weight (Ψ(A)/p₀)^(1−ζ) is not additive; the count is the integral of
  (p₀ q̃)^ζ against Ψ/p₀ only in the fine limit (Remark 8); the note gives no measure for averaging
  over other humans' goals. The dynamic-consistency note's averages (uniform over the labels,
  the empty goal included; for path goals, over the goals that start at the current state) are
  what the plan's rule gives; they are that note's assumption, and they make L, unlike I_h, depend
  on unreachable goals.
- **Resolution (default):** Name both objects: (i) the weight of a goal in the IP sum and in
  counts (1 per label in the flat case); (ii) the probability measure, per state, with which the
  goal-conditioned policies of other humans are averaged; it is explicit model data, uniform in
  the flat case, and a framework decision, not the paper's definition. Goal weights are a general
  function into K (HANDOVER). The embedding theorem (task 3.1) names both.
- **Edit:** plan:656–657, 691–696, 989–991, 1228, 1276–1277.
- **After the rulings (rulings 3, 4, 12 and 22; question B9):** overtaken. (i) The weight of a goal
  is its volume, given with the goal set (`GoalSet.volume`); in the Round domain it is 1 for every
  goal. (ii) There is no goal averaging and no goal-averaging measure: the modeller's record gives
  the two believed behaviours π_H(g_h) and π⁰_H directly (plan Section 5.5, decision 6; question
  C1).

### GO-4. Trajectory goals: the label type, and "labels fixed before X"
- **Severity / mark:** medium · [default]
- **Ids:** lit-traj-D10, lit-traj-M2
- **Plan:** plan:340–341 ("visited in order"); plan:336–337, 632–634, 657–658 (labels are fixed
  before X); decision 10; L6; Appendix A (plan:1788–1791).
- **Sources:** The note's goals from a state are all finite sequences of outcomes of the next
  consecutive events, the empty one included (N:78, 87, 206–207). "Visited in order" allows gaps.
  A free label type does not ensure that every sequence occurs exactly once, which the identity
  V = Σ_g C_g^ζ needs. The note's goals are canonical in X, so their label type depends on X,
  against "labels fixed before X"; in the measurable layer no label type has V as its sum.
- **Resolution (default):** Define the trajectory count by the kernel, without labels. State
  V = Σ_g C_g^ζ as a theorem for the canonical label type of all finite state sequences
  (consecutive events, empty goal). Keep "labels fixed before X" for stored labels (actual goals)
  and record the exemption for canonical goal types in decision 10 and L6. Reason: only this
  reading keeps both the note's identity and non-circular actual goals. A trajectory goal as an
  actual goal is left open (lit-traj q2).
- **Edit:** plan:340–341, 632–634, 1006–1010, 1043–1044, 1788–1791.

### GO-5. Ψ and p₀: the missing landing law
- **Severity / mark:** medium · [edit]
- **Ids:** lit-traj-D9
- **Plan:** plan:319–322, 691–692 (p₀ is "a reference precision", a normative input).
- **Sources:** In the note p₀ is also a constraint on every landing distribution (Assumption A:
  the landing probability of a target is at most its weight), on which Props 3, 4, 18, 20 and
  Cor. 5 rest (N:118–123). In finite models only w = Ψ/p₀ enters.
- **Resolution:** Add the law "landing probability ≤ w" as a named predicate (L7). Store
  w : X → K in the finite layer; keep Ψ and p₀ for the measurable layer.
- **Edit:** plan:319–322, 691–692; Appendix A.
- **After the rulings (ruling 25; question B10):** the law stays a named predicate
  (`EventGameForm.LandingBound`). The finite layer no longer stores w: Ψ is a datum of the world
  model (`WorldModel.importance`), p₀ a parameter of the trajectory goal set (`GoalSet.trajectory`),
  and w = Ψ/p₀ is derived (plan Section 5.5).

### GO-6. Wording of "prevention goal"
- **Severity / mark:** medium · [edit]
- **Ids:** lit-steer-D6
- **Plan:** plan:342; plan:643–644.
- **Sources:** SN:268–271; SP:149–150: the goal is attained iff the robot avoids the j-th listed
  action at step j for every j ≤ k; the sources use single actions, not cells; step 1 is the
  robot's action in the next state; the empty goal is included. The plan's wording can be read as
  "prevent this sequence from occurring".
- **Resolution:** Reword: "a finite sequence (c¹, …, cᵏ) of action cells; attained if the robot's
  action at step j, counted from the next state, lies outside cʲ for all j"; say that the note has
  singleton cells (cells or single actions: lit-steer q6).
- **Edit:** plan:342, 643–644.

---

## 5. Section 5.6 (EMPO inside the framework)

### EM-1. The harmful policy model ("hedge") has no agreed formula
- **Severity / mark:** high · [user]
- **Ids:** lit-dyncon-D1
- **Plan:** plan:714–719 ("one that might turn harmful"); decision 13 (plan:1016–1019); task 3.6
  (plan:1285–1286). The plan gives no formula.
- **Sources:** The paper's only formula (AP:636–637; the long version has the same sentence) flips
  the signs of L and P in log units. Read literally, the intact robot counts a corrupted future at
  1/D_c with D_c = E Σ_u γ_r^u 2^(+ηP(s_u)); for a constant present cost c over a discounted length
  S this is c/S against the true c·S (one run: 0.088 against a true 11.36 and an intact 4.08). The
  literal reading is exact for a one-step corrupted future and keeps the order among corrupted
  futures of equal length; at the root of that run the cost still rises with the hazard, so the
  hedge is weakened, not reversed. The dynamic-consistency note's linear reading (DC:353):
  corrupted states keep the true present cost; the corrupted robot prefers large D; the intact
  robot counts the corrupted future at its true D. The hedge is a transformation of the model
  with a mode-dependent policy, not only a policy model.
- **Resolution:** The linear reading departs from the wording of a mature source; only the user
  can say whether that sentence is an erratum (lit-dyncon q1). Until then do not formalise a
  hedge as "the paper's", and let the plan say that this policy model is not yet defined.
- **Edit:** plan:717–718, 1016–1019, 1285–1286.

### EM-2. The human model behind the count recursion
- **Severity / mark:** high · [default]
- **Ids:** lit-traj-D3
- **Plan:** plan:706–708; decision 6 (plan:985–991: one policy π_h(b_h(x), g_h) conditioned on a
  whole goal label); task 3.2 (plan:1278).
- **Sources:** The recursion V = 1 + K_h V holds when the human aims at the next target only, and
  when the continuation from within a target region does not depend on where in the region the
  outcome lies (N:106–107, 209, 393; the second condition holds when targets are single states).
  With a policy that depends on the whole sequence, K_h is not defined and Σ_g C_g^ζ is not a
  kernel recursion in general.
- **Resolution (default):** Keep decision 6's π_h(b, g), which is the mature paper's human model,
  and state the recursion under a stepwise hypothesis (for trajectory goals the policy depends on
  the goal only through its next target; plus the second condition). The aiming map
  σ_h(target | event type, b_h(y)) is then a derived object. Settle before decision 6 freezes
  (lit-traj q2).
- **Edit:** plan:706–708, 985–991, 1278.
- **After the rulings (ruling 19):** overtaken in part. The aiming map is neither derived from
  π_h(b, g) nor an argument of the count: it is the modeller's believed joint behaviour for each
  aim, a field of the record (`cond` of `HumanModel`). The stepwise hypothesis becomes the named
  Assumption T, "one target at a time". The ruling does not touch the second condition of the
  sources (plan Section 5.6, decision 6; question B5).

### EM-3. A joint policy of the humans, or a product of per-human policies
- **Severity / mark:** medium · [default]
- **Ids:** lit-empo-D3, gt-strands-D2, gt-strands-M1
- **Plan:** plan:162; plan:700–706 ("the robot and then each human move with hidden
  information"); principle 1 (plan:480); decision 6.
- **Sources:** The paper's primitive is a joint π_ℋ(s, g) ∈ Δ(𝒜_ℋ) for goal profiles (MT:146); its
  equations use π_h(g_h) and π_{−h} without defining them from π_ℋ, and its own use is per human.
  Independent hidden sub-moves give product distributions only. In GT strategy profiles are
  products, but the execution layer runs an arbitrary law over legal joint actions
  (`RandomizedChooser`, `runRandomizedFor`), so a bridge does not force the product form.
- **Resolution (default):** State the embedding theorem under the hypothesis
  π_ℋ(s, g) = ∏_h π_h(s, g_h). Record that a correlated or profile-dependent π_ℋ is outside it, or
  needs a chance sub-move that draws a recommendation for each human, hidden from the others. A real-scalar
  bridge of the EMPO path law targets `runRandomizedFor`. Confirm with the user (gt-strands q1).
- **Edit:** plan:700–706, 985–991, 1276–1277.
- **After the rulings (rulings 4, 12 and 22):** overtaken. The paper's policy for a whole profile of
  goals is no datum. The believed behaviours are joint policies on the tuple of the information
  states of the believed players and may be correlated, without a chance move. The product
  hypothesis lapses; "uncorrelated" is a named property (`HumanModel.Uncorrelated`) and a condition
  of every bridge (plan Section 5.2, decision 6, L16).

### EM-4. Terminal continuation values; "up to an additive constant"
- **Severity / mark:** medium · [edit]
- **Ids:** lit-empo-D5, lit-design-D11, lit-dyncon-D11
- **Plan:** plan:703–705; plan:709–711; plan:443–444, 548–552.
- **Sources:** In the paper terminal states contribute their full term (eqs (1), (7)); their I_h
  and P follow from C = 1(s ∈ g_h). Under the time integral one round contributes
  ((1 − γ_r)/ω_r) γ_r^u 2^(−ηP(s_u)), and the integral over non-terminal states stops one term
  before the paper's sum. Equality up to a constant therefore needs the terminal continuation
  value ((1 − γ_r)/ω_r) 2^(−ηP(s)); the constant is −ρ log₂((1 − γ_r)/ω_r). Over a generic field
  there is no logarithm.
- **Resolution:** In 5.6 and task 3.1: the continuation value of GAC at a terminal s is
  1[s ∈ g]; those of the LP sum are derived from it; the theorem reads "occupation form = κ ·
  per-event form" with κ = (1 − γ_r)/ω_r.
- **Edit:** plan:548–552, 703–705, 709–711, 1276–1277.

### EM-5. The paper's individual power and the trajectory count are two definitions
- **Severity / mark:** medium · [edit]
- **Ids:** lit-empo-D6, lit-traj-D19
- **Plan:** plan:596 ("Trajectory count 2^(I_h)"); plan:707–708; task 3.2 (plan:1278–1279).
- **Sources:** The paper's IP is a pointwise non-linear aggregate (a sum of ζ-th powers) of linear
  GACs, for any goal set. The linear count recursion is not in the mature version; it agrees with
  the paper's I_h for the goal set of all trajectories on a tree with stepwise policies and weight
  1 (sufficient; necessity is not shown). The weighted count replaces the paper's axiom (I1).
- **Resolution:** Keep two definitions: (a) the paper's I_h for any goal set, computed pointwise
  from the vector of GACs; (b) the weighted trajectory count. Prove agreement in the common case;
  say which of the paper's axioms the weighted count satisfies.
- **Edit:** plan:596, 707–708, 1278–1279.

### EM-6. Decision rules need a tie rule
- **Severity / mark:** medium · [default]
- **Ids:** lit-dyncon-D2
- **Plan:** plan:714–719 and decision 13 ("a function of the power metrics"; "one backward
  induction computes both"); plan:174, 182–183 (β_r > 0 only).
- **Sources:** The paper uses β_r = ∞ (MT:464; AP:493) without a tie rule. The result depends on
  it: in the note's Tree 1, I_h(s₀) is −0.06 bits under uniform ties and 0.94 bits under a
  deterministic choice.
- **Resolution (default; brief C34):** A decision rule is a total, single-valued map from the
  values q(s, ·) to distributions; the tie rule is a parameter of the rule. For β_r = ∞ the
  default is the uniform distribution on the minimisers (the limit of the rule; it reproduces the
  note). State uniqueness of the joint backward induction under this hypothesis.
- **Edit:** plan:714–719, 1016–1019, 1285–1286.

### EM-7. Decision 13 has two parameters; commitments
- **Severity / mark:** medium · [edit]
- **Ids:** lit-dyncon-M2, lit-dyncon-D12
- **Plan:** plan:714–727; decision 13. The plan says nothing about commitments.
- **Sources:** The note's gain from binding "arises only because capability at earlier states is
  computed under the robot's actual later behaviour" (DC:207). Under a policy model that does not
  depend on the metrics, with ρ = 1 and β_r = ∞, no binding can gain (the verifier's inference,
  checked on Tree 1). The paper models commitments by restricted action sets in distinct states
  (AP:560); a restriction holds for a faulty robot, a resolution lapses.
- **Resolution:** Name two parameters in 5.6: the policy model under which power is evaluated,
  and the policy that generates the path law (plan:723–726 implies this). Say that commitments are
  state components that restrict availability (L3), a device separate from hypothetical policies.
  Candidate theorem for task 3.6: no gain from binding under a policy model that is independent of
  the metrics; Tree 1 is the counterexample for the actual policy.
- **Edit:** plan:714–727, 1016–1019, 1285–1286.

### EM-8. Where the constraint LP ≥ ℓ holds
- **Severity / mark:** medium · [edit]
- **Ids:** lit-dima-D7, lit-dima-M1
- **Plan:** plan:88–89, 331, 934–935 ("keeps … inside"); plan:723–727.
- **Sources:** Dima et al.'s guarantee is ex ante, at the state where the aspiration is given
  (M:200, 266): the one-sided aspiration yields LP ≥ ℓ at that state only. The EMPO paper's own
  examples of a constraint run along the trajectory (LP(s_t) not decreasing, or not below LP(s₀);
  "might however lead to an infeasible problem", MT:395). A bound at every reachable state is a
  different requirement, which the propagation step does not ensure.
- **Resolution:** Write "makes the vector of expected totals lie in". In 5.6 say at which state
  the constraint holds and that a constraint along the trajectory is another, possibly infeasible
  requirement (which one is wanted: lit-dima q2).
- **Edit:** plan:88–89, 331, 723–727, 934–935.

### EM-9. LP for general ρ "as a definition"
- **Severity / mark:** medium · [default]
- **Ids:** lit-design-D10
- **Plan:** task 2.1 (plan:1229); plan:543–544, 612–614, 1130.
- **Sources:** The finite layer stores only per-rate transforms; ρ ≠ 1 needs joint laws of
  durations and accumulations; over the generic field only natural ρ can be defined.
- **Resolution (default):** Define general (natural) ρ only for the synchronous special case with
  deterministic holding times, or defer it to the measurable layer; record the choice.
- **Edit:** plan:1229.
- **After the rulings (rulings 1, 7, 29 and 31):** the finite layer stores no per-rate transforms.
  It stores the laws of the waiting times, and a metric computes the weights at the rates that it
  needs (for natural ρ ≥ 2 at jω_r, j = 1, …, ρ). The default stands. For the candidates that are
  to satisfy the truncation axiom ρ = 1 is accepted, and ρ ≠ 1 stays a candidate known to fail it
  (ruling 41, 10 December 2026; `model-design.md`, Section 11.3, question 1; plan Section 5.4).

### EM-10. EMPO metrics on models with ambiguity moves
- **Severity / mark:** medium · [user]
- **Ids:** lit-namdp-D7
- **Plan:** plan:507–508, 621–623, 753–754; task 5.6. The plan covers linear metrics under fixed
  policies, minimum and maximum metrics, and a probabilistic credence in LP, but does not say how
  the EMPO metrics are defined when the model contains ambiguity moves.
- **Sources:** The drafts propose brackets through the chain of aggregators: sound, not tight;
  monotone only if the other agents' policies are given inputs.
- **Resolution:** The user decides whether this is in scope (lit-namdp q3). If so: each metric per
  resolution of ambiguity, then infimum and supremum over resolutions; GAC is linear in the kernel
  only for policies that do not depend on the resolved kernel.
- **Edit:** one paragraph in 5.6 (after plan:727); plan:1341–1342.

### EM-11. Hypotheses of the weight theorem
- **Severity / mark:** low · [edit]
- **Ids:** lit-traj-D16
- **Plan:** plan:712–713; task 3.4 (plan:1281).
- **Sources:** N:140–142; S:38–42: the hypotheses W ≥ 0 and the domain (0, 1] are missing; ℝ is
  needed for the Archimedean step, not only for real powers (a non-Archimedean counterexample
  exists).
- **Resolution:** State the theorem with these hypotheses; a version for natural ζ over
  Archimedean fields is possible (the reporter's reading).
- **Edit:** plan:712–713, 1281.

---

## 6. Section 5.7 (the other strands)

### ST-1. Steerability: what is defined, and what R_e is
- **Severity / mark:** high · [edit]
- **Ids:** lit-steer-D1, lit-steer-D2, lit-steer-M2
- **Plan:** plan:125, 571–572, 597, 643–644 (prevention goals "counted by the prevention
  recursion R_e"), 731–734 (R_e as the linear instance; S_r as a sum over cells); glossary
  (plan:323–324); tasks 2.2 and 4.5 (plan:1231, 1316–1317).
- **Sources:** In the note R_e is neither the sum over goals nor the steerability: R_e ≥ N̂_e ≥ N_e
  for e < 0, and −ζ′ log₂(1 + R_e − |G(s)|) is a lower bound on S_r(s); it equals the greedy
  Ŝ_r(s) if all σ̃(s, a) are point masses or e = 1 (sufficient conditions; SN:291–324). S_r(s) is
  defined through the capabilities C^g(s) of eq. (11):
  S_r(s) = −ζ′ log₂(1 + Σ_{g∈G(s)} (C^g(s)^(−1/ζ′) − 1)). The letter q stands for two objects: q(c)
  (a cell; eq. (2)) and q(s, a_r) (the next step; eq. (9)); the plan's formula uses the first and
  its glossary defines the second. The sequential S_r needs |G(s)| = R_0. For ζ′ → 0, the case the
  sources recommend for safety, the working quantity is M(s) of Prop. 3(e), a recursion with
  minima and products: a minimum metric, not an instance of V = c + KV, and computable over every
  ordered field.
- **Resolution:** Define three things: (i) C^g(s) and S_r(s); (ii) the greedy Ĉ^g and Ŝ_r;
  (iii) R_e as a linear instance, as the pair (R_e, R_0). State Prop. 3(a)–(e) as the link. Add
  M(s) (and min_c q(c)) as a second, non-linear instance. Glossary: q(c), q(s, a_r), C^g(s), N_e,
  |G(s)|. Reword to "bounded below through the recursion R_e". Which quantity is "the"
  steerability of the framework, and whether M(s) is in scope: lit-steer q2.
- **Edit:** plan:125, 323–324, 571–572, 597, 600–602, 643–644, 731–734, 1231, 1316–1317.

### ST-2. Steerability: prevention goals constrain actions; eq. (11) and the probability of the goal
- **Severity / mark:** high · [user]
- **Ids:** lit-steer-D5, lit-steer-M1
- **Plan:** decisions 1 and 10 (plan:970–971, 1006–1007: goals are sets of event histories,
  waypoints are states after events); plan:643–646; `GoalSpec.meaning` (plan:1788–1791); task 4.5.
- **Sources:** A prevention goal constrains the robot's action, which is a sub-move, not a
  waypoint. Eq. (11) equals the probability of the goal event only if the robot's action is a
  function of the state or does not influence the successor (a counterexample gives ¼ against ½).
  Three readings: (i) the robot's action is a function of the state (the note's own example; all
  formulas agree); (ii) the state records the action the robot has just drawn: eqs (9)–(13) hold,
  but a state-wise maximum then lets the overseer see that action before choosing, which gives
  larger capabilities; (iii) the note's simultaneous step, with the exact recursion on the joint
  kernel P(s′ | s, a_h, a_r), under which (11) needs the hypothesis that the successor does not
  depend on the robot's current action. Recording the robot's last action (a held control) does
  not reproduce (9)–(13).
- **Resolution:** The user chooses the reading (lit-steer q1); the note is the less mature side,
  so (11) may need the hypothesis added there. In every case histories record the actions taken
  and goals may refer to them (brief C30), and "agreement with the note" in task 4.5 carries the
  hypothesis of the chosen reading.
- **Edit:** plan:643–646, 1006–1007, 1316–1317, 1788–1791.

### ST-3. The extensive-form view needs "no label twice on a path", not perfect recall
- **Severity / mark:** high · [default]
- **Ids:** rt-core-D1, lit-resp-D3, rt-results-D4, gt-protocol-D2, rt-core-D10, gt-protocol-D3,
  gt-strands-D7, lit-design-M1, rt-core-M5, gt-protocol-M2
- **Plan:** glossary (plan:286–287: "An agent never forgets what it knew or did"); plan:496–498;
  plan:739–743 ("perfect recall becomes a checkable property of the information maps"; RT's
  theorems "apply … directly"); plan:1267; tasks 4.2 and 4.3 (plan:1310–1313); plan:1556–1558.
- **Sources:** `GTree.wfB` requires that the label of a decision node does not occur below it
  (`Tree.lean:226–236`): no information set contains a node and one of its descendants. Nearly
  all axioms and theorems of RT assume `T.WF`; the definitions of the measures do not. This is
  weaker than perfect recall, which RT does not require; recall appears as
  `GTree.PerfectGroupRecall ag G` (with G = {i} it is individual recall and implies the label
  condition), and complete information as "each label at most once". A falling rank does not
  prevent an agent from acting twice at one information state (a memoryless agent); such a model
  unfolds into a tree that is not `WF`. GT has two forms: `PerfectRecall` (all histories) and the
  weaker `DecisionRecall` (at decision points, as in RT). Behavioural → mixed needs only "acts
  once at each information state"; mixed → behavioural needs a condition that GT derives only
  from `PerfectRecall`. The glossary wording is stronger than both sources. Recall is a property
  of the information maps together with the histories from a start state; EMPO-style Markov
  models (b_i the identity) fail it wherever the state graph merges histories with different own
  play.
- **Resolution (default):** (i) A named predicate "no information label recurs along a path from
  x₀" is a hypothesis of the unfolding (task 4.1) and of every use of RT's theorems; it is not
  part of the core's well-formedness; Section 5.7 says that `WF` needs this, not perfect recall.
  (ii) Recall is defined through the agent's own record of (information, action) pairs, in two
  named strengths with the implication between them (the decision-site form, which is RT's and
  GT's `DecisionRecall`; the all-histories form, GT's `PerfectRecall`); the weakest that suffices
  is used. Task 4.3 characterises no absent-mindedness, complete information and perfect group
  recall. (iii) Models in which a label recurs are outside the responsibility view unless the
  labels are made distinct (for example by a move counter in b_i); default: outside. (iv) Reword
  the glossary and plan:496–498.
- **Edit:** plan:286–287, 496–498, 739–743, 1267, 1306–1313, 1556–1558.

### ST-4. Conventions of the unfolding: successors of probability zero, single successors
- **Severity / mark:** high · [default]
- **Ids:** rt-core-D2, lit-resp-D8, lit-resp-D13, rt-results-M2, rt-core-M1, gt-design-M4
- **Plan:** plan:737 ("A finite extensive form is a special case of the event game form"); task
  4.1 (plan:1306–1309: "the same path law, outcomes and information structure"); L1
  (plan:1030–1033).
- **Sources:** That criterion does not fix the degrees. Removing a branch of probability 0 can change
  `eodpsuw_t`, `odrsuw_t`, `eodksuw_t` (over every ordered field) and H&H's variants 0, 2, 3, 4
  (`clbodm`, `quwods`, `odquws`, `odquwns`), not `odrsuw`, `eodpsuw`. Removing a decision node with one action can
  change the three atom closures; variants 0–4 are unchanged. A kernel has no successor set apart from
  its support, so trees with zero-probability branches cannot be represented. RT records its
  conventions: trees carry no zero-probability edges, and no node, whether decision, chance or
  ambiguity, has a single successor (`GTree.PosProb`, `GTree.NoUnary`; own check of
  `Results/Convention.lean:27–33`). In a tree each action has one child, so a random landing after
  a player's action becomes an inserted chance node, and a deterministic landing would give a
  chance node with one successor, which must be contracted.
- **Resolution (default: the mature library's recorded conventions):** The unfolding lists
  successors of positive weight only and creates no node with a single successor (forced moves
  and sure-thing chance or ambiguity nodes are contracted); it proves `PosProb` and `NoUnary` for
  its output. Invariance under the remaining choices (order, label names) follows from RT's
  (Reindex) and (Relabel). The claim of plan:737 is restricted to trees with positive
  probabilities and no unary nodes; the round trip holds up to contraction and renaming. The core
  needs a computable support (L1). The alternative proposed in lit-resp-D13 (keep decision nodes
  exactly as the model has them) conflicts with `NoUnary` for single-action decisions. Confirm
  with the user (rt-results q4).
- **Edit:** plan:737–743, 1030–1033, 1306–1309.

### ST-5. Responsibility on coarse and truncated models: what a bracket bounds
- **Severity / mark:** high · [default]
- **Ids:** lit-resp-D2, rt-results-D8
- **Plan:** plan:550–551 (at a truncation, "for responsibility, a chance or ambiguity node over
  outcomes"); plan:611–612; plan:743–744 ("coarse models carry brackets"); plan:779; task 6.4
  (plan:1357: "sound responsibility brackets … monotone under refinement").
- **Sources:** Ranges of the likelihood per option profile do not determine H&H's variants 3
  and 4: two models with equal ranges have ρ = 1 and ρ = 1/2. Replacing a cut-off continuation by
  a chance or ambiguity node over outcomes changes values (variant 3 at a safe outcome: 0 in the
  full tree, 1 with an ambiguity node, 1/2 with a fair chance node). The plan claims brackets, not
  exact values, and defines no responsibility bracket; the examples show that likelihood ranges
  can give an empty statement about degrees. Degrees are not monotone under changes of
  information: merging two information sets of a member lowers `odrsuw`; a split moves `eodpsuw_t`
  both ways; refinement of outsiders' information is monotone only for some measures. The
  guaranteed likelihood has a recursion at chance nodes only when the children share no label.
- **Resolution (default):** Responsibility is computed on the fine unfolded tree. On macro models
  the brackets bound the likelihood of the undesired outcome set per option profile (as plan:779
  says), proved from RT's recursion lemmas. Bounds on degrees are an open task per measure, with
  its own definition. No cut below a decision of the assessed group. Task 6.4 says which
  quantities are bracketed (γ, μ or degrees) and whether perfect information is assumed
  (lit-namdp q5).
- **Edit:** plan:550–551, 611–612, 743–744, 779, 1100, 1357.

### ST-6. Responsibility quantifies over pure strategies and scenarios; opened and closed movers
- **Severity / mark:** medium · [default]
- **Ids:** lit-resp-D11, rt-core-D3, rt-core-M3
- **Plan:** plan:278–280 ("letting one agent's choice vary while the rest stays fixed");
  plan:496–498; decision 3 (plan:975–977); task 4.1 ("same path law").
- **Sources:** Responsibility never evaluates one closed model: a scenario is a pure profile of
  the others together with a resolution, and the measures take minima and maxima over it
  (RP:223–230, 456–487; `Values.lean:153–154`, `177–178`). RT has pure profiles only and no type
  of outcome distributions (event probabilities `like`; path weights outside the core). An agent
  whose behaviour is given by a policy is a chance node for H&H, and this changes the values
  (one example: variant 3 goes from 1 to 3/2, variant 4 from 0 to 1/2).
- **Resolution (default):** Record in decision 3 that the responsibility quantifiers stay pure.
  The unfolding takes an explicit argument saying which movers are opened (decision nodes) and
  which are closed into chance nodes by their policy. Task 4.1 states correctness as equality of
  `like` and of the reach probabilities (CO-8) with the event probabilities of the closed model,
  for pure profiles of the opened movers. Which movers are opened when an AI player is assessed in
  an EMPO-style model: lit-resp q2.
- **Edit:** plan:278–280, 975–977, 1306–1309.

### ST-7. Group information: "product of the members' information maps"
- **Severity / mark:** medium · [default]
- **Ids:** lit-resp-D10, rt-core-D4, rt-results-D6, gt-strands-D3
- **Plan:** plan:513–515; decision 9 (plan:1004–1005); plan:627–628; task 4.7 (plan:1320–1321).
- **Sources:** The phrase has two readings. As "each member acts on its own map; nothing is
  pooled" (supported by plan:514–515) it agrees with H&H, RT and GT, where a group strategy is a
  tuple of own-information strategies. As a class of states that the group cannot distinguish it
  is a third model beside RT's two (`ownerInfo`: the information set of the member who acts;
  `groupRecall`: the same, restricted to equal histories of the group's own actions), and it would
  need information of non-movers, which the labels (i, b_i(x)) do not carry. RT's main measure is
  fixed to `ownerInfos`; almost all results use it.
- **Resolution (default):** Reword decision 9 and 5.2: "each member's policy reads only its own
  information map; a group strategy is the tuple of its members' policies; nothing is pooled
  without message actions". The class of states a group cannot distinguish is a separate
  parameter of the responsibility view; default `ownerInfo` (H&H's model). Product information is
  not claimed for this strand. Confirm the default (lit-resp q4); it also decides whether the
  order of hidden sub-moves matters for groups (WP-1).
- **Edit:** plan:513–515, 627–628, 1004–1005, 1320–1321.

### ST-8. Steerability: two settings, and more than one fleet aggregate
- **Severity / mark:** medium · [default]
- **Ids:** lit-steer-D3, lit-steer-D7, lit-steer-M4, lit-steer-D14
- **Plan:** plan:118–119, 125 ("finite stochastic game"); plan:625–628 ("never a pooled
  capability"); plan:734–735 ("the fleet aggregate"); tasks 2.2, 2.13, 4.5.
- **Sources:** S_r (eq. (7)), every fleet aggregate and every link to human power are defined for
  a strategic form with behaviours and partitions (which also covers sequential models); Section 4
  of the note treats one robot in a sequential model, with the other robots' fixed policies
  integrated out. The fleet aggregate is not unique: F (eq. (5)), F⁰ (eq. (17)), weighted and
  targeted forms; the additive quantities are Σ_r 2^(−ξ′S_r) for F and Σ_r (2^(−ξ′S_r) − 1) for
  F⁰. For prevention, the coalition merge takes the union of the robots' goals and equals F⁰ at
  ξ′ = 1/ζ′, so the plan's rule fits both; pooled capabilities occur only in the attainment
  variant. No explicit formula is given for a fleet aggregate over trajectory goals; the intended
  object is F (or F⁰) applied to the per-robot values S_r(s). That the note's axioms give F for
  the standard S_r is not secured.
- **Resolution (default):** Describe both settings in 3.1. Split task 2.2 into (A) behaviour maps,
  partitions, p, q, S_r⁺, S_r, F, F⁰ on any finite model, and (B) trajectory prevention goals,
  C^g, R_e for one robot. Name F as the default and F⁰ as the variant, each with its additive
  quantity. Treat the axiomatic characterisation of F as unproved. F, F⁰ or both: lit-steer q4.
- **Edit:** plan:118–119, 125, 625–628, 734–735, 1231, 1255–1258, 1316–1317.

### ST-9. Steerability: layering, and the robot's action in terminal states
- **Severity / mark:** medium · [default]
- **Ids:** lit-steer-D4, lit-steer-M5
- **Plan:** plan:125; plan:252–255; plan:546–548.
- **Sources:** The note's sequential model is layered: all paths from s have T(s) steps
  (SN:248–252); G(s) and |G(s)| are not defined otherwise. In the note the robot also acts in
  terminal states (eq. (9) uses π_r(s′) at a terminal s′, and |G(s)| counts that step); in the plan
  a terminal state has no move, so a framework model has one robot action fewer per path.
- **Resolution (default):** State layering as a hypothesis of task 4.5 (the rank falls by one per
  round; terminal iff rank 0), and shift the horizon by one or record the last action, as ST-2
  requires anyway. How goals longer than a path count without layering: lit-steer q3.
- **Edit:** plan:125, 1316–1317.

### ST-10. Steerability: a fully rational overseer, or a given policy; ties
- **Severity / mark:** medium · [default]
- **Ids:** lit-steer-D9
- **Plan:** plan:731–733; decision 6 (plan:985–991); plan:621–623.
- **Sources:** The overseer is "fully rational": p, q and C^g are maxima over its strategies, so
  they are maximum metrics, not linear ones, and differ from decision 6's given goal-conditioned
  policy. The greedy action is "a maximiser", so σ̃ and R_e depend on a choice under ties.
- **Resolution (default):** Define capabilities for a given goal-conditioned overseer policy
  (linear per goal, as in decision 6) and, separately, the optimal value (CO-10 applies). Make
  the greedy action data, with optimality as a hypothesis.
- **Edit:** plan:731–736, 1316–1317.

### ST-11. Discounted steerability is open
- **Severity / mark:** medium · [edit]
- **Ids:** lit-steer-D12
- **Plan:** R9 (plan:1644–1645: constraints "on aggregate steerability"); plan:533–535; principle
  3 (plan:483).
- **Sources:** By the sources such a constraint is slack in finite-horizon models and needs a
  stationary, discounted definition that does not exist yet. The one candidate (SN, eq. (33))
  discounts logarithms in a minimum recursion; it is not a per-rate kernel and not linear.
- **Resolution:** Keep rate 0. Add a note to R9 and 5.3 that a discounted steerability is open
  and may not fit "discounting inside the capabilities".
- **Edit:** plan:533–535, 1644–1645.

### ST-12. "World-model updating" means two things
- **Severity / mark:** medium · [edit]
- **Ids:** lit-namdp-D6
- **Plan:** In plan:128 it is model revision by refinement; in 5.7 (plan:750–760), Stage 5 and
  trial 2.5 it is filtering of beliefs. Model revision appears elsewhere (plan:71–72, 883–884,
  867–868; task 6.5).
- **Resolution:** In 5.7 distinguish belief updating (filters, Stage 5) from model revision
  (refinement, Stage 6 and extension point A). Add a trial definition to Stage 2: one coarse pair
  delegated to a sub-model, with its guarantee and ceiling.
- **Edit:** plan:750–760; Stage 2 task list (after plan:1238).

### ST-13. Capabilities per model hypothesis; who is unsure
- **Severity / mark:** medium · [default]
- **Ids:** lit-dyncon-D4, lit-dyncon-M1
- **Plan:** principle 4 (plan:484–486); plan:750–754; task 5.6 (plan:1341–1342).
- **Sources:** The plan fixes capabilities per hypothesis ϑ. This follows the trajectory note:
  capabilities "are evaluated in the world that was drawn", and the uncertainty "is aggregated at
  the level of LP, not by averaging V or I_h" (N:829–841); a human's ignorance acts through the
  policy π_h(b_h(x), g_h). The dynamic-consistency note also computes a "shared" case (the ζ-th
  power after averaging over the worlds), with other decisions (thresholds 0.614 against 0.625);
  that case is the paper's equations applied to another model, the predictive tree without ϑ in
  the state. The conflict is between two less mature notes.
- **Resolution (default):** Keep the plan: it agrees with the trajectory note and needs no second
  metric. Add to principle 4 that the shared case is expressible as a second model in which ϑ is
  integrated out. Which model applies when the human does not know ϑ either: lit-dyncon q2.
- **Edit:** plan:484–486, 750–754, 1341–1342.

### ST-14. Exact beliefs and the AI player's own policy
- **Severity / mark:** medium · [default]
- **Ids:** gt-strands-M5
- **Plan:** decision 4 (plan:978–981); plan:745–747, 754–759; task 5.2; L9.
- **Sources:** In GT a Bayes belief takes the whole policy profile; the player's own strategy
  drops out only under a reach condition that follows from decision recall, and at positive mass.
  So an exact belief is a function of the AI player's memory alone only if the AI player recalls
  its own play at its decision states. Otherwise it can depend on the AI player's own policy,
  which matters for the hypothetical policies of decision 13 and for L9.
- **Resolution (default):** Define the exact belief relative to a full policy profile, and prove
  independence of the own policy under the recall hypothesis. The alternative, to require recall
  of own play for AI players, is gt-strands q4.
- **Edit:** plan:978–981, 1332–1333.

### ST-15. The hidden initial ambiguity move and responsibility
- **Severity / mark:** medium · [edit]
- **Ids:** lit-resp-D6, lit-resp-M2
- **Plan:** plan:504–512; decision 5 (plan:982–984); task 4.6 (plan:1318–1319).
- **Sources:** H&H's variants 0 and 1 fail the decision part of the axiom on moving ambiguity
  forward; variants 2–4 and RT's working main measure have it. H&H give the normal form "at most
  one ambiguity node and only as its root node" for functions with their axioms. So the encoding
  agrees with the sources for every measure except variants 0 and 1, and the plan claims the
  reduction only under fixed policies.
- **Resolution:** Add to decision 5 and task 4.6: for responsibility the reduction is not
  value-preserving for variants 0 and 1, nor for ambiguity that can react to the group's choice.
- **Edit:** plan:982–984, 1318–1319.

### ST-16. Waypoint flags in an embedded tree
- **Severity / mark:** low · [user]
- **Ids:** lit-resp-D14
- **Plan:** plan:739 ("wp = 1 at outcome nodes"); plan:441–442, 1779.
- **Sources:** The flag belongs to moves; outcome nodes have none; responsibility does not use
  waypoints. If only the moves that land in an outcome node are flagged, a whole tree is one
  event, and "within an event" in task 4.4 covers the whole tree.
- **Resolution:** The plan must say which moves of an embedded tree carry wp = 1. No source
  decides this (lit-resp q5).
- **Edit:** plan:739.

### ST-17. Scope of the steerability strand
- **Severity / mark:** low · [user]
- **Ids:** lit-steer-D15
- **Plan:** plan:64–65, 76–78; tasks 2.2 and 4.5.
- **Sources:** The plan omits attainment steerability and the results that tie steerability to
  human power (SN: Thm 1, Props 10–13), although combining strands is a stated aim.
- **Resolution:** The user decides the scope of task 4.5 (lit-steer q7).
- **Edit:** plan:1231, 1316–1317.

---

## 7. Sections 5.8 to 5.11

### HX-1. Hierarchies (Section 5.9) do not express the nested-model drafts
- **Severity / mark:** high · [user]
- **Ids:** lit-namdp-D3, lit-namdp-M3, lit-namdp-M4
- **Plan:** plan:790–812; decision 14 (plan:1020–1022); task 6.1 (plan:1351–1352); R2
  (plan:1625–1627); R7 (plan:1639–1640); question 8 (plan:1673–1674).
- **Sources:** The plan's hierarchy has global levels, total state maps, one option per coarse
  action, actor maps, a prior per level, and exactness as an image of dynamics. The drafts have
  local sub-models beneath single state–action pairs, exit maps only, a set of implementations
  per coarse action, an entry distribution, and containment as the relation. The plan already
  holds two parts of the construction: a refined pair is a macro model whose actions are options
  (plan:773–775, 783); extension point B has the set over all sub-policies (plan:896–898) and a
  containment condition (plan:905–907). What is missing is a reduction that merges a block of
  options into one coarse action with a set-valued consequence, with nature choosing inside the
  block; R2 lists reductions in time, space and actors only. R7 makes nested models with
  ambiguity a requirement of the finished framework.
- **Resolution:** The user chooses (lit-namdp q2): (a) add "local refinement" to 5.9 (one coarse
  step is replaced by a sub-model with entry distribution, exits and exit map; a set of options
  per coarse action; containment of the eliminated annotations); (b) keep 5.9 and treat the
  nested models as flat models with a refinement relation, which must still meet R7; (c) add
  action aggregation as a fourth reduction, with the sets in `Core/Sets`. Section 5.9 is
  provisional, so nothing freezes before Stage 6.
- **Edit:** plan:790–812, 1020–1022, 1351–1352, 1625–1627, 1673–1674.
- **After the rulings (rulings 11 and 13 to 16):** overtaken. Models of partial scope that overlap
  only in parts of reality must be natively possible. Alternative (b), which was the working
  default, does not meet this: local refinement beneath a part of a coarser model is native, as in
  (a) or in something more general. Items 1 to 3 of plan Section 5.9 are marked as not meeting
  rulings 11 and 16, and the families of models are designed anew at Stage 6 (plan decision 14, task
  6.1; question C22; `model-design.md`, Section 9).

### HX-2. "This fits as it is": an assumption of Dima et al. cannot hold
- **Severity / mark:** high · [edit]
- **Ids:** lit-dima-D4
- **Plan:** plan:902–904, 937 ("This fits as it is"); task 9.2 (plan:1413–1414: "restated over the
  generic field"); the bridge (plan:943–950).
- **Sources:** The paper assumes that all reference simplices have full dimension d and defines
  its tracing maps under that assumption (M:342–344, 350–354). The assumption cannot hold: the
  feasible set of a state–action pair is a single point whenever all its successors are terminal.
  A Lean theorem that copied it would be vacuous. A vertex-to-vertex map can fail to exist when
  two reference values at (s, a) coincide while the values at a successor differ. In the bridge
  to active inference the feasibility sets are degenerate by construction.
- **Resolution:** Restate without the assumption: coefficient vectors instead of tracing maps;
  reference families of any finite size; "reference hull" instead of "simplex".
- **Edit:** plan:934–941, 1411–1414.

### HX-3. Exactness is per metric, through annotations
- **Severity / mark:** medium · [edit]
- **Ids:** lit-traj-D13, lit-design-D4
- **Plan:** plan:783–785 ("The macro model is exact for policies restricted to the chosen
  options"); plan:790–811 (a level is an event game form; a level is exact "when its dynamics are
  the image of the finer dynamics"); plan:774–775.
- **Sources:** Counts aggregate over all micro goals with waypoints in the eliminated states and
  are not determined by the coarse dynamics or by a chosen set of options (N:402–429). The design
  document attaches annotations per metric (c and K̃ per rate, weights, brackets) to every coarse
  model. The plan says elsewhere that transition laws are not enough (plan:614–616) and adds
  "(lumpability, with the weights of that metric)" (plan:809–810), but a level has no place for c
  and K̃. Profiles of options chosen simultaneously are not single-level models in the sense of
  plan:794.
- **Resolution:** Give each level annotations per metric. Define exactness per metric as
  commutation of the metric with the reduction (R2), through the annotations, not through the
  dynamics alone. Say in 5.8 that the count annotations come from the fine model, and how
  simultaneous option profiles become sub-moves.
- **Edit:** plan:772–785, 790–811.
- **After the rulings (ruling 16):** exactness stays a property per metric. The numbers c and K̃ are
  no annotations of a level: they are inputs of the metric's formula at the blind spots of the
  coarse model, computed from the fine model or estimated, and held next to the metric (plan
  Sections 5.4, 5.8 and 5.9, requirement R2).

### HX-4. Model codes: nesting depth, self-reference, freeze point
- **Severity / mark:** medium · [default]
- **Ids:** lit-design-D8
- **Plan:** plan:881–888 (codes "allow self-reference"); plan:869–872; L6 (plan:1043–1044); two
  freeze points for codes: Stage 5 (plan:1099) and Stage 8 (plan:1021–1022, 1102).
- **Sources:** The design document has a finite nesting depth of subjective models (DD:329). With
  self-reference, a quantity evaluated inside an agent's own model is not well-founded in
  general. The plan notes the same problem for goals (plan:669–675), not for codes.
- **Resolution (default):** A well-founded order on codes is the standing hypothesis of theorems
  that evaluate inner models; self-reference is a separate, marked fixed-point construction. One
  freeze point: the representation of codes at Stage 5, where it is first used (principle 3 of
  Section 7.1); interpretation maps at Stage 8.
- **Edit:** plan:881–888, 1020–1022, 1099, 1102.
- **Status (25 December 2026):** the default is kept at Checkpoint 5, with references counted after
  at least one move (`RefersAfter`, `WellNested`); as first formalised the order admitted no code.

### HX-5. The aspiration rule and memory
- **Severity / mark:** medium · [default]
- **Ids:** lit-dima-D1, lit-dima-D2
- **Plan:** principle 8 (plan:490–492: decision rules are plug-ins); plan:242–244, 275, 438;
  plan:825–827; plan:937–939; L2 (plan:1034); Appendix A (plan:1768).
- **Sources:** The paper's policy draws the action and the next memory state jointly, and the
  memory update (aspiration propagation) is specific to the rule (M:135–141). In the plan a policy
  is a kernel on actions and memories are written by the post-event kernel, which is part of the
  model; so the rule is not a policy that plugs into an unchanged model. The paper needs a finite
  memory set and does not construct it; an aspiration is a set, or a pair (shift, scale) over K
  for the shrinking variant only. Three ways out: (a) actions that write memory; (b) the merged,
  deterministic update as a rule-specific memory update; (c) with the merged update the aspiration
  is a function of the AI player's history of states and own actions, so the rule is an ordinary
  history-dependent policy on a model with generic perfect-recall memory.
- **Resolution (default):** (c) for the first formalisation, with the aspiration stored as a
  finite label (the history, or an index into the reachable aspirations) and a meaning map into
  sets (L6). In general a decision rule is a policy plus, where needed, a memory update on a model
  augmented by a memory type (task 5.1; brief C33). Add a trial definition to Stage 2, next to
  task 2.8. The choice among (a) to (c) is lit-dima q1.
- **Edit:** plan:490–492, 937–939; Stage 2 task list (after plan:1243).

### HX-6. Extension point B and task 9.2: what is to be proved
- **Severity / mark:** medium · [edit]
- **Ids:** lit-dima-D3, lit-dima-D5, lit-dima-D6, lit-dima-D14, lit-dima-M3, lit-dima-M4
- **Plan:** plan:893–894 (the recursion, on states); plan:900–904 ("Inner approximations … are
  guarantees"; Carathéodory); plan:155–156; task 2.8; task 9.2 (plan:1411–1414); `Core/Sets`
  (plan:1120).
- **Sources:** (i) Inner approximation is not enough for propagation: the paper's simplices work
  because the same Markov policies define them at all states (its conditions (6), (7);
  M:288–304). (ii) The paper's ingredient is its Lemma 1 (the values of pure Markov policies
  generate the feasibility set), which task 9.2 does not list; the paper relies on Carathéodory's
  theorem without naming it; Mathlib's theorem has no count d + 1; read literally, plan:902–903 is
  trivial and has content only for pure Markov policies. (iii) There is no theorem to restate:
  the guarantee is prose, and its hypotheses differ between places. (iv) The design document's
  wording, "aspiration propagation keeps E_t inside an inner approximation", is the correct one;
  the plan changed it to "keeps the expected total inside". (v) The paper alternates sets for
  states and sets for state–action pairs, and aspirations alternate likewise; in the event game
  form the owner of the next event is random given x, so "at events of the AI player" is not a
  property of x, and events of other players lie between two decisions. (vi) As an existence
  statement the guarantee needs neither memory nor propagation.
- **Resolution:** `Core/Sets` gets the notion of a self-supporting family, the lemma
  "self-supporting implies inside the feasibility set", and propagation inside such a family. The
  set-valued operator gets explicit stages (state, drawn event and pre-event state, action) and
  says how an aspiration crosses other players' events. Task 9.2 lists Lemma 1 and three
  statements: a convex aspiration set that meets the feasibility set at x₀; a start from a
  non-empty convex subset inside a reference hull; the conclusion that the policy's value lies in
  the aspiration set. Restore "keeps the aspiration inside". Order of work: the recursion, Lemma 1
  and these statements first; the propagation rule with its choices second (scope: lit-dima q3).
- **Edit:** plan:155–156, 893–904, 1120, 1243, 1411–1414.

### HX-7. Satisficing active inference
- **Severity / mark:** medium · [edit]
- **Ids:** lit-dima-D12
- **Plan:** plan:943–950; task 9.3 (plan:1415).
- **Sources:** {G ≤ G₀} is not a polytope and needs ℝ; non-degeneracy fails; the metrics need a
  step index in the state; the components f_{τ,o} sum to 1 over o only if step τ is reached with
  probability one under every policy. The bridge is not in the paper.
- **Resolution:** State task 9.3 through the statements of HX-6: for a convex A ⊆ ℝ^d that meets
  the feasibility set at x₀ there is a policy whose value lies in A; d = T(|O| − 1) + 1, or no
  assumption on the dimension; a fixed episode length as a hypothesis.
- **Edit:** plan:943–950, 1415.

### HX-8. Section 5.10: two sentences that presuppose optimising players; message actions
- **Severity / mark:** medium · [default]
- **Ids:** gt-strands-D4
- **Plan:** plan:852–864; decision 9 (plan:1004–1005); glossary (plan:293–294); tasks 5.5, 8.3.
- **Sources:** "Sharing could never hurt the team" holds for a jointly optimal team policy, not
  for arbitrary fixed programs. The Crawford–Sobel partition result is about equilibria of a
  sender–receiver game with costless, unverifiable messages. Neither can be a theorem about AI
  players whose behaviour "is given by their code" without a behavioural assumption. Decision 9
  does not say whether message actions are costless or verifiable. GT offers no base for either
  result.
- **Resolution (default):** Mark both sentences as motivation and attach the assumption under
  which each would be proved (an optimal team policy; equilibrium among deployers or inside an AI
  player's model). Add to decision 9 what a message action can and cannot do. Whether they are to
  become theorems: gt-strands q2.
- **Edit:** plan:859–864, 293–294, 1004–1005.

### HX-9. Discount rates per coordinate
- **Severity / mark:** medium · [edit]
- **Ids:** lit-dima-D15
- **Plan:** plan:907–908 (different rates per coordinate keep "the recursion linear and convexity
  intact"); plan:726–727 (the LP coordinate combined with task metrics).
- **Sources:** The paper is undiscounted. A scalar discount or a sub-stochastic kernel keeps the
  propagation step. Per-coordinate factors keep the convexity of feasibility sets but break the
  shift-and-shrink step and the (shift, scale) encoding. plan:726–727 is the per-coordinate case
  unless all coordinates share one rate.
- **Resolution:** Add the qualification; treat per-coordinate rates as new theory.
- **Edit:** plan:726–727, 907–908.

### HX-10. The trajectory-power micro-model: what is an extension
- **Severity / mark:** low · [edit]
- **Ids:** lit-traj-D11
- **Plan:** plan:768–770.
- **Sources:** The note has deterministic flows and no cut; "diffusion-driven clocks", the event
  budget, the terminal hazard and the time horizon are not in it.
- **Resolution:** Say that these are extensions of the note's micro-model.
- **Edit:** plan:768–770.

### HX-11. Macro view: "steerability: the same data for the prevention recursion"
- **Severity / mark:** low · [edit]
- **Ids:** lit-steer-D10
- **Plan:** plan:776–778.
- **Sources:** The sources contain no reduction result; the dependence on the granularity of
  actions and of the time step is an open question there. Exactness of elimination for R_e
  follows from the linear core but says nothing about S_r.
- **Resolution:** Mark the line as open.
- **Edit:** plan:778.

### HX-12. "Steerability need[s] the alternative actions" of AI players
- **Severity / mark:** low · [edit]
- **Ids:** lit-steer-D11
- **Plan:** plan:828–830.
- **Sources:** What is varied is the overseer's choice; the robots keep fixed policies; their
  action sets matter only as the list of things to prevent.
- **Resolution:** Reword: "steerability reopens the overseer's events; the AI players' action sets
  define the prevention goals".
- **Edit:** plan:828–830.

### HX-13. The sentence on Aumann's theorem
- **Severity / mark:** low · [edit]
- **Ids:** gt-strands-D5
- **Plan:** plan:865–868; task 5.5 (plan:1338–1340).
- **Sources:** With a common prior and identical information, equal posteriors are immediate;
  Aumann's theorem is the stronger statement that common knowledge of the posteriors suffices.
- **Resolution:** Reword: "with a common prior, equal information gives equal posteriors, and by
  Aumann (1976) even common knowledge of the posteriors does". In task 5.5 state the example as
  two priors, one partition, different posteriors; cite GT's agreement theorem as the real-scalar
  contrast.
- **Edit:** plan:865–868, 1338–1340.

### HX-14. Wording of the aspiration material
- **Severity / mark:** low · [edit]
- **Ids:** lit-dima-D8, lit-dima-D9, lit-dima-D10, lit-dima-D11
- **Plan and sources:** (i) plan:88, 331 "does not maximise anything": the rule maximises
  internally. (ii) plan:330 "aspiration set": the paper says a bounded convex polytope and its
  algorithms use vertices; the plan's one-sided set and {G ≤ G₀} are not polytopes. (iii)
  plan:936–937: the cost claim repeats the abstract; the body proves per-step bounds, and the
  number of search iterations is conjectured. (iv) plan:940–941: the paper says the aspiration
  "can be thought of as" an instruction, given once before the episode; instruction events are
  the plan's extension, and the paper says nothing about infeasible aspirations.
- **Resolution:** (i) "does not maximise an objective built from the metrics". (ii) Glossary: "a
  non-empty convex set (in the paper a convex polytope)"; add the feasible set of a state–action
  pair and state- and action-aspirations. (iii) Add "according to the paper's abstract; partly
  conjectured"; plan no Lean theorem on cost. (iv) Mark as the plan's extension; the guarantee
  then concerns the total from the instruction on, given feasibility there (lit-dima q4).
- **Edit:** plan:88, 330–332, 936–937, 940–941.

---

## 8. Decisions register and Lean representation choices (Section 6)

### DR-1. Lean's module system is a representation choice that the plan does not mention
- **Severity / mark:** high · [default]
- **Ids:** gt-tooling-D1, gt-design-D5, gt-design-M1, gt-tooling-M3, rt-process-M2
- **Plan:** L8 (plan:1047–1053); tasks 0.4 and 0.6; 8.6 (plan:1523–1524, 1553–1555); the row
  `Views/EFG` (plan:1124).
- **Sources:** A file with a `module` header cannot import an ordinary file; an ordinary file can
  import both (tested; HANDOVER). None of RT's 343 files is a module file; all of GT's are. GT and
  Mathlib `v4.36.0` set `requiresModuleSystem`, which only draws a Lake warning for ordinary
  importers, unless warnings are made failures; `allowNonModules` is read from the importing
  file's own library or package. Only files that import RT, directly or through other files, must
  be ordinary. `Core/Dist`, `Core/Linear` and `Core/Fin` depend on Mathlib only and could be module
  files, which an offer to Mathlib or GT would need; that is excluded if `Core/` imports RT, as
  the third constraint of 8.6 suggests.
- **Resolution (default):** Record a new choice (say L10, file format): all framework files are
  ordinary files for now, with `allowNonModules = true` on our libraries (set in the lakefile
  since the framework's commit `e5b1708`; WP-3); files that import RT stay ordinary; code offered upstream is converted at that time (GT converted 1,145 files
  without touching a proof body). Record in L8 that `Core/` does not import RT (RU-6). The user
  confirms the file format (gt-tooling q4).
- **Edit:** plan:1047–1053 and a new L-item; plan:1171–1175; plan:1553–1555.

### DR-2. How the responsibility library is reused
- **Severity / mark:** high · [user]
- **Ids:** rt-process-D1, rt-process-D6, lit-design-M3, gt-tooling-M5, rt-results-M5, rt-core-D14,
  rt-process-M1
- **Plan:** L8 (plan:1047–1053); 8.6 items 24 and 26 (plan:1523–1524, 1528–1530); Section 7.3
  (plan:1124–1125); question 3 (plan:1663–1666).
- **Sources:** L8 and 8.6 do not weigh how third parties obtain the library in the form on which
  the framework depends. The options and their constraints are set out in rt-process-D1 and in
  Section 5.2 of the draft note on the library; they are not repeated here. Technical facts that
  hold for every option: the Lake package is `responsibility` and the library `Responsibility`;
  the root file has 332 import lines (own count), and importing it pulls in 341 of the 342
  modules (about 125,000 lines; `rt-upgrade`, Section 2), while `RF` needs
  6 modules, `Axioms.Axioms` 10, the main measure 91 and the lifts 219; 339 of the 342 files
  import a `Responsibility.*` module, so a copy must keep the directory `Responsibility/` and its
  module names (as a second `lean_lib`), with `LICENSE`, a `NOTICE` naming the source commit or
  DOI, and a rule that the copy is never edited by hand; a second Lake package that holds
  `Views/EFG` and the Stage 4 material would keep the main library free of the dependency and of
  its warnings; commit `3b9918d` can serve as the fixed commit.
- **Resolution:** The user chooses the route. In every case: import single modules, never the
  root file; use the package name; keep the dependency in a library or package of its own.
- **Edit:** plan:1047–1053, 1124–1125, 1523–1530, 1663–1666.

### DR-3. The version question is answered: one version serves both libraries
- **Severity / mark:** medium · [edit]
- **Ids:** gt-tooling-D10, rt-process-D9, gt-tooling-M2
- **Plan:** plan:999–1001; L8 (plan:1050–1053); task 0.2 (plan:1156–1157: RT "is one version
  behind, so adapting it should be small"); task 0.4 (plan:1166–1169); 8.6 (plan:1545–1552);
  question 3 (plan:1663–1666).
- **Sources:** RT is pinned to a release candidate (`v4.35.0-rc3`); GT is on `v4.36.0`. The trial
  upgrade (`rt-upgrade`) built all 342 modules of RT and its root file with Lean and Mathlib
  `v4.36.0`. The 341 modules that the root file imports needed no change. The one module outside
  that closure, a stand-alone example file, has a defect that exists before the upgrade (it does
  not compile under the library's own toolchain either) and was repaired in the scratch copy
  only (36 lines; `questions.md`, E9); 21 heavy modules were built one at a time, with a peak resident
  memory of up to 13.4 GB, of which about 6.5 GB are the memory-mapped Mathlib files (so the
  pressure on memory is smaller than the figure suggests; gt-tooling, verification); there are
  about 430 uses of deprecated names that will have to be renamed before those names disappear.
  By Lake's rules (inferred, not tested) the framework can depend on RT at its present commit and
  compile it with the root's toolchain and Mathlib, so an adaptation inside RT's repository is
  not a precondition.
- **Resolution:** Record in L8: Lean and Mathlib `v4.36.0` for the framework, GT and RT; no change
  to RT is needed for the framework to build. Reword task 0.2, task 0.4 and the second constraint
  of 8.6. Whether and when RT's own pins and deprecated names are changed is the user's decision
  (gt-tooling q2). Test once that the dependency resolves as inferred.
- **Edit:** plan:999–1001, 1050–1053, 1156–1157, 1166–1169, 1545–1552, 1663–1666.

### DR-4. Decision 8: what "build on GameTheory" means, and what a bridge covers
- **Severity / mark:** medium · [default]
- **Ids:** gt-design-D4, gt-design-D3, gt-design-D13, gt-design-D14, gt-prob-D4, gt-prob-D5,
  gt-protocol-D10, gt-prob-M3, gt-prob-M5, gt-protocol-M4, gt-protocol-M5
- **Plan:** decision 8 (plan:995–1003); principle 5 (plan:1077–1080); glossary (plan:393–396); L1
  (plan:1033); the layout (plan:1115–1133) and the tasks of Stages 1 to 9, none of which names a
  bridge; Checkpoint 1 (plan:1214–1215).
- **Sources:** GT types that contain a `PMF` cannot be used in a generic-field core; its
  probability-free signatures and its generic-field mathematics could. A `PMF` has mass 1; GT has
  neither holding times nor rates and discounts only by a real factor on values. So a bridge
  covers probability laws (policies, `land`, the rate-0 `pre`, closed path laws) and rate-0
  expected values; a kernel with rows of mass at most 1 maps to a `PMF` kernel with one added
  absorbing state; count and occupation kernels have no image. GT has no chance player and no
  ambiguity: chance-owned events become states without active players, and a bridge is stated
  for a fixed resolution of ambiguity or with the ambiguity agent as an ordinary player. In GT
  structural laws are fields of the types and quantify over all states, so a bridge constructor
  takes a model together with its well-formedness proof, and our predicates must hold for all
  arguments, or the state type is restricted to reachable states. The target type and the
  encoding (policies folded into the step, or kept as choosers) are not fixed. GT has proved the
  statement that corresponds to task 4.4.
- **Resolution (default):** Decision 8 reads: GT is a Lake dependency used only by a separate
  bridge library (real scalars, rate 0, a start state, ambiguity resolved); `Core/` has no GT
  import. Add a row `Bridges/GameTheory` to Section 7.3. Add tasks: bridges for distributions at
  Stage 1 as non-core results (outside the generic-field criterion of Checkpoint 1); bridges for
  path laws and values at Stage 3 or 4; one trial bridge in Stage 2 before the interface freezes.
  Name `FOSG.Game` (with its certificates) as the target. The user confirms this reading of a
  decided decision.
- **Edit:** plan:393–396, 995–1003, 1077–1080, 1115–1133, 1214–1215; task lists of Stages 1 to 4.

### DR-5. Decision 5 and the glossary: ambiguity resolved per state, per pair or per history
- **Severity / mark:** medium · [default]
- **Ids:** lit-namdp-D4, lit-resp-D4, rt-results-D7, rt-core-D5
- **Plan:** plan:281–285 ("resolved separately at each state"); plan:504; decision 5
  (plan:982–984).
- **Sources:** The nested-model drafts need one set per state–action pair, with nature choosing
  after the agent's action; this is expressible (an ambiguity move may follow a decision as a
  sub-move of the same event), so it is a gap of wording. H&H's trees and RT resolve ambiguity
  per node, that is per history (RP:473–484; `Tree.lean:274–278`). If two histories reach one
  state, the tree has more resolutions than the model, and the difference changes responsibility
  values (an example in lit-resp); for a single minimum or maximum of one likelihood the two
  agree (a guess of the verifier).
- **Resolution (default):** Define rectangularity by where ambiguity moves sit; say in decision 5
  that an ambiguity move may follow a decision within one event. In the extensive-form view
  resolutions are per history, as in the mature library; state the unfolding's correctness for
  that notion, and note that the two notions agree for likelihood brackets under fixed strategies
  but not for responsibility. The user confirms (lit-resp q1).
- **Edit:** plan:281–285, 504, 982–984, 1306–1309.

### DR-6. Decision 7: exact examples for steerability
- **Severity / mark:** medium · [edit]
- **Ids:** lit-steer-D8
- **Plan:** plan:188–190; decision 7 (plan:992–994); plan:597.
- **Sources:** For steerability q^e is a field operation iff 1/ζ′ is a natural number, and the
  fleet sum iff ξ′ζ′ is one; the log-free quantities are 1 + D_r = 2^(−S_r/ζ′) and
  Σ_r (1 + D_r)^(ξ′ζ′). The value −∞ and the hypothesis q > 0 need a convention. The kernel has
  row sums above 1 (a caution only: the plan asks for a non-negative K). The limits ζ′ → 0 and
  ζ′ = ∞ need no powers (ST-1).
- **Resolution:** Add to decision 7: exact steerability examples use ζ′ = 1/m and ξ′ = j·m, or
  the limit cases; positivity of q is a hypothesis, not a division by zero.
- **Edit:** plan:992–994.

### DR-7. Decision 1 against the trajectory note's example: one model per human, or a joint model
- **Severity / mark:** medium · [user]
- **Ids:** lit-traj-D8
- **Plan:** decision 1 (plan:970–971: other agents' events count as waypoints for every human,
  "as in the trajectory-power note"); Section 5.1 (one state space for all players).
- **Sources:** The note's general text treats X as the state space of the world, seen from one
  human, with one linear system per human and Ψ common to all. Its example leaves the other
  agents' own events out of a human's model and has a state space per human. In a joint
  model with decision 1 those events are waypoints, and the counts differ from the example's (an
  inference). On a joint state space on which Ψ is diffuse, an event that leaves some components
  unchanged lands on a Ψ-null set, so the note's Assumption A fails (an inference).
- **Resolution:** The user decides (lit-traj q3): one model per human, as in the example, or a
  joint model; in the second case the plan says on which components Ψ and p₀ are defined.
- **Edit:** plan:970–971; plan:677–696.

### DR-8. L2: universe, enumerations, decidability
- **Severity / mark:** medium · [default]
- **Ids:** rt-core-D6, rt-core-D7, rt-results-D2, rt-results-D12, gt-prob-D7, gt-design-D7,
  lit-resp-M4
- **Plan:** L2 (plan:1034–1036); Appendix A (plan:1766–1775: carriers in `Type*`, `[finX : Fintype
  X]` only); task 1.8.
- **Sources:** RT lives in `Type` (`GTree (S : Sig) (O : Type) (K : Type)`); K must be in `Type`
  for the view; finite carriers in a higher universe can be re-encoded, noncomputably unless
  enumerations are given. A signature needs decidable equality and a list of all labels, every
  branching an index shape; the measures need decidable equality on agents and a decidable
  outcome set. From `Fintype` or `Finset` data alone the bijections to `Fin n` are noncomputable
  in Mathlib, so unfolded examples could not be evaluated by the kernel (an inference; not
  tested). The sketch has no finiteness for `M`, `E`, `B i`, `A i` and no decidable equality on
  `X`; carrier fields in `Type*` make universes non-inferable. On stored instances the two
  precedents agree for a layer that computes: RT's signature and GT's executable data both carry
  them as fields.
- **Resolution (default; brief F1, F11, C16, C17):** The finite layer is in `Type`, with explicit
  enumerations (lists, `FinEnum` or linear orders) for labels, actions, states and supports, at
  least in the view; named universe variables if polymorphism is kept anywhere; one decision on
  where `Fintype` and `DecidableEq` live (default: fields). Task 0.5 fixes the form.
- **Edit:** plan:1034–1036, 1766–1775.

### DR-9. L3: the sketch has dependent action types
- **Severity / mark:** medium · [default]
- **Ids:** gt-protocol-D6
- **Plan:** L3 (plan:1037–1038: "not dependent action types"); pitfall (plan:1217); Appendix A
  (plan:1774–1778: `A : M → Type*`, `avail` and `land` typed with `A (owner e)`). Rule and sketch
  disagree (also lit-design-D14).
- **Sources:** GT indexes actions and availability by the mover and keeps "who moves" as a
  separate predicate. Casts appear where a statement fixes a mover first and then meets its
  events (the compilation into GT's `available`, menus per agent, labels of the unfolding);
  closing a model and replacing one agent's policy need none. The verifier rates this nearer low
  unless a GT bridge is wanted early.
- **Resolution (default):** Choose in L3 between (a) one action type for all movers, (b) `avail`
  and `land` indexed by the mover with the law "empty unless i = owner e", (c) the sketch as it
  is, with casts. Default (a) or (b), which keep bridges free of casts; task 0.5 decides.
- **Edit:** plan:1037–1038, 1774–1778.

### DR-10. L1: Mathlib's simplex type; module-valued expectation
- **Severity / mark:** medium · [edit]
- **Ids:** gt-prob-D3, gt-prob-D8, gt-prob-M1
- **Plan:** L1 (plan:1030–1033: "expectation as a K-linear functional"); L5 (plan:1041–1042);
  plan:151–156; rule 13a (plan:1480–1481: offer "finite distributions over ordered fields" to
  Mathlib).
- **Sources:** The pinned Mathlib has `Convexity.StdSimplex R X`, finitely supported distributions
  over an ordered semiring with point mass, map, join, conditioning and expectation; it bundles
  the laws and is noncomputable. The function-valued `stdSimplex`, which has the shape of L1 on a
  finite type, is deprecated since 29 August 2026. L1 suggests a scalar-valued expectation, L5
  module-valued values.
- **Resolution:** Record in L1: an own raw-weight type with the laws as predicates, as a
  deliberate deviation from Mathlib (computability; L7), with bridges into `StdSimplex K α` and,
  for real scalars, into `PMF`; expectation is module-valued from the start; nothing is built on
  the deprecated lemmas. In rule 13a write "offer lemmas for `Convexity.StdSimplex`".
- **Edit:** plan:1030–1033, 1480–1481.

### DR-11. L5: which scalars the linear core needs
- **Severity / mark:** medium · [default]
- **Ids:** lit-design-D7
- **Plan:** plan:579; L5 (plan:1041–1042); plan:1118.
- **Sources:** The design document says "ordered semirings" once and "generic ordered field"
  three times for the same module; the plan follows the latter. The solution Σ K^n c, its
  uniqueness and the elimination formulas need no subtraction; semiring scalars would cover
  ℝ≥0∞.
- **Resolution (default; brief F1, C12):** Keep the generic ordered field as the standing
  setting; state the linear core for a commutative semiring with values in a module over it where
  that is free, with order assumptions only for monotonicity; record this under L5.
- **Edit:** plan:1041–1042.

### DR-12. Decision 3: "which responsibility measures change when others may randomise"
- **Severity / mark:** low · [user]
- **Ids:** rt-results-D10, rt-results-M1
- **Plan:** decision 3 (plan:975–977: "Still to check"); task 4.8 (plan:1322–1323).
- **Sources:** RT has pure profiles only. It has axioms that compare a tree with the tree in
  which an outsider's decision is a chance node with positive probabilities: `clbodm` satisfies
  them; every other measure examined fails one of them over every ordered field (for example 1/2
  rises to 3/4). So a group's backward responsibility can rise when another agent's move becomes
  a lottery. A definition of the measures with mixed scenarios is open and needs a limit form.
- **Resolution:** Record these results in decision 3 as the present answer. The user decides
  whether they suffice, or whether a version of the measures with mixed scenarios is wanted (then
  task 4.8 is new work with suprema instead of maxima; rt-results q5).
- **Edit:** plan:975–977, 1322–1323.

### DR-13. L9: further options
- **Severity / mark:** low · [edit]
- **Ids:** gt-strands-D6, gt-protocol-M3
- **Plan:** L9 (plan:1054–1057) names two options.
- **Sources:** GT uses four conventions in different modules and a fifth, convention-free form: a
  predicate "is a posterior" in product form, which needs no division and holds vacuously at
  probability zero (it characterises a belief and is unique only at positive mass). It also has a
  conditional probability system, and existence results that use "a belief at every site, Bayes'
  rule at positive mass". Where RT's main measure is reused, its own convention binds (CO-8).
- **Resolution:** Add to the options for Stage 2: (c) the product-form predicate, with the filter
  theorem stated as "the filter satisfies the product identity"; (d) a conditional probability
  system.
- **Edit:** plan:1054–1057.

### DR-14. L1 to L7: a test that could refute each choice
- **Severity / mark:** low · [edit]
- **Ids:** gt-design-D8
- **Plan:** plan:1026–1028; task 0.5 (plan:1170).
- **Sources:** GT's first probability representation was reversed two months later, after it had
  spread to 335 of 500 files; its rule since: every foundational choice needs a test that could
  refute it.
- **Resolution:** Give each of L1 to L7 such a condition and name the slice that tests it (Stage 1
  examples, Stage 2 trials); for L1 compare two carriers on one slice before Stage 1 builds on it.
- **Edit:** plan:1026–1028, 1170.

---

## 9. Workplan (Section 7: overview, module layout, Stages 0 to 9)

Edits to tasks that follow from entries of other groups are listed there under "Edit". This group
holds the entries whose main place is a task or the layout.

### WP-1. Task 4.4: invariance "of every metric" under reordering hidden sub-moves
- **Severity / mark:** high · [edit]
- **Ids:** lit-resp-D1, rt-results-D1, rt-core-M4, lit-resp-M1, gt-strands-D8, gt-strands-M4,
  gt-protocol-D10
- **Plan:** task 4.4 (plan:1314–1315); overview row 4 (plan:1098); Checkpoint 4 (plan:1325); task
  3.1 (plan:1276–1277).
- **Sources:** The claim is false for responsibility. In rock throwing (j moves, then i without
  seeing j) `clbodm` gives i the value 0 and j the value 1 (Lean: `Examples/Fig1.lean:144–145`);
  that the value depends only on which hidden move is listed first is an inference from the
  mirror tree and the library's invariance of `clbodm` under tree isomorphism, not a Lean theorem
  (rt-results-D1, verdict). By hand computation `lbods`
  (H&H's variant 1) depends on the order too; variant 2 gives 0 to each thrower in both orders;
  `eodpsuw` and `eodpsuw_t` give both throwers 1, and their invariance in general is open. For the
  pair {i, j}, under the owner's information model, variants 2, 3 and 4 give different backward
  values in the two orders (recomputed by a verifier; not in a source); under group recall none
  differs; H&H's sentence on this (RP:1331) holds for single agents only. An ambiguity node behind
  one action of a complete-information decision may be moved before it without changing variants
  2–4 or the main measure. RT has no axiom or theorem on exchanging two hidden moves. For the
  metrics where invariance holds it must still be proved: GT needed 2,278 lines for the
  corresponding theorems, which hold only after the serialisation steps are erased and the policy
  profile is transported between the orders; GT's probability-free "intrinsic" form is the
  nearest existing statement.
- **Resolution:** Restrict task 4.4 to the waypoint chain and to the linear metrics; state it,
  and task 3.1, with an explicit correspondence of profiles at the level of the waypoint chain
  (one composed kernel per event), with a time box; add the bridge to GT's theorem as a
  cross-check. For responsibility, reordering is a property per measure, group and information
  model, to be stated as an axiom in RT's own repository; the order of sub-moves is data of a
  responsibility model. Remove the blanket claim from the overview and from Checkpoint 4.
- **Edit:** plan:1098, 1276–1277, 1314–1315, 1325.

### WP-2. Task 3.7: which results of the paper can be made exact
- **Severity / mark:** medium · [default]
- **Ids:** lit-empo-D10, lit-empo-M3, lit-dyncon-D3, lit-dyncon-M4
- **Plan:** task 3.7 (plan:1287–1290: "exact versions of the paradigmatic examples"); plan:102;
  R11; decision 7.
- **Sources:** Props 8 and 10 are cyclic with infinite sums; Props 9 and 10 use β_r = ∞, Prop. 8
  uses γ_r = 0; the proof of Prop. 10 uses y^α where eqs (3) and (7) give −2^(−ξηy). Props 7 and 8
  are not finite as stated (the robot chooses any integer k ≥ 1), and Prop. 7 uses e^(β_h), which
  is irrational for rational β_h ≠ 0; with the parameter b = e^(β_h) and a bound on k,
  Σ_g C^ζ = k (γ_h b/(b + k − 1))^ζ is exact. The proof of Prop. 9 equates the L-maximising pure
  policy with "what r would do after not committing"; in Tree 1 of the dynamic-consistency note
  the state-wise rule with β_r = ∞ plays (A, A′) while (A, B′) has the lower root cost (47/36
  against 1237/950), Tree 1 meets the proposition's hypothesis on the human, and the proof's step
  for other commitments has the same gap. This is a verifier's reading of a mature source and has
  to be checked by the user.
- **Resolution (default):** Start task 3.7 with Cor. 1 and Prop. 7 (with a bound on k and the
  parameter b). Treat Props 8 and 10 as truncations with continuation values or closed forms,
  after the user has clarified Prop. 10. Do not schedule Prop. 9 before the user has fixed its
  reading (lit-dyncon q3). Never state "the power-law policy maximises L". Add Tree 1 as a fourth
  design counterexample over ℚ. Mention parameters such as b in decision 7.
- **Edit:** plan:992–994, 1251–1254, 1287–1290.

### WP-3. Task 0.6: the tooling cannot yet check the definition of done
- **Severity / mark:** medium · [edit]
- **Ids:** gt-tooling-D4, gt-tooling-D5, gt-tooling-D6, gt-tooling-M1
- **Plan:** task 0.6 (plan:1171–1175); Checkpoint 1 (plan:1214); 9.1 (plan:1568: "relies on no
  added axioms"); rule 12 (plan:1468–1470); plan:384–386, 1133.
- **Sources:** `scripts/audit.sh` is a textual search over `SafeAgents/`: it cannot see axioms
  that enter through imported code, and it reports the word "sorry" in a comment. Nothing stops a
  file under `SafeAgents/` from importing `Trial.*`, and a file there that the root file does not
  import is never built (RT has one such file, which does not compile); `wip/` has no Lake target.
  When the report was written our lakefile left `autoImplicit` at Lean's default (on), so that an
  undeclared one-letter name such as `K` in a binder was bound silently. State now (own check of
  `lakefile.toml` and `scripts/check.sh` at the framework's commit `e5b1708`): `autoImplicit =
  false` is set, under the package's `[leanOptions]` and not under the library, and
  `allowNonModules = true` is set on both libraries. `lake build --wfail` cannot be used with a
  dependency that has warnings; `warningAsError` and `allowNonModules` act per library.
- **Resolution:** Add to task 0.6: a semantic axiom audit (a non-default Lake library whose one
  file imports `SafeAgents` and collects the axioms of every constant of the library, allowing
  only `propext`, `Classical.choice`, `Quot.sound`), with the textual check kept as a fast
  pre-check; two source checks (no import of `Trial.` or `wip.` under `SafeAgents/`; every file
  under `SafeAgents/` is reachable from the root file); `autoImplicit = false` on the library
  `SafeAgents`, not on the package (it is set on the package now; move it, or record why the
  package level is kept: the verifier's reason is that a package-level setting would also apply
  to responsibility files if they were ever moved into the package); `warningAsError`, if the
  user wants it, on that library only; a decision whether `wip/` is needed besides `Trial/`.
- **Edit:** plan:1171–1175, 1468–1470, 1568.

### WP-4. Layout: `Agents/` depends on `Core/Meas`, but Stage 5 is finite
- **Severity / mark:** medium · [edit]
- **Ids:** lit-design-D9
- **Plan:** plan:1129; against plan:1099 ("Filter theorem over the generic field"), 1105–1108,
  1084–1085.
- **Resolution:** Split `Agents/` into a finite part (imports `Core/Fin` only) and a measurable
  part.
- **Edit:** plan:1129.

### WP-5. Stage 4: which responsibility measures the framework applies first
- **Severity / mark:** medium · [user]
- **Ids:** rt-core-M2
- **Plan:** tasks 2.3 and 4.2 (plan:1232–1234, 1310–1312); question 7 (plan:1672). The plan names
  no measure.
- **Sources:** H&H's variants 0–4 are in RT's core (`RF.lean`, 6 modules). RT's working main
  measure lies behind 90 other modules, is fixed to the owner's information model and needs path
  probabilities from the root (CO-8); its final choice is postponed in RT. The verdicts on moving
  ambiguity, on zero-probability branches, on forced moves, on merging members, on reordering and
  on randomising outsiders differ between the measures.
- **Resolution:** The user chooses (lit-resp q3; rt-results q1); reword question 7 accordingly.
- **Edit:** plan:1232–1234, 1310–1312, 1672.

### WP-6. Tasks 6.4 and 6.5: missing hypotheses
- **Severity / mark:** medium · [edit]
- **Ids:** lit-namdp-D8
- **Plan:** tasks 6.4 and 6.5 (plan:1357–1359); overview (plan:1100).
- **Sources:** "Sound" and "monotone under refinement" need Consistency (in the analyst's
  hierarchy a proof obligation derived from the finer model), non-emptiness and, for stored
  summaries, accumulation. The recommended action does not improve monotonically (the drafts'
  example `ex:drop`). The drafts treat one agent's maximin value, not responsibility.
- **Resolution:** State 6.4 and 6.5 with these hypotheses; add `ex:drop` as a design
  counterexample over ℚ. What is bracketed is fixed by CO-3 and ST-5.
- **Edit:** plan:1100, 1357–1359.

### WP-7. Task 3.8: a caution on the axiomatic characterisations
- **Severity / mark:** low · [edit]
- **Ids:** lit-empo-D11
- **Plan:** plan:1291–1294.
- **Sources:** The characterisations have the form "axioms imply the functional form"; the
  converse is not claimed, and (I7) fails for eqs (1)–(2) with γ_h < 1 under a synchronous
  product (a counterexample of the reporter, recomputed by the verifier). The plan claims only
  the characterisations, so this is a caution, not a deviation.
- **Resolution:** Add: plan no theorem "the metrics satisfy their axioms" without checking each
  axiom; state results of the (I7) kind with their exact hypotheses.
- **Edit:** plan:1291–1294.

### WP-8. Task 0.3: the inventory list; two dropped pointers
- **Severity / mark:** low · [edit]
- **Ids:** rt-results-D11, rt-results-M4, lit-design-D23
- **Plan:** plan:1160–1162 (a list "for example"); tasks 0.2 and 0.3.
- **Sources:** The list omits `RF.lean`, `Examples/` (two example files are not optional: the
  example axioms are stated on them and 324 modules depend on those) and one further top-level
  folder (member contributions, aggregation functions on lists, composite measures; see
  rt-results-D11). The design document's pointers to RT's index shapes (`Ix`) and to GT's protocol
  semantics are missing from tasks 0.3 and 0.2. No theorem is missing for observation likelihoods:
  the plan makes them a definition.
- **Resolution:** Add the three items to the inventory; restore the two pointers.
- **Edit:** plan:1145–1147, 1160–1162.

### WP-9. Task 0.7: documents that are not listed
- **Severity / mark:** low · [edit]
- **Ids:** rt-process-D14, rt-process-M5
- **Plan:** plan:1176–1178 lists `README.md`, `DECISIONS.md`, `NAMES.md`.
- **Sources:** No `LICENSE` or `NOTICE` is listed (own check: `LICENSE` now exists in the
  repository; `NOTICE` and `CLAUDE.md` do not). The previous project's lessons say they are to be
  copied into the next project's `CLAUDE.md`; without one, Section 8 is not loaded by a new
  session.
- **Resolution:** List `LICENSE` (Apache 2.0), `NOTICE` (when third-party code is copied) and a
  short `CLAUDE.md` that points to Section 8 and to `HANDOVER.md`.
- **Edit:** plan:1176–1178.

### WP-10. Task 1.8 and Checkpoint 1: how exact examples over ℚ are checked
- **Severity / mark:** low · [edit]
- **Ids:** gt-prob-M4
- **Plan:** plan:1212–1215; rule 11 (plan:1465–1467).
- **Sources:** GT records that kernel `decide` cannot evaluate rational arithmetic and checks its
  examples by `#guard` and `norm_num`. RT uses `decide +kernel`, and its example modules compile
  under `v4.36.0` (trial upgrade). Neither statement was tested by the reports.
- **Resolution:** Name the route in task 1.8 (`decide +kernel`, as in the mature library) and
  confirm it with one small test file.
- **Edit:** plan:1212–1215.

### WP-11. Pitfalls of the design document that the plan dropped
- **Severity / mark:** low · [edit]
- **Ids:** lit-design-D16
- **Sources:** DD:64, 66, 67, 70, 101, 111: the closed form for the idle human, continuous control,
  uniformisation, ties, wrong beliefs overstating counts, dilation of credal updates. None occurs
  in the plan.
- **Resolution:** Add a short list of pitfalls to Section 5 or to the stages concerned (2.12, 5,
  6, 7.3).
- **Edit:** the "Pitfalls" paragraphs of Section 7.4.

---

## 10. Working rules (Section 8) and definition of done (9.1)

### RU-1. What the public repository says about the responsibility library
- **Severity / mark:** medium · [user]
- **Ids:** rt-process-D7, rt-process-M3, lit-design-D25, rt-results-D13
- **Plan:** plan:140–141, 1537–1544, 1721; Sections 8.5 and 8.6 have no rule on this.
- **Sources:** rt-process-D7 and missed point 3 of its verification name statements, in the
  framework's `HANDOVER.md` and in `plan.md`, that should not stand in a public repository. The
  details are left to the report on purpose. Separately: an archived export of the library under
  Apache 2.0, with a DOI, is recorded in the library's notes; whether it is published was not
  established (rt-results-D13).
- **Resolution:** The user decides what is removed or reworded, and whether the history must be
  cleaned. Add a rule to 8.6: the public repository refers only to public artefacts of the
  library. Once the archived version is confirmed as published, cite it in Section 11.
- **Edit:** plan:140–141, 1537–1544, 1721; a new rule in Section 8.6.

### RU-2. Rule 9: what a single-file check does and does not check
- **Severity / mark:** medium · [default]
- **Ids:** gt-tooling-D2, gt-design-D12
- **Plan:** rule 9 (plan:1458–1461: `lake env lean <file>` "compiles nothing downstream"); task
  0.6 (plan:1171–1172); Checkpoint 0.
- **Sources (read from the sources of Lake and Lean; not run):** `lake env lean` only sets
  environment variables. It does not apply the options of the lakefile (ours:
  `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`; Lean's defaults differ), so it checks
  under other options than `lake build`; and it reads the compiled files of the imports as they
  are, which are stale after an upstream edit. `lake lean <file>` uses the library's options and
  builds stale imports first, with Lake's parallelism (set `LEAN_NUM_THREADS`; rule 11). The
  previous project used `lake env lean` throughout. Files must not be edited during a build.
  State now (own check at the framework's commit `e5b1708`): `scripts/check.sh` passes the four
  options of the lakefile to `lake env lean`, and the commit message records as measured that
  `lake env lean` does not read the lakefile's options. The caveat on stale imports stands.
- **Resolution (default):** Keep the script with the options passed (done), or switch it to
  `lake lean`; test `lake lean` once in the container before fixing the wording. Add to rule 9
  the two caveats (stale imports; no edits during a build) and the rule that the script's option
  list is kept in step with the lakefile.
- **Edit:** plan:1458–1461, 1171–1172.

### RU-3. Rule 13a: the upgrade cadence with two dependencies
- **Severity / mark:** medium · [default]
- **Ids:** gt-tooling-D3, rt-process-D3
- **Plan:** rule 13a (plan:1474–1481: update the framework "and `responsibility_theory`, in its
  own repository" every month "to Mathlib's matching tag"); decision 8; L8; pitfall (plan:1184).
- **Sources:** With GT as a Lake dependency the date is not ours alone: Lake uses one Mathlib
  (the root's requirement wins), GT is then compiled against it with warnings as errors, and each
  of its three recorded upgrades needed source edits; an upgrade before GT's tag exists would
  break the build of the dependency. Section 8.6 already has a fallback for a lagging GT. For RT
  each update needs its regeneration cycle (generated data, line citations where source lines
  move, the version text); RT has no upgrade procedure.
- **Resolution (default):** The monthly cadence binds the framework's main library, which follows
  Mathlib's tags; the bridge library upgrades when GT's release tag exists (pin by tag, record
  the resolved commit); RT is upgraded on a separate branch, and its paper branch moves only at a
  milestone chosen by the user. Write an upgrade procedure. The user confirms (rt-process q4).
- **Edit:** plan:1474–1481.

### RU-4. Rules 7 and 19, and 9.1: what "checked mechanically" must mean
- **Severity / mark:** medium · [edit]
- **Ids:** rt-process-D5, rt-process-D10
- **Plan:** rule 7 (plan:1447–1448: "cited by its name, file and line, and checked mechanically");
  rule 19 (plan:1500–1501); 9.1 (plan:1576).
- **Sources:** In the previous project the line check passes if the key occurs anywhere on the
  cited line and always exits with 0; the name check ignores namespaces and several kinds of
  declaration; bare names in the appendix (about 1,080 uses) are checked by neither tool; the
  scope of claims is checked by hand only. Its convention: names everywhere, file and line once
  per document, at the first occurrence.
- **Resolution:** The framework's checker works on the declaration dump: full names, the exact
  declaration line, bare names, a non-zero exit code. State now (own reading of the source, not
  run): `scripts/check_cites.py` of the framework repository (commit `f0f875a`) is written to
  these four points; it remains to name it in rules 7 and 19. Add a claims audit to the
  checkpoint criteria. State the citation convention in rule 7.
- **Edit:** plan:1447–1448, 1500–1501, 1576.

### RU-5. Rules of the previous project that Section 8 lacks
- **Severity / mark:** medium · [edit]
- **Ids:** rt-process-D8
- **Sources:** Not in Section 8: never write compiled files with `lean -o`; a full local build
  before every commit that changes imports (there is no continuous integration); one integrating
  agent at a time for the root import file and shared documents; commits of one's own files only;
  a rename as one scripted batch; no hand edits of generated files; a check of how aliases are
  displayed; a claims audit. The draft note on the library (its Section 9, items H1 to H27) lists
  them with their sources.
- **Resolution:** Add them to 8.2, 8.3, 8.4 and 8.6; put the longer lessons into `notes/`.
- **Edit:** plan:1456–1505, 1517–1533.

### RU-6. 8.6, third constraint: what of the generic-field set-up can be reused
- **Severity / mark:** medium · [default]
- **Ids:** rt-core-D8, rt-results-D5
- **Plan:** plan:1553–1555 (reuse "its generic-field set-up and transfer lemmas"); plan:378–379;
  principle 5 (plan:1077–1080); task 1.7.
- **Sources:** The set-up is only the bundle of typeclasses. The cast lemmas concern `GTree` and
  the responsibility functions and sit in `Results/` files whose import closures have 79 to 121
  modules (31,000 to 61,000 lines). RT has no type of distributions and no module-valued values.
  Four list lemmas are general.
- **Resolution (default):** Reuse the scheme (a ring homomorphism between ordered fields that is
  strictly monotone; the cast from ℚ) and prove the framework's own transfer lemmas in `Core/`;
  import RT's cast files only in the responsibility part; `Core/` does not import RT (which also
  keeps module files possible, DR-1). Whether a few general lemmas are moved into core files of
  RT, in its own repository, is for the user (rt-results q2).
- **Edit:** plan:1553–1555.

### RU-7. 8.6, first constraint: what is protected in the library, and its own rules
- **Severity / mark:** medium · [edit]
- **Ids:** rt-process-D2, rt-process-D4, rt-process-D11, rt-process-D13
- **Plan:** plan:1537–1544.
- **Sources:** The constraint refers to a term and a rule "see its `HANDOVER.md`" that this file
  does not contain; what the file does protect is listed in rt-process (findings 1.4 and 1.7).
  The number and form of the documents that cite the library are described inaccurately
  (rt-process-D13). The library's own rules are partly out of date: its `CLAUDE.md` points to an
  old state section, the branch name is hard-coded in two tools, and the notes do not say which
  branch is current. "Its rename procedure" is not one document: it is spread over the lessons
  file, the handover file, three rename maps and two tools.
- **Resolution:** Rewrite the constraint from those findings. Add: before any change in the
  library the user confirms branch and commit identity, and its notes are brought up to date
  first, in its own repository. Cite the documents of the rename procedure.
- **Edit:** plan:1537–1544.

### RU-8. Rule 18: committing the generated browser page
- **Severity / mark:** low · [default]
- **Ids:** rt-process-D12
- **Plan:** plan:1497–1499 ("Commit the generated page").
- **Sources:** In the previous project the committed browser is about 14 MB of single-line JSON,
  rewritten at every regeneration.
- **Resolution (default):** Commit the browser data at checkpoints only, or publish it outside
  the main history.
- **Edit:** plan:1497–1499.

---

## 11. References and wording (Sections 9.6 and 11)

### RW-1. The reference to GameTheory
- **Severity / mark:** low · [edit]
- **Ids:** gt-design-D11, gt-prob-D9, gt-tooling-D9
- **Plan:** plan:1704–1705 ("elazarg (n.d.) *GameTheory: a formalization of finite game theory in
  Lean 4 / Mathlib*"); plan:147.
- **Sources:** The citation file gives the title "GameTheory: formalized game theory in Lean 4",
  the author Gershuni, Elazar, and version 4.36.0, without a release date; the README asks for
  the tag or commit used and describes the library as "finite and discrete game theory" (the
  plan's "finite" is incomplete, not wrong).
- **Resolution:** Cite as in the citation file, with the pinned tag or commit; write "finite and
  discrete game theory" in 3.2.
- **Edit:** plan:147, 1704–1705.

### RW-2. Steerability: a second reference, and names
- **Severity / mark:** low · [edit]
- **Ids:** lit-steer-D13
- **Plan:** plan:1714–1715; glossary (plan:310–312, 340–342).
- **Sources:** The short paper has its own title ("Steerability of AI systems by a human overseer:
  mirroring the axioms of human power") and no reference entry. Its "trajectory goal" is the
  note's "trajectory prevention goal" and clashes with the plan's "trajectory goal"; "targeted
  steerability" has different symbols in the two texts; "cell" means two things in the plan.
- **Resolution:** Add a reference for the short paper; follow the note's names; record them in
  `NAMES.md`.
- **Edit:** Section 11 (after plan:1715); `NAMES.md`.

### RW-3. The dynamic-consistency note: its own description of its maturity
- **Severity / mark:** low · [edit]
- **Ids:** lit-dyncon-D13
- **Plan:** plan:138–139, 972–974, 1716–1718: the note is cited in support of a decided decision.
- **Sources:** The note describes itself as a sketch in which nothing is proved (DC:5, 9–18).
- **Resolution:** Say so in the reference entry; in decision 2 cite the paper for linearity (S3-7).
- **Edit:** plan:1716–1718.

### RW-4. Requirements and terms that changed against the design document
- **Severity / mark:** low · [edit]
- **Ids:** lit-design-D25
- **Plan:** plan:393–396 ("bridge", where the design document says "view"); plan:1621 ("From the
  design document, in plain words"); R3 to R7, R10.
- **Sources:** R1 to R12 are restated almost word for word, with small changes to R3, R4, R5, R6,
  R7 and R10; the sentence on the origin of the requirements was dropped.
- **Resolution:** Say in 9.6 that the requirements are restated with the changes listed in
  lit-design; no consequence for Lean. (The item of this row on what the public repository says
  about the library is RU-1.)
- **Edit:** plan:1621.

---

## 12. Rows and missed points that need no edit of `plan.md`

- **lit-design-D17** (confirmed): the design document's version pin and its way of reusing the
  responsibility code differ from the plan; the plan is newer and matches the lakefile.
- **lit-namdp-D14** (partly): concerns the drafts' scripts and bibliography. The scripts use the
  paper's five equations (with γ = 1 and ρ = 1); the plan's mention of (G2) is S3-4. Rule for the
  work: take no EMPO definition from the drafts or their scripts. The drafts' bibliography entry
  for the EMPO paper mixes two versions; this is for the user, not for the plan.
- **lit-namdp-M5**: the drafts' scripts deviate from the paper in three inputs (a goal family that
  violates (G1); uniformly acting other humans; γ = 1 and a floating-point η). They can serve as
  numerical cross-checks for Stage 3 only after alignment. For the notes.
- **lit-dyncon-M5**: one quantity of the note's tables is defined only in its script. Needed for
  exact reproduction of examples. For the notes.
- **gt-strands-M2**: GT has a terminating, partially observed constructor that stores sampled
  signals in the state; it is the nearest existing pattern for decision 12 and task 5.3. For
  `notes/gametheory.md`.
- **gt-strands-M3**: GT has information reductions with a coverage certificate and a
  counterexample; they parallel "exactness depends on the metric" (plan:604–606, 610–617). For
  `notes/gametheory.md`.
- **rt-process-M4**: not about `plan.md`; see the report.

## 13. Rows refuted, and claims inside rows that the verifications corrected

No row of the sixteen tables was refuted as a whole (verdicts: confirmed or "partly"). The
following parts of rows were refuted or corrected; the entries above use the corrected form.

- lit-empo-D1 (resolution): "the corresponding cylinder sets" do not suffice (GO-1).
- lit-empo-D10 (resolution): Prop. 7 is not finite as stated (WP-2).
- lit-empo-D11: a caution for task 3.8, not a deviation of the plan (WP-7).
- lit-traj-D1 (resolution): the product form is not the general count kernel (GO-2).
- lit-traj-D2 (resolution): "I − K invertible" is not a certificate (CO-2).
- lit-traj-D6 (resolution): Remark 19 is cyclic and cannot serve as the exact counterexample
  (CO-11).
- lit-design-D7: the design document is inconsistent on the scalars; the plan dropped no decision
  (DR-11).
- lit-design-D13: the plan keeps the general truncation bound in words (CO-12).
- lit-design-D19: Brownian motion is in the pinned Mathlib (S3-12).
- lit-design-D22: plan:907 has the subscript "𝒱_micro", not "micro-model" (GL-1).
- lit-design-D23: no theorem on observation likelihoods is missing (WP-8).
- lit-design-D24: the row holds, but its list of clashes is incomplete; lit-design-M5 completes
  it (GL-3).
- lit-design-D25: for the item of the row on what the public repository says about the library,
  "no action for Lean" is wrong; that item is treated in RU-1 and DR-2 (RW-4).
- lit-steer-D1: "exact only if" should read "if" (ST-1).
- lit-steer-D3: the cited sentence of the note concerns a robot's own power, not steering; a fleet
  aggregate over trajectory goals lacks only an explicit formula (ST-8).
- lit-steer-D5 (resolution): recording the robot's last action does not make eqs (9)–(13) exact
  (ST-2).
- lit-steer-D7: "never a pooled capability" does not contradict the note for prevention (ST-8).
- lit-dyncon-D4: the plan is not silent; it fixes capabilities per hypothesis (ST-13).
- lit-dyncon-D7: not a disagreement between the note and the plan (GO-3).
- lit-dyncon-D12: the premise is not a statement of the plan; the note's binding changes the
  actual policy (EM-7).
- lit-dima-D5: the paper relies on Carathéodory's theorem without naming it (HX-6).
- lit-namdp-D4: a gap of wording; severity low (DR-5).
- lit-namdp-D10 (resolution): do not fix the orientation per metric (GL-4).
- lit-namdp-D11: the drafts' σ0 is never called a prior (GL-3).
- lit-namdp-D14: the scripts and the plan do not differ in the five equations, and (G2) does not
  separate them; the scripts differ from the paper in their inputs (Section 12).
- lit-resp-D1: H&H name variants 1 and 2; variant 2 does not depend on the order for single
  agents in rock throwing; the clause on variants 3 and 4 is too broad (WP-1).
- lit-resp-D6: holds for variants 0 and 1 only (ST-15).
- lit-resp-D10: under one reading the plan's phrase agrees with H&H (ST-7).
- lit-resp-D14 (resolution): deleting the clause is not safe (ST-16).
- rt-core-D6: only K must be in `Type` (DR-8).
- rt-core-D10: individual perfect recall is the case of a one-member group (ST-3).
- rt-results-D1: "open for the other measures" is too broad; proved values exist (WP-1).
- rt-results-D8: the plan states no brackets on degrees; a warning against one reading (ST-5).
- rt-results-D10: "cannot be answered by reuse" is not confirmed (DR-12).
- rt-process-D3: one statement of the row about the paper is not in the sources; it is not used
  (RU-3).
- rt-process-D6: 339 of the 342 files, not all, import a module of the library (DR-2).
- gt-design-D4: "direct use of GT's types is impossible in `Core/`" is too strong (DR-4).
- gt-design-D5: ordinary files throughout are one option, not a consequence; Mathlib sets the
  requirement too (DR-1).
- gt-design-D7: GT's precedent on stored instances is split (DR-8).
- gt-prob-D1: a consequence of the proposal, not a present discrepancy (S3-1).
- gt-prob-D4: kernels with rows of mass at most 1 do have a `PMF` image (DR-4).
- gt-protocol-D3 (resolution): the decision-site form of recall does not give the mixed →
  behavioural direction (ST-3).
- gt-protocol-D6: "every statement needs a cast" is too strong (DR-9).
- gt-strands-D2: GT's restriction to products holds for strategy profiles only (EM-3).
- gt-tooling-D9: "finite" is incomplete, not wrong (RW-1).

## 14. Not settled by this register

- **Not tested by any report** (to be run once Lean may be run): that Lake compiles the
  responsibility library at its present commit under the root's toolchain (DR-3); `lake lean`
  against `lake env lean` (RU-2); whether `Fintype`-based enumerations block kernel evaluation
  (DR-8); whether opening the namespace `Responsibility` causes ambiguity (GL-2); the route for
  examples over ℚ (WP-10).
- **Derivations of reporters or verifiers, not statements of a source** (to be proved or
  recomputed in Lean before the plan relies on them): the uniqueness certificate for cyclic
  systems (CO-2); the truncation bound for counts (CO-12); a terminal hazard as extra discounting
  of counts (CO-13); the order dependence of `lbods` and of group responsibility under the
  owner's information model (WP-1); "no gain from binding" (EM-7); that recall of a one-member
  group implies the label condition of `WF` (ST-3); the agreement of per-state and per-history
  resolution for a single minimum or maximum (DR-5).
- **Readings of a mature source that only the user can confirm:** the sentence on the harmful
  policy model (EM-1); the proof of Prop. 9 and the y^α of Prop. 10 (WP-2); the failure of (I7)
  under a synchronous product (WP-7).
- **A conflict between two reports**, resolved here in favour of the mature library's recorded
  convention: lit-resp-D13 (keep decision nodes as the model has them) against the convention
  "no node with a single successor" (ST-4).
- **Which copy is current:** of the three nested-model drafts (S3-5) and of the trajectory-power
  note (S3-8).
- **Source line numbers** are those of the reports and their verifications; only the sample
  named in Section 0 was re-opened. Plan line numbers were checked against `plan.md`.
- **Matters left to the reports on purpose:** DR-2, RU-1 and RU-7 name the plan lines and the
  report ids only.

## 15. Counts

Entries: 122. They cover 230 of the 232 rows and 74 of the 79 missed points; the other 2 rows and
5 missed points are in Section 12. Twelve ids occur in two entries.

| Group | Entries | high | medium | low | [edit] | [default] | [user] |
|---|---|---|---|---|---|---|---|
| S3 Section 3 (and 2) | 12 | 1 | 5 | 6 | 10 | 1 | 1 |
| GL glossary | 7 | 0 | 4 | 3 | 3 | 4 | 0 |
| CO 5.1 to 5.4 core | 18 | 3 | 11 | 4 | 12 | 5 | 1 |
| GO 5.5 goals | 6 | 2 | 4 | 0 | 4 | 2 | 0 |
| EM 5.6 EMPO | 11 | 2 | 8 | 1 | 5 | 4 | 2 |
| ST 5.7 other strands | 17 | 5 | 10 | 2 | 4 | 10 | 3 |
| HX 5.8 to 5.11 | 14 | 2 | 7 | 5 | 10 | 3 | 1 |
| DR decisions and L-items | 14 | 2 | 9 | 3 | 5 | 6 | 3 |
| WP workplan | 11 | 1 | 5 | 5 | 9 | 1 | 1 |
| RU Section 8 rules | 8 | 0 | 7 | 1 | 3 | 4 | 1 |
| RW references and wording | 4 | 0 | 0 | 4 | 4 | 0 | 0 |
| **Total** | **122** | **18** | **70** | **34** | **69** | **40** | **13** |

| Severity | [edit] | [default] | [user] | Total |
|---|---|---|---|---|
| high | 5 | 7 | 6 | 18 |
| medium | 34 | 32 | 4 | 70 |
| low | 30 | 1 | 3 | 34 |
| **Total** | **69** | **40** | **13** | **122** |

Entries marked [user]: S3-1, CO-2, EM-1, EM-10, ST-2, ST-16, ST-17, HX-1, DR-2, DR-7, DR-12, WP-5,
RU-1.

The severity of a merged entry is the highest severity of its rows, unless a verification lowered
it (ST-16) or raised it (HX-9).

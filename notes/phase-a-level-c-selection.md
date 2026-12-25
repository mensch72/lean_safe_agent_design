# Phase A: the selection of the level-C form on the SemiMarkov and Tick domains (specification)

Draft of 17 December 2026, for ruling 101 (`DECISIONS.md`), written before any proof (plan rules
35 and 37): statements only, for the user's review. Asked whether the axioms that fix `f` of
plan task 3.8 (d) mean `f = id` or `f` a power, the user asked for "an axiomatic approach here
with axioms and candidates, instead of settling on one candidate only", and chose "Axioms, then
restate". The Lean file is `Trial/Power/LevelCSelection.lean` (at that date all proofs `sorry`,
every claim a `def … : Prop`; today it has no `sorry`); names below are written without
`SafeAgents.`. Frame: rulings 46, 82 to 85, 99
(rule 8a), 100, 101; `notes/phase-a-gac-ip.md`, Sections 8 and 12; `notes/power-axiomatics.md`,
Section 2, where (CF), (CR) and (CD) select `f = id` on the Round domain.

**Status marks** as in `notes/phase-a-gac-ip.md`: [stated in Lean] a declaration with `sorry` or
a claim; [by hand] a proof on paper in this note; [a sketch]; [open].

**The level C.** On the timed part of the SemiMarkov domain, the readings (C1c), (C2a), (C3-t),
(C4-t) and (C5a) (`AxiomC1cSM`, `AxiomC2aSM`, `AxiomC3tSM`, `AxiomC4tSM`, `AxiomC5aSM`) give
`SMGACForm`, `f(C) = E a^(τ_g − t)` with `f` continuous and strictly increasing on `[0, 1]`
(`SMFirstTheoremGAC`, under Q1 and Q3); on the Tick domain the same readings give `TickGACForm`
(`TickFirstTheoremGAC`, under Q1). Below, `c(x) = E a^(τ_g − t(x))`, the value of formula (1) in
time, and `τ` the hitting time from `x`.

**Status (17 December 2026, wave 9).** On both domains no capability object meets (C1c), (C2a) and
(C5a) together (`not_axiomsC1cC2aC5aTick`, `not_axiomsC1cC2aC5aSM`,
`SafeAgents/Power/Axioms/LevelCDead.lean`): the domains allow an event that ends, by a sub-move, at
a terminal state which is not a start state, and `nextLaw` reads such a history as staying at the
state where the event began. So every claim below whose hypotheses include the three holds emptily
(25 are proved so in `Trial/Power/LevelCSelection.lean`; `SMFirstTheoremGAC` and
`TickFirstTheoremGAC` likewise), and `FindingCDtTickNotPow` is false (`not_findingCDtTickNotPow`).
The repair, a second reading of the next start state in which such a history lands at the terminal
state where it ends, is added beside the first, with the claims restated with it (`DECISIONS.md`,
wave 9); the claims below stay as stated.
The repair (17 December 2026, S3QG): with the next start state read at the end of the event
(`nextLawEnd`, `SafeAgents/Power/Axioms/LevelCEnd.lean`), (C1c), (C2a), (C3-t), (C4-t-End) and
(C5a-End) are met on both domains (`exists_axiomsC1cC2aC3tC4tC5aEnd_Tick`, `…_SM`,
`LevelCEndSat.lean`); the claims are restated with it in `Trial/Power/LevelCEnd.lean`, open at that
date (for the first theorems see wave 11, S3SC, below).
Wave 10 (18 December 2026): `FindingC4aC3tEnd` and `FindingC4aC3tSMEnd` are proved
(`findingC4aC3tEnd`, `findingC4aC3tSMEnd`, moved to `SafeAgents/Power/Axioms/LevelCEndFind.lean`):
the counter-situation of `FindingC4aC3t` (`domQBTimeC`) has events that end at start states
(`LevelCEndFind.sit_eventsEndAtStart`), so its two states have the same steps on either reading.
The eighteen restated claims of the levels I and P follow from the claims on the forms
(`FindingI6aPowerSM`, …, `TickP8Z`) and the restated first theorems (`…_of_powEnd`, `…_of_idEnd`,
`…_of_powRandEnd`, `Trial/Power/LevelCEnd.lean`); the premises are open. `FindingCRtSMEnd`,
`FindingCRtTickEnd` and the restated first theorems stay open.
Wave 10 (18 December 2026, S3RD): the law of the hitting time split at the first event
(`SafeAgents/Power/Axioms/LevelCRt.lean`: `TimedSit.levelCRt_split`, `TickSit.levelCRt_split`, and
at a sure wait and a risk of failure `…levelCRt_sureWait`, `…levelCRt_failRisk`, also where an
event ends at a terminal state outside the start states) proves `FindingCRtOneSM` and
`FindingCRtOneTick` (`findingCRtOneSM`, `findingCRtOneTick`). At a start state `selCPaper` is
`E e^(−ω τ)` (`TimedSit.selCPaper_capv`, `TickSit.selCPaper_capv`). The verdicts are proved where
they assert that an axiom is met: `selCPaper_verdictSM`, `selCPaper_verdictTick`,
`selCPaper_verdictCDtr` and `selCCandPow_verdictCDtr` in full, the other six on the timed part
and the Tick domain in their positive parts (`selCCandPow_axiomCDtSM`, …,
`selCCandLogPer_axiomCDtTick`); the parts that assert that an axiom fails, among them
`selCCandNonPow_verdictCDtr` and `selCCandLogPer_verdictCDtr`, stay open. The proofs stay in the
trial file, which defines the axioms and the candidates. `FindingCDtTickNotPow`, false since wave 9,
is now a `def … : Prop` beside `not_findingCDtTickNotPow`, its statement unchanged.
Wave 11 (18 December 2026, S3SD): the twelve verdicts are proved in full, as stated; none is
false, so none needs a corrected verdict. The parts that assert that an axiom fails are proved in
admissible gadgets of `SafeAgents/Power/Axioms/SMGadgets.lean` and `TickFirstGACGadgets.lean`,
read in `SafeAgents/Power/Axioms/LevelCVerdict.lean` (the next start state and the mean discount
at each state). For `F` the function of `selCPaper`: (CF-t) at a risk of failure gives
`F(q) = q F(1)` (`selCV_cftSM`, `selCV_cftTick`), false for the power `s ≠ 1`, for `g⁻¹` and for
`ψ`; (CD-t) at two sure waits in a row gives `F(a²) F(1) = F(a)²` (`selCV_cdtSM`,
`selCV_cdtTick`), false for `g⁻¹` on both domains and for `ψ` on the SemiMarkov domain (waits of
1/4); (CD-tr) at a wait of law `q` before a state of capability `Q` gives
`F(m(q) Q) F(1) = F(m(q)) F(Q)` (`selCV_cdtrTick`), false for `g⁻¹` and for `ψ`. The proofs stay
in the trial file (`selCCandPow_not_axiomCFtSM`, …, `selCCandLogPer_not_axiomCDtSM`).
`FindingCDtrCDtTick` is proved (`findingCDtrCDtTick`), with the factor `φ(1)^d`: under (C1c) the
capability is a function of the law of the hitting time (`TickFirstGAC.lawCap`); a gadget with a
sure wait of one unit before the gadget with chains (`TickWaitGadget.sit`,
`SafeAgents/Power/Axioms/LevelCVerdictGadget.lean`) puts every law of a hitting time behind a wait
of law 1, so a wait of one unit multiplies `lawCap` by `φ(1)`; `d ≥ 0` follows from the clause
`not_past`, and no bound `d ≤ 1` is used. So on the Tick domain, under (C1c), (CD-tr) gives
(CD-t), and it is strictly stronger (`selCCandLogPer_verdictCDtr`). The ten statements on the
operations (Section 1 and Section 7) are decided below.
Wave 11 (18 December 2026, S3SC): `SMFirstTheoremGACPowEnd`, `SMFirstTheoremGACIdEnd`,
`TickFirstTheoremGACIdEnd`, `FindingCRtSMEnd` and `FindingCRtTickEnd` are proved
(`smFirstTheoremGACPowEnd`, …, `findingCRtTickEnd`, `Trial/Power/LevelCEnd.lean`). Under (C1c),
(C2a), (C3-t), (C4-t-End) and (C5a-End) there is an `a` in `(0, 1)` such that at every start state
the capability is `G(D)`, with `D = E a^τ` for the hitting time `τ` (a miss counting 0) and
`G(q)` the capability of the law `q δ_0 + (1 − q) δ_none` (`LevelCEndPow.sm_capv_eq`,
`LevelCEndPow.tick_capv_eq`, `SafeAgents/Power/Axioms/LevelCEndPow.lean`), and the axioms on the
selection, read in the gadgets of the first theorems, fix `G` on the forms.
`TickFirstTheoremGACPowEnd` is false, given `QuasiArithRepLottery`
(`not_tickFirstTheoremGACPowEnd`): `ψ = selCLogPer 1` after `levelCEndGAC 1`
(`LevelCEndLP.levelCEndLogPerGAC`) meets the five axioms and (CD-t), since on the Tick domain
(CD-t) holds only at waits of whole units, where `ψ(e^(−d) v) = e^(−d) ψ(v)`; it is not of the
power form, since `ψ(e^(−1)) = e^(−1)` and `ψ(e^(−3/4)) ≠ e^(−3/4)`. The repair is
`TickFirstTheoremGACPowRandEnd`, with (CD-tr), proved. The relations `SureWait`, `FailRisk` and
`RandWait` read `nextLaw`; this does not matter here, since the gadgets used have events that end
at start states, and the splits of `SafeAgents/Power/Axioms/LevelCRt.lean` hold on that reading.
Fourteen of the eighteen restated claims of the levels I and P now follow from the claims on the
forms alone (`findingI6aPowerSMCDtEnd_of_form`, …, `tickP8ZCDtrEnd_of_form`); they stay open with
their premises. The four with (CD-t) on the Tick domain (`FindingI6aPowerWCCDtEnd`,
`TickZ2CDtEnd`, `FindingP5aExpWCCDtEnd`, `TickP8ZCDtEnd`) stay open: their premise, the restated
first theorem, is false, and their versions with (CD-tr) follow.
*Since*: the claims on (I6a) and (I6d) are decided. The premises `FindingI6aPowerSM`,
`FindingI6dPowerSM` and `FindingI6aPowerWC` are false (`not_findingI6aPowerSM`,
`not_findingI6dPowerSM`, `not_findingI6aPowerWC`), and so are the six restated claims, given
`QuasiArithRepLottery` and Q3 (`not_findingI6aPowerSMCDtEnd`, …,
`SafeAgents/Power/Axioms/I6VerdictsClaim.lean`): the sum form does not ask that `f` increases. With
`f` strictly increasing on `[0, 1]` all nine are proved (`findingI6aPowerSMMono`, …,
`findingI6aPowerWCCDtEndMono`). The claims on (I7-Z), (P5a) and (P8-Z) stay open.
*Status (25 December 2026):* they are proved. The four on (P5a) at the end of the event are proved
(`Trial/Power/P5aExpClaims.lean`); the eight on (Z2) and (P8-Z) hold only emptily
(`Trial/Power/Z2EmptyEnd.lean`). With (I7-Zm), (P8-Zm) and `f ≥ 0` seven of the eight hold with
content (`Trial/Power/Z2MatchEnd*.lean`), and the eighth, `TickZ2CDtEndMatch`, is false
(`not_tickZ2CDtEndMatch`). So none of the claims of this paragraph is open.
Wave 11 (18 December 2026, S3SF): of the ten statements on the operations,
`TickModel.delay_sureWait` and `SemiMarkovModel.delay_sureWait` are proved as stated (the clock `hc`
is not needed). On the old states a delay, a risk of failure and the two copies of `shiftCopy`
simulate the model, so the path laws from the copies are those of the model at every fuel, with no
hypothesis (`SafeAgents/Power/Axioms/LevelCOps.lean`). `TickModel.FailRiskFailRisk`,
`SemiMarkovModel.FailRiskFailRisk` and `TickModel.RandWaitRandWait` are false: with the robot's
policy zero at a state `s₀` that is not terminal, the path law from `s₀` has mass 0, and with
`p = 1` (`q = 0`) the law of the next start state from the new state is 0, not a point mass
(`not_failRiskFailRisk` on both domains, `not_randWaitRandWait`, in the models `levelCOpsCex`). They
are now closed propositions (`def … : Prop := ∀ …`, formerly the theorems `failRisk_failRisk` and
`randWait_randWait`) beside their disproofs, statements unchanged, and hold with the admissibility
of the situation of `M` and a goal of a counted human, under which the path laws have mass 1
(`failRisk_failRisk_adm`, `randWait_randWait_adm`). The five statements that the operations do not
lead out of the domain stay open: admissibility is not known to give the laws `M.WF` that the lemmas
on the images ask; with `M.WF` as a further hypothesis the two on a delay are proved
(`TickModel.levelCOps_delay_sit_adm_of_wf`, `SemiMarkovModel.delay_timedSit_adm_of_wf`).
*Since* (18 December 2026, S3SH): the five are proved as stated, without `M.WF` (`delay_sit_adm`,
`failRisk_sit_adm`, `randWait_sit_adm`, `SafeAgents/Power/Axioms/LevelCOpsAdmClaim.lean`;
`delay_timedSit_adm`, `failRisk_timedSit_adm`, `LevelCOpsAdmSMClaim.lean`).

## 1. The operations

The level-C axioms read situations (`TimedSit`, `TickSit`), not models, so the operations are
read inside one situation, as relations, as `SMGACStep` and the wait of (I6-D)
(`EventGameForm.WaitsThen`) are; operations on the models realise them [stated in Lean].

- **A sure wait of duration `d` before `x`** (`TimedSit.SureWait`, `TickSit.SureWait`): `x₀` is
  a start state outside the goal, not terminal, whose event has the duration `d`
  (`EventDuration`), and whose next start state is `x` for sure (`nextLaw`). Then the law of the
  hitting time from `x₀` is that from `x` shifted by `d` [by hand]. On the Tick domain `d` is an
  integer, 0 or 1 in an admissible situation.
- **An independent risk `1 − p` of failure before `x`** (`TimedSit.FailRisk`,
  `TickSit.FailRisk`): `x₀` as above with an event of duration 0, whose next start state is `x`
  with probability `p` and a terminal state `z ≠ x` outside the goal with probability `1 − p`.
  The law of the hitting time from `x₀` is `p` times that from `x`, with `1 − p` on `none`.
- **Realised by the models.** `TickModel.delay` and `SemiMarkovModel.delay` (with the wait
  `WaitLaw.fixed d`) realise the sure wait; the new `TickModel.failRisk` and
  `SemiMarkovModel.failRisk` (a delay of duration 0 whose new state leads to `s₀` with `p` and
  to `z` with `1 − p`) realise the risk. `SemiMarkovModel.timedSit` (new) reads a model with a
  clock as a timed situation, as `TickModel.sit` does. For each operation and domain:
  `…_sit_adm` (`…_timedSit_adm`), the operation does not lead out of the domain (for the risk:
  `z` terminal at the time of `s₀`, `0 < p ≤ 1`), and `delay_sureWait`, `FailRiskFailRisk`, it
  realises the relation and keeps the law of the hitting time at `s₀` [stated in Lean; status:
  wave 11, S3SF, above].
  No operation was found to lead out; on the Round domain a delay does
  (`RoundModel.delay_not_wf`), which is outside these two domains.

## 2. The axioms (new codes)

- **(CD-t)** `AxiomCDtSM`, `AxiomCDtTick`: there is `φ` with `C(x₀) = φ(d) C(x)` at every sure
  wait of duration `d` before `x` (goals of counted humans, admissible situations).
- **(CF-t)** `AxiomCFtSM`, `AxiomCFtTick`: `C(x₀) = p C(x)` at every risk `1 − p` before `x`.
- **(CR-t)** `AxiomCRtSM`, `AxiomCRtTick`: a risk at the end of a sure wait (`x₀` waits `d`
  before `x₁`, `x₁` puts the risk before `x`) and at its start (`y₀` puts the risk before `y₁`,
  `y₁` waits `d` before `y`), in two situations, give `C(x₀) = C(y₀)` when `C(x) = C(y)`. The
  reading with "a state of value x" as in (CR). It does not follow from (C1c) alone [by hand]: a
  function of the law of the hitting time need not respect equal values at `x` and `y`. With one
  state in place of `x` and `y` in one situation it does, the two laws being equal. It follows
  from the level C (claim `FindingCRtSM`, `FindingCRtTick`, Section 3), so it selects nothing
  there.
- **(CR-t), read in one situation** `AxiomCRtOneSM`, `AxiomCRtOneTick`: the same with `y = x` in
  one situation, the second reading of "timing of risk", a candidate axiom beside the first. The
  first gives it (`axiomCRtOneSM_of_axiomCRtSM`, `axiomCRtOneTick_of_axiomCRtTick`, proved), and
  (C1c) gives it, the two laws of the hitting time being equal (claims `FindingCRtOneSM`,
  `FindingCRtOneTick`) [proved: `findingCRtOneSM`, `findingCRtOneTick`].

## 3. The claims, with the hand derivations

Each claim takes the named hypotheses of the first theorem it goes through (rule 8a): Q1
(`QuasiArithRepLottery`) and Q3 (`AdditiveOuter`) on the SemiMarkov domain, Q1 on the Tick domain.

**What Lean says of them.** As stated, the claims of this section with (C1c), (C2a) and (C5a) among
the hypotheses hold emptily, since no object meets the three (status at the top). What the
derivations below concern is their version with the steps read at the end of the event, on which the
first theorems of the level C are proved (`smFirstTheoremGACEnd`, `tickFirstTheoremGACEnd`). In that
version `SMFirstTheoremGACPow`, `SMFirstTheoremGACId`, `TickFirstTheoremGACId`, `FindingCRtSM` and
`FindingCRtTick` are proved (`smFirstTheoremGACPowEnd`, …, `findingCRtTickEnd`), and
`TickFirstTheoremGACPow` is false, given Q1 (`not_tickFirstTheoremGACPowEnd`).

**(i) A step common to all** [a sketch]. By `SMFirstTheoremGAC` (`TickFirstTheoremGAC`) there are
`f`, `a` with `f(C) = c`. The values of `C` lie in `[0, 1]`: `C ≤ 1` by (C3-t); `C ≥ 0` since a
negative value and the value 1 would, by (C5a) along the mixtures of two steps of duration 0 and
the intermediate value theorem, give the value 0 at a state of positive probability, against
(C2a). So `C = f⁻¹(c)`.

**`SMFirstTheoremGACPow`**: the level C with (CD-t) gives `SMGACPowForm` [by hand].
(ii) At a sure wait, `c(x₀) = a^d c(x)`, so `f(C(x₀)) = a^d f(C(x))`. (iii) With `x` in the
goal (`C(x) = 1` by (C3-t); realised by `SemiMarkovModel.delay_sureWait`), `f(φ(d)) = a^d`, so
`φ(d) = f⁻¹(a^d)`, and `φ` maps `[0, ∞)` onto `(0, 1]`. (iv) The values `C(x)` at the states
before which a delay is put fill `[0, 1]` (`notes/phase-a-gac-ip.md`, Section 8; a delay keeps
the law at `x`, so by (C1c) the value), so `f(v u) = f(v) f(u)` for `v ∈ (0, 1]` and `u ∈ [0, 1]`.
(v) `G = log₂ ∘ f` on `(0, 1]`, with `G(x) = −G(1/x)` for `x > 1`, is strictly increasing and
turns products into sums on `(0, ∞)` (four cases by hand); Q3 gives `G = λ log₂` with `λ > 0`,
so `f(u) = u^λ` and `C = c^(1/λ)`: `SMGACPowForm` with `s = 1/λ`. This is ruling 101's
`f(u v) = f(u) f(v)`; it needs waits of every real duration in step (iii).

**`TickFirstTheoremGACPow`**: the same on the Tick domain. **Expected to fail** [by hand]. The
durations 0 and 1 give in (iii) only `φ(0) = 1` and `φ = φ(1) = f⁻¹(a)`, and in (iv) only
`f(φ u) = a f(u)`; the waits of `k` units give `φ^k`, no more. A log-periodic `f` meets this.
Take `ψ(v) = v (1 + ε sin(2π ln v / ω))` with `a = e^(−ω)` and `ε = ω / (2 (ω + 2π))`: `ψ` is
continuous and strictly increasing on `[0, 1]` (`ψ' ≥ 1 − ε (1 + 2π/ω) > 0`), `ψ(0) = 0`,
`ψ(1) = 1`, and `ψ(a v) = a ψ(v)`. The candidate `C = ψ(c)` (`selCCandLogPer`) meets (C1c), (C2a),
(C3-t), (C4-t) and (C5a) on the Tick domain, the steps read at the end of the event (proved for
`ω = 1`, `LevelCEndLP.levelCEndLogPerGAC`; it has `TickGACForm` with `f = ψ⁻¹`, as every
such transform does, `notes/phase-a-gac-ip.md`, Section 12, item 2) and (CD-t) with `φ(1) = a`.
It has not `TickGACPowForm`: at the laws that hit at time 0 with probability `q` and never else,
`C = ψ(q)`; `ψ(q)/q` stays in `[1 − ε, 1 + ε]` and is not constant, which no `q^(s−1)` does.
Stated as `FindingCDtTickNotPow`, which is false, since as stated no object meets (C1c), (C2a) and
(C5a) (`not_findingCDtTickNotPow`); so the claim itself holds emptily (`tickFirstTheoremGACPow`),
and its version at the end of the event fails, given Q1. The
(M8) gadget of `FindingI6aPowerWC` is a *random* wait, which suggests a way out (Section 6).

**`SMFirstTheoremGACId`**, **`TickFirstTheoremGACId`**: the level C with (CF-t) gives
`SMGACIdForm` (`TickGACIdForm`), `C = E a^(τ_g − t)`, the form with `f = id` [by hand].
(ii) At a risk `1 − p` before `x`, `c(x₀) = p c(x)`, so `f(C(x₀)) = p f(C(x))`. (iii) With `x`
in the goal (realised by `…FailRiskFailRisk` for every `p ∈ (0, 1]`), (CF-t) gives `f(p) = p`;
with `f(0) = 0`, `f = id` on `[0, 1]`. Algebraic, no functional equation; the same on both
domains, since the event of the risk has duration 0. Q3 enters only through `SMFirstTheoremGAC`.

**`FindingCRtSM`**, **`FindingCRtTick`**: the level C gives (CR-t) [by hand]. By (i),
`f(C(x₀)) = a^d p f(C(x))` and `f(C(y₀)) = p a^d f(C(y))`, and `f` is injective on `[0, 1]`.

## 4. The verdict matrix

The candidates are capability objects over ℝ built on `selCPaper ω`, the EMPO paper's capability
(`paperGAC`) with the rate `ω > 0` for every person, `c = E e^(−ω τ)` on these domains [by hand]:
`selCPaper ω` (`f = id`); `selCCandPow ω s`, `c^s` with `s > 0`, `s ≠ 1`; `selCCandNonPow ω`,
`g⁻¹(c)` for
`g(x) = (x + x²)/2` (the counter-model of `notes/phase-a-gac-ip.md`, Section 12, item 2); and
`selCCandLogPer ω`, `ψ(c)` as in Section 3. Verdicts [proved in Lean as `…_verdictSM`,
`…_verdictTick`, wave 11]:

| candidate | CD-t SM | CF-t SM | CR-t SM | CD-t Tick | CD-tr Tick | CF-t Tick | CR-t Tick |
|---|---|---|---|---|---|---|---|
| `f = id` (`selCPaper`) | yes | yes | yes | yes | yes | yes | yes |
| power `s ≠ 1` (`selCCandPow`) | yes | no | yes | yes | yes | no | yes |
| `g⁻¹`, not a power (`selCCandNonPow`) | no | no | yes | no | no | no | yes |
| `ψ`, log-periodic (`selCCandLogPer`) | no | no | yes | **yes** | **no** | no | yes |

The factors: for `f = id`, `φ(d) = e^(−ω d)` under (CD-t) and `1 − q (1 − e^(−ω))` under (CD-tr)
(added by ruling 104, Section 7); for a power `s`, their `s`-th powers, and `p^s ≠ p` under
(CF-t); for `ψ` under (CD-t) on the Tick domain, `φ(1) = e^(−ω)`.

Reasons: (CD-t) for `g⁻¹` fails since `g⁻¹(a^d c)/g⁻¹(c)` is `g⁻¹(a^d)` at `c = 1` and tends to
`a^d` as `c → 0` (on the Tick domain already for `d = 1`: `g(a u) = a g(u)` for all `u` would need
`a = a²`); for `ψ` on the SemiMarkov domain, a wait of a duration that is not an integer shifts
the phase of `ψ`. (CF-t) fails for every candidate but `f = id`, since it gives `f = id` by
Section 3. (CR-t) holds for all four, as for every `C = h(c)` with `h` injective. So on the
SemiMarkov domain (CD-t) leaves the powers (`f = id` among them) and (CF-t) leaves `f = id`; (CR-t)
read in one situation holds for all four, as for every candidate with (C1c); on
the Tick domain (CD-t) leaves `ψ` too, and (CD-tr) leaves the powers (Section 7).

## 5. The nine statements restated

Restated by ruling 101 with the level-C axioms and (CD-t) in place of `SMGACPowForm`
(`TickGACPowForm`), suffix `CDt`, in `Trial/Power/LevelCSelection.lean`; the originals stay
(ruling 101: the two forms stay as candidates). Nothing else changes, except that the named
hypotheses of the route through the first theorem come first (rule 8a): Q1 and Q3 on the
SemiMarkov domain (`SMZ2` had Q3 already), Q1 on the Tick domain (`TickZ2` keeps Q3).

- SemiMarkov: `FindingI6aPowerSMCDt`, `FindingI6dPowerSMCDt`, `SMZ2CDt`, `FindingP5aExpSMCDt`,
  `SMP8ZCDt`. Each follows from its original and `SMFirstTheoremGACPow` [by hand].
- SemiMarkov, a second time with (CF-t) in place of (CD-t) (ruling 105, suffix `CFt`):
  `FindingI6aPowerSMCFt`, `FindingI6dPowerSMCFt`, `SMZ2CFt`, `FindingP5aExpSMCFt`, `SMP8ZCFt`.
  Each follows from its original and `SMFirstTheoremGACId` [by hand]: `SMGACIdForm` is
  `SMGACPowForm` with `s = 1`.
- Tick: `FindingI6aPowerWCCDt`, `TickZ2CDt`, `FindingP5aExpWCCDt`, `TickP8ZCDt`; beside them
  the same with (CD-tr) (ruling 104, Section 7, suffix `CDtr`). As stated they hold emptily
  (`tickZ2CDt`, …); for their versions at the end of the event see the status at the top. Of these
  the claim `TickZ2CDtEnd` with (I7-Zm) and `f ≥ 0`, `TickZ2CDtEndMatch`, is false
  (`not_tickZ2CDtEndMatch`): with `C = ψ(c)`, `I = ld ∑ (ψ⁻¹ C)^8` meets its hypotheses (the values
  `c` multiply at the pairs), while its conclusion would give `C` the power form.

## 6. Points for the user

1. *(CD-t) on the Tick domain* (settled by ruling 104, option (a); Section 7). With sure waits of
   durations 0 and 1, (CD-t) does not select the power form (Section 3). Options: (a) read (CD-t) on
   the Tick domain for waits of a random duration, independent of the rest: a chance step of
   duration 0 to a wait of one unit or not, the factor depending only on the law of the wait (its
   factors `1 − q (1 − a)` fill `[a, 1]`, and step (iv) then holds for `v ∈ (0, 1]`) [a sketch]; a
   new code, (CD-tr) say; (b) keep `TickGACPowForm` as the hypothesis of the four Tick statements;
   (c) select on the Tick domain by (CF-t) only, `f = id`.
2. *Which axiom* (settled by ruling 105: both, each of the five SemiMarkov statements stated
   once with (CD-t) and once with (CF-t); Section 5). On the SemiMarkov domain (CD-t) leaves the powers and (CF-t) leaves `f = id`;
   the powers merge with `ζ` at the level I (`∑ (c^s)^ζ = ∑ c^(sζ)`, as in Section 2 of
   `notes/power-axiomatics.md`), so (CD-t) may suffice for the levels I and P [a sketch].
3. *The named hypotheses* (settled by ruling 106: kept as hypotheses; Section 5): the restated statements take Q1 (and Q3), a departure
   from "nothing else changes" by rule 8a; without them a proof would have to prove Q1
   (Q3 is a theorem since 24 December 2026, `additiveOuter_holds`).
4. *Operations as relations* (settled by ruling 107: relations, as in the responsibility library;
   Section 1): a construction of a wait on every timed situation would
   add a chance mover to the signature; the relations with the model operations avoid it.

## 7. Ruling 104: waits of a random duration on the Tick domain

The user chose option (a) of point 1 of Section 6. Statements in `Trial/Power/LevelCSelection.lean`
[stated in Lean]; (CD-t) stays as stated on the SemiMarkov domain.

- **The operation** (`TickSit.RandWait`): `x₀` as in `TickSit.FailRisk`, an event of duration 0
  whose next start state is `w` with probability `q` and `x` with `1 − q`, where `w` is a sure wait
  of one unit before a state `x'` with the law of the hitting time of `x`. Since the time is in
  the state, the state after the wait cannot be `x` itself; `x'` is a copy of `x` one unit later.
  The wait is 1 with probability `q`, else 0, independent of the rest, and the law of the hitting
  time from `x₀` is `(1 − q) L + q L(· − 1)`, `L` that from `x` [by hand]. Realised by
  `TickModel.randWait`: in `TickModel.shiftCopy` (two copies of the model, the second one unit
  later) a `delay` of one unit before `(s₀, true)`, and before it a `failRisk` step to the delay
  with `q` and to `(s₀, false)` with `1 − q`; `randWait_sit_adm` (it stays in the domain for
  `0 ≤ q ≤ 1`) and `RandWaitRandWait` (it realises the relation and keeps the law at `s₀`)
  [stated in Lean; status: wave 11, S3SF, at the top].
- **(CD-tr)** (`AxiomCDtrTick`): there is `φ` with `C(x₀) = φ(q) C(x)` at every such wait; the law
  of the wait is fixed by `q`.
- **`TickFirstTheoremGACPowRand`**: the level C with (CD-tr) gives `TickGACPowForm` [by hand; proved
  in Lean with the steps read at the end of the event, `tickFirstTheoremGACPowRandEnd`]. (i) As in
  Section 3, `C = f⁻¹(c)`. (ii) `c(x₀) = m(q) c(x)`, `m(q) = 1 − q (1 − a)`.
  (iii) With `x` in the goal, `φ(q) = f⁻¹(m(q))`; `m` maps `[0, 1]` onto `[a, 1]`, so the factors
  fill `[b, 1]`, `b = f⁻¹(a) ∈ (0, 1)`. (iv) The values before such waits fill `[0, 1]` ((M6)), so
  `f(v u) = f(v) f(u)` for `v ∈ [b, 1]`, `u ∈ [0, 1]`. (v) Every `v ∈ (0, 1]` is `w^k` with
  `w = v^(1/k) ∈ [b, 1]`; by induction `f(w^k u) = f(w)^k f(u)` and `f(w^k) = f(w)^k`, so
  `f(v u) = f(v) f(u)` on `(0, 1] × [0, 1]`. (vi) Q3 as in Section 3, `f(u) = u^λ`. So ruling
  104's sketch holds by hand; the claim takes Q1 and Q3 (rule 8a), Q3 being new on the Tick
  domain.
- **(CD-tr) and (CD-t)** (`FindingCDtrCDtTick`): under (C1c), (CD-tr) gives (CD-t) [by hand; proved
  in Lean, `findingCDtrCDtTick`, wave 11]: a sure wait of duration 0 keeps the law (factor 1), and
  one of a unit has the law of the wait with `q = 1` before a state with the law of `x` (factor
  `φ(1)`), every law of a hitting time being realised [a sketch]. The converse fails under the level
  C read at the end of the event (`ψ`, given Q1). So under (C1c) (CD-tr) is strictly stronger than
  (CD-t) on the Tick domain; both stay as
  candidate axioms, with their verdicts (no axiom replaces another).
- **Verdicts** (`…_verdictCDtr`; the column CD-tr Tick of Section 4) [by hand; proved in Lean, wave
  11]: `f = id` and the powers meet (CD-tr); `g⁻¹` fails it already at `q = 1`. `ψ` fails it: with
  `c = 1`, `φ(q) = ψ(m(q))`, so (CD-tr) asks `ψ(m c) = ψ(m) ψ(c)` for every `m ∈ [a, 1]`, while `ψ`
  is multiplicative only along the powers of `a`: with `θ(v) = 2π ln v / ω` and
  `θ(m) = θ(c) = −π/2`, `ψ(m c) = m c` but `ψ(m) ψ(c) = m c (1 − ε)²`. The random waits give factors
  that fill an interval, where the sure waits of one unit give the powers of one factor.
- **The four Tick statements restated with (CD-tr)**: `FindingI6aPowerWCCDtr`, `TickZ2CDtr`,
  `FindingP5aExpWCCDtr`, `TickP8ZCDtr`, with Q1 and Q3 first (rule 8a); they stand beside the
  `CDt` versions. Each follows from its original and `TickFirstTheoremGACPowRand` [by hand].

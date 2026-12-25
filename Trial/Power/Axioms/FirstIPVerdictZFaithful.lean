import SafeAgents.Power.Axioms.FirstIPRelCap
import SafeAgents.Axiomatics.ClassicalProofs
import Trial.Power.Axioms.FirstIPVerdictZRec

/-!
# Proposition 2 on the general layer, repaired: components that the product represents faithfully

For review (rule 37).  `FirstTheoremIPZRel` and `FirstTheoremIPZRelRec` hold emptily
(`Trial/Power/Axioms/FirstIPVerdictZEmpty.lean`): the parallel evolution forgets some data of its
components, and the axioms (I7-Zr) and (I7-Sr) ask additivity there all the same.  The repair:

* **`ParFaithful`**: own movers matched with own movers, no waits inside events, and a waypoint
  move at the end of every play, in both components; with these, the capabilities of the
  components are read off from the product (`paperGAC_par_static`, `paperGAC_par_decided`);
* **(I7-Zf)**, **(I7-Sf)**, `AxiomI7ZGenFaithful`, `AxiomI7SGenFaithful`: (I7-Zr) and (I7-Sr) for
  such components only;
* **(I6-Dr)**, `AxiomI6DGenRel`: (I6-D) for relevant humans only: the record's laws say nothing of
  the conditioned policies of the other movers;
* **`coverageExactDomain`**: the coverage domain with the laws of the record and exact cut clocks
  (`EventGameForm.ExactWaits`), where the capabilities of relevant humans lie in `[0, 1]`;
* **`FirstTheoremIPZFaithful`**: the claim with these axioms on this domain; the named hypothesis
  Q3 is a theorem now (`additiveOuter_holds`), so the claim does not ask it.  It is proved in
  `FirstIPVerdictZMain.lean` (`firstTheoremIPZFaithful`), and its hypotheses are met by the paper's
  individual power (`firstTheoremIPZFaithful_nonempty`, `FirstIPVerdictZSat.lean`).
-/

namespace SafeAgents

/-! ### Exact cut clocks -/

/-- **A piece of a waiting time over ℝ is exact**: a cut clock of the rate `Λ`, cut at `d`, has the
survival probability `e^(−Λ d)`; the other pieces have no such number.  Why this form: `WaitPiece`
stores the survival probability of a cut clock as a number of its own, and its law `WF` asks only
that it lies in `(0, 1)`; with another number the discount weight of the piece can exceed 1.

* The argument is the piece, by cases.

The result is a proposition. -/
def WaitPiece.Exact : WaitPiece ℝ → Prop
  | .cut Λ d s => s = expFactor Λ d
  | _ => True

/-- **The waiting times of a form are exact**: every piece of the law of the waiting time of every
move is exact (`WaitPiece.Exact`).

* `S`, `X`: the signature and the states (implicit)
* `G`: the event game form over ℝ

The result is a proposition. -/
def EventGameForm.ExactWaits {S : GameSig} {X : Type} (G : EventGameForm S X ℝ) : Prop :=
  ∀ m, G.IsMove m → ∀ ps, (G.hold m).Charges ps → ∀ q ∈ ps, q.Exact

/-- An exact, well-formed piece has a weight in `[0, 1]` at every rate `ω ≥ 0`.

* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`
* `q`: the piece (implicit)
* `hq`: it is well formed
* `he`: it is exact

The result is `0 ≤ q.discount ω (expFactor ω) ≤ 1`. -/
theorem WaitPiece.Exact.discount_mem {ω : ℝ} (hω : 0 ≤ ω) {q : WaitPiece ℝ} (hq : q.WF)
    (he : q.Exact) : 0 ≤ q.discount ω (expFactor ω) ∧ q.discount ω (expFactor ω) ≤ 1 := by
  refine ⟨WaitPiece.discount_nonneg hω (fun d _ => (expFactor_pos ω d).le)
    (fun d hd => expFactor_le_one hω hd) hq, ?_⟩
  cases q with
  | fixed d => exact expFactor_le_one hω hq
  | clock Λ => exact WaitPiece.discount_clock_le_one hω hq
  | cut Λ d s =>
    have hs : s = expFactor Λ d := he
    subst hs
    exact exact_fit_cut_le_one hq.1 hω hq.2.1

/-- **With exact waits the weights of the moves lie in `[0, 1]`** at every rate `ω ≥ 0`.

* `S`, `X`: the signature and the states (implicit)
* `G`: the event game form (implicit)
* `hG`: it is well formed
* `he`: its waiting times are exact
* `ω`: the rate (implicit)
* `hω`: `0 ≤ ω`

The result is `G.UnitWeight (G.weight (Discount.ofRate ω).weight)`. -/
theorem EventGameForm.ExactWaits.unitWeight {S : GameSig} {X : Type} {G : EventGameForm S X ℝ}
    (hG : G.WF) (he : G.ExactWaits) {ω : ℝ} (hω : 0 ≤ ω) :
    G.UnitWeight (G.weight (Discount.ofRate ω).weight) := by
  intro m hm
  have hl := hG.hold_wf m hm
  refine ⟨WaitLaw.discount_nonneg hω (fun d _ => (expFactor_pos ω d).le)
    (fun d hd => expFactor_le_one hω hd) hl, ?_⟩
  show (G.hold m).expect (fun ps => (ps.map (WaitPiece.discount ω (expFactor ω))).prod) ≤ 1
  have hle : (G.hold m).expect (fun ps => (ps.map (WaitPiece.discount ω (expFactor ω))).prod)
      ≤ (G.hold m).expect fun _ => (1 : ℝ) := by
    unfold FinDist.expect
    refine List.sum_le_sum fun p hp => ?_
    by_cases hw : p.2 = 0
    · simp [hw]
    · refine mul_le_mul_of_nonneg_left ?_ (hl.1.1 p hp)
      have hps : ∀ q ∈ p.1, 0 ≤ q.discount ω (expFactor ω) ∧ q.discount ω (expFactor ω) ≤ 1 :=
        fun q hq => (he m hm p.1 ⟨p.2, hp, hw⟩ q hq).discount_mem hω
          (hl.2 p.1 ⟨p.2, hp, hw⟩ q hq)
      generalize p.1 = l at hps
      induction l with
      | nil => simp
      | cons q l ih =>
        show ((q :: l).map (WaitPiece.discount ω (expFactor ω))).prod ≤ 1
        rw [List.map_cons, List.prod_cons]
        have h1 := hps q List.mem_cons_self
        have h2 := ih fun q' hq' => hps q' (List.mem_cons_of_mem _ hq')
        have h3 : 0 ≤ (l.map (WaitPiece.discount ω (expFactor ω))).prod :=
          List.prod_nonneg fun y hy => by
            obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hy
            exact (hps q' (List.mem_cons_of_mem _ hq')).1
        nlinarith [h1.1, h1.2]
  refine hle.trans (le_of_eq ?_)
  have := hl.1.2
  simpa [FinDist.expect, FinDist.mass] using this

/-! ### The domain, the condition on the pair, the axioms and the claim -/

/-- **The coverage domain with the laws of the record and exact waits**: the members of
`coverageRecDomain` whose waiting times are exact.  Why this form: with the laws of the record the
capability is a weighted probability, and with exact waits its weights lie in `[0, 1]`, so the
capabilities of relevant humans lie in `[0, 1]`, the interval on which the separable form knows its
inner function.  It has no parameters; the result is a domain on the general layer over ℝ. -/
def coverageExactDomain : GenDomain ℝ := fun _ _ _ W H π =>
  coverageRecDomain W H π ∧ W.toEventGameForm.ExactWaits

/-- **The parallel evolution represents its two components faithfully**: what `parA` and the
product record do not read from a component is fixed by what they read.  Own movers are matched
with own movers (the product makes a mover own only where it is own in both components;
`FindingIPZRelExactEmpty`), a move inside an event takes no time (the product writes no wait there;
`FindingIPZWaitInside`), and every play ends with a waypoint move (after another end the other
component would never move again [by hand]).

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`: the signatures, the goal labels and the states (implicit)
* `K`, `[Field K]`: the scalars, a field (implicit)
* `W₁`, `H₁`: the world model and the record of the first component
* `W₂`, `H₂`: those of the second
* `μ`: the match in `S₂` of each mover of `S₁`

The result is a proposition, the conjunction of the fields. -/
structure ParFaithful {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type} [Field K]
    (W₁ : WorldModel S₁ X₁ K) (H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K)
    (W₂ : WorldModel S₂ X₂ K) (H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K)
    (μ : S₁.M → S₂.M) : Prop where
  /-- a mover is own in the first record exactly if its match is own in the second -/
  own : ∀ i, H₂.own (μ i) = H₁.own i
  /-- a move of the first component inside an event has no wait -/
  sub₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.wp m.e m.y = false → W₁.hold m = NoWait.noWait
  /-- a move of the second component inside an event has no wait -/
  sub₂ : ∀ m, W₂.toEventGameForm.IsMove m → W₂.wp m.e m.y = false → W₂.hold m = NoWait.noWait
  /-- every play of the first component ends with a waypoint move -/
  ends₁ : W₁.toEventGameForm.WaypointBeforeEnd
  /-- every play of the second component ends with a waypoint move -/
  ends₂ : W₂.toEventGameForm.WaypointBeforeEnd

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **(I7-Zf), (I7-Z) for relevant humans and faithful pairs**: `AxiomI7ZGenRel` asked only of two
components that the parallel evolution represents faithfully (`ParFaithful`).
In a formula: under the hypotheses of `AxiomI7ZGenRel` and `ParFaithful W₁ H₁ W₂ H₂ μ`,
`I_h(x₁, r, fresh) = I_h(x₁) + I_{μ h}(r)`, with the second component decided at once at `r`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `I`: individual power on the general layer (level I), the object the axiom constrains
* `𝒟`: the domain on the general layer on which the axiom is asked

The result is the proposition that `I` meets (I7-Zf) on `𝒟`. -/
def AxiomI7ZGenFaithful (I : IPObject K) (𝒟 : GenDomain K) : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
    (W₁ : WorldModel S₁ X₁ K) (H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K)
    (π₁ : Profile S₁ K)
    (W₂ : WorldModel S₂ X₂ K) (H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K)
    (π₂ : Profile S₂ K)
    (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (h : S₁.M)
    (x₁ : X₁) (r : X₂),
    𝒟 W₁ H₁ π₁ → 𝒟 W₂ H₂ π₂ → GameSig.IsMatching S₁ S₂ μ κ →
    W₂.toEventGameForm.ParMatched μ κ → ParFaithful W₁ H₁ W₂ H₂ μ →
    W₁.toEventGameForm.TimeInState WaitLaw.fixed t₁ →
    W₂.toEventGameForm.TimeInState WaitLaw.fixed t₂ →
    W₁.toEventGameForm.EventTimes t₁ τ₁ → W₂.toEventGameForm.EventTimes t₂ τ₂ →
    DecidedAtOnceFor W₂ H₂ (μ h) t₂ τ₂ r → t₁ x₁ = t₂ r →
    (∀ p, (W₁.pre x₁).Charges p → t₁ x₁ < τ₁ p.2) →
    h ∈ H₁.relevant x₁ → μ h ∈ H₂.relevant r →
    𝒟 (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂) →
    I.val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂)
        h (x₁, r, .fresh)
      = I.val W₁ H₁ π₁ h x₁ + I.val W₂ H₂ π₂ (μ h) r

/-- **(I7-Sf), (I7-S) for relevant humans and faithful pairs**: `AxiomI7SGenRel` asked only of two
components that the parallel evolution represents faithfully (`ParFaithful`).
In a formula: under the hypotheses of `AxiomI7SGenRel` and `ParFaithful W₁ H₁ W₂ H₂ μ`,
`I_h(x₁, x₂, fresh) = I_h(x₁) + I_{μ h}(x₂)`, with the second component static.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `I`: individual power on the general layer (level I), the object the axiom constrains
* `𝒟`: the domain on the general layer on which the axiom is asked

The result is the proposition that `I` meets (I7-Sf) on `𝒟`. -/
def AxiomI7SGenFaithful (I : IPObject K) (𝒟 : GenDomain K) : Prop :=
  ∀ {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
    (W₁ : WorldModel S₁ X₁ K) (H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K)
    (π₁ : Profile S₁ K)
    (W₂ : WorldModel S₂ X₂ K) (H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K)
    (π₂ : Profile S₂ K)
    (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K) (h : S₁.M)
    (x₁ : X₁) (x₂ : X₂),
    𝒟 W₁ H₁ π₁ → 𝒟 W₂ H₂ π₂ → GameSig.IsMatching S₁ S₂ μ κ →
    W₂.toEventGameForm.ParMatched μ κ → ParFaithful W₁ H₁ W₂ H₂ μ →
    W₁.toEventGameForm.TimeInState WaitLaw.fixed t₁ →
    W₂.toEventGameForm.TimeInState WaitLaw.fixed t₂ →
    W₁.toEventGameForm.EventTimes t₁ τ₁ → W₂.toEventGameForm.EventTimes t₂ τ₂ →
    (∀ x, W₂.toEventGameForm.isTerminal x = true) → t₁ x₁ = t₂ x₂ →
    h ∈ H₁.relevant x₁ → μ h ∈ H₂.relevant x₂ →
    𝒟 (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂) →
    I.val (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) (Profile.par S₁ S₂ κ π₁ π₂)
        h (x₁, x₂, .fresh)
      = I.val W₁ H₁ π₁ h x₁ + I.val W₂ H₂ π₂ (μ h) x₂

/-- **(I6-Dr), (I6-D) for relevant humans**: `AxiomI6D` where `h` is relevant at `x₁` and `x₂`, and
`h'` at `x₁'` and `x₂'`.  Why this form: the laws of the record (`HumanModel.WF`) make `H.cond h a`
a policy only for relevant humans; for another mover it may charge actions outside the menu, whose
landings the laws of the form do not bind, and the capability before a wait is then not the
discounted capability after it, so that (I6-D) and the separable form contradict each other
(`FindingI6DGenEmpty`, `Trial/Power/Axioms/FirstIPVerdictZWait.lean`).
In a formula: if `I(x₂) < I(x₂')`, and `x₁`, `x₁'` wait the same duration `d ≥ 0` under nobody's
influence and then move to `x₂`, `x₂'` for sure, each lying in a goal of its own, then
`I(x₁) < I(x₁')`, for relevant humans.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `I`: individual power on the general layer (level I), the object the axiom constrains
* `𝒟`: the domain on the general layer on which the axiom is asked

The result is the proposition that `I` meets (I6-Dr) on `𝒟`. -/
def AxiomI6DGenRel (I : IPObject K) (𝒟 : GenDomain K) : Prop :=
  ∀ {S : GameSig} {Γ X : Type} [DecidableEq X] (W : WorldModel S X K)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (π : Profile S K) (h : S.M) (x₁ x₂ : X)
    {S' : GameSig} {Γ' X' : Type} [DecidableEq X'] (W' : WorldModel S' X' K)
    (H' : HumanModel S' (GoalSet Γ' Γ' X' K) Γ' X' K) (π' : Profile S' K) (h' : S'.M)
    (x₁' x₂' : X') (d : K),
    𝒟 W H π → 𝒟 W' H' π' → h ∈ H.relevant x₁ → h ∈ H.relevant x₂ → h' ∈ H'.relevant x₁' →
    h' ∈ H'.relevant x₂' → 0 ≤ d →
    W.toEventGameForm.WaitsThen x₁ x₂ d → W'.toEventGameForm.WaitsThen x₁' x₂' d →
    H.OwnGoalAt h x₁ → H'.OwnGoalAt h' x₁' →
    I.val W H π h x₂ < I.val W' H' π' h' x₂' →
    I.val W H π h x₁ < I.val W' H' π' h' x₁'

/-- **Proposition 2 in the world model with continuous time, for relevant humans, faithful pairs
and exact waits** (the repair of `FirstTheoremIPZRel` and `FirstTheoremIPZRelRec`, ruling 112): the
claim `FirstTheoremIPZRel` with (I7-Zf), (I7-Sf) and (I6-Dr) in place of (I7-Zr), (I7-Sr) and
(I6-D), on `coverageExactDomain` in place of `coverageDomain`, and without the named hypothesis Q3,
which is a theorem.

The claim has no parameters; inside it, for every `I`, every rate `ω > 0` and robot discount `dr`,
with `C = paperGAC (RuleFamily.paper dr (Discount.ofRate ω))` on `coverageExactDomain`: (a) the
separable form and (I7-Zf) give `IPPaperFormGenRel C I coverageExactDomain 0`; (b) the separable
form, (I7-Sf) and (I6-Dr) give the same.  Its conclusion is the conjunction of (a) and (b). -/
def FirstTheoremIPZFaithful : Prop :=
  ∀ (I : IPObject ℝ) (ω : ℝ) (dr : Discount ℝ), 0 < ω →
    let C := paperGAC (RuleFamily.paper dr (Discount.ofRate ω))
    (IPSeparableGen C I coverageExactDomain → AxiomI7ZGenFaithful I coverageExactDomain →
      IPPaperFormGenRel C I coverageExactDomain 0) ∧
    (IPSeparableGen C I coverageExactDomain → AxiomI7SGenFaithful I coverageExactDomain →
      AxiomI6DGenRel I coverageExactDomain → IPPaperFormGenRel C I coverageExactDomain 0)

end SafeAgents

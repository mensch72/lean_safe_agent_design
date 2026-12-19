import Trial.Mind.Belief
import Trial.Models.Humans
import SafeAgents.Metrics.Goals

/-!
# Trial: assistance games (plan task 2.4)

The specification is `notes/assistance.md`, Sections 1.1 to 1.3.  The file changes nothing in the
core and nothing in the other trial files.  The assistance value is a metric and the assisting
policy that maximises it is a candidate decision rule (ruling 46): the file states what holds of
them, never that either is preferred.

* **Utility goals in the common goal family** (ruling 21).  `UtilityMeaning` (reward, factor and
  the principal's own weight of every move), `GoalFamily.utility` (no volume); a record over
  utility goals has its laws `H.WF G id` unchanged.
* **The value of a utility goal.**  `utilValue` (a linear metric with the goal's own weights),
  its computing form `utilStaged` with `utilStaged_local` and `utilValue_eq_staged`; a reach goal
  is the special case below the start state (`utilValue_ofReach`, by `rfl`; `gac_eq_utilValue`).
* **The assistance value.**  `actualMeaning`, `assistValue`, `assistStaged`, `assistStaged_local`;
  after the draw it is the value of the drawn utility (`assistValue_eq_util`); at the start it is
  the defining equation with the single utilities at the landing states (`assistValue_start`).
* **The assistance game.**  `DrawsPrior`, `Assistance`, `Assistance.WF`.
* **The principal acts on its utility.**  `actualPolicy`, `SeenByBelieved`,
  `actualPolicy_readsInfo` (L11).
* **The belief.**  `utilBelief` (the image of the filter), `utilBelief_update` (`r`'s own policy
  is not read, no hypothesis of recall), `utilBelief_apply` (computing form),
  `IsPosterior.map`.  The two theorems that rest on the filter theorem of task 5.2 are in
  `AssistOpen.lean`.
* **The procedure at the filter.**  `beliefQ`, its computing form `filterQ` with
  `beliefQ_bayesFilter`, `bestOf`, `tieFirst`, `assistProc`.
* **Example over ℚ, by the kernel** (`Mind.TeaCoffee`): Section 1.3 of the specification.
-/

namespace SafeAgents

variable {S : GameSig} {X K D Γ : Type}

/-! ### Utility goals in the common goal family -/

/-- **the kind of meaning of a utility goal** (ruling 21): what every move adds to the utility,
the factor with which the value of its landing state passes on (`0` ends the accumulation), and
the principal's own discount weight of the move -/
structure UtilityMeaning (S : GameSig) (X K : Type) where
  /-- what the move adds to the utility -/
  reward : Move S X → K
  /-- the factor of the value of the landing state -/
  factor : Move S X → K
  /-- the principal's own weight of the move -/
  weight : Move S X → K

/-- **listed utility goals** as a goal family: no volume; the aim of a utility goal is the goal
itself -/
def GoalFamily.utility (goals : List Γ) (u : Γ → UtilityMeaning S X K) :
    GoalFamily Γ Γ (UtilityMeaning S X K) where
  carrier g := g ∈ goals
  meaning := u
  aims g := [g]

/-- a record over utility goals has its laws through the common type, which read no volume -/
example [Semiring K] [PartialOrder K] (G : EventGameForm S X K)
    (H : HumanModel S (GoalFamily Γ Γ (UtilityMeaning S X K)) Γ X K) : Prop := H.WF G id

namespace EventGameForm

/-! ### The value of a utility goal -/

section Utility

variable [Semiring K] (G : EventGameForm S X K D)

/-- **the value of one utility goal**: the expected discounted sum with the goal's own weights,
a linear metric (Section 5.4); `cont` is read at terminal states only -/
noncomputable def utilValue (σ : StatePolicy S X K) (u : UtilityMeaning S X K) (cont : X → K) :
    X → K :=
  G.linValue u.weight σ u.reward u.factor cont

/-- its computing form: contribution and factor scaled by the weight of the move -/
def utilStaged (σ : StatePolicy S X K) (u : UtilityMeaning S X K) (cont : X → K) :
    Staged G K K K :=
  Staged.linear G σ (fun m => u.weight m • u.reward m) (fun m => u.weight m * u.factor m) cont

theorem utilStaged_local (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (u : UtilityMeaning S X K)
    (cont : X → K) : (G.utilStaged σ u cont).Local :=
  Staged.linear_local G σ hσ _ _ cont

/-- the reach goal `g` as a utility goal: the hit indicator as reward, the accumulation ended by a
hit, the weight `w` -/
def utilOfReach (g : X → Bool) (w : Move S X → K) : UtilityMeaning S X K :=
  ⟨fun m => if G.hit g m then 1 else 0, fun m => if G.hit g m then 0 else 1, w⟩

/-- **a reach goal is the special case** (decision 6), below the start state: by definition -/
theorem utilValue_ofReach (σ : StatePolicy S X K) (g : X → Bool) (w : Move S X → K)
    (cont : X → K) : G.utilValue σ (G.utilOfReach g w) cont = G.gacBelow w σ g cont := rfl

/-- at a state outside the goal, GAC is the value of the reach goal as a utility goal; inside
the goal GAC is `1` by its indicator, which an additive utility has no counterpart of (question
C39) -/
theorem gac_eq_utilValue (σ : StatePolicy S X K) (g : X → Bool) (w : Move S X → K)
    (cont : X → K) (x : X) (hx : g x = false) :
    G.gac w σ g cont x = G.utilValue σ (G.utilOfReach g w) cont x := by
  simp [gac, hx, utilValue_ofReach]

end Utility

/-- the computing form computes the value (commutative scalars; `Staged.linear_value`) -/
theorem utilValue_eq_staged [CommSemiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (u : UtilityMeaning S X K) (cont : X → K) :
    (G.utilStaged σ u cont).value 0 = G.utilValue σ u cont :=
  Staged.linear_value G u.weight σ u.reward u.factor cont

/-! ### The assistance value -/

/-- **the per-move data of the actual utility**: every field of the meaning of the utility label
at the landing state of the move -/
def actualMeaning (U : Γ → UtilityMeaning S X K) (actual : X → Γ) : UtilityMeaning S X K :=
  ⟨fun m => (U (actual m.dst)).reward m, fun m => (U (actual m.dst)).factor m,
    fun m => (U (actual m.dst)).weight m⟩

section Assist

variable [Semiring K] (G : EventGameForm S X K D)

/-- **the assistance value** (plan Section 5.7): the expected discounted sum of the principal's
actual utility, with the principal's own discounting, which is part of the utility goal
(ruling 21) -/
noncomputable def assistValue (σ : StatePolicy S X K) (U : Γ → UtilityMeaning S X K)
    (actual : X → Γ) (cont : X → K) : X → K :=
  G.utilValue σ (actualMeaning U actual) cont

/-- its computing form -/
def assistStaged (σ : StatePolicy S X K) (U : Γ → UtilityMeaning S X K) (actual : X → Γ)
    (cont : X → K) : Staged G K K K :=
  G.utilStaged σ (actualMeaning U actual) cont

theorem assistStaged_local (σ : StatePolicy S X K) (hσ : σ.OnMenu G)
    (U : Γ → UtilityMeaning S X K) (actual : X → Γ) (cont : X → K) :
    (G.assistStaged σ U actual cont).Local :=
  G.utilStaged_local σ hσ _ cont

/-- **after the draw the assistance value is the value of the drawn utility**: at every state of
rank below that of `x₀`, if the utility label is a hypothesis drawn at `x₀` -/
theorem assistValue_eq_util (hG : G.RankLaw) {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    (U : Γ → UtilityMeaning S X K) {actual : X → Γ} {x₀ : X}
    (hθ : G.DrawsHypothesis x₀ actual) (cont : X → K) :
    ∀ x, G.rank x < G.rank x₀ →
      G.assistValue σ U actual cont x = G.utilValue σ (U (actual x)) cont x := by
  intro x
  induction' hn : G.rank x using Nat.strong_induction_on with n ih generalizing x
  intro hx
  unfold assistValue utilValue
  rw [G.linValue_eq hG _ σ hσ, G.linValue_eq hG _ σ hσ]
  congr 1
  simp only [moveLawAt, FinDist.expect_reweight]
  apply FinDist.expect_congr
  intro p hp hw
  obtain ⟨hsrc, hm, -⟩ := G.moveLaw_charges hσ ⟨p.2, hp, hw⟩
  have hne : p.1.src ≠ x₀ := fun h => by rw [h] at hsrc; subst hsrc; omega
  have hk := hθ.keep p.1 hm hne
  have hdst : actual p.1.dst = actual x := by rw [hk.2, hk.1, hsrc]
  have hr : G.rank p.1.dst < n := hn ▸ hsrc ▸ hG p.1 hm
  have ih' := ih (G.rank p.1.dst) hr p.1.dst rfl (hr.trans (hn ▸ hx))
  simp only [actualMeaning, assistValue, utilValue] at ih' ⊢
  rw [hdst, ih', hdst]

/-- **at the start**: the defining equation, with the value of the single utility drawn at each
landing state -/
theorem assistValue_start (hG : G.RankLaw) {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    (U : Γ → UtilityMeaning S X K) {actual : X → Γ} {x₀ : X}
    (hθ : G.DrawsHypothesis x₀ actual) (cont : X → K) :
    G.assistValue σ U actual cont x₀ = (if G.isTerminal x₀ then cont x₀ else 0)
      + (G.moveLawAt (actualMeaning U actual).weight σ x₀).expect fun m =>
          (U (actual m.dst)).reward m
            + (U (actual m.dst)).factor m • G.utilValue σ (U (actual m.dst)) cont m.dst := by
  unfold assistValue utilValue
  rw [G.linValue_eq hG _ σ hσ]
  congr 1
  simp only [moveLawAt, FinDist.expect_reweight]
  apply FinDist.expect_congr
  intro p hp hw
  obtain ⟨hsrc, hm, -⟩ := G.moveLaw_charges hσ ⟨p.2, hp, hw⟩
  have hr : G.rank p.1.dst < G.rank x₀ := hsrc ▸ hG p.1 hm
  have h := G.assistValue_eq_util hG hσ U hθ cont p.1.dst hr
  simp only [assistValue, utilValue, actualMeaning] at h ⊢
  rw [h]

end Assist

/-! ### The assistance game -/

/-- **the prior is drawn at `x₀`**: the law of the utility label at the landing of the move from
`x₀` is `prior` -/
def DrawsPrior [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (x₀ : X)
    (actual : X → Γ) (prior : FinDist K Γ) : Prop :=
  Meas.map actual (G.step σ x₀).toFinsupp = prior.toFinsupp

end EventGameForm

/-- **the data of an assistance game**: the principal, the AI player, the family of utility goals
and the prior over them (ruling 21: the prior belongs to the game, not to the record) -/
structure Assistance (S : GameSig) (X K Γ : Type) where
  /-- the principal, a believed player -/
  principal : S.M
  /-- the AI player, the modeller's own mover -/
  assistant : S.M
  /-- the utility goals the principal may have -/
  family : GoalFamily Γ Γ (UtilityMeaning S X K)
  /-- the prior over the utility labels -/
  prior : FinDist K Γ

/-- the laws of an assistance game: the prior is a probability with support in the carrier -/
structure Assistance.WF [Semiring K] [PartialOrder K] (A : Assistance S X K Γ) : Prop where
  prior_prob : A.prior.IsProb
  prior_carrier : ∀ g, A.prior.Charges g → A.family.carrier g

namespace EventGameForm

/-! ### The principal acts on its utility -/

/-- **the closed policy in which the believed players follow the record's behaviour given the
actual utility**, and the other movers follow `π` -/
def actualPolicy (G : EventGameForm S X K D) {F : Type} (H : HumanModel S F Γ X K)
    (π : Profile S K) (h : S.M) (actual : X → Γ) : StatePolicy S X K := fun e y =>
  G.closeWith H.own π (H.cond h (actual y)) e y

/-- the believed players' tuple of information states determines the utility label -/
def SeenByBelieved (G : EventGameForm S X K D) (own : S.M → Bool) (actual : X → Γ) : Prop :=
  ∀ y y', (∀ i, believed S own i = true → G.info i y = G.info i y') → actual y = actual y'

/-- **if the believed players see the utility, the principal's behaviour given its actual utility
reads their information** (L11): it is the lift of a joint policy -/
theorem actualPolicy_readsInfo (G : EventGameForm S X K D) {F : Type} (H : HumanModel S F Γ X K)
    (π : Profile S K) (h : S.M) {actual : X → Γ} (hs : G.SeenByBelieved H.own actual) :
    (G.actualPolicy H π h actual).ReadsInfo G (believed S H.own) := by
  intro e he y y' hyy
  simp only [actualPolicy, closeWith, he, ↓reduceIte]
  rw [hs y y' hyy]
  exact G.liftInfo_readsInfo _ _ e he y y' hyy

/-! ### The belief about the utility -/

section Belief

variable [Field K] (G : EventGameForm S X K D)

/-- **`r`'s belief about the utility** after its record: the image of the filter (decision 4) -/
noncomputable def utilBelief (σ : StatePolicy S X K) (r : S.M) (x₀ : X) (actual : X → Γ)
    (rec : Record S) (l : S.Label) : Meas K Γ :=
  G.credence σ r x₀ actual rec l

/-- **`r`'s own policy is not read** (question C19), with no hypothesis of recall -/
theorem utilBelief_update (σ σ' : StatePolicy S X K) (r : S.M) (x₀ : X) (actual : X → Γ)
    (rec : Record S) (l : S.Label) :
    G.utilBelief (σ.update r σ') r x₀ actual rec l = G.utilBelief σ r x₀ actual rec l := by
  simp only [utilBelief, credence, bayesFilter_update]

/-- the belief at a label, by the computing form (for the kernel) -/
theorem utilBelief_apply [DecidableEq Γ] (σ : StatePolicy S X K) (r : S.M) (x₀ : X)
    (actual : X → Γ) (rec : Record S) (l : S.Label) (g : Γ) :
    G.utilBelief σ r x₀ actual rec l g
      = ((G.fwdList σ r x₀ rec l).map actual).weight g / (G.fwdList σ r x₀ rec l).mass := by
  rw [utilBelief, credence, bayesFilter, belief, ← G.fwdList_toFinsupp, Meas.map,
    Finsupp.mapDomain_smul, Finsupp.smul_apply, smul_eq_mul, FinDist.mass_toFinsupp,
    ← Meas.map, ← FinDist.toFinsupp_map, FinDist.toFinsupp_apply, div_eq_inv_mul]

end Belief

/-- **the posterior property is kept under the image of a map** (product form, C34) -/
theorem IsPosterior.map [Semiring K] {α β : Type} {J b : Meas K α} (f : α → β)
    (h : IsPosterior J b) : IsPosterior (Meas.map f J) (Meas.map f b) := by
  classical
  intro z
  rw [Meas.mass_map]
  set s := b.support ∪ J.support
  have hb : (Meas.map f b) z = ∑ a ∈ s, Finsupp.single (f a) (b a) z := by
    rw [Meas.map, Finsupp.mapDomain, Finsupp.sum_apply,
      Finsupp.sum_of_support_subset b Finset.subset_union_left _ (fun _ _ => by simp)]
  have hJ : (Meas.map f J) z = ∑ a ∈ s, Finsupp.single (f a) (J a) z := by
    rw [Meas.map, Finsupp.mapDomain, Finsupp.sum_apply,
      Finsupp.sum_of_support_subset J Finset.subset_union_right _ (fun _ _ => by simp)]
  rw [hb, hJ, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [← h a]
  simp only [Finsupp.single_apply]
  split_ifs <;> simp

/-! ### The procedure at the filter -/

section Proc

/-- **`r`'s action value at a belief** (ruling 23): the mean, under the belief over pre-event
states, of the land stage of a staged recursion, with the pre-event state as source (exact when
the contributions do not read the source beyond the pre-event state; finding 3 of the
specification) -/
noncomputable def beliefQ [Semiring K] (G : EventGameForm S X K D) (T : Staged G K K K)
    (β : Meas K X) (e : S.E) (a : S.A) : K :=
  Meas.expect β fun y => T.land y e y a (T.value 0)

/-- its computing form at the filter of a record -/
def filterQ [Semiring K] [Div K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)
    (x₀ : X) (T : Staged G K K K) (rec : Record S) (l : S.Label) (a : S.A) : K :=
  (G.fwdList σ r x₀ rec l).expect (fun y => T.land y l.1 y a (T.value 0))
    / (G.fwdList σ r x₀ rec l).mass

/-- agreement of the computing form with the action value at the filter -/
theorem beliefQ_bayesFilter [Field K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (r : S.M) (x₀ : X) (T : Staged G K K K) (rec : Record S) (l : S.Label) (a : S.A) :
    G.beliefQ T (G.bayesFilter σ r x₀ rec l) l.1 a = G.filterQ σ r x₀ T rec l a := by
  rw [beliefQ, filterQ, bayesFilter, belief, ← G.fwdList_toFinsupp, Meas.expect_smul,
    FinDist.expect_toFinsupp, FinDist.mass_toFinsupp, smul_eq_mul, div_eq_inv_mul]

/-- the actions of largest value in a list, in listed order -/
def bestOf {α : Type} [LinearOrder K] (l : List α) (f : α → K) : List α :=
  l.filter fun a => l.all fun b => decide (f b ≤ f a)

/-- the tie rule "the first of the best" (D10) -/
def tieFirst {α : Type} [Zero K] [One K] : List α → FinDist K α
  | [] => FinDist.zero
  | a :: _ => FinDist.pure a

/-- **the procedure at the filter**: the weight of the tie rule `tie` on the actions of the menu
of largest action value at the filter of `r`'s record (a candidate decision rule; D10) -/
def assistProc [Semiring K] [Div K] [LinearOrder K] (G : EventGameForm S X K D)
    (tie : List S.A → FinDist K S.A) (σ : StatePolicy S X K) (r : S.M) (x₀ : X)
    (T : Staged G K K K) (rec : Record S) (l : S.Label) : FinDist K S.A :=
  tie (bestOf (S.menu l.1 l.2) (G.filterQ σ r x₀ T rec l))

end Proc

end EventGameForm

/-! ### Example over ℚ, by the kernel: tea or coffee (Section 1.3 of the specification) -/

namespace Mind

namespace TeaCoffee

open EventGameForm

inductive Mv | nature | h | r
  deriving DecidableEq

inductive Ev | draw | say | act | answer | bring
  deriving DecidableEq

/-- actions: chance's only action, the two drinks (said, answered or brought), asking -/
inductive Act | go | tea | coffee | ask
  deriving DecidableEq

/-- the signature: chance draws the utility; the principal `h` says a word and answers; the AI
player `r` brings a drink or asks, and after an answer brings the drink it is told -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := Fin 6 × Fin 3
  A := Act
  kind := fun
    | .nature => .chance
    | _ => .player
  owner := fun
    | .draw => .nature
    | .say => .h
    | .answer => .h
    | .act => .r
    | .bring => .r
  menu := fun
    | .draw, _ => [.go]
    | .say, _ => [.tea, .coffee]
    | .act, _ => [.tea, .coffee, .ask]
    | .answer, _ => [.tea, .coffee]
    | .bring, _ => [.go]

/-- states: the utility (0: not drawn, 1: tea, 2: coffee), the last word (0: none), the drink
delivered (0: none), the phase -/
abbrev St : Type := Fin 3 × Fin 3 × Fin 3 × Fin 6

/-- the drink an action names -/
def drinkOf : Act → Fin 3
  | .tea => 1
  | .coffee => 2
  | _ => 0

/-- the start state -/
def start : St := (0, 0, 0, 0)

/-- **the game**: `h` sees its utility, `r` sees the last word -/
def game : EventGameForm sig St ℚ where
  info := fun
    | .r, x => (x.2.2.2, x.2.1)
    | .h, x => (x.2.2.2, x.1)
    | .nature, _ => (0, 0)
  pre x :=
    if x.2.2.2 = 0 then (if x = start then ⟨[((.draw, x), 1)]⟩ else ⟨[]⟩)
    else if x.2.2.2 = 1 then ⟨[((.say, x), 1)]⟩
    else if x.2.2.2 = 2 then ⟨[((.act, x), 1)]⟩
    else if x.2.2.2 = 3 then ⟨[((.answer, x), 1)]⟩
    else if x.2.2.2 = 4 then ⟨[((.bring, x), 1)]⟩ else ⟨[]⟩
  land e x a := match e with
    | .draw => ⟨[((1, 0, 0, 1), 1 / 2), ((2, 0, 0, 1), 1 / 2)]⟩
    | .say => ⟨[((x.1, drinkOf a, 0, 2), 1)]⟩
    | .act => match a with
      | .tea => ⟨[((x.1, x.2.1, 1, 5), 1)]⟩
      | .coffee => ⟨[((x.1, x.2.1, 2, 5), 1)]⟩
      | _ => ⟨[((x.1, x.2.1, 0, 3), 1)]⟩
    | .answer => ⟨[((x.1, drinkOf a, 0, 4), 1)]⟩
    | .bring => ⟨[((x.1, x.2.1, x.2.1, 5), 1)]⟩
  hold _ := WaitLaw.none
  wp _ _ := false
  rank x := 5 - x.2.2.2.val

/-- **the utilities** "tea" (1) and "coffee" (2): the right drink delivered is worth 1; the
principal's own weight is `γt` or `γc` on every move but the draw -/
def util (γt γc : ℚ) (g : Fin 3) : UtilityMeaning sig St ℚ where
  reward m := if g ≠ 0 ∧ m.dst.2.2.1 = g then 1 else 0
  factor _ := 1
  weight m := if m.e = .draw then 1 else if g = 1 then γt else if g = 2 then γc else 1

/-- the actual utility label -/
def actual (x : St) : Fin 3 := x.1

/-- the principal's believed behaviour given its utility: the right word with probability 3/4,
a truthful answer -/
def hPol (g : Fin 3) : InfoPolicy sig ℚ := fun e _ => match e with
  | .say => if g = 1 then ⟨[(.tea, 3 / 4), (.coffee, 1 / 4)]⟩
      else ⟨[(.tea, 1 / 4), (.coffee, 3 / 4)]⟩
  | .answer => if g = 1 then FinDist.pure .tea else FinDist.pure .coffee
  | _ => FinDist.pure .go

/-- `r`'s pure policies: `a₁` after the word "tea", `a₂` after "coffee" -/
def rProf (a₁ a₂ : Act) : Profile sig ℚ := fun e b => match e with
  | .act => if b.2 = 1 then FinDist.pure a₁ else FinDist.pure a₂
  | _ => FinDist.pure .go

/-- the record of the modeller `r` about the principal, over utility goals -/
def H (γt γc : ℚ) :
    HumanModel sig (GoalFamily (Fin 3) (Fin 3) (UtilityMeaning sig St ℚ)) (Fin 3) St ℚ where
  own i := decide (i = .r)
  relevant _ := [.h]
  goals _ := GoalFamily.utility [1, 2] (util γt γc)
  cond _ g := hPol g
  joint := hPol 1

/-- the closed policy: the principal acts on its actual utility -/
def pol (a₁ a₂ : Act) : StatePolicy sig St ℚ :=
  game.actualPolicy (H 1 1) (rProf a₁ a₂) .h actual

/-- the assistance value of `r`'s pure policy, by the computing form -/
def value (γt γc : ℚ) (a₁ a₂ : Act) : ℚ :=
  (game.assistStaged (pol a₁ a₂) (util γt γc) actual fun _ => 0).value 0 start

/-- `r`'s nine pure policies -/
def choices : List (Act × Act) :=
  [Act.tea, .coffee, .ask].flatMap fun a => [Act.tea, .coffee, .ask].map fun b => (a, b)

/-- `r`'s labels after the words "tea" and "coffee" -/
abbrev lTea : sig.Label := (.act, (2, 1))
abbrev lCoffee : sig.Label := (.act, (2, 2))

/-! #### The laws of the example -/

theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- the utility is drawn at the start -/
theorem draws : game.DrawsHypothesis start actual where
  first p hp := by
    obtain ⟨w, hw, -⟩ := hp
    have hw' : (p, w) ∈ [((Ev.draw, start), (1 : ℚ))] := hw
    simp only [List.mem_singleton, Prod.mk.injEq] at hw'
    rw [hw'.1]
    exact Or.inl rfl
  keep m hm hne := by
    have key : ∀ x ∈ (Enum.elems : List St), ∀ m ∈ game.moves x, m.src ≠ start →
        actual m.y = actual m.src ∧ actual m.dst = actual m.y := by
      decide +kernel
    exact key m.src (Enum.complete _) m ((game.mem_moves m).2 hm) hne

/-- the principal sees its utility -/
theorem seen : game.SeenByBelieved (H 1 1).own actual := by
  intro y y' h
  have := h .h rfl
  simp only [game, Prod.mk.injEq] at this
  exact this.2

/-- the policies are legal at the draws -/
theorem pol_legal (a₁ a₂ : Act) (h₁ : a₁ ≠ .go) (h₂ : a₂ ≠ .go) :
    (pol a₁ a₂).LegalAtDraws game := by
  refine ⟨fun e y a ha => ?_, fun x p hp _ => ?_⟩
  · obtain ⟨w, hw, -⟩ := ha
    cases e <;> cases a <;> cases a₁ <;> cases a₂ <;>
      simp_all [pol, actualPolicy, closeWith, believed, H, hPol, rProf, liftInfo, menuAt,
        FinDist.pure] <;> split_ifs at hw <;> simp_all
  · obtain ⟨e, y⟩ := p
    cases e <;> simp only [pol, actualPolicy, closeWith, liftInfo, H, hPol, rProf] <;>
      split_ifs <;> first | exact FinDist.isProb_pure _ | decide +kernel

/-- the principal's believed behaviour is legal on the believed players -/
theorem hPol_legal (γt γc : ℚ) (g : Fin 3) : (hPol g).LegalOn game (H γt γc).believed where
  onMenu e he y a ha := by
    obtain ⟨w, hw, -⟩ := ha
    cases e <;> cases a <;> simp_all [liftInfo, hPol, menuAt, believed, H, FinDist.pure] <;>
      split_ifs at hw <;> simp_all
  prob x p _ _ _ := by
    obtain ⟨e, y⟩ := p
    cases e <;> simp only [liftInfo, hPol] <;> (try split_ifs) <;>
      first | exact FinDist.isProb_pure _ | decide +kernel

/-- **the laws of the record over utility goals** (`HumanModel.WF` through the common type, with
no volume read) -/
theorem H_wf (γt γc : ℚ) : (H γt γc).WF game id where
  own_player i hi := by cases i <;> simp_all [H]
  relevant_nodup _ := by simp [H]
  relevant_believed x i hi := by
    simp only [H, List.mem_singleton] at hi
    subst hi
    rfl
  joint_legal := hPol_legal γt γc 1
  cond_legal x i hi g hg a ha := by
    simp only [H, id, GoalFamily.utility, List.mem_singleton] at ha
    rw [ha]
    exact hPol_legal γt γc g

/-- the principal's behaviour given its actual utility is the lift of a joint policy (L11) -/
theorem pol_readsInfo (a₁ a₂ : Act) : (pol a₁ a₂).ReadsInfo game (believed sig (H 1 1).own) :=
  game.actualPolicy_readsInfo _ _ _ seen

/-- **the prior is drawn at the start**: 1/2 for each utility -/
theorem drawsPrior : game.DrawsPrior (pol .tea .ask) start actual ⟨[(1, 1 / 2), (2, 1 / 2)]⟩ := by
  rw [DrawsPrior, ← FinDist.toFinsupp_map]
  exact (FinDist.equivB_iff _ _).1 (by decide +kernel)

/-- the assistance game of the example -/
def assist : Assistance sig St ℚ (Fin 3) :=
  ⟨.h, .r, GoalFamily.utility [1, 2] (util (9 / 10) (1 / 2)), ⟨[(1, 1 / 2), (2, 1 / 2)]⟩⟩

theorem assist_wf : assist.WF where
  prior_prob := by decide +kernel
  prior_carrier g hg := by
    obtain ⟨w, hw, -⟩ := hg
    simp only [assist, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at hw
    rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [assist, GoalFamily.utility]

/-! #### The numbers of Section 1.3 -/

/-- the computing form gives the assistance value -/
theorem value_eq (γt γc : ℚ) (a₁ a₂ : Act) :
    value γt γc a₁ a₂ = game.assistValue (pol a₁ a₂) (util γt γc) actual (fun _ => 0) start :=
  congrFun (game.utilValue_eq_staged _ _ _) start

/-- **the belief after the word**: 3/4 for the utility the word names (`bayesFilter_apply`, through
the semiring forms) -/
theorem belief_after_word :
    game.utilBelief (pol .tea .ask) .r start actual [] lTea 1 = 3 / 4 ∧
      game.utilBelief (pol .tea .ask) .r start actual [] lCoffee 2 = 3 / 4 := by
  rw [utilBelief_apply, utilBelief_apply]
  decide +kernel

/-- **the statement `fwdMass_eq_recordJoint` holds here at every state** for the label after
"coffee" (empty record, so `r`'s own weight is 1; an instance checked against the list path law,
not a proof) -/
theorem fwd_eq_recordJoint_here : ∀ y : St,
    (game.fwdList (pol .tea .ask) .r start [] lCoffee).weight y
      = game.recordJoint .r (pol .tea .ask) start [] lCoffee y := by
  intro y
  rw [recordJoint_apply]
  revert y
  rw [← Enum.forall_mem]
  decide +kernel

/-- **the values at the start of `r`'s nine pure policies** (weights 9/10 and 1/2): the best is
"tea after 'tea', ask after 'coffee'", 1023/2500 -/
theorem values_nine : choices.map (fun p => value (9 / 10) (1 / 2) p.1 p.2) =
    [81 / 200, 159 / 400, 1023 / 2500, 53 / 400, 1 / 8, 1367 / 10000, 3551 / 10000, 869 / 2500,
      3593 / 10000] := by
  decide +kernel

/-- **the action values at the filter**, from `r`'s move on: after "coffee" 9/40 (tea), 3/8
(coffee), 69/250 (ask); after "tea" 27/40, 1/8, 289/500 -/
theorem q_values :
    [Act.tea, .coffee, .ask].map (game.filterQ (pol .tea .ask) .r start
        (game.assistStaged (pol .tea .ask) (util (9 / 10) (1 / 2)) actual fun _ => 0) []
        lCoffee) = [9 / 40, 3 / 8, 69 / 250] ∧
      [Act.tea, .coffee, .ask].map (game.filterQ (pol .tea .ask) .r start
        (game.assistStaged (pol .tea .ask) (util (9 / 10) (1 / 2)) actual fun _ => 0) []
        lTea) = [27 / 40, 1 / 8, 289 / 500] := by
  decide +kernel

/-- **the procedure at the filter follows the word** (tie rule: the first of the best), which is
worth 159/400 < 1023/2500 at the start (`values_nine`, second entry): question C40 -/
theorem proc_follows_word :
    (game.assistProc tieFirst (pol .tea .ask) .r start
        (game.assistStaged (pol .tea .ask) (util (9 / 10) (1 / 2)) actual fun _ => 0) []
        lTea).entries = [(.tea, 1)] ∧
      (game.assistProc tieFirst (pol .tea .ask) .r start
        (game.assistStaged (pol .tea .ask) (util (9 / 10) (1 / 2)) actual fun _ => 0) []
        lCoffee).entries = [(.coffee, 1)] := by
  decide +kernel

/-- **one weight 9/10 for both utilities**: the best policy is "always ask", 6561/10000 -/
theorem values_same : choices.map (fun p => value (9 / 10) (9 / 10) p.1 p.2) =
    [81 / 200, 243 / 400, 3159 / 5000, 81 / 400, 81 / 200, 4293 / 10000, 4293 / 10000,
      3159 / 5000, 6561 / 10000] := by
  decide +kernel

/-- with one weight the procedure at the filter agrees: it asks after either word -/
theorem proc_same :
    (game.assistProc tieFirst (pol .tea .ask) .r start
        (game.assistStaged (pol .tea .ask) (util (9 / 10) (9 / 10)) actual fun _ => 0) []
        lTea).entries = [(.ask, 1)] ∧
      (game.assistProc tieFirst (pol .tea .ask) .r start
        (game.assistStaged (pol .tea .ask) (util (9 / 10) (9 / 10)) actual fun _ => 0) []
        lCoffee).entries = [(.ask, 1)] := by
  decide +kernel

/-- **the state-wise optimum is a ceiling** (question D11): it reads the hidden utility -/
theorem ceiling :
    ((game.assistStaged (pol .tea .ask) (util (9 / 10) (1 / 2)) actual fun _ => 0).withChoice
      (fun i => decide (i = .r)) max).value 0 start = 53 / 100 := by
  decide +kernel

end TeaCoffee

end Mind

end SafeAgents

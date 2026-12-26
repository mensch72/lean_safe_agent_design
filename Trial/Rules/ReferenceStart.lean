import Trial.Rules.ReferenceWholeCont
import Trial.Rules.ReferenceWholeVersions

/-!
# Trial: Versions of the reference that read the long-term power at the start state

Two versions of ruling 118 (d) speak of a number that is set before the choice.

* **Level** (`stateLevel`): the number is a component of the state. In a whole model it is the field
  `Whole.level`. It reads no policy, so the rule is followed by backward induction in exactly one
  way (`whole_exactly_one`).
* **Start**: the number is read off the start state `s₀`: it is the long-term power `x = L(s₀)`
  under the policy that results. Two readings stand side by side:
  * `startRef P`: `x` is the reference at every state ("no decline compared with the start");
  * `startScale V P`: the reference is that of a version `V`, and the number `m₀` of the penalty is
    the margin at the start, `max (x − L_crit) m_min` (ruling 90's `m(s₀)`, kept above `m_min` like
    the other margin of the rule).

**What is circular in the second one.** At a given number `x` nothing is: the rule is followed by
backward induction in exactly one way, `p_x`. But the number must be the long-term power that this
policy gives at the start: `F(x) = x` with `F(x) = L(s₀)` under `p_x`. So there is one equation for
one number on the whole model, and every choice in the model enters it. `start_equation` says this
exactly, with `F` continuous and bounded; `start_exists`: hence there is a solution. Uniqueness
fails (`Trial/Rules/ReferenceStartDoor.lean`).

The versions `V` in `startScale` are the four whose reference is a continuous function of the data
(power only, soft maximum, soft mean, level). For `V = own` a solution of the equations at all
states together exists as well [by hand, with Brouwer's theorem, for finitely many reachable
states]; for the greatest solution the map `F` can jump, and existence is [open].

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions are
for review (plan rule 37).
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ A X : Type}

/-! ### Definitions -/

/-- **The numbers of the rule with another number `m₀`.**

* `P`: the numbers of the rule
* `m`: the new number in the place of `m₀`

The result is `P` with that number. -/
def Par.scaled (P : Par) (m : ℝ) : Par := { P with scale := m }

/-- **The situation with other levels.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `W`: the situation
* `v`: the new levels, one for each state

The result is `W` with these levels. -/
def Whole.withLevel (W : Whole n St Ar Ah Γ) (v : St → ℝ) : Whole n St Ar Ah Γ :=
  { W with level := v }

/-- **A rule that reads the long-term power at the start state.** The numbers of the rule and the
levels may depend on one number `x`; the robot follows the rule with these, and `x` is the long-term
power at the start state under the policy that results.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `V`: the version of the reference
* `num`: the numbers of the rule, given `x`
* `lev`: the levels of the states, given `x`
* `L`: the object of long-term power
* `W`: the situation
* `s₀`: the start state
* `p`: the behaviour
* `x`: the long-term power at the start state

The result is a proposition: `p` and `x` solve the rule. -/
def StartSolves [DecidableEq St] (V : Version Ar) (num : ℝ → Par) (lev : ℝ → St → ℝ)
    (L : RoundLPObject ℝ) (W : Whole n St Ar Ah Γ) (s₀ : St) (p : St → Ar → ℝ) (x : ℝ) : Prop :=
  Follows (familyRule V (num x)) L (W.withLevel (lev x)) p ∧
    L.val W.model (W.policy p) W.who s₀ = x

/-- **Start, as the reference**: at every state the reference is the long-term power at the start.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `P`: the numbers of the rule
* `L`, `W`, `s₀`, `p`, `x`: as in `StartSolves`

The result is a proposition. -/
def startRef [DecidableEq St] (P : Par) (L : RoundLPObject ℝ) (W : Whole n St Ar Ah Γ) (s₀ : St)
    (p : St → Ar → ℝ) (x : ℝ) : Prop :=
  StartSolves stateLevel (fun _ => P) (fun x _ => x) L W s₀ p x

/-- **Start, as the scale of the penalty**: the reference is that of the version `V`, and the number
`m₀` is the margin at the start, `max (x − L_crit) m_min`. Where the margin at the start is at least
`m_min`, this is ruling 90's `m(s₀)`. Without the lower bound a start state below `L_crit` would
give a negative penalty.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `V`: the version of the reference
* `P`: the numbers of the rule; its number `m₀` is not read
* `L`, `W`, `s₀`, `p`, `x`: as in `StartSolves`

The result is a proposition. -/
def startScale [DecidableEq St] (V : Version Ar) (P : Par) (L : RoundLPObject ℝ)
    (W : Whole n St Ar Ah Γ) (s₀ : St) (p : St → Ar → ℝ) (x : ℝ) : Prop :=
  StartSolves V (fun x => P.scaled (max (x - P.crit) P.floor)) (fun _ => W.level) L W s₀ p x

/-- **The assistance values depend continuously on the later choices.** Constant ones do
(`contAssist_const`); so does an expected utility.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `W`: the situation

The result is a proposition. -/
def Whole.ContAssist (W : Whole n St Ar Ah Γ) : Prop :=
  ∀ p : ℝ → St → Ar → ℝ, (∀ x, W.Behaviour (p x)) → ∀ s,
    (∀ s', W.model.rank s' < W.model.rank s → W.model.terminal s' = false →
      ∀ a, Continuous fun x => p x s' a) →
    ∀ a, Continuous fun x => W.assist (W.policy (p x)) s a

/-- **The versions whose reference is a continuous function of the data**: power only, soft maximum,
soft mean and level.

* `A`: the actions

The result is a set of versions. -/
def functionVersions (A : Type) : Set (Version A) :=
  {powerOnly, softMaxRef, softMeanRef, stateLevel}

/-! ### Families of choice points -/

/-- Constant assistance values depend continuously on the later choices.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `W`: the situation
* `q`: the assistance values
* `h`: the assistance values of `W` are `q`, whatever the policy

The result is `W.ContAssist`. -/
theorem contAssist_const {W : Whole n St Ar Ah Γ} {q : St → Ar → ℝ} (h : ∀ π, W.assist π = q) :
    W.ContAssist := fun p _ s _ a => by
  simp only [h]
  exact continuous_const

/-- **A continuous family of choice points** with one menu: the data on the menu are continuous in
the parameter, and so is the present function along every continuous family of laws.

* `A`, `X`: the actions and the parameters
* `[TopologicalSpace X]`: the topology of the parameters
* `l`: the menu
* `c`: a choice point for each parameter

The result is a proposition. -/
structure ContPoints [TopologicalSpace X] (l : List A) (c : X → ChoicePoint A) : Prop where
  /-- the menu is `l`

  * `A`, `X`, `[TopologicalSpace X]`, `l`, `c`, `self`: as in `ContPoints`, and the proof of it
  * `x`: the parameter -/
  menu : ∀ x, (c x).menu = l
  /-- the levels after the actions of the menu are continuous

  * `A`, `X`, `[TopologicalSpace X]`, `l`, `c`, `self`: as in `menu`
  * `a`: the action -/
  after : ∀ a ∈ l, Continuous fun x => (c x).after a
  /-- the assistance values of the actions of the menu are continuous

  * `A`, `X`, `[TopologicalSpace X]`, `l`, `c`, `self`: as in `menu`
  * `a`: the action -/
  assist : ∀ a ∈ l, Continuous fun x => (c x).assist a
  /-- the present function is continuous along families of laws

  * `A`, `X`, `[TopologicalSpace X]`, `l`, `c`, `self`: as in `menu`
  * `y`: a law on the menu for each parameter -/
  present : ∀ y : X → A → ℝ, (∀ x, y x ∈ lawsOn l) → (∀ a, Continuous fun x => y x a) →
    Continuous fun x => (c x).present (y x)
  /-- the levels that were set earlier are continuous

  * `A`, `X`, `[TopologicalSpace X]`, `l`, `c`, `self`: as in `menu` -/
  level : Continuous fun x => (c x).level

/-- The Boltzmann law is continuous in scores that are continuous on the menu.

* `A`, `X`, `[TopologicalSpace X]`: as in `ContPoints`
* `l`: the menu
* `hl`, `hn`: not empty, without repetitions
* `s`: the scores for each parameter
* `hs`: the scores of the actions of the menu are continuous
* `a`: the action

The result is the continuity of the probability of `a`. -/
theorem continuous_boltz [TopologicalSpace X] {l : List A} (hl : l ≠ []) (hn : l.Nodup)
    {s : X → A → ℝ} (hs : ∀ a ∈ l, Continuous fun x => s x a) (a : A) :
    Continuous fun x => (boltz l (s x)).toFinsupp a := by
  by_cases ha : a ∈ l
  · refine Continuous.congr ?_ fun x => (boltz_apply hn (s x) ha).symm
    exact (hs a ha).rexp.div (continuous_list_sum _ fun b hb => (hs b hb).rexp) fun x =>
      (sum_exp_pos hl _).ne'
  · exact continuous_const.congr fun x => (boltz_apply_out (s x) ha).symm

/-- **The law of the family is continuous in the parameter**, if the choice points, the reference
and the number `m₀` are.

* `A`, `X`, `[TopologicalSpace X]`, `l`, `c`: as in `ContPoints`
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `hl`, `hn`: the menu is not empty and has no repetitions
* `hc`: the family of choice points is continuous
* `m`, `r`: the number `m₀` and the reference, for each parameter
* `hm`, `hr`: they are continuous
* `a`: the action

The result is the continuity of the probability of `a`. -/
theorem continuous_family_law [TopologicalSpace X] {P : Par} (hP : P.Ok) {l : List A}
    (hl : l ≠ []) (hn : l.Nodup) {c : X → ChoicePoint A} (hc : ContPoints l c) {m r : X → ℝ}
    (hm : Continuous m) (hr : Continuous r) (a : A) :
    Continuous fun x => (P.scaled (m x)).law (c x) (r x) a := by
  have hw : Continuous fun x => P.weight (r x) := P.continuous_weight.comp hr
  have hB : Continuous fun x => P.betaL * m x / max (r x - P.crit) P.floor :=
    (continuous_const.mul hm).div ((hr.sub continuous_const).max continuous_const) fun _ =>
      (lt_max_of_lt_right hP.floor_pos).ne'
  have hs : ∀ b ∈ l, Continuous fun x => (P.scaled (m x)).score (r x) (r x) ((c x).data b) :=
    fun b hb => (((hw.mul continuous_const).mul (hc.assist b hb)).sub
      (hB.mul (continuous_const.max (hr.sub (hc.after b hb))))).add
        (((continuous_const.sub hw).mul continuous_const).mul (hc.after b hb))
  refine (continuous_boltz hl hn hs a).congr fun x => ?_
  rw [Par.law, actProb, rule_eq_uncapped (P.scaled (m x)) hP.beta_pos, hc.menu x]

/-- **The references of the four versions are continuous in the parameter.**

* `A`, `X`, `[TopologicalSpace X]`, `l`, `c`, `P`, `hP`, `hl`, `hn`, `hc`, `m`: as in
  `continuous_family_law`
* `V`: one of the four versions
* `hV`: that hypothesis

The result is a continuous function `ρ` such that the version allows at the parameter `x` the
reference `ρ x` and no other. -/
theorem functionVersions_ref [TopologicalSpace X] {P : Par} (hP : P.Ok) {l : List A} (hl : l ≠ [])
    (hn : l.Nodup) {c : X → ChoicePoint A} (hc : ContPoints l c) (m : X → ℝ) {V : Version A}
    (hV : V ∈ functionVersions A) :
    ∃ ρ : X → ℝ, Continuous ρ ∧ ∀ x r, V (P.scaled (m x)) (c x) r ↔ r = ρ x := by
  have hE : Continuous fun x => (l.map fun b => Real.exp (P.beta * (c x).after b)).sum :=
    continuous_list_sum _ fun b hb => (continuous_const.mul (hc.after b hb)).rexp
  have hE0 : ∀ x, (l.map fun b => Real.exp (P.beta * (c x).after b)).sum ≠ 0 := fun x =>
    (sum_exp_pos hl _).ne'
  rcases hV with rfl | rfl | rfl | rfl
  · refine ⟨fun x => (c x).present (powerChoice P (c x)), hc.present _ (fun x => ?_) fun a => ?_,
      fun _ _ => Iff.rfl⟩
    · have h := powerChoice_mem (c := ⟨l, (c x).after, (c x).assist, fun _ => 0, 0⟩) hP
        ⟨hl, hn, continuousOn_const⟩
      have e : powerChoice P (c x) =
          powerChoice P ⟨l, (c x).after, (c x).assist, fun _ => 0, 0⟩ := by
        unfold powerChoice
        rw [hc.menu x]
      exact e ▸ h
    · refine (continuous_boltz hl hn (s := fun x b => P.betaP * (c x).after b)
        (fun b hb => continuous_const.mul (hc.after b hb)) a).congr fun x => ?_
      unfold powerChoice
      rw [hc.menu x]
  · refine ⟨fun x => softMax P.beta l (c x).after, continuous_const.mul (hE.log hE0),
      fun x r => ?_⟩
    show r = softMax P.beta (c x).menu (c x).after ↔ _
    rw [hc.menu x]
  · refine ⟨fun x => softMean P.beta l (c x).after, continuous_const.mul
      ((hE.div_const _).log fun x => ?_), fun x r => ?_⟩
    · exact div_ne_zero (hE0 x) (Nat.cast_ne_zero.2 fun h => hl (List.length_eq_zero_iff.1 h))
    · show r = softMean P.beta (c x).menu (c x).after ↔ _
      rw [hc.menu x]
  · exact ⟨fun x => (c x).level, hc.level, fun _ _ => Iff.rfl⟩

end SafeAgents.Constrained

import Trial.Rules.HierPlay
import Trial.Rules.Losses
import Trial.Rules.ProposalPlus

/-!
# The proposed rule with further parts, on a hierarchy of models

The rule of `Trial/Rules/HierProposal.lean` with one further cost `extra(s,a)`, which may itself be
a sum (as `Trial/Rules/ProposalPlus.lean` in rounds):

    score(s,a) = the score of the rule − extra(s,a).

* If the further cost, the contribution to harm, the reference and the level read later choices
  only, exactly one behaviour follows the rule (`HierProposal.with_exactly_one`).
* If some action of every situation keeps everything, the expected sum of the further cost over a
  play is at most `k·C`, where `C` is the budget of a choice and `k` bounds the number of choices
  (`HierProposal.play_extra`).

**Several overseers.** Each of them has orders of their own, and the moves answer to them
(`HierOverseer`). What overseer `o` cannot prevent is `M_o`, and an action changes it by
`x_o = E[M_o(s') | s,a] − m_o(s)`. The three charges of `Trial/Rules/Losses.lean` are functions of
the list of these changes; so for each of them, and for every other function, exactly one behaviour
follows the rule (`HierProposal.overseers_exactly_one`). If each loss is charged for itself or only
the greatest one, what an overseer who counts cannot prevent stays bounded over a whole play
(`HierProposal.play_overseer`, `HierProposal.le_charges`). This asks that some action keeps
everything in every situation, that the levels are at most the present values, and that no
hand-over raises `M_o` on average.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Nothing is adopted.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

namespace HierProposal

variable {D : HierProposal H A Ar B Γ Θ ι St}

/-! ### A further cost -/

/-- **The contribution to harm with its strength, and a further cost.**

* `Ar`, `ι`, `St`: the robot's actions, the names of the models, the states of each model (implicit)
* `p`: the policy
* `s`: the start
* `a`: an action of the robot
* `b`: the strengths
* `harm`, `extra`: the contribution to harm and the further cost, for a policy, a situation and an
  action

The result is their sum. -/
def plusCost (b : Strengths) (harm extra : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ := b.harm * harm p s a + extra p s a

variable (D)

/-- **A policy obeys the proposed rule with a further cost.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `D`: the data
* `b`: how strongly each part counts
* `κ`, `ε`: the exponent and the floor for what the overseer cannot prevent
* `harm`: the contribution to harm
* `extra`: the further cost
* `r`, `m`: the reference for long-term power and the level of the overseer
* `p`: the policy

The result is a proposition. -/
def ObeysWith [Fintype H] (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm extra : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ)
    (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) : Prop :=
  D.Obeys b.plus κ ε (plusCost b harm extra) r m p

variable {D}

/-- the score with a further cost is the score of the rule less the cost.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `D`, `b`, `κ`, `ε`, `harm`, `extra`, `r`, `m`, `p`: as in `ObeysWith`
* `s`, `a`: the situation and the action

The result is the equation. -/
theorem score_plusCost [Fintype H] (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm extra : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ)
    (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) :
    (D.theRule b.plus κ ε (plusCost b harm extra) r m).score p s a =
      (D.theRule b κ ε harm r m).score p s a - extra p s a := by
  show b.alpha * D.assist p s a - b.aspire * max 0 (D.enough s - D.reach p s a) -
        1 * (b.harm * harm p s a + extra p s a) - b.power (r p s) * max 0 (r p s - D.hier.Q p s a) -
        b.steer * max 0 (D.unpreventedAfter κ ε p s a - m p s) =
      b.alpha * D.assist p s a - b.aspire * max 0 (D.enough s - D.reach p s a) -
        b.harm * harm p s a - b.power (r p s) * max 0 (r p s - D.hier.Q p s a) -
        b.steer * max 0 (D.unpreventedAfter κ ε p s a - m p s) - extra p s a
  ring

/-- **Exactly one behaviour follows the rule with a further cost**, if the references and all costs
read later choices only.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `D`, `hD`: the data and their laws
* `b`, `κ`, `ε`: as in `ObeysWith`
* `harm`, `hh`, `extra`, `hx`: the contribution to harm, the further cost, and what they read
* `r`, `hr`, `m`, `hm`: the reference and the level of the overseer, and what they read

The result is a policy that obeys the rule, and every other one agrees with it wherever the robot
chooses. -/
theorem with_exactly_one [Fintype H] (hD : D.Ok) (b : Strengths) (κ : ℕ) (ε : ℝ)
    {harm extra : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hh : D.hier.LaterOnly harm)
    (hx : D.hier.LaterOnly extra) {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    (hr : D.hier.LaterOnly fun p s _ => r p s) (hm : D.hier.LaterOnly fun p s _ => m p s) :
    ∃ p, D.ObeysWith b κ ε harm extra r m p ∧
      ∀ p', D.ObeysWith b κ ε harm extra r m p' → ∀ s, D.hier.Moves s → p' s = p s :=
  obeys_exactly_one hD b.plus κ ε (fun p p' hp hp' s hs hl a ha => by
    show b.harm * harm p s a + extra p s a = b.harm * harm p' s a + extra p' s a
    rw [hh p p' hp hp' s hs hl a ha, hx p p' hp hp' s hs hl a ha]) hr hm

/-- **A part of the contribution to harm, over a whole play**: if some action keeps everything in
every situation, a number per choice that costs at least `K` a unit adds up to at most `k·C/K`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `D`: the data of the rule on the hierarchy (implicit)
* `hD`, `hS`: the laws of the data and the signs of the metric
* `b`, `hα`, `hG`, `hb`, `hs'`, `hR`: the strengths, none of them negative
* `κ`, `ε`, `harm`, `r`, `m`, `p`, `hp`: a policy that obeys the rule
* `U`, `hU`, `n`, `hn`, `h`: some action of every situation keeps everything
* `K`, `hK`, `y`, `hy`: a number per choice, and what a unit of it costs at least
* `k`, `hk`: a bound of the number of choices
* `s`: the start

The result is the inequality with `C = α U + log n`. -/
theorem play_part [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {b : Strengths} (hα : 0 ≤ b.alpha)
    (hG : 0 ≤ b.aspire) (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer) (hR : 0 ≤ b.harm) {κ : ℕ}
    {ε : ℝ} {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ}
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : D.Obeys b κ ε harm r m p) {U : ℝ} (hU : 0 ≤ U) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε harm r m p U n s a) {K : ℝ} (hK : 0 < K)
    {y : Sit ι St → Ar → ℝ}
    (hy : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, K * y s a ≤ b.harm * harm p s a)
    {k : Sit ι St → ℕ} (hk : D.hier.Choices k) (s : Sit ι St) :
    D.hier.playSum y p s ≤ k s * (b.alpha * U + Real.log n) / K := by
  have hq : D.hier.Laws p := fun s hs => (hp s hs).1
  have hc := play_cost hD hS hα hR hp hU hn h hk s
  have h1 := OpenHier.playSum_mono hD.hier hS hq (ℓ := fun s a => K * y s a + 0 * 0)
    (ℓ' := D.cost b κ ε harm r m p) (fun s hs a ha => by
      have h2 := mul_nonneg (hb (r p s)) (le_max_left 0 (r p s - D.hier.Q p s a))
      have h3 := mul_nonneg hG (le_max_left 0 (D.enough s - D.reach p s a))
      have h4 := mul_nonneg hs' (le_max_left 0 (D.unpreventedAfter κ ε p s a - m p s))
      have h5 := hy s hs a ha
      rw [cost]
      linarith) s
  rw [OpenHier.playSum_lin hD.hier _ (fun _ _ => 0), zero_mul, add_zero] at h1
  rw [le_div_iff₀ hK]
  linarith

/-- **A part of the further cost, over a whole play.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `D`: the data of the rule on the hierarchy (implicit)
* `hD`, `hS`, `b`, `hα`, `hG`, `hb`, `hs'`, `hR`, `κ`, `ε`, `r`, `m`, `U`, `hU`, `n`, `hn`, `k`,
  `hk`, `s`: as in `play_part`
* `harm`, `hh`, `extra`: the contribution to harm, never negative, and the further cost
* `p`, `hp`, `h`: a policy that obeys the rule with the further cost; some action of every situation
  keeps everything, the two costs together
* `K`, `hK`, `y`, `hy`: a number per choice, and what a unit of it costs at least

The result is the inequality with `C = α U + log n`. -/
theorem play_extra [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {b : Strengths} (hα : 0 ≤ b.alpha)
    (hG : 0 ≤ b.aspire) (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer) (hR : 0 ≤ b.harm) {κ : ℕ}
    {ε : ℝ} {harm extra : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ}
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hh : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, 0 ≤ harm p s a)
    (hp : D.ObeysWith b κ ε harm extra r m p) {U : ℝ} (hU : 0 ≤ U) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε (plusCost b harm extra) r m p U n s a) {K : ℝ}
    (hK : 0 < K) {y : Sit ι St → Ar → ℝ}
    (hy : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, K * y s a ≤ extra p s a)
    {k : Sit ι St → ℕ} (hk : D.hier.Choices k) (s : Sit ι St) :
    D.hier.playSum y p s ≤ k s * (b.alpha * U + Real.log n) / K :=
  play_part (b := b.plus) hD hS hα hG hb hs' zero_le_one hp hU hn h hK (fun s hs a ha => by
    show K * y s a ≤ 1 * (b.harm * harm p s a + extra p s a)
    linarith [hy s hs a ha, mul_nonneg hR (hh s hs a ha)]) hk s

end HierProposal

/-! ### Several overseers -/

/-- **What one of several overseers can do.**

* `Ar`, `B`, `ι`, `St`: the robot's actions, the orders, the models and their states -/
structure HierOverseer (Ar B ι : Type) (St : ι → Type) where
  /-- what this overseer can do in each state -/
  orders : (i : ι) → St i → List B
  /-- the law of the duration and the landing of a move, if this overseer does the given thing -/
  ordered : (i : ι) → St i → Ar → B → Meas ℝ (ℝ × St i)

namespace HierProposal

variable (D : HierProposal H A Ar B Γ Θ ι St)

/-- **The data for one of several overseers.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the common data; what they say on the overseer is not used
* `W`: the overseer

The result is the data with this overseer. -/
def watchedBy (W : HierOverseer Ar B ι St) : HierProposal H A Ar B Γ Θ ι St :=
  { D with
    orders := W.orders
    ordered := W.ordered }

/-- **What an action takes from one overseer**: `x_o(s,a) = E[M_o(s') | s,a] − m_o(s)`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `W`: the common data and the overseer
* `κ`, `ε`: the exponent and the floor
* `m`: the level of this overseer, for a policy and a situation
* `p`, `s`, `a`: the policy, the situation and the action

The result is a real number; a positive one is a loss. -/
noncomputable def overseerLoss (W : HierOverseer Ar B ι St) (κ : ℕ) (ε : ℝ)
    (m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  (D.watchedBy W).unpreventedAfter κ ε p s a - m p s

variable {D}

/-- the data with another overseer obey the same laws.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `hD`, `W`: the common data, their laws, and the overseer

The result is `Ok`. -/
theorem watchedBy_ok (hD : D.Ok) (W : HierOverseer Ar B ι St) : (D.watchedBy W).Ok where
  hier := hD.hier
  given := hD.given
  aim := hD.aim

/-- **With several overseers exactly one behaviour follows the rule**, whatever function of their
losses the robot is charged with.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `O`: the overseers
* `D`, `hD`: the common data and their laws
* `W`: what each of them can do
* `C`: the charge, a function of the list of losses, such as `eachLoss b`, `greatestLoss b` or
  `netLoss b`
* `b`, `κ`, `ε`, `harm`, `hh`: as in `with_exactly_one`
* `r`, `hr`, `m`, `hm`: the reference, and a level for each overseer; all read later choices only
* `m₀`, `hm₀`: the level for the overseer of the data; with the strength 0 this part counts nothing

The result is a policy that obeys the rule, and every other one agrees with it wherever the robot
chooses. -/
theorem overseers_exactly_one {O : Type} [Fintype H] (hD : D.Ok) (W : O → HierOverseer Ar B ι St)
    (C : (O → ℝ) → ℝ) (b : Strengths) (κ : ℕ) (ε : ℝ)
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hh : D.hier.LaterOnly harm)
    {r m₀ : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {m : O → (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    (hr : D.hier.LaterOnly fun p s _ => r p s) (hm₀ : D.hier.LaterOnly fun p s _ => m₀ p s)
    (hm : ∀ o, D.hier.LaterOnly fun p s _ => m o p s) :
    ∃ p, D.ObeysWith b κ ε harm (fun p s a => C fun o => D.overseerLoss (W o) κ ε (m o) p s a)
        r m₀ p ∧
      ∀ p', D.ObeysWith b κ ε harm (fun p s a => C fun o => D.overseerLoss (W o) κ ε (m o) p s a)
        r m₀ p' → ∀ s, D.hier.Moves s → p' s = p s :=
  with_exactly_one hD b κ ε hh (fun p p' hp hp' s hs hl a ha => congrArg C (funext fun o =>
    congrArg₂ (· - ·)
      (unpreventedAfter_later (watchedBy_ok hD (W o)) κ ε p p' hp hp' s hs hl a ha)
      (hm o p p' hp hp' s hs hl a ha))) hr hm₀

/-- **Two charges that are at least the loss of each person times their factor**: each loss for
itself, and only the greatest one.

* `[Fintype O]`: `O` is finite
* `O`: the persons
* `w`, `hw`: the factors, not negative
* `x`, `o`: the list of changes and a person

The result is both inequalities; `play_overseer` asks for one of them. -/
theorem le_charges {O : Type} [Fintype O] {w : O → ℝ} (hw : ∀ o, 0 ≤ w o) (x : O → ℝ) (o : O) :
    w o * x o ≤ eachLoss w x ∧ w o * x o ≤ greatestLoss w x := by
  have h := mul_le_mul_of_nonneg_left (le_max_right 0 (x o)) (hw o)
  exact ⟨h.trans (Finset.single_le_sum (f := fun o => w o * max 0 (x o))
    (fun o _ => mul_nonneg (hw o) (le_max_left _ _)) (Finset.mem_univ o)),
    h.trans (le_greatestLoss w x o)⟩

/-- **What an overseer cannot prevent stays bounded over a whole play**, if the charge is at least
their loss times a factor `K > 0`: so with each loss charged for itself, and with only the greatest
one.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `D`: the data of the rule on the hierarchy (implicit)
* `hD`, `hS`, `b`, `hα`, `hG`, `hb`, `hs'`, `hR`, `κ`, `ε`, `harm`, `hh`, `r`, `m₀`, `U`, `hU`, `n`,
  `hn`, `k`, `hk`: as in `play_extra`
* `extra`, `p`, `hp`, `h`: the charge, and a policy that obeys the rule; some action of every
  situation keeps everything
* `W`: the overseer
* `K`, `hK`, `hy`: what a unit of this overseer's loss costs at least; the loss is counted from the
  present value
* `hand`: no hand-over raises on average what the overseer cannot prevent
* `s`: the start

The result: at the end the overseer's `M_o` is on average at most `M_o(s) + k·C/K`. -/
theorem play_overseer [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {b : Strengths}
    (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire) (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer)
    (hR : 0 ≤ b.harm) {κ : ℕ} {ε : ℝ} {harm extra : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ}
    {r m₀ : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hh : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, 0 ≤ harm p s a)
    (hp : D.ObeysWith b κ ε harm extra r m₀ p) {U : ℝ} (hU : 0 ≤ U) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε (plusCost b harm extra) r m₀ p U n s a)
    (W : HierOverseer Ar B ι St) {K : ℝ} (hK : 0 < K)
    (hy : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, K * D.overseerLoss W κ ε
      (fun p => (D.watchedBy W).unprevented κ ε p) p s a ≤ extra p s a)
    (hand : ∀ s μ, D.hier.base.hand s = some μ →
      Meas.expect μ ((D.watchedBy W).unprevented κ ε p) ≤ (D.watchedBy W).unprevented κ ε p s)
    {k : Sit ι St → ℕ} (hk : D.hier.Choices k) (s : Sit ι St) :
    D.hier.endMean ((D.watchedBy W).unprevented κ ε p) p s ≤
      (D.watchedBy W).unprevented κ ε p s + k s * (b.alpha * U + Real.log n) / K :=
  (play_steer (watchedBy_ok hD W) hS (fun s hs => (hp s hs).1) hand s).trans
    (add_le_add le_rfl (play_extra hD hS hα hG hb hs' hR hh hp hU hn h hK hy hk s))

end HierProposal

end SafeAgents

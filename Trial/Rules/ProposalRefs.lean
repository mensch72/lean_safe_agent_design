import Trial.Rules.ProposalLocal
import Trial.Rules.ReferenceWholeVersions

/-!
# Versions of the two references in the proposed rule (trial)

The proposed rule of `Trial/Rules/Proposal.lean` compares two quantities with a level that is
handed in: the long-term human power after an action with the reference `r(s)`, and what the
overseer cannot prevent after an action with the level `m(s)`. This file lists versions of both,
side by side; none is chosen (ruling 118).

* **The reference `r(s)`**: the own value `L(s)` (`refOwn`); any function of the choice point
  (`refOf`), with the versions "power only", "soft maximum" and "soft mean" of
  `Trial/Rules/ReferenceVersions.lean`; a level held by the state (`refLevel_later`).
* **The level `m(s)`**: the own value `M(s)`, which is `v.steer` itself; the least value of
  `E[M(s')|s,a]` over the menu (`capLeast`); a level held by the state.

The own values read the present choice, the others read later choices only (`refOf_later`,
`capLeast_later`). `measures_fit`: the measures of the project, the paper's metric with `ρ = 1`,
the deficit of the overseer and both readings of the contribution to harm, read what the induction
needs. `shortfall_eq_infDist` relates the part for the present goal to sets of aspired values.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions are
for review (plan rule 37).
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmin_congr)

variable {n : ℕ} {St Ar Ah Γ Θ A : Type}

/-- **Well enough is a distance to a set.** The part of the score for the present goal counts the
shortfall `(y − g)⁺`. It is the distance of the capability `g` from the set `[y, ∞)` of the values
that are enough. So the simple reading "at least `y`" is an aspiration that is given by a set of
values, as in `Trial/Aspiration/SetValued.lean`, for one number.

* `y`: the value that is enough
* `g`: the capability after an action

The result is the equation. -/
theorem shortfall_eq_infDist (y g : ℝ) : max 0 (y - g) = Metric.infDist g (Set.Ici y) := by
  refine le_antisymm ((Metric.le_infDist Set.nonempty_Ici).2 fun z hz => ?_) ?_
  · have h : y ≤ z := hz
    rw [Real.dist_eq]
    exact max_le (abs_nonneg _) (by linarith [neg_abs_le (g - z)])
  · rcases le_total y g with h | h
    · rw [Metric.infDist_zero_of_mem (Set.mem_Ici.2 h)]
      exact le_max_left _ _
    · refine (Metric.infDist_le_dist_of_mem (Set.mem_Ici.2 le_rfl)).trans ?_
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
      exact le_max_right _ _

/-- **The own reference**, `r(s) = L(s)`: the long-term human power at the state under the whole
policy, the present choice included.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `D`: the data
* `L`: the measure of long-term power
* `π`: the robot's policy
* `s`: the state

The result is a real number. -/
def Proposal.refOwn (D : Proposal n St Ar Ah Γ Θ) (L : RoundLPObject ℝ) (π : St → FinDist ℝ Ar)
    (s : St) : ℝ := L.val D.model π D.who s

/-- **A reference read off the choice point**: a function `f` of the menu, of the long-term power
after each action, and of the long-term power as a function of the present law. Examples:
`fun c => c.present (powerChoice P c)` (power only), `fun c => softMax β c.menu c.after` (soft
maximum), `fun c => softMean β c.menu c.after` (soft mean).

* `[DecidableEq St]`: equality in `St` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `D`: the data
* `L`: the measure of long-term power
* `f`: the function of the choice point
* `π`: the robot's policy
* `s`: the state

The result is a real number. -/
noncomputable def Proposal.refOf [DecidableEq St] (D : Proposal n St Ar Ah Γ Θ)
    (L : RoundLPObject ℝ) (f : ChoicePoint Ar → ℝ) (π : St → FinDist ℝ Ar) (s : St) : ℝ :=
  f (roundPoint D.model L D.who π (fun _ => 0) 0 s)

/-- **The least level**: the least expected value, over the actions of the menu, of what the
overseer cannot prevent after the action. Then every action that raises it above that is restrained.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `D`: the data
* `M`: the measure of what the overseer cannot prevent
* `π`: the robot's policy; only the later choices are read
* `s`: the state

The result is a real number. -/
noncomputable def Proposal.capLeast (D : Proposal n St Ar Ah Γ Θ)
    (M : (St → FinDist ℝ Ar) → St → ℝ) (π : St → FinDist ℝ Ar) (s : St) : ℝ :=
  lmin (D.after (M π) s) (D.model.robotMenu s)

/-- A level held by the state reads no choice.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `x`: the level at each state

The result is that it reads later choices only. -/
theorem refLevel_later (D : Proposal n St Ar Ah Γ Θ) (x : St → ℝ) : D.Later fun _ s => x s :=
  fun _ _ _ _ _ _ _ => rfl

/-- **A reference read off the choice point reads later choices only**, if it gives one value on two
choice points with the same data.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`, `hD`: the data and their laws
* `L`, `hL`: a measure of long-term power that fits the induction
* `f`, `hf`: the function of the choice point, and this property

The result is that the reference reads later choices only. -/
theorem refOf_later [DecidableEq St] {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    {L : RoundLPObject ℝ} (hL : LPFits L) {f : ChoicePoint Ar → ℝ}
    (hf : ∀ c c' : ChoicePoint Ar, c.Ok → c.Same c' → f c' = f c) : D.Later (D.refOf L f) := by
  intro π π' hπ hπ' s hs h
  have hA : Adm (roundDomain ℝ) D.model π := ⟨hD.wf, hπ⟩
  have hA' : Adm (roundDomain ℝ) D.model π' := ⟨hD.wf, hπ'⟩
  refine (hf (roundPoint D.model L D.who π (fun _ => 0) 0 s)
    (roundPoint D.model L D.who π' (fun _ => 0) 0 s) (hL.ok hA hD.nodup hD.ne_nil _ _ hs)
    ⟨rfl, fun a ha => ?_, fun _ _ => rfl, fun x hx => ?_, rfl⟩).symm
  · exact Proposal.after_reads hD hs ha fun s' hs' => (hL.reads hA hA' hD.nodup hD.ne_nil s'
      (h s' hs') fun s'' h' => h s'' (h'.trans hs')).symm
  · refine (hL.reads (choiceAt_adm hA s hx) (choiceAt_adm hA' s hx) hD.nodup hD.ne_nil s ?_
      fun s' h' => ?_).symm
    · show Function.update _ _ _ s = Function.update _ _ _ s
      rw [Function.update_self, Function.update_self]
    · rw [choiceAt_of_rank_lt _ _ _ _ _ h', choiceAt_of_rank_lt _ _ _ _ _ h', h s' h']

/-- The three references of the note that are computed from the choice point give one value on two
choice points with the same data.

* `A`: the actions
* `P`, `hP`: the numbers of the rule, with their signs
* `β`: the constant of the soft maximum and of the soft mean
* `c`, `c'`, `hc`, `h`: two choice points with the same data, the first one obeys its laws

The result is this for power only, for the soft maximum and for the soft mean. -/
theorem refs_same {P : Par} (hP : P.Ok) (β : ℝ) {c c' : ChoicePoint A} (hc : c.Ok)
    (h : c.Same c') : c'.present (powerChoice P c') = c.present (powerChoice P c) ∧
      softMax β c'.menu c'.after = softMax β c.menu c.after ∧
      softMean β c'.menu c'.after = softMean β c.menu c.after := by
  have hl : (c'.menu.map fun b => Real.exp (β * c'.after b)) =
      c.menu.map fun b => Real.exp (β * c.after b) := by
    rw [h.menu]
    exact List.map_congr_left fun b hb => by rw [h.after b hb]
  refine ⟨?_, ?_, ?_⟩
  · rw [powerChoice_same P h, h.present _ (powerChoice_mem hP hc)]
  · rw [softMax, softMax, hl]
  · rw [softMean, softMean, hl, h.menu]

/-- **The least level reads later choices only.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `v`, `hv`: the versions, and what their measures read

The result is that `D.capLeast v.steer` reads later choices only. -/
theorem capLeast_later {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok) {v : Versions St Ar}
    (hv : v.Fits D) : D.Later (D.capLeast v.steer) := fun π π' hπ hπ' _ hs h =>
  lmin_congr _ fun _ ha => Proposal.after_reads hD hs ha fun s' hs' =>
    hv.steer π π' hπ hπ' s' fun s'' h' => h s'' (h'.elim (fun e => e.trans hs') fun e => e ▸ hs')

/-- **The measures of the project fit the induction.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `v`: the versions
* `hL`: the measure of long-term power fits the induction, for example `paperLP_fits`
* `κ`, `ε`, `hM`: what the overseer cannot prevent is measured by the deficit
* `hh`: the contribution to harm is one of the two readings

The result is `v.Fits D`. -/
theorem measures_fit {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok) {v : Versions St Ar}
    (hL : LPFits v.lp) {κ : ℕ} {ε : ℝ} (hM : v.steer = D.unprevented κ ε)
    (hh : v.harm = D.harmLeast ∨ v.harm = D.harmGiven) : v.Fits D where
  lp := hL
  steer _ _ _ _ _ h := by rw [hM]; exact Proposal.unprevented_reads κ ε h
  harm _ _ _ _ _ hs h _ ha := by
    rcases hh with e | e
    · rw [e]
      rfl
    · rw [e]
      exact Proposal.harmGiven_reads hD hs ha h

end SafeAgents.Constrained

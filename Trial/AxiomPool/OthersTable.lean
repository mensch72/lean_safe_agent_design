import Trial.AxiomPool.OthersNeeded

/-!
# The table of verdicts: four readings, fifteen axioms

What can a person reach while others act, too? Four readings, and which axiom holds for which one.
"Belief" is `believed β` for any belief `β` (`OthersBelief.lean`), "seen" is `shown`, "secret" is
`hidden`, "seeing" is `seeing` (`OthersReadings.lean`).

| axiom | belief | seen | secret | seeing |
|---|---|---|---|---|
| `AxiomSure`: a sure chance counts as it is | yes | yes | yes | yes |
| `AxiomRise`: higher chances never lower the number | yes | yes | yes | yes |
| `AxiomOwn`: fewer own options never help | yes | yes | yes | yes |
| `AxiomOthers`: fewer options of the others never hurt | no | yes | yes | yes |
| `AxiomList`: names and repetitions do not matter | no | yes | yes | yes |
| `AxiomOwnLots`: own lots add nothing new | yes | no | yes | yes |
| `AxiomOthersLots`: lots of the others add nothing new | no | yes | yes | no |
| `AxiomShown`: one own option is enough | yes | yes | no | no |
| `AxiomSeeing`: one option of the others is enough | (*) | no | no | yes |
| `AxiomOneLot`: one own lot is enough | yes | yes | yes | no |
| `AxiomCertain`: known chances mix as chances do | yes | yes | yes | yes |
| `AxiomHedge`: a coin between two goals does not hurt | yes | yes | yes | yes |
| `AxiomAdds`: chances of exclusive goals add up | yes | no | no | no |
| `AxiomCountsSure`: what can be made sure of is counted | yes | no | yes | yes |
| `AxiomAtOnce`: both sides get their numbers at once | no | yes | yes | no |

(*) exactly if the belief is certain of one option on each list (`believed_seeing_iff`).

Where the entries are proved: *belief*: `believed_axioms`, `believed_verdicts`,
`believed_seeing_iff`, `believed_countsSure`, `believed_not_atOnce`; *seen*: `shown_axioms`,
`shown_verdicts`, `shown_atOnce`, `atOnce_needed`; *secret*: `hidden_axioms`, `hidden_verdicts`,
`hidden_family`, `atOnce_iff`; *seeing*: `seeing_axioms`, `seeing_verdicts`, `seeing_countsSure`,
`seeing_not_atOnce`.
-/

namespace SafeAgents.Others

open Finset

/-- if fewer options of the others never hurt, then names and repetitions in their list do not
matter: each of two such lists arises from the other one by leaving out entries.

* `f`: the reading (implicit)
* `h`: `AxiomOthers f`

The result: `f` has `AxiomList`. -/
theorem list_of_others {f : Reading} (h : AxiomOthers f) : AxiomList f := by
  intro A B B' _ _ _ _ _ _ j M hj hM
  obtain ⟨s, hs⟩ := hj.hasRightInverse
  apply le_antisymm
  · have := h A B' B s (fun a b => M a (j b)) (hM.sub id j)
    simpa only [hs _] using this
  · exact h A B B' j M hM

/-- in matching pennies one single option, taken alone, makes nothing sure.

* `a`: an option of the person

The result: the sure chance is 0. -/
theorem pennies_row (a : Bool) : hidden Unit Bool (fun _ => pennies a) = 0 := by
  obtain ⟨h1, b, e⟩ := sureHidden_row (pennies a)
  change sureHidden (fun _ : Unit => pennies a) = 0
  apply le_antisymm
  · refine (h1 (!a)).trans_eq ?_
    cases a <;> simp [pennies]
  · rw [e]
    exact (pennies_chances a b).1

/-- with one own option it does not matter whether the person is seen by the others.

* `B`: the options of the others (implicit)
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `r`: a row: the chance of the goal for each option of the others

The result is an equation. -/
theorem shown_row {B : Type} [Fintype B] [Nonempty B] (r : B → ℝ) :
    shown Unit B (fun _ => r) = hidden Unit B fun _ => r := by
  obtain ⟨h1, b, e⟩ := sureHidden_row r
  change sureShown (fun _ : Unit => r) = sureHidden fun _ : Unit => r
  refine le_antisymm (sureShown_le_hidden _).1 ?_
  exact le_sureShown () h1

/-- **verdicts for the sure chance with secret lots**, beside those in `hidden_axioms`,
`hidden_family` and `atOnce_iff`.

The result: the six statements about `hidden`. -/
theorem hidden_verdicts : AxiomOwn hidden ∧ AxiomOthers hidden ∧ AxiomList hidden ∧
    ¬ AxiomShown hidden ∧ ¬ AxiomSeeing hidden ∧ ¬ AxiomAdds hidden := by
  have h := others_of_lots hidden_axioms.2.2.2
  refine ⟨own_of_lots hidden_axioms.2.2.1, h, list_of_others h, fun g => ?_, fun g => ?_,
    not_adds_of_others hidden_axioms.1 h⟩
  · obtain ⟨a, e⟩ := g Bool Bool pennies pennies_chances
    rw [pennies_row a] at e
    change sureHidden pennies ≤ 0 at e
    rw [pennies_values.2.1] at e
    norm_num at e
  · obtain ⟨b, e⟩ := g Bool Bool pennies pennies_chances
    have : hidden Bool Unit (fun a _ => pennies a b) = 1 := by
      change sureHidden (fun (a : Bool) (_ : Unit) => pennies a b) = 1
      classical
      refine sureHidden_eq (point_law b) isLaw_unit (fun _ => ?_) fun a => ?_
      · simp [ownMix, Pi.single_apply, pennies]
      · simpa [otherMix] using (pennies_chances a b).2
    rw [this] at e
    change 1 ≤ sureHidden pennies at e
    rw [pennies_values.2.1] at e
    norm_num at e

/-- **verdicts for the sure chance when seen**, beside those in `shown_axioms`, `shown_atOnce` and
`atOnce_needed`.

The result: the eight statements about `shown`. -/
theorem shown_verdicts : AxiomOthersLots shown ∧ AxiomList shown ∧ AxiomOneLot shown ∧
    AxiomCertain shown ∧ AxiomHedge shown ∧ ¬ AxiomOwnLots shown ∧ ¬ AxiomSeeing shown ∧
      ¬ AxiomAdds shown := by
  classical
  obtain ⟨g1, g2, g3, g4, g5⟩ := shown_axioms
  have lots : AxiomOthersLots shown := fun A B B' _ _ _ _ _ _ y M _ hy => by
    obtain ⟨⟨a, ha⟩, _⟩ := sureShown_spec M
    exact le_sureShown a fun b' => le_mean (hy b') ha
  refine ⟨lots, list_of_others g4, fun A B _ _ _ _ M _ => ?_, fun B _ _ r t c hr h0 h1 h2 h3 => ?_,
    fun B _ _ r r' t hr hr' h0 h1 => ?_, fun h => ?_, fun h => ?_, not_adds_of_others g1 g4⟩
  · obtain ⟨⟨a, ha⟩, _⟩ := sureShown_spec M
    refine ⟨Pi.single a 1, point_law a, le_sureShown () fun b => ?_⟩
    have : ownMix (Pi.single a 1) M = M a := funext fun b => by simp [ownMix, Pi.single_apply]
    rw [this]
    exact ha b
  · rw [shown_row, shown_row]
    exact hidden_family.2.1 B r t c hr h0 h1 h2 h3
  · rw [shown_row, shown_row, shown_row]
    exact hidden_family.2.2 B r r' t hr hr' h0 h1
  · have e := (hidden_iff shown).1 ⟨g1, g2, h, lots⟩ Bool Bool pennies pennies_chances
    change sureShown pennies = sureHidden pennies at e
    rw [pennies_values.1, pennies_values.2.1] at e
    norm_num at e
  · have e := (seeing_iff shown).1 ⟨g1, g2, g3, g4, h⟩ Bool Bool pennies pennies_chances
    change sureShown pennies = sureSeeing pennies at e
    rw [pennies_values.1, pennies_values.2.2] at e
    norm_num at e

/-- **verdicts for the sure chance when seeing**, beside those in `seeing_axioms`,
`seeing_countsSure` and `seeing_not_atOnce`.

The result: the eight statements about `seeing`. -/
theorem seeing_verdicts : AxiomOwnLots seeing ∧ AxiomList seeing ∧ AxiomCertain seeing ∧
    AxiomHedge seeing ∧ ¬ AxiomOthersLots seeing ∧ ¬ AxiomShown seeing ∧ ¬ AxiomOneLot seeing ∧
      ¬ AxiomAdds seeing := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := seeing_axioms
  have lots : AxiomOwnLots seeing := fun A A' B _ _ _ _ _ _ x M _ hx => by
    obtain ⟨b, hb⟩ := (sureSeeing_spec M).1
    exact sureSeeing_le b fun a => mean_le (hx a) hb
  refine ⟨lots, list_of_others g4, fun B _ _ r t c hr h0 h1 h2 h3 => ?_,
    fun B _ _ r r' t hr hr' h0 h1 => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    not_adds_of_others g1 g4⟩
  · rw [seeing_row, seeing_row]
    exact hidden_family.2.1 B r t c hr h0 h1 h2 h3
  · rw [seeing_row, seeing_row, seeing_row]
    exact hidden_family.2.2 B r r' t hr hr' h0 h1
  · have e := (hidden_iff seeing).1 ⟨g1, g2, lots, h⟩ Bool Bool pennies pennies_chances
    change sureSeeing pennies = sureHidden pennies at e
    rw [pennies_values.2.2, pennies_values.2.1] at e
    norm_num at e
  · have e := (shown_iff seeing).1 ⟨g1, g2, g3, g4, h⟩ Bool Bool pennies pennies_chances
    change sureSeeing pennies = sureShown pennies at e
    rw [pennies_values.1, pennies_values.2.2] at e
    norm_num at e
  · obtain ⟨x, hx, g⟩ := h Bool Bool pennies pennies_chances
    rw [seeing_row] at g
    have g' := g.trans (hidden_axioms.2.2.1 Bool Unit Bool (fun _ => x) pennies pennies_chances
      fun _ => hx)
    change sureSeeing pennies ≤ sureHidden pennies at g'
    rw [pennies_values.2.2, pennies_values.2.1] at g'
    norm_num at g'

/-- **verdicts for a belief about the others**, beside those in `believed_axioms`,
`believed_countsSure` and `believed_not_atOnce`.

* `β`: the belief about the others (implicit)
* `hβ`: `β.Ok`

The result: the seven statements about `believed β`. -/
theorem believed_verdicts {β : Belief} (hβ : β.Ok) : AxiomOwnLots (believed β) ∧
    AxiomOneLot (believed β) ∧ AxiomCertain (believed β) ∧ AxiomHedge (believed β) ∧
      ¬ AxiomOthers (believed β) ∧ ¬ AxiomOthersLots (believed β) ∧ ¬ AxiomList (believed β) := by
  obtain ⟨g1, g2, g3, g4⟩ := bestMean_family fun B _ _ => (hβ B).2
  obtain ⟨s, -, -, -, ad⟩ := believed_axioms hβ
  exact ⟨g1, g2, g3, g4, fun h => not_adds_of_others s h ad,
    fun h => not_adds_of_others s (others_of_lots h) ad, fun h => not_adds_of_list s h ad⟩

/-- for a reading with a belief one option of the others is enough to prevent all that they can
prevent exactly if on each list the belief is certain of one option.

* `β`: the belief about the others (implicit)
* `hβ`: `β.Ok`

The result is an equivalence. -/
theorem believed_seeing_iff {β : Belief} (hβ : β.Ok) : AxiomSeeing (believed β) ↔
    ∀ (B : Type) [Fintype B] [Nonempty B], ∃ b, β B b = 1 := by
  classical
  constructor
  · intro h B _ _
    have hM : Chances fun b b' : B => if b' = b then (1 : ℝ) else 0 := fun b b' => by
      dsimp only
      split_ifs <;> norm_num
    obtain ⟨b, e⟩ := h B B _ hM
    obtain ⟨a, g⟩ := (bestMean_spec (β B) fun b b' : B => if b' = b then (1 : ℝ) else 0).2
    refine ⟨a, le_antisymm ?_ ?_⟩
    · exact (single_le_sum (fun i _ => (hβ B).1 i) (mem_univ a)).trans_eq (hβ B).2
    · have one : 1 ≤ believed β B Unit fun a _ => if b = a then (1 : ℝ) else 0 := by
        refine (hβ Unit).2.ge.trans (le_trans (le_of_eq ?_) ((bestMean_spec (β Unit) _).1 b))
        refine sum_congr rfl fun u _ => ?_
        change β Unit u = β Unit u * if b = b then 1 else 0
        rw [ite_eq_left rfl, mul_one]
      refine (one.trans e).trans (g.le.trans (le_of_eq ?_))
      simp [otherMix]
  · intro h A B _ _ _ _ M _
    obtain ⟨b, e⟩ := h B
    refine ⟨b, ?_⟩
    have z : ∀ b', b' ≠ b → β B b' = 0 := fun b' hb => by
      have := (hβ B).2
      rw [← add_sum_erase _ _ (mem_univ b), e] at this
      have s0 : ∑ i ∈ univ.erase b, β B i = 0 := by linarith
      exact (sum_eq_zero_iff_of_nonneg fun i _ => (hβ B).1 i).1 s0 b' (mem_erase.2 ⟨hb, mem_univ _⟩)
    obtain ⟨a, g⟩ := (bestMean_spec (β Unit) fun (a : A) (_ : Unit) => M a b).2
    refine g.trans_le (le_trans (le_of_eq ?_) ((bestMean_spec (β B) M).1 a))
    rw [otherMix, otherMix, ← sum_mul, (hβ Unit).2, one_mul, sum_eq_single b
      (fun b' _ hb => by rw [z b' hb, zero_mul]) (fun h => absurd (mem_univ b) h), e, one_mul]

end SafeAgents.Others

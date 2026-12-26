import Trial.AxiomPool.RoundsPlans

/-!
# The pool of axioms: how the person would act (trial, for review)

A metric may read, besides the goals and the options, **how the person would act for each goal**: a
probability for each option (`BehaviourMetric`). The note's metric does not read it
(`noteBehaviour`); its form that counts the attained degrees in place of the greatest ones does
(`aimedPower`).

* `AxiomOnlyOptions`: **power depends only on what the person could do, not on how it would act.**
  The weaker reading `AxiomGoodAim`: any two behaviours that aim well at every goal give the same
  power.
* `AxiomPairing`: **if the person, when it aims at one goal, acts as it would for another, power
  does not change.** The weaker reading `AxiomRenameGoals`: the goals change names together with
  their volumes, their degrees and the behaviour.
* `AxiomMoreRational`: **if the person aims more rationally, power does not fall.** To aim more
  rationally is to attain no goal worse. So it is for one round if the person chooses softly, with
  probabilities proportional to `e^(β Q)`, and `β` grows (`softMean_mono`).

**Verdicts**

| Axiom | the note's metric | the form that reads behaviour | fails for |
|---|---|---|---|
| `AxiomOnlyOptions` | holds | fails for `ζ ≠ 0` | that form |
| `AxiomGoodAim` | holds | holds | the chance to act twice in the same way |
| `AxiomPairing` | holds | fails for `ζ ≠ 0` | that form |
| `AxiomRenameGoals` | holds | holds | the capability for one named goal |
| `AxiomMoreRational` | holds | holds for `ζ > 0` | the chance to act twice in the same way |

**Over several rounds a soft person can attain a goal worse although `β` grows**
(`softValue_falls`): with a small `β` it takes a chance of 3/4, as it knows that it will miss
the one right door among many; with a greater one it is tempted by the hall, and still misses the
door half of the time.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `BehaviourMetric`, `attained`, `AimsWell`, `soft`, `Tree.softValue`, the axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Pool

/-! ### Metrics that read behaviour -/

section
variable {Ω : Type} [Fintype Ω]

omit [Fintype Ω] in
/-- **a metric that may read how the person would act**: a function of the goals, the menu, and a
probability for each goal and option.

* `Ω`: the outcomes -/
def BehaviourMetric (Ω : Type) : Type 1 :=
  ∀ (G : Goals Ω) (M : Menu Ω), (G.Goal → M.Opt → ℝ) → ℝ

omit [Fintype Ω] in
/-- **a behaviour**: for each goal a probability law on the options.

* `Ω`: the outcomes, finitely many (implicit)
* `G`: the goals
* `M`: the menu
* `α`: the probability of each option for each goal

The result is a proposition. -/
def IsBehaviour (G : Goals Ω) (M : Menu Ω) (α : G.Goal → M.Opt → ℝ) : Prop :=
  ∀ g, (∀ i, 0 ≤ α g i) ∧ ∑ i, α g i = 1

/-- **the mean degree to which the person attains a goal** when it aims at it.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `G`: the goals
* `M`: the menu
* `α`: the behaviour
* `g`: the goal

The result is a real number. -/
noncomputable def attained (G : Goals Ω) (M : Menu Ω) (α : G.Goal → M.Opt → ℝ) (g : G.Goal) : ℝ :=
  ∑ i, α g i * ∑ ω, M.law i ω * G.util g ω

/-- **the person aims well**: for each goal it takes only options that are best for it.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `G`: the goals
* `M`: the menu
* `α`: the behaviour

The result is a proposition. -/
def AimsWell (G : Goals Ω) (M : Menu Ω) (α : G.Goal → M.Opt → ℝ) : Prop := IsBehaviour G M α ∧
  ∀ g i, α g i ≠ 0 → ∑ ω, M.law i ω * G.util g ω = M.best (G.util g)

/-- **the note's metric as a metric of this kind**: it takes the greatest means and does not read
the behaviour.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent -/
noncomputable def noteBehaviour (ζ : ℝ) : BehaviourMetric Ω := fun G M _ => goalPower ζ G M

/-- **the form of the note's metric that reads behaviour**: the attained degrees stand in place of
the greatest ones.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent -/
noncomputable def aimedPower (ζ : ℝ) : BehaviourMetric Ω := fun G M α =>
  1 / ζ * Real.logb 2 (aimedCount ζ G M α)

omit [Fintype Ω] in
/-- **the chance to act twice in the same way** when one aims twice at the same goal, summed over
the goals.

* `Ω`: the outcomes, finitely many (implicit) -/
noncomputable def sameActTwice : BehaviourMetric Ω := fun _ _ α => ∑ g, ∑ i, α g i ^ 2

/-- **Power depends only on what the person could do, not on how it would act.**

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `X`: the metric

The axiom quantifies over the goals `G`, the menu `M` and two behaviours. The result is a
proposition. -/
def AxiomOnlyOptions (X : BehaviourMetric Ω) : Prop := ∀ (G : Goals Ω) (M : Menu Ω)
  (α β : G.Goal → M.Opt → ℝ), G.Ok → G.HasSure → M.Ok → IsBehaviour G M α → IsBehaviour G M β →
    X G M α = X G M β

/-- **Any two behaviours that aim well at every goal give the same power.**

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `X`: the metric

The axiom quantifies over the goals `G`, the menu `M` and two behaviours. The result is a
proposition. -/
def AxiomGoodAim (X : BehaviourMetric Ω) : Prop := ∀ (G : Goals Ω) (M : Menu Ω)
  (α β : G.Goal → M.Opt → ℝ), G.Ok → G.HasSure → M.Ok → AimsWell G M α → AimsWell G M β →
    X G M α = X G M β

/-- **If the person, when it aims at one goal, acts as it would for another, power does not
change.**

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `X`: the metric

The axiom quantifies over the goals `G`, the menu `M`, a behaviour `α`, and a permutation `σ` that
says for which goal the person acts instead. The result is a proposition. -/
def AxiomPairing (X : BehaviourMetric Ω) : Prop := ∀ (G : Goals Ω) (M : Menu Ω)
  (α : G.Goal → M.Opt → ℝ) (σ : Equiv.Perm G.Goal), G.Ok → G.HasSure → M.Ok → IsBehaviour G M α →
    X G M (fun g => α (σ g)) = X G M α

/-- **If the person aims more rationally, power does not fall.** To aim more rationally is to attain
no goal worse.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `X`: the metric

The axiom quantifies over the goals `G`, the menu `M` and two behaviours, of which the second is the
more rational one. The result is a proposition. -/
def AxiomMoreRational (X : BehaviourMetric Ω) : Prop := ∀ (G : Goals Ω) (M : Menu Ω)
  (α β : G.Goal → M.Opt → ℝ), G.Ok → G.HasSure → M.Ok → IsBehaviour G M α → IsBehaviour G M β →
    (∀ g, attained G M α g ≤ attained G M β g) → X G M α ≤ X G M β

/-- **The names of the goals do not matter**: the goals may change them together with their volumes,
their degrees and the behaviour.

* `[Fintype Ω]`, `[Fintype Γ]`: `Ω` is finite; `Γ` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `Γ`: the names, finitely many
* `X`: the metric, a function of the volumes, the degrees, the menu and the behaviour

The axiom quantifies over these and a permutation `σ` of the names. The result is a proposition. -/
def AxiomRenameGoals (Γ : Type) [Fintype Γ]
    (X : (Γ → ℝ) → (Γ → Ω → ℝ) → (M : Menu Ω) → (Γ → M.Opt → ℝ) → ℝ) : Prop :=
  ∀ (v : Γ → ℝ) (u : Γ → Ω → ℝ) (M : Menu Ω) (α : Γ → M.Opt → ℝ) (σ : Equiv.Perm Γ), M.Ok →
    X (fun g => v (σ g)) (fun g => u (σ g)) M (fun g => α (σ g)) = X v u M α

/-- **the note's metric meets the four axioms**, as it does not read behaviour.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent

The result is the conjunction of the axioms. -/
theorem note_behaviour (ζ : ℝ) : AxiomOnlyOptions (noteBehaviour (Ω := Ω) ζ) ∧
    AxiomGoodAim (noteBehaviour (Ω := Ω) ζ) ∧ AxiomPairing (noteBehaviour (Ω := Ω) ζ) ∧
      AxiomMoreRational (noteBehaviour (Ω := Ω) ζ) :=
  ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ _ _ _ => le_rfl⟩

/-- **the names of the goals do not matter for the note's metric, nor for its form that reads
behaviour.**

* `[Fintype Ω]`, `[Fintype Γ]`: `Ω` is finite; `Γ` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `Γ`: the names, finitely many
* `ζ`: the exponent

The result is the pair of the two properties. -/
theorem note_renameGoals (Γ : Type) [Fintype Γ] (ζ : ℝ) :
    AxiomRenameGoals (Ω := Ω) Γ (fun v u M α => noteBehaviour ζ ⟨Γ, v, u⟩ M α) ∧
      AxiomRenameGoals (Ω := Ω) Γ fun v u M α => aimedPower ζ ⟨Γ, v, u⟩ M α :=
  ⟨fun v u M _ σ _ => congrArg (fun x => 1 / ζ * Real.logb 2 x)
      (Equiv.sum_comp σ fun g => v g ^ (1 - ζ) * M.best (u g) ^ ζ),
    fun v u M α σ _ => congrArg (fun x => 1 / ζ * Real.logb 2 x) (Equiv.sum_comp σ fun g =>
      v g ^ (1 - ζ) * (∑ i, α g i * ∑ ω, M.law i ω * u g ω) ^ ζ)⟩

/-- **for one who aims well the form that reads behaviour is the note's metric.**

* `[Fintype Ω]`: `Ω` is finite
* `h`: `Pool.AimsWell G M α`
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent
* `G`: the goals
* `M`: the menu
* `α`: the behaviour, with `h`: the person aims well

The result is the equation. -/
theorem aimedPower_eq (ζ : ℝ) {G : Goals Ω} {M : Menu Ω} {α : G.Goal → M.Opt → ℝ}
    (h : AimsWell G M α) : aimedPower ζ G M α = goalPower ζ G M := by
  have e : ∀ g, attained G M α g = M.best (G.util g) := fun g => by
    have h1 : ∀ i, α g i * ∑ ω, M.law i ω * G.util g ω = α g i * M.best (G.util g) := fun i => by
      by_cases h0 : α g i = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [h.2 g i h0]
    rw [attained, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, (h.1 g).2, one_mul]
  exact congrArg (fun x => 1 / ζ * Real.logb 2 x) (Finset.sum_congr rfl fun g _ =>
    congrArg (fun x => G.vol g ^ (1 - ζ) * x ^ ζ) (e g))

/-- **the form that reads behaviour meets the axiom for persons who aim well, and with a positive
exponent the axiom of rationality.**

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent

The result is the pair of the two properties. -/
theorem aimedPower_verdicts (ζ : ℝ) : AxiomGoodAim (aimedPower (Ω := Ω) ζ) ∧
    (0 < ζ → AxiomMoreRational (aimedPower (Ω := Ω) ζ)) := by
  refine ⟨fun G M α β _ _ _ ha hb => (aimedPower_eq ζ ha).trans (aimedPower_eq ζ hb).symm,
    fun hζ G M α β hG hs hM ha hb h => ?_⟩
  have n : ∀ g, 0 ≤ attained G M α g := fun g => Finset.sum_nonneg fun i _ =>
    mul_nonneg ((ha g).1 i) (Finset.sum_nonneg fun ω _ => mul_nonneg ((hM i).1 ω) (hG.2 g ω).1)
  have hp : 0 < aimedCount ζ G M α := by
    obtain ⟨g, hg⟩ := hs
    have h1 : attained G M α g = 1 := by simp only [attained, hg, mul_one, (hM _).2, (ha g).2]
    refine Finset.sum_pos' (fun g _ => mul_nonneg (Real.rpow_nonneg (hG.1 g).le _)
      (Real.rpow_nonneg (n g) _)) ⟨g, Finset.mem_univ g, mul_pos
        (Real.rpow_pos_of_pos (hG.1 g) _) (Real.rpow_pos_of_pos (one_pos.trans_le h1.symm.le) _)⟩
  have hle : aimedCount ζ G M α ≤ aimedCount ζ G M β := Finset.sum_le_sum fun g _ =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (n g) (h g) hζ.le) (Real.rpow_nonneg (hG.1 g).le _)
  exact mul_le_mul_of_nonneg_left ((Real.logb_le_logb one_lt_two hp (hp.trans_le hle)).2 hle)
    (one_div_pos.2 hζ).le

end

/-! ### Metrics that fail -/

/-- **the form that reads behaviour fails the axioms of the options and of the pairing** for every
exponent but 0: two rooms, each with its door. Who goes to the room it aims at has the count 3; who
goes to the other one attains only to stay, and has the count 1.

* `hζ`: `ζ ≠ 0`
* `ζ`: the exponent, with `hζ`: not 0

The result is the conjunction of the two negations. -/
theorem not_aimed_pairing {ζ : ℝ} (hζ : ζ ≠ 0) : ¬ AxiomPairing (aimedPower (Ω := Bool) ζ) ∧
    ¬ AxiomOnlyOptions (aimedPower (Ω := Bool) ζ) := by
  classical
  let G : Goals Bool := stepGoals (fun _ => 1) fun _ => 1
  have hG : G.Ok := stepGoals_ok (fun _ => one_pos) fun _ => ⟨zero_le_one, le_rfl⟩
  have hs : G.HasSure := ⟨none, fun _ => rfl⟩
  let aim : (Option Bool → Bool) → G.Goal → (doors Bool).Opt → ℝ := fun f g =>
    fun (i : Bool) => if i = f g then 1 else 0
  have ha : ∀ f, IsBehaviour G (doors Bool) (aim f) := fun f g =>
    ⟨fun i => by dsimp only [aim]; split_ifs <;> norm_num, by
      show ∑ i : Bool, (if i = f g then (1 : ℝ) else 0) = 1
      simp⟩
  have c : ∀ f, aimedCount ζ G (doors Bool) (aim f)
      = 1 + ((if f (some true) = true then (1 : ℝ) else 0) ^ ζ
        + (if f (some false) = false then (1 : ℝ) else 0) ^ ζ) := fun f => by
    have e : ∀ g : Option Bool, ∑ i : Bool, (if i = f g then (1 : ℝ) else 0)
        * ∑ ω : Bool, (doors Bool).law i ω * G.util g ω = G.util g (f g) := fun g => by
      simp [doors]
    have e2 : aimedCount ζ G (doors Bool) (aim f)
        = ∑ g : Option Bool, (g.elim 1 fun _ => 1 : ℝ) ^ (1 - ζ) * G.util g (f g) ^ ζ := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← e g]
      rfl
    rw [e2, Fintype.sum_option, Fintype.sum_bool]
    simp [G, stepGoals]
  have h1 : aimedPower ζ G (doors Bool) (aim fun g => g.getD true) = 1 / ζ * Real.logb 2 3 := by
    rw [aimedPower, c]
    norm_num
  have h2 : aimedPower ζ G (doors Bool) (aim fun g => !(g.getD true)) = 0 := by
    rw [aimedPower, c]
    simp [Real.zero_rpow hζ]
  have h3 : 1 / ζ * Real.logb 2 3 ≠ 0 := mul_ne_zero (one_div_ne_zero hζ)
    (Real.logb_pos one_lt_two (by norm_num)).ne'
  have k := (doors_spec Bool).1
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have h := H G (doors Bool) (aim fun g => g.getD true)
      (Equiv.swap (some true) (some false) : Equiv.Perm (Option Bool)) hG hs k (ha _)
    have h4 : aimedPower ζ G (doors Bool) (fun g : Option Bool => aim (fun g => g.getD true)
        (Equiv.swap (some true) (some false) g)) = 0 := by
      have e : (fun g : Option Bool => aim (fun g => g.getD true)
          (Equiv.swap (some true) (some false) g))
            = aim fun g : Option Bool => (Equiv.swap (some true) (some false) g).getD true := rfl
      rw [e, aimedPower, c]
      simp [Real.zero_rpow hζ]
    exact h3 (h1.symm.trans (h.symm.trans h4))
  · exact h3 (h1.symm.trans ((H G (doors Bool) _ _ hG hs k (ha _) (ha _)).trans h2))

/-- **the chance to act twice in the same way fails the axioms of good aim and of rationality**: who
has two options with the same outcome may always take one of them or toss a coin, and aims equally
well.

The result is the conjunction of the two negations. -/
theorem not_sameActTwice : ¬ AxiomGoodAim (sameActTwice (Ω := Unit)) ∧
    ¬ AxiomMoreRational (sameActTwice (Ω := Unit)) := by
  let M : Menu Unit := ⟨Bool, fun _ _ => 1⟩
  let α : (staying Unit).Goal → M.Opt → ℝ := fun _ i => cond i 1 0
  let β : (staying Unit).Goal → M.Opt → ℝ := fun _ _ => 1 / 2
  have hM : M.Ok := fun _ => ⟨fun _ => zero_le_one, by simp [M]⟩
  have hG : (staying Unit).Ok := ⟨fun _ => one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
  have hs : (staying Unit).HasSure := ⟨(), fun _ => rfl⟩
  have ha : IsBehaviour (staying Unit) M α := fun _ =>
    ⟨fun i => by cases i <;> norm_num [α], (Fintype.sum_bool _).trans (by norm_num [α])⟩
  have hb : IsBehaviour (staying Unit) M β := fun _ =>
    ⟨fun _ => by norm_num [β], (Fintype.sum_bool _).trans (by norm_num [β])⟩
  have h1 : ∀ (g : (staying Unit).Goal) (i : M.Opt),
      ∑ ω, M.law i ω * (staying Unit).util g ω = 1 := fun g i => by
    show ∑ _ω : Unit, (1 : ℝ) * 1 = 1
    simp
  have hw : ∀ (g : (staying Unit).Goal) (i : M.Opt), ∑ ω, M.law i ω * (staying Unit).util g ω
      = M.best ((staying Unit).util g) := fun g i => (h1 g i).trans (best_eq_of_const (h1 g)).symm
  have e1 : sameActTwice (staying Unit) M α = 1 := by
    show ∑ _g : Unit, ∑ i : Bool, (cond i (1 : ℝ) 0) ^ 2 = 1
    simp
  have e2 : sameActTwice (staying Unit) M β = 1 / 2 := by
    show ∑ _g : Unit, ∑ _i : Bool, (1 / 2 : ℝ) ^ 2 = 1 / 2
    norm_num
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have h := H _ M α β hG hs hM ⟨ha, fun g i _ => hw g i⟩ ⟨hb, fun g i _ => hw g i⟩
    rw [e1, e2] at h
    norm_num at h
  · have h := H _ M α β hG hs hM ha hb fun g => by
      have e : ∀ γ, IsBehaviour (staying Unit) M γ → attained (staying Unit) M γ g = 1 :=
        fun γ hγ => by simp only [attained, h1, mul_one, (hγ g).2]
      rw [e α ha, e β hb]
    rw [e1, e2] at h
    norm_num at h

/-- **the capability for one named goal fails the axiom of names**: of two goals the one is sure and
the other impossible.

The result is the negation. -/
theorem not_named_renameGoals :
    ¬ AxiomRenameGoals (Ω := Unit) Bool fun _ u M _ => M.best (u true) := fun H => by
  have k : only.Ok := only_spec.1
  have h := H (fun _ => 1) (fun g _ => cond g 1 0) only (fun _ _ => 1) (Equiv.swap true false) k
  simp only [Equiv.swap_apply_left, Bool.cond_true, Bool.cond_false] at h
  rw [Menu.best_const k, Menu.best_const k] at h
  norm_num at h

/-! ### A soft choice -/

section
variable {ι : Type} [Fintype ι]

/-- **a soft choice**: the probability of each option is proportional to `e^(β Q)`.

* `[Fintype ι]`: `ι` is finite
* `ι`: the options (implicit)
* `β`: how rational the choice is; for 0 all options are equally likely
* `Q`: the value of each option
* `i`: the option

The result is its probability. -/
noncomputable def soft (β : ℝ) (Q : ι → ℝ) (i : ι) : ℝ :=
  Real.exp (β * Q i) / ∑ j, Real.exp (β * Q j)

/-- **the mean value of a soft choice.**

* `[Fintype ι]`: `ι` is finite
* `ι`: the options, finitely many (implicit)
* `β`: how rational the choice is
* `Q`: the value of each option

The result is a real number. -/
noncomputable def softMean (β : ℝ) (Q : ι → ℝ) : ℝ := ∑ i, soft β Q i * Q i

/-- the mean value of a soft choice as a quotient.

* `[Fintype ι]`: `ι` is finite
* `ι`: the options, finitely many (implicit)
* `β`: how rational the choice is
* `Q`: the value of each option

The result is the equation. -/
theorem softMean_eq (β : ℝ) (Q : ι → ℝ) :
    softMean β Q = (∑ i, Real.exp (β * Q i) * Q i) / ∑ j, Real.exp (β * Q j) := by
  simp only [softMean, soft, div_mul_eq_mul_div]
  rw [Finset.sum_div]

variable [Nonempty ι]

/-- **a more rational soft choice has at least the mean value.**

* `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is not empty
* `h`: `β ≤ β'`
* `ι`: the options, finitely many (implicit)
* `β`, `β'`: how rational the choices are, with `h`: the second is at least as rational
* `Q`: the value of each option

The result is the inequality. -/
theorem softMean_mono {β β' : ℝ} (h : β ≤ β') (Q : ι → ℝ) : softMean β Q ≤ softMean β' Q := by
  have pos : ∀ b : ℝ, 0 < ∑ j, Real.exp (b * Q j) := fun b =>
    Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
  obtain ⟨a, ha⟩ : ∃ a : ι → ℝ, ∀ i, a i = Real.exp (β * Q i) := ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ i, c i = Real.exp ((β' - β) * Q i) := ⟨_, fun _ => rfl⟩
  have e : ∀ i, Real.exp (β' * Q i) = a i * c i := fun i => by
    rw [ha, hc, ← Real.exp_add]
    congr 1
    ring
  have hm : ∀ i j, Q i ≤ Q j → c i ≤ c j := fun i j hq => by
    rw [hc, hc]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hq (sub_nonneg.2 h))
  have h0 : 0 ≤ ∑ i, ∑ j, a i * a j * ((c i - c j) * (Q i - Q j)) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      refine mul_nonneg (by rw [ha, ha]; positivity) ?_
      rcases le_total (Q i) (Q j) with hq | hq
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hm i j hq)) (sub_nonpos.2 hq)
      · exact mul_nonneg (sub_nonneg.2 (hm j i hq)) (sub_nonneg.2 hq)
  have h1 : ∑ i, ∑ j, a i * a j * ((c i - c j) * (Q i - Q j))
      = 2 * ((∑ i, a i * c i * Q i) * ∑ j, a j - (∑ i, a i * Q i) * ∑ j, a j * c j) := by
    have h2 : ∀ i j, a i * a j * ((c i - c j) * (Q i - Q j)) = a i * c i * Q i * a j
        - a i * c i * (a j * Q j) - a i * Q i * (a j * c j) + a i * (a j * c j * Q j) :=
      fun i j => by ring
    simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [softMean_eq, softMean_eq, div_le_div_iff₀ (pos β) (pos β')]
  simp only [e, ← ha]
  linarith

end

/-- **a person who chooses softly and becomes more rational does not lose power** in one round, for
every metric that meets the axiom of rationality.

* `[Fintype Ω]`: `Ω` is finite
* `H`, `hG`, `hs`, `hM`: `Pool.AxiomMoreRational X`; `G.Ok`; `G.HasSure`; `M.Ok`
* `h`: `β ≤ β'`
* `Ω`: the outcomes, finitely many (implicit)
* `X`: the metric, with `H`: it meets the axiom
* `G`: the goals, with `hG`: positive volumes, degrees in [0, 1], and `hs`: a sure goal
* `M`: the menu, with `hM`: probability laws
* `β`, `β'`: how rational the choices are, with `h`: the second is at least as rational

The result is the inequality; the value of an option is the mean degree to which it attains the
goal. -/
theorem AxiomMoreRational.soft {Ω : Type} [Fintype Ω] {X : BehaviourMetric Ω}
    (H : AxiomMoreRational X) {G : Goals Ω} (hG : G.Ok) (hs : G.HasSure) {M : Menu Ω} (hM : M.Ok)
    {β β' : ℝ} (h : β ≤ β') :
    X G M (fun g => Pool.soft β fun i => ∑ ω, M.law i ω * G.util g ω)
      ≤ X G M fun g => Pool.soft β' fun i => ∑ ω, M.law i ω * G.util g ω := by
  have k : ∀ (b : ℝ) (Q : M.Opt → ℝ),
      (∀ i, 0 ≤ Pool.soft b Q i) ∧ ∑ i, Pool.soft b Q i = 1 := fun b Q => by
    have hp : 0 < ∑ j, Real.exp (b * Q j) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty
    refine ⟨fun i => (div_pos (Real.exp_pos _) hp).le, ?_⟩
    simp only [Pool.soft]
    rw [← Finset.sum_div, div_self hp.ne']
  exact H G M _ _ hG hs hM (fun g => k β _) (fun g => k β' _) fun g => softMean_mono h _

/-! ### A soft choice in several rounds -/

/-- **what a soft person attains over several rounds**, if it knows that its later choices will be
as soft as the present one.

* `T`: an element of `Pool.Tree`
* `β`: how rational the choices are
* `T` and the last argument: the tree and the goal, a degree for each play

The result is the mean degree. -/
noncomputable def Tree.softValue (β : ℝ) : (T : Tree) → (T.Play → ℝ) → ℝ
  | .stop, u => u (() : Unit)
  | @round _ _ M _ _ next, u => softMean β fun i =>
      ∑ y, M.law i y * (next y).softValue β fun x => u ⟨y, x⟩

/-- what a soft person attains if in the first round each option leads to one waypoint for sure.

* `[Fintype Y]`, `[Nonempty Y]`: `Y` is finite; `Y` is not empty
* `β`: how rational the choices are
* `Y`: the waypoints, finitely many
* `w`, `d`: volumes and times
* `next`: how it goes on
* `u`: the goal

The result is the equation. -/
theorem Tree.softValue_doors (β : ℝ) (Y : Type) [Fintype Y] [Nonempty Y] (w d : Y → ℝ)
    (next : Y → Tree) (u : (round Y (doors Y) w d next).Play → ℝ) :
    (round Y (doors Y) w d next).softValue β u
      = softMean β fun y : Y => (next y).softValue β fun x => u ⟨y, x⟩ := by
  classical
  show softMean β (fun i : Y => ∑ y, (if y = i then (1 : ℝ) else 0)
    * (next y).softValue β fun x => u ⟨y, x⟩) = _
  exact congrArg _ (funext fun i => by simp)

/-- **a room, or a hall with one right door among `n + 1`.**

* `n`: the number of the other doors

The result is a tree. -/
noncomputable def roomOrHall (n : ℕ) : Tree :=
  .round Bool (doors Bool) (fun _ => 1) (fun _ => 0) fun b =>
    cond b .stop (Tree.hall (Fin (n + 1)) 0)

/-- **a goal**: the room attains it to the degree 3/4, the right door for sure, and the other doors
not at all.

* `n`: the number of the other doors
* the last argument: the play

The result is the degree of attainment. -/
noncomputable def roomOrHallGoal (n : ℕ) : (roomOrHall n).Play → ℝ
  | ⟨true, _⟩ => 3 / 4
  | ⟨false, x⟩ => if (show (Tree.hall (Fin (n + 1)) 0).Play from x).1 = (0 : Fin (n + 1)) then 1
      else 0

/-- **over several rounds a soft person can attain a goal worse although it becomes more rational.**
There are a tree, a goal and two degrees of rationality, 12 and 24 times `log 2`, such that the more
rational person attains the goal less.

The result is the existence. -/
theorem softValue_falls : ∃ (T : Tree) (u : T.Play → ℝ) (β β' : ℝ), T.Ok ∧
    (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧ 0 < β ∧ β < β' ∧ T.softValue β' u < T.softValue β u := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have p : ∀ k : ℕ, Real.exp (k * Real.log 2) = 2 ^ k := fun k => by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have v : ∀ (n : ℕ) (β : ℝ), (roomOrHall n).softValue β (roomOrHallGoal n)
      = (Real.exp (β * (3 / 4)) * (3 / 4)
          + Real.exp (β * (Real.exp β / (Real.exp β + n))) * (Real.exp β / (Real.exp β + n)))
        / (Real.exp (β * (3 / 4)) + Real.exp (β * (Real.exp β / (Real.exp β + n)))) := by
    intro n β
    have h1 : (Tree.hall (Fin (n + 1)) 0).softValue β (fun x => roomOrHallGoal n ⟨false, x⟩)
        = Real.exp β / (Real.exp β + n) := by
      refine (Tree.softValue_doors β (Fin (n + 1)) _ _ _ _).trans ?_
      show softMean β (fun y : Fin (n + 1) => if y = 0 then (1 : ℝ) else 0) = _
      rw [softMean_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp [Fin.succ_ne_zero]
    refine (Tree.softValue_doors β Bool _ _ _ _).trans ?_
    rw [softMean_eq, Fintype.sum_bool, Fintype.sum_bool]
    show (Real.exp (β * (3 / 4)) * (3 / 4) + Real.exp (β * (Tree.hall (Fin (n + 1)) 0).softValue β
        fun x => roomOrHallGoal n ⟨false, x⟩) * (Tree.hall (Fin (n + 1)) 0).softValue β
          fun x => roomOrHallGoal n ⟨false, x⟩) / (Real.exp (β * (3 / 4)) + Real.exp (β
            * (Tree.hall (Fin (n + 1)) 0).softValue β fun x => roomOrHallGoal n ⟨false, x⟩)) = _
    rw [h1]
  refine ⟨roomOrHall (2 ^ 24), roomOrHallGoal (2 ^ 24), 12 * Real.log 2, 24 * Real.log 2, ?_, ?_,
    by positivity, by linarith, ?_⟩
  · refine ⟨(doors_spec Bool).1, fun _ => one_pos, fun _ => le_rfl, fun b => ?_⟩
    cases b
    exacts [Tree.ok_hall _ le_rfl, trivial]
  · rintro ⟨_ | _, x⟩
    · show (0 : ℝ) ≤ (if _ then 1 else 0) ∧ (if _ then (1 : ℝ) else 0) ≤ 1
      split_ifs <;> norm_num
    · show (0 : ℝ) ≤ 3 / 4 ∧ (3 / 4 : ℝ) ≤ 1
      norm_num
  · have a1 : Real.exp (24 * Real.log 2) = 2 ^ 24 := by exact_mod_cast p 24
    have a2 : Real.exp (24 * Real.log 2 * (3 / 4)) = 2 ^ 18 := by
      rw [← p 18]; congr 1; push_cast; ring
    have a3 : Real.exp (24 * Real.log 2 * (1 / 2)) = 2 ^ 12 := by
      rw [← p 12]; congr 1; push_cast; ring
    have b1 : Real.exp (12 * Real.log 2) = 2 ^ 12 := by exact_mod_cast p 12
    have b2 : Real.exp (12 * Real.log 2 * (3 / 4)) = 2 ^ 9 := by
      rw [← p 9]; congr 1; push_cast; ring
    have c1 : (2 : ℝ) ^ 24 / (2 ^ 24 + ((2 ^ 24 : ℕ) : ℝ)) = 1 / 2 := by push_cast; norm_num
    have c2 : (2 : ℝ) ^ 12 / (2 ^ 12 + ((2 ^ 24 : ℕ) : ℝ)) = 1 / 4097 := by push_cast; norm_num
    rw [v, v, a1, b1, c1, c2, a2, a3, b2]
    obtain ⟨z, hz⟩ : ∃ z, z = Real.exp (12 * Real.log 2 * (1 / 4097)) := ⟨_, rfl⟩
    have z0 : 0 < z := hz ▸ Real.exp_pos _
    have z2 : z ≤ 2 := by
      rw [hz, ← Real.exp_log two_pos]
      refine Real.exp_le_exp.2 ?_
      rw [Real.exp_log two_pos]
      linarith
    rw [← hz, div_lt_div_iff₀ (by norm_num) (by linarith)]
    nlinarith

end Pool

end SafeAgents

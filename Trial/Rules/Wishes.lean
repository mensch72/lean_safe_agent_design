import Trial.Rules.PrincipalsSay
import Trial.Rules.VersionsHint

/-!
# If it is uncertain what the principal wants: the mean, or a type that is drawn

The robot has a belief over finitely many *types* of its principal. A type says how good each action
is for them. This file and `WishesRules.lean` compare two rules for one choice. Both help a
principal of a known type softly, with the strength `α`.

* **The mean** (`Wishes.meanRule`): an action is worth the mean of its values over the belief, and
  the robot is soft on these means. This is how the proposed rule helps (`Proposal.assist`).
* **A drawn type** (`Wishes.drawRule`): the robot draws a type by its belief and helps as if this
  type was sure.

Three axioms:

* **`Wishes.SureWish`**: a principal whose type is sure is helped softly, with the strength `α`.
* **`Wishes.HintFree`**: a hint that the robot sees before it acts changes the probability of each
  action by 0 on average.
* **`Wishes.JoinsAlike`**: two types that find the same in all actions at hand count as one type,
  with the sum of their probabilities.

`Wishes.draw_iff_hint`: the first two hold exactly for the drawn type, whatever a rule reads.
`Wishes.weights_of_joins` is the tool for the third: weights that a rule makes from the belief are
multiples of the belief if they add up when types are joined. `WishesRules.lean` uses it for both
rules, and `WishesSay.lean` says how much a type with a small probability can change.
-/

namespace SafeAgents.Constrained.Wishes

open Finset

variable {Θ A : Type}

/-- **a rule that also reads a belief**: for each belief over the types it is a rule of choice that
reads, for each action, its value for each type.

* `Θ`: the types of the principal
* `A`: the actions

The result is a type. -/
abbrev BeliefRule (Θ A : Type) : Type := (Θ → ℝ) → DataRule (Θ → ℝ) A

/-- **the mean over the belief**: the probability of an action is proportional to `exp(α m)`, where
`m` is the mean of its values over the belief.

* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength of the help

The result is a rule for each belief. -/
noncomputable def meanRule [Fintype Θ] (α : ℝ) : BeliefRule Θ A := fun b =>
  sumRule fun θ => α * b θ

/-- **a drawn type**: the robot draws a type by its belief and helps as if this type was sure.

* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength of the help

The result is a rule for each belief. -/
noncomputable def drawRule [Fintype Θ] (α : ℝ) : BeliefRule Θ A := fun b =>
  lotteryRule (fun _ => α) b

/-- **one type is joined to another**: the belief in which `η` has the probabilities of both and `θ`
has none.

* `Θ`: the types of the principal (implicit)
* `[DecidableEq Θ]`: types can be told apart
* `b`: the belief
* `θ`: the type that is joined to `η`
* `η`: the type that takes over the probability; not `θ`

The result is a belief. -/
noncomputable def join [DecidableEq Θ] (b : Θ → ℝ) (θ η : Θ) : Θ → ℝ := fun κ =>
  if κ = θ then 0 else if κ = η then b η + b θ else b κ

/-- **axiom: a sure type is helped softly.** If one type is sure, the probability of an action is
proportional to `exp(α y)`, where `y` is its value for this type.

* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[DecidableEq Θ]`: types can be told apart
* `α`: the strength of the help
* `R`: the rule that reads the belief

The result is a proposition. -/
def SureWish [DecidableEq Θ] (α : ℝ) (R : BeliefRule Θ A) : Prop :=
  ∀ θ, SameOn Set.univ (R (Pi.single θ 1)) (ownRule (fun _ => α) θ)

/-- **axiom: a hint changes nothing on average.** For every belief, every hint that the robot is
about to see, and every choice, the probability of each action is the mean of its probabilities
after the hint.

* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `R`: the rule that reads the belief

The result is a proposition. -/
def HintFree [Fintype Θ] (R : BeliefRule Θ A) : Prop :=
  ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, HintNeutral fun b => actProb (R b) l x a

/-- **axiom: types that find the same count as one.** If two types find the same in each action at
hand, the probabilities stay the same when one type is joined to the other.

* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `R`: the rule that reads the belief

The result is a proposition. -/
def JoinsAlike [Fintype Θ] [DecidableEq Θ] (R : BeliefRule Θ A) : Prop :=
  ∀ b, IsLaw b → ∀ θ η, θ ≠ η → ∀ (l : List A) (x : A → Θ → ℝ), IsMenu Set.univ l x →
    (∀ a ∈ l, x a θ = x a η) → ∀ a ∈ l, actProb (R (join b θ η)) l x a = actProb (R b) l x a

/-- joining two types does not change the mean of a number that is the same for both.

* `h`, `hy`: `θ ≠ η`; `y θ = y η`
* `Θ`: the types of the principal (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `b`: the belief
* `y`: a number for each type
* `θ`: the type that is joined to `η` (implicit)
* `η`: the type that takes over the probability (implicit), with `h`: not `θ`, and `hy`: the same
  number

The result is the equation. -/
theorem join_sum [Fintype Θ] [DecidableEq Θ] (b y : Θ → ℝ) {θ η : Θ} (h : θ ≠ η) (hy : y θ = y η) :
    ∑ κ, join b θ η κ * y κ = ∑ κ, b κ * y κ := by
  have e : ∀ z : Θ → ℝ, ∑ κ, z κ = z θ + (z η + ∑ κ ∈ (univ.erase θ).erase η, z κ) := fun z => by
    rw [← add_sum_erase _ _ (mem_univ θ), ← add_sum_erase _ _ (mem_erase.2 ⟨h.symm, mem_univ η⟩)]
  rw [e, e fun κ => b κ * y κ]
  have e' : ∑ κ ∈ (univ.erase θ).erase η, join b θ η κ * y κ =
      ∑ κ ∈ (univ.erase θ).erase η, b κ * y κ := sum_congr rfl fun κ hκ => by
    have h1 := ne_of_mem_erase hκ
    have h2 := ne_of_mem_erase (mem_of_mem_erase hκ)
    simp only [join, h1, h2, ite_false]
  rw [e']
  simp only [join, h.symm, ite_true, ite_false, hy]
  ring

/-- a belief stays a belief when two types are joined.

* `hb`, `h`: `IsLaw b`; `θ ≠ η`
* `Θ`: the types of the principal (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `b`: the belief (implicit), with `hb`: a probability law
* `θ`: the type that is joined to `η` (implicit)
* `η`: the type that takes over the probability (implicit), with `h`: not `θ`

The result is that the new belief is a probability law. -/
theorem join_law [Fintype Θ] [DecidableEq Θ] {b : Θ → ℝ} (hb : IsLaw b) {θ η : Θ} (h : θ ≠ η) :
    IsLaw (join b θ η) := by
  refine ⟨fun κ => ?_, ?_⟩
  · unfold join
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hb.1 _) (hb.1 _)
    · exact hb.1 _
  · have := join_sum b (fun _ => 1) h rfl
    simp only [mul_one] at this
    rw [this, hb.2]

/-- **the drawn type, by two axioms**: a sure type is helped softly, and a hint changes nothing on
average.

* `Θ`: the types of the principal (implicit)
* `A`: the actions (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `α`: the strength of the help
* `R`: the rule that reads the belief

The result is the equivalence: both axioms hold if and only if, for every belief and every choice,
the probabilities are those of a type that is drawn by the belief. -/
theorem draw_iff_hint [Fintype Θ] [DecidableEq Θ] (α : ℝ) (R : BeliefRule Θ A) :
    (SureWish α R ∧ HintFree R) ↔ ∀ b, IsLaw b → SameOn Set.univ (R b) (drawRule α b) := by
  constructor
  · rintro ⟨h1, h2⟩ b hb l x hm a ha
    rw [drawRule, lottery_prob _ _ hm.nodup x ha]
    exact (mean_iff_neutral (fun b => actProb (R b) l x a)
      fun θ => actProb (ownRule (fun _ => α) θ) l x a).1
        ⟨fun θ => h1 θ l x hm a ha, h2 l x hm a ha⟩ b hb
  · intro h
    have key : ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, _ := fun l x hm a ha =>
      (mean_iff_neutral (fun b => actProb (R b) l x a)
        fun θ => actProb (ownRule (fun _ => α) θ) l x a).2 fun b hb => by
          show actProb (R b) l x a = _
          rw [h b hb l x hm a ha]
          exact lottery_prob _ _ hm.nodup x ha
    exact ⟨fun θ l x hm a ha => (key l x hm a ha).1 θ, fun l x hm a ha => (key l x hm a ha).2⟩

/-- **weights that add up when types are joined are multiples of the belief.**

* `Θ`: the types of the principal (implicit)
* `[Fintype Θ]`: finitely many types
* `[DecidableEq Θ]`: types can be told apart
* `h3`: there are at least three types, `∃ i j k : Θ, i ≠ j ∧ i ≠ k ∧ j ≠ k`
* `c`: the weight of a sure type (implicit)
* `g`: the weight of each type, for each belief (implicit)
* `h0`: no weight is negative, `∀ b, IsLaw b → ∀ θ, 0 ≤ g b θ`
* `hs`: if a type is sure, it has the weight `c` and the others have none, `∀ θ, g (Pi.single θ 1) =
  Pi.single θ c`
* `ho`: when two types are joined, the weights of the others stay the same, `∀ b, IsLaw b → ∀ θ η, θ
  ≠ η → ∀ κ, κ ≠ θ → κ ≠ η → g (join b θ η) κ = g b κ`
* `ht`: when two types are joined, the sum of their weights stays the same, `∀ b, IsLaw b → ∀ θ η, θ
  ≠ η → g (join b θ η) θ + g (join b θ η) η = g b θ + g b η`
* `b`: a belief

The result: if `b` is a probability law, each type has the weight `c` times its probability. -/
theorem weights_of_joins [Fintype Θ] [DecidableEq Θ]
    (h3 : ∃ i j k : Θ, i ≠ j ∧ i ≠ k ∧ j ≠ k) {c : ℝ} {g : (Θ → ℝ) → Θ → ℝ}
    (h0 : ∀ b, IsLaw b → ∀ θ, 0 ≤ g b θ) (hs : ∀ θ, g (Pi.single θ 1) = Pi.single θ c)
    (ho : ∀ b, IsLaw b → ∀ θ η, θ ≠ η → ∀ κ, κ ≠ θ → κ ≠ η → g (join b θ η) κ = g b κ)
    (ht : ∀ b, IsLaw b → ∀ θ η, θ ≠ η →
      g (join b θ η) θ + g (join b θ η) η = g b θ + g b η) :
    ∀ b, IsLaw b → ∀ θ, g b θ = c * b θ := by
  have third : ∀ θ η : Θ, ∃ ζ, ζ ≠ θ ∧ ζ ≠ η := by
    obtain ⟨i, j, k, hij, hik, hjk⟩ := h3
    intro θ η
    by_cases h1 : i = θ ∨ i = η
    · by_cases h2 : j = θ ∨ j = η
      · refine ⟨k, fun e => ?_, fun e => ?_⟩ <;> rcases h1 with rfl | rfl <;>
          rcases h2 with rfl | rfl <;> simp_all
      · exact ⟨j, fun e => h2 (Or.inl e), fun e => h2 (Or.inr e)⟩
    · exact ⟨i, fun e => h1 (Or.inl e), fun e => h1 (Or.inr e)⟩
  -- the weight of a guess depends on its own probability only
  have own : ∀ θ η, θ ≠ η → ∀ s : Finset Θ, θ ∉ s → η ∉ s → ∀ b, IsLaw b →
      (∀ κ, κ ∉ s → κ ≠ θ → κ ≠ η → b κ = 0) →
      g b θ = g (fun κ => if κ = θ then b θ else if κ = η then 1 - b θ else 0) θ := by
    intro θ η hne s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _ b hb hz
      refine congrArg (fun z => g z θ) (funext fun κ => ?_)
      by_cases h1 : κ = θ
      · simp only [h1, ite_true]
      · by_cases h2 : κ = η
        · have e : ∑ κ, b κ = b θ + b η := by
            rw [← add_sum_erase _ _ (mem_univ θ),
              ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ η⟩),
              sum_eq_zero fun κ hκ => hz κ (notMem_empty κ)
                (ne_of_mem_erase (mem_of_mem_erase hκ)) (ne_of_mem_erase hκ), add_zero]
          simp only [h2, hne.symm, ite_true, ite_false]
          linarith [hb.2]
        · simp only [h1, h2, ite_false]
          exact hz κ (notMem_empty κ) h1 h2
    | insert κ s hκ ih =>
      intro h1 h2 b hb hz
      have hθκ : θ ≠ κ := fun e => h1 (e ▸ mem_insert_self _ _)
      have hηκ : η ≠ κ := fun e => h2 (e ▸ mem_insert_self _ _)
      have hj : join b κ η θ = b θ := by simp only [join, hθκ, hne, ite_false]
      rw [← ho b hb κ η hηκ.symm θ hθκ hne,
        ih (fun h => h1 (mem_insert_of_mem h)) (fun h => h2 (mem_insert_of_mem h)) _
          (join_law hb hηκ.symm) (fun ν hν hν1 hν2 => ?_), hj]
      by_cases h : ν = κ
      · simp only [join, h, ite_true]
      · simp only [join, h, hν2, ite_false]
        exact hz ν (fun h' => (mem_insert.1 h').elim h hν) hν1 hν2
  choose o ho1 _ using fun θ => third θ θ
  set φ : Θ → ℝ → ℝ := fun θ t =>
    g (fun κ => if κ = θ then t else if κ = o θ then 1 - t else 0) θ with hφ
  have val : ∀ b, IsLaw b → ∀ θ, g b θ = φ θ (b θ) := fun b hb θ =>
    own θ (o θ) (ho1 θ).symm ((univ.erase θ).erase (o θ))
      (fun h => ne_of_mem_erase (mem_of_mem_erase h) rfl) (fun h => ne_of_mem_erase h rfl) b hb
      fun κ hκ h1 h2 => absurd (mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, mem_univ κ⟩⟩) hκ
  have zero : ∀ θ, φ θ 0 = 0 := fun θ => by
    have h := val _ (isLaw_single (o θ)) θ
    rw [hs, Pi.single_eq_of_ne (ho1 θ).symm, Pi.single_eq_of_ne (ho1 θ).symm] at h
    exact h.symm
  have one : ∀ θ, φ θ 1 = c := fun θ => by
    have h := val _ (isLaw_single θ) θ
    rw [hs, Pi.single_eq_same, Pi.single_eq_same] at h
    exact h.symm
  have add : ∀ θ η, θ ≠ η → ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      φ θ s + φ η t = φ η (s + t) := by
    intro θ η hne s t h1 h2 h12
    obtain ⟨ζ, hζ1, hζ2⟩ := third θ η
    set b : Θ → ℝ := fun κ => if κ = θ then s else if κ = η then t else
      if κ = ζ then 1 - s - t else 0 with hbdef
    have hb : IsLaw b := by
      refine ⟨fun κ => ?_, ?_⟩
      · simp only [hbdef]
        split_ifs
        · exact h1
        · exact h2
        · linarith
        · exact le_rfl
      · rw [← add_sum_erase _ _ (mem_univ θ),
          ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ η⟩),
          ← add_sum_erase _ _ (mem_erase.2 ⟨hζ2, mem_erase.2 ⟨hζ1, mem_univ ζ⟩⟩),
          sum_eq_zero fun κ hκ => ?_]
        · simp only [hbdef, hne.symm, hζ1, hζ2, ite_true, ite_false]
          ring
        · have k1 := ne_of_mem_erase hκ
          have k2 := ne_of_mem_erase (mem_of_mem_erase hκ)
          have k3 := ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hκ))
          simp only [hbdef, k1, k2, k3, ite_false]
    have bθ : b θ = s := by simp only [hbdef, ite_true]
    have bη : b η = t := by simp only [hbdef, hne.symm, ite_true, ite_false]
    have jθ : join b θ η θ = 0 := by simp only [join, ite_true]
    have jη : join b θ η η = s + t := by
      simp only [join, hne.symm, ite_true, ite_false, bθ, bη]
      ring
    have h := ht b hb θ η hne
    rw [val _ (join_law hb hne) θ, val _ (join_law hb hne) η, val b hb θ, val b hb η, jθ, jη, bθ,
      bη, zero θ, zero_add] at h
    exact h.symm
  have same : ∀ θ η, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → φ θ t = φ η t := fun θ η t h1 h2 => by
    by_cases h : θ = η
    · rw [h]
    · have := add θ η h t 0 h1 le_rfl (by linarith)
      rwa [zero, add_zero, add_zero] at this
  intro b hb θ
  have hθ1 : b θ ≤ 1 := hb.2 ▸ single_le_sum (fun κ _ => hb.1 κ) (mem_univ θ)
  have pos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ φ θ t := fun t h1 h2 => by
    have hl : IsLaw fun κ => if κ = θ then t else if κ = o θ then 1 - t else 0 := by
      refine ⟨fun κ => ?_, ?_⟩
      · show 0 ≤ if κ = θ then t else if κ = o θ then 1 - t else 0
        split_ifs
        · exact h1
        · linarith
        · exact le_rfl
      · rw [← add_sum_erase _ _ (mem_univ θ),
          ← add_sum_erase _ _ (mem_erase.2 ⟨ho1 θ, mem_univ (o θ)⟩), sum_eq_zero fun κ hκ => ?_]
        · simp only [ho1 θ, ite_true, ite_false]
          ring
        · simp only [ne_of_mem_erase hκ, ne_of_mem_erase (mem_of_mem_erase hκ), ite_false]
    exact h0 _ hl θ
  have addθ : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → φ θ (s + t) = φ θ s + φ θ t :=
    fun s t h1 h2 h12 => by
      rw [← same (o θ) θ s h1 (by linarith), add (o θ) θ (ho1 θ) s t h1 h2 h12]
  rw [val b hb θ, Steerability.additive_unitInterval_linear (φ θ) (fun s hs t ht hst => by
    have e := addθ s (t - s) hs.1 (sub_nonneg.2 hst) (by linarith [ht.2])
    rw [add_sub_cancel] at e
    rw [e]
    exact le_add_of_nonneg_right (pos _ (sub_nonneg.2 hst) (by linarith [ht.2, hs.1])))
    addθ (b θ) ⟨hb.1 θ, hθ1⟩, one θ]

end SafeAgents.Constrained.Wishes

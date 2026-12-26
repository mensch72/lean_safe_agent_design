import SafeAgents.Mind.ShareAgree

/-!
# A memory that stands for a set of laws

A belief may be a set of laws instead of one, and a plan may be judged by its least mean over the
set.  Two ways to update such a set on a record stand side by side.

* Update each law by Bayes' rule, if it holds the record possible (`bayesAll`).
* Keep only the laws under which the record was most likely, then update these (`bayesLikeliest`).

The second set is a part of the first (`bayesLikeliest_subset`), so its least means are at least as
great (`least_all_le_likeliest`).  Both are the same set if all laws give the record the same
chance (`bayesLikeliest_eq_bayesAll`).

Example (`Urn`): a ball is red with chance 1/3, and black or yellow with chance 2/3 together, no
more is known.  After "it is not yellow" the first way prefers a bet on red, the second one on black
(`Urn.choose_differently`).

With one law, a plan that is best before is best after, too (`plansStayBest_single`).  With a set
this fails for both ways, each in one of two bets (`not_plansStayBest_bayesAll`,
`not_plansStayBest_bayesLikeliest`).
-/

namespace SafeAgents.Mind

variable {K Θ R : Type}

section General

variable [Field K] [LinearOrder K]

/-- **Update each law**, if it holds the record possible.

* `K`, `Θ`, `R`: the scalars, the labels and the records
* `[Field K]`: the arithmetic of the scalars
* `P`: the set of laws
* `lik`: the chance of each record under each hypothesis
* `r`: the record

The result is the set of the updated laws. -/
def bayesAll (P : Set (FinDist K Θ)) (lik : Θ → R → K) (r : R) : Set (FinDist K Θ) :=
  (fun p => postGiven p lik r) '' {p | p ∈ P ∧ (jointGiven p lik r).mass ≠ 0}

/-- **Keep the laws under which the record was most likely**, and update these.

* `K`, `Θ`, `R`: the scalars, the labels and the records
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `P`: the set of laws
* `lik`: the chance of each record under each hypothesis
* `r`: the record

The result is the set of the updated laws. -/
def bayesLikeliest (P : Set (FinDist K Θ)) (lik : Θ → R → K) (r : R) : Set (FinDist K Θ) :=
  (fun p => postGiven p lik r) '' {p | p ∈ P ∧ (jointGiven p lik r).mass ≠ 0 ∧
    ∀ q ∈ P, (jointGiven q lik r).mass ≤ (jointGiven p lik r).mass}

/-- The least mean over a set of laws.

* `K`, `Θ`: the scalars and the labels
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `P`: the set of laws
* `f`: what is counted
* `v`: the number

The result is the statement that `v` is the mean under some law of the set and at most the mean
under each. -/
def LeastMean (P : Set (FinDist K Θ)) (f : Θ → K) (v : K) : Prop :=
  IsLeast ((fun p => p.expect f) '' P) v

/-- **The second set is a part of the first.**

* `K`, `Θ`, `R`: the scalars, the labels and the records
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `P`: the set of laws
* `lik`: the chance of each record under each hypothesis
* `r`: the record

The result is the inclusion. -/
theorem bayesLikeliest_subset (P : Set (FinDist K Θ)) (lik : Θ → R → K) (r : R) :
    bayesLikeliest P lik r ⊆ bayesAll P lik r :=
  Set.image_mono fun _ h => ⟨h.1, h.2.1⟩

/-- **The least mean over the second set is at least as great.**

* `K`, `Θ`, `R`: the scalars, the labels and the records
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `P`: the set of laws
* `lik`: the chance of each record under each hypothesis
* `r`: the record
* `f`: what is counted
* `v`, `v'`: the least means
* `h`, `h'`: the hypotheses that they are the least means over the first and the second set

The result is `v ≤ v'`. -/
theorem least_all_le_likeliest {P : Set (FinDist K Θ)} {lik : Θ → R → K} {r : R} {f : Θ → K}
    {v v' : K} (h : LeastMean (bayesAll P lik r) f v)
    (h' : LeastMean (bayesLikeliest P lik r) f v') : v ≤ v' :=
  h.2 (Set.image_mono (bayesLikeliest_subset P lik r) h'.1)

/-- **Both sets are the same if all laws give the record the same chance.**

* `K`, `Θ`, `R`: the scalars, the labels and the records
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `P`: the set of laws
* `lik`: the chance of each record under each hypothesis
* `r`: the record
* `h`: the hypothesis on the chances

The result is the equality of the sets. -/
theorem bayesLikeliest_eq_bayesAll {P : Set (FinDist K Θ)} {lik : Θ → R → K} {r : R}
    (h : ∀ p ∈ P, ∀ q ∈ P, (jointGiven p lik r).mass = (jointGiven q lik r).mass) :
    bayesLikeliest P lik r = bayesAll P lik r :=
  (bayesLikeliest_subset P lik r).antisymm
    (Set.image_mono fun p hp => ⟨hp.1, hp.2, fun q hq => (h q hq p hp.1).le⟩)

/-- A finite set of laws of which one holds the record possible leaves a law in the second set.

* `K`, `Θ`, `R`: the scalars, the labels and the records
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `P`: the set of laws
* `hP`: the hypothesis that it is finite
* `lik`: the chance of each record under each hypothesis
* `r`: the record
* `h`: the hypothesis that some law gives the record a positive chance

The result is that the second set is not empty. -/
theorem bayesLikeliest_nonempty {P : Set (FinDist K Θ)} (hP : P.Finite) {lik : Θ → R → K} {r : R}
    (h : ∃ p ∈ P, 0 < (jointGiven p lik r).mass) : (bayesLikeliest P lik r).Nonempty := by
  obtain ⟨p, hp, h0⟩ := h
  obtain ⟨q, hq, hmax⟩ := Set.exists_max_image P (fun p => (jointGiven p lik r).mass) hP ⟨p, hp⟩
  exact ⟨_, q, ⟨hq, ((h0.trans_le (hmax p hp)).ne'), hmax⟩, rfl⟩

/-- **Plans stay best**: whoever finds out whether an event has happened, and would before have
chosen `f` over `g` in case it has (with `h` in case it has not), still finds `f` at least as good
after they know that it has happened.

* `K`, `Θ`: the scalars and the labels
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `upd`: the way to update a set of laws

The result is a statement about all sets of laws, events and three functions. -/
def PlansStayBest (upd : Set (FinDist K Θ) → (Θ → Unit → K) → Unit → Set (FinDist K Θ)) : Prop :=
  ∀ (P : Set (FinDist K Θ)) (E : Θ → Bool) (f g h : Θ → K) (v w v' w' : K),
    LeastMean P (fun θ => if E θ then f θ else h θ) v →
    LeastMean P (fun θ => if E θ then g θ else h θ) w → w ≤ v →
    LeastMean (upd P (fun θ _ => if E θ then 1 else 0) ()) f v' →
    LeastMean (upd P (fun θ _ => if E θ then 1 else 0) ()) g w' → w' ≤ v'

/-- **With one law plans stay best**, if the event has a positive chance.

* `K`, `Θ`: the scalars and the labels
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `p`: the law
* `E`: the event
* `hE`: the hypothesis that its chance is positive
* `f`, `g`, `h`: what is got if the event happens, by two plans, and what is got otherwise
* `hfg`: the hypothesis that the first plan is at least as good before

The result is that it is at least as good after the event. -/
theorem plansStayBest_single [IsStrictOrderedRing K] (p : FinDist K Θ) (E : Θ → Bool)
    (hE : 0 < (jointGiven p (fun θ (_ : Unit) => if E θ then (1 : K) else 0) ()).mass)
    (f g h : Θ → K) (hfg : (p.expect fun θ => if E θ then g θ else h θ)
      ≤ p.expect fun θ => if E θ then f θ else h θ) :
    (postGiven p (fun θ (_ : Unit) => if E θ then (1 : K) else 0) ()).expect g
      ≤ (postGiven p (fun θ (_ : Unit) => if E θ then (1 : K) else 0) ()).expect f := by
  have h1 : ∀ f : Θ → K, (postGiven p (fun θ (_ : Unit) => if E θ then (1 : K) else 0) ()).expect f
      = (jointGiven p (fun θ (_ : Unit) => if E θ then (1 : K) else 0) ()).mass⁻¹
        * p.expect fun θ => if E θ then f θ else 0 := fun f => by
    rw [postGiven, normalise, FinDist.expect_reweight, jointGiven, FinDist.expect_reweight,
      ← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp, ← smul_eq_mul (_⁻¹),
      ← Meas.expect_smul_fun]
    refine Meas.expect_congr fun θ _ => ?_
    by_cases hθ : E θ = true <;> simp [hθ]
  have h2 : ∀ f : Θ → K, (p.expect fun θ => if E θ then f θ else h θ)
      = (p.expect fun θ => if E θ then f θ else 0) + p.expect fun θ => if E θ then 0 else h θ :=
    fun f => by
      rw [← FinDist.expect_add_fun]
      exact congrArg _ (funext fun θ => by by_cases hθ : E θ = true <;> simp [hθ])
  rw [h2 f, h2 g] at hfg
  rw [h1, h1]
  exact mul_le_mul_of_nonneg_left (le_of_add_le_add_right hfg) (inv_nonneg.2 hE.le)

end General

/-! ## An urn -/

namespace Urn

/-- The colours of the ball. -/
inductive Colour | red | black | yellow
  deriving DecidableEq

/-- Two laws: red has chance 1/3, and the rest is all yellow or all black.

* `black`: which of the two; `true` for black

The result is the law. -/
def law (black : Bool) : FinDist ℚ Colour :=
  if black then ⟨[(.red, 1 / 3), (.black, 2 / 3)]⟩ else ⟨[(.red, 1 / 3), (.yellow, 2 / 3)]⟩

/-- The two laws together. -/
def laws : Set (FinDist ℚ Colour) := Set.range law

/-- The event that the ball is not yellow. -/
def notYellow : Colour → Bool
  | .yellow => false
  | _ => true

/-- A bet on one colour pays 1.

* `c`: the colour of the bet
* `c'`: the colour of the ball

The result is 1 or 0. -/
def bet (c c' : Colour) : ℚ := if c' = c then 1 else 0

/-- The chance of the event under each colour, as a record without further content. -/
def lik : Colour → Unit → ℚ := fun c _ => if notYellow c then 1 else 0

/-- The least mean over the two laws.

* `f`: what is counted

The result is the smaller one of the two means. -/
theorem least_before (f : Colour → ℚ) :
    LeastMean laws f (min ((law false).expect f) ((law true).expect f)) := by
  constructor
  · rcases min_choice ((law false).expect f) ((law true).expect f) with h | h <;> rw [h]
    exacts [⟨_, ⟨false, rfl⟩, rfl⟩, ⟨_, ⟨true, rfl⟩, rfl⟩]
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    cases i
    exacts [min_le_left _ _, min_le_right _ _]

/-- The least mean after the event, if each law is updated.

* `f`: what is counted

The result is the smaller one of the two means: at red, and at 1/3 red and 2/3 black. -/
theorem least_all (f : Colour → ℚ) :
    LeastMean (bayesAll laws lik ()) f (min (f .red) (1 / 3 * f .red + 2 / 3 * f .black)) := by
  have h0 : (postGiven (law false) lik ()).expect f = f .red := by
    have : (jointGiven (law false) lik ()).mass = 1 / 3 := by decide +kernel
    rw [postGiven, normalise, this]
    simp [jointGiven, law, lik, notYellow, FinDist.reweight, FinDist.expect]
  have h1 : (postGiven (law true) lik ()).expect f = 1 / 3 * f .red + 2 / 3 * f .black := by
    have : (jointGiven (law true) lik ()).mass = 1 := by decide +kernel
    rw [postGiven, normalise, this]
    simp [jointGiven, law, lik, notYellow, FinDist.reweight, FinDist.expect]
  rw [← h1, ← h0]
  constructor
  · rcases min_choice ((postGiven (law false) lik ()).expect f)
      ((postGiven (law true) lik ()).expect f) with h | h <;> rw [h]
    exacts [⟨_, ⟨_, ⟨⟨false, rfl⟩, by decide +kernel⟩, rfl⟩, rfl⟩,
      ⟨_, ⟨_, ⟨⟨true, rfl⟩, by decide +kernel⟩, rfl⟩, rfl⟩]
  · rintro _ ⟨_, ⟨_, ⟨⟨i, rfl⟩, -⟩, rfl⟩, rfl⟩
    cases i
    exacts [min_le_left _ _, min_le_right _ _]

/-- The least mean after the event, if only the law is kept under which it was most likely.

* `f`: what is counted

The result is the mean at 1/3 red and 2/3 black. -/
theorem least_likeliest (f : Colour → ℚ) :
    LeastMean (bayesLikeliest laws lik ()) f (1 / 3 * f .red + 2 / 3 * f .black) := by
  have hm : (jointGiven (law true) lik ()).mass = 1 := by decide +kernel
  have h1 : (postGiven (law true) lik ()).expect f = 1 / 3 * f .red + 2 / 3 * f .black := by
    rw [postGiven, normalise, hm]
    simp [jointGiven, law, lik, notYellow, FinDist.reweight, FinDist.expect]
  constructor
  · refine ⟨_, ⟨law true, ⟨⟨true, rfl⟩, by decide +kernel, ?_⟩, rfl⟩, h1⟩
    rintro _ ⟨i, rfl⟩
    revert i; decide +kernel
  · rintro _ ⟨_, ⟨_, ⟨⟨i, rfl⟩, -, hi⟩, rfl⟩, rfl⟩
    cases i
    · exact absurd (hi _ ⟨true, rfl⟩) (by decide +kernel)
    · exact h1.ge

/-- **The two ways choose differently** after "it is not yellow": the first values the bet on red at
1/3 and the bet on black at 0, the second at 1/3 and 2/3. -/
theorem choose_differently :
    (LeastMean (bayesAll laws lik ()) (bet .red) (1 / 3) ∧
      LeastMean (bayesAll laws lik ()) (bet .black) 0) ∧
    LeastMean (bayesLikeliest laws lik ()) (bet .red) (1 / 3) ∧
      LeastMean (bayesLikeliest laws lik ()) (bet .black) (2 / 3) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · convert least_all (bet .red) using 1; decide +kernel
  · convert least_all (bet .black) using 1; decide +kernel
  · convert least_likeliest (bet .red) using 1; decide +kernel
  · convert least_likeliest (bet .black) using 1; decide +kernel

end Urn

/-- **To update each law can overturn a plan**: if yellow pays 1 in any case, black is the better
plan before (2/3 against 1/3), but after "it is not yellow" red is (1/3 against 0). -/
theorem not_plansStayBest_bayesAll :
    ¬ PlansStayBest (bayesAll : Set (FinDist ℚ Urn.Colour) → _ → Unit → _) := fun h => by
  have := h Urn.laws Urn.notYellow (Urn.bet .black) (Urn.bet .red) (fun _ => 1) _ _ _ _
    (Urn.least_before _) (Urn.least_before _) (by decide +kernel) (Urn.least_all _)
    (Urn.least_all _)
  exact absurd this (by decide +kernel)

/-- **To keep the likeliest laws can overturn a plan**: if yellow pays nothing, red is the better
plan before (1/3 against 0), but after "it is not yellow" black is (2/3 against 1/3). -/
theorem not_plansStayBest_bayesLikeliest :
    ¬ PlansStayBest (bayesLikeliest : Set (FinDist ℚ Urn.Colour) → _ → Unit → _) := fun h => by
  have := h Urn.laws Urn.notYellow (Urn.bet .red) (Urn.bet .black) (fun _ => 0) _ _ _ _
    (Urn.least_before _) (Urn.least_before _) (by decide +kernel) (Urn.least_likeliest _)
    (Urn.least_likeliest _)
  exact absurd this (by decide +kernel)

end SafeAgents.Mind

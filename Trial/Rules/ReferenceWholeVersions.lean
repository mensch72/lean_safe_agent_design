import Trial.Rules.ConstrainedVerdictsYes
import Trial.Rules.ReferenceWholeInduction
import Trial.Rules.ReferenceWholeLP

/-!
# The versions of the reference in whole models (trial)

The versions of `Trial/Rules/ReferenceVersions.lean` are followed in a whole model of the Round
domain by backward induction (`Trial/Rules/ReferenceWholeInduction.lean`).

* **`whole_exactly_one`**: the greatest and the least own solution, power only, soft maximum, soft
  mean and level give exactly one behaviour in every whole model, for every object of long-term
  power that meets `LPFits`;
* **`whole_own_exists`**: the own version gives at least one; `whole_own_extends`: every partial
  solution extends, so the set of its behaviours is what one gets by picking at each state, from the
  end, any solution of the equation there;
* `follows_own_iff`: in a whole model the own version says that at every state the reference is the
  long-term power there under the very policy that results, which is ruling 90 to the letter;
* `ownGreatest_follows_own`, `ownLeast_follows_own`: the two determined versions pick one of these
  behaviours. "Greatest" refers to the equation at each state, with the later choices given.

`paperLP_fits` makes all of this available for the paper's metric with `ρ = 1`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ A : Type}

/-! ### The versions are regular -/

/-- The law of the family reads the data on the menu only.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: `0 < β`
* `c`, `c'`: two choice points that are the same for a rule
* `h`: that hypothesis
* `r`: the reference

The result is `P.law c' r = P.law c r`. -/
theorem law_same {P : Par} (hP : 0 < P.beta) {c c' : ChoicePoint A} (h : c.Same c') (r : ℝ) :
    P.law c' r = P.law c r :=
  (law_congr hP hP h.menu.symm 0 fun a ha => by
    rw [add_zero]
    show P.score r r (c.after a, c.assist a) = P.score r r (c'.after a, c'.assist a)
    rw [h.after a ha, h.assist a ha]).symm

/-- The choice for long-term power alone reads the data on the menu only.

* `A`: the actions
* `P`: the numbers of the rule
* `c`, `c'`: two choice points that are the same for a rule
* `h`: that hypothesis

The result is the equality of the two laws. -/
theorem powerChoice_same (P : Par) {c c' : ChoicePoint A} (h : c.Same c') :
    powerChoice P c' = powerChoice P c := by
  funext a
  unfold powerChoice
  rw [h.menu]
  exact congrArg (fun d : FinDist ℝ A => d.toFinsupp a) (boltz_shift 0 fun b hb => by
    rw [h.after b hb, add_zero])

/-- **A version gives a regular rule** if it does not tell two choice points apart that are the same
for a rule.

* `A`: the actions
* `V`: the version
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `hV`: the version reads the data on the menu, and `Λ` on the laws on the menu, only

The result is `(familyRule V P).Regular`. -/
theorem family_regular {V : Version A} {P : Par} (hP : P.Ok)
    (hV : ∀ c c' : ChoicePoint A, c.Ok → c.Same c' → ∀ r, V P c r → V P c' r) :
    (familyRule V P).Regular where
  law := by
    rintro c hc r p ⟨-, rfl⟩
    exact law_mem hP.beta_pos hc.ne_nil hc.nodup r
  reads := by
    rintro c c' hc h r p ⟨hr, rfl⟩
    exact ⟨hV c c' hc h r hr, (law_same hP.beta_pos h r).symm⟩

/-- The equation `Λ(π_r) = r` reads the data on the menu, and `Λ` on the laws on the menu, only.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`, `c'`: two choice points that are the same for a rule
* `hc`: the first one meets `ChoicePoint.Ok`
* `h`: they are the same for a rule
* `r`: the reference

The result is the equivalence of the two equations. -/
theorem own_same {P : Par} (hP : P.Ok) {c c' : ChoicePoint A} (hc : c.Ok) (h : c.Same c') (r : ℝ) :
    own P c' r ↔ own P c r := by
  unfold own
  rw [law_same hP.beta_pos h r, h.present _ (law_mem hP.beta_pos hc.ne_nil hc.nodup r)]

/-- **All versions give regular rules.**

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is `RuleAt.Regular` for each of the seven versions. -/
theorem versions_regular {P : Par} (hP : P.Ok) :
    (familyRule (A := A) own P).Regular ∧ (familyRule (A := A) ownGreatest P).Regular ∧
    (familyRule (A := A) ownLeast P).Regular ∧ (familyRule (A := A) powerOnly P).Regular ∧
    (familyRule (A := A) softMaxRef P).Regular ∧ (familyRule (A := A) softMeanRef P).Regular ∧
    (familyRule (A := A) stateLevel P).Regular := by
  have hs : ∀ (c c' : ChoicePoint A), c.Ok → c.Same c' → {x | own P c' x} = {x | own P c x} :=
    fun c c' hc h => Set.ext fun x => own_same hP hc h x
  have hl : ∀ (c c' : ChoicePoint A), c.Same c' →
      (c'.menu.map fun b => Real.exp (P.beta * c'.after b)) =
        c.menu.map fun b => Real.exp (P.beta * c.after b) := fun c c' h => by
    rw [h.menu]
    exact List.map_congr_left fun b hb => by rw [h.after b hb]
  refine ⟨family_regular hP fun c c' hc h r hr => (own_same hP hc h r).2 hr,
    family_regular hP fun c c' hc h r hr => ?_, family_regular hP fun c c' hc h r hr => ?_,
    family_regular hP fun c c' hc h r hr => ?_, family_regular hP fun c c' hc h r hr => ?_,
    family_regular hP fun c c' hc h r hr => ?_, family_regular hP fun c c' hc h r hr => ?_⟩
  · show IsGreatest {x | own P c' x} r
    rw [hs c c' hc h]
    exact hr
  · show IsLeast {x | own P c' x} r
    rw [hs c c' hc h]
    exact hr
  · show r = c'.present (powerChoice P c')
    rw [powerChoice_same P h, h.present _ (powerChoice_mem hP hc)]
    exact hr
  · show r = softMax P.beta c'.menu c'.after
    rw [softMax, hl c c' h]
    exact hr
  · show r = softMean P.beta c'.menu c'.after
    rw [softMean, hl c c' h, h.menu]
    exact hr
  · exact (hr : r = c.level).trans h.level.symm

/-! ### Whole models -/

/-- **Six versions give exactly one behaviour in every whole model**: the greatest and the least own
solution, power only, soft maximum, soft mean, and level.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `L`: the object of long-term power
* `hL`: `LPFits L`
* `W`: the situation
* `hW`: the laws of the situation
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `V`: the version
* `hV`: it is one of the six

The result is a behaviour that follows the rule, and with which every behaviour that follows it
agrees at every state that is not terminal. -/
theorem whole_exactly_one [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) {P : Par} (hP : P.Ok) {V : Version Ar}
    (hV : V ∈ ({ownGreatest, ownLeast, powerOnly, softMaxRef, softMeanRef, stateLevel} :
      Set (Version Ar))) :
    ∃ p, Follows (familyRule V P) L W p ∧ ∀ p', Follows (familyRule V P) L W p' →
      ∀ s, W.model.terminal s = false → p' s = p s := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := versions_regular (A := Ar) hP
  rcases hV with rfl | rfl | rfl | rfl | rfl | rfl
  · exact follows_exactly_one hL hW h1 (ownGreatest_meets hP).1 (ownGreatest_meets hP).2.1
  · exact follows_exactly_one hL hW h2 (ownLeast_meets hP).1 (ownLeast_meets hP).2.1
  · exact follows_exactly_one hL hW h3 (powerOnly_meets hP).1 (powerOnly_meets hP).2.1
  · exact follows_exactly_one hL hW h4 (softMaxRef_meets hP).1 (softMaxRef_meets hP).2.1
  · exact follows_exactly_one hL hW h5 (softMeanRef_meets hP).1 (softMeanRef_meets hP).2.1
  · exact follows_exactly_one hL hW h6 (stateLevel_meets hP).1 (stateLevel_meets hP).2.1

/-- **The own version gives at least one behaviour in every whole model.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `L`, `hL`, `W`, `hW`, `P`, `hP`: as in
  `whole_exactly_one`

The result is a behaviour that follows the rule of ruling 90 at every state. -/
theorem whole_own_exists [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) {P : Par} (hP : P.Ok) :
    ∃ p, Follows (familyRule own P) L W p :=
  follows_exists hL hW (versions_regular hP).1 (own_meets hP).1

/-- **Every partial solution of the own version extends to the whole model.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `L`, `hL`, `W`, `hW`, `P`, `hP`: as in
  `whole_exactly_one`
* `N`: a bound of the rank
* `p₀`: a behaviour
* `h₀`: `p₀` is a behaviour
* `hf`: `p₀` follows the own version at the states of a rank below `N`

The result is a behaviour that follows it at every state and agrees with `p₀` below `N`. -/
theorem whole_own_extends [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) {P : Par} (hP : P.Ok) (N : ℕ) {p₀ : St → Ar → ℝ}
    (h₀ : W.Behaviour p₀) (hf : ∀ s, W.model.rank s < N → W.model.terminal s = false →
      ∃ r, familyRule own P (W.point L p₀ s) r (p₀ s)) :
    ∃ p, Follows (familyRule own P) L W p ∧ ∀ s, W.model.rank s < N → p s = p₀ s :=
  follows_extend hL hW (versions_regular hP).1 (own_meets hP).1 N h₀ hf

/-- **The own version in a whole model is ruling 90 to the letter**: at every state that is not
terminal the robot chooses by the law of the family whose reference is the long-term power at that
state under the very policy that results.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `P`: the numbers of the rule
* `L`: the object of long-term power
* `W`: the situation
* `p`: the behaviour

The result is the equivalence of `Follows` with this system of equations, one at each state. -/
theorem follows_own_iff [DecidableEq St] (P : Par) (L : RoundLPObject ℝ) (W : Whole n St Ar Ah Γ)
    (p : St → Ar → ℝ) : Follows (familyRule own P) L W p ↔ W.Behaviour p ∧
      ∀ s, W.model.terminal s = false →
        p s = P.law (W.point L p s) (L.val W.model (W.policy p) W.who s) := by
  refine and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun hs => ⟨?_, fun h => ?_⟩
  · rintro ⟨r, hr, e⟩
    have hr' : (W.point L p s).present (P.law (W.point L p s) r) = r := hr
    rw [← e, W.present_self L p hs] at hr'
    rw [hr']
    exact e
  · refine ⟨L.val W.model (W.policy p) W.who s, ?_, h⟩
    show (W.point L p s).present (P.law (W.point L p s) _) = _
    rw [← h, W.present_self L p hs]

/-- A behaviour with the greatest solution at every state follows the own version.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `P`, `L`, `W`, `p`: as in `follows_own_iff`
* `h`: `p` follows the version `ownGreatest`

The result is that `p` follows the own version. -/
theorem ownGreatest_follows_own [DecidableEq St] {P : Par} {L : RoundLPObject ℝ}
    {W : Whole n St Ar Ah Γ} {p : St → Ar → ℝ} (h : Follows (familyRule ownGreatest P) L W p) :
    Follows (familyRule own P) L W p :=
  ⟨h.1, fun s hs => (h.2 s hs).imp fun _ hr => ⟨hr.1.1, hr.2⟩⟩

/-- A behaviour with the least solution at every state follows the own version.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `P`, `L`, `W`, `p`: as in `follows_own_iff`
* `h`: `p` follows the version `ownLeast`

The result is that `p` follows the own version. -/
theorem ownLeast_follows_own [DecidableEq St] {P : Par} {L : RoundLPObject ℝ}
    {W : Whole n St Ar Ah Γ} {p : St → Ar → ℝ} (h : Follows (familyRule ownLeast P) L W p) :
    Follows (familyRule own P) L W p :=
  ⟨h.1, fun s hs => (h.2 s hs).imp fun _ hr => ⟨hr.1.1, hr.2⟩⟩

end SafeAgents.Constrained

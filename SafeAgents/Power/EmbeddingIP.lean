import SafeAgents.Power.Axioms.FirstTheorems
import SafeAgents.Power.Axioms.OnRound
import SafeAgents.Power.Axioms.SMSuffPMean

/-!
# The embedding theorem, levels I and P: the forms carry over to the embedded model

Plan task 3.1 (Phase B), levels I and P.  Individual power and present aggregate power are read
state by state, so on the embedded model (`RoundModel.toWorld`, `RoundModel.toHumanModel`) an
object of the general layer of a given form has the same form on the paper's models: the goals of
the record of the image are the listed goals of the model, the counted humans are the humans of
the model, and every weight of the record is 1.  The statements are per form; no form is selected.

* `IPObject.onRound_sumForm`: an individual power of the general layer that is `F (∑_g f (C^g))`
  over the goals of the record has, restricted to the Round domain (`IPObject.onRound`), the
  additive form `IPSumForm` with the same `f` and `F`, for the restricted capability.
* `IPObject.onRound_paperForm`: with `f x = x^ζ` and `F y = λ ld y` this is the form of the EMPO
  paper's equation (2), `IPPaperForm`.
* `smLdSumIP_onRound_sumForm`, `smLdSumIP_onRound`: the candidate of the library `λ ld ∑_g C^g`
  (`smLdSumIP`) is the case `f = id`: on the Round domain it is `λ ld ∑_{g ∈ 𝒢_h} C_h^g(s)`.
* `PPObject.onRound_outerSum`: an aggregate of the general layer that is
  `H_n (∑_h w_h e(I_h))` over the counted humans is, restricted to the Round domain
  (`PPObject.onRound`), the aggregate `outerSumPP` of the restricted individual power with the
  same `e` and `H`.
* `smWLogSumPP_onRound`: the log-sum candidate `smWLogSumPP` restricts to `logSumPP`,
  `−κ ld ∑_h 2^(−ξ I_h(s))`; with `κ = 1` this is the paper's equation (3).
* `smLogMeanPP_onRound`: the log-mean candidate `smLogMeanPP` restricts to `logMeanPP`,
  `−κ ld ((1 / n) ∑_h 2^(−ξ I_h(s)))` (the two forms of level P side by side).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-! ### Level I -/

/-- **The additive form of individual power carries over to the embedded model.**  If an
individual power `I` of the general layer is `F (∑_g f (C^g))`, the sum over the goals of the
record, in every model, then on the Round domain the restricted objects have the additive form
`IPSumForm` with the same functions: `I_h(s) = F (∑_{g ∈ 𝒢_h} f (C_h^g(s)))`, the sum over the
listed goals of the model.

* `C`: the capability object (level C) of the general layer
* `I`: the individual power object (level I) of the general layer
* `f`: the inner function, applied to each capability
* `F`: the outer function, applied to the sum
* `hI`: `I` is `F (∑_g f (C^g))` over the goals of the carrier of the record, in every world
  model `W` with record `H`, profile `π`, human `h` and state `x`

The result is `IPSumForm C.onRound I.onRound (roundDomain ℝ) f F`. -/
theorem IPObject.onRound_sumForm (C : GACObject ℝ) (I : IPObject ℝ) (f F : ℝ → ℝ)
    (hI : ∀ {S : GameSig} {Γ A X : Type} (W : WorldModel S X ℝ)
      (H : HumanModel S (GoalSet Γ A X ℝ) A X ℝ) (π : Profile S ℝ) (h : S.M) (x : X),
      I.val W H π h x = F (∑ᶠ g ∈ {g | (H.goals h).carrier g}, f (C.val W H π h g x))) :
    IPSumForm C.onRound I.onRound (roundDomain ℝ) f F := by
  classical
  intro n St Ar Ah Γ M πr h s hadm
  have e : (∑ᶠ g ∈ {g | g ∈ M.goals h}, f (C.onRound.val M πr h g s))
      = ((M.goals h).map fun g => f (C.onRound.val M πr h g s)).sum :=
    (finsum_mem_listed (M.goals h) fun g => f (C.onRound.val M πr h g s)).trans
      (List.sum_toFinset (fun g => f (C.onRound.val M πr h g s)) (hadm.1.goals_nodup h))
  rw [← e]
  exact hI _ _ _ _ _

/-- **The form of the EMPO paper's equation (2) carries over to the embedded model.**  If an
individual power `I` of the general layer is `λ ld ∑_g (C^g)^ζ` over the goals of the record, in
every model, with `λ > 0` and `ζ > 1`, then on the Round domain the restricted objects have the
paper's form `IPPaperForm`.

* `C`: the capability object (level C) of the general layer
* `I`: the individual power object (level I) of the general layer
* `lam`: the factor `λ`
* `ζ`: the exponent
* `h0`: `λ` is positive
* `h1`: `ζ` is above 1
* `hI`: `I` is `λ ld ∑_g (C^g)^ζ` over the goals of the carrier of the record, in every model

The result is `IPPaperForm C.onRound I.onRound (roundDomain ℝ)`. -/
theorem IPObject.onRound_paperForm (C : GACObject ℝ) (I : IPObject ℝ) (lam ζ : ℝ) (h0 : 0 < lam)
    (h1 : 1 < ζ)
    (hI : ∀ {S : GameSig} {Γ A X : Type} (W : WorldModel S X ℝ)
      (H : HumanModel S (GoalSet Γ A X ℝ) A X ℝ) (π : Profile S ℝ) (h : S.M) (x : X),
      I.val W H π h x
        = lam * Real.logb 2 (∑ᶠ g ∈ {g | (H.goals h).carrier g}, C.val W H π h g x ^ ζ)) :
    IPPaperForm C.onRound I.onRound (roundDomain ℝ) :=
  ⟨lam, ζ, h0, h1, fun M πr h s hadm =>
    IPObject.onRound_sumForm C I (fun x => x ^ ζ) (fun y => lam * Real.logb 2 y) hI M πr h s hadm⟩

/-- **The candidate `λ ld ∑_g C^g` has the additive form on the Round domain**, with `f = id` and
`F y = λ ld y`.

* `C`: the capability object (level C) of the general layer
* `lam`: the factor `λ`

The result is `IPSumForm` of the restricted objects on `roundDomain ℝ` with these functions. -/
theorem smLdSumIP_onRound_sumForm (C : GACObject ℝ) (lam : ℝ) :
    IPSumForm C.onRound (smLdSumIP C lam).onRound (roundDomain ℝ) id
      fun y => lam * Real.logb 2 y :=
  IPObject.onRound_sumForm C (smLdSumIP C lam) id (fun y => lam * Real.logb 2 y)
    fun _ _ _ _ _ => rfl

/-- **The candidate `λ ld ∑_g C^g` on the embedded model**: at every admissible pair of a model of
the Round domain and a robot policy, `I_h(s) = λ ld ∑_{g ∈ 𝒢_h} C_h^g(s)`, the sum over the listed
goals; with `λ = 1` this is the EMPO paper's equation (2) at `ζ = 1`.

* `C`: the capability object (level C) of the general layer
* `lam`: the factor `λ`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the paper's states, the robot's and the
  humans' actions and the goal labels (implicit)
* `M`: the model of the Round domain over ℝ
* `πr`: the robot's policy
* `hM`: the pair is admissible in the Round domain
* `h`: the human
* `s`: the paper's state

The result is that equation for the restricted objects. -/
theorem smLdSumIP_onRound (C : GACObject ℝ) (lam : ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (hM : Adm (roundDomain ℝ) M πr)
    (h : Fin n) (s : St) :
    (smLdSumIP C lam).onRound.val M πr h s
      = lam * Real.logb 2 (((M.goals h).map fun g => C.onRound.val M πr h g s).sum) :=
  smLdSumIP_onRound_sumForm C lam M πr h s hM

/-! ### Level P -/

/-- A sum over an image list with weights 1, as a sum over the list.

* `α`, `β`: the entries of the list and of its image (implicit)
* `l`: the list
* `φ`: the map of the entries
* `w`: the weights
* `j`: the summand
* `hw`: every weight is 1
* `H`: the outer function, of the length and the sum

The result is `H |φ l| (∑_{b ∈ φ l} w b · j b) = H |l| (∑_{a ∈ l} j (φ a))`. -/
theorem embIP_outer {α β : Type} (l : List α) (φ : α → β) (w j : β → ℝ) (hw : ∀ b, w b = 1)
    (H : ℕ → ℝ → ℝ) :
    H (l.map φ).length (((l.map φ).map fun b => w b * j b).sum)
      = H l.length ((l.map fun a => j (φ a)).sum) := by
  simp [List.map_map, Function.comp_def, hw]

/-- The log-sum of a list of positive numbers plus `κ ld n` is the log-mean, `n` the length (also
for the empty list, where both sides are 0).

* `κ`: the factor
* `l`: the list
* `hl`: every entry is positive

The result is `−κ ld (∑ l) + κ ld n = −κ ld ((∑ l) / n)`. -/
theorem embIP_logMean (κ : ℝ) (l : List ℝ) (hl : ∀ x ∈ l, 0 < x) :
    -κ * Real.logb 2 l.sum + κ * Real.logb 2 (l.length : ℝ)
      = -κ * Real.logb 2 (l.sum / (l.length : ℝ)) := by
  rcases eq_or_ne l [] with rfl | hne
  · simp
  · have hS : l.sum ≠ 0 := (List.sum_pos l hl hne).ne'
    have hlen : l.length ≠ 0 := by simpa using hne
    have hn : (l.length : ℝ) ≠ 0 := by exact_mod_cast hlen
    rw [Real.logb_div hS hn]
    ring

/-- **An aggregate of the form `H_n (∑_h w_h e(I_h))` carries over to the embedded model.**  If an
aggregate `P` of the general layer is `H_n (∑_h w_h e(I_h))`, over the humans counted at the state,
`n` their number and `w_h` the weight of the record, in every model, then on the Round domain the
restricted aggregate is `outerSumPP` of the restricted individual power:
`P(s) = H_n (∑_{h ∈ who} e(I_h(s)))`; every weight of the record of the image is 1.

* `I`: the individual power object (level I) of the general layer
* `P`: the aggregate object (level P) of the general layer
* `e`: the inner function, applied to each individual power
* `H`: the outer function, of the number of counted humans and the sum
* `hP`: `P` has that form in every world model `W` with record `Hm`, profile `π`, counted humans
  `who` and state `x`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the paper's states, the robot's and the
  humans' actions and the goal labels (implicit)
* `M`: the model of the Round domain over ℝ
* `πr`: the robot's policy
* `who`: the counted humans
* `s`: the paper's state

The result is `P.onRound.val M πr who s = (outerSumPP I.onRound e H).val M πr who s`. -/
theorem PPObject.onRound_outerSum (I : IPObject ℝ) (P : PPObject ℝ) (e : ℝ → ℝ)
    (H : ℕ → ℝ → ℝ)
    (hP : ∀ {S : GameSig} {Γ A X : Type} (W : WorldModel S X ℝ)
      (Hm : HumanModel S (GoalSet Γ A X ℝ) A X ℝ) (π : Profile S ℝ) (who : X → List S.M)
      (x : X), P.val W Hm π who x
        = H (who x).length (((who x).map fun h => Hm.weight h * e (I.val W Hm π h x)).sum))
    {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (who : List (Fin n)) (s : St) :
    P.onRound.val M πr who s = (outerSumPP I.onRound e H).val M πr who s := by
  refine (hP _ _ _ _ _).trans ?_
  refine embIP_outer who RoundMover.human _ _ ?_ H
  exact fun _ => rfl

/-- **The log-sum candidate on the embedded model** is the log-sum aggregate of the Round domain:
`P(s) = −κ ld ∑_{h ∈ who} 2^(−ξ I_h(s))`; with `κ = 1` this is the EMPO paper's equation (3).

* `I`: the individual power object (level I) of the general layer
* `κ`, `ξ`: the factors of the form
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the paper's states, the robot's and the
  humans' actions and the goal labels (implicit)
* `M`: the model of the Round domain over ℝ
* `πr`: the robot's policy
* `who`: the counted humans
* `s`: the paper's state

The result is `(smWLogSumPP I κ ξ).onRound.val M πr who s = (logSumPP I.onRound κ ξ).val M πr who
s`. -/
theorem smWLogSumPP_onRound (I : IPObject ℝ) (κ ξ : ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (who : List (Fin n)) (s : St) :
    (smWLogSumPP I κ ξ).onRound.val M πr who s = (logSumPP I.onRound κ ξ).val M πr who s :=
  PPObject.onRound_outerSum I (smWLogSumPP I κ ξ) (fun x => (2 : ℝ) ^ (-(ξ * x)))
    (fun _ S => -κ * Real.logb 2 S) (fun _ _ _ _ _ => rfl) M πr who s

/-- **The log-mean candidate on the embedded model** is the log-mean aggregate of the Round
domain: `P(s) = −κ ld ((1 / n) ∑_{h ∈ who} 2^(−ξ I_h(s)))`, `n` the number of counted humans.

* `I`: the individual power object (level I) of the general layer
* `κ`, `ξ`: the factors of the form
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the paper's states, the robot's and the
  humans' actions and the goal labels (implicit)
* `M`: the model of the Round domain over ℝ
* `πr`: the robot's policy
* `who`: the counted humans
* `s`: the paper's state

The result is `(smLogMeanPP I κ ξ).onRound.val M πr who s = (logMeanPP I.onRound κ ξ).val M πr who
s`. -/
theorem smLogMeanPP_onRound (I : IPObject ℝ) (κ ξ : ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (who : List (Fin n)) (s : St) :
    (smLogMeanPP I κ ξ).onRound.val M πr who s = (logMeanPP I.onRound κ ξ).val M πr who s := by
  have h1 := PPObject.onRound_outerSum I (smLogMeanPP I κ ξ) (fun x => (2 : ℝ) ^ (-(ξ * x)))
    (fun n S => -κ * Real.logb 2 S + κ * Real.logb 2 n) (fun _ _ _ _ _ => rfl) M πr who s
  have h2 := embIP_logMean κ (who.map fun h => (2 : ℝ) ^ (-(ξ * I.onRound.val M πr h s)))
    (fun x hx => by
      obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx
      exact Real.rpow_pos_of_pos two_pos _)
  rw [List.length_map] at h2
  exact h1.trans h2

end SafeAgents

import Trial.Power.PolicyModelRoundSwitchEvil

/-!
# Trial: The EMPO paper's metric if the policy may turn harmful: two ways to compute it agree

The EMPO paper's metric on a model `M` of the Round domain, with its capability on the switching
basis (ruling 74 (c)): every level is read off one value of the joint backward induction,
`RoundModel.switchingValue`, whose per-state term is the paper's `2^(−η P)`.

* `RoundModel.paperIPOf`, `RoundModel.paperPPOf`: the paper's equations (2) and (3) as functions of
  the capabilities at a state; `RoundModel.paperPP_of_cap`: the paper's objects are of this form.
* `RoundModel.switchingValue_eq_paperPP`: **levels I and P**, computed on `M.withSwitch p` under the
  switching behaviour, from both flags.
* `RoundModel.switchingValue_eq_paperT`, `RoundModel.switchingValue_eq_paperL`: **level T** along
  every list of states, and **level L for `ρ = 1`**, for every object of capability whose values are
  the components before the change.  The path law of L is that of the planned policy on `M`.
* `RoundModel.CarriesLevels`: the statement for all five levels at once.  It holds for the change
  to a reference policy, on the object `RoundGACObject.switching (paperC γh) p ρ`
  (`RoundModel.switchingValue_paper`), and for the change to an adversary, on every object with
  `RoundGACObject.IsSwitchEvilOf (paperC γh) B p` (`RoundModel.switchingValue_paper_evil`).
* `RoundModel.switchValue_perTime_paper`, `RoundModel.switchValue_perTime_paper_evil`: the same for
  the switching basis with a rate of the change per unit of time.

The levels C, I, P and T do not contain `ρ`.  For `ρ ≠ 1` the paper's L is still a function of the
values of T along the trajectories of `M`, hence of the components; that the aggregate of the
recursion is `2^(−L)` is claimed for `ρ = 1` only; for `ρ = 2` its square is not `2^(−L)`
(`not_aggregateGivesRhoTwo` in `Trial/Power/PolicyModelRoundSwitchPath.lean`).
-/

namespace SafeAgents

open EventGameForm

variable {n : ℕ} {St Ar Ah Γ : Type}

/-! ### Individual and aggregate power as functions of the capabilities -/

/-- The paper's **individual power as a function of the capabilities** at a state (its equation
(2)): `I_h = ld ∑_g c(h, g)^ζ`, over the listed goals of `h`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans' actions,
  the goal labels
* `M`: the model of the Round domain, read for its lists of goals
* `ζ`: the exponent of the capability
* `h`: the human
* `c`: the capabilities, for each human and goal

The result is a real number. -/
noncomputable def RoundModel.paperIPOf (M : RoundModel n St Ar Ah Γ ℝ) (ζ : ℝ) (h : Fin n)
    (c : Fin n × Γ → ℝ) : ℝ :=
  Real.logb 2 (((M.goals h).map fun g => c (h, g) ^ ζ).sum)

/-- The paper's **present aggregate power as a function of the capabilities** at a state (its
equation (3)): `P = −ld ∑_h 2^(−ξ I_h)`, over the counted humans.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `ζ`, `c`: as in `RoundModel.paperIPOf`
* `ξ`: the weight of individual power
* `who`: the list of the counted humans

The result is a real number. -/
noncomputable def RoundModel.paperPPOf (M : RoundModel n St Ar Ah Γ ℝ) (ζ ξ : ℝ)
    (who : List (Fin n)) (c : Fin n × Γ → ℝ) : ℝ :=
  -Real.logb 2 ((who.map fun h => (2 : ℝ) ^ (-(ξ * M.paperIPOf ζ h c))).sum)

/-- The paper's individual and aggregate power, built on any object of capability, are these
functions of its values at the state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`: as in `RoundModel.paperIPOf`
* `B`: the object of capability
* `π`, `s`: the robot's policy and the state
* `c`, `hB`: the values of `B` there, for the listed goals
* `ζ`, `ξ`: the exponent of the capability and the weight of individual power

The result is the pair of the equations for the two levels. -/
theorem RoundModel.paperPP_of_cap (M : RoundModel n St Ar Ah Γ ℝ) {B : RoundGACObject ℝ}
    {π : St → FinDist ℝ Ar} {s : St} {c : Fin n × Γ → ℝ}
    (hB : ∀ h, ∀ g ∈ M.goals h, B.val M π h g s = c (h, g)) (ζ ξ : ℝ) :
    (∀ h, (paperI B ζ).val M π h s = M.paperIPOf ζ h c) ∧
      ∀ who, (paperP (paperI B ζ) ξ).val M π who s = M.paperPPOf ζ ξ who c := by
  have hI : ∀ h, (paperI B ζ).val M π h s = M.paperIPOf ζ h c := fun h =>
    congrArg (fun l : List ℝ => Real.logb 2 l.sum) (List.map_congr_left fun g hg => by
      show B.val M π h g s ^ ζ = c (h, g) ^ ζ
      rw [hB h g hg])
  exact ⟨hI, fun who => congrArg (fun l : List ℝ => -Real.logb 2 l.sum)
    (List.map_congr_left fun h _ => by
      show (2 : ℝ) ^ (-(ξ * (paperI B ζ).val M π h s)) = (2 : ℝ) ^ (-(ξ * M.paperIPOf ζ h c))
      rw [hI h])⟩

/-! ### The levels -/

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] {M : RoundModel n St Ar Ah Γ ℝ}
  {p γh γr ζ ξ η : ℝ} {who : List (Fin n)}
  {planned alt : Fin n × Γ → PolicyModel M.sig (RoundState St Ar Ah) ℝ ((Fin n × Γ → ℝ) × ℝ)}
  {path : PolicyModel M.sig (RoundState St Ar Ah) ℝ ((Fin n × Γ → ℝ) × ℝ)}
  {V : RoundState St Ar Ah → (Bool × (Fin n × Γ) → ℝ) × ℝ} {πr α : St → FinDist ℝ Ar}

/-- **Levels I and P**: the paper's individual and aggregate power, computed on the model with the
flag under the switching behaviour, are the functions (2) and (3) of the components of the
switching basis, from both flags.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `p`, `γh`, `γr`: as in `RoundModel.switchingValue`, over ℝ
* `F`: the per-state term, which is arbitrary here
* `hM`, `hp0`, `hp1`: the laws of the model; the probability of the change is between 0 and 1
* `πr`, `α`, `hr`, `hα`: the planned policy and the alternative, policies on the robot's menu
* `path`, `hp`: the policy model for the path law, with its laws
* `V`, `hV`: the value of the switching basis
* `ζ`, `ξ`: the parameters of the two levels
* `z`: the state and whether the change has happened

The result is the pair of the equations for the two levels. -/
theorem RoundModel.switchingValue_eq_paperPP {F : St → (Fin n × Γ → ℝ) → ℝ} (hM : M.WF)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : IsPolicy M.robotMenu πr) (hα : IsPolicy M.robotMenu α)
    (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γr F (fun _ => M.robotPlays πr) (fun _ => M.robotPlays α) path)
    (ζ ξ : ℝ) (z : St × Bool) :
    (∀ h, (paperIP γh ζ).val (M.withSwitch p) (RoundModel.switchPolicy πr α) h z
        = M.paperIPOf ζ h fun i => (V (.round z.1)).1 (z.2, i)) ∧
      ∀ who, (paperPP γh ζ ξ).val (M.withSwitch p) (RoundModel.switchPolicy πr α) who z
        = M.paperPPOf ζ ξ who fun i => (V (.round z.1)).1 (z.2, i) :=
  (M.withSwitch p).paperPP_of_cap (c := fun i => (V (.round z.1)).1 (z.2, i)) (fun _ _ hg =>
    (RoundModel.switchingValue_eq_paperC hM hp0 hp1 hr (fun _ => hα) hp hV hg z).symm) ζ ξ

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- **Level T**: the paper's trajectory power along any list of states, built on an object of
capability whose values are the components before the change, is the discounted sum of the
per-state terms `2^(−η P)` of the switching basis, on the logarithmic scale.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `γr`: as in `RoundModel.switchingValue`, over ℝ
* `V`: the values of the states of the form
* `πr`: the planned policy
* `B`, `hB`: the object of capability, whose values on `M` are the components of `V` before the
  change, for the listed goals
* `ζ`, `ξ`, `η`, `who`: the parameters of the levels I, P and T and the counted humans
* `s`, `rest`: the start and the later states

The result is the equation for `paperT`. -/
theorem RoundModel.switchingValue_eq_paperT {B : RoundGACObject ℝ}
    (hB : ∀ h, ∀ g ∈ M.goals h, ∀ s, B.val M πr h g s = (V (.round s)).1 (false, (h, g)))
    (γr ζ ξ η : ℝ) (who : List (Fin n)) (s : St) (rest : List St) :
    (paperT (paperP (paperI B ζ) ξ) γr η).val M πr who s rest
      = -Real.logb 2 (discSum γr ((s :: rest).map fun s' =>
        (2 : ℝ) ^ (-(η * M.paperPPOf ζ ξ who fun i => (V (.round s')).1 (false, i))))) := by
  show -Real.logb 2 (discSum γr (((s :: rest).map fun s' =>
    (paperP (paperI B ζ) ξ).val M πr who s').map fun x => (2 : ℝ) ^ (-(η * x)))) = _
  rw [List.map_map]
  refine congrArg (fun l => -Real.logb 2 (discSum γr l)) (List.map_congr_left fun s' _ => ?_)
  show (2 : ℝ) ^ (-(η * (paperP (paperI B ζ) ξ).val M πr who s')) = _
  rw [(M.paperPP_of_cap (c := fun i => (V (.round s')).1 (false, i))
    (fun h g hg => hB h g hg s') ζ ξ).2 who]

/-- **Level L for `ρ = 1`**: the aggregate of the switching basis is `2^(−L)`, for the paper's
long-term power `L` built on an object of capability whose values are the components before the
change.  Its path law is that of the planned policy on `M`.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `p`, `γh`, `γr`: as in `RoundModel.switchingValue`, over ℝ
* `hM`: the laws of the model
* `planned`, `alt`, `hpl`, `ha`: the policy models before and after the change, with their laws
* `πr`, `hr`: the planned policy, a policy on the robot's menu
* `hγr`: the robot's discount factor is not negative
* `who`, `hwho`, `hne`: the counted humans, a list without repetitions that is not empty
* `V`, `hV`: the value of the switching basis with the per-state term `2^(−η P)`
* `B`, `hB`: the object of capability, whose values on `M` are the components before the change
* `ζ`, `ξ`, `η`: the parameters of the levels I, P and T
* `s`: the state

The result is the equation for `paperL` with `ρ = 1`. -/
theorem RoundModel.switchingValue_eq_paperL (hM : M.WF) (hpl : ∀ i, (planned i).IsModel M.toGame)
    (ha : ∀ i, (alt i).IsModel M.toGame) (hr : IsPolicy M.robotMenu πr) (hγr : 0 ≤ γr)
    (hwho : who.Nodup) (hne : who ≠ [])
    (hV : V = M.switchingValue p γh γr (fun _ c => (2 : ℝ) ^ (-(η * M.paperPPOf ζ ξ who c)))
      planned alt (M.robotPlays πr)) {B : RoundGACObject ℝ}
    (hB : ∀ h, ∀ g ∈ M.goals h, ∀ s, B.val M πr h g s = (V (.round s)).1 (false, (h, g)))
    (s : St) :
    (V (.round s)).2
      = (2 : ℝ) ^ (-((paperL (paperT (paperP (paperI B ζ) ξ) γr η) 1).val M πr who s)) := by
  have hc : (fun s => (2 : ℝ) ^ (-(η * M.paperPPOf ζ ξ who fun i => (V (.round s)).1 (false, i))))
      = fun s => (2 : ℝ) ^ (-(η * (paperP (paperI B ζ) ξ).val M πr who s)) := funext fun s => by
    rw [(M.paperPP_of_cap (c := fun i => (V (.round s)).1 (false, i))
      (fun h g hg => hB h g hg s) ζ ξ).2 who]
  have h := RoundModel.lpBellman_two_rpow_eq (𝒟 := roundDomain ℝ) (fun _ _ _ _ _ _ h => h) hγr
    (one_mul 1) (one_mul 1) (paperT_tpOfSeq (paperP (paperI B ζ) ξ) γr η _)
    (paperL_lpOfLaw (paperT (paperP (paperI B ζ) ξ) γr η) 1 _) ⟨hM, hr⟩ hwho hne s
  rw [one_mul] at h
  exact (RoundModel.switchingValue_eq_longCost hM hpl ha hr hV s).trans
    ((congrArg (fun c => M.longCost πr M.joint γr c s) hc).trans h.symm)

/-! ### All levels at once -/

/-- **`V` carries the five levels of the paper's metric with `ρ = 1`**, built on the object of
capability `B`, at every state of the model `M`.  The levels are those of the task: capability (C),
individual power (I), present aggregate power (P), trajectory power (T) and long-term power (L).
Each is the paper's formula on `M`, with the path law of the policy `πr` at level L.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel.paperIPOf`
* `M`: the model of the Round domain
* `B`: the object of capability
* `γr`, `ζ`, `ξ`, `η`: the robot's discount factor and the parameters of the levels I, P and T
* `who`: the list of the counted humans
* `πr`: the robot's policy
* `V`: the values of the states of the form: the components (flag, human, goal) and the aggregate

The result is a proposition. -/
structure RoundModel.CarriesLevels {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
    (B : RoundGACObject ℝ) (γr ζ ξ η : ℝ) (who : List (Fin n)) (πr : St → FinDist ℝ Ar)
    (V : RoundState St Ar Ah → (Bool × (Fin n × Γ) → ℝ) × ℝ) : Prop where
  /-- C: the capability is the component before the change, for the listed goals

  * the parameters are those of `RoundModel.CarriesLevels`
  * `self`: the proof that `V` carries the levels
  * `s`, `h`, `g`: the state, the human and a listed goal of it -/
  capability : ∀ s h, ∀ g ∈ M.goals h, B.val M πr h g s = (V (.round s)).1 (false, (h, g))
  /-- I: individual power is the paper's function of these components

  * the parameters are those of `RoundModel.CarriesLevels`
  * `self`: the proof that `V` carries the levels
  * `s`, `h`: the state and the human -/
  individual : ∀ s h, (paperI B ζ).val M πr h s
    = M.paperIPOf ζ h fun i => (V (.round s)).1 (false, i)
  /-- P: present aggregate power is the paper's function of these components

  * the parameters are those of `RoundModel.CarriesLevels`
  * `self`: the proof that `V` carries the levels
  * `s`: the state -/
  present : ∀ s, (paperP (paperI B ζ) ξ).val M πr who s
    = M.paperPPOf ζ ξ who fun i => (V (.round s)).1 (false, i)
  /-- T: trajectory power along any list of states is the discounted sum of the terms `2^(−η P)`

  * the parameters are those of `RoundModel.CarriesLevels`
  * `self`: the proof that `V` carries the levels
  * `s`, `rest`: the start and the later states -/
  trajectory : ∀ s rest, (paperT (paperP (paperI B ζ) ξ) γr η).val M πr who s rest
    = -Real.logb 2 (discSum γr ((s :: rest).map fun s' =>
      (2 : ℝ) ^ (-(η * M.paperPPOf ζ ξ who fun i => (V (.round s')).1 (false, i)))))
  /-- L with `ρ = 1`: the aggregate is `2^(−L)`

  * the parameters are those of `RoundModel.CarriesLevels`
  * `self`: the proof that `V` carries the levels
  * `s`: the state -/
  longTerm : ∀ s, (V (.round s)).2
    = (2 : ℝ) ^ (-((paperL (paperT (paperP (paperI B ζ) ξ) γr η) 1).val M πr who s))

/-- The switching basis carries the five levels of the paper's metric on every object of capability
whose values are the components before the change.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `p`, `γh`, `γr`, `ζ`, `ξ`, `η`, `hM`, `planned`, `alt`, `hpl`,
  `ha`, `πr`, `hr`, `hγr`, `who`, `hwho`, `hne`, `V`, `hV`, `B`, `hB`: as in
  `RoundModel.switchingValue_eq_paperL`

The result is `M.CarriesLevels B γr ζ ξ η who πr V`. -/
theorem RoundModel.switchingValue_carriesLevels (hM : M.WF)
    (hpl : ∀ i, (planned i).IsModel M.toGame) (ha : ∀ i, (alt i).IsModel M.toGame)
    (hr : IsPolicy M.robotMenu πr) (hγr : 0 ≤ γr) (hwho : who.Nodup) (hne : who ≠ [])
    (hV : V = M.switchingValue p γh γr (fun _ c => (2 : ℝ) ^ (-(η * M.paperPPOf ζ ξ who c)))
      planned alt (M.robotPlays πr)) {B : RoundGACObject ℝ}
    (hB : ∀ h, ∀ g ∈ M.goals h, ∀ s, B.val M πr h g s = (V (.round s)).1 (false, (h, g))) :
    M.CarriesLevels B γr ζ ξ η who πr V where
  capability s h g hg := hB h g hg s
  individual s := (M.paperPP_of_cap (c := fun i => (V (.round s)).1 (false, i))
    (fun h g hg => hB h g hg s) ζ ξ).1
  present s := (M.paperPP_of_cap (c := fun i => (V (.round s)).1 (false, i))
    (fun h g hg => hB h g hg s) ζ ξ).2 who
  trajectory := RoundModel.switchingValue_eq_paperT hB γr ζ ξ η who
  longTerm := RoundModel.switchingValue_eq_paperL hM hpl ha hr hγr hwho hne hV hB

/-- **The paper's metric with the change to a reference policy** (ruling 74 (c), "defunct"): the
values of the switching basis carry the levels C, I, P, T and L with `ρ = 1`, built on the library's
object `RoundGACObject.switching (paperC γh) p ρ`, the paper's capability on `M.withSwitch p`.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `p`, `γh`, `γr`: as in `RoundModel.switchingValue`, over ℝ
* `hM`, `hp0`, `hp1`: the laws of the model; the probability of the change is between 0 and 1
* `πr`, `hr`: the planned policy, a policy on the robot's menu
* `ρ`, `hρ`: the reference policy of every model, which is a policy of `M`
* `hγr`: the robot's discount factor is not negative
* `ζ`, `ξ`, `η`: the parameters of the levels I, P and T
* `who`, `hwho`, `hne`: the counted humans, a list without repetitions that is not empty
* `V`, `hV`: the value of the switching basis with the per-state term `2^(−η P)`

The result is `RoundModel.CarriesLevels` for that object. -/
theorem RoundModel.switchingValue_paper (hM : M.WF) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : IsPolicy M.robotMenu πr) {ρ : RoundReference ℝ} (hρ : IsPolicy M.robotMenu (ρ M))
    (hγr : 0 ≤ γr) (hwho : who.Nodup) (hne : who ≠ [])
    (hV : V = M.switchingValue p γh γr (fun _ c => (2 : ℝ) ^ (-(η * M.paperPPOf ζ ξ who c)))
      (fun _ => M.robotPlays πr) (fun _ => M.robotPlays (ρ M)) (M.robotPlays πr)) :
    M.CarriesLevels ((paperC γh).switching p ρ) γr ζ ξ η who πr V :=
  RoundModel.switchingValue_carriesLevels hM (fun _ => M.robotPlays_isModel hr)
    (fun _ => M.robotPlays_isModel hρ) hr hγr hwho hne hV fun _ _ hg s =>
      (RoundModel.switchingValue_eq_paperC hM hp0 hp1 hr (fun _ => hρ) (M.robotPlays_isModel hr)
        hV hg (s, false)).symm

/-- **The paper's metric with the change to an adversary** (ruling 74 (c), "evil"): the values of
the switching basis carry the levels C, I, P, T and L with `ρ = 1`, built on every object that is
the library's switching form to an adversary of the paper's capability.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `p`, `γh`, `γr`, `hM`, `hp0`, `hp1`, `πr`, `hr`, `hγr`, `ζ`, `ξ`,
  `η`, `who`, `hwho`, `hne`: as in `RoundModel.switchingValue_paper`
* `hγ`: the humans' discount factor is not negative
* `t`, `ht`: the tie rule of the adversary, with its laws
* `V`, `hV`: the value of the switching basis with the adversary of each aim as the alternative
* `B`, `hB`: the object, with `RoundGACObject.IsSwitchEvilOf (paperC γh) B p`

The result is `RoundModel.CarriesLevels` for `B`. -/
theorem RoundModel.switchingValue_paper_evil (hM : M.WF) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hγ : 0 ≤ γh) (hr : IsPolicy M.robotMenu πr) {t : TieRule ℝ (RoundAct Ar Ah)} (ht : t.IsTie)
    (hγr : 0 ≤ γr) (hwho : who.Nodup) (hne : who ≠ [])
    (hV : V = M.switchingValue p γh γr (fun _ c => (2 : ℝ) ^ (-(η * M.paperPPOf ζ ξ who c)))
      (fun _ => M.robotPlays πr) (fun i => PolicyModel.adversary M.toGame t i) (M.robotPlays πr))
    {B : RoundGACObject ℝ} (hB : (paperC γh).IsSwitchEvilOf B p) :
    M.CarriesLevels B γr ζ ξ η who πr V :=
  RoundModel.switchingValue_carriesLevels hM (fun _ => M.robotPlays_isModel hr)
    (fun i => PolicyModel.adversary_isModel M.toGame ht i) hr hγr hwho hne hV fun _ _ hg s =>
      RoundModel.switchingValue_eq_switchEvil hM hp0 hp1 hγ hr ht (M.robotPlays_isModel hr)
        hV hB hg s

/-! ### A change with a rate per unit of time -/

/-- **The corollary for the switching basis with a rate per unit of time**, change to a reference
policy (rulings 69 (d), 74 (c) and 75): its values carry the five levels of the paper's metric with
`ρ = 1`, where the flag of `RoundModel.withSwitch` is drawn once per round with probability
`1 - sw.factor 1`.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `hM`, `πr`, `hr`, `ρ`, `hρ`, `γr`, `hγr`, `ζ`, `ξ`, `η`, `who`,
  `hwho`, `hne`: as in `RoundModel.switchingValue_paper`
* `dh`: the humans' discount rate with its factor function
* `sw`: the rate of the change per unit of time with its factor function
* `h0`, `h1`: the probability of no change in one unit of time lies between 0 and 1

The result is `RoundModel.CarriesLevels` for `switchValue` with the weights `SwitchWeights.perTime`,
built on `RoundGACObject.switching (paperC (dh.factor 1)) (1 - sw.factor 1) ρ`. -/
theorem RoundModel.switchValue_perTime_paper (hM : M.WF) (dh sw : Discount ℝ)
    (h0 : 0 ≤ sw.factor 1) (h1 : sw.factor 1 ≤ 1) (hr : IsPolicy M.robotMenu πr)
    {ρ : RoundReference ℝ} (hρ : IsPolicy M.robotMenu (ρ M)) (hγr : 0 ≤ γr) (hwho : who.Nodup)
    (hne : who ≠ []) :
    M.CarriesLevels ((paperC (dh.factor 1)).switching (1 - sw.factor 1) ρ) γr ζ ξ η who πr
      (switchValue M.toGame
        (M.powerData (dh.factor 1) γr fun _ c => (2 : ℝ) ^ (-(η * M.paperPPOf ζ ξ who c)))
        (.perTime M.toGame (fun _ => dh) sw M.missed) (fun _ => M.robotPlays πr)
        (fun _ => M.robotPlays (ρ M)) (M.robotPlays πr)) :=
  RoundModel.switchingValue_paper hM (sub_nonneg.2 h1) (sub_le_self _ h0) hr hρ hγr hwho hne
    (M.switchValue_perTime dh sw γr _ _ _ _)

/-- **The corollary for the switching basis with a rate per unit of time**, change to an adversary.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `hM`, `πr`, `hr`, `t`, `ht`, `γr`, `hγr`, `ζ`, `ξ`, `η`, `who`,
  `hwho`, `hne`, `B`: as in `RoundModel.switchingValue_paper_evil`
* `dh`, `sw`, `h0`, `h1`: as in `RoundModel.switchValue_perTime_paper`
* `hd`: the humans' discount factor per round is not negative
* `hB`: `B` is the switching form to an adversary, for the probability `1 - sw.factor 1` per round

The result is `RoundModel.CarriesLevels` for `switchValue` with the weights `SwitchWeights.perTime`,
built on `B`. -/
theorem RoundModel.switchValue_perTime_paper_evil (hM : M.WF) (dh sw : Discount ℝ)
    (hd : 0 ≤ dh.factor 1) (h0 : 0 ≤ sw.factor 1) (h1 : sw.factor 1 ≤ 1)
    (hr : IsPolicy M.robotMenu πr) {t : TieRule ℝ (RoundAct Ar Ah)} (ht : t.IsTie) (hγr : 0 ≤ γr)
    (hwho : who.Nodup) (hne : who ≠ []) {B : RoundGACObject ℝ}
    (hB : (paperC (dh.factor 1)).IsSwitchEvilOf B (1 - sw.factor 1)) :
    M.CarriesLevels B γr ζ ξ η who πr
      (switchValue M.toGame
        (M.powerData (dh.factor 1) γr fun _ c => (2 : ℝ) ^ (-(η * M.paperPPOf ζ ξ who c)))
        (.perTime M.toGame (fun _ => dh) sw M.missed) (fun _ => M.robotPlays πr)
        (fun i => PolicyModel.adversary M.toGame t i) (M.robotPlays πr)) :=
  RoundModel.switchingValue_paper_evil hM (sub_nonneg.2 h1) (sub_le_self _ h0) hd hr ht hγr hwho
    hne (M.switchValue_perTime dh sw γr _ _ _ _) hB

end SafeAgents

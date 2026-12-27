import SafeAgents.Rules.FixedPoint
import SafeAgents.Rules.ReferenceStart

/-!
# The versions that read the start state have a solution: one equation for one number

For the two versions of `SafeAgents/Rules/ReferenceStart.lean` that read the long-term power `x =
L(s₀)` at the start state:

* `behaviours_cont`: at a given number `x` the rule is followed in one way `p_x`, by backward
  induction, and `p_x` depends continuously on `x`;
* **`start_equation`**: there is a continuous and bounded function `F` such that `x` belongs to a
  solution exactly if `F(x) = x`. This is all that is circular: one equation for one number, on the
  whole model;
* **`startRef_exists`**, **`startScale_exists`**: so both versions have a solution, in every whole
  model of the Round domain and for every start state;
* **`startOwn_exists`**, `startScale_own_exists`: with the own reference `r = L(s)` at every state
  the second version has a solution as well, if there are finitely many states. There the reference
  at each state is an unknown too, so this is one equation for the whole behaviour, and the proof
  uses Brouwer's theorem;
* `startRef_no_shortfall`: with the first version the restraint on power is silent at every state
  where all actions keep the start value `x`. If chance has raised the level above `x`, a later
  decline down to `x` is no shortfall;
* `startRef_own_at_start`: at the start state itself the version `startRef` solves the equation of
  the own version;
* `startRef_state`: at every state the behaviour follows the version `stateLevel` with the level
  `x`, so the axioms (K7), (K8), (K10) hold there in the reading `used`; `startRef_crisis`: where `x
  ≤ L_crit`, the assistance values play no role at any state, (K9).
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ A : Type}

/-- The numbers of the rule keep their signs with another positive `m₀`.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `m`: the new number
* `hm`: it is positive

The result is `(P.scaled m).Ok`. -/
theorem Par.Ok.scaled {P : Par} (hP : P.Ok) {m : ℝ} (hm : 0 < m) : (P.scaled m).Ok :=
  ⟨hP.beta_pos, hP.betaA_pos, hP.betaL_pos, hP.betaP_pos, hP.band_pos, hP.floor_pos, hm⟩

/-- The four versions with a continuous reference give rules that are regular, defined and
determined.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `V`: one of the four versions
* `hV`: that hypothesis

The result is these three properties. -/
theorem functionVersions_facts {P : Par} (hP : P.Ok) {V : Version A}
    (hV : V ∈ functionVersions A) : (familyRule V P).Regular ∧ AxiomK1 (familyRule V P) ∧
      AxiomK2 (familyRule V P) := by
  obtain ⟨-, -, -, h3, h4, h5, h6⟩ := versions_regular (A := A) hP
  rcases hV with rfl | rfl | rfl | rfl
  · exact ⟨h3, (powerOnly_meets hP).1, (powerOnly_meets hP).2.1⟩
  · exact ⟨h4, (softMaxRef_meets hP).1, (softMaxRef_meets hP).2.1⟩
  · exact ⟨h5, (softMeanRef_meets hP).1, (softMeanRef_meets hP).2.1⟩
  · exact ⟨h6, (stateLevel_meets hP).1, (stateLevel_meets hP).2.1⟩

/-- The laws of a situation do not speak of the levels.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `W`: the situation
* `hW`: its laws
* `v`: other levels

The result is the laws of the situation with these levels. -/
theorem Whole.Ok.withLevel {W : Whole n St Ar Ah Γ} (hW : W.Ok) (v : St → ℝ) :
    (W.withLevel v).Ok := ⟨hW.wf, hW.nodup, hW.ne_nil, hW.later⟩

/-- **The choice points at a state form a continuous family**, if the behaviour depends continuously
on a parameter at the states of lower rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `X`, `[TopologicalSpace X]`: the parameters, with a topology (`X` implicit)
* `L`, `hLc`: the object of long-term power, with `LPCont L` (`L` implicit)
* `W`, `hW`, `hA`: the situation (implicit), its laws, and that its assistance values depend
  continuously on the later choices
* `lev`, `hlev`: the levels for each parameter (implicit); they are continuous
* `p`, `hB`: a behaviour for each parameter (`p` implicit)
* `s`, `hs`: a state that is not terminal (`s` implicit)
* `hlow`: at the states of lower rank the behaviour is continuous in the parameter

The result is `ContPoints` for the menu at `s`. -/
theorem Whole.contPoints [DecidableEq St] {X : Type} [TopologicalSpace X] {L : RoundLPObject ℝ}
    (hLc : LPCont L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) (hA : W.ContAssist) {lev : X → St → ℝ}
    (hlev : ∀ s, Continuous fun x => lev x s) {p : X → St → Ar → ℝ}
    (hB : ∀ x, W.Behaviour (p x)) {s : St} (hs : W.model.terminal s = false)
    (hlow : ∀ s', W.model.rank s' < W.model.rank s → W.model.terminal s' = false →
      ∀ a, Continuous fun x => p x s' a) :
    ContPoints (W.model.robotMenu s) fun x => (W.withLevel (lev x)).point L (p x) s := by
  refine ⟨fun x => rfl, fun a ha => ?_, fun a _ => hA p hB s hlow a, fun y hy hyc => ?_, hlev s⟩
  · refine continuous_expect (nextLaw W.model W.model.joint s a)
      (f := fun x s' => L.val W.model (W.policy (p x)) W.who s') fun y hy => ?_
    have hlt := nextLaw_rank_lt hW.wf hW.wf.joint_joint hs ha hy
    exact hLc W hW.wf hW.nodup hW.ne_nil p hB y fun s' hs' =>
      hlow s' (hs'.elim (fun h => h.trans hlt) fun h => h ▸ hlt)
  · refine Continuous.congr ?_ fun x => (congrArg (fun π => L.val W.model π W.who s)
      (W.choiceAt_policy (p x) hs (y x))).symm
    refine hLc W hW.wf hW.nodup hW.ne_nil (fun x => Function.update (p x) s (y x))
      (fun x s' hs' => ?_) s fun s' hs' hte b => ?_
    · by_cases h : s' = s
      · subst h
        rw [Function.update_self]
        exact hy x
      · rw [Function.update_of_ne h]
        exact hB x s' hs'
    · rcases hs' with h | h
      · have hne' : s' ≠ s := fun e => by
          rw [e] at h
          exact lt_irrefl _ h
        simp only [Function.update_of_ne hne']
        exact hlow s' h hte b
      · subst h
        simp only [Function.update_self]
        exact hyc b

/-- **The behaviour depends continuously on the number**, at every state that is not terminal.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `L`: the object of long-term power
* `hLc`: `LPCont L`
* `W`: the situation
* `hW`, `hA`: its laws, and that its assistance values depend continuously on the later choices
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `V`: one of the four versions with a continuous reference
* `hV`: that hypothesis
* `m`: the number `m₀` as a function of `x`
* `hm`: it is continuous
* `lev`: the levels as a function of `x`
* `hlev`: they are continuous
* `p`: a behaviour for each `x`
* `hp`: it follows the rule with the numbers that `x` gives
* `s`: a state; the unnamed hypothesis after it says that it is not terminal

The result is that every probability at `s` is continuous in `x`. -/
theorem behaviours_cont [DecidableEq St] {L : RoundLPObject ℝ} (hLc : LPCont L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) (hA : W.ContAssist) {P : Par} (hP : P.Ok) {V : Version Ar}
    (hV : V ∈ functionVersions Ar) {m : ℝ → ℝ} (hm : Continuous m) {lev : ℝ → St → ℝ}
    (hlev : ∀ s, Continuous fun x => lev x s) {p : ℝ → St → Ar → ℝ}
    (hp : ∀ x, Follows (familyRule V (P.scaled (m x))) L (W.withLevel (lev x)) (p x)) (s : St) :
    W.model.terminal s = false → ∀ a, Continuous fun x => p x s a := by
  induction hr : W.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    intro hs a
    have hB : ∀ x, W.Behaviour (p x) := fun x => (hp x).1
    have hlow : ∀ s', W.model.rank s' < W.model.rank s → W.model.terminal s' = false →
        ∀ a, Continuous fun x => p x s' a := fun s' h ht => ih _ h s' rfl ht
    obtain ⟨hne, hn⟩ := hW.wf.form.robotMenu_ok s hs
    have hc := Whole.contPoints hLc hW hA hlev hB hs hlow
    obtain ⟨ρ, hρ, hρ'⟩ := functionVersions_ref hP hne hn hc m hV
    refine (continuous_family_law hP hne hn hc hm hρ a).congr fun x => ?_
    obtain ⟨r, hr, e⟩ := (hp x).2 s hs
    rw [e, (hρ' x r).1 hr]

/-- **The equation for one number.** The versions that read the long-term power `x` at the start
state have the solutions of `F(x) = x` for one continuous and bounded function `F` of one real
variable: the long-term power at the start under the behaviour that the number `x` gives.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `L`, `hLc`, `W`, `hW`, `hA`, `P`, `hP`, `V`, `hV`,
  `m`, `hm`, `lev`, `hlev`: as in `behaviours_cont`
* `hL`: `LPFits L`
* `hm0`: the number `m₀` is positive for every `x`
* `s₀`: the start state

The result is that function `F`. -/
theorem start_equation [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L) (hLc : LPCont L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) (hA : W.ContAssist) {P : Par} (hP : P.Ok) {V : Version Ar}
    (hV : V ∈ functionVersions Ar) {m : ℝ → ℝ} (hm : Continuous m) (hm0 : ∀ x, 0 < m x)
    {lev : ℝ → St → ℝ} (hlev : ∀ s, Continuous fun x => lev x s) (s₀ : St) :
    ∃ F : ℝ → ℝ, Continuous F ∧ (∃ B, ∀ x, |F x| ≤ B) ∧ ∀ x,
      (∃ p, StartSolves V (fun x => P.scaled (m x)) lev L W s₀ p x) ↔ F x = x := by
  have hex : ∀ x, ∃ p, Follows (familyRule V (P.scaled (m x))) L (W.withLevel (lev x)) p := fun x =>
    have h := functionVersions_facts (hP.scaled (hm0 x)) hV
    follows_exists hL (hW.withLevel _) h.1 h.2.1
  choose p hp using hex
  have hB : ∀ x, W.Behaviour (p x) := fun x => (hp x).1
  obtain ⟨B, hBd⟩ := lp_bounded hLc hW.wf hW.nodup hW.ne_nil s₀
  refine ⟨fun x => L.val W.model (W.policy (p x)) W.who s₀,
    hLc W hW.wf hW.nodup hW.ne_nil p hB s₀ fun s' _ ht =>
      behaviours_cont hLc hW hA hP hV hm hlev hp s' ht,
    ⟨B, fun x => hBd _ (hB x)⟩, fun x => ⟨?_, fun h => ⟨p x, hp x, h⟩⟩⟩
  rintro ⟨q, hq, hx⟩
  have h := functionVersions_facts (hP.scaled (hm0 x)) hV
  have e : W.policy q = W.policy (p x) := funext fun s =>
    W.policy_congr (N := W.model.rank s + 1) (fun s' _ ht =>
      follows_unique hL (hW.withLevel _) h.1 h.2.2 hq (hp x) s' ht) (Nat.lt_succ_self _)
  show L.val W.model (W.policy (p x)) W.who s₀ = x
  rw [← e]
  exact hx

/-- **There is a solution**, for all these versions, in every whole model and at every start state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: the number of people, the states, the actions of
  the robot and of the people, and the goals (implicit)
* `L`, `hL`, `hLc`: the long-term power (implicit); it fits the model and is continuous
* `W`, `hW`, `hA`: the situation (implicit); it obeys its laws, and its assistance values depend
  continuously on the later choices
* `P`, `hP`: the numbers of the rule (implicit), with the signs of `Par.Ok`
* `V`, `hV`: one of the four versions with a continuous reference (implicit)
* `m`, `hm`, `hm0`: the number `m₀` as a function of `x` (implicit), continuous and positive
* `lev`, `hlev`: the levels as a function of `x` (implicit); they are continuous
* `s₀`: the start state

The result is a behaviour and a number that solve the rule. -/
theorem start_exists [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L) (hLc : LPCont L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) (hA : W.ContAssist) {P : Par} (hP : P.Ok) {V : Version Ar}
    (hV : V ∈ functionVersions Ar) {m : ℝ → ℝ} (hm : Continuous m) (hm0 : ∀ x, 0 < m x)
    {lev : ℝ → St → ℝ} (hlev : ∀ s, Continuous fun x => lev x s) (s₀ : St) :
    ∃ p x, StartSolves V (fun x => P.scaled (m x)) lev L W s₀ p x := by
  obtain ⟨F, hF, ⟨B, hB⟩, h⟩ := start_equation hL hLc hW hA hP hV hm hm0 hlev s₀
  have h1 := fun x => abs_le.1 (hB x)
  obtain ⟨x, -, hx⟩ := exists_mem_Icc_isFixedPt (a := -B) (b := B) hF.continuousOn
    ((h1 0).1.trans (h1 0).2) (h1 _).1 (h1 _).2
  obtain ⟨p, hp⟩ := (h x).2 hx
  exact ⟨p, x, hp⟩

/-- **The start version of the reference has a solution in every whole model.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `L`, `hL`, `hLc`, `W`, `hW`, `hA`, `P`, `hP`,
  `s₀`: as in `start_equation`

The result is a behaviour and a number `x`: the behaviour follows the rule with the reference `x` at
every state, and `x` is the long-term power that it gives at the start. -/
theorem startRef_exists [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L) (hLc : LPCont L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) (hA : W.ContAssist) {P : Par} (hP : P.Ok) (s₀ : St) :
    ∃ p x, startRef P L W s₀ p x :=
  start_exists hL hLc hW hA hP (V := stateLevel) (Or.inr (Or.inr (Or.inr rfl)))
    (m := fun _ => P.scale) continuous_const (fun _ => hP.scale_pos) (lev := fun x _ => x)
    (fun _ => continuous_id) s₀

/-- **The start version of the scale has a solution in every whole model**, for the four versions of
the reference that are continuous functions of the data.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `L`, `hL`, `hLc`, `W`, `hW`, `hA`, `P`, `hP`, `V`,
  `hV`, `s₀`: as in `start_equation`

The result is a behaviour and a number that solve `startScale`. -/
theorem startScale_exists [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L) (hLc : LPCont L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) (hA : W.ContAssist) {P : Par} (hP : P.Ok) {V : Version Ar}
    (hV : V ∈ functionVersions Ar) (s₀ : St) : ∃ p x, startScale V P L W s₀ p x :=
  start_exists hL hLc hW hA hP hV (m := fun x => max (x - P.crit) P.floor)
    ((continuous_id.sub continuous_const).max continuous_const)
    (fun _ => lt_max_of_lt_right hP.floor_pos) (lev := fun _ => W.level)
    (fun _ => continuous_const) s₀

/-- **With the own reference there is a solution too**, for finitely many states: some behaviour and
some number `x` solve the equations at all states together, each reference being the long-term power
at its state, and the numbers of the rule being read off the long-term power `x` at the start.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `[Finite St]`: the number of people, the states,
  finitely many, the actions of the robot and of the people, and the goals (implicit)
* `L`, `hLc`: the long-term power (implicit); it is continuous
* `W`, `hW`, `hA`: the situation (implicit); it obeys its laws, and its assistance values depend
  continuously on the later choices
* `P`, `hP`: the numbers of the rule (implicit), with the signs of `Par.Ok`
* `m`, `hm`: the number `m₀` as a function of `x` (implicit); it is continuous
* `lev`: the levels as a function of `x`; the own version does not read them
* `s₀`: the start state

The result is a behaviour and a number that solve the rule. -/
theorem startOwn_exists [DecidableEq St] [Finite St] {L : RoundLPObject ℝ} (hLc : LPCont L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) (hA : W.ContAssist) {P : Par} (hP : P.Ok) {m : ℝ → ℝ}
    (hm : Continuous m) (lev : ℝ → St → ℝ) (s₀ : St) :
    ∃ p x, StartSolves own (fun x => P.scaled (m x)) lev L W s₀ p x := by
  have hmenu := hW.wf.form.robotMenu_ok
  let S := behaviours (fun s => W.model.terminal s = false) W.model.robotMenu
  have hB : ∀ p : ↥S, W.Behaviour p.1 := fun p s hs => (p.2 s).1 hs
  have hpc : ∀ s a, Continuous fun p : ↥S => p.1 s a := fun s a =>
    (continuous_apply a).comp ((continuous_apply s).comp continuous_subtype_val)
  -- the long-term power at each state, and the law that the rule gives for it
  obtain ⟨V, hV⟩ : ∃ V : ↥S → St → ℝ, ∀ p s, V p s = L.val W.model (W.policy p.1) W.who s :=
    ⟨_, fun _ _ => rfl⟩
  have hVc : ∀ s, Continuous fun p : ↥S => V p s := fun s =>
    (hLc W hW.wf hW.nodup hW.ne_nil (fun p : ↥S => p.1) hB s fun s' _ _ a => hpc s' a).congr
      fun p => (hV p s).symm
  obtain ⟨Q, hQ⟩ : ∃ Q : ↥S → St → Ar → ℝ, ∀ p s, Q p s = (P.scaled (m (V p s₀))).law
      ((W.withLevel fun _ => 0).point L p.1 s) (V p s) := ⟨_, fun _ _ => rfl⟩
  have hQm : ∀ p s, W.model.terminal s = false → Q p s ∈ lawsOn (W.model.robotMenu s) :=
    fun p s hs => by
      rw [hQ]
      exact law_mem (P := P.scaled (m (V p s₀))) hP.beta_pos
        (c := (W.withLevel fun _ => 0).point L p.1 s) (hmenu s hs).1 (hmenu s hs).2 _
  have hQc : ∀ s, W.model.terminal s = false → Continuous fun p => Q p s := fun s hs =>
    (continuous_pi fun a => continuous_family_law hP (hmenu s hs).1 (hmenu s hs).2
      (Whole.contPoints hLc hW hA (fun _ => continuous_const) hB hs fun s' _ _ a => hpc s' a)
      (hm.comp (hVc s₀)) (hVc s) a).congr fun p => (hQ p s).symm
  obtain ⟨p, hp⟩ := fixed_on_behaviours (behaviours_nonempty hmenu)
    (F := fun p s => if W.model.terminal s = false then Q p s else 0)
    (fun p s => ⟨fun hs => by
      show (if W.model.terminal s = false then Q p s else 0) ∈ _
      rw [ite_eq_left hs]
      exact hQm p s hs, fun hs => ite_eq_right hs⟩)
    (continuous_pi fun s => by
      by_cases hs : W.model.terminal s = false
      · exact (hQc s hs).congr fun p => (ite_eq_left hs).symm
      · exact continuous_const.congr fun p => (ite_eq_right hs).symm)
  have hps : ∀ s, W.model.terminal s = false → p.1 s = Q p s := fun s hs =>
    (congrFun hp s).symm.trans (ite_eq_left hs)
  refine ⟨p.1, V p s₀, ⟨hB p, fun s hs => ⟨V p s, ?_, (hps s hs).trans (hQ p s)⟩⟩, (hV p s₀).symm⟩
  -- the present value under the law that the rule gives is the reference itself
  have h1 := (W.withLevel fun _ => 0).present_self L p.1 hs
  rw [hps s hs, hQ] at h1
  exact h1.trans (hV p s).symm

/-- **The start version of the scale has a solution with the own reference too**, for finitely many
states.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `[Finite St]`, `L`, `hLc`, `W`, `hW`, `hA`, `P`,
  `hP`, `s₀`: as in `startOwn_exists`

The result is a behaviour and a number that solve `startScale own`. -/
theorem startScale_own_exists [DecidableEq St] [Finite St] {L : RoundLPObject ℝ} (hLc : LPCont L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) (hA : W.ContAssist) {P : Par} (hP : P.Ok) (s₀ : St) :
    ∃ p x, startScale own P L W s₀ p x :=
  startOwn_exists hLc hW hA hP ((continuous_id.sub continuous_const).max continuous_const)
    (fun _ => W.level) s₀

/-- **With the start value as reference, a decline down to it is no shortfall.** At a state where
every action keeps a level of at least `x`, the penalty is silent, however high the present level
is, for example because chance has raised it.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `P`, `hP`: the numbers of the rule (implicit), with the signs of `Par.Ok`
* `L`, `W`, `s₀`, `p`, `x`: as in `startRef` (implicit)
* `hW`: the laws of the situation
* `h`: `p` and `x` solve the version `startRef`
* `s`, `hs`: a state that is not terminal (`s` implicit)
* `hx`: every action there leads to a level of at least `x`
* `a`, `ha`: an action of the menu (`a` implicit)

The result: the probability of `a` is proportional to `exp` of its score without the penalty. -/
theorem startRef_no_shortfall [DecidableEq St] {P : Par} (hP : P.Ok) {L : RoundLPObject ℝ}
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) {s₀ : St} {p : St → Ar → ℝ} {x : ℝ}
    (h : startRef P L W s₀ p x) {s : St} (hs : W.model.terminal s = false)
    (hx : ∀ a ∈ W.model.robotMenu s, x ≤ (W.point L p s).after a) {a : Ar}
    (ha : a ∈ W.model.robotMenu s) :
    p s a = Real.exp (P.weight x * P.betaA * (W.point L p s).assist a +
        (1 - P.weight x) * P.betaP * (W.point L p s).after a) /
      ((W.model.robotMenu s).map fun b =>
        Real.exp (P.weight x * P.betaA * (W.point L p s).assist b +
          (1 - P.weight x) * P.betaP * (W.point L p s).after b)).sum := by
  obtain ⟨r, hr, e⟩ := h.1.2 s hs
  obtain rfl : r = x := hr
  have hn : ∀ b ∈ W.model.robotMenu s, P.net (W.point L p s) r b =
      P.weight r * P.betaA * (W.point L p s).assist b +
        (1 - P.weight r) * P.betaP * (W.point L p s).after b := fun b hb => by
    rw [Par.net_eq, max_eq_left (sub_nonpos.2 (hx b hb)), mul_zero, sub_zero]
  have e' : p s a = P.law (W.point L p s) r a := congrFun e a
  rw [e', law_apply hP.beta_pos (c := W.point L p s) (hW.wf.form.robotMenu_ok s hs).2 r ha, hn a ha]
  exact congrArg (fun z => _ / z)
    (congrArg List.sum (List.map_congr_left fun b hb => by rw [hn b hb]))

/-- **At the start state the version `startRef` solves the equation of the own version.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `P`, `L`, `W`, `s₀`, `p`, `x`: as in `startRef`
* `h`: `p` and `x` solve the version `startRef`
* `hs`: the start state is not terminal

The result is `own` at the choice point of the start state, with the later choices of `p`. -/
theorem startRef_own_at_start [DecidableEq St] {P : Par} {L : RoundLPObject ℝ}
    {W : Whole n St Ar Ah Γ} {s₀ : St} {p : St → Ar → ℝ} {x : ℝ} (h : startRef P L W s₀ p x)
    (hs : W.model.terminal s₀ = false) : own P (W.point L p s₀) x := by
  obtain ⟨r, hr, e⟩ := h.1.2 s₀ hs
  obtain rfl : r = x := hr
  show (W.point L p s₀).present (P.law (W.point L p s₀) r) = r
  have e' : p s₀ = P.law (W.point L p s₀) r := e
  rw [← e', W.present_self L p hs]
  exact h.2

/-- **At every state the version `startRef` is the version `stateLevel` with the level `x`.** So
what the axioms say of that version at one state in the reading `used`, (K7), (K8) and (K10), holds
here at every state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `P`, `L`, `W`, `s₀`, `p`, `x`: as in `startRef`
* `h`: `p` and `x` solve the version `startRef`
* `s`: a state that is not terminal
* `hs`: the state is not terminal

The result is that the rule with the version `stateLevel` allows the law at `s`. -/
theorem startRef_state [DecidableEq St] {P : Par} {L : RoundLPObject ℝ} {W : Whole n St Ar Ah Γ}
    {s₀ : St} {p : St → Ar → ℝ} {x : ℝ} (h : startRef P L W s₀ p x) {s : St}
    (hs : W.model.terminal s = false) :
    familyRule stateLevel P ((W.withLevel fun _ => x).point L p s) x (p s) := by
  obtain ⟨r, hr, e⟩ := h.1.2 s hs
  obtain rfl : r = x := hr
  exact ⟨rfl, e⟩

/-- **(K9) for the start version, on the whole model**: where the long-term power at the start is at
most `L_crit`, the assistance values play no role at any state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `L`: the object of long-term power
* `hL`: `LPFits L`
* `W`: the situation
* `hW`: its laws
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `s₀`, `p`, `x`: as in `startRef`
* `h`: `p` and `x` solve the version `startRef`
* `hx`: `x ≤ L_crit`
* `q`: other assistance values

The result is that `p` and `x` solve the version with the assistance values `q` as well. -/
theorem startRef_crisis [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) {P : Par} (hP : P.Ok) {s₀ : St} {p : St → Ar → ℝ} {x : ℝ}
    (h : startRef P L W s₀ p x) (hx : x ≤ P.crit) (q : (St → FinDist ℝ Ar) → St → Ar → ℝ) :
    startRef P L { W with assist := q } s₀ p x := by
  refine ⟨⟨h.1.1, fun s hs => ?_⟩, h.2⟩
  have hok := point_ok hL (hW.withLevel fun _ => x) h.1.1 hs
  have h9 := (stateLevel_meets (A := Ar) hP).2.2.2.2.2.2.2.1
  exact h9 _ hok x _ (startRef_state h hs) hx (q (W.policy p) s)

end SafeAgents.Constrained

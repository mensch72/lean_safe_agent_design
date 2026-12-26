import Trial.Rules.ProposalRefs
import Trial.Rules.ReferenceStart

/-!
# A behaviour that follows the proposed rule exists (trial)

The proposed rule of `Trial/Rules/Proposal.lean` is an equation for the robot's behaviour, since its
score reads the behaviour itself. Two results, by backward induction over the states:

* **`obeys_exactly_one`**: if the reference `r` and the level `m` read later choices only, exactly
  one behaviour follows the rule. This covers the references "power only", "soft maximum", "soft
  mean" and "a level held by the state" of `Trial/Rules/ReferenceVersions.lean` (`refOf_later`,
  `refLevel_later`), and the level `capLeast`, the least value of `M` that some action gives.
* **`obeys_own_exists`**: with the robot's own present long-term power as the reference, `r = L(s)`,
  the present choice stands on both sides of the equation. A behaviour still exists, for every
  strength of the restraint that depends continuously on the reference. Uniqueness fails in general
  (`Trial/Rules/ConstrainedDoor.lean`).

The method is that of `Trial/Rules/ReferenceWholeInduction.lean`: the data are read as a `Whole`
situation (`Proposal.whole`), and the rule as a rule at a choice point. If the level is the own
value too, `m = M(s)`, two numbers are to be found at once; that case is in
`Trial/Rules/ProposalBrouwer.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions are
for review (plan rule 37).
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ Θ A : Type}

/-! ### The data as a whole situation -/

open Classical in
/-- A policy with the uniform law in place of a law that is not a probability on the menu. The
induction of `Trial/Rules/ReferenceWholeInduction.lean` speaks of all functions, the measures speak
of policies; this repairs the difference and changes no policy (`mend_eq`).

* `St`, `A`: the states and the actions
* `menu`: the menus
* `π`: the function
* `s`: the state

The result is a law on the actions. -/
noncomputable def mend (menu : St → List A) (π : St → FinDist ℝ A) (s : St) : FinDist ℝ A :=
  if (∀ a, (π s).Charges a → a ∈ menu s) ∧ (menu s ≠ [] → (π s).IsProb) then π s
  else uniformTie (menu s)

/-- A mended function is a policy.

* `St`, `A`: the states, the actions (implicit)
* `menu`, `π`: as in `mend`

The result is that it is a probability on the menus. -/
theorem mend_isPolicy (menu : St → List A) (π : St → FinDist ℝ A) : IsPolicy menu (mend menu π) :=
  fun s => by
    unfold mend
    split_ifs with h
    · exact h
    · exact ⟨uniformTie_isTie.onList _, uniformTie_isTie.prob _⟩

/-- Mending changes no policy.

* `St`, `A`: the states, the actions (implicit)
* `menu`, `π`, `h`: a policy on the menus

The result is that the mended function is the policy. -/
theorem mend_eq {menu : St → List A} {π : St → FinDist ℝ A} (h : IsPolicy menu π) :
    mend menu π = π := funext fun s => ite_eq_left (h s)

open Classical in
/-- **The data as a whole situation** of `Trial/Rules/ReferenceWhole.lean`, with a function `u` of
the policy, the state and the action in the place of the assistance value.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `D`: the data
* `u`: the function

The result is such a situation; its levels are 0. -/
noncomputable def Proposal.whole (D : Proposal n St Ar Ah Γ Θ)
    (u : (St → FinDist ℝ Ar) → St → Ar → ℝ) : Whole n St Ar Ah Γ where
  model := D.model
  who := D.who
  assist π s a := if D.model.terminal s = false ∧ a ∈ D.model.robotMenu s then
    u (mend D.model.robotMenu π) s a else 0
  level _ := 0

/-- The situation obeys its laws, if the function reads later choices only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `u`, `hu`: the function, and that it reads later choices only

The result is `(D.whole u).Ok`. -/
theorem Proposal.whole_ok {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    {u : (St → FinDist ℝ Ar) → St → Ar → ℝ}
    (hu : ∀ π π', IsPolicy D.model.robotMenu π → IsPolicy D.model.robotMenu π' → ∀ s,
      D.model.terminal s = false → (∀ s', D.model.rank s' < D.model.rank s → π s' = π' s') →
      ∀ a ∈ D.model.robotMenu s, u π s a = u π' s a) : (D.whole u).Ok where
  wf := hD.wf
  nodup := hD.nodup
  ne_nil := hD.ne_nil
  later π π' s h := funext fun a => by
    by_cases hc : D.model.terminal s = false ∧ a ∈ D.model.robotMenu s
    · exact (ite_eq_left hc).trans ((hu _ _ (mend_isPolicy _ _) (mend_isPolicy _ _) s hc.1
        (fun s' hs' => by unfold mend; rw [h s' hs']) a hc.2).trans (ite_eq_left hc).symm)
    · exact (ite_eq_right hc).trans (ite_eq_right hc).symm

/-- The assistance values of the situation are the function `u` under the policy of a behaviour.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `u`: the function
* `p`, `hp`: a behaviour
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of the menu

The result is `u (D.policy p) s a`. -/
theorem Proposal.whole_assist {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    (u : (St → FinDist ℝ Ar) → St → Ar → ℝ) {p : St → Ar → ℝ} (hp : (D.whole u).Behaviour p)
    {s : St} (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    (D.whole u).assist (D.policy p) s a = u (D.policy p) s a := by
  exact (ite_eq_left ⟨hs, ha⟩).trans (by rw [mend_eq (Proposal.policy_isPolicy hD hp)])

/-! ### Two rules at a choice point -/

/-- A Boltzmann law is a probability on its list.

* `A`: the actions
* `l`, `hl`, `hn`: a non-empty list without repetitions
* `s`: the scores

The result is that the probabilities form a law on `l`. -/
theorem boltz_mem {l : List A} (hl : l ≠ []) (hn : l.Nodup) (s : A → ℝ) :
    (fun a => (boltz l s).toFinsupp a) ∈ lawsOn l := by
  refine ⟨fun a => ?_, fun a ha => boltz_apply_out s ha, ?_⟩
  · by_cases ha : a ∈ l
    · exact (div_nonneg (Real.exp_pos _).le (sum_exp_pos hl s).le).trans (boltz_apply hn s ha).ge
    · exact (boltz_apply_out s ha).ge
  · rw [List.map_congr_left fun a ha => (boltz_apply hn s ha).trans (div_eq_mul_inv _ _),
      List.sum_map_mul_right, mul_inv_cancel₀ (sum_exp_pos hl s).ne']

/-- The Boltzmann law of the assistance values; the reference plays no role.

* `A`: the actions

The result is a rule at a choice point. -/
noncomputable def scoreRule : RuleAt A := fun c r p =>
  r = 0 ∧ p = fun a => (boltz c.menu c.assist).toFinsupp a

/-- The Boltzmann law of the assistance values minus the penalty for a loss of long-term power below
the long-term power that this law itself gives.

* `A`: the actions
* `B`: the strength of the penalty, as a function of the reference

The result is a rule at a choice point. -/
noncomputable def selfRule (B : ℝ → ℝ) : RuleAt A := fun c r p =>
  c.present p = r ∧ p = fun a =>
    (boltz c.menu fun a => c.assist a - B r * max 0 (r - c.after a)).toFinsupp a

/-- Both rules give laws on the menu and read nothing but the data of the choice point.

* `A`: the actions
* `B`: the strength of the penalty

The result is that both rules are regular. -/
theorem scoreRule_regular (B : ℝ → ℝ) :
    (scoreRule (A := A)).Regular ∧ (selfRule (A := A) B).Regular := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro c hc r p ⟨-, rfl⟩
    exact boltz_mem hc.ne_nil hc.nodup _
  · rintro c c' - h r p ⟨hr, rfl⟩
    refine ⟨hr, funext fun a => ?_⟩
    rw [h.menu]
    exact congrArg (fun d : FinDist ℝ A => d.toFinsupp a) (boltz_shift 0 fun b hb => by
      rw [h.assist b hb, add_zero])
  · rintro c hc r p ⟨-, rfl⟩
    exact boltz_mem hc.ne_nil hc.nodup _
  · rintro c c' hc h r p ⟨hr, hp⟩
    have hm : p ∈ lawsOn c.menu := hp ▸ boltz_mem hc.ne_nil hc.nodup _
    refine ⟨(h.present p hm).trans hr, hp.trans (funext fun a => ?_)⟩
    rw [h.menu]
    exact congrArg (fun d : FinDist ℝ A => d.toFinsupp a) (boltz_shift 0 fun b hb => by
      rw [h.assist b hb, h.after b hb, add_zero])

/-- **The rule with the own reference has a solution at every choice point**, by the intermediate
value theorem: the long-term power that the law with the reference `r` gives is a bounded continuous
function of `r`, so it has a fixed point.

* `A`: the actions
* `B`, `hB`: the strength of the penalty, continuous in the reference
* `c`, `hc`: a choice point that obeys its laws

The result is a reference and a law. -/
theorem selfRule_exists {B : ℝ → ℝ} (hB : Continuous B) {c : ChoicePoint A} (hc : c.Ok) :
    ∃ r p, selfRule B c r p := by
  let q : ℝ → A → ℝ := fun r a =>
    (boltz c.menu fun a => c.assist a - B r * max 0 (r - c.after a)).toFinsupp a
  have hq : ∀ r, q r ∈ lawsOn c.menu := fun r => boltz_mem hc.ne_nil hc.nodup _
  have hcont : Continuous fun r => c.present (q r) := by
    refine hc.cont.comp_continuous (continuous_pi fun a => ?_) hq
    exact continuous_boltz hc.ne_nil hc.nodup (fun b _ => by fun_prop) a
  obtain ⟨m, M, h⟩ := present_bounded hc
  obtain ⟨r, -, hr⟩ := exists_mem_Icc_isFixedPt hcont.continuousOn
    ((h _ (hq 0)).1.trans (h _ (hq 0)).2) (h _ (hq m)).1 (h _ (hq M)).2
  exact ⟨r, q r, hr, rfl⟩

/-! ### Existence and uniqueness -/

/-- **Exactly one behaviour follows the proposed rule**, if the reference and the level read later
choices only.

* `[DecidableEq St]`: equality in `St` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `D`, `hD`: the data and their laws
* `b`: how strongly each part counts; any real numbers
* `v`, `hv`: the versions, and what their measures read
* `hr`, `hm`: the reference and the level read later choices only

The result is a behaviour that follows the rule, and every other one agrees with it at every state
that is not terminal. -/
theorem obeys_exactly_one [DecidableEq St] {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    (b : Strengths) {v : Versions St Ar} (hv : v.Fits D) (hr : D.Later v.ref)
    (hm : D.Later v.cap) : ∃ p, D.Obeys b v p ∧ ∀ p', D.Obeys b v p' →
      ∀ s, D.model.terminal s = false → p' s = p s := by
  have hW : (D.whole (D.score b v)).Ok := Proposal.whole_ok hD fun π π' hπ hπ' s hs h a ha =>
    Proposal.score_reads hD b hv hr hm hs ha hπ hπ' h
  have key : ∀ p, D.Obeys b v p ↔ Follows scoreRule v.lp (D.whole (D.score b v)) p := by
    intro p
    have e : ∀ (_ : (D.whole (D.score b v)).Behaviour p) s, D.model.terminal s = false →
        ∀ a ∈ D.model.robotMenu s,
          (boltz (D.model.robotMenu s) ((D.whole (D.score b v)).assist (D.policy p) s)).toFinsupp a
            = Real.exp (D.score b v (D.policy p) s a) /
              ((D.model.robotMenu s).map fun c => Real.exp (D.score b v (D.policy p) s c)).sum :=
      fun hp s hs a ha => by
        rw [boltz_apply (hD.wf.form.robotMenu_ok s hs).2 _ ha, Proposal.whole_assist hD _ hp hs ha]
        exact congrArg (fun z => _ / z) (congrArg List.sum (List.map_congr_left fun c hc => by
          rw [Proposal.whole_assist hD _ hp hs hc]))
    constructor
    · intro h
      have hp : (D.whole (D.score b v)).Behaviour p := fun s hs => (h s hs).1
      refine ⟨hp, fun s hs => ⟨0, rfl, funext fun a => ?_⟩⟩
      by_cases ha : a ∈ D.model.robotMenu s
      · exact ((h s hs).2 a ha).trans (e hp s hs a ha).symm
      · exact ((h s hs).1.2.1 a ha).trans (boltz_apply_out _ ha).symm
    · rintro ⟨hp, h⟩ s hs
      obtain ⟨r, -, hr⟩ := h s hs
      exact ⟨hp s hs, fun a ha => (congrFun hr a).trans (e hp s hs a ha)⟩
  obtain ⟨p, h1, h2⟩ := follows_exactly_one hv.lp hW (scoreRule_regular fun _ => 0).1
    (fun c _ => ⟨0, _, rfl, rfl⟩) (fun c _ r p r' p' h h' => h.2.trans h'.2.symm)
  exact ⟨p, (key p).2 h1, fun p' h' => h2 p' ((key p').1 h')⟩

/-- **With the own long-term power as the reference, some behaviour follows the proposed rule.**

* `[DecidableEq St]`: equality in `St` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `D`, `hD`: the data and their laws
* `b`, `hb`: how strongly each part counts; the strength of the restraint of power depends
  continuously on the reference
* `v`, `hv`: the versions, and what their measures read
* `hr`: the reference is the own one, `r(s) = L(s)`
* `hm`: the level `m` reads later choices only

The result is a behaviour that follows the rule. -/
theorem obeys_own_exists [DecidableEq St] {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    {b : Strengths} (hb : Continuous b.power) {v : Versions St Ar} (hv : v.Fits D)
    (hr : v.ref = D.refOwn v.lp) (hm : D.Later v.cap) : ∃ p, D.Obeys b v p := by
  -- the score without the restraint of long-term power
  let b₀ : Strengths := { b with power := fun _ => 0 }
  let v₀ : Versions St Ar := { v with ref := fun _ _ => 0 }
  have hv₀ : v₀.Fits D := ⟨hv.lp, hv.steer, hv.harm⟩
  have hW : (D.whole (D.score b₀ v₀)).Ok := Proposal.whole_ok hD fun π π' hπ hπ' s hs h a ha =>
    Proposal.score_reads hD b₀ hv₀ (refLevel_later D fun _ => 0) hm hs ha hπ hπ' h
  obtain ⟨p, hp, h⟩ := follows_exists hv.lp hW (scoreRule_regular b.power).2
    fun c hc => selfRule_exists hb hc
  refine ⟨p, fun s hs => ⟨hp s hs, fun a ha => ?_⟩⟩
  obtain ⟨r, h1, h2⟩ := h s hs
  have h3 : r = v.ref (D.policy p) s := by
    rw [hr, ← h1]
    exact Whole.present_self _ v.lp p hs
  have e : ∀ c ∈ D.model.robotMenu s, (D.whole (D.score b₀ v₀)).assist (D.policy p) s c -
      b.power r * max 0 (r - D.after (v.lp.val D.model (D.policy p) D.who) s c) =
        D.score b v (D.policy p) s c := fun c hc => by
    rw [Proposal.whole_assist hD _ hp hs hc, h3]
    simp only [Proposal.score, b₀, v₀]
    ring
  refine (congrFun h2 a).trans ((boltz_apply (hD.wf.form.robotMenu_ok s hs).2 _ ha).trans ?_)
  exact congrArg₂ (· / ·) (congrArg Real.exp (e a ha))
    (congrArg List.sum (List.map_congr_left fun c hc => congrArg Real.exp (e c hc)))

end SafeAgents.Constrained

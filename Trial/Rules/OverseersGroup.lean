import Trial.Rules.Overseers
import Trial.Rules.ProposalRange

/-!
# Several overseers: one is enough, or together

Two more versions of the proposed rule with several overseers. Both keep the form of the old rule
and change the measure `M(s)` of what cannot be prevented. For each cell `c` of end states the
measure reads one capability to prevent it (`Proposal.deficitFor`).

* **One is enough** (`Proposal.unpreventedAny`): for each cell, the capability of the overseer who
  can prevent it best. Different cells may have different overseers.
* **Together** (`Proposal.unpreventedTogether`): the capability of the overseers as one player. At
  each state every one of them either acts as the model predicts or plays an action that the group
  has chosen for them (`Proposal.groupLaws`), and the group picks what is best for preventing the
  cell (`Proposal.groupPrevents`).

**Order** (`together_le_any`, `any_le_by`): `M_together ≤ M_any ≤ M_o` for each overseer `o`. More
members never make a group less able (`groupPrevents_mono`).

**Exactly one behaviour, and bounds.** For both measures the theorems of the old rule hold as they
stand (`any_exactly_one`, `together_exactly_one`; `Proposal.Held.play_steer` bounds the measure over
a play).

The versions stand side by side; nothing is adopted (rulings 91, 109 and 119).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmax lmax_le le_lmax exists_lmax_eq)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable (D : Proposal n St Ar Ah Γ Θ)

/-! ### The measure for given capabilities -/

/-- **What cannot be prevented, for given capabilities**: the deficit `Σ_c (max(ε, q_c)^(−κ) − 1)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data; only the cells are read
* `κ`, `ε`: the exponent and the floor of the capabilities
* `q`: a capability to prevent each cell

The result is a real number. -/
noncomputable def deficitFor (κ : ℕ) (ε : ℝ) (q : (St → Bool) → ℝ) : ℝ :=
  Steerability.deficit κ (D.cells.map fun c => max ε (q c))

/-- **More capabilities, a smaller deficit.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `κ`: the exponent
* `ε`, `hε`: the floor, positive
* `q`, `q'`, `h`: two lists of capabilities, the second one at least the first one on the cells

The result is the inequality. -/
theorem deficitFor_anti (κ : ℕ) {ε : ℝ} (hε : 0 < ε) {q q' : (St → Bool) → ℝ}
    (h : ∀ c ∈ D.cells, q c ≤ q' c) : D.deficitFor κ ε q' ≤ D.deficitFor κ ε q := by
  rw [deficitFor, deficitFor, Steerability.deficit, Steerability.deficit, List.map_map,
    List.map_map]
  refine List.sum_le_sum fun c hc => ?_
  show (max ε (q' c))⁻¹ ^ κ - 1 ≤ (max ε (q c))⁻¹ ^ κ - 1
  have h1 : 0 < max ε (q c) := hε.trans_le (le_max_left _ _)
  have h2 : max ε (q c) ≤ max ε (q' c) := max_le_max le_rfl (h c hc)
  exact sub_le_sub_right (pow_le_pow_left₀ (inv_nonneg.2 (h1.trans_le h2).le)
    (inv_anti₀ h1 h2) κ) 1

/-! ### One is enough -/

/-- **The best single capability** to prevent a cell.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `os`: the overseers
* `π`: the robot's policy
* `s`: the state
* `c`: the cell

The result is the greatest of the overseers' capabilities. -/
noncomputable def anyPrevents (os : List (Fin n)) (π : St → FinDist ℝ Ar) (s : St)
    (c : St → Bool) : ℝ := lmax (fun o => (D.watchedBy o).canPrevent c π s) os

/-- **What no single overseer can prevent**: for each cell the best single capability counts.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `κ`, `ε`: the exponent and the floor of the capabilities
* `os`: the overseers
* `π`: the robot's policy
* `s`: the state

The result is a real number. -/
noncomputable def unpreventedAny (κ : ℕ) (ε : ℝ) (os : List (Fin n)) (π : St → FinDist ℝ Ar)
    (s : St) : ℝ := D.deficitFor κ ε (D.anyPrevents os π s)

/-! ### Together -/

/-- **What a group of overseers can do at a state.** Each member acts as the model predicts, or
plays an action that the group has chosen for them.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `s`: the state
* the list: the members of the group

The result is a list of laws on the joint actions of all humans. -/
noncomputable def groupLaws (s : St) : List (Fin n) → List (FinDist ℝ (List Ah))
  | [] => [D.model.joint s]
  | o :: os => groupLaws s os ++ (groupLaws s os).flatMap fun μ =>
      (D.model.humanMenu o s).map fun x => μ.bind fun as => FinDist.pure (as.set o x)

/-- **The capability of a group to prevent a cell**: the greatest probability that the play does not
end in the cell, if at each state the group picks what is best for this and the robot follows `π`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `os`: the members of the group
* `c`: the cell, a set of end states
* `π`: the robot's policy

The result is a function of the state. -/
noncomputable def groupPrevents (os : List (Fin n)) (c : St → Bool) (π : St → FinDist ℝ Ar) :
    St → ℝ :=
  below D.model.rank fun s f => if D.model.terminal s then (if c s then 0 else 1) else
    lmax (fun μ => (π s).expect fun a => (nextLaw D.model (fun _ => μ) s a).expect f)
      (D.groupLaws s os)

/-- **What the overseers cannot prevent together.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `κ`, `ε`: the exponent and the floor of the capabilities
* `os`: the members of the group
* `π`: the robot's policy
* `s`: the state

The result is a real number. -/
noncomputable def unpreventedTogether (κ : ℕ) (ε : ℝ) (os : List (Fin n)) (π : St → FinDist ℝ Ar)
    (s : St) : ℝ := D.deficitFor κ ε fun c => D.groupPrevents os c π s

variable {D}

/-- the group may do as the model predicts.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `s`: the state
* `os`: the members

The result is that the predicted law is in the list. -/
theorem joint_mem_group (s : St) (os : List (Fin n)) : D.model.joint s ∈ D.groupLaws s os := by
  induction os with
  | nil => exact List.mem_singleton.2 rfl
  | cons o os ih => exact List.mem_append_left _ ih

/-- the group may let one member play an action, while the others do as the model predicts.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `s`: the state
* `os`, `o`, `ho`: the members, and one of them
* `x`, `hx`: an action of this member

The result is that the law in which `o` plays `x` is in the list. -/
theorem overruled_mem_group {s : St} {os : List (Fin n)} {o : Fin n} (ho : o ∈ os) {x : Ah}
    (hx : x ∈ D.model.humanMenu o s) : (D.watchedBy o).overruled x s ∈ D.groupLaws s os := by
  induction os with
  | nil => exact absurd ho List.not_mem_nil
  | cons o' os ih =>
    rcases List.mem_cons.1 ho with rfl | h
    · exact List.mem_append_right _ (List.mem_flatMap.2
        ⟨D.model.joint s, joint_mem_group s os, List.mem_map.2 ⟨x, hx, rfl⟩⟩)
    · exact List.mem_append_left _ (ih h)

/-- every law of the group is a probability on joint actions.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `s`, `hs`: a state that is not terminal
* `os`: the members
* `μ`, `h`: a law of the group

The result: `μ` is a probability, and gives weight to joint actions only. -/
theorem groupLaws_ok (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {os : List (Fin n)}
    {μ : FinDist ℝ (List Ah)} (h : μ ∈ D.groupLaws s os) :
    μ.IsProb ∧ ∀ as, μ.Charges as → D.model.toRoundForm.JointAction s as := by
  induction os generalizing μ with
  | nil =>
    obtain rfl := List.mem_singleton.1 h
    exact hD.wf.joint_joint s hs
  | cons o os ih =>
    rcases List.mem_append.1 h with h | h
    · exact ih h
    · obtain ⟨ν, hν, h'⟩ := List.mem_flatMap.1 h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h'
      obtain ⟨h1, h2⟩ := ih hν
      refine ⟨h1.bind fun _ _ _ => FinDist.isProb_pure _, fun as has => ?_⟩
      obtain ⟨bs, hbs, h3⟩ := FinDist.Charges.of_bind has
      obtain rfl : as = bs.set o x := FinDist.Charges.of_pure h3
      obtain ⟨hl, -, hm⟩ := h2 bs hbs
      have hl' : (bs.set o x).length = n := by rw [List.length_set, hl]
      refine ⟨hl', hl'.le, fun i b hb => ?_⟩
      rw [List.getElem?_set] at hb
      by_cases hi : o.val = i.val
      · have hi' : o = i := Fin.ext hi
        have hlt : i.val < bs.length := hl ▸ i.2
        simp only [hi, ite_true, hlt, Option.some.injEq] at hb
        exact hb ▸ hi' ▸ hx
      · simp only [hi, ite_false] at hb
        exact hm i b hb

/-- the law of the next state is a probability, for every law of the group.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `hD`, `s`, `hs`, `os`, `μ`, `h`: as in `groupLaws_ok`
* `a`, `ha`: an action of the robot's menu

The result is `IsProb`. -/
theorem group_next (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {os : List (Fin n)}
    {μ : FinDist ℝ (List Ah)} (h : μ ∈ D.groupLaws s os) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    (nextLaw D.model (fun _ => μ) s a).IsProb :=
  (groupLaws_ok hD hs h).1.bind fun q hq h0 =>
    hD.wf.form.trans_prob s hs a ha q.1 ((groupLaws_ok hD hs h).2 q.1 ⟨q.2, hq, h0⟩)

/-- the capability of a group at the end, and before the end.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `os`, `c`, `π`, `s`: the members, the cell, the policy and the state

The result is the equation of the induction. -/
theorem groupPrevents_eq (os : List (Fin n)) (c : St → Bool) (π : St → FinDist ℝ Ar) (s : St) :
    D.groupPrevents os c π s = if D.model.terminal s then (if c s then 0 else 1) else
      lmax (fun μ => (π s).expect fun a => (nextLaw D.model (fun _ => μ) s a).expect fun s' =>
        if D.model.rank s' < D.model.rank s then D.groupPrevents os c π s' else 0)
          (D.groupLaws s os) := below_eq _ _ _

/-- the capability of one overseer at the end, and before the end.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `o`, `c`, `π`, `s`: the overseer, the cell, the policy and the state

The result is the equation of the induction. -/
theorem canPrevent_eq (o : Fin n) (c : St → Bool) (π : St → FinDist ℝ Ar) (s : St) :
    (D.watchedBy o).canPrevent c π s = if D.model.terminal s then (if c s then 0 else 1) else
      lmax (fun x => (π s).expect fun a =>
        (nextLaw D.model ((D.watchedBy o).overruled x) s a).expect fun s' =>
          if D.model.rank s' < D.model.rank s then (D.watchedBy o).canPrevent c π s' else 0)
            (D.model.humanMenu o s) := below_eq _ _ _

/-! ### The order -/

/-- **A group can prevent what one of its members can prevent.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `π`, `hπ`: a policy of the robot
* `os`, `o`, `ho`: the members, and one of them
* `c`: the cell
* `s`: the state

The result is the inequality. -/
theorem canPrevent_le_group (hD : D.Ok) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π)
    {os : List (Fin n)} {o : Fin n} (ho : o ∈ os) (c : St → Bool) (s : St) :
    (D.watchedBy o).canPrevent c π s ≤ D.groupPrevents os c π s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    rw [canPrevent_eq, groupPrevents_eq]
    cases hs : D.model.terminal s with
    | true => simp only [ite_true, le_refl]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine lmax_le _ (hD.wf.form.humanMenu_ok s hs o).1 fun x hx => ?_
      refine le_trans ?_ (le_lmax _ (overruled_mem_group ho hx) rfl)
      refine FinDist.domQB_expect_mono _ ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1).1 _ _
        fun a ha => ?_
      refine FinDist.domQB_expect_mono _
        (group_next hD hs (overruled_mem_group ho hx) ((hπ s).1 a ha)).1 _ _ fun s' _ => ?_
      by_cases h' : D.model.rank s' < D.model.rank s
      · simp only [h', ite_true]
        exact ih _ h' s' rfl
      · simp only [h', ite_false, le_refl]

/-- **More members never make a group less able.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `π`, `hπ`: a policy of the robot
* `os`: the members
* `o`: a new member
* `c`: the cell
* `s`: the state

The result is the inequality. -/
theorem groupPrevents_mono (hD : D.Ok) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π)
    (os : List (Fin n)) (o : Fin n) (c : St → Bool) (s : St) :
    D.groupPrevents os c π s ≤ D.groupPrevents (o :: os) c π s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    rw [groupPrevents_eq, groupPrevents_eq]
    cases hs : D.model.terminal s with
    | true => simp only [ite_true, le_refl]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine lmax_le _ (List.ne_nil_of_mem (joint_mem_group s os)) fun μ hμ => ?_
      refine le_trans ?_ (le_lmax _ (List.mem_append_left _ hμ) rfl)
      refine FinDist.domQB_expect_mono _ ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1).1 _ _
        fun a ha => ?_
      refine FinDist.domQB_expect_mono _ (group_next hD hs hμ ((hπ s).1 a ha)).1 _ _ fun s' _ => ?_
      by_cases h' : D.model.rank s' < D.model.rank s
      · simp only [h', ite_true]
        exact ih _ h' s' rfl
      · simp only [h', ite_false, le_refl]

/-- **`M_any ≤ M_o`**: what no single overseer can prevent, `o` cannot prevent either.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `κ`, `ε`, `hε`: the exponent, and the floor, positive
* `os`, `o`, `ho`: the overseers, and one of them
* `π`, `s`: the robot's policy and the state

The result is the inequality. -/
theorem any_le_by (κ : ℕ) {ε : ℝ} (hε : 0 < ε) {os : List (Fin n)} {o : Fin n} (ho : o ∈ os)
    (π : St → FinDist ℝ Ar) (s : St) :
    D.unpreventedAny κ ε os π s ≤ D.unpreventedBy κ ε o π s :=
  D.deficitFor_anti κ hε (q := fun c => (D.watchedBy o).canPrevent c π s) fun _ _ =>
    le_lmax _ ho rfl

/-- **`M_together ≤ M_any`**: what the overseers cannot prevent together, no single one can prevent.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `π`, `hπ`: a policy of the robot
* `κ`, `ε`, `hε`: the exponent, and the floor, positive
* `os`, `h`: the overseers, at least one
* `s`: the state

The result is the inequality. -/
theorem together_le_any (hD : D.Ok) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) {os : List (Fin n)} (h : os ≠ []) (s : St) :
    D.unpreventedTogether κ ε os π s ≤ D.unpreventedAny κ ε os π s :=
  D.deficitFor_anti κ hε (q := D.anyPrevents os π s) fun c _ =>
    lmax_le _ h fun _ ho => canPrevent_le_group hD hπ ho c s

/-! ### Exactly one behaviour -/

/-- another measure of what cannot be prevented, in the same versions, fits the induction.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `v`, `hv`: the versions, and what their measures read
* `M'`, `hM`: the measure; it reads the choices from the state on

The result is `Fits`. -/
theorem fits_steer {v : Versions St Ar} (hv : v.Fits D) {M' : (St → FinDist ℝ Ar) → St → ℝ}
    (hM : ∀ π π' : St → FinDist ℝ Ar, ∀ s,
      (∀ s', D.model.rank s' < D.model.rank s ∨ s' = s → π s' = π' s') → M' π s = M' π' s) :
    ({ v with steer := M' } : Versions St Ar).Fits D where
  lp := hv.lp
  steer π π' _ _ s h := hM π π' s h
  harm := hv.harm

/-- what no single overseer can prevent reads the choices from the state on.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `κ`, `ε`, `os`: the exponent, the floor and the overseers
* `π`, `π'`, `s`, `h`: two policies that agree at the state and at every state of lower rank

The result is that both values agree. -/
theorem unpreventedAny_reads (κ : ℕ) (ε : ℝ) (os : List (Fin n)) (π π' : St → FinDist ℝ Ar)
    (s : St) (h : ∀ s', D.model.rank s' < D.model.rank s ∨ s' = s → π s' = π' s') :
    D.unpreventedAny κ ε os π s = D.unpreventedAny κ ε os π' s := by
  have e : D.anyPrevents os π s = D.anyPrevents os π' s := funext fun c =>
    Responsibility.lmax_congr _ fun o _ => canPrevent_reads (D := D.watchedBy o) c h
  rw [unpreventedAny, unpreventedAny, e]

/-- what the overseers cannot prevent together reads the choices from the state on.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `κ`, `ε`, `os`, `π`, `π'`, `s`, `h`: as in `unpreventedAny_reads`

The result is that both values agree. -/
theorem unpreventedTogether_reads (κ : ℕ) (ε : ℝ) (os : List (Fin n)) (π π' : St → FinDist ℝ Ar)
    (s : St) (h : ∀ s', D.model.rank s' < D.model.rank s ∨ s' = s → π s' = π' s') :
    D.unpreventedTogether κ ε os π s = D.unpreventedTogether κ ε os π' s :=
  congrArg _ (funext fun _ => below_congr s fun s' hs' f => by rw [h s' hs'])

/-- **One is enough: exactly one behaviour follows the rule.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`, `hD`: the data and their laws
* `b`: how strongly each part counts
* `v`, `hv`, `hr`: the versions, and what their measures and the reference read
* `κ`, `ε`, `os`: the exponent, the floor and the overseers
* `hc`: the level reads later choices only

The result is a behaviour that follows the rule with `M = M_any`, and every other one agrees with it
at every state that is not terminal. -/
theorem any_exactly_one [DecidableEq St] (hD : D.Ok) (b : Strengths) {v : Versions St Ar}
    (hv : v.Fits D) (hr : D.Later v.ref) (hc : D.Later v.cap) (κ : ℕ) (ε : ℝ) (os : List (Fin n)) :
    ∃ p, D.Obeys b { v with steer := D.unpreventedAny κ ε os } p ∧
      ∀ p', D.Obeys b { v with steer := D.unpreventedAny κ ε os } p' →
        ∀ s, D.model.terminal s = false → p' s = p s :=
  obeys_exactly_one hD b (fits_steer hv (unpreventedAny_reads κ ε os)) hr hc

/-- **Together: exactly one behaviour follows the rule.**

* the arguments: as in `any_exactly_one`

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`: the data (implicit)
* `hD`: the laws of the data
* `b`: how strongly each part counts
* `v`: the versions: reference, level and contribution to harm (implicit)
* `hc`: the level reads later choices only
* `κ`: the exponent
* `ε`: a number
* `os`: an element of `List (Fin n)`
* `hv`, `hr`: `v.Fits D`; `D.Later v.ref`

The result is a behaviour that follows the rule with `M = M_together`, and every other one agrees
with it at every state that is not terminal. -/
theorem together_exactly_one [DecidableEq St] (hD : D.Ok) (b : Strengths) {v : Versions St Ar}
    (hv : v.Fits D) (hr : D.Later v.ref) (hc : D.Later v.cap) (κ : ℕ) (ε : ℝ) (os : List (Fin n)) :
    ∃ p, D.Obeys b { v with steer := D.unpreventedTogether κ ε os } p ∧
      ∀ p', D.Obeys b { v with steer := D.unpreventedTogether κ ε os } p' →
        ∀ s, D.model.terminal s = false → p' s = p s :=
  obeys_exactly_one hD b (fits_steer hv (unpreventedTogether_reads κ ε os)) hr hc

end Proposal

end SafeAgents.Constrained

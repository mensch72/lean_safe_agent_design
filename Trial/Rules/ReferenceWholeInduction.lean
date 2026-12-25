import Trial.Rules.ConstrainedAxioms
import Trial.Rules.ReferenceWhole

/-!
# Backward induction for a rule at one state (trial)

Models of the Round domain are acyclic. So a rule at one state (`RuleAt`) that is regular can be
followed in a whole model state by state, from the end (`Follows`,
`Trial/Rules/ReferenceWhole.lean`):

* **`follows_exists`**: a rule that is defined at every choice point (K1) can be followed in every
  whole model;
* **`follows_unique`**: a rule that is determined (K2) can be followed in at most one way: the laws
  at all states that are not terminal agree;
* **`follows_exactly_one`**: both together give exactly one behaviour;
* **`follows_extend`**: under (K1) every behaviour that follows the rule at the states of a rank
  below `N` agrees there with one that follows it everywhere. So a choice among several allowed laws
  at an early stage of the induction never blocks a later stage: the behaviours that follow the rule
  are exactly the ones that arise when one goes through the states from the end and picks at each
  state some allowed law.

The object of long-term power is any one that meets `LPFits`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- Every situation has a behaviour.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `W`: the situation
* `hW`: its model lies in the Round domain

The result is a behaviour (all actions equally likely). -/
theorem exists_behaviour {W : Whole n St Ar Ah Γ} (hW : W.model.WF) : ∃ p, W.Behaviour p := by
  refine ⟨fun s => Par.law ⟨1, 1, 1, 1, 0, 1, 1, 1⟩
    ⟨W.model.robotMenu s, fun _ => 0, fun _ => 0, fun _ => 0, 0⟩ 0, fun s hs => ?_⟩
  exact law_mem (P := ⟨1, 1, 1, 1, 0, 1, 1, 1⟩)
    (c := ⟨W.model.robotMenu s, fun _ => 0, fun _ => 0, fun _ => 0, 0⟩) one_pos
    (hW.form.robotMenu_ok s hs).1 (hW.form.robotMenu_ok s hs).2 0

open Classical in
/-- **Every partial solution extends.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `L`: an object of long-term power
* `hL`: `LPFits L`
* `W`: the situation
* `hW`: the laws of the situation
* `T`: the rule at one state
* `hT`: the rule is regular
* `h1`: the rule is defined at every choice point, (K1)
* `N`: a bound of the rank
* `p₀`: a behaviour
* `h₀`: `p₀` is a behaviour
* `hf`: `p₀` follows the rule at the states of a rank below `N`

The result is a behaviour that follows the rule at every state and agrees with `p₀` at the states of
a rank below `N`. -/
theorem follows_extend [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) {T : RuleAt Ar} (hT : T.Regular) (h1 : AxiomK1 T) (N : ℕ)
    {p₀ : St → Ar → ℝ} (h₀ : W.Behaviour p₀) (hf : ∀ s, W.model.rank s < N →
      W.model.terminal s = false → ∃ r, T (W.point L p₀ s) r (p₀ s)) :
    ∃ p, Follows T L W p ∧ ∀ s, W.model.rank s < N → p s = p₀ s := by
  let mix : (s : St) → (∀ s', W.model.rank s' < W.model.rank s → Ar → ℝ) → St → Ar → ℝ :=
    fun s f s' => if h : W.model.rank s' < W.model.rank s then f s' h else p₀ s'
  let G : (s : St) → (∀ s', W.model.rank s' < W.model.rank s → Ar → ℝ) → Ar → ℝ := fun s f =>
    if h : N ≤ W.model.rank s ∧ W.model.terminal s = false ∧
      ∃ x r, T (W.point L (mix s f) s) r x then h.2.2.choose else p₀ s
  have wf : WellFounded fun s' s => W.model.rank s' < W.model.rank s :=
    (measure W.model.rank).wf
  let p : St → Ar → ℝ := wf.fix G
  have hp : ∀ s, p s = G s fun s' _ => p s' := fun s => wf.fix_eq G s
  let m : St → St → Ar → ℝ := fun s => mix s fun s' _ => p s'
  have hm : ∀ s s', W.model.rank s' < W.model.rank s → m s s' = p s' := fun s s' h => dite_eq_left h
  have hm' : ∀ s s', ¬ W.model.rank s' < W.model.rank s → m s s' = p₀ s' := fun s s' h =>
    dite_eq_right h
  have hB : W.Behaviour p := by
    intro s
    induction hr : W.model.rank s using Nat.strong_induction_on generalizing s with
    | _ k ih =>
      intro hs
      have hmB : W.Behaviour (m s) := fun s' hs' => by
        by_cases h : W.model.rank s' < W.model.rank s
        · rw [hm s s' h]
          exact ih _ (hr ▸ h) s' rfl hs'
        · rw [hm' s s' h]
          exact h₀ s' hs'
      rw [hp s]
      by_cases h : N ≤ W.model.rank s ∧ W.model.terminal s = false ∧
          ∃ x r, T (W.point L (m s) s) r x
      · have e : G s (fun s' _ => p s') = h.2.2.choose := dite_eq_left h
        rw [e]
        obtain ⟨r, hr'⟩ := h.2.2.choose_spec
        exact hT.law _ (point_ok hL hW hmB hs) r _ hr'
      · have e : G s (fun s' _ => p s') = p₀ s := dite_eq_right h
        rw [e]
        exact h₀ s hs
  have hmB : ∀ s, W.Behaviour (m s) := fun s s' hs' => by
    by_cases h : W.model.rank s' < W.model.rank s
    · rw [hm s s' h]
      exact hB s' hs'
    · rw [hm' s s' h]
      exact h₀ s' hs'
  have hlow : ∀ s, W.model.rank s < N → p s = p₀ s := fun s hs => by
    rw [hp s]
    exact dite_eq_right fun h => absurd h.1 (not_le.2 hs)
  refine ⟨p, ⟨hB, fun s hs => ?_⟩, hlow⟩
  by_cases hN : W.model.rank s < N
  · obtain ⟨r, hr⟩ := hf s hN hs
    refine ⟨r, ?_⟩
    rw [hlow s hN]
    exact hT.reads _ _ (point_ok hL hW h₀ hs) (point_same hL hW h₀ hB hs fun s' h' _ =>
      (hlow s' (h'.trans hN)).symm) r _ hr
  · have hok := point_ok hL hW (hmB s) hs
    obtain ⟨r, x, hx⟩ := h1 _ hok
    have h : N ≤ W.model.rank s ∧ W.model.terminal s = false ∧
        ∃ x r, T (W.point L (m s) s) r x := ⟨not_lt.1 hN, hs, x, r, hx⟩
    have e : p s = h.2.2.choose := (hp s).trans (dite_eq_left h)
    obtain ⟨r', hr'⟩ := h.2.2.choose_spec
    refine ⟨r', ?_⟩
    rw [e]
    exact hT.reads _ _ hok (point_same hL hW (hmB s) hB hs fun s' h' _ => hm s s' h') r' _ hr'

/-- **A rule that is defined at every choice point can be followed in every whole model.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `L`, `hL`, `W`, `hW`, `T`, `hT`, `h1`: as in
  `follows_extend`

The result is a behaviour that follows the rule at every state that is not terminal. -/
theorem follows_exists [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) {T : RuleAt Ar} (hT : T.Regular) (h1 : AxiomK1 T) :
    ∃ p, Follows T L W p := by
  obtain ⟨p₀, h₀⟩ := exists_behaviour hW.wf
  obtain ⟨p, hp, -⟩ := follows_extend hL hW hT h1 0 h₀ fun s h => absurd h (Nat.not_lt_zero _)
  exact ⟨p, hp⟩

/-- **A determined rule can be followed in at most one way.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `L`, `hL`, `W`, `hW`, `T`, `hT`: as in
  `follows_extend`
* `h2`: the rule is determined, (K2)
* `p`, `p'`: two behaviours
* `h`, `h'`: both follow the rule
* `s`: a state; the unnamed hypothesis after it says that it is not terminal

The result is that the two behaviours have the same law at `s`. -/
theorem follows_unique [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) {T : RuleAt Ar} (hT : T.Regular) (h2 : AxiomK2 T)
    {p p' : St → Ar → ℝ} (h : Follows T L W p) (h' : Follows T L W p') (s : St) :
    W.model.terminal s = false → p s = p' s := by
  induction hr : W.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    intro hs
    have hsame := point_same hL hW h.1 h'.1 hs fun s' hs' ht => ih _ (hr ▸ hs') s' rfl ht
    obtain ⟨r, h3⟩ := h.2 s hs
    obtain ⟨r', h4⟩ := h'.2 s hs
    exact h2 _ (point_ok hL hW h'.1 hs) r _ r' _
      (hT.reads _ _ (point_ok hL hW h.1 hs) hsame r _ h3) h4

/-- **A rule that is defined and determined at every choice point gives exactly one behaviour in
every whole model**, by backward induction.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `L`, `hL`, `W`, `hW`, `T`, `hT`, `h1`: as in
  `follows_extend`
* `h2`: the rule is determined, (K2)

The result is a behaviour that follows the rule, and with which every behaviour that follows it
agrees at every state that is not terminal. -/
theorem follows_exactly_one [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) {T : RuleAt Ar} (hT : T.Regular) (h1 : AxiomK1 T)
    (h2 : AxiomK2 T) : ∃ p, Follows T L W p ∧ ∀ p', Follows T L W p' →
      ∀ s, W.model.terminal s = false → p' s = p s := by
  obtain ⟨p, hp⟩ := follows_exists hL hW hT h1
  exact ⟨p, hp, fun p' hp' => follows_unique hL hW hT h2 hp' hp⟩

end SafeAgents.Constrained

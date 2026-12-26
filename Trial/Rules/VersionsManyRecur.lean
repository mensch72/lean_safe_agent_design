import Trial.Rules.VersionsManyCuts
import Trial.Rules.VersionsManyMenus

/-!
# Infinitely many situations that recur: some policy fits the note's rule

Where situations recur and there are finitely many of them, some policy of the robot is consistent
with the note's rule (`OpenHier.steady_exists`). Here there may be infinitely many situations. The
numbers of the metric must then hardly depend on what the robot does far away.

* **`Settles`** says it by cuts: the weighted number of goals that take at most `n` steps, and the
  part of `V_L` of the first `n` steps, converge as `n` grows, uniformly in the policy.
* **`steady_everywhere`**: then some policy is consistent with the note's rule in all situations, if
  time goes on. The numbers are the limits of the cuts.

`Trial/Rules/VersionsManyRecurShrink.lean`, `VersionsManySlow.lean` and `VersionsManyCeiling.lean`
have conditions under which the cuts converge uniformly. `Trial/Rules/VersionsManyRecurLine.lean` is
an example with infinitely many situations that recur, and `VersionsManyGarden.lean` a world in
which no policy fits.

Definitions: `OpenHier.Settles`, `OpenHier.onMoves`.
-/

namespace SafeAgents

open Hierarchy Constrained Filter Topology

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- **The cuts converge uniformly in the policy**, in each situation: what the robot does after many
steps hardly matters, whatever it does.

* `[Fintype H]`: there are finitely many players
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `V`: for each policy the weighted numbers of goals of each human
* `W`: for each policy the values of `V_L`

The result is a proposition: these numbers are the uniform limits of the cuts. -/
structure Settles [Fintype H] (N : OpenHier H A Ar ι St)
    (V : (Sit ι St → Ar → ℝ) → H → Sit ι St → ℝ) (W : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ) :
    Prop where
  /-- the numbers of goals -/
  count : ∀ h s, TendstoUniformlyOn (fun n p => N.countWithin p h n s) (fun p => V p h s) atTop
    {p | N.Laws p}
  /-- the values of `V_L` -/
  low : ∀ s, TendstoUniformlyOn (fun n p => N.lowWithin p (V p) n s) (fun p => W p s) atTop
    {p | N.Laws p}

/-! ### Some policy fits -/

/-- **A policy that is given where the robot chooses, as a policy on all situations**; elsewhere it
is 0.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `x`: the policy where the robot chooses
* `s`, `a`: the situation and the action

The result is a number. -/
noncomputable def onMoves (N : OpenHier H A Ar ι St) (x : {s // N.Moves s} → Ar → ℝ)
    (s : Sit ι St) (a : Ar) : ℝ := by
  classical exact if h : N.Moves s then x ⟨s, h⟩ a else 0

/-- Where the robot chooses, it is the given policy.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `x`: the policy where the robot chooses
* `s`, `h`: a situation where the robot chooses (the first implicit)

The result is an equation. -/
theorem onMoves_of (x : {s // N.Moves s} → Ar → ℝ) {s : Sit ι St} (h : N.Moves s) :
    N.onMoves x s = x ⟨s, h⟩ := funext fun _ => dite_eq_left h

/-- **The limits of the cuts solve the note's recursions.**

* `[Fintype H]`: there are finitely many players
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `hS`: the data, which are sound (the first implicit)
* `V`, `W`, `h`: the uniform limits of the cuts (the first two implicit)
* `p`, `hp`: a policy (the first implicit)

The result is the two equations, for all situations. -/
theorem Settles.solves [Fintype H] (hS : N.Sound) {V : (Sit ι St → Ar → ℝ) → H → Sit ι St → ℝ}
    {W : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (h : N.Settles V W) {p : Sit ι St → Ar → ℝ}
    (hp : N.Laws p) : (∀ k s, V p k s = N.countGiven k s + N.countPart p k (V p k) s) ∧
      ∀ s, W p s = N.lowGiven p (V p) s + N.lowPart p (W p) s := by
  refine ⟨fun k s => ?_, fun s => ?_⟩
  · have h1 := (tendsto_add_atTop_iff_nat 1).2 ((h.count k s).tendsto_at hp)
    have h2 : Continuous fun f : Sit ι St → ℝ => N.countGiven k s + N.countPart p k f s :=
      continuous_const.add (countPart_continuous (q := fun _ => p) hS (fun _ _ => continuous_const)
        k (fun s => continuous_apply s) s)
    exact tendsto_nhds_unique h1 ((h2.tendsto _).comp
      (tendsto_pi_nhds.2 fun s => (h.count k s).tendsto_at hp))
  · have h1 := (tendsto_add_atTop_iff_nat 1).2 ((h.low s).tendsto_at hp)
    have h2 : Continuous fun f : Sit ι St → ℝ => N.lowGiven p (V p) s + N.lowPart p f s :=
      continuous_const.add (lowPart_continuous (q := fun _ => p) (fun _ _ => continuous_const)
        (fun s => continuous_apply s) s)
    exact tendsto_nhds_unique h1 ((h2.tendsto _).comp
      (tendsto_pi_nhds.2 fun s => (h.low s).tendsto_at hp))

/-- **If time goes on, the limits of the cuts of `V_L` are positive.**

* `[Fintype H]`: there are finitely many players
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `hH`, `hS`: the data; hand-overs lower the rank, and the data are sound (the first implicit)
* `hT`: every action takes time with a positive chance, or leads to situations of lower rank only
* `V`, `W`, `h`: the uniform limits of the cuts (the first two implicit)
* `p`, `hp`: a policy (the first implicit)
* `s`: the situation

The result is an inequality for every situation. -/
theorem Settles.low_pos [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound) (hT : ∀ F, N.TimeRuns F)
    {V : (Sit ι St → Ar → ℝ) → H → Sit ι St → ℝ} {W : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    (h : N.Settles V W) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) : ∀ s, 0 < W p s := by
  classical
  have h0 : ∀ s, 0 ≤ W p s := fun s =>
    ge_of_tendsto' ((h.low s).tendsto_at hp) fun n => lowWithin_nonneg hS hp _ n s
  have key : ∀ k s, N.base.rank s = k → 0 < W p s := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s hk
      obtain ⟨h1, h2, h3⟩ := low_iff.1 fun s' (_ : s' ∈ ({s} : Finset (Sit ι St))) =>
        (h.solves hS hp).2 s'
      have hs := Finset.mem_singleton_self s
      cases hμ : N.base.hand s with
      | some μ =>
        rw [h1 s hs μ hμ]
        exact WholeLow.expect_pos_on (hS.handed s μ hμ) fun s' hs' =>
          ih _ (hk ▸ hH s μ hμ s' hs') s' rfl
      | none =>
        cases he : N.base.atEdge s with
        | true => exact (h2 s hs hμ he) ▸ hS.edge_pos s
        | false =>
          match s, hs, hμ, he, hk with
          | [], _, _, he, _ => exact absurd he (by simp [atEdge])
          | ix :: up, hs, hμ, he, hk =>
            have hm : N.Moves (ix :: up) := ⟨hμ, he⟩
            have hl := hp _ hm
            have hpos : ∀ a ∈ N.base.menuAt (ix :: up), 0 < N.lowAfter (V p) (W p) ix up a := by
              intro a ha
              have hq := hS.move ix.1 ix.2 hm.2 a ha
              have hd := hS.dur ix.1 ix.2 hm.2 a ha
              have hk' : 0 < (2 : ℝ) ^ (-(N.par.η * N.powerOf (V p) (ix :: up))) :=
                Real.rpow_pos_of_pos two_pos _
              refine lt_expect_of hq
                (fun m hm' => (low_step hS.rate (hd m hm') hk' le_rfl (h0 _)).1) ?_
              rcases hT {ix :: up} ix up (Finset.mem_singleton_self _) hm a ha with
                ⟨m, hm', h⟩ | hr
              · exact ⟨m, hm', (low_step hS.rate (hd m hm') hk' le_rfl (h0 _)).2 (Or.inl h)⟩
              · obtain ⟨m, hm'⟩ := support_nonempty hq
                exact ⟨m, hm', (low_step hS.rate (hd m hm') hk' le_rfl (h0 _)).2
                  (Or.inr (ih _ (hk ▸ hr m hm') _ rfl))⟩
            rw [h3 ix up hs hm]
            have h7 := sum_lt_of_laws hl (g := fun a => -1 * N.lowAfter (V p) (W p) ix up a)
              (c := 0) fun a ha => by linarith [hpos a ha]
            have h8 : ∑ a ∈ N.base.menuAt (ix :: up),
                p (ix :: up) a * (-1 * N.lowAfter (V p) (W p) ix up a) =
                -1 * ∑ a ∈ N.base.menuAt (ix :: up),
                  p (ix :: up) a * N.lowAfter (V p) (W p) ix up a := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ => by ring
            show 0 < ∑ a ∈ N.base.menuAt (ix :: up), _
            linarith [h8 ▸ h7]
  exact fun s => key _ s rfl

/-- **Some policy is consistent with the note's rule in infinitely many situations that recur**, if
the cuts converge uniformly in the policy, and if time goes on.

* `[Fintype H]`: there are finitely many players
* `[Finite Ar]`: there are finitely many actions of the robot
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `hH`, `hS`: the data; hand-overs lower the rank, and the data are sound (the first implicit)
* `hT`: every action takes time with a positive chance, or leads to situations of lower rank only
* `hm`: where the robot chooses, some action is available
* `V`, `W`, `h`: for each policy the uniform limits of the cuts (the first two implicit)

The result is a policy that is consistent, with these numbers, in every finite set of situations, so
in all of them. -/
theorem steady_everywhere [Fintype H] [Finite Ar] (hH : N.base.HandLaw) (hS : N.Sound)
    (hT : ∀ F, N.TimeRuns F) (hm : ∀ s, N.Moves s → (N.base.menuAt s).Nonempty)
    {V : (Sit ι St → Ar → ℝ) → H → Sit ι St → ℝ} {W : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    (h : N.Settles V W) : ∃ p, N.Laws p ∧ ∀ F, N.Steady F p (V p) (W p) := by
  classical
  let menu : {s // N.Moves s} → Finset Ar := fun i => N.base.menuAt i.1
  let q : ↥(allLaws menu) → Sit ι St → Ar → ℝ := fun x => N.onMoves x.1
  have hq : ∀ x, N.Laws (q x) := fun x s hs => by
    have := x.2 ⟨s, hs⟩ (Set.mem_univ _)
    rwa [← onMoves_of x.1 hs] at this
  have hc : ∀ s a, Continuous fun x => q x s a := fun s a => by
    by_cases hs : N.Moves s
    · have h1 : Continuous fun x : ↥(allLaws menu) => x.1 ⟨s, hs⟩ a :=
        (continuous_apply a).comp ((continuous_apply _).comp continuous_subtype_val)
      exact h1.congr fun x => (congrFun (onMoves_of x.1 hs) a).symm
    · exact continuous_const.congr fun x => (dite_eq_right hs).symm
  have hu : ∀ {f : ℕ → (Sit ι St → Ar → ℝ) → ℝ} {g : (Sit ι St → Ar → ℝ) → ℝ},
      TendstoUniformlyOn f g atTop {p | N.Laws p} → (∀ n, Continuous fun x => f n (q x)) →
        Continuous fun x => g (q x) := fun {f g} h1 h2 => by
    have h3 := h1.comp q
    rw [show q ⁻¹' {p | N.Laws p} = Set.univ from Set.eq_univ_of_forall hq,
      tendstoUniformlyOn_univ] at h3
    exact h3.continuous (Frequently.of_forall h2)
  have hV1 : ∀ x k s, 1 ≤ V (q x) k s := fun x k s =>
    ge_of_tendsto' ((h.count k s).tendsto_at (hq x)) fun n => one_le_countWithin hS (hq x) k n s
  have hVc : ∀ k s, Continuous fun x => V (q x) k s := fun k s =>
    hu (h.count k s) fun n => countWithin_continuous hS hc k n s
  have hWc : ∀ s, Continuous fun x => W (q x) s := fun s =>
    hu (h.low s) fun n => lowWithin_continuous hS hc hV1 hVc n s
  have hWp : ∀ x s, 0 < W (q x) s := fun x => h.low_pos hH hS hT (hq x)
  -- the rule depends continuously on the policy
  have hr : ∀ (i : {s // N.Moves s}) (a : Ar), Continuous fun x => N.ruleOf (W (q x)) i.1 a := by
    rintro ⟨s, hs⟩ a
    show Continuous fun x => N.ruleOf (W (q x)) s a
    have ha : ∀ c ∈ N.base.menuAt s, (∀ x, 0 < N.after (W (q x)) s c) ∧
        Continuous fun x => N.after (W (q x)) s c := by
      intro c hc'
      match s, hs, hc' with
      | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
      | ix :: up, hs, hc' =>
        exact ⟨fun x => WholeLow.expect_pos_on (hS.move ix.1 ix.2 hs.2 c hc') fun m _ => hWp x _,
          expect_continuous fun m _ => hWc _⟩
    by_cases hmem : a ∈ N.base.menuAt s
    · have hQ : ∀ c ∈ N.base.menuAt s, Continuous fun x =>
          (2 : ℝ) ^ (N.par.β * levelL N.par.η (N.after (W (q x)) s c)) := fun c hc' =>
        Continuous.rpow continuous_const (continuous_const.mul (continuous_const.mul
          (((ha c hc').2.log fun x => ((ha c hc').1 x).ne').div_const _)))
          fun _ => Or.inl two_ne_zero
      refine ((hQ a hmem).div (continuous_finsetSum _ hQ) fun x => ?_).congr fun x =>
        (ite_eq_left hmem).symm
      exact (Finset.sum_pos (fun c _ => Real.rpow_pos_of_pos two_pos _) ⟨a, hmem⟩).ne'
    · exact continuous_const.congr fun x => (ite_eq_right hmem).symm
  obtain ⟨x, hx⟩ := fits_on_all (menu := menu) (fun i => hm i.1 i.2)
    (rule := fun x i => N.ruleOf (W (q x)) i.1) (fun x i => ruleOf_mem N _ (hm i.1 i.2)) hr
  obtain ⟨e1, e2⟩ := h.solves hS (hq x)
  refine ⟨q x, hq x, fun F => ⟨⟨fun k s _ => hV1 x k s, fun k => ?_, fun k => ?_, fun k => ?_⟩,
    ⟨fun s _ => hWp x s, ?_, ?_, ?_⟩, fun s _ hs a => ?_⟩⟩
  · exact (count_iff.1 fun s _ => e1 k s).1
  · exact (count_iff.1 fun s _ => e1 k s).2.1
  · exact (count_iff.1 fun s _ => e1 k s).2.2
  · exact (low_iff.1 fun s _ => e2 s).1
  · exact (low_iff.1 fun s _ => e2 s).2.1
  · exact (low_iff.1 fun s _ => e2 s).2.2
  · show N.onMoves x.1 s a = _
    rw [onMoves_of x.1 hs]
    exact (congrFun (congrFun hx ⟨s, hs⟩) a).symm

end OpenHier

end SafeAgents

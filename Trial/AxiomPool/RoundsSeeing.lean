import Trial.AxiomPool.RoundsAfter
import Trial.AxiomPool.RoundsCopies

/-!
# The pool of axioms: seeing what chance did (trial, for review)

Chance draws, and the person acts. It chooses its act before it sees the draw (`chooseBefore`) or
after (`chooseAfter`). `AxiomDefer` in `OthersGoals.lean` says that to choose after gives at least
the power of choosing before. Here is the strict form.

* `AxiomSeeing o`: **if seeing what chance did lets the person bring about some end state with a
  greater probability, then seeing it gives strictly more power.** The function `o` gives the end
  state of an outcome. With `o = id` an outcome is an end state, and the draw is no part of it.
* `AxiomSeeingRounds`: the same over several rounds, where the person has the same acts in every
  round (`SameActs`), so that it can also act without seeing where it is, and where every landing,
  also one that chance alone decides, is a waypoint.

**Verdicts** for the metric of the published note:

| Axiom | the note's metric | fails for |
|---|---|---|
| `AxiomSeeing o`, `ζ > 0` | holds exactly for `o` injective or constant | the reachable outcomes |
| `AxiomSeeingRounds` | fails for every exponent | |

The third column names the metric that counts the outcomes that can be reached. The reason of the
failure over several rounds: an itinerary names every waypoint, also those that chance decides. So
one who does not see where it is attains every itinerary with the same probability as one who sees
it, and has the same power (`SameActs.power_unseen`). For goals of any kind, to see gives strictly
more power exactly if some goal is attained with a greater mean (`goalPower_lt_iff`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `endReach`, `SameActs`, `SameActs.tree`, `SameActs.unseen`, the axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Pool

/-- a sum of powers rises strictly exactly if one of the numbers does.

* `[Fintype ι]`: `ι` is finite
* `hζ`, `hv`, `ha`, `h`: `0 < ζ`; `∀ (i : ι), 0 < v i`; `∀ (i : ι), 0 ≤ a i`; `∀ (i : ι), a i ≤ b i`
* `ι`: the index set, finite (implicit)
* `ζ`: the exponent, with `hζ`: positive
* `v`: the weights, with `hv`: positive
* `a`, `b`: the numbers, with `ha`: not negative, and `h`: none falls

The result is the equivalence. -/
theorem sum_rpow_lt_iff {ι : Type} [Fintype ι] {ζ : ℝ} (hζ : 0 < ζ) {v a b : ι → ℝ}
    (hv : ∀ i, 0 < v i) (ha : ∀ i, 0 ≤ a i) (h : ∀ i, a i ≤ b i) :
    ∑ i, v i * a i ^ ζ < ∑ i, v i * b i ^ ζ ↔ ∃ i, a i < b i := by
  constructor
  · intro hlt
    by_contra hn
    have e : a = b := funext fun i => le_antisymm (h i) (not_lt.1 fun hi => hn ⟨i, hi⟩)
    rw [e] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨i, hi⟩
    exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ha j) (h j) hζ.le) (hv j).le) ⟨i, Finset.mem_univ i,
        mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (ha i) hi hζ) (hv i)⟩

section
variable {Ω E : Type} [Fintype Ω]

/-- **where no goal loses, power rises strictly exactly if the greatest mean of some goal rises.**

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hs`, `hM`: `0 < ζ`; `G.Ok`; `G.HasSure`; `M.Ok`
* `hL`, `h`: `L.Ok`; `∀ (g : G.Goal), M.best (G.util g) ≤ L.best (G.util g)`
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent, with `hζ`: positive
* `G`: the goals, with `hG`: positive volumes, degrees in [0, 1], and `hs`: a sure goal
* `M`, `L`: the menus, with `hM`, `hL`: probability laws, and `h`: no goal is attained worse in `L`

The result is the equivalence. -/
theorem goalPower_lt_iff {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) (hs : G.HasSure)
    {M L : Menu Ω} (hM : M.Ok) (hL : L.Ok) (h : ∀ g, M.best (G.util g) ≤ L.best (G.util g)) :
    goalPower ζ G M < goalPower ζ G L ↔ ∃ g, M.best (G.util g) < L.best (G.util g) := by
  rw [← not_le, goalPower_le_iff hζ (goalCount_pos ζ hG hs hL) (goalCount_pos ζ hG hs hM), not_le]
  exact sum_rpow_lt_iff hζ (fun g => Real.rpow_pos_of_pos (hG.1 g) _)
    (fun g => Menu.best_nonneg hM fun ω => (hG.2 g ω).1) h

/-- **for the note's metric in one round**: where no outcome becomes less reachable, power rises
strictly exactly if some outcome becomes more reachable.

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`, `hM`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y`; `M.Ok`
* `hL`, `h`: `L.Ok`; `∀ (y : Ω), M.reach y ≤ L.reach y`
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive
* `M`, `L`: the menus, with `hM`, `hL`: probability laws, and `h`: no outcome is less reachable in
  `L`

The result is the equivalence. -/
theorem noteMenu_lt_iff {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 < t y)
    {M L : Menu Ω} (hM : M.Ok) (hL : L.Ok) (h : ∀ y, M.reach y ≤ L.reach y) :
    noteMenu ζ w t M < noteMenu ζ w t L ↔ ∃ y, M.reach y < L.reach y := by
  have ht' : ∀ y, 0 ≤ t y := fun y => (ht y).le
  rw [noteMenu, noteMenu, ← not_le, goalPower_le_iff hζ
    (zero_lt_one.trans_le (one_le_goalCount_step ζ hw ht' hL))
    (zero_lt_one.trans_le (one_le_goalCount_step ζ hw ht' hM)), not_le, goalCount_step ζ w ht' hM,
    goalCount_step ζ w ht' hL, add_lt_add_iff_left,
    sum_rpow_lt_iff hζ (fun y => Real.rpow_pos_of_pos (hw y) _)
      (fun y => mul_nonneg (ht' y) (Menu.reach_nonneg hM y))
      fun y => mul_le_mul_of_nonneg_left (h y) (ht' y)]
  exact exists_congr fun y => mul_lt_mul_iff_right₀ (ht y)

/-! ### One round -/

open Classical in
/-- **the greatest probability of an end state.**

* `E`: the end states (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many, and `E`: the end states (both implicit)
* `o`: the end state of each outcome
* `M`: the menu
* `e`: the end state

The result is a real number. -/
noncomputable def endReach (o : Ω → E) (M : Menu Ω) (e : E) : ℝ :=
  M.best fun ω => if o ω = e then 1 else 0

/-- if no two outcomes have the same end state, the greatest probability of an end state is that of
its outcome.

* `E`: the end states (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `ho`: `Function.Injective o`
* `Ω`: the outcomes, finitely many, and `E`: the end states (both implicit)
* `o`: the end state of each outcome, with `ho`: no two share one
* `M`: the menu
* `ω`: the outcome

The result is the equation. -/
theorem endReach_injective {o : Ω → E} (ho : Function.Injective o) (M : Menu Ω) (ω : Ω) :
    endReach o M (o ω) = M.reach ω := by
  classical
  have h : ∀ i, ∑ ω', M.law i ω' * (if o ω' = o ω then (1 : ℝ) else 0) = M.law i ω := fun i => by
    simp [ho.eq_iff]
  refine le_antisymm (Menu.best_le fun i => ?_) (Menu.reach_le fun i => ?_)
  · exact (h i).le.trans (M.le_reach ω i)
  · exact (h i).symm.le.trans (M.le_best (fun ω' => if o ω' = o ω then 1 else 0) i)

/-- **If seeing what chance did lets the person bring about some end state with a greater
probability, then seeing it gives strictly more power.**

* `E`: the end states (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many, and `E`: the end states (both implicit)
* `o`: the end state of each outcome
* `X`: the power of a menu

The axiom quantifies over the draws `C` with their probabilities `γ`, the acts `A`, and the laws `K`
of the outcome after each draw and act. The result is a proposition. -/
def AxiomSeeing (o : Ω → E) (X : Menu Ω → ℝ) : Prop :=
  ∀ (C A : Type) [Fintype C] [Fintype A] [Nonempty A] (γ : C → ℝ) (K : C → A → Ω → ℝ),
    (∀ c, 0 ≤ γ c) → ∑ c, γ c = 1 → (∀ c a, (∀ ω, 0 ≤ K c a ω) ∧ ∑ ω, K c a ω = 1) →
      (∃ e, endReach o (chooseBefore γ K) e < endReach o (chooseAfter γ K) e) →
        X (chooseBefore γ K) < X (chooseAfter γ K)

/-- **the exact verdict for the note's metric**: the axiom holds if no two outcomes have the same
end state, and it says nothing if all have the same; in every other case it fails. The example of
the failure: with the right act the draw decides which of two outcomes with the same end state
comes, and every other act leads to a third outcome. To see the draw makes the end state sure, but
each of the two outcomes keeps its probability 1/2.

* `E`: the end states (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y`
* `Ω`: the outcomes, finitely many, and `E`: the end states (both implicit)
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive
* `o`: the end state of each outcome

The result is the equivalence. -/
theorem note_seeing_iff {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 < t y)
    (o : Ω → E) : AxiomSeeing o (noteMenu ζ w t) ↔
      Function.Injective o ∨ ∀ ω ω', o ω = o ω' := by
  classical
  constructor
  · intro H
    by_contra hn
    rw [not_or, Function.Injective] at hn
    push Not at hn
    obtain ⟨⟨x, y, hxy, hne⟩, a, b, hab⟩ := hn
    obtain ⟨z, hz⟩ : ∃ z, o z ≠ o x := by
      by_cases h : o a = o x
      · exact ⟨b, fun hb => hab (h.trans hb.symm)⟩
      · exact ⟨a, h⟩
    let out : Bool → Option Bool → Ω := fun c a => if a = some c then (if c then x else y) else z
    let K : Bool → Option Bool → Ω → ℝ := fun c a ω => if ω = out c a then 1 else 0
    let γ : Bool → ℝ := fun _ => 1 / 2
    have h0 : ∀ c, 0 ≤ γ c := fun _ => by norm_num [γ]
    have h1 : ∑ c, γ c = 1 := by norm_num [γ]
    have hK : ∀ c a, (∀ ω, 0 ≤ K c a ω) ∧ ∑ ω, K c a ω = 1 := fun c a =>
      ⟨fun ω => by dsimp only [K]; split_ifs <;> norm_num, by simp [K]⟩
    have k := choose_ok h0 h1 hK
    have q1 : out true none = z := ite_eq_right (by simp)
    have q2 : out false none = z := ite_eq_right (by simp)
    have q3 : out true (some true) = x := by simp [out]
    have q4 : out false (some true) = z := ite_eq_right (by simp)
    have q5 : out true (some false) = z := ite_eq_right (by simp)
    have q6 : out false (some false) = y := by simp [out]
    have hr : ∀ ω, (chooseAfter γ K).reach ω ≤ (chooseBefore γ K).reach ω := fun ω => by
      refine Menu.reach_le fun (f : Bool → Option Bool) => ?_
      have e0 := (chooseBefore γ K).le_reach ω (none : Option Bool)
      have e1 := (chooseBefore γ K).le_reach ω (some true : Option Bool)
      have e2 := (chooseBefore γ K).le_reach ω (some false : Option Bool)
      have e3 := Menu.reach_nonneg k.1 ω
      generalize (chooseBefore γ K).reach ω = R at e0 e1 e2 e3 ⊢
      have v : ∀ g : Bool → Option Bool, ∑ c, γ c * K c (g c) ω
          = 1 / 2 * (if ω = out true (g true) then 1 else 0)
            + 1 / 2 * (if ω = out false (g false) then 1 else 0) := fun g =>
        Fintype.sum_bool fun c => γ c * K c (g c) ω
      have n0 := (v fun _ => none).symm.le.trans e0
      have n1 := (v fun _ => some true).symm.le.trans e1
      have n2 := (v fun _ => some false).symm.le.trans e2
      beta_reduce at n0 n1 n2
      rw [q1, q2] at n0
      rw [q3, q4] at n1
      rw [q5, q6] at n2
      refine (v f).le.trans ?_
      have o1 : out true (f true) = x ∨ out true (f true) = z := by
        rcases f true with _ | _ | _
        exacts [.inr q1, .inr q5, .inl q3]
      have o2 : out false (f false) = y ∨ out false (f false) = z := by
        rcases f false with _ | _ | _
        exacts [.inr q2, .inl q6, .inr q4]
      by_cases c1 : ω = z
      · rw [ite_eq_left c1] at n0
        refine le_trans ?_ n0
        split_ifs <;> norm_num
      · rw [ite_eq_right c1] at n1 n2
        rcases o1 with o1 | o1 <;> rcases o2 with o2 | o2 <;> rw [o1, o2]
        · by_cases c2 : ω = x
          · rw [ite_eq_right (c := ω = y) fun h => hne (c2.symm.trans h)]
            exact n1
          · rw [ite_eq_right c2]
            exact n2
        · rw [ite_eq_right c1]
          exact n1
        · rw [ite_eq_right c1]
          exact n2
        · rw [ite_eq_right c1, mul_zero, add_zero]
          exact e3
    have m : ∀ (g : Bool → Option Bool) (u : Ω → ℝ), ∑ ω, (∑ c, γ c * K c (g c) ω) * u ω
        = 1 / 2 * u (out true (g true)) + 1 / 2 * u (out false (g false)) := fun g u => by
      have hu : ∀ c a, ∑ ω, K c a ω * u ω = u (out c a) := fun c a => by simp [K]
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hu]
      exact Fintype.sum_bool fun c => γ c * u (out c (g c))
    have hs : endReach o (chooseBefore γ K) (o x) < endReach o (chooseAfter γ K) (o x) := by
      have ux : (if o x = o x then (1 : ℝ) else 0) = 1 := ite_eq_left rfl
      have uy : (if o y = o x then (1 : ℝ) else 0) = 1 := ite_eq_left hxy.symm
      have uz : (if o z = o x then (1 : ℝ) else 0) = 0 := ite_eq_right hz
      have l1 : endReach o (chooseBefore γ K) (o x) ≤ 1 / 2 := by
        refine Menu.best_le fun (a : Option Bool) => (m (fun _ => a) _).le.trans ?_
        rcases a with _ | _ | _
        · rw [q1, q2, uz]; norm_num
        · rw [q5, q6, uy, uz]; norm_num
        · rw [q3, q4, ux, uz]; norm_num
      have l2 : (1 : ℝ) ≤ endReach o (chooseAfter γ K) (o x) := by
        refine le_trans (le_of_eq ?_) ((chooseAfter γ K).le_best _ (some : Bool → Option Bool))
        refine Eq.trans ?_ (m some _).symm
        rw [q3, q6, ux, uy]; norm_num
      linarith
    have h := H Bool (Option Bool) γ K h0 h1 hK ⟨o x, hs⟩
    by_cases he : ∀ ω, (chooseBefore γ K).reach ω ≤ (chooseAfter γ K).reach ω
    · obtain ⟨ω, hω⟩ := (noteMenu_lt_iff hζ hw ht k.1 k.2 he).1 h
      exact absurd (hr ω) (not_le.2 hω)
    · exact he fun ω => Menu.reach_le fun a =>
        (chooseAfter γ K).le_reach ω (fun _ => a : Bool → Option Bool)
  · rintro ho C A _ _ _ γ K h0 h1 hK ⟨e, he⟩
    have k := choose_ok h0 h1 hK
    by_cases hc : ∃ b : ℝ, (fun ω => if o ω = e then (1 : ℝ) else 0) = fun _ => b
    · obtain ⟨b, hb⟩ := hc
      have e1 : ∀ M : Menu Ω, M.Ok → endReach o M e = b := fun M hM =>
        (congrArg M.best hb).trans (Menu.best_const hM b)
      rw [e1 _ k.1, e1 _ k.2] at he
      exact absurd he (lt_irrefl _)
    · have hi : ∃ ω, o ω = e := by
        by_contra hn
        exact hc ⟨0, funext fun ω => ite_eq_right fun h => hn ⟨ω, h⟩⟩
      obtain ⟨ω, rfl⟩ := hi
      rcases ho with ho | ho
      · rw [endReach_injective ho, endReach_injective ho] at he
        exact (noteMenu_lt_iff hζ hw ht k.1 k.2 fun ω => Menu.reach_le fun a =>
          (chooseAfter γ K).le_reach ω (fun _ => a : C → A)).2 ⟨ω, he⟩
      · exact absurd ⟨1, funext fun ω' => ite_eq_left (ho ω' ω)⟩ hc

end

/-- **the number of outcomes that can be reached fails it**: a person who guesses a coin can be
right and can be wrong, whether or not it sees the coin; but only one who sees it can be sure to be
right.

The result is the negation of the axiom, with the outcomes as end states. -/
theorem not_reachable_seeing :
    ¬ AxiomSeeing id fun M : Menu Bool => (Nat.card {ω // 0 < M.reach ω} : ℝ) := fun H => by
  let K : Bool → Bool → Bool → ℝ := fun c a ω => if ω = (a == c) then 1 else 0
  have hK : ∀ c a, (∀ ω, 0 ≤ K c a ω) ∧ ∑ ω, K c a ω = 1 := fun c a =>
    ⟨fun ω => by dsimp only [K]; split_ifs <;> norm_num, by simp [K]⟩
  have b : ∀ a ω : Bool, ∑ c, (1 / 2 : ℝ) * K c a ω = 1 / 2 := fun a ω => by
    cases a <;> cases ω <;> simp [K]
  have r1 : ∀ ω, (chooseBefore (fun _ => 1 / 2) K).reach ω = 1 / 2 := fun ω =>
    reach_const _ fun a => b a ω
  have r2 : ∀ ω : Bool, 1 ≤ (chooseAfter (fun _ => 1 / 2) K).reach ω := fun ω => by
    refine le_trans (le_of_eq ?_) (Menu.le_reach _ ω (fun c => ω == c : Bool → Bool))
    show (1 : ℝ) = ∑ c, (1 / 2 : ℝ) * K c (ω == c) ω
    cases ω <;> norm_num [K]
  have h : (Nat.card {ω // 0 < (chooseBefore (fun _ => 1 / 2) K).reach ω} : ℝ)
      < Nat.card {ω // 0 < (chooseAfter (fun _ => 1 / 2) K).reach ω} := H Bool Bool (fun _ => 1 / 2)
        K (fun _ => by norm_num) (by norm_num) hK ⟨true, by
    show endReach id _ (id true) < endReach id _ (id true)
    rw [endReach_injective Function.injective_id, endReach_injective Function.injective_id, r1]
    linarith [r2 true]⟩
  have c1 : ∀ M : Menu Bool, (∀ ω, 0 < M.reach ω) → Nat.card {ω // 0 < M.reach ω} = 2 :=
    fun M hM => by
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv hM)]
      simp
  rw [c1 _ fun ω => by rw [r1]; norm_num, c1 _ fun ω => one_pos.trans_le (r2 ω)] at h
  exact lt_irrefl _ h

/-! ### Several rounds -/

/-- **a game with the same acts in every round**: a person can play it without seeing where it is.

* `A`: the acts

The result is a type. -/
inductive SameActs (A : Type) : Type 1
  /-- the game is over -/
  | stop : SameActs A
  /-- **a round**, after which the game goes on.

  * `[Fintype Y]`: `Y` is finite
  * `Y`: the waypoints, finitely many
  * `law`: the probability of each landing after each act
  * `w`, `d`: the volume of each waypoint and the time until it
  * `next`: how the game goes on after each waypoint -/
  | round (Y : Type) [Fintype Y] (law : A → Y → ℝ) (w d : Y → ℝ) (next : Y → SameActs A) :
      SameActs A

namespace SameActs
variable {A : Type} [Fintype A] [Nonempty A]

/-- **the tree of one who sees every landing.**

* `[Fintype A]`, `[Nonempty A]`: `A` is finite; `A` is not empty
* `A`: the acts, finitely many (implicit)
* the argument: the game

The result is a tree. -/
noncomputable def tree : SameActs A → Tree
  | .stop => .stop
  | @round _ Y _ law w d next => .round Y ⟨A, law⟩ w d fun y => (next y).tree

/-- **the plan of one who does not see where it is**: the act in a round depends on the number of
the round only.

* `[Fintype A]`, `[Nonempty A]`: `A` is finite; `A` is not empty
* `S`: an element of `Pool.SameActs A`
* `A`: the acts, finitely many (implicit)
* `S` and the last argument: the game, and the act for each number, from 0

The result is a plan. -/
noncomputable def unseeing : (S : SameActs A) → (ℕ → A) → S.tree.Plan
  | .stop, _ => (() : Unit)
  | round _ _ _ _ next, f => (f 0, fun y => (next y).unseeing fun n => f (n + 1))

/-- **the menu of one who does not see where it is.**

* `[Fintype A]`, `[Nonempty A]`: `A` is finite; `A` is not empty
* `A`: the acts, finitely many (implicit)
* `S`: the game

The result is a menu on the plays of the tree. -/
noncomputable def unseen (S : SameActs A) : Menu S.tree.Play where
  Opt := Set.range S.unseeing
  fin := Fintype.ofFinite _
  ne := ⟨⟨_, fun _ => Classical.arbitrary A, rfl⟩⟩
  law := fun p => S.tree.playLaw p.1

/-- **one who does not see where it is attains every itinerary as well as one who sees it**: the
itinerary tells which acts it takes.

* `[Fintype A]`, `[Nonempty A]`: `A` is finite; `A` is not empty
* `hr`, `hS`: `0 ≤ r`; `S.tree.Ok`
* `A`: the acts, finitely many (implicit)
* `r`: the rate of discounting, with `hr`: not negative
* `S`: the game, with `hS`: probability laws, positive volumes, no negative time
* `c`: the itinerary

The result is the equation of the greatest means. -/
theorem best_unseen {r : ℝ} (hr : 0 ≤ r) {S : SameActs A} (hS : S.tree.Ok) (c : S.tree.Itin) :
    S.unseen.best (S.tree.itinUtil r c) = S.tree.menu.best (S.tree.itinUtil r c) := by
  classical
  have key : ∃ f, S.tree.menu.best (S.tree.itinUtil r c)
      = ∑ x, S.tree.playLaw (S.unseeing f) x * S.tree.itinUtil r c x := by
    induction S with
    | stop =>
      refine ⟨fun _ => Classical.arbitrary A, (Tree.best_stop _).trans ?_⟩
      have h : ∑ _x : Unit, (1 : ℝ) * 1 = 1 := by simp
      exact h.symm
    | round Y law w d next ih =>
      rcases c with _ | ⟨y, c⟩
      · refine ⟨fun _ => Classical.arbitrary A, (Menu.best_const (Tree.ok_menu hS) 1).trans ?_⟩
        exact ((Finset.sum_congr rfl fun x _ => mul_one _).trans (Tree.ok_menu hS _).2).symm
      · obtain ⟨f, hf⟩ := ih y (hS.2.2.2 y) c
        obtain ⟨i, hi⟩ := Menu.exists_reach ⟨A, law⟩ y
        refine ⟨fun n => Nat.casesOn n i f, ?_⟩
        have h : ∑ x : (Σ y : Y, (next y).tree.Play), law i x.1
            * (next x.1).tree.playLaw ((next x.1).unseeing f) x.2
              * (round Y law w d next).tree.itinUtil r (some ⟨y, c⟩) x
                = expFactor r (d y) * law i y
                  * ∑ x, (next y).tree.playLaw ((next y).unseeing f) x
                    * (next y).tree.itinUtil r c x := by
          rw [Fintype.sum_sigma, Finset.sum_eq_single y]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            have e : (round Y law w d next).tree.itinUtil r (some ⟨y, c⟩) ⟨y, x⟩
                = expFactor r (d y) * (next y).tree.itinUtil r c x := dite_eq_left rfl
            rw [e]
            ring
          · intro y' _ hy
            refine Finset.sum_eq_zero fun x _ => ?_
            have e : (round Y law w d next).tree.itinUtil r (some ⟨y, c⟩) ⟨y', x⟩ = 0 :=
              dite_eq_right hy
            rw [e, mul_zero]
          · exact fun h => absurd (Finset.mem_univ y) h
        refine ((Tree.best_itin hr hS y c).trans ?_).trans h.symm
        rw [hf, hi]
  refine le_antisymm (Menu.best_le fun p => S.tree.menu.le_best _ p.1) ?_
  obtain ⟨f, hf⟩ := key
  rw [hf]
  exact S.unseen.le_best _ ⟨_, f, rfl⟩

/-- **over itineraries one who does not see where it is has the power of one who sees it.**

* `[Fintype A]`, `[Nonempty A]`: `A` is finite; `A` is not empty
* `hr`, `hS`: `0 ≤ r`; `S.tree.Ok`
* `A`: the acts, finitely many (implicit)
* `ζ`: the exponent
* `r`: the rate of discounting, with `hr`: not negative
* `S`: the game, with `hS`: probability laws, positive volumes, no negative time

The result is the equation with the note's metric of the tree. -/
theorem power_unseen (ζ : ℝ) {r : ℝ} (hr : 0 ≤ r) {S : SameActs A} (hS : S.tree.Ok) :
    goalMetric ζ _ (S.tree.itins r) S.unseen = S.tree.power ζ r := by
  rw [Tree.power_eq_goalPower ζ hr hS, goalMetric, goalPower, goalPower, goalCount, goalCount]
  exact congrArg (fun x => 1 / ζ * Real.logb 2 x) (Finset.sum_congr rfl fun c _ =>
    congrArg (fun x => (S.tree.itins r).vol c ^ (1 - ζ) * x ^ ζ) (best_unseen hr hS c))

end SameActs

/-- **If seeing where one is lets the person bring about some end state with a greater probability,
then seeing it gives strictly more power**, over several rounds and with the itineraries as goals.

* `X`: the metric

The axiom quantifies over the acts `A`, the game `S`, the rate `r` of discounting and the end state
`o` of each play. The result is a proposition. -/
def AxiomSeeingRounds (X : GoalMetric) : Prop := ∀ (A : Type) [Fintype A] [Nonempty A]
  (S : SameActs A) (r : ℝ) (E : Type) (o : S.tree.Play → E), 0 ≤ r → S.tree.Ok →
    (∃ e, endReach o S.unseen e < endReach o S.tree.menu e) →
      X _ (S.tree.itins r) S.unseen < X _ (S.tree.itins r) S.tree.menu

/-- **a coin, and then a guess**, which is right or wrong. Without seeing the coin the person has
the same two acts. -/
noncomputable def guessCoin : SameActs Bool :=
  .round Bool (fun _ _ => 1 / 2) (fun _ => 1) (fun _ => 0) fun c =>
    .round Bool (fun a e => if e = (a == c) then 1 else 0) (fun _ => 1) (fun _ => 0) fun _ => .stop

/-- **the note's metric fails it for every exponent**: one who sees the coin can be sure to guess
right, one who does not guesses right with probability 1/2, and both have the same power.

* `ζ`: the exponent

The result is the negation of the axiom. -/
theorem not_note_seeingRounds (ζ : ℝ) : ¬ AxiomSeeingRounds (goalMetric ζ) := fun H => by
  classical
  have k : guessCoin.tree.Ok := by
    refine ⟨fun _ => ⟨fun _ => by norm_num, by norm_num⟩, fun _ => one_pos, fun _ => le_rfl,
      fun c => ⟨fun a => ⟨fun e => ?_, ?_⟩, fun _ => one_pos, fun _ => le_rfl, fun _ => trivial⟩⟩
    · show (0 : ℝ) ≤ if e = (a == c) then 1 else 0
      split_ifs <;> norm_num
    · show ∑ e : Bool, (if e = (a == c) then (1 : ℝ) else 0) = 1
      simp
  let o : guessCoin.tree.Play → Bool := fun x => x.2.1
  have s : ∀ g : Bool → Bool, ∑ x : (Σ _ : Bool, Σ _ : Bool, Unit), (1 / 2 : ℝ)
      * ((if x.2.1 = (g x.1 == x.1) then 1 else 0) * 1)
        * @ite ℝ (x.2.1 = true) (Classical.propDecidable _) 1 0
        = 1 / 2 * (if g true = true then 1 else 0) + 1 / 2 * (if g false = false then 1 else 0) :=
    fun g => by
      simp only [Fintype.sum_sigma, Fintype.sum_bool, Fintype.sum_unique]
      cases g true <;> cases g false <;> norm_num
  have h := H Bool guessCoin 0 Bool o le_rfl k ⟨true, by
    have l1 : endReach o guessCoin.unseen true ≤ 1 / 2 := by
      refine Menu.best_le ?_
      rintro ⟨_, f, rfl⟩
      refine (s fun _ => f 1).le.trans ?_
      cases f 1 <;> norm_num
    have l2 : 1 ≤ endReach o guessCoin.tree.menu true := by
      refine le_trans (le_of_eq ?_) (guessCoin.tree.menu.le_best _
        ((true, fun c => (c, fun _ => ())) : guessCoin.tree.Plan))
      refine Eq.trans ?_ (s fun c => c).symm
      norm_num
    linarith⟩
  rw [SameActs.power_unseen ζ le_rfl k, Tree.goalMetric_itins ζ le_rfl k] at h
  exact lt_irrefl _ h

end Pool

end SafeAgents

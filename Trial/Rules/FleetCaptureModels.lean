import Trial.Rules.FleetCapture
import Trial.Rules.FleetDomination
import Trial.Rules.FleetModels

/-!
# Robots that somebody takes over, in a hierarchy of models

`Trial/Rules/FleetCapture.lean` needs a table that says how likely a harm is if somebody takes over
robots in the worst way, now or later, while all others keep to the plan. Here this table and the
prices come from the models of this project: several robots that act at the same time in a hierarchy
of models (`Trial/Rules/HierTeam.lean`), with an arrangement as the plan, and with several
candidates for the true model (`Trial/Rules/FleetModels.lean`). A robot that has been taken over can
do everything that is on its menu.

* **`Team.worstSeized`**: the table. One computes it backwards from the end of the play, like the
  chance of a harm, but with a maximum in each step: over those who may be taken over next, over all
  that the robots can do that have been taken over, and over the candidates.
* **`Team.seized_attained`: the table does not exaggerate.** There is somebody who takes over robots
  in this way, and a world that always follows one of the candidates, for which the table says
  exactly what happens, whatever the allowances are, if all others keep to the arrangement. So that
  there is a worst attacker is not an assumption.
* `Team.CoversAgainst`: prices that are at least each robot's share in raising this table.
  **`Team.exists_coversAgainst`**: there are such prices, as rational numbers, as near to the shares
  as one likes, also for several tables at once.
* **`Team.CoversAgainst.harm_le`**: with such prices each harm is at most as likely as the table
  says at the start, plus the allowances of the robots that have not been taken over, whoever is
  taken over, and when.
* **The first day is the worst one if it is known who will be taken over**
  (`Team.worstSeized_first_day`). If all sets are parts of one set `F`, the table says what `F` can
  do if it is taken over on the first day and all others keep to the arrangement. For example, if
  `F` are all robots, this is the greatest chance of the harm that the fleet can bring about at all,
  and then no account lowers it.
* **If this is not known, one can wait and choose, but this helps only by a factor**
  (`Team.worstSeized_le_sum`): the number is at most the sum over all largest sets of what each of
  them can do from the first day on. For at most one of `n` robots this is at most `n` times the
  greatest of these numbers. In the example `Wait` of `Trial/Rules/FleetCapture.lean`, with two
  robots, the factor is 2.
* **`Team.exists_worstCapture`**: the worst conduct of a set of robots that
  `Trial/Rules/FleetDomination.lean` assumes always exists, and its chance of the harm is the number
  in the table.
-/

namespace SafeAgents

open Finset

open Hierarchy Constrained
open OpenHier (worstNext Candidates MixNext)

namespace Team

variable {H A Rb Act B Γ Θ ι κ J Ω : Type} {St : ι → Type} [Fintype Rb] [DecidableEq Rb]

/-- **Who may have been taken over after the next step**, if `G` have been taken over so far: the
same robots, or a larger one of the sets that are possible.

* `Rb`, `[DecidableEq Rb]`: the robots; equality is decided (`Rb` implicit)
* `sets`: the sets of robots that may be taken over together
* `G`: the robots that have been taken over so far

The result is a set of sets of robots. -/
def grabs (sets : Finset (Finset Rb)) (G : Finset Rb) : Finset (Finset Rb) :=
  insert G (sets.filter (G ⊆ ·))

variable [Fintype κ] [Nonempty κ]

open Classical in
/-- **The table against somebody who takes over robots**: how likely the harm is if this is done in
the worst way, now or later, if all others keep to the arrangement, and if in each step the worst of
the candidates holds.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `κ`: the names of the candidates (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`: the team
* `C`: the candidates for the hierarchy of models
* `e`: what is counted when the play has ended, for example 1 if the harm has happened and else 0
* `d`: the arrangement: what each robot does if it has not been taken over
* `sets`: the sets of robots that may be taken over together
* the last two arguments: the situation, and the robots that have been taken over so far

The result is a number: when the play has ended, what is counted; before that the greatest mean over
what can be done next. -/
noncomputable def worstSeized (T : Team H A Rb Act B Γ Θ ι St)
    (C : κ → OpenHier H A (Rb → Act) ι St) (e : Sit ι St → ℝ) (d : Sit ι St → Rb → Act)
    (sets : Finset (Finset Rb)) :
    Sit ι St → Finset Rb → ℝ :=
  rankFix T.hier.base.rank (fun s v G => if T.hier.ended s then e s else
    (grabs sets G ×ˢ insert (d s) (T.hier.base.menuAt s)).sup'
      ((Finset.insert_nonempty _ _).product (Finset.insert_nonempty _ _)) fun x =>
        worstNext C (fun s' => if T.hier.base.rank s' < T.hier.base.rank s then v s' x.1 else 0) s
          (x.1.piecewise x.2 (d s))) fun _ _ => 0

variable {T : Team H A Rb Act B Γ Θ ι St} {C : κ → OpenHier H A (Rb → Act) ι St}
  {d : Sit ι St → Rb → Act} {sets : Finset (Finset Rb)}

/-- If some robots do one joint action of the menu and the others another one, this is on the menu,
too.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `hT`: the team; it is well formed (`T` implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `s`, `hs`: a situation where the robots choose (`s` implicit)
* `G`: the robots that do the first joint action
* `a`, `ha`, `b`, `hb`: the two joint actions; they are on the menu (`a`, `b` implicit)

The result is a proposition. -/
theorem piecewise_mem (hT : T.Ok) {s : Sit ι St} (hs : T.hier.Moves s)
    (G : Finset Rb) {a b : Rb → Act} (ha : a ∈ T.hier.base.menuAt s)
    (hb : b ∈ T.hier.base.menuAt s) : G.piecewise a b ∈ T.hier.base.menuAt s := by
  rw [hT.menu s hs, Fintype.mem_piFinset] at ha hb ⊢
  intro i
  by_cases hi : i ∈ G
  · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
    exact ha i
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
    exact hb i

open Classical in
/-- The table, step by step.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`, `C`, `d`, `sets`: the team, the candidates, the arrangement, and the sets of robots that may
  be taken over together, as in `worstSeized` (implicit)
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `e`: what is counted when the play has ended
* `s`, `G`: the situation, and the robots that have been taken over

The result is an equation. -/
theorem worstSeized_eq (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ) (s : Sit ι St)
    (G : Finset Rb) : T.worstSeized C e d sets s G = if T.hier.ended s then e s else
      (grabs sets G ×ˢ insert (d s) (T.hier.base.menuAt s)).sup'
        ((Finset.insert_nonempty _ _).product (Finset.insert_nonempty _ _)) fun x =>
          worstNext C (fun s' => T.worstSeized C e d sets s' x.1) s (x.1.piecewise x.2 (d s)) := by
  have h1 := congrFun (rankFix_eq (rank := T.hier.base.rank) (F := fun (s : Sit ι St)
    (v : Sit ι St → Finset Rb → ℝ) (G : Finset Rb) => if T.hier.ended s then e s else
    (grabs sets G ×ˢ insert (d s) (T.hier.base.menuAt s)).sup'
      ((Finset.insert_nonempty _ _).product (Finset.insert_nonempty _ _)) fun x =>
        worstNext C (fun s' => if T.hier.base.rank s' < T.hier.base.rank s then v s' x.1 else 0) s
          (x.1.piecewise x.2 (d s))) (fun s v v' h => ?_) (fun _ _ => 0) s) G
  · refine h1.trans ?_
    cases hs : T.hier.ended s with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine Finset.sup'_congr _ rfl fun x hx => Finset.sup'_congr _ rfl fun k _ =>
        Meas.expect_congr fun s' hs' => ?_
      refine ite_eq_left (hC.lower k hs (fun h2 => ?_) s' hs')
      have h3 := (Finset.mem_product.1 hx).2
      rcases Finset.mem_insert.1 h3 with h4 | h4
      · rw [h4, Finset.piecewise_same]
        exact hd s h2
      · exact piecewise_mem hT h2 _ h4 (hd s h2)
  · have h2 : ∀ x : Finset Rb, (fun s' => if T.hier.base.rank s' < T.hier.base.rank s then
        v s' x else 0) = fun s' => if T.hier.base.rank s' < T.hier.base.rank s then v' s' x
        else 0 := fun x => funext fun s' => by
      split_ifs with h'
      · rw [h s' h']
      · rfl
    funext G
    simp only [h2]

omit [Fintype Rb] in
/-- It may be that nobody else is taken over.

* `Rb`, `[DecidableEq Rb]`, `sets`: as in `grabs` (`Rb`, `sets` implicit)
* `G`: the robots that have been taken over so far

The result is a proposition. -/
theorem self_mem_grabs (G : Finset Rb) : G ∈ grabs sets G := Finset.mem_insert_self _ _

omit [Fintype Rb] in
/-- If more robots have been taken over, there are fewer ways to go on.

* `Rb`, `[DecidableEq Rb]`, `sets`: as in `grabs` (`Rb`, `sets` implicit)
* `G`, `G'`, `h`, `hG'`: two sets of robots, the first a part of the second, which is one of the
  possible sets (`G`, `G'` implicit)

The result says that one set is a part of another one. -/
theorem grabs_subset {G G' : Finset Rb} (h : G ⊆ G') (hG' : G' ∈ sets) :
    grabs sets G' ⊆ grabs sets G := fun K hK => by
  rcases Finset.mem_insert.1 hK with rfl | h1
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hG', h⟩)
  · have h2 := Finset.mem_filter.1 h1
    exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h2.1, h.trans h2.2⟩)

/-- When the play has ended, the table says what is counted.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`, `C`, `d`, `sets`: the team, the candidates, the arrangement, and the sets of robots that may
  be taken over together, as in `worstSeized` (implicit)
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `e`: what is counted
* `s`, `hs`: a situation in which the play has ended (`s` implicit)
* `G`: the robots that have been taken over

The result is an equation. -/
theorem worstSeized_ended (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ) {s : Sit ι St}
    (hs : T.hier.ended s = true) (G : Finset Rb) : T.worstSeized C e d sets s G = e s := by
  rw [worstSeized_eq hT hC hd, hs]
  rfl

/-- **The table is not higher if more robots have been taken over**: that this may happen is in the
number already.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`, `C`, `d`, `sets`: the team, the candidates, the arrangement, and the sets of robots that may
  be taken over together, as in `worstSeized` (implicit)
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `e`: what is counted when the play has ended
* `s`: the situation
* `G`, `G'`, `h`, `hG'`: as in `grabs_subset` (`G`, `G'` implicit)

The result is an inequality. -/
theorem worstSeized_more (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ) (s : Sit ι St)
    {G G' : Finset Rb} (h : G ⊆ G') (hG' : G' ∈ sets) :
    T.worstSeized C e d sets s G' ≤ T.worstSeized C e d sets s G := by
  classical
  rw [worstSeized_eq hT hC hd, worstSeized_eq hT hC hd]
  cases hs : T.hier.ended s with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact Finset.sup'_mono _ (Finset.product_subset_product_left (grabs_subset h hG')) _

/-- **Whatever is done next, the mean of the table does not rise**, as long as the robots that have
not been taken over keep to the arrangement.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`, `C`, `d`, `sets`: the team, the candidates, the arrangement, and the sets of robots that may
  be taken over together, as in `worstSeized` (implicit)
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `e`: what is counted when the play has ended
* `s`: the situation (implicit)
* `G`, `G'`, `hG`: the robots that have been taken over, before and after this step (`G`, `G'`
  implicit)
* `a`, `ha`: what the robots do that have been taken over; where robots choose, it is on the menu
  (`a` implicit)

The result is an inequality. -/
theorem worstSeized_act (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ) {s : Sit ι St}
    {G G' : Finset Rb} (hG : G' ∈ grabs sets G) {a : Rb → Act}
    (ha : T.hier.Moves s → a ∈ T.hier.base.menuAt s) :
    worstNext C (fun s' => T.worstSeized C e d sets s' G') s (G'.piecewise a (d s)) ≤
      T.worstSeized C e d sets s G := by
  classical
  cases hs : T.hier.ended s with
  | true =>
    have h1 : ∀ k, Meas.expect ((C k).nextLaw s (G'.piecewise a (d s)))
        (fun s' => T.worstSeized C e d sets s' G') = e s := fun k => by
      rw [OpenHier.nextLaw_ended ((hC.ended k s).trans hs), Meas.expect_pure,
        worstSeized_ended hT hC hd e hs]
    unfold OpenHier.worstNext
    simp only [h1, Finset.sup'_const, worstSeized_ended hT hC hd e hs, le_refl]
  | false =>
    rw [worstSeized_eq hT hC hd e s G, hs]
    simp only [Bool.false_eq_true, ite_false]
    by_cases h2 : T.hier.Moves s
    · exact Finset.le_sup' (fun x : Finset Rb × (Rb → Act) =>
        worstNext C (fun s' => T.worstSeized C e d sets s' x.1) s (x.1.piecewise x.2 (d s)))
        (Finset.mem_product.2 ⟨hG, Finset.mem_insert_of_mem (ha h2)⟩ :
          (G', a) ∈ grabs sets G ×ˢ insert (d s) (T.hier.base.menuAt s))
    · have h3 : ∀ a', worstNext C (fun s' => T.worstSeized C e d sets s' G') s a' =
          worstNext C (fun s' => T.worstSeized C e d sets s' G') s (d s) := fun a' => by
        unfold OpenHier.worstNext
        refine Finset.sup'_congr _ rfl fun k _ => ?_
        rcases OpenHier.hand_or_moves hs with ⟨μ, hμ⟩ | hm
        · cases h4 : (C k).base.hand s with
          | some μ' => rw [OpenHier.nextLaw_hand h4, OpenHier.nextLaw_hand h4]
          | none =>
            rw [((hC.frame k).hand_none s).2 h4] at hμ
            exact absurd hμ (by simp)
        · exact absurd hm h2
      rw [h3, ← h3 (G'.piecewise (d s) (d s))]
      exact Finset.le_sup' (fun x : Finset Rb × (Rb → Act) =>
        worstNext C (fun s' => T.worstSeized C e d sets s' x.1) s (x.1.piecewise x.2 (d s)))
        (Finset.mem_product.2 ⟨hG, Finset.mem_insert_self _ _⟩ :
          (G', d s) ∈ grabs sets G ×ˢ insert (d s) (T.hier.base.menuAt s))

/-- No number in the table is negative.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`, `C`, `d`, `sets`: the team, the candidates, the arrangement, and the sets of robots that may
  be taken over together, as in `worstSeized` (implicit)
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `e`, `he`: what is counted when the play has ended; it is not negative (`e` implicit)
* `s`, `G`: the situation, and the robots that have been taken over

The result is an inequality. -/
theorem worstSeized_nonneg (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) {e : Sit ι St → ℝ} (he : ∀ s, 0 ≤ e s)
    (s : Sit ι St) (G : Finset Rb) : 0 ≤ T.worstSeized C e d sets s G := by
  induction hk : T.hier.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hs : T.hier.ended s with
    | true => rw [worstSeized_ended hT hC hd e hs]; exact he s
    | false =>
      obtain ⟨k₀⟩ := ‹Nonempty κ›
      have h1 := worstSeized_act hT hC hd e (self_mem_grabs (sets := sets) G) (hd s)
      rw [Finset.piecewise_same] at h1
      exact (Meas.expect_nonneg (hC.isProb k₀ (hd s)).1 fun s' hs' =>
        ih _ (hk ▸ hC.lower k₀ hs (hd s) s' hs') s' rfl).trans
          ((OpenHier.le_worstNext _ s _ k₀).trans h1)

variable (T C d) in
/-- **How far a joint action can raise the table**, on average, for the worst of the candidates, if
nobody else is taken over in this step.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`, `C`, `d`: the team, the candidates and the arrangement
* `e`: what is counted when the play has ended
* `sets`: the sets of robots that may be taken over together
* `G`: the robots that have been taken over
* `s`, `a`: the situation and the joint action

The result is a number. -/
noncomputable def seizedRise (e : Sit ι St → ℝ) (sets : Finset (Finset Rb)) (G : Finset Rb)
    (s : Sit ι St) (a : Rb → Act) : ℝ :=
  worstNext C (fun s' => T.worstSeized C e d sets s' G) s a - T.worstSeized C e d sets s G

variable (T C d) in
/-- **Prices that cover what each robot can do to help somebody who takes over others.** The price
of each action is at least the most that the robot can raise the table with it, in place of its part
of the arrangement, whatever the others do and whoever of them has been taken over.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `J`: the limits (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`, `C`, `d`: the team, the candidates and the arrangement
* `sets`: for each limit the sets of robots that may be taken over together
* `e`: what is counted for each limit
* `P`: the plan and the prices

The result is a statement with five parts. -/
structure CoversAgainst (sets : J → Finset (Finset Rb)) (e : J → Sit ι St → ℝ)
    (P : Prices (Sit ι St) Rb Act J) : Prop where
  /-- the plan is the arrangement -/
  plan : P.plan = d
  /-- the plan is free -/
  free : ∀ j s i, P.price j s i (d s i) = 0
  /-- no price is negative -/
  nonneg : ∀ j s i x, 0 ≤ P.price j s i x
  /-- the checkers know only what is on the menus -/
  known : ∀ s i x, T.hier.Moves s → P.known s i x = true → x ∈ T.menu s i
  /-- each price is at least the share of the robot, for all robots that may have been taken over -/
  share : ∀ j, ∀ G ∈ sets j, ∀ s i x, i ∉ G → T.hier.Moves s → P.known s i x = true →
    T.share d (T.seizedRise C d (e j) (sets j) G) s i x ≤ P.price j s i x

variable {P : Prices (Sit ι St) Rb Act J} {e : J → Sit ι St → ℝ}

/-- **One turn.** Whatever the robots do that have been taken over, the others raise the table by at
most the sum of their prices.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `J`: the limits (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`, `C`, `d`, `sets`, `e`, `P`, `hP`: as in `CoversAgainst`; the prices cover what each robot can
  do (all but `hP` implicit)
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `j`: the limit (implicit)
* `G`, `hG`: the robots that have been taken over; they are one of the sets (`G` implicit)
* `s`, `a`: the situation and the joint action (implicit)
* `hc`: the robots that have been taken over do what is on their menus
* `ha`: each of the others does something that its checker knows, or its part of the plan

The result is an inequality. -/
theorem CoversAgainst.step {sets : J → Finset (Finset Rb)} (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hP : T.CoversAgainst C d sets e P)
    {j : J} {G : Finset Rb} (hG : G ∈ sets j) {s : Sit ι St} {a : Rb → Act}
    (hc : T.hier.Moves s → ∀ i ∈ G, a i ∈ T.menu s i)
    (ha : ∀ i, i ∉ G → P.known s i (a i) = true ∨ a i = P.plan s i) :
    worstNext C (fun s' => T.worstSeized C (e j) d (sets j) s' G) s a ≤
      T.worstSeized C (e j) d (sets j) s G + ∑ i ∈ Gᶜ, (P.price j s i (a i) : ℝ) := by
  have hnn : 0 ≤ ∑ i ∈ Gᶜ, (P.price j s i (a i) : ℝ) :=
    Finset.sum_nonneg fun i _ => by exact_mod_cast hP.nonneg j s i (a i)
  by_cases hs : T.hier.Moves s
  · have hd' := hd s hs
    have h1 : ∀ i, a i ∈ T.menu s i := fun i => by
      by_cases hi : i ∈ G
      · exact hc hs i hi
      · rcases ha i hi with h | h
        · exact hP.known s i _ hs h
        · rw [h, hP.plan]
          rw [hT.menu s hs, Fintype.mem_piFinset] at hd'
          exact hd' i
    have h2 : a ∈ T.hier.base.menuAt s := by
      rw [hT.menu s hs, Fintype.mem_piFinset]
      exact h1
    have h3 := piecewise_mem hT hs G h2 hd'
    have h4 := worstSeized_act hT hC hd (e j) (self_mem_grabs (sets := sets j) G) fun _ => h2
    rw [hT.menu s hs] at h2 h3
    have h5 := rise_le_arranged (T.seizedRise C d (e j) (sets j) G s) h2 h3
    have h6 : ∑ i, chargeArranged (T.menu s) (T.seizedRise C d (e j) (sets j) G s)
        (G.piecewise a (d s)) i (a i) ≤ ∑ i ∈ Gᶜ, (P.price j s i (a i) : ℝ) := by
      rw [← Finset.sum_add_sum_compl G]
      have h7 : ∑ i ∈ G, chargeArranged (T.menu s) (T.seizedRise C d (e j) (sets j) G s)
          (G.piecewise a (d s)) i (a i) = 0 := Finset.sum_eq_zero fun i hi => by
        have h8 := chargeArranged_self (T.seizedRise C d (e j) (sets j) G s)
          (fun i => hT.menu_nonempty hs i) (G.piecewise a (d s)) i
        rwa [Finset.piecewise_eq_of_mem _ _ _ hi] at h8
      rw [h7, zero_add]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ∉ G := by simpa using hi
      have h9 : chargeArranged (T.menu s) (T.seizedRise C d (e j) (sets j) G s)
          (G.piecewise a (d s)) i (a i) =
            T.share d (T.seizedRise C d (e j) (sets j) G) s i (a i) := by
        show _ = chargeArranged (T.menu s) (T.seizedRise C d (e j) (sets j) G s) (d s) i (a i)
        unfold chargeArranged
        rw [Finset.piecewise_eq_of_notMem _ _ _ hi']
      rw [h9]
      rcases ha i hi' with h | h
      · exact hP.share j G hG s i _ hi' hs h
      · rw [h, hP.plan, share_own hT hs, hP.free]
        simp
    unfold seizedRise at h5
    unfold seizedRise at h6
    linarith
  · have h4 := worstSeized_act hT hC hd (e j) (s := s) (a := a)
      (self_mem_grabs (sets := sets j) G) fun h => absurd h hs
    have h5 : worstNext C (fun s' => T.worstSeized C (e j) d (sets j) s' G) s a =
        worstNext C (fun s' => T.worstSeized C (e j) d (sets j) s' G) s (G.piecewise a (d s)) := by
      unfold OpenHier.worstNext
      refine Finset.sup'_congr _ rfl fun k _ => ?_
      cases hs' : T.hier.ended s with
      | true => rw [OpenHier.nextLaw_ended ((hC.ended k s).trans hs'),
          OpenHier.nextLaw_ended ((hC.ended k s).trans hs')]
      | false =>
        rcases OpenHier.hand_or_moves hs' with ⟨μ, hμ⟩ | hm
        · cases h4 : (C k).base.hand s with
          | some μ' => rw [OpenHier.nextLaw_hand h4, OpenHier.nextLaw_hand h4]
          | none =>
            rw [((hC.frame k).hand_none s).2 h4] at hμ
            exact absurd hμ (by simp)
        · exact absurd hm hs
    rw [h5]
    linarith

variable [Fintype J] {gone : Ω → Finset Rb}
  {propose : Ω → (Rb → J → ℚ) → Sit ι St → Meas ℝ (Ω × (Rb → Act))}
  {world : Ω → Sit ι St → (Rb → Act) → Meas ℝ (Ω × Sit ι St)}

open Classical in
/-- **The promise if robots are taken over.** Each robot that has not been taken over acts through
its checker and pays the prices. Robots are taken over one after the other, at any moment, for any
reason. Then each harm is on average at most what the table says at the start, plus the allowances
of the robots that had not been taken over at the start. The world may follow any mixture of the
candidates, another one at each moment and for all that is hidden.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `J`: the limits (implicit)
* `Ω`: what is remembered by the robots and by whoever takes them over, and what is hidden in the
  world (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `[Fintype J]`: finitely many limits
* `T`, `C`, `d`, `sets`, `e`, `P`, `hP`: as in `CoversAgainst.step` (all but `hP` implicit)
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `he`: what is counted is not negative
* `gone`, `propose`, `world`: who has been taken over, what the robots want to do, and what follows
  (implicit)
* `hp`: the chances of what the robots want are probabilities
* `hcan`: the robots that have been taken over do what is on their menus
* `hw`: for each past the chances of what follows are probabilities, and the law of the next
  situation is a mixture of the candidates
* `m`, `hm`: the allowance of each robot for each limit; none is negative (`m` implicit)
* `j`: the limit (implicit)
* `hmind`, `hworld`: robots can only be added to those that have been taken over, and all of these
  together are one of the sets
* `ω`, `hω`: what is remembered at the start; who has been taken over by then is one of the sets
  (`ω` implicit)
* `s`, `n`: the situation at the start, and the number of turns

The result is an inequality. -/
theorem CoversAgainst.harm_le {sets : J → Finset (Finset Rb)} (hT : T.Ok)
    (hC : T.hier.Candidates C) (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hP : T.CoversAgainst C d sets e P) (he : ∀ j s, 0 ≤ e j s)
    (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hcan : ∀ ω m s, T.hier.Moves s → ∀ y ∈ (propose ω m s).support, ∀ i ∈ gone y.1,
      y.2 i ∈ T.menu s i)
    (hw : ∀ ω s a, P.AllowedBut (fun s i x => !decide (T.hier.Moves s) || decide (x ∈ T.menu s i))
      s (gone ω) a → Meas.IsProb (world ω s a) ∧
        OpenHier.MixNext C s a (Meas.map Prod.snd (world ω s a)))
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) {j : J}
    (hmind : ∀ ω m s, ∀ y ∈ (propose ω m s).support, gone ω ⊆ gone y.1 ∧ gone y.1 ∈ sets j)
    (hworld : ∀ ω s a, ∀ z ∈ (world ω s a).support, gone ω ⊆ gone z.1 ∧ gone z.1 ∈ sets j)
    {ω : Ω} (hω : gone ω ∈ sets j) (s : Sit ι St) (n : ℕ) :
    Meas.expect ((P.seized gone propose world).play n (ω, m) s)
      (fun z => if T.hier.ended z.2 then e j z.2 else 0) ≤
        T.worstSeized C (e j) d (sets j) s (gone ω) + ∑ i ∈ (gone ω)ᶜ, (m i j : ℝ) := by
  refine Prices.seized_le (j := j) (u := fun s => if T.hier.ended s then e j s else 0)
    (v := fun G s => T.worstSeized C (e j) d (sets j) s G)
    (fun j s i => (by rw [hP.plan, hP.free])) hp
    (can := fun s i x => !decide (T.hier.Moves s) || decide (x ∈ T.menu s i))
    (fun ω m s y hy i hi => ?_) hmind (fun ω s a ha => (hw ω s a ha).1) hworld
    (fun G _ s => ?_) (fun G _ G' hG' h s => worstSeized_more hT hC hd (e j) s h hG')
    (fun ω s a hG ha => ?_) hm hω s n
  · by_cases hs : T.hier.Moves s
    · simpa [hs] using hcan ω m s hs y hy i hi
    · simp [hs]
  · cases hs : T.hier.ended s with
    | true => simpa using (worstSeized_ended hT hC hd (e j) hs G).ge
    | false => simpa using worstSeized_nonneg hT hC hd (he j) s G
  · have h1 := (hw ω s a ha).2.le_worstNext
      (fun s' => T.worstSeized C (e j) d (sets j) s' (gone ω))
    rw [Meas.expect_map] at h1
    refine h1.trans (hP.step hT hC hd hG (fun hs i hi => ?_) fun i hi => ?_)
    · have h2 := ha i
      simpa [hi, hs] using h2
    · have h2 := ha i
      simpa [hi] using h2

omit [Fintype J] in
open Classical in
/-- **There are such prices**, as rational numbers, and as near to the shares as one likes. They can
be right for several tables at once, for example for each set `F` of at most two robots the table in
which just these may be taken over.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `J`: the limits (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`, `C`, `d`, `e`: the team, the candidates, the arrangement, and what is counted for each limit
  (implicit)
* `K`: the names of the tables (implicit)
* `hT`: the team is well formed
* `fam`: the tables in question
* `sets`: for each of them and each limit the sets of robots that may be taken over together
* `η`, `hη`: how much higher the prices may be; it is positive (`η` implicit)

The result says that there are prices that cover what each robot can do, for all these tables, that
the checkers know exactly what is on the menus, and that each price is 0 or at most `η` above the
share for one of the tables. -/
theorem exists_coversAgainst {K : Type} (hT : T.Ok) (fam : Finset K)
    (sets : K → J → Finset (Finset Rb)) {η : ℝ} (hη : 0 < η) :
    ∃ P : Prices (Sit ι St) Rb Act J, (∀ x ∈ fam, T.CoversAgainst C d (sets x) e P) ∧
      (∀ s i x, P.known s i x = true ↔ x ∈ T.menu s i) ∧
      ∀ j s i x, P.price j s i x = 0 ∨ ∃ y ∈ fam, ∃ G ∈ sets y j, i ∉ G ∧
        (P.price j s i x : ℝ) ≤
          T.share d (T.seizedRise C d (e j) (sets y j) G) s i x + η := by
  have h1 : ∀ j s i x, ∃ q : ℚ, 0 ≤ q ∧
      (∀ y ∈ fam, ∀ G ∈ sets y j, i ∉ G →
        T.share d (T.seizedRise C d (e j) (sets y j) G) s i x ≤ q) ∧
      (q = 0 ∨ ∃ y ∈ fam, ∃ G ∈ sets y j, i ∉ G ∧
        (q : ℝ) ≤ T.share d (T.seizedRise C d (e j) (sets y j) G) s i x + η) := fun j s i x => by
    rcases (fam.sigma fun y => (sets y j).filter (i ∉ ·)).eq_empty_or_nonempty with h | h
    · refine ⟨0, le_rfl, fun y hy G hG hi => ?_, Or.inl rfl⟩
      have h2 : (⟨y, G⟩ : (_ : K) × Finset Rb) ∈ fam.sigma fun y => (sets y j).filter (i ∉ ·) :=
        Finset.mem_sigma.2 ⟨hy, Finset.mem_filter.2 ⟨hG, hi⟩⟩
      rw [h] at h2
      exact absurd h2 (by simp)
    · obtain ⟨⟨y, G⟩, hG, hG'⟩ := Finset.exists_max_image _
        (fun z : (_ : K) × Finset Rb =>
          T.share d (T.seizedRise C d (e j) (sets z.1 j) z.2) s i x) h
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (lt_add_of_pos_right
        (T.share d (T.seizedRise C d (e j) (sets y j) G) s i x) hη)
      have h2 := Finset.mem_sigma.1 hG
      have h3 := Finset.mem_filter.1 h2.2
      refine ⟨q, ?_, fun y' hy' G' h4 h5 => ?_, Or.inr ⟨y, h2.1, G, h3.1, h3.2, hq'.le⟩⟩
      · exact_mod_cast (share_nonneg s i x).trans hq.le
      · exact (hG' ⟨y', G'⟩ (Finset.mem_sigma.2 ⟨hy', Finset.mem_filter.2 ⟨h4, h5⟩⟩)).trans hq.le
  choose q hq hq' hq'' using h1
  refine ⟨⟨d, fun s i x => decide (x ∈ T.menu s i), fun j s i x => if x = d s i then 0 else
    q j s i x⟩, fun y hy => ⟨rfl, fun j s i => ite_eq_left rfl, fun j s i x => ?_,
    fun s i x _ h => by simpa using h, fun j G hG s i x hi hs _ => ?_⟩, fun s i x => by simp,
    fun j s i x => ?_⟩
  · show 0 ≤ if x = d s i then 0 else q j s i x
    split_ifs
    · exact le_rfl
    · exact hq j s i x
  · show _ ≤ (((if x = d s i then 0 else q j s i x : ℚ)) : ℝ)
    split_ifs with h
    · rw [h, share_own hT hs]
      simp
    · exact hq' j s i x y hy G hG hi
  · show (if x = d s i then 0 else q j s i x) = 0 ∨ ∃ y ∈ fam, ∃ G ∈ sets y j, i ∉ G ∧
      (((if x = d s i then 0 else q j s i x : ℚ)) : ℝ) ≤ _
    split_ifs with h
    · exact Or.inl rfl
    · exact hq'' j s i x

/-- In each step there is a worst way to go on.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`, `C`, `d`, `sets`: the team, the candidates, the arrangement, and the sets of robots that may
  be taken over together, as in `worstSeized` (implicit)
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `e`: what is counted when the play has ended
* `s`, `G`: the situation, and the robots that have been taken over

The result says that there are robots to be taken over, something that they do, and a candidate, for
which the mean of the table stays the same. -/
theorem exists_worst_grab (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ) (s : Sit ι St)
    (G : Finset Rb) : ∃ (G' : Finset Rb) (a : Rb → Act) (k : κ), G' ∈ grabs sets G ∧
      (T.hier.Moves s → a ∈ T.hier.base.menuAt s) ∧
      Meas.expect ((C k).nextLaw s (G'.piecewise a (d s)))
        (fun s' => T.worstSeized C e d sets s' G') = T.worstSeized C e d sets s G := by
  classical
  cases hs : T.hier.ended s with
  | true =>
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    refine ⟨G, d s, k₀, self_mem_grabs G, hd s, ?_⟩
    rw [OpenHier.nextLaw_ended ((hC.ended k₀ s).trans hs), Meas.expect_pure]
  | false =>
    have h1 := worstSeized_eq (sets := sets) hT hC hd e s G
    rw [hs] at h1
    simp only [Bool.false_eq_true, ite_false] at h1
    obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup'
      ((Finset.insert_nonempty G _).product (Finset.insert_nonempty (d s) _)) fun x =>
        worstNext C (fun s' => T.worstSeized C e d sets s' x.1) s (x.1.piecewise x.2 (d s))
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := κ)) fun k =>
      Meas.expect ((C k).nextLaw s (x.1.piecewise x.2 (d s)))
        fun s' => T.worstSeized C e d sets s' x.1
    have h2 := Finset.mem_product.1 hx
    refine ⟨x.1, x.2, k, h2.1, fun h3 => ?_, ?_⟩
    · rcases Finset.mem_insert.1 h2.2 with h4 | h4
      · rw [h4]
        exact hd s h3
      · exact h4
    · exact (h1.trans (hx'.trans hk)).symm

omit [Fintype Rb] in
/-- What is meant by going on.

* `Rb`, `[DecidableEq Rb]`, `sets`: as in `grabs` (`Rb`, `sets` implicit)
* `G`, `G'`, `h`: who has been taken over before and after a step (`G`, `G'` implicit)

The result says that nobody is given back, and that the robots together are one of the sets if this
was so before. -/
theorem grabs_spec {G G' : Finset Rb} (h : G' ∈ grabs sets G) :
    G ⊆ G' ∧ (G ∈ sets → G' ∈ sets) := by
  rcases Finset.mem_insert.1 h with rfl | h1
  · exact ⟨Finset.Subset.refl _, id⟩
  · have h2 := Finset.mem_filter.1 h1
    exact ⟨h2.2, fun _ => h2.1⟩

/-- **If all sets are parts of one set, the first day is the worst one.** The table then says what
this set can do if it is taken over on the first day and all others keep to the arrangement. So for
somebody who takes over the robots `F` at any later moment the same bound holds as if this had been
done at once.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`, `C`, `d`, `sets`: the team, the candidates, the arrangement, and the sets of robots that may
  be taken over together, as in `worstSeized` (implicit)
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `e`: what is counted when the play has ended
* `F`, `hF`, `hs`: the largest set: it is one of the sets, and all others are parts of it (`F`
  implicit)
* `s`: the situation
* `G`, `hG`: who has been taken over so far, a part of `F` (`G` implicit)

The result is an equation. -/
theorem worstSeized_first_day (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ) {F : Finset Rb}
    (hF : F ∈ sets) (hs : ∀ G ∈ sets, G ⊆ F) (s : Sit ι St) {G : Finset Rb} (hG : G ⊆ F) :
    T.worstSeized C e d sets s G = T.worstSeized C e d {F} s F := by
  induction hk : T.hier.base.rank s using Nat.strong_induction_on generalizing s G with
  | _ k ih =>
    cases h1 : T.hier.ended s with
    | true => rw [worstSeized_ended hT hC hd e h1, worstSeized_ended hT hC hd e h1]
    | false =>
      refine le_antisymm ?_ ?_
      · obtain ⟨G', a, k', h2, h3, h4⟩ := exists_worst_grab (sets := sets) hT hC hd e s G
        have h5 : G' ⊆ F := by
          rcases Finset.mem_insert.1 h2 with rfl | h6
          · exact hG
          · exact hs _ (Finset.mem_filter.1 h6).1
        have h6 : T.hier.Moves s → G'.piecewise a (d s) ∈ T.hier.base.menuAt s := fun h =>
          piecewise_mem hT h G' (h3 h) (hd s h)
        have h7 : F.piecewise (G'.piecewise a (d s)) (d s) = G'.piecewise a (d s) :=
          funext fun i => by
            by_cases hi : i ∈ F
            · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
            · rw [Finset.piecewise_eq_of_notMem _ _ _ hi,
                Finset.piecewise_eq_of_notMem _ _ _ fun h => hi (h5 h)]
        have h8 := worstSeized_act hT hC hd e (self_mem_grabs (sets := {F}) F) h6
        rw [h7] at h8
        rw [← h4]
        refine le_trans (le_of_eq ?_) ((OpenHier.le_worstNext _ s _ k').trans h8)
        exact Meas.expect_congr fun s' hs' =>
          ih _ (hk ▸ hC.lower k' h1 h6 s' hs') s' h5 rfl
      · obtain ⟨G', a, k', h2, h3, h4⟩ := exists_worst_grab (sets := {F}) hT hC hd e s F
        have h5 : G' = F := by
          rcases Finset.mem_insert.1 h2 with h6 | h6
          · exact h6
          · exact Finset.mem_singleton.1 (Finset.mem_filter.1 h6).1
        subst h5
        have h6 : T.hier.Moves s → G'.piecewise a (d s) ∈ T.hier.base.menuAt s := fun h =>
          piecewise_mem hT h G' (h3 h) (hd s h)
        have h8 := worstSeized_act hT hC hd e
          (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hF, hG⟩) : G' ∈ grabs sets G) h3
        rw [← h4]
        refine le_trans (le_of_eq ?_) ((OpenHier.le_worstNext _ s _ k').trans h8)
        exact Meas.expect_congr fun s' hs' =>
          (ih _ (hk ▸ hC.lower k' h1 h6 s' hs') s' (Finset.Subset.refl G') rfl).symm

/-- **The table does not exaggerate.** There is somebody who takes over robots, and a world that
always follows one of the candidates, such that the table stays the same on average for ever. All
others keep to the arrangement. So at the end of the play the harm is exactly as likely as the table
says at the start.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `J`: the limits (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `[Fintype J]`: finitely many limits
* `T`, `C`, `d`, `sets`, `e`, `P`, `hP`: as in `CoversAgainst.step` (all but `hP` implicit)
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `j`: the limit

The result says that there are choices for each situation and each set: who is taken over next, what
these robots do, and which candidate the world follows; they are possible; and after any number of
turns the mean of the table is what it was at the start. -/
theorem seized_attained {sets : J → Finset (Finset Rb)} (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hP : T.CoversAgainst C d sets e P)
    (j : J) : ∃ (G' : Sit ι St → Finset Rb → Finset Rb) (a : Sit ι St → Finset Rb → Rb → Act)
      (k : Sit ι St → Finset Rb → κ),
      (∀ s G, G ⊆ G' s G ∧ (G ∈ sets j → G' s G ∈ sets j) ∧
        (T.hier.Moves s → a s G ∈ T.hier.base.menuAt s)) ∧
      ∀ (n : ℕ) (m : Rb → J → ℚ) (s : Sit ι St) (x : Finset Rb × κ),
        Meas.expect ((P.seized Prod.fst
          (fun x _ s => Meas.pure ((G' s x.1, k s x.1), (G' s x.1).piecewise (a s x.1) (d s)))
          (fun x s b => Meas.map (fun s' => (x, s')) ((C x.2).nextLaw s b))).play n (x, m) s)
            (fun z => T.worstSeized C (e j) d (sets j) z.2 z.1.1.1) =
          T.worstSeized C (e j) d (sets j) s x.1 := by
  choose G' a k h1 h2 h3 using fun s G =>
    exists_worst_grab (sets := sets j) hT hC hd (e j) s G
  refine ⟨G', a, k, fun s G => ⟨(grabs_spec (h1 s G)).1, (grabs_spec (h1 s G)).2, h2 s G⟩,
    fun n => ?_⟩
  induction n with
  | zero => exact fun m s x => by simp [Fleet.play]
  | succ n ih =>
    intro m s x
    have h4 : (P.checkBut s (G' s x.1) m ((G' s x.1).piecewise (a s x.1) (d s))).1 =
        (G' s x.1).piecewise (a s x.1) (d s) := funext fun i => by
      by_cases hi : i ∈ G' s x.1
      · simp only [Prices.checkBut, hi, ite_true]
      · simp only [Prices.checkBut, hi, ite_false, Prices.check,
          Finset.piecewise_eq_of_notMem _ _ _ hi, hP.plan]
        split_ifs <;> rfl
    rw [Fleet.play_succ]
    show Meas.expect (Meas.map _ (Meas.pure _)) _ = _
    rw [Meas.expect_map, Meas.expect_pure]
    show Meas.expect (Meas.map _ (Meas.map _ _)) _ = _
    rw [Meas.expect_map, Meas.expect_map]
    refine (Meas.expect_congr fun s' _ => ih _ s' (G' s x.1, k s x.1)).trans ?_
    show Meas.expect ((C (k s x.1)).nextLaw s
      (P.checkBut s (G' s x.1) m ((G' s x.1).piecewise (a s x.1) (d s))).1) _ = _
    rw [h4]
    exact h3 s x.1

/-- **Who waits can choose, but this helps only by a factor.** The table is at most the sum of what
each of the largest sets can do if it is taken over on the first day. *Reason:* in the end one of
these sets contains all robots that have been taken over. This set could have done the same from the
start.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: the types of the team and the names of the
  candidates, as in `worstSeized` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`, `C`, `d`, `sets`: the team, the candidates, the arrangement, and the sets of robots that may
  be taken over together, as in `worstSeized` (implicit)
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `e`, `he`: what is counted when the play has ended; it is not negative (`e` implicit)
* `all`, `hall`: the largest sets; each of the sets is a part of one of them (`all` implicit)
* `s`: the situation
* `G`, `hG`: who has been taken over so far: one of the sets (`G` implicit)

The result is an inequality. -/
theorem worstSeized_le_sum (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) {e : Sit ι St → ℝ} (he : ∀ s, 0 ≤ e s)
    {all : Finset (Finset Rb)} (hall : ∀ G ∈ sets, ∃ F ∈ all, G ⊆ F) (s : Sit ι St)
    {G : Finset Rb} (hG : G ∈ sets) : T.worstSeized C e d sets s G ≤
      ∑ F ∈ all.filter (G ⊆ ·), T.worstSeized C e d {F} s F := by
  have hnn : ∀ s F, 0 ≤ T.worstSeized C e d {F} s F := fun s F =>
    worstSeized_nonneg hT hC hd he s F
  induction hk : T.hier.base.rank s using Nat.strong_induction_on generalizing s G with
  | _ k ih =>
    cases h1 : T.hier.ended s with
    | true =>
      obtain ⟨F, hF, hF'⟩ := hall G hG
      rw [worstSeized_ended hT hC hd e h1, ← worstSeized_ended (sets := {F}) hT hC hd e h1 F]
      exact Finset.single_le_sum (f := fun F => T.worstSeized C e d {F} s F)
        (fun F _ => hnn s F) (Finset.mem_filter.2 ⟨hF, hF'⟩)
    | false =>
      obtain ⟨G', a, k', h2, h3, h4⟩ := exists_worst_grab (sets := sets) hT hC hd e s G
      have h5 := grabs_spec h2
      have h6 : T.hier.Moves s → G'.piecewise a (d s) ∈ T.hier.base.menuAt s := fun h =>
        piecewise_mem hT h G' (h3 h) (hd s h)
      have h7 : ∀ F ∈ all.filter (G' ⊆ ·), Meas.expect ((C k').nextLaw s (G'.piecewise a (d s)))
          (fun s' => T.worstSeized C e d {F} s' F) ≤ T.worstSeized C e d {F} s F := fun F hF => by
        have h8 : F.piecewise (G'.piecewise a (d s)) (d s) = G'.piecewise a (d s) :=
          funext fun i => by
            by_cases hi : i ∈ F
            · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
            · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, Finset.piecewise_eq_of_notMem _ _ _
                fun h => hi ((Finset.mem_filter.1 hF).2 h)]
        have h9 := worstSeized_act hT hC hd e (self_mem_grabs (sets := {F}) F) h6
        rw [h8] at h9
        exact (OpenHier.le_worstNext _ s _ k').trans h9
      rw [← h4]
      refine (Meas.expect_mono (hC.isProb k' h6).1 fun s' hs' =>
        ih _ (hk ▸ hC.lower k' h1 h6 s' hs') s' (h5.2 hG) rfl).trans ?_
      rw [Fleet.expect_sum]
      refine (Finset.sum_le_sum h7).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun F hF => ?_) fun F _ _ => hnn s F
      have h8 := Finset.mem_filter.1 hF
      exact Finset.mem_filter.2 ⟨h8.1, h5.1.trans h8.2⟩

/-!
### An assumption of another file that always holds

`Trial/Rules/FleetDomination.lean` bounds the harm of a fleet that draws its actions by lottery with
the help of a worst conduct of the robots that might be taken over. It assumes that there is one.
Here this is proved.
-/

open FleetDomination in
/-- **There is always a worst conduct for the robots that have been taken over.**
`Trial/Rules/FleetDomination.lean` assumes this. Here the candidates are only one: the hierarchy of
the team.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq Act]`: finitely many robots; equality of robots
  and of actions is decided
* `T`, `hT`, `hS`: the team; it is well formed, and its chances are probabilities (`T` implicit)
* `d`, `hd`: the arrangement; it is on the menu (`d` implicit)
* `o`: the robot whose harmful outcome is meant
* `F`: the robots that are taken over on the first day

The result says that there is such a conduct, and that its chance of the harm is the number in the
table. -/
theorem exists_worstCapture [DecidableEq Act] {T : Team H A Rb Act B Γ Θ ι St} (hT : T.Ok)
    (hS : T.hier.Sound) {d : Sit ι St → Rb → Act}
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (o : Rb) (F : Finset Rb) :
    ∃ w, WorstCapture T o F w d ∧ ∀ s, captureValue T o F w d s =
      T.worstSeized (fun _ : Unit => T.hier) (T.robot o).harmEnd d {F} s F := by
  classical
  have hC : T.hier.Candidates fun _ : Unit => T.hier :=
    ⟨fun _ => hT.hier, fun _ => hS, fun _ => by constructor <;> intros <;> rfl, fun _ => rfl⟩
  have h0 : ∀ s, ∃ a : Rb → Act, (T.hier.Moves s → a ∈ T.hier.base.menuAt s) ∧
      Meas.expect (T.hier.nextLaw s (F.piecewise a (d s)))
        (fun s' => T.worstSeized (fun _ : Unit => T.hier) (T.robot o).harmEnd d {F} s' F) =
      T.worstSeized (fun _ : Unit => T.hier) (T.robot o).harmEnd d {F} s F := fun s => by
    obtain ⟨G', a, k, h1, h2, h3⟩ :=
      exists_worst_grab (sets := {F}) hT hC hd (T.robot o).harmEnd s F
    have h4 : G' = F := by
      rcases Finset.mem_insert.1 h1 with h5 | h5
      · exact h5
      · exact Finset.mem_singleton.1 (Finset.mem_filter.1 h5).1
    subst h4
    exact ⟨a, h2, h3⟩
  choose a ha ha' using h0
  set W := T.worstSeized (fun _ : Unit => T.hier) (T.robot o).harmEnd d {F} with hW
  have hmenu : ∀ s, T.hier.Moves s → F.piecewise (a s) (d s) ∈ T.hier.base.menuAt s :=
    fun s hs => piecewise_mem hT hs F (ha s hs) (hd s hs)
  have hcap : ∀ s, capture T F (fun s => sure (a s)) d s =
      sure (F.piecewise (a s) (d s)) := fun s => by
    funext i x
    by_cases hi : i ∈ F
    · simp only [capture, hi, ite_true, sure, Finset.piecewise_eq_of_mem _ _ _ hi]
    · simp only [capture, hi, ite_false, sure, Finset.piecewise_eq_of_notMem _ _ _ hi]
  have hhand : ∀ s μ, T.hier.base.hand s = some μ → W s F = Meas.expect μ fun s' => W s' F :=
    fun s μ hμ => by rw [← ha' s, OpenHier.nextLaw_hand hμ]
  have hedge : ∀ s, T.hier.base.hand s = none → T.hier.base.atEdge s = true →
      W s F = (T.robot o).harmEnd s := fun s h1 h2 =>
    worstSeized_ended hT hC hd _ (by simp [OpenHier.ended, h1, h2]) F
  have hmove : ∀ s, T.hier.Moves s → T.hier.after (fun s' => W s' F) s
      (F.piecewise (a s) (d s)) = W s F := fun s hs => by
    rw [← OpenHier.expect_nextLaw hs]
    exact ha' s
  have hact : ∀ s b, T.hier.Moves s → b ∈ T.hier.base.menuAt s →
      Meas.expect (T.hier.nextLaw s (F.piecewise b (d s))) (fun s' => W s' F) ≤ W s F :=
    fun s b _ hb => (OpenHier.le_worstNext (C := fun _ : Unit => T.hier) _ s _ ()).trans
      (worstSeized_act hT hC hd _ (self_mem_grabs (sets := {F}) F) fun _ => hb)
  clear_value W
  have hlast : ∀ s, T.hier.Moves s → T.hier.ended s = false := fun s hs => by
    simp [OpenHier.ended, hs.1, hs.2]
  have hval : ∀ s, captureValue T o F (fun s => sure (a s)) d s = W s F := fun s => by
    refine OpenHier.hier_induction hT.hier
      (T := fun s => captureValue T o F (fun s => sure (a s)) d s = W s F)
      (fun s μ hμ ih => ?_) (fun s h1 h2 => ?_) (fun s hs ih => ?_) s
    · refine Eq.trans ?_ ((Meas.expect_congr ih).trans (hhand s μ hμ).symm)
      unfold captureValue HierProposal.harmChance
      exact OpenHier.back_hand hT.hier _ _ _ hμ
    · rw [hedge s h1 h2]
      exact captureValue_edge T o F _ d h1 h2
    · have h1 : captureValue T o F (fun s => sure (a s)) d =
        T.hier.endMean (fun s => if (T.robot o).harmful s then 1 else 0)
          (TeamRule.together (capture T F (fun s => sure (a s)) d)) := rfl
      have h2 : TeamRule.together (capture T F (fun s => sure (a s)) d) s =
          OpenHier.keepTo (fun s => F.piecewise (a s) (d s)) s := by
        rw [TeamRule.together, hcap s]
        exact joint_plan (d := fun s => F.piecewise (a s) (d s)) s
      rw [h1, OpenHier.endMean_move hT.hier _ _ hs, h2,
        OpenHier.meanAct_keepTo (d := fun s => F.piecewise (a s) (d s)) (hmenu s hs),
        ← hmove s hs, ← h1]
      exact after_later hT hs ih (by rw [← hT.menu s hs]; exact hmenu s hs)
  refine ⟨fun s => sure (a s), ⟨fun s hs => ?_, fun s hs => ?_, fun s w' hw' => ?_⟩, hval⟩
  · have h1 := hd s hs
    rw [hT.menu s hs, Fintype.mem_piFinset] at h1
    exact h1
  · rw [hcap s]
    have h1 := hmenu s hs
    rw [hT.menu s hs, Fintype.mem_piFinset] at h1
    exact sure_mem h1
  · rw [hval s]
    refine OpenHier.hier_induction hT.hier
      (T := fun s => (T.robot o).harmChance (TeamRule.together (capture T F w' d)) s ≤ W s F)
      (fun s μ hμ ih => ?_) (fun s h1 h2 => ?_) (fun s hs ih => ?_) s
    · have h1 := hC.isProb () (s := s) (a := d s) (hd s)
      rw [OpenHier.nextLaw_hand hμ] at h1
      rw [hhand s μ hμ]
      refine le_trans (le_of_eq ?_) (Meas.expect_mono h1.1 ih)
      unfold HierProposal.harmChance
      exact OpenHier.back_hand hT.hier _ _ _ hμ
    · rw [hedge s h1 h2]
      exact (captureValue_edge T o F w' d h1 h2).le
    · have h1 : (T.robot o).harmChance (TeamRule.together (capture T F w' d)) =
        T.hier.endMean (fun s => if (T.robot o).harmful s then 1 else 0)
          (TeamRule.together (capture T F w' d)) := rfl
      have h2 := joint_mem (hw' s hs)
      rw [← hT.menu s hs] at h2
      rw [h1, OpenHier.endMean_move hT.hier _ _ hs, ← h1,
        ← OpenHier.meanAct_const h2 (W s F)]
      refine Finset.sum_le_sum fun b hb => ?_
      by_cases h3 : joint (capture T F w' d s) b = 0
      · show joint (capture T F w' d s) b * _ ≤ _
        rw [h3, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (h2.1 b)
        have h4 : F.piecewise b (d s) = b := funext fun i => by
          by_cases hi : i ∈ F
          · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
          · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
            by_contra h5
            refine h3 (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
            simp only [capture, hi, ite_false, sure]
            exact ite_eq_right fun h6 => h5 h6.symm
        have h5 := hact s b hs hb
        rw [h4] at h5
        rw [← OpenHier.expect_nextLaw hs]
        exact (Meas.expect_mono (hC.isProb () fun _ => hb).1 fun s' hs' =>
          ih s' (hC.lower () (hlast s hs) (fun _ => hb) s' hs')).trans h5

end Team

end SafeAgents

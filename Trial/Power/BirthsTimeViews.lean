import Trial.Power.BirthsCriticalTimeValues

/-!
# Two more views on who counts over time

`Trial/Power/BirthsTime.lean` has three rules: (A) who ever lives counts, (B) who lives there
counts, (C) who lives now counts. The literature has further views.

**The asymmetry** (Narveson 1973; Frick 2020): a birth with the power `b` or more changes nothing,
and a birth with less is a loss. As a rule (`asymTerm`): who lives now adds its powerlessness, and
who does not live now but lives there adds only what is lacking to the level `b`,
`max(2^(−(ξ x)) − 2^(−(ξ b)), 0)`.

* `asym_verdicts`: who never lives changes nothing, as for (B) and (C). An earlier death changes
  nothing if the human lives now; if it is not born yet, an earlier death can remove what is lacking
  to `b`, so the axiom on death holds only for `b = 0`, where the rule is (C). As for (C), the value
  cannot be computed from the later *own* values, and the robot does not rank alike now and later.
* **`asym_births`**: births to come are never a gain, and they change nothing if all who are born
  have at least `b` wherever they live. So births to come bring neither the repugnant nor the
  sadistic conclusion at `b`. **`asym_choice`**: if the robot chooses whether somebody with the
  power `x` is born, no birth is at least as good as the birth, and conversely exactly if `x ≥ b`.

**Who will live whatever the robot does** (the necessitarian view, Singer 1993): somebody who is not
born yet counts exactly if the birth does not depend on the robot. Here that says: in every play
under every policy of the robot the human lives at some time (`Must`, one recursion over the
situations; **`must_iff`** shows that it says this). The rule is (C) with this mark in place of
"lives now" (`necessary`, `necAt`).

* `necAt_cons_not`: whose life depends on the robot does not count, as for (C).
* `necAt_now`: if all who are sure to live already do, the rule agrees with (C).
* `Must.step`, `necAt_settled`: the mark stays until the birth, and as long as nobody's mark changes
  the present value reads the same marks as the later ones.
* **`crossing_choice`**, an example with one choice: if somebody is born in both cases, with the
  power `x` or `y`, the rule prefers more power, and (C) sees no difference; if the choice decides
  about the birth, the rule sees no difference either.

*Elsewhere.* A birth that has the same chance below 1 under every policy does not count here, though
it does not depend on the robot. `Trial/Rules/HierViews.lean` has the mark in degrees, which covers
it, and shows on a hierarchy of models what a robot does under both views. The actualist view, on
which those count who will in fact live, is in `Trial/Rules/HierActual.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

variable {S A : Type} {p : LongPar} {b : ℝ}

/-! ### The asymmetry -/

/-- **The asymmetry as a term per person**: powerlessness for who lives now; for who does not live
now but lives there, only what is lacking to the powerlessness at `b`; nothing for who lives neither
now nor there.

* `ξ`: the exponent for the players; it is positive where this is needed
* `b`: the level from which on a birth changes nothing; it is not negative where this is needed

The result is a term per person. -/
noncomputable def asymTerm (ξ b : ℝ) : PersonTerm := fun q x =>
  if q.1 = true then lowOf ξ x else if q.2 = true then max (lowOf ξ x - lowOf ξ b) 0 else 0

/-- Who lives now and there adds its powerlessness, with the level term 0.

* `ξ`: the exponent for the players; it is positive where this is needed
* `b`: the level from which on a birth changes nothing; it is not negative where this is needed

The result is `LevelTerm ξ 0 (asymTerm ξ b)`. -/
theorem levelTerm_asym (ξ b : ℝ) : LevelTerm ξ 0 (asymTerm ξ b) := fun x _ => by
  rw [asymTerm, ite_eq_left rfl, sub_zero]

/-- The values of the term.

* `ξ`: the exponent for the players; it is positive where this is needed
* `b`: the level from which on a birth changes nothing; it is not negative where this is needed
* `x`: the power

The result is three equations. -/
theorem asym_apply (ξ b x : ℝ) : (∀ e, asymTerm ξ b (true, e) x = lowOf ξ x) ∧
    asymTerm ξ b (false, true) x = max (lowOf ξ x - lowOf ξ b) 0 ∧
      asymTerm ξ b (false, false) x = 0 := by
  refine ⟨fun e => ite_eq_left rfl, ?_, ?_⟩ <;> simp [asymTerm]

/-- **The axioms over time for the asymmetry.**

* `b`, `hb`: the level from which on a birth changes nothing; it is not negative where this is
  needed
* `p`: the parameters of long-term power

The result is the verdicts: who never lives, death, own values, the same order now and later, and
the same for next
steps. -/
theorem asym_verdicts (p : LongPar) (hb : 0 ≤ b) : AxiomValueAbsent p (asymTerm p.ξ b) ∧
    (AxiomValueDeath p (asymTerm p.ξ b) ↔ b = 0) ∧ ¬ AxiomValueOwn p (asymTerm p.ξ b) ∧
      ¬ AxiomTermOrder p (asymTerm p.ξ b) ∧ ¬ AxiomTermNext p (asymTerm p.ξ b) := by
  have hξ := p.ξ_pos
  have hL := levelTerm_asym p.ξ b
  have hlt : lowOf p.ξ 1 < 1 := by
    have := (lowOf_lt_iff hξ).2 (one_pos (α := ℝ))
    rwa [lowOf_zero] at this
  have hord : ¬ ∃ K, ∀ e x, 0 ≤ x →
      asymTerm p.ξ b (false, e) x = asymTerm p.ξ b (true, e) x + K := fun ⟨K, h⟩ => by
    have h0 := h false 0 le_rfl
    have h1 := h false 1 zero_le_one
    rw [(asym_apply _ _ _).2.2, (asym_apply _ _ _).1, lowOf_zero] at h0
    rw [(asym_apply _ _ _).2.2, (asym_apply _ _ _).1] at h1
    linarith
  refine ⟨valueAbsent_iff.2 fun x _ => (asym_apply _ _ _).2.2, valueDeath_iff.trans ⟨fun h => ?_,
    fun h a x hx => ?_⟩, fun h => hord ⟨0, fun e x hx => ?_⟩,
    fun h => hord ((termOrder_iff hL).1 h), fun h => hord ((termNext_iff hL).1 h)⟩
  · have h0 := h false 0 le_rfl
    rw [(asym_apply _ _ _).2.2, (asym_apply _ _ _).2.1, lowOf_zero] at h0
    have h1 := le_max_left (1 - lowOf p.ξ b) 0
    rw [← h0] at h1
    have h2 : lowOf p.ξ 0 ≤ lowOf p.ξ b := by rw [lowOf_zero]; linarith
    exact le_antisymm ((lowOf_le_iff hξ).1 h2) hb
  · cases a
    · rw [(asym_apply _ _ _).2.2, (asym_apply _ _ _).2.1, h, lowOf_zero, max_eq_right]
      have := (lowOf_le_iff hξ).2 hx
      rw [lowOf_zero] at this
      linarith
    · rw [(asym_apply _ _ _).1, (asym_apply _ _ _).1]
  · rw [add_zero]
    exact (valueOwn_iff hL).1 h e x hx

/-- **Births to come under the asymmetry**: they are never a gain, and they change nothing if all
who are born have at least `b` wherever they live.

* `S`: the situations (implicit)
* `F`: what happens, step by step
* `p`: the parameters of long-term power
* `b`: the level from which on a birth changes nothing; it is not negative where this is needed
* `m`: the others
* `s`: the situation of the evaluation

The result is two statements: about any births to come, and about births with at least `b`. -/
theorem asym_births (F : Flow S) (p : LongPar) (b : ℝ) (m : Population (Life S)) (s : S) :
    (∀ a : Population (Life S), (∀ q ∈ a, 0 < q.1 ∧ ¬ q.2.alive s) →
      termAt F p (asymTerm p.ξ b) m s ≤ termAt F p (asymTerm p.ξ b) (a + m) s) ∧
    ∀ d : Population (Life S), (∀ q ∈ d, 0 < q.1 ∧ ¬ q.2.alive s ∧
      ∀ u, F.Reach s u → q.2.alive u → b ≤ q.2.power u) →
        termAt F p (asymTerm p.ξ b) (d + m) s = termAt F p (asymTerm p.ξ b) m s := by
  have hseen : ∀ (l : Life S) (u : S), ¬ l.alive s →
      0 ≤ asymTerm p.ξ b (seen l s u) (l.power u) ∧ ((l.alive u → b ≤ l.power u) →
        asymTerm p.ξ b (seen l s u) (l.power u) = 0) := fun l u hl => by
    by_cases hu : l.alive u
    · rw [seen_eq (a := false) (b := true) (by simp [hl]) (by simp [hu]), (asym_apply _ _ _).2.1]
      exact ⟨le_max_right _ _, fun h => max_eq_right
        (sub_nonpos.2 ((lowOf_le_iff p.ξ_pos).2 (h hu)))⟩
    · rw [seen_eq (a := false) (b := false) (by simp [hl]) (by simp [hu]), (asym_apply _ _ _).2.2]
      exact ⟨le_rfl, fun _ => rfl⟩
  constructor
  · intro a
    induction a using Multiset.induction_on with
    | empty => intro _; rw [zero_add]
    | cons q a ih =>
      intro h
      obtain ⟨ω, l⟩ := q
      obtain ⟨hω, hl⟩ := h _ (Multiset.mem_cons_self _ _)
      refine (ih fun q hq => h q (Multiset.mem_cons_of_mem hq)).trans ?_
      rw [Multiset.cons_add]
      refine longLow_mono p s fun u _ => ?_
      rw [personSum_cons]
      exact le_add_of_nonneg_left (mul_nonneg hω.le (hseen l u hl).1)
  · intro d
    induction d using Multiset.induction_on with
    | empty => intro _; rw [zero_add]
    | cons q d ih =>
      intro h
      obtain ⟨ω, l⟩ := q
      obtain ⟨_, hl, hb⟩ := h _ (Multiset.mem_cons_self _ _)
      refine Eq.trans ?_ (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))
      rw [Multiset.cons_add]
      refine longLow_congr p s fun u hu => ?_
      rw [personSum_cons, (hseen l u hl).2 (hb u hu), mul_zero, zero_add]

/-- **A choice about a birth under the asymmetry.** At `left` the human is not born, at `right` it
is born with the power `x`.

* `p`: the parameters of long-term power
* `b`: the level from which on a birth changes nothing; it is not negative where this is needed
* `x`: the power with which the human is born
* `N`, `z`: the others, and their power

The result is an inequality and an equivalence; less stands for better. -/
theorem asym_choice (p : LongPar) (b x N z : ℝ) :
    termAt (toEnd true) p (asymTerm p.ξ b) (testPop false false false true x x N z z) .now ≤
      termAt (toEnd false) p (asymTerm p.ξ b) (testPop false false false true x x N z z) .now ∧
    (termAt (toEnd false) p (asymTerm p.ξ b) (testPop false false false true x x N z z) .now ≤
      termAt (toEnd true) p (asymTerm p.ξ b) (testPop false false false true x x N z z) .now ↔
        b ≤ x) := by
  obtain ⟨h1, h2⟩ := lives_verdict (p := p) (T := asymTerm p.ξ b) false x N z
  rw [h1, h2, (asym_apply _ _ _).2.2, (asym_apply _ _ _).2.1, max_le_iff, sub_nonpos,
    lowOf_le_iff p.ξ_pos]
  exact ⟨le_max_right _ _, ⟨fun h => h.1, fun h => ⟨h, le_rfl⟩⟩⟩

/-! ### Who will live whatever the robot does -/

/-- **A model in which the robot chooses**: the situations, the robot's actions, and what follows.

* `S`: the situations
* `A`: the robot's actions

The result is a model. -/
structure Steered (S A : Type) where
  /-- what follows an action: probabilities of a waiting time and a next situation -/
  next : S → A → Meas ℝ (ℝ × S)
  /-- the situations where the model ends -/
  edge : S → Prop
  /-- a number that falls with every step, so every play ends -/
  rank : S → ℕ
  /-- the probabilities add up to one

  * `s`, `a`: a situation inside the model and an action -/
  prob : ∀ s a, ¬ edge s → Meas.IsProb (next s a)
  /-- no waiting time that can follow is negative

  * `s`, `a`: a situation inside the model and an action -/
  wait_nonneg : ∀ s a, ¬ edge s → ∀ m ∈ (next s a).support, 0 ≤ m.1
  /-- every step that can follow lowers the rank

  * `s`, `a`: a situation inside the model and an action -/
  lower : ∀ s a, ¬ edge s → ∀ m ∈ (next s a).support, rank m.2 < rank s

/-- What happens under a policy of the robot.

* `S`: the situations (implicit)
* `A`: the robot's actions (implicit)
* `M`: the model in which the robot chooses
* `φ`: the policy of the robot

The result is a course of events. -/
def Steered.under (M : Steered S A) (φ : S → A) : Flow S where
  next s := M.next s (φ s)
  edge := M.edge
  rank := M.rank
  prob s := M.prob s (φ s)
  wait_nonneg s := M.wait_nonneg s (φ s)
  lower s := M.lower s (φ s)

/-- **Sure to live**: in every play from `s` there is a situation in which the human lives.

* `S`: the situations (implicit)
* `F`: what happens, step by step
* `l`: the life of the human

The result is a proposition. -/
inductive Sure (F : Flow S) (l : Life S) : S → Prop
  /-- it lives now

  * `s`, `h`: the situation, and that the human lives there -/
  | now {s : S} (h : l.alive s) : Sure F l s
  /-- it is sure to live from every next situation on

  * `s`, `h`: a situation inside the model
  * `h'`: whatever comes next, the human is sure to live from there on -/
  | later {s : S} (h : ¬ F.edge s) (h' : ∀ u, F.Moves s u → Sure F l u) : Sure F l s

/-- **Sure to live whatever the robot does**, as one recursion over the situations.

* `S`: the situations (implicit)
* `A`: the robot's actions (implicit)
* `M`: the model in which the robot chooses
* `l`: the life of the human

The result is a proposition. -/
inductive Must (M : Steered S A) (l : Life S) : S → Prop
  /-- it lives now

  * `s`, `h`: the situation, and that the human lives there -/
  | now {s : S} (h : l.alive s) : Must M l s
  /-- after every action it is sure to live from every next situation on

  * `s`, `h`: a situation inside the model
  * `h'`: whatever the robot does and whatever comes next, the human is sure to live from there on
    -/
  | later {s : S} (h : ¬ M.edge s)
      (h' : ∀ a d u, (d, u) ∈ (M.next s a).support → Must M l u) : Must M l s

/-- **The recursion says what it should**: the human is sure to live under every policy of the
robot.

* `S`, `A`, `M`, `l`: as in `Must`
* `[Nonempty A]`: the robot has at least one action
* `s`: the situation of the evaluation

The result is an equivalence. -/
theorem must_iff [Nonempty A] (M : Steered S A) (l : Life S) (s : S) :
    Must M l s ↔ ∀ φ, Sure (M.under φ) l s := by
  classical
  refine ⟨fun h φ => ?_, fun h => ?_⟩
  · induction h with
    | now h => exact .now h
    | later h _ ih => exact .later h fun u ⟨_, d, hu⟩ => ih _ d u hu
  · -- the policy that avoids the life wherever it can
    have h1 : ∀ s, ∃ a, ¬ M.edge s → (∀ d u, (d, u) ∈ (M.next s a).support → Must M l u) →
        Must M l s := fun s => by
      by_cases h2 : ∃ a, ¬ ∀ d u, (d, u) ∈ (M.next s a).support → Must M l u
      · obtain ⟨a, ha⟩ := h2
        exact ⟨a, fun _ h3 => absurd h3 ha⟩
      · push Not at h2
        exact ⟨Classical.arbitrary A, fun h3 _ => .later h3 h2⟩
    choose φ hφ using h1
    have h2 : ∀ s, Sure (M.under φ) l s → Must M l s := fun s h => by
      induction h with
      | now h => exact .now h
      | @later s h _ ih => exact hφ s h fun d u hu => ih u ⟨h, d, hu⟩
    exact h2 s (h φ)

/-- Who is sure to live and does not live yet stays sure after every step.

* `S`, `A`, `M`, `l`: as in `Must`
* `s`, `h`, `hs`: a situation where the human is sure to live and does not live yet
* `a`, `d`, `u`, `hu`: an action, and a waiting time with a next situation that can follow

The result is that the human is sure to live there. -/
theorem Must.step {M : Steered S A} {l : Life S} {s : S} (h : Must M l s) (hs : ¬ l.alive s)
    {a : A} {d : ℝ} {u : S} (hu : (d, u) ∈ (M.next s a).support) : Must M l u := by
  cases h with
  | now h => exact absurd h hs
  | later _ h' => exact h' a d u hu

/-- **The mark in place of "lives"**: the same powers, and "alive" read as "sure to live whatever
the robot does".

* `S`, `A`, `M`, `l`: as in `Must`

The result is a life. -/
def necessary (M : Steered S A) (l : Life S) : Life S := ⟨l.power, Must M l⟩

/-- **The necessitarian value**: rule (C) with that mark.

* `S`, `p`, `m`, `s`: as in `asym_births`
* `A`: the robot's actions (implicit)
* `M`: the model in which the robot chooses
* `φ`: the policy of the robot

The result is a number; less stands for more power. -/
noncomputable def necAt (M : Steered S A) (φ : S → A) (p : LongPar) (m : Population (Life S))
    (s : S) : ℝ :=
  lowAt (M.under φ) p countNow (m.map fun q => (q.1, necessary M q.2)) s

/-- Whose life depends on the robot does not change the value.

* `S`, `p`, `m`, `s`: as in `asym_births`
* `A`: the robot's actions (implicit)
* `M`: the model in which the robot chooses
* `φ`: the policy of the robot
* `ω`, `l`, `h`: a further player whose life depends on the robot

The result is an equation. -/
theorem necAt_cons_not (M : Steered S A) (φ : S → A) (p : LongPar) (ω : ℝ) {l : Life S}
    (m : Population (Life S)) {s : S} (h : ¬ Must M l s) :
    necAt M φ p ((ω, l) ::ₘ m) s = necAt M φ p m s := by
  rw [necAt, Multiset.map_cons]
  exact lowAt_cons_of_not _ _ _ _ _ _ _ fun _ _ => h

/-- If all who are sure to live do so already, the rule agrees with (C).

* `S`, `p`, `m`, `s`: as in `asym_births`
* `A`: the robot's actions (implicit)
* `M`: the model in which the robot chooses
* `φ`: the policy of the robot
* `h`: whoever is sure to live lives now

The result is an equation. -/
theorem necAt_now (M : Steered S A) (φ : S → A) (p : LongPar) (m : Population (Life S)) (s : S)
    (h : ∀ q ∈ m, Must M q.2 s → q.2.alive s) :
    necAt M φ p m s = lowAt (M.under φ) p countNow m s := by
  classical
  refine longLow_congr p s fun u _ => ?_
  unfold present counted
  rw [Multiset.map_map]
  refine congrArg (· ^ (p.η / p.ξ)) (congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => ?_))
  have h1 : Must M q.2 s ↔ q.2.alive s := ⟨h q hq, .now⟩
  show (if Must M q.2 s then _ else _) = if q.2.alive s then _ else _
  simp only [h1]
  rfl

/-- As long as nobody's mark changes, the value that is entered for a later situation is the value
that the rule gives there.

* `S`, `p`, `m`, `s`: as in `asym_births`
* `A`: the robot's actions (implicit)
* `M`: the model in which the robot chooses
* `φ`: the policy of the robot
* `u`: the situation of the evaluation, and a later one (implicit)
* `h`: the mark of every player is the same at `s` and at `u`

The result is an equation. -/
theorem necAt_settled (M : Steered S A) (φ : S → A) (p : LongPar) {m : Population (Life S)}
    {s u : S} (h : ∀ q ∈ m, Must M q.2 s ↔ Must M q.2 u) :
    lowFrom (M.under φ) p countNow (m.map fun q => (q.1, necessary M q.2)) s u =
      necAt M φ p m u := by
  classical
  refine longLow_congr p u fun v _ => ?_
  unfold present counted
  rw [Multiset.map_map, Multiset.map_map]
  refine congrArg (· ^ (p.η / p.ξ)) (congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => ?_))
  show (if Must M q.2 s then _ else _) = if Must M q.2 u then _ else _
  simp only [h q hq]

/-! ### An example with one choice -/

/-- **The example**: the robot chooses which of two futures comes after the present. -/
noncomputable def crossing : Steered Four Bool where
  next s a := (toEnd a).next s
  edge := (toEnd true).edge
  rank := (toEnd true).rank
  prob s a h := (toEnd a).prob s h
  wait_nonneg s a h := (toEnd a).wait_nonneg s h
  lower s a h m hm := (toEnd a).lower s h m hm

/-- Under each of the two choices the example is the course of events with that end.

* `b`: the level just above which a power is called small; its sign is given where it matters

The result is an equation. -/
theorem crossing_under (b : Bool) : crossing.under (fun _ => b) = toEnd b := rfl

/-- In the example somebody who does not live yet is sure to live exactly if it lives in both
futures.

* `l`, `h`: the human, who does not live yet

The result is an equivalence. -/
theorem crossing_must {l : Life Four} (h : ¬ l.alive .now) :
    Must crossing l .now ↔ l.alive .left ∧ l.alive .right := by
  have hedge : ∀ b, crossing.edge (endOf b) := fun b => by cases b <;> rfl
  have hend : ∀ b, Must crossing l (endOf b) → l.alive (endOf b) := fun b hm => by
    cases hm with
    | now h => exact h
    | later h _ => exact absurd (hedge b) h
  have hstep : ∀ b, ∃ d, (d, endOf b) ∈ (crossing.next .now b).support := fun b =>
    (toEnd_spec b).2.1.2
  refine ⟨fun hm => ?_, fun ⟨h1, h2⟩ => .later (fun h3 => (toEnd_spec true).2.1.1 h3)
    fun b d u hu => ?_⟩
  · obtain ⟨d, hd⟩ := hstep true
    obtain ⟨d', hd'⟩ := hstep false
    exact ⟨hend true (hm.step h hd), hend false (hm.step h hd')⟩
  · have h3 : (toEnd b).Moves .now u := ⟨(toEnd_spec b).2.1.1, d, hu⟩
    obtain rfl : u = endOf b := (path_moves.1 h3).2
    cases b
    exacts [.now h2, .now h1]

/-- If both ends have the same present amounts, both choices have the same value.

* `p`: the parameters of long-term power
* `y`, `h`: the present amounts, equal at both ends

The result is an equation. -/
theorem toEnd_same (p : LongPar) {y : Four → ℝ} (h : y .left = y .right) :
    longLow (toEnd true) p y .now = longLow (toEnd false) p y .now :=
  le_antisymm ((toEnd_compare p y).1.2 h.le) ((toEnd_compare p y).2.2 h.ge)

/-- **The choice about a power, and the choice about a birth.** First: somebody is born in both
futures, with the power `x` at `left` and `y` at `right`; the rule prefers more power. Second: rule
(C) sees no difference. Third: somebody is born at `right` only; the rule sees no difference.

* `p`: the parameters of long-term power
* `x`, `y`: the powers of the human at `left` and at `right`
* `z`, `N`, `hN`: the others: their power, and their number, which is positive (`N` implicit)

The result is an equivalence and two equations; less stands for more power. -/
theorem crossing_choice (p : LongPar) (x y z : ℝ) {N : ℝ} (hN : 0 < N) :
    (necAt crossing (fun _ => true) p (testPop false false true true x y N z z) .now ≤
      necAt crossing (fun _ => false) p (testPop false false true true x y N z z) .now ↔ y ≤ x) ∧
    lowAt (toEnd true) p countNow (testPop false false true true x y N z z) .now =
      lowAt (toEnd false) p countNow (testPop false false true true x y N z z) .now ∧
    necAt crossing (fun _ => true) p (testPop false false false true x y N z z) .now =
      necAt crossing (fun _ => false) p (testPop false false false true x y N z z) .now := by
  obtain ⟨o, ho, hoz⟩ : ∃ o : Life Four, (∀ b : Bool, testPop false false b true x y N z z =
      (1, testLife false false b true x y) ::ₘ {(N, o)}) ∧
        o.power .left = z ∧ o.power .right = z ∧ ∀ u, o.alive u :=
    ⟨_, fun _ => rfl, rfl, rfl, fun _ => trivial⟩
  have hone : ∀ (l : Life Four) (u : Four), l.alive .now →
      counted p countNow {(N, l)} .now u = N * lowOf p.ξ (l.power u) := fun l u hl => by
    have := (counted_cons p countNow N l 0 .now u).1 hl
    rw [Multiset.cons_zero] at this
    rw [this]
    simp [counted]
  refine ⟨?_, ?_, ?_⟩
  · -- the birth is sure, and its power is up to the robot
    have hM : Must crossing (testLife false false true true x y) .now :=
      (crossing_must Bool.false_ne_true).2 ⟨rfl, rfl⟩
    have hval : ∀ u, counted p countNow
        ((1, necessary crossing (testLife false false true true x y)) ::ₘ
          {(N, necessary crossing o)}) .now u =
        1 * lowOf p.ξ ((testLife false false true true x y).power u) +
          N * lowOf p.ξ (o.power u) := fun u => by
      rw [(counted_cons p countNow 1 (necessary crossing (testLife false false true true x y)) _
        .now u).1 hM, hone (necessary crossing o) u (Must.now (hoz.2.2 _))]
      rfl
    rw [ho]
    show longLow (toEnd true) p _ .now ≤ longLow (toEnd false) p _ .now ↔ _
    have hξ := p.ξ_pos
    have h1 := lowOf_pos p.ξ x
    have h2 := lowOf_pos p.ξ y
    have h3 := mul_pos hN (lowOf_pos p.ξ z)
    rw [(toEnd_compare p _).1]
    show counted p countNow ((1, necessary crossing (testLife false false true true x y))
        ::ₘ {(N, necessary crossing o)}) .now .left ^ _ ≤ counted p countNow
      ((1, necessary crossing (testLife false false true true x y))
        ::ₘ {(N, necessary crossing o)}) .now .right ^ _ ↔ _
    rw [hval, hval, hoz.1, hoz.2.1]
    show (1 * lowOf p.ξ x + _) ^ _ ≤ (1 * lowOf p.ξ y + _) ^ _ ↔ _
    rw [Real.rpow_le_rpow_iff (by linarith) (by linarith) (div_pos p.η_pos hξ), one_mul, one_mul,
      add_le_add_iff_right, lowOf_le_iff hξ]
  · -- who is not born yet does not count
    refine toEnd_same p ?_
    have h1 : ∀ u, counted p countNow (testPop false false true true x y N z z) .now u =
        N * lowOf p.ξ (o.power u) := fun u => by
      rw [ho, (counted_cons p countNow 1 (testLife false false true true x y) _ .now u).2
        Bool.false_ne_true, hone o u (hoz.2.2 _)]
    unfold present
    rw [h1, h1, hoz.1, hoz.2.1]
  · -- the birth is up to the robot
    have hM : ¬ Must crossing (testLife false false false true x y) .now := fun h =>
      Bool.false_ne_true ((crossing_must Bool.false_ne_true).1 h).1
    rw [ho, necAt_cons_not _ _ _ _ _ hM, necAt_cons_not _ _ _ _ _ hM]
    refine toEnd_same p ?_
    show counted p countNow {(N, necessary crossing o)} .now .left ^ _ =
      counted p countNow {(N, necessary crossing o)} .now .right ^ _
    rw [hone (necessary crossing o) _ (Must.now (hoz.2.2 _)),
      hone (necessary crossing o) _ (Must.now (hoz.2.2 _))]
    show (N * lowOf p.ξ (o.power .left)) ^ _ = (N * lowOf p.ξ (o.power .right)) ^ _
    rw [hoz.1, hoz.2.1]

end Births

end SafeAgents

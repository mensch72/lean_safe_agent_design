import Trial.Power.BirthsAnyLists
import Trial.Power.BirthsCritical

/-!
# Births and deaths over time, when the loss of a group can have any sign

The long-term value of the published note is a discounted mean of the present powerlessness of the
group, which is positive. In `Trial/Power/BirthsAny.lean` it is `2^(−η Φ)`, for any power `Φ` of the
group. With a critical level `c` the group is rather given a **loss**, `∑ ω (2^(−ξ x) − 2^(−ξ c))`,
which can be negative and then is no `2^(−η Φ)`. Here the long-term value is the discounted mean of
*any* function `B` of the group (`lossAt`), of any sign; less is better.

The three demands on births and deaths are those of `BirthsAny.lean`, and they leave the same rules
on who counts:

* `loss_absent_iff`, `loss_death_iff`, `loss_own_iff`: each demand over time is an identity at one
  moment;
* `loss_all_iff`, `loss_there_iff`, `loss_now_iff`: each two of them leave exactly the loss of one
  moment, applied to *everybody*, to *who lives there*, or to *who lives now*;
* `loss_not_three`: all three contradict each other, unless nobody ever matters.

For *own values* one has to be able to make the present losses of two groups equal (`CanEqualise`).
A critical level gives this (`HasLevel.canEqualise`): a player whose power is `c` changes nothing,
so all groups whose members all have the power `c` have the same loss.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

/-! ### The long-term value of a loss -/

/-- **A loss of groups** whose players live now or not, and there or not: a real of any sign. -/
abbrev SeenLoss : Type := Multiset (SeenKind × ℝ × ℝ) → ℝ

/-- **The discounted loss over time**, as counted from one evaluation.

* `S`: the situations (implicit)
* `F`, `p`: the course of events and the parameters
* `B`: the loss of a group with kinds
* `m`: the population of lives
* `s`, `u`: the situation of the evaluation, and the one whose value is asked for

The result is a real of any sign; less is better. -/
noncomputable def lossFrom {S : Type} (F : Flow S) (p : LongPar) (B : SeenLoss)
    (m : Population (Life S)) (s u : S) : ℝ :=
  longLow F p (fun x => B (seenGroup m s x)) u

/-- the discounted loss at the situation of the evaluation.

* `S`: the situations (implicit)
* `F`, `p`, `B`, `m`, `s`: as in `lossFrom`

The result is a real of any sign. -/
noncomputable def lossAt {S : Type} (F : Flow S) (p : LongPar) (B : SeenLoss)
    (m : Population (Life S)) (s : S) : ℝ :=
  lossFrom F p B m s s

/-- **The long-term powerlessness of `BirthsSeen.lean` is the case `B = 2^(−η Φ)`.**

* `S`: the situations (implicit)
* `F`, `p`, `Φ`, `m`, `s`: the course of events, the parameters, the power of a group, the
  population and the situation

The result is the equation. -/
theorem seenAt_eq_lossAt {S : Type} (F : Flow S) (p : LongPar) (Φ : SeenPower)
    (m : Population (Life S)) (s : S) :
    seenAt F p Φ m s = lossAt F p (fun g => lowOf p.η (Φ g)) m s := rfl

/-! ### The demands -/

/-- the type of axioms over time on a loss of groups, for given parameters. -/
abbrev LossAxiom : Type := LongPar → SeenLoss → Prop

/-- **Absent human**: a player who is alive in no situation that can still be reached changes
nothing now. -/
def AxiomLossAbsent : LossAxiom := fun p B => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l : Life S) (s : S), 0 < ω → Populated m → (∀ u, 0 ≤ l.power u) →
    (∀ u, F.Reach s u → ¬ l.alive u) → lossAt F p B ((ω, l) ::ₘ m) s = lossAt F p B m s

/-- **An earlier death changes nothing before it.** -/
def AxiomLossDeath : LossAxiom := fun p B => ∀ (S : Type) (F : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l l' : Life S) (D : S → Prop) (s : S), 0 < ω → Populated m →
    (∀ u, 0 ≤ l.power u) → Shorter F l l' D s →
      lossAt F p B ((ω, l') ::ₘ m) s = lossAt F p B ((ω, l) ::ₘ m) s

/-- **Own later values suffice**: away from the edge, two populations with the same loss at `s`, and
with the same discounted loss in every next situation *when it is evaluated there*, have the same
discounted loss at `s`. -/
def AxiomLossOwn : LossAxiom := fun p B => ∀ (S : Type) (F : Flow S) (m m' : Population (Life S))
  (s : S), Populated m → Populated m' → ¬ F.edge s → B (seenGroup m s s) = B (seenGroup m' s s) →
    (∀ u, F.Moves s u → lossAt F p B m u = lossAt F p B m' u) →
      lossAt F p B m s = lossAt F p B m' s

/-! ### Making the present losses equal -/

variable {B : SeenLoss} {p : LongPar}

/-- **The present losses can be made equal**: for any two groups there are powers `y`, `y'` such
that the groups have the same loss if all members have the power `y`, or `y'`.

* `B`: the loss of a group with kinds

The result is a proposition. The groups are as they are seen where the loss is evaluated: who lives
now lives there, and who does not does not. -/
def CanEqualise (B : SeenLoss) : Prop :=
  ∀ g g', IsKindGroup (true, true) g → IsKindGroup (true, true) g' →
    ∃ y y' : ℝ, 0 ≤ y ∧ 0 ≤ y' ∧ B (nowOf y g) = B (nowOf y' g')

/-- **A critical level**: a further player with the power `c` changes nothing, whoever lives, and
whether or not the player lives now or there.

* `c`: the level
* `B`: the loss of a group with kinds

The result is a proposition. -/
def HasLevel (c : ℝ) (B : SeenLoss) : Prop :=
  ∀ (k : SeenKind) (ω : ℝ) (g : Multiset (SeenKind × ℝ × ℝ)), 0 < ω → IsKindGroup (true, true) g →
    B ((k, ω, c) ::ₘ g) = B g

/-- players who all have the power of the level change nothing.

* `B`, `c`, `h`: the loss and its level (`B`, `c` implicit)
* `hc`: the level is not negative
* `g`: a group that contains somebody who lives at both moments (implicit)
* `hg`: that it is one
* `a`, `ha`: further players, with positive numbers of humans

The result is that the group with them has the loss of the group without them. -/
theorem HasLevel.add {c : ℝ} (h : HasLevel c B) (hc : 0 ≤ c) {g : Multiset (SeenKind × ℝ × ℝ)}
    (hg : IsKindGroup (true, true) g) (a : Multiset (SeenKind × ℝ × ℝ)) (ha : ∀ q ∈ a, 0 < q.2.1) :
    IsKindGroup (true, true) (nowOf c a + g) ∧ B (nowOf c a + g) = B g := by
  induction a using Multiset.induction with
  | empty => exact ⟨by rwa [nowOf, Multiset.map_zero, zero_add],
      by rw [nowOf, Multiset.map_zero, zero_add]⟩
  | cons q a ih =>
    have h1 := ih fun q hq => ha q (Multiset.mem_cons_of_mem hq)
    have h0 := ha q (Multiset.mem_cons_self _ _)
    rw [nowOf, Multiset.map_cons, Multiset.cons_add]
    exact ⟨h1.1.cons (q := ((q.1.1, q.1.1), q.2.1, c)) h0 hc, (h _ _ _ h0 h1.1).trans h1.2⟩

/-- **With a critical level the present losses can be made equal**: give everybody the power `c`.

* `B`, `c`, `h`: the loss and its level (`B`, `c` implicit)
* `hc`: the level is not negative

The result is `CanEqualise`. -/
theorem HasLevel.canEqualise {c : ℝ} (h : HasLevel c B) (hc : 0 ≤ c) : CanEqualise B := by
  have one : ∀ ω : ℝ, 0 < ω → IsKindGroup (true, true) {((true, true), ω, c)} := fun ω hω =>
    ⟨⟨_, Multiset.mem_singleton_self _, rfl⟩,
      fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hω,
      fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hc⟩
  have key : ∀ g, IsKindGroup (true, true) g → B (nowOf c g) = B {((true, true), 1, c)} := by
    intro g hg
    obtain ⟨q, hq, hk⟩ := hg.some
    obtain ⟨a, rfl⟩ := Multiset.exists_cons_of_mem hq
    have h0 := hg.pos q hq
    have e := (h.add hc (one _ h0) a fun q hq => hg.pos q (Multiset.mem_cons_of_mem hq)).2
    have e' : nowOf c (q ::ₘ a) = nowOf c a + {((true, true), q.2.1, c)} := by
      rw [nowOf, Multiset.map_cons, hk, ← Multiset.singleton_add, add_comm]
      rfl
    rw [e', e]
    exact ((h _ _ _ one_pos (one _ h0)).symm.trans (congrArg B (Multiset.cons_swap _ _ _))).trans
      (h _ _ _ h0 (one _ one_pos))
  exact fun g g' hg hg' => ⟨c, c, hc, hc, (key g hg).trans (key g' hg').symm⟩

/-- **A common gain that counts in full lets the present losses be made equal**, too: the case of
`BirthsAny.lean`.

* `Φ`: the power of a group (implicit)
* `hG`: a common gain counts in full
* `η`: the exponent over time

The result is `CanEqualise` for the loss `2^(−η Φ)`. -/
theorem canEqualise_of_gain {Φ : SeenPower} (hG : CommonGain (true, true) Φ) (η : ℝ) :
    CanEqualise fun g => lowOf η (Φ g) := fun _ _ hg hg' => by
  obtain ⟨y, y', hy, hy', e⟩ := exists_now hG hg hg'
  exact ⟨y, y', hy, hy', congrArg (lowOf η) e⟩

/-! ### Each demand over time is an identity at one moment -/

/-- **The value at `now` tells the loss at `left`**, if the losses at `now` agree.

* `B`, `p`: the loss of a group and the parameters (implicit)
* `m`, `m'`: two populations (implicit)
* `h0`: they have the same loss at `now`
* `h1`: they have the same discounted loss at `now`

The result is that they have the same loss at `left`, as seen from `now`. -/
theorem left_of_loss {m m' : Population (Life Four)}
    (h0 : B (seenGroup m .now .now) = B (seenGroup m' .now .now))
    (h1 : lossAt nowLeft p B m .now = lossAt nowLeft p B m' .now) :
    B (seenGroup m .now .left) = B (seenGroup m' .now .left) := by
  have hv := fun m : Population (Life Four) => oneStep_value (a := Four.now) (b := Four.left) nofun
    p fun x => B (seenGroup m .now x)
  have e := (hv m).symm.trans (h1.trans (hv m'))
  rw [h0, add_right_inj] at e
  exact mul_left_cancel₀ (step_pos p).2.ne' e

/-- **Absent**: who lives in no situation from now on changes nothing, exactly if a player who lives
neither now nor there changes the loss of no group.

* `p`: the parameters over time
* `B`: the loss of a group

The result is the equivalence. -/
theorem loss_absent_iff (p : LongPar) (B : SeenLoss) :
    AxiomLossAbsent p B ↔ CountsNot (true, true) B (false, false) := by
  constructor
  · intro hA ω x g hω hx hg
    have hm := populated_popOf (y := 0) le_rfl hg
    have hc : popOf 0 (((false, false), ω, x) ::ₘ g) =
        (ω, placed false false 0 x) ::ₘ popOf 0 g := Multiset.map_cons _ _ _
    have h0 := hA Four stays _ ω (placed false false 0 x) .now hω hm
      (placed_nonneg _ _ le_rfl hx) fun u hu => by rw [stays_reach hu]; exact Bool.false_ne_true
    have h1 := hA Four nowLeft _ ω (placed false false 0 x) .now hω hm
      (placed_nonneg _ _ le_rfl hx) fun u hu => by
        rcases oneStep_reach _ hu with rfl | rfl <;> exact Bool.false_ne_true
    rw [← hc] at h0 h1
    have hs : ∀ m : Population (Life Four),
        lossAt stays p B m .now = p.κ * B (seenGroup m .now .now) := fun m =>
      longLow_edge (F := stays) (p := p) (y := fun x => B (seenGroup m .now x)) (u := .now) trivial
    rw [hs, hs] at h0
    have e := left_of_loss (mul_left_cancel₀ p.κ_pos.ne' h0) h1
    rwa [(seenGroup_popOf _ _).1, (seenGroup_popOf _ _).1] at e
  · intro h S F m ω l s hω hm hl hd
    refine longLow_congr p s fun u hu => ?_
    rw [seenGroup, Multiset.map_cons, seen_eq (iff_of_false (hd s .refl) Bool.false_ne_true)
      (iff_of_false (hd u hu) Bool.false_ne_true)]
    exact h ω (l.power u) _ hω (hl u) (hm.group s u)

/-- **Death**: an earlier death changes nothing before it, exactly if no group sees a difference
between a player who lives there and one who does not.

* `p`: the parameters over time
* `B`: the loss of a group

The result is the equivalence. -/
theorem loss_death_iff (p : LongPar) (B : SeenLoss) :
    AxiomLossDeath p B ↔ ∀ a, SameKind (true, true) B (a, false) (a, true) := by
  constructor
  · intro hA a ω x g hω hx hg
    have hm := populated_popOf (y := 0) le_rfl hg
    have hc : ∀ b : Bool, popOf 0 (((a, b), ω, x) ::ₘ g) = (ω, placed a b 0 x) ::ₘ popOf 0 g :=
      fun b => Multiset.map_cons _ _ _
    have hs : Shorter nowLeft (placed a true 0 x) (placed a false 0 x) (fun u => u = .left) .now :=
      { closed := fun u v hu hv => by
          rw [((oneStep_moves _).1 hv).2]
        lived := ⟨.before, trivial, nofun⟩
        power := rfl
        alive := fun u => by
          cases u with
          | now => exact ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩
          | left => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd rfl h.2⟩
          | before => exact ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩
          | right => exact ⟨fun h => ⟨h, nofun⟩, fun h => h.1⟩
        before := nofun }
    have h1 := hA Four nowLeft _ ω _ _ _ .now hω hm (placed_nonneg _ _ le_rfl hx) hs
    rw [← hc, ← hc] at h1
    have e := left_of_loss (by
      rw [(seenGroup_popOf _ _).2.1, (seenGroup_popOf _ _).2.1, nowOf, nowOf, Multiset.map_cons,
        Multiset.map_cons]) h1
    rwa [(seenGroup_popOf _ _).1, (seenGroup_popOf _ _).1] at e
  · intro h S F m ω l l' D s hω hm hl hs
    refine longLow_congr p s fun u _ => ?_
    rw [seenGroup, seenGroup, Multiset.map_cons, Multiset.map_cons, hs.power]
    rcases hs.kinds u with e | ⟨a, -, e1, e2⟩
    · rw [e]
    · rw [e1, e2]
      exact h a ω (l.power u) _ hω (hl u) (hm.group s u)

/-- **From the own values to one moment, for two groups**: if they have the same loss in their own
eyes, they have the same loss as seen from an earlier evaluation.

* `p`: the parameters over time (implicit)
* `B`, `hE`: the loss of a group, whose present values can be made equal (`B` implicit)
* `hA`: own later values suffice
* `g`, `g'`, `hg`, `hg'`: the groups (`g`, `g'` implicit)
* `h`: seen where the losses are put together, they have the same loss

The result is that they have the same loss. -/
theorem loss_eq_of_own (hE : CanEqualise B) (hA : AxiomLossOwn p B)
    {g g' : Multiset (SeenKind × ℝ × ℝ)} (hg : IsKindGroup (true, true) g)
    (hg' : IsKindGroup (true, true) g') (h : B (ownOf g) = B (ownOf g')) : B g = B g' := by
  obtain ⟨y, y', hy, hy', hpres⟩ := hE g g' hg hg'
  have hm := populated_popOf hy hg
  have hm' := populated_popOf hy' hg'
  obtain ⟨s1, s2, s3⟩ := seenGroup_popOf y g
  obtain ⟨s1', s2', s3'⟩ := seenGroup_popOf y' g'
  generalize popOf y g = m at hm s1 s2 s3
  generalize popOf y' g' = m' at hm' s1' s2' s3'
  have hne : (Four.now : Four) ≠ Four.left := nofun
  have hmove : nowLeft.Moves .now .left := (oneStep_moves hne).2 ⟨rfl, rfl⟩
  have hedge : nowLeft.edge .left := by
    by_contra he
    exact hne ((oneStep_moves hne).1 (path_moves.2 ⟨he, rfl⟩)).1.symm
  have h2 : B (seenGroup m .now .now) = B (seenGroup m' .now .now) := by rw [s2, s2', hpres]
  have h3 : lossAt nowLeft p B m .left = lossAt nowLeft p B m' .left := by
    rw [lossAt, lossFrom, lossAt, lossFrom, longLow_edge hedge, longLow_edge hedge, s3, s3', h]
  have h1 := hA Four nowLeft m m' .now hm hm' hmove.1 h2 fun u hu => by
    have hu' : u = .left := ((oneStep_moves hne).1 hu).2
    rw [hu', h3]
  have e := left_of_loss h2 h1
  rwa [s1, s1'] at e

/-- **Own values** suffice exactly if no group sees a difference between a player who lives now and
one who does not.

* `p`: the parameters over time
* `B`, `hE`: the loss of a group, whose present values can be made equal (`B` implicit)

The result is the equivalence. -/
theorem loss_own_iff (p : LongPar) (hE : CanEqualise B) :
    AxiomLossOwn p B ↔ ∀ b, SameKind (true, true) B (false, b) (true, b) := by
  constructor
  · intro hA
    have key : ∀ g, IsKindGroup (true, true) g → B g = B (ownOf g) := fun g hg => by
      have hgo : IsKindGroup (true, true) (ownOf g) :=
        isKindGroup_map (f := fun k => (k.2, k.2)) rfl hg
      refine loss_eq_of_own hE hA hg hgo (congrArg B ?_)
      rw [ownOf, ownOf, Multiset.map_map]
      rfl
    intro b ω x g hω hx hg
    rw [key _ (hg.cons (q := ((false, b), ω, x)) hω hx),
      key _ (hg.cons (q := ((true, b), ω, x)) hω hx), ownOf, ownOf, Multiset.map_cons,
      Multiset.map_cons]
  · intro h S F m m' s hm hm' he hs hn
    have hsame : ∀ k : SeenKind, SameKind (true, true) B k (true, k.2) := fun k => by
      obtain ⟨a, b⟩ := k
      cases a
      · exact h b
      · exact fun _ _ _ _ _ _ => rfl
    have hgroup : ∀ {m : Population (Life S)}, Populated m → ∀ u x : S,
        B (seenGroup m s x) = B (seenGroup m u x) := fun {m} hm u x => by
      have e1 := map_kinds (f := fun k => (true, k.2)) rfl hsame (hm.group s x)
      have e2 := map_kinds (f := fun k => (true, k.2)) rfl hsame (hm.group u x)
      rw [← e1, ← e2, seenGroup, seenGroup, Multiset.map_map, Multiset.map_map]
      rfl
    have hfree : ∀ {m : Population (Life S)}, Populated m → ∀ u : S,
        lossFrom F p B m s u = lossAt F p B m u := fun {m} hm u =>
      longLow_congr p u fun x _ => hgroup hm u x
    have hstep : ∀ m : Population (Life S), lossAt F p B m s = Meas.expect (F.next s) fun a =>
        p.κ * (1 - expFactor p.r a.1) * B (seenGroup m s s) +
          expFactor p.r a.1 * lossFrom F p B m s a.2 := fun m => longLow_step he
    rw [hstep, hstep, hs]
    refine Meas.expect_congr fun a ha => ?_
    rw [hfree hm, hfree hm', hn a.2 ⟨he, a.1, ha⟩]

/-! ### Each two demands leave one rule on who counts -/

/-- **An earlier death changes nothing before it, and own values suffice: everybody counts**, in the
way of the loss of one moment.

* `p`: the parameters over time
* `B`, `hE`: the loss of a group, whose present values can be made equal (`B` implicit)

The result is the equivalence. -/
theorem loss_all_iff (p : LongPar) (hE : CanEqualise B) :
    AxiomLossDeath p B ∧ AxiomLossOwn p B ↔ CountsOnly (true, true) everybody B := by
  rw [loss_death_iff, loss_own_iff p hE, countsOnly_iff rfl]
  constructor
  · rintro ⟨hd, ho⟩ k
    refine ⟨fun _ => ?_, fun h => absurd h.symm Bool.false_ne_true⟩
    obtain ⟨a, b⟩ := k
    cases a <;> cases b
    · exact (hd false).trans (ho true)
    · exact ho true
    · exact hd true
    · exact fun _ _ _ _ _ _ => rfl
  · intro h
    exact ⟨fun a => ((h (a, false)).1 rfl).trans ((h (a, true)).1 rfl).symm,
      fun b => ((h (false, b)).1 rfl).trans ((h (true, b)).1 rfl).symm⟩

/-- **Who never lives again changes nothing, and own values suffice: who lives there counts**, in
the way of the loss of one moment.

* `p`: the parameters over time
* `B`, `hE`: the loss of a group, whose present values can be made equal (`B` implicit)

The result is the equivalence. -/
theorem loss_there_iff (p : LongPar) (hE : CanEqualise B) :
    AxiomLossAbsent p B ∧ AxiomLossOwn p B ↔ CountsOnly (true, true) livesThere B := by
  rw [loss_absent_iff, loss_own_iff p hE, countsOnly_iff rfl]
  constructor
  · rintro ⟨ha, ho⟩ k
    obtain ⟨a, b⟩ := k
    cases a <;> cases b
    · exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => ha⟩
    · exact ⟨fun _ => ho true, fun h => absurd h.symm Bool.false_ne_true⟩
    · exact ⟨fun h => absurd h Bool.false_ne_true, fun _ => (ho false).symm.not ha⟩
    · exact ⟨fun _ _ _ _ _ _ _ => rfl, fun h => absurd h.symm Bool.false_ne_true⟩
  · intro h
    have h0 := (h (false, false)).2 rfl
    refine ⟨h0, fun b => ?_⟩
    cases b
    · exact fun ω x g hω hx hg =>
        (h0 ω x g hω hx hg).trans ((h (true, false)).2 rfl ω x g hω hx hg).symm
    · exact (h (false, true)).1 rfl

/-- **Who never lives again changes nothing, and neither does an earlier death: who lives now
counts**, at all later places, in the way of the loss of one moment.

* `p`: the parameters over time
* `B`: the loss of a group

The result is the equivalence. -/
theorem loss_now_iff (p : LongPar) (B : SeenLoss) :
    AxiomLossAbsent p B ∧ AxiomLossDeath p B ↔ CountsOnly (true, true) livesNow B := by
  rw [loss_absent_iff, loss_death_iff, ← absent_moment p B, ← death_moment p B]
  exact any_now_iff p B

/-- **The three demands contradict each other**, unless no player who always lives ever matters.

* `p`: the parameters over time
* `B`, `hE`: the loss of a group, whose present values can be made equal (`B` implicit)
* `hN`: a further player who lives at both moments can make a difference

The result is that not all three demands hold. -/
theorem loss_not_three (p : LongPar) (hE : CanEqualise B)
    (hN : ¬ CountsNot (true, true) B (true, true)) :
    ¬ (AxiomLossAbsent p B ∧ AxiomLossDeath p B ∧ AxiomLossOwn p B) := by
  rw [loss_absent_iff, loss_death_iff, loss_own_iff p hE]
  rintro ⟨ha, hd, ho⟩
  exact hN ((ho true).symm.not ((hd false).symm.not ha))

end Births

end SafeAgents

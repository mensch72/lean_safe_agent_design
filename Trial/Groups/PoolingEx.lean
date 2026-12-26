import Trial.Groups.Pooling
import Trial.Levels.Entity

/-!
# Trial: Two members and one coin: what pooled information adds, with exact numbers

Two members of a group choose a side each.  A fair coin is drawn first, and only the first member
sees it.  The goal is that both choose the side of the coin.  The form is `CoinExample.fine` of
`Trial/Levels/Entity.lean`, without and with a message of the first member before the choices.  All
numbers are exact fractions.

* Without the message: a pooled strategy reaches the goal for sure (`pooled_value`), and every tuple
  of policies reaches it with probability at most 1/2 (`tuple_value_le`).
* With the message: the tuple in which the first member tells the coin reaches the goal for sure
  (`tuple_value_msg`).
* `exists_tuple_of_report`: with the message, **every** pooled strategy in which the first member
  tells the coin and then chooses a side as a function of the coin has the path law of a tuple.
  This is `exists_tuple_of_settled` for the states that such a strategy meets.
* `pooling_adds_strategies`: in both forms pooling adds strategies, since the second member never
  sees the side that the first one chose.  With the message it adds no probability of the goal.  So
  the characterisation `pooling_adds_nothing_iff` is about strategies; for one goal, its condition
  is sufficient and not necessary.

**Status**: for review.  No `sorry`.
-/

namespace SafeAgents.Groups

open CoinExample

/-- **The probability of the goal**: the probability under the path law from the start that both
members have chosen the side of the coin at the end.

* `msg`: whether the first member sends a message before the choices
* `σ`: the state policy of all movers

The result is a rational number. -/
def value (msg : Bool) (σ : StatePolicy sig St ℚ) : ℚ :=
  ((fine msg).pathLawFrom σ .start).expect fun h => win (EventGameForm.endState .start h)

/-- the state policy in which the two members follow the joint policy `jointMatch`, which reads both
members' information states: both choose the side of the coin.  It has no parameters. -/
def pooledMatch : StatePolicy sig St ℚ :=
  (base false).updateGroup grp ((fine false).liftInfo grp jointMatch)

/-- **Without the message a pooled strategy reaches the goal for sure.**  It has no parameters. -/
theorem pooled_value : value false pooledMatch = 1 := by decide +kernel

/-- **With the message a tuple reaches the goal for sure**: the first member tells the coin and both
choose its side.  It has no parameters. -/
theorem tuple_value_msg : value true (pol true profTell) = 1 := by decide +kernel

/-! ### Without the message every tuple reaches the goal with probability at most 1/2 -/

/-- the mean over the histories from a state at which one draw is made for sure.

* `S`, `X`, `D`: the signature, the states and the laws of waiting times of `G`
* `G`: the game form, with rational weights
* `σ`: the state policy
* `n`: the fuel after this move
* `x`: the state
* `p`: the draw, an event type and a pre-event state
* `hp`: the hypothesis that `p` is drawn at `x` for sure
* `F`: the function of the history

The result is the equation with the means over the action, the landing state and the rest of the
history. -/
theorem expect_pathLaw_of_pure {S : GameSig} {X D : Type} (G : EventGameForm S X ℚ D)
    (σ : StatePolicy S X ℚ) (n : ℕ) (x : X) (p : S.E × X) (hp : G.pre x = FinDist.pure p)
    (F : List (Move S X) → ℚ) :
    (G.pathLaw σ (n + 1) x).expect F = (σ p.1 p.2).expect fun a =>
      (G.land p.1 p.2 a).expect fun x' => (G.pathLaw σ n x').expect fun h =>
        F (⟨x, p.1, p.2, a, x'⟩ :: h) := by
  have ht : G.isTerminal x = false := by
    rw [EventGameForm.isTerminal, hp]
    rfl
  simp only [EventGameForm.pathLaw, ht, Bool.false_eq_true, ↓reduceIte, EventGameForm.moveLaw,
    FinDist.expect_bind, FinDist.expect_map, hp, FinDist.expect_pure]

/-- a probability on the two sides is a number `p`, the probability of the side `true`.

* `d`: the law of actions
* `hd`: the hypothesis that `d` is a probability
* `hm`: the hypothesis that `d` gives a non-zero weight to sides only

The result: there is `p` in `[0, 1]` with `E_d f = p f(side true) + (1 − p) f(side false)` for every
function `f` of the action. -/
theorem two_sides {d : FinDist ℚ Act} (hd : d.IsProb) (hm : ∀ a, d.Charges a → ∃ b, a = .side b) :
    ∃ p : ℚ, 0 ≤ p ∧ p ≤ 1 ∧
      ∀ f : Act → ℚ, d.expect f = p * f (.side true) + (1 - p) * f (.side false) := by
  have key : ∀ f : Act → ℚ, d.expect f =
      d.expect (ind true) * f (.side true) + d.expect (ind false) * f (.side false) := by
    intro f
    have h1 : d.expect f
        = d.expect fun a => f (.side true) * ind true a + f (.side false) * ind false a :=
      FinDist.expect_congr _ _ _ fun q hq hq0 => by
        obtain ⟨b, hb⟩ := hm q.1 ⟨q.2, hq, hq0⟩
        rw [hb]
        cases b <;> simp [ind]
    rw [h1, FinDist.expect_add_fun]
    simp only [FinDist.expect, smul_eq_mul, ← List.sum_map_mul_right]
    congr 1 <;> congr 1 <;> refine List.map_congr_left fun q _ => ?_ <;> ring
  have h0 : ∀ b, 0 ≤ d.expect (ind b) := fun b => List.sum_nonneg fun z hz => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hz
    refine smul_nonneg (hd.1 q hq) ?_
    unfold ind
    split_ifs <;> norm_num
  have hsum : d.expect (ind true) + d.expect (ind false) = 1 := by
    have h := key fun _ => 1
    rw [← FinDist.mass_eq_expect, hd.2] at h
    linarith
  refine ⟨d.expect (ind true), h0 true, by linarith [h0 false], fun f => ?_⟩
  rw [key f, ← hsum]
  ring

/-- **Without the message every tuple reaches the goal with probability at most 1/2**, whether the
members randomise or not: the second member's law of actions does not depend on the coin.  The bound
is attained (`CoinExample.noMsg_max`).

* `σ`: the state policy of all movers
* `hσ`: the hypothesis that it is a policy at the draws
* `hr`: the hypothesis that each member reads its own information state

The result is the inequality. -/
theorem tuple_value_le (σ : StatePolicy sig St ℚ) (hσ : σ.IsPolicyAtDraws (fine false))
    (hr : ReadsOwn (fine false) grp σ) : value false σ ≤ 1 / 2 := by
  have side_mem : ∀ e, (e = Ev.side1 ∨ e = Ev.side2) → ∀ y a, (σ e y).Charges a →
      ∃ b, a = Act.side b := by
    intro e he y a ha
    have hm : a ∈ ([.side true, .side false] : List Act) := by
      have := hσ.onMenu e y a ha
      rcases he with rfl | rfl <;> exact this
    rcases List.mem_cons.1 hm with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, List.mem_singleton.1 h⟩
  -- the first member's laws at the two sides of the coin, the second member's law
  obtain ⟨p, hp0, hp1, hp⟩ := two_sides (hσ.prob (.coin true) (.side1, .coin true)
    (FinDist.charges_pure _) (by decide)) (side_mem _ (.inl rfl) _)
  obtain ⟨q, hq0, hq1, hq⟩ := two_sides (hσ.prob (.coin false) (.side1, .coin false)
    (FinDist.charges_pure _) (by decide)) (side_mem _ (.inl rfl) _)
  obtain ⟨r, hr0, hr1, hr2⟩ := two_sides (hσ.prob (.chose true none true)
    (.side2, .chose true none true) (FinDist.charges_pure _) (by decide)) (side_mem _ (.inr rfl) _)
  have hsame : ∀ c a, σ .side2 (.chose c none a) = σ .side2 (.chose true none true) :=
    fun c a => hr .side2 (by decide) _ _ rfl
  -- the last move
  have h2 : ∀ c a (pre : List (Move sig St)),
      (((fine false).pathLaw σ 2 (.chose c none a)).expect fun h =>
        win (EventGameForm.endState .start (pre ++ h)))
        = r * win (.fin c a true) + (1 - r) * win (.fin c a false) := by
    intro c a pre
    rw [expect_pathLaw_of_pure (fine false) σ 1 _ (.side2, .chose c none a) rfl]
    refine (congrArg (fun d : FinDist ℚ Act => d.expect _) (hsame c a)).trans ((hr2 _).trans ?_)
    have hf : ∀ b, (((fine false).land .side2 (.chose c none a) (.side b)).expect fun x' =>
        ((fine false).pathLaw σ 1 x').expect fun h => win (EventGameForm.endState .start
          (pre ++ ⟨.chose c none a, .side2, .chose c none a, .side b, x'⟩ :: h)))
        = win (.fin c a b) := by
      intro b
      refine (FinDist.expect_pure (St.fin c a b) _).trans ((FinDist.expect_pure _ _).trans ?_)
      simp [EventGameForm.endState]
    exact congrArg₂ (· + ·) (congrArg (r * ·) (hf true)) (congrArg ((1 - r) * ·) (hf false))
  -- the first member's move
  have h1 : ∀ c (pre : List (Move sig St)),
      (((fine false).pathLaw σ 3 (.coin c)).expect fun h =>
        win (EventGameForm.endState .start (pre ++ h)))
        = (σ .side1 (.coin c)).expect fun a => match a with
          | .side a => r * win (.fin c a true) + (1 - r) * win (.fin c a false)
          | _ => 0 := by
    intro c pre
    rw [expect_pathLaw_of_pure (fine false) σ 2 _ (.side1, .coin c) rfl]
    congr 1
    funext a
    cases a with
    | side a =>
      refine (FinDist.expect_pure (St.chose c none a) _).trans ?_
      have := h2 c a (pre ++ [⟨.coin c, .side1, .coin c, .side a, .chose c none a⟩])
      simpa only [List.append_assoc, List.singleton_append] using this
    | silent => rfl
    | go => rfl
  -- the draw of the coin
  have hdraw : ∀ f : Act → ℚ, (σ .draw .start).expect f = f .go := by
    intro f
    have hd := hσ.prob .start (.draw, .start) (FinDist.charges_pure _) (by decide)
    have h3 : (σ .draw .start).expect f = (σ .draw .start).expect fun _ => f .go :=
      FinDist.expect_congr _ _ _ fun z hz hz0 => by
        have hm : z.1 ∈ ([.go] : List Act) := hσ.onMenu .draw .start z.1 ⟨z.2, hz, hz0⟩
        rw [List.mem_singleton.1 hm]
    rw [h3]
    have h4 : (σ .draw .start).expect (fun _ => f .go) = (σ .draw .start).mass * f .go := by
      simp only [FinDist.expect, FinDist.mass, smul_eq_mul, List.sum_map_mul_right]
    rw [h4, hd.2, one_mul]
  have hv : value false σ = 1 / 2 * (p * r) + 1 / 2 * ((1 - q) * (1 - r)) := by
    unfold value
    show ((fine false).pathLaw σ 4 .start).expect _ = _
    rw [expect_pathLaw_of_pure (fine false) σ 3 _ (.draw, .start) rfl]
    refine (hdraw _).trans ?_
    have a1 := (h1 true [⟨.start, .draw, .start, .go, .coin true⟩]).trans (hp _)
    have a2 := (h1 false [⟨.start, .draw, .start, .go, .coin false⟩]).trans (hq _)
    refine (congrArg₂ (fun u v : ℚ => 1 / 2 * u + (1 / 2 * v + 0)) a1 a2).trans ?_
    simp [win]
  rw [hv]
  nlinarith [mul_nonneg hr0 (sub_nonneg.2 hp1), mul_nonneg (sub_nonneg.2 hr1) hq0]

/-! ### With the message -/

/-- **What the pooled strategies below never leave**: the message, once sent, names the coin, and
the first member's side, once chosen, is the function `s` of the coin.  Applied to a state (the
unnamed argument), the result is a proposition.

* `s`: the first member's side as a function of the coin -/
def Reported (s : Bool → Bool) : St → Prop
  | .told c m => m = some c
  | .chose c m a => m = some c ∧ a = s c
  | _ => True

/-- the draw at a state of the form with the message: the pre-event state is the state itself, and
the event type is a function of it.

* `x`: the state
* `e`: the event type
* `y`: the pre-event state
* `h`: the hypothesis that the draw `(e, y)` is charged at `x`

The result: `y = x`, and `x` is the start, a coin state, a state after the message or a state after
the first member's side, with the event type of this state. -/
theorem msg_draw {x : St} {e : Ev} {y : St} (h : ((fine true).pre x).Charges (e, y)) :
    y = x ∧ ((x = .start ∧ e = .draw) ∨ (∃ c, x = .coin c ∧ e = .tell) ∨
      (∃ c m, x = .told c m ∧ e = .side1) ∨ ∃ c m a, x = .chose c m a ∧ e = .side2) := by
  cases x with
  | start =>
    have h1 := FinDist.Charges.of_pure h
    exact ⟨congrArg Prod.snd h1, .inl ⟨rfl, congrArg Prod.fst h1⟩⟩
  | coin c =>
    have h1 := FinDist.Charges.of_pure h
    exact ⟨congrArg Prod.snd h1, .inr (.inl ⟨c, rfl, congrArg Prod.fst h1⟩)⟩
  | told c m =>
    have h1 := FinDist.Charges.of_pure h
    exact ⟨congrArg Prod.snd h1, .inr (.inr (.inl ⟨c, m, rfl, congrArg Prod.fst h1⟩))⟩
  | chose c m a =>
    have h1 := FinDist.Charges.of_pure h
    exact ⟨congrArg Prod.snd h1, .inr (.inr (.inr ⟨c, m, a, rfl, congrArg Prod.fst h1⟩))⟩
  | fin c a₁ a₂ =>
    obtain ⟨w, hw, -⟩ := h
    simp [fine, FinDist.zero] at hw

/-- **The message settles the information of the group**: at the draws from the states in
`Reported s`, the information state of the member who moves settles the information states of both.

* `s`: the first member's side as a function of the coin

The result is `OwnSettles` for the form with the message and the set `Reported s`. -/
theorem reported_settles (s : Bool → Bool) : OwnSettles (fine true) grp (Reported s) := by
  intro e he x x' y y' hx hx' h h' hi i _
  obtain ⟨rfl, hc⟩ := msg_draw h
  obtain ⟨rfl, hc'⟩ := msg_draw h'
  rcases hc with ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨c, m, rfl, rfl⟩ | ⟨c, m, a, rfl, rfl⟩
  · exact absurd he (by decide)
  all_goals
    rcases hc' with ⟨rfl, h2⟩ | ⟨c', rfl, h2⟩ | ⟨c', m', rfl, h2⟩ | ⟨c', m', a', rfl, h2⟩ <;>
      try exact absurd h2 (by decide)
  · have h4 : ((some c, none, none) : Info) = (some c', none, none) := hi
    have : c = c' := by simpa using h4
    rw [this]
  · have h4 : ((some c, some m, none) : Info) = (some c', some m', none) := hi
    have : c = c' ∧ m = m' := by simpa using h4
    rw [this.1, this.2]
  · have h4 : ((none, some m, none) : Info) = (none, some m', none) := hi
    have hm : m = m' := by simpa using h4
    obtain ⟨h1, h3⟩ := hx
    obtain ⟨h1', h3'⟩ := hx'
    have hcc : c = c' := by
      rw [h1, h1'] at hm
      exact Option.some.inj hm
    rw [h3, h3', hm, hcc]

/-- **With the message, telling is enough**: every pooled strategy in which the first member tells
the coin and then chooses the side `s` of the coin has the path law of a tuple of policies that each
read their owner's information state.

* `s`: the first member's side as a function of the coin
* `σ`: the pooled strategy, with chance's policy
* `hσ`: the hypothesis that it is a policy at the draws
* `hr`: the hypothesis that it reads the information states of the group
* `ht`: the hypothesis that the first member tells the coin
* `hs`: the hypothesis that the first member then chooses the side `s` of the coin

The result: a policy at the draws, in which each member reads its own information state, has the
path law of `σ` from the start, and hence the same probability of the goal. -/
theorem exists_tuple_of_report (s : Bool → Bool) (σ : StatePolicy sig St ℚ)
    (hσ : σ.IsPolicyAtDraws (fine true)) (hr : σ.ReadsInfo (fine true) grp)
    (ht : ∀ c, σ .tell (.coin c) = FinDist.pure (.side c))
    (hs : ∀ c, σ .side1 (.told c (some c)) = FinDist.pure (.side (s c))) :
    ∃ σ' : StatePolicy sig St ℚ, σ'.IsPolicyAtDraws (fine true) ∧ ReadsOwn (fine true) grp σ' ∧
      ((fine true).pathLawFrom σ' .start).toFinsupp
        = ((fine true).pathLawFrom σ .start).toFinsupp ∧ value true σ' = value true σ := by
  have hstay : Stays (fine true) σ (Reported s) := by
    intro x hx e y a x' h ha hl
    obtain ⟨rfl, hc⟩ := msg_draw h
    rcases hc with ⟨rfl, rfl⟩ | ⟨c, rfl, rfl⟩ | ⟨c, m, rfl, rfl⟩ | ⟨c, m, b, rfl, rfl⟩
    · cases a with
      | go =>
        obtain ⟨w, hw, -⟩ := hl
        simp only [fine, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
        rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> trivial
      | side b => obtain ⟨w, hw, -⟩ := hl; simp [fine, FinDist.zero] at hw
      | silent => obtain ⟨w, hw, -⟩ := hl; simp [fine, FinDist.zero] at hw
    · rw [ht c] at ha
      obtain rfl := FinDist.Charges.of_pure ha
      obtain rfl := FinDist.Charges.of_pure hl
      exact rfl
    · obtain rfl : m = some c := hx
      rw [hs c] at ha
      obtain rfl := FinDist.Charges.of_pure ha
      obtain rfl := FinDist.Charges.of_pure hl
      exact ⟨rfl, rfl⟩
    · cases a with
      | side d =>
        obtain rfl := FinDist.Charges.of_pure hl
        trivial
      | go => obtain ⟨w, hw, -⟩ := hl; simp [fine, FinDist.zero] at hw
      | silent => obtain ⟨w, hw, -⟩ := hl; simp [fine, FinDist.zero] at hw
  obtain ⟨σ', h1, h2, -, h4⟩ := exists_tuple_of_settled (reported_settles s) hσ hr hstay
  have h5 := h4 .start trivial
  refine ⟨σ', h1, h2, h5, ?_⟩
  unfold value
  rw [← FinDist.expect_toFinsupp, h5, FinDist.expect_toFinsupp]

/-- **In both forms pooling adds strategies**: the second member never learns which side the first
one chose, so a joint policy can react to it and a tuple cannot.

* `msg`: whether the first member sends a message before the choices

The result: some joint policy of the group is no tuple at the draws. -/
theorem pooling_adds_strategies (msg : Bool) :
    ¬ ∀ τ : InfoPolicy sig ℚ, τ.IsPolicyOn (fine msg) grp →
      τ.UncorrelatedAtDraws (fine msg) grp := by
  intro h0
  have h := (pooling_adds_nothing_iff (fine_wf msg) grp).1 h0
  have h1 := h .side2 (by decide) (.chose true none true) (.chose true none false)
    (.chose true none true) (.chose true none false) (FinDist.charges_pure _)
    (FinDist.charges_pure _) (by show 2 ≤ 2; exact le_refl 2) rfl .m1 (by decide)
  have h2 : ((some true, some none, some true) : Info) = (some true, some none, some false) := h1
  exact absurd h2 (by decide)

end SafeAgents.Groups

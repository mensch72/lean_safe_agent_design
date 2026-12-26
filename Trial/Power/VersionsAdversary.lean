import SafeAgents.Power.WholeLowHier
import SafeAgents.Rules.HierPlay

/-!
# The worst that people may do for long-term power

Long-term power is defined for the play that is expected if people follow their usual behaviour.
This file reads it for the worst that they may do, and for the best. A list says what people may do
in each situation (`PeopleMay`). How they behave may depend on all that has happened (`Conduct`).
The power of all in each situation and the policy of the robot are given and stay the same.

* **`worstLow`**: the greatest value `V_L` is found move by move backwards. In each situation one
  takes the act after which the present part and the discounted later value add up to the most.
* **`lowPlay_le_worst`**, **`exists_worst_conduct`**, **`isGreatest_worstLow`**: No behaviour gives
  more, however much it remembers, and some behaviour that reads only the present situation gives as
  much. So the worst case needs no memory.

`Trial/Power/VersionsAdversaryHier.lean` reads this on the scale of long-term power, treats people
who steer towards keeping their power, and applies it to a hierarchy of models.

What people may do is given for each situation with the robot's policy worked in. An act of the
people that answers the robot's present action is a rule with an answer for each action.
-/

namespace SafeAgents

open Responsibility

namespace WholeLow

variable {S C D : Type}

/-! ### What people may do, and what is read from the play -/

/-- **what people may do in each situation, and what follows.**

* `S`: the situations
* `C`: what people can do in one move
* `D`: the durations of moves

The structure has four fields. -/
structure PeopleMay (S C D : Type) where
  /-- a rank of the situations, for example the greatest number of moves left -/
  rank : S → ℕ
  /-- the situations in which the play ends -/
  ends : S → Prop
  /-- what people may do in each situation -/
  may : S → List C
  /-- the law of the duration of the move and of the next situation, for each act of the people;
  the robot's policy is worked in -/
  law : S → C → Meas ℝ (D × S)

/-- **the laws of the data**: people can do something in each situation before the end, what follows
is a probability law, and each move leads to a situation of lower rank.

* `S`, `C`, `D`: the situations, what people can do in one move, the durations (implicit)
* `G`: what people may do

The result is a proposition. -/
structure PeopleMay.Ok (G : PeopleMay S C D) : Prop where
  /-- people can do something -/
  ne_nil : ∀ s, ¬ G.ends s → G.may s ≠ []
  /-- what follows is a probability law -/
  prob : ∀ s, ¬ G.ends s → ∀ c ∈ G.may s, Meas.IsProb (G.law s c)
  /-- each move lowers the rank -/
  down : ∀ s, ¬ G.ends s → ∀ c ∈ G.may s, ∀ m ∈ (G.law s c).support, G.rank m.2 < G.rank s

/-- **how people behave**: for each course so far and each present situation a chance for each act.
The course is the list of all earlier situations, with what people did there and how long the move
took, the latest first.

* `S`, `C`, `D`: the situations, what people can do in one move, the durations

The result is a type. -/
abbrev Conduct (S C D : Type) := List (S × C × D) → S → Meas ℝ C

/-- **people do only what they may.**

* `S`, `C`, `D`: the situations, what people can do in one move, the durations (implicit)
* `G`: what people may do
* `ν`: how people behave

The result is a proposition: before the end the chances of the acts add up to 1, and only acts from
the list have a chance. -/
def PeopleMay.Allows (G : PeopleMay S C D) (ν : Conduct S C D) : Prop :=
  ∀ past s, ¬ G.ends s → Meas.IsProb (ν past s) ∧ ∀ c ∈ (ν past s).support, c ∈ G.may s

/-- **what is read from the play.** For the metric of the note, with the power of all `P`, the
exponent `η` and the discount factor `γ`, these are `2^(−η P(s))`, `κ (1 − γ(d))`, `γ(d)` and the
value `V_L` at the end.

* `S`, `D`: the situations; the durations

The structure has four fields. -/
structure LowRead (S D : Type) where
  /-- what the present power of all counts in each situation -/
  low : S → ℝ
  /-- the weight of a stay of each length -/
  stay : D → ℝ
  /-- how much what comes after a move of each length counts -/
  disc : D → ℝ
  /-- the value at the end of the play -/
  edge : S → ℝ

/-- the value of an act: what the present stay counts, and the discounted value of what comes after.

* `S`, `C`, `D`: the situations, what people can do in one move, the durations (implicit)
* `G`: what people may do
* `N`: what is read from the play
* `v`: the value of each later situation, after a move of a given length
* `s`: the present situation
* `c`: the act

The result is the mean over the move. -/
noncomputable def PeopleMay.after (G : PeopleMay S C D) (N : LowRead S D) (v : D → S → ℝ) (s : S)
    (c : C) : ℝ :=
  Meas.expect (G.law s c) fun m => N.low s * N.stay m.1 + N.disc m.1 * v m.1 m.2

open Classical in
/-- **the value `V_L` if people behave in a given way**, which may depend on the past.

* `S`, `C`, `D`: the situations, what people can do in one move, the durations (implicit)
* `G`: what people may do
* `N`: what is read from the play
* `ν`: how people behave

The result is a number for each present situation and each course before it. -/
noncomputable def lowPlay (G : PeopleMay S C D) (N : LowRead S D) (ν : Conduct S C D) :
    S → List (S × C × D) → ℝ :=
  rankFix G.rank (fun s v past => if G.ends s then N.edge s else
    Meas.expect (ν past s) fun c => G.after N (fun d s' =>
      if G.rank s' < G.rank s then v s' ((s, c, d) :: past) else 0) s c) fun _ _ => 0

open Classical in
/-- **the greatest value `V_L`, found move by move backwards.**

* `S`, `C`, `D`: the situations, what people can do in one move, the durations (implicit)
* `G`: what people may do
* `N`: what is read from the play

The result is a number for each situation: the value at the end, and before it the greatest value
of an act. -/
noncomputable def worstLow (G : PeopleMay S C D) (N : LowRead S D) : S → ℝ :=
  rankFix G.rank (fun s v => if G.ends s then N.edge s else
    lmax (G.after N (fun _ s' => if G.rank s' < G.rank s then v s' else 0) s) (G.may s)) fun _ => 0

variable {G : PeopleMay S C D} {N : LowRead S D}

/-! ### The defining equations -/

/-- the value of an act reads only situations of lower rank.

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `hG`: the laws of the data
* `s`: the present situation (implicit)
* `hs`: it is not an end
* `c`: an act (implicit)
* `hc`: it is from the list
* `v`, `w`: two values for later situations (implicit)
* `h`: they are equal at lower ranks

The result is the equation of the two values of the act. -/
theorem PeopleMay.Ok.after_congr (hG : G.Ok) {s : S} (hs : ¬ G.ends s) {c : C}
    (hc : c ∈ G.may s) {v w : D → S → ℝ} (h : ∀ d s', G.rank s' < G.rank s → v d s' = w d s') :
    G.after N v s c = G.after N w s c :=
  Meas.expect_congr fun m hm => by rw [h m.1 m.2 (hG.down s hs c hc m hm)]

/-- the value of an act grows with the values of the later situations.

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `hG`: the laws of the data
* `hd`: no discount factor is negative
* `s`: the present situation (implicit)
* `hs`: it is not an end
* `c`: an act (implicit)
* `hc`: it is from the list
* `v`, `w`: two values for later situations (implicit)
* `h`: `v ≤ w` at lower ranks

The result is the inequality of the two values of the act. -/
theorem PeopleMay.Ok.after_mono (hG : G.Ok) (hd : ∀ d, 0 ≤ N.disc d) {s : S} (hs : ¬ G.ends s)
    {c : C} (hc : c ∈ G.may s) {v w : D → S → ℝ}
    (h : ∀ d s', G.rank s' < G.rank s → v d s' ≤ w d s') :
    G.after N v s c ≤ G.after N w s c :=
  Meas.expect_mono (hG.prob s hs c hc).1 fun m hm =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (h m.1 m.2 (hG.down s hs c hc m hm)) (hd m.1))

/-- at the end the value is the one that is given there.

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `ν`: how people behave
* `s`: the situation (implicit)
* `hs`: it is an end
* `past`: the course before it

The result is the equation. -/
theorem lowPlay_end (ν : Conduct S C D) {s : S} (hs : G.ends s) (past : List (S × C × D)) :
    lowPlay G N ν s past = N.edge s := by
  classical
  show (if G.ends s then _ else _) = _
  exact ite_eq_left hs

/-- **before the end the value is the mean over the acts and over the move.**

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `hG`: the laws of the data
* `ν`: how people behave (implicit)
* `hν`: they behave only as they may
* `s`: the situation (implicit)
* `hs`: it is not an end
* `past`: the course before it

The result is the equation. -/
theorem lowPlay_move (hG : G.Ok) {ν : Conduct S C D} (hν : G.Allows ν) {s : S} (hs : ¬ G.ends s)
    (past : List (S × C × D)) :
    lowPlay G N ν s past = Meas.expect (ν past s) fun c =>
      G.after N (fun d s' => lowPlay G N ν s' ((s, c, d) :: past)) s c := by
  classical
  have h := congrFun (rankFix_eq (rank := G.rank)
    (F := fun s (v : S → List (S × C × D) → ℝ) past => if G.ends s then N.edge s else
      Meas.expect (ν past s) fun c => G.after N (fun d s' =>
        if G.rank s' < G.rank s then v s' ((s, c, d) :: past) else 0) s c)
    (fun s v v' h => funext fun past => by
      have h1 : ∀ s' past', (if G.rank s' < G.rank s then v s' past' else 0)
          = if G.rank s' < G.rank s then v' s' past' else 0 := fun s' past' => by
        by_cases h' : G.rank s' < G.rank s
        · simp only [h', ite_true, h s' h']
        · simp only [h', ite_false]
      simp only [h1]) (fun _ _ => 0) s) past
  refine h.trans ((ite_eq_right hs).trans (Meas.expect_congr fun c hc => ?_))
  exact hG.after_congr hs ((hν past s hs).2 c hc) fun d s' h' => ite_eq_left h'

/-- at the end the greatest value is the one that is given there.

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `s`: the situation (implicit)
* `hs`: it is an end

The result is the equation. -/
theorem worstLow_end {s : S} (hs : G.ends s) : worstLow G N s = N.edge s := by
  classical
  show (if G.ends s then _ else _) = _
  exact ite_eq_left hs

/-- **before the end it is the greatest value of an act.**

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `hG`: the laws of the data
* `s`: the situation (implicit)
* `hs`: it is not an end

The result is the equation. -/
theorem worstLow_move (hG : G.Ok) {s : S} (hs : ¬ G.ends s) :
    worstLow G N s = lmax (G.after N (fun _ => worstLow G N) s) (G.may s) := by
  classical
  have h := rankFix_eq (rank := G.rank) (F := fun s (v : S → ℝ) => if G.ends s then N.edge s else
    lmax (G.after N (fun _ s' => if G.rank s' < G.rank s then v s' else 0) s) (G.may s))
    (fun s v v' h => by
      have h1 : ∀ s', (if G.rank s' < G.rank s then v s' else 0)
          = if G.rank s' < G.rank s then v' s' else 0 := fun s' => by
        by_cases h' : G.rank s' < G.rank s
        · simp only [h', ite_true, h s' h']
        · simp only [h', ite_false]
      simp only [h1]) (fun _ => 0) s
  refine h.trans ((ite_eq_right hs).trans (lmax_congr _ fun c hc => ?_))
  exact hG.after_congr hs hc fun d s' h' => ite_eq_left h'

/-! ### The worst case needs no memory -/

/-- **no behaviour gives more than the value that is found backwards**, however much it remembers.

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `hG`: the laws of the data
* `hd`: no discount factor is negative
* `ν`: how people behave (implicit)
* `hν`: they behave only as they may
* `s`, `past`: the situation, and what has happened before

The result is the inequality for each situation and each course before it. -/
theorem lowPlay_le_worst (hG : G.Ok) (hd : ∀ d, 0 ≤ N.disc d) {ν : Conduct S C D}
    (hν : G.Allows ν) : ∀ s past, lowPlay G N ν s past ≤ worstLow G N s := by
  intro s
  induction h : G.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro past
    by_cases hs : G.ends s
    · rw [lowPlay_end ν hs, worstLow_end hs]
    · rw [lowPlay_move hG hν hs, worstLow_move hG hs]
      obtain ⟨h1, h2⟩ := hν past s hs
      calc _ ≤ Meas.expect (ν past s) fun _ =>
            lmax (G.after N (fun _ => worstLow G N) s) (G.may s) :=
            Meas.expect_mono h1.1 fun c hc => (hG.after_mono hd hs (h2 c hc) fun d s' h' =>
              ih _ (h ▸ h') s' rfl _).trans (le_lmax _ (h2 c hc))
        _ = _ := by rw [expect_const, h1.2, one_mul]

/-- **people who do in each situation what a rule says**, whatever has happened before.

* `S`, `C`, `D`: the situations, what people can do in one move, the durations (implicit)
* `x`: the rule: an act for each situation

The result is a behaviour. -/
noncomputable def always (x : S → C) : Conduct S C D := fun _ s => Meas.pure (x s)

/-- a rule that takes its acts from the lists is a behaviour that people may show.

* `S`, `C`, `D`, `G`: the situations, what people can do in one move, the durations, what people may
  do (implicit)
* `x`: the rule (implicit)
* `hx`: before the end its act is in the list

The result is the property. -/
theorem allows_always {x : S → C} (hx : ∀ s, ¬ G.ends s → x s ∈ G.may s) :
    G.Allows (always x) := fun _ s hs =>
  ⟨Meas.isProb_pure _, fun c hc => by
    have h : c = x s := by
      by_contra h
      exact Finsupp.mem_support_iff.1 hc (Finsupp.single_eq_of_ne h)
    exact h ▸ hx s hs⟩

/-- the value for people who follow a rule.

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `hG`: the laws of the data
* `x`: the rule (implicit)
* `hx`: before the end its act is in the list
* `s`: the situation (implicit)
* `hs`: it is not an end
* `past`: the course before it

The result is the equation: the value of the act of the rule. -/
theorem lowPlay_always (hG : G.Ok) {x : S → C} (hx : ∀ s, ¬ G.ends s → x s ∈ G.may s) {s : S}
    (hs : ¬ G.ends s) (past : List (S × C × D)) :
    lowPlay G N (always x) s past
      = G.after N (fun d s' => lowPlay G N (always x) s' ((s, x s, d) :: past)) s (x s) := by
  rw [lowPlay_move hG (allows_always hx) hs]
  exact Meas.expect_pure _ _

/-- **some behaviour that reads only the present situation gives the greatest value**, in every
situation and after every course.

* `S`, `C`, `D`, `G`: the situations, what people can do in one move, the durations, what people may
  do (implicit)
* `[Nonempty C]`: there is some act
* `N`: what is read from the play
* `hG`: the laws of the data

The result says: there is such a rule with acts from the lists. -/
theorem exists_worst_conduct [Nonempty C] (N : LowRead S D) (hG : G.Ok) :
    ∃ x : S → C, (∀ s, ¬ G.ends s → x s ∈ G.may s) ∧
      ∀ s past, lowPlay G N (always x) s past = worstLow G N s := by
  classical
  have h1 : ∀ s, ∃ c, ¬ G.ends s → c ∈ G.may s ∧
      lmax (G.after N (fun _ => worstLow G N) s) (G.may s)
        = G.after N (fun _ => worstLow G N) s c := fun s => by
    by_cases hs : G.ends s
    · exact ⟨Classical.arbitrary C, fun h => absurd hs h⟩
    · obtain ⟨c, hc, h⟩ := exists_lmax_eq (G.after N (fun _ => worstLow G N) s) (hG.ne_nil s hs)
      exact ⟨c, fun _ => ⟨hc, h⟩⟩
  choose x hx using h1
  have hx' : ∀ s, ¬ G.ends s → x s ∈ G.may s := fun s hs => (hx s hs).1
  refine ⟨x, hx', fun s => ?_⟩
  induction h : G.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro past
    by_cases hs : G.ends s
    · rw [lowPlay_end _ hs, worstLow_end hs]
    · rw [lowPlay_always hG hx' hs, worstLow_move hG hs, (hx s hs).2]
      exact hG.after_congr hs (hx' s hs) fun d s' h' => ih _ (h ▸ h') s' rfl _

/-- **the greatest value `V_L` over all that people may do** is the one that is found move by move
backwards.

* `S`, `C`, `D`, `G`: the situations, what people can do in one move, the durations, what people may
  do (implicit)
* `[Nonempty C]`: there is some act
* `N`: what is read from the play (implicit)
* `hG`: the laws of the data
* `hd`: no discount factor is negative
* `s`: the present situation
* `past`: the course before it

The result says that `worstLow` is the greatest element of the set of the values of all behaviours
that people may show. -/
theorem isGreatest_worstLow [Nonempty C] (hG : G.Ok) (hd : ∀ d, 0 ≤ N.disc d) (s : S)
    (past : List (S × C × D)) :
    IsGreatest {v | ∃ ν, G.Allows ν ∧ v = lowPlay G N ν s past} (worstLow G N s) := by
  obtain ⟨x, hx, h⟩ := exists_worst_conduct N hG
  exact ⟨⟨always x, allows_always hx, (h s past).symm⟩,
    fun v ⟨ν, hν, hv⟩ => hv ▸ lowPlay_le_worst hG hd hν s past⟩

end WholeLow

end SafeAgents

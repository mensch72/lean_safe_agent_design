import SafeAgents.Analyst.MisspecCount
import SafeAgents.Levels.Hierarchy

/-!
# Interpretation maps compose, and their errors add (plan task 8.2)

Between reality and an AI player's model there may be further levels, for example a coarse level
of the analyst.  Each step is an interpretation map; this file composes them.

* **The composition** `InterpMap.comp` commutes if both maps do (`CommutesOpen.comp`,
  `Commutes.comp`).
* **The numbers of misspecification add**: `misPre_comp_le`, `misLand_comp_le`.  The reasons are
  the triangle inequality for the total variation distance and that no map of the points raises it
  (`FinDist.tv_triangle`, `FinDist.tv_map_le`).
* **The bounds hold through several levels**: `Comparable.comp`, `Comparable.near_comp`, and with
  them every bound of `SafeAgents/Analyst/Misspec.lean` and `MisspecCount.lean` for the composed map
  with the sum of the tolerances; stated for a capability and for the power count
  (`Comparable.gac_error_le_comp`, `Comparable.capCount_error_le_comp`).  At equal numbers of events
  this bound is at most the sum of the bounds of the two maps (`errBound_add_le`).
* **A lumped level is an interpretation map**: if fine states of one cell have the same draws,
  landings and flags, the map to the cells commutes with `EventGameForm.lumpForm` of
  `SafeAgents/Levels/Hierarchy.lean` (`lumpMap_commutesOpen`).

`K` always names the scalars.
-/

namespace SafeAgents

section Dist

variable {K α β : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- tolerances add along a chain of laws

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `h`, `h'`: `FinDist.Near ε d d'`; `FinDist.Near ε' d' d''`
* `K`, `α`: the scalars, a linearly ordered field, and the points
* `ε`, `ε'`: the two tolerances
* `d`, `d'`, `d''`: the laws, with `h`: `d` is `ε`-near `d'`, and `h'`: `d'` is `ε'`-near `d''`

The result is that `d` is `(ε + ε')`-near `d''`. -/
theorem FinDist.Near.trans {ε ε' : K} {d d' d'' : FinDist K α} (h : FinDist.Near ε d d')
    (h' : FinDist.Near ε' d' d'') : FinDist.Near (ε + ε') d d'' := by
  intro R f hR hf
  rw [add_mul]
  exact (abs_sub_le _ (d'.expect f) _).trans (add_le_add (h R f hR hf) (h' R f hR hf))

omit [IsStrictOrderedRing K] in
/-- a map of the points keeps a tolerance

* `[Field K]`, `[LinearOrder K]`: `K` is a field; `K` is linearly ordered
* `h`: `FinDist.Near ε d d'`
* `K`, `α`, `β`: the scalars, a linearly ordered field, and the points of the two sides
* `p`: the map
* `ε`: the tolerance
* `d`, `d'`: the laws, with `h`: they are `ε`-near

The result is that the images are `ε`-near. -/
theorem FinDist.Near.map (p : α → β) {ε : K} {d d' : FinDist K α} (h : FinDist.Near ε d d') :
    FinDist.Near ε (d.map p) (d'.map p) := by
  intro R f hR hf
  rw [FinDist.expect_map, FinDist.expect_map]
  exact h R _ hR fun a => hf (p a)

/-- the total variation distance as a sum over any finite set that contains the points

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq α]`: `K` is a field; `K`
  is linearly ordered; sums and products in `K` respect the order strictly; equality in `α` can be
  decided
* `hs`: `∀ a ∈ d.points ++ d'.points, a ∈ s`
* `K`, `α`: the scalars, a linearly ordered field, and the points; `[DecidableEq α]`
* `d`, `d'`: the laws
* `s`: the finite set, with `hs`: it contains all listed points

The result is an equality in `K`. -/
theorem FinDist.tv_eq_sum [DecidableEq α] (d d' : FinDist K α) (s : Finset α)
    (hs : ∀ a ∈ d.points ++ d'.points, a ∈ s) :
    d.tv d' = (∑ a ∈ s, |d.weight a - d'.weight a|) / 2 := by
  unfold tv
  congr 1
  refine Finset.sum_subset (fun a ha => hs a (List.mem_toFinset.1 ha)) fun a _ ha => ?_
  have h : a ∉ d.points ++ d'.points := fun h => ha (List.mem_toFinset.2 h)
  rw [List.mem_append, not_or] at h
  rw [d.weight_eq_zero_of_not_mem_points a h.1, d'.weight_eq_zero_of_not_mem_points a h.2,
    sub_zero, abs_zero]

/-- **the triangle inequality** of the total variation distance

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq α]`: `K` is a field; `K`
  is linearly ordered; sums and products in `K` respect the order strictly; equality in `α` can be
  decided
* `K`, `α`: the scalars, a linearly ordered field, and the points; `[DecidableEq α]`
* `d`, `d'`, `d''`: the laws

The result is `d.tv d'' ≤ d.tv d' + d'.tv d''`. -/
theorem FinDist.tv_triangle [DecidableEq α] (d d' d'' : FinDist K α) :
    d.tv d'' ≤ d.tv d' + d'.tv d'' := by
  have hs : ∀ a, a ∈ d.points ∨ a ∈ d'.points ∨ a ∈ d''.points →
      a ∈ (d.points ++ (d'.points ++ d''.points)).toFinset := fun a h => by simpa using h
  rw [tv_eq_sum d d'' _ fun a h => hs a (by simp at h; tauto),
    tv_eq_sum d d' _ fun a h => hs a (by simp at h; tauto),
    tv_eq_sum d' d'' _ fun a h => hs a (by simp at h; tauto), ← add_div,
    ← Finset.sum_add_distrib]
  gcongr
  exact abs_sub_le _ _ _

/-- **no map of the points raises the total variation distance**

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq α]`, `[DecidableEq β]`:
  `K` is a field; `K` is linearly ordered; sums and products in `K` respect the order strictly;
  equality in `α` can be decided; equality in `β` can be decided
* `K`, `α`, `β`: the scalars, a linearly ordered field, and the points of the two sides, with
  `[DecidableEq α]`, `[DecidableEq β]`
* `f`: the map
* `d`, `d'`: the laws

The result is `(d.map f).tv (d'.map f) ≤ d.tv d'`. -/
theorem FinDist.tv_map_le [DecidableEq α] [DecidableEq β] (f : α → β) (d d' : FinDist K α) :
    (d.map f).tv (d'.map f) ≤ d.tv d' := by
  set s : Finset α := (d.points ++ d'.points).toFinset with hs
  have hw : ∀ e : FinDist K α, (∀ a ∈ e.points, a ∈ s) → ∀ b,
      (e.map f).weight b = ∑ a ∈ s with f a = b, e.weight a := fun e he b => by
    rw [weight_eq_expect, expect_map, expect_eq_sum_weight e s he, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  have hp : ∀ a ∈ (d.map f).points ++ (d'.map f).points, a ∈ s.image f := by
    intro b hb
    simp only [points, map, List.map_map, List.mem_append, List.mem_map, Function.comp] at hb
    rw [Finset.mem_image]
    rcases hb with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨q.1, by simp [hs, points]; exact Or.inl ⟨_, hq⟩, rfl⟩
    · exact ⟨q.1, by simp [hs, points]; exact Or.inr ⟨_, hq⟩, rfl⟩
  rw [tv_eq_sum _ _ _ hp, tv_eq_sum d d' s fun a ha => List.mem_toFinset.2 ha,
    ← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image f) (g := f)
      fun a ha => Finset.mem_image_of_mem f ha]
  gcongr with b
  rw [hw d fun a ha => List.mem_toFinset.2 (List.mem_append_left _ ha),
    hw d' fun a ha => List.mem_toFinset.2 (List.mem_append_right _ ha), ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

/-- the bound for a sum of two tolerances is at most the sum of the two bounds

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `hq0`, `hq1`, `ha`, `hb`: `0 ≤ q`; `q ≤ 1`; `0 ≤ a`; `0 ≤ b`
* `hab`: `a + b ≤ 1`
* `K`: the scalars, a linearly ordered field
* `q`, `a`, `b`: the largest weight and the tolerances, with `hq0`, `hq1`: `q` in `[0, 1]`,
  `ha`, `hb`: the tolerances are not negative, `hab`: their sum is at most 1
* `n`: the number of events

The result is `errBound q (a + b) n ≤ errBound q a n + errBound q b n`. -/
theorem errBound_add_le {q a b : K} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) (n : ℕ) : errBound q (a + b) n ≤ errBound q a n + errBound q b n := by
  induction n with
  | zero => simp [errBound]
  | succ n ih =>
    have h1 := (errBound_mem hq0 hq1 ha (by linarith) n).1
    have h2 := (errBound_mem hq0 hq1 hb (by linarith) n).1
    have h3 := mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hab)
    rw [errBound, errBound, errBound, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hq0
    nlinarith [mul_nonneg hb h1, mul_nonneg ha h2]

end Dist

namespace InterpMap

variable {S S' S'' : GameSig} {X X' X'' K D : Type}

/-- **the composition of two interpretation maps**: first from reality to a level, then from that
level to the model.

* `S`, `S'`, `S''`, `X`, `X'`, `X''`: the signatures and the states of reality, of the level and
  of the model
* `ψ`: the map from the level to the model
* `φ`: the map from reality to the level

The result is the interpretation map from reality to the model. -/
def comp (ψ : InterpMap S' S'' X' X'') (φ : InterpMap S S' X X') : InterpMap S S'' X X'' :=
  ⟨ψ.st ∘ φ.st, ψ.E ∘ φ.E, ψ.A ∘ φ.A⟩

variable {φ : InterpMap S S' X X'} {ψ : InterpMap S' S'' X' X''} {G : EventGameForm S X K D}
  {G' : EventGameForm S' X' K D} {G'' : EventGameForm S'' X'' K D} {σ : StatePolicy S X K}
  {σ' : StatePolicy S' X' K} {σ'' : StatePolicy S'' X'' K}

/-- **maps that commute with the open dynamics compose**

* `K`, `D`: the scalars, a linearly ordered field; the laws of waiting times (implicit)
* `[Semiring K]`: `K` is a semiring
* `S`, `S'`, `S''`, `X`, `X'`, `X''`, `φ`, `ψ`: as in `comp`; `K`, `D`, `[Semiring K]`: the scalars
  and the laws of waiting times
* `G`, `G'`, `G''`: reality, the level and the model
* `h'`, `h`: `ψ` and `φ` commute

The result is that `ψ.comp φ` commutes. -/
theorem CommutesOpen.comp [Semiring K] (h' : ψ.CommutesOpen G' G'') (h : φ.CommutesOpen G G') :
    (ψ.comp φ).CommutesOpen G G'' where
  pre x := by
    refine (h'.pre (φ.st x)).trans ?_
    rw [h.pre, Meas.map_map]
    rfl
  land e y a := by
    refine (h'.land _ _ _).trans ?_
    rw [h.land, Meas.map_map]
    rfl
  term x := (h'.term _).trans (h.term x)
  wp e y := (h'.wp _ _).trans (h.wp e y)
  hold m := (h'.hold (φ.move m)).trans (h.hold m)

/-- **maps that commute with the closed dynamics compose**

* `S`, `S'`, `S''`, `X`, `X'`, `X''`, `K`, `D`, `[Semiring K]`, `φ`, `ψ`, `G`, `G'`, `G''`: as in
  `CommutesOpen.comp`
* `σ`, `σ'`, `σ''`: the policies in force in reality, at the level and in the model
* `h'`, `h`: `ψ` and `φ` commute

The result is that `ψ.comp φ` commutes. -/
theorem Commutes.comp [Semiring K] (h' : ψ.Commutes G' σ' G'' σ'') (h : φ.Commutes G σ G' σ') :
    (ψ.comp φ).Commutes G σ G'' σ'' where
  law x := by
    refine (h'.law (φ.st x)).trans ?_
    rw [h.law, Meas.map_map]
    rfl
  term x := (h'.term _).trans (h.term x)
  wp e y := (h'.wp _ _).trans (h.wp e y)

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the numbers per state add**

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X']`, `[DecidableEq
  X'']`: `K` is a field; `K` is linearly ordered; sums and products in `K` respect the order
  strictly; equality in `X'` can be decided; equality in `X''` can be decided
* `S`, `S'`, `S''`, `X`, `X'`, `X''`, `K`, `D`: as in `comp`, with a linearly ordered field `K`
  and `[DecidableEq X']`, `[DecidableEq X'']`
* `ψ`, `φ`, `G`, `G'`, `G''`: the maps, reality, the level and the model
* `x`: the state of reality

The result is that `misPre` of the composition is at most the sum of the two numbers. -/
theorem misPre_comp_le [DecidableEq X'] [DecidableEq X''] (ψ : InterpMap S' S'' X' X'')
    (φ : InterpMap S S' X X') (G : EventGameForm S X K D) (G' : EventGameForm S' X' K D)
    (G'' : EventGameForm S'' X'' K D) (x : X) :
    (ψ.comp φ).misPre G G'' x ≤ φ.misPre G G' x + ψ.misPre G' G'' (φ.st x) := by
  refine (FinDist.tv_triangle _ ((G'.pre (φ.st x)).map (Prod.map ψ.E ψ.st)) _).trans
    (add_le_add ?_ le_rfl)
  refine le_trans (le_of_eq ?_) (FinDist.tv_map_le (Prod.map ψ.E ψ.st) _ _)
  congr 1
  simp [FinDist.map, InterpMap.comp, Function.comp_def]

/-- **the numbers per move add**

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq X']`, `[DecidableEq
  X'']`: `K` is a field; `K` is linearly ordered; sums and products in `K` respect the order
  strictly; equality in `X'` can be decided; equality in `X''` can be decided
* `S`, `S'`, `S''`, `X`, `X'`, `X''`, `K`, `D`, `ψ`, `φ`, `G`, `G'`, `G''`: as in `misPre_comp_le`
* `e`, `y`, `a`: the event type, the state and the action, in reality

The result is that `misLand` of the composition is at most the sum of the two numbers. -/
theorem misLand_comp_le [DecidableEq X'] [DecidableEq X''] (ψ : InterpMap S' S'' X' X'')
    (φ : InterpMap S S' X X') (G : EventGameForm S X K D) (G' : EventGameForm S' X' K D)
    (G'' : EventGameForm S'' X'' K D) (e : S.E) (y : X) (a : S.A) :
    (ψ.comp φ).misLand G G'' e y a
      ≤ φ.misLand G G' e y a + ψ.misLand G' G'' (φ.E e) (φ.st y) (φ.A a) := by
  refine (FinDist.tv_triangle _ ((G'.land (φ.E e) (φ.st y) (φ.A a)).map ψ.st) _).trans
    (add_le_add ?_ le_rfl)
  refine le_trans (le_of_eq ?_) (FinDist.tv_map_le ψ.st _ _)
  congr 1
  simp [FinDist.map, InterpMap.comp, Function.comp_def]

/-- a map that commutes has the tolerance 0 at every state

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a field; `K` is linearly
  ordered; sums and products in `K` respect the order strictly
* `S`, `S'`, `X`, `X'`, `K`, `D`, `φ`, `G`, `G'`, `σ`, `σ'`: as in `Commutes`, with a linearly
  ordered field `K`
* `h`: the map commutes with the closed dynamics
* `x`: the state of reality

The result is that the image of the law of one move is `0`-near that of the model. -/
theorem Commutes.near_zero (h : φ.Commutes G σ G' σ') (x : X) :
    FinDist.Near 0 ((G.moveLaw σ x).map φ.move) (G'.moveLaw σ' (φ.st x)) := by
  intro R f _ _
  rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp, h.law, FinDist.toFinsupp_map]
  simp

namespace Comparable

variable [WaitWF D] {w : Move S X → K} {w' : Move S' X' → K} {w'' : Move S'' X'' → K} {q : K}

omit [IsStrictOrderedRing K] in
/-- **pairs of models that can be compared compose** (all hypotheses of the bounds but the
tolerance)

* `[Field K]`, `[LinearOrder K]`, `[WaitWF D]`: `K` is a field; `K` is linearly ordered; the laws of
  waits of `D`
* `q`: a number (implicit)
* `S`, `S'`, `S''`, `X`, `X'`, `X''`, `K`, `D`, `φ`, `ψ`, `G`, `G'`, `G''`, `σ`, `σ'`, `σ''`: as
  in `Commutes.comp`, with a linearly ordered field `K` and `[WaitWF D]`
* `w`, `w'`, `w''`: the weights, and `q`: their bound
* `h`, `h'`: reality with the level, and the level with the model, can be compared

The result is that reality and the model can be compared along `ψ.comp φ`. -/
theorem comp (h' : ψ.Comparable G' σ' w' G'' σ'' w'' q) (h : φ.Comparable G σ w G' σ' w' q) :
    (ψ.comp φ).Comparable G σ w G'' σ'' w'' q where
  wf := h.wf
  wf' := h'.wf'
  pol := h.pol
  pol' := h'.pol'
  term x := (h'.term _).trans (h.term x)
  wp e y := (h'.wp _ _).trans (h.wp e y)
  weight m := (h'.weight (φ.move m)).trans (h.weight m)
  range := h.range
  range' := h'.range'
  q_nonneg := h.q_nonneg
  q_le_one := h.q_le_one

/-- **the tolerances per event add**, wherever play goes on

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `ht`: `G.isTerminal x = false`
* `hn`: `∀ (x : X), G.isTerminal x = false → FinDist.Near ε₁ (FinDist.map φ.move (G.moveLaw σ x))
  (G'.moveLaw σ' (φ.st x))`
* `hn'`: `∀ (x : X'), G'.isTerminal x = false → FinDist.Near ε₂ (FinDist.map ψ.move (G'.moveLaw σ'
  x)) (G''.moveLaw σ'' (ψ.st x))`
* `S`, `S'`, `S''`, `X`, `X'`, `X''`, `K`, `D`, `φ`, `ψ`, `G`, `G'`, `G''`, `σ`, `σ'`, `σ''`, `w`,
  `w'`, `q`: as in `comp`
* `h`: reality and the level can be compared
* `ε₁`, `ε₂`: the tolerances of the two maps, with `hn`, `hn'`: they hold at every state of
  reality, or of the level, that is not terminal
* `x`: the state of reality, with `ht`: it is not terminal

The result is that the composition has the tolerance `ε₁ + ε₂` at `x`. -/
theorem near_comp (h : φ.Comparable G σ w G' σ' w' q) {ε₁ ε₂ : K}
    (hn : ∀ x, G.isTerminal x = false →
      FinDist.Near ε₁ ((G.moveLaw σ x).map φ.move) (G'.moveLaw σ' (φ.st x)))
    (hn' : ∀ x, G'.isTerminal x = false →
      FinDist.Near ε₂ ((G'.moveLaw σ' x).map ψ.move) (G''.moveLaw σ'' (ψ.st x)))
    (x : X) (ht : G.isTerminal x = false) :
    FinDist.Near (ε₁ + ε₂) ((G.moveLaw σ x).map (ψ.comp φ).move)
      (G''.moveLaw σ'' ((ψ.comp φ).st x)) := by
  have e : (G.moveLaw σ x).map (ψ.comp φ).move = ((G.moveLaw σ x).map φ.move).map ψ.move := by
    simp only [FinDist.map, List.map_map]
    rfl
  rw [e]
  exact ((hn x ht).map ψ.move).trans (hn' _ ((h.term x).trans ht))

/-- **the bound for a capability through a level between reality and the model**: with the
tolerances `ε₁` from reality to the level and `ε₂` from the level to the model, the bound of
`gac_error_le` holds for `ε₁ + ε₂`.  With an exact level `ε₁` is 0 (`Commutes.near_zero`).

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `h1`, `h2`, `h12`, `hcont`: `0 ≤ ε₁`; `0 ≤ ε₂`; `ε₁ + ε₂ ≤ 1`; `∀ (x : X''), 0 ≤ cont x ∧ cont x ≤
  1`
* `S`, `S'`, `S''`, `X`, `X'`, `X''`, `K`, `D`, `φ`, `ψ`, `G`, `G'`, `G''`, `σ`, `σ'`, `σ''`, `w`,
  `w'`, `w''`, `q`, `h`, `h'`: as in `comp`
* `ε₁`, `ε₂`, `hn`, `hn'`: as in `near_comp`, with `h1`, `h2`, `h12`: not negative, sum at most 1
* `g`: the goal, a set of states of the model
* `cont`: the values at terminal states, with `hcont`: in `[0, 1]`
* `x`: the state of reality

The result is a bound for the distance of the two capabilities. -/
theorem gac_error_le_comp (h' : ψ.Comparable G' σ' w' G'' σ'' w'' q)
    (h : φ.Comparable G σ w G' σ' w' q) {ε₁ ε₂ : K} (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1) (hn : ∀ x, G.isTerminal x = false →
      FinDist.Near ε₁ ((G.moveLaw σ x).map φ.move) (G'.moveLaw σ' (φ.st x)))
    (hn' : ∀ x, G'.isTerminal x = false →
      FinDist.Near ε₂ ((G'.moveLaw σ' x).map ψ.move) (G''.moveLaw σ'' (ψ.st x)))
    (g : X'' → Bool) {cont : X'' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (x : X) :
    |G''.gac w'' σ'' g cont ((ψ.comp φ).st x)
        - G.gac w σ (g ∘ (ψ.comp φ).st) (cont ∘ (ψ.comp φ).st) x|
      ≤ errBound q (ε₁ + ε₂) (G.rank x) :=
  (h'.comp h).gac_error_le (add_nonneg h1 h2) h12 (h.near_comp hn hn') g hcont x

/-- **the bound for the power count through a level between reality and the model**

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`: `K` is a field; `K` is
  linearly ordered; sums and products in `K` respect the order strictly; the laws of waits of `D`
* `τ`: a policy for each goal (implicit)
* `τ'`: a policy for each goal in the second game form (implicit)
* `τ''`: an element of `Γ → StatePolicy S'' X'' K`
* `ζ`: a natural number
* `gs`: a list of goals
* `h'`, `h`: `∀ (i : Γ), ψ.Comparable G' (τ' i) w' G'' (τ'' i) w'' q`; `∀ (i : Γ), φ.Comparable G (τ
  i) w G' (τ' i) w' q`
* `hn`: `∀ (i : Γ) (x : X), G.isTerminal x = false → FinDist.Near ε₁ (FinDist.map φ.move (G.moveLaw
  (τ i) x)) (G'.moveLaw (τ' i) (φ.st x))`
* `hn'`: `∀ (i : Γ) (x : X'), G'.isTerminal x = false → FinDist.Near ε₂ (FinDist.map ψ.move
  (G'.moveLaw (τ' i) x)) (G''.moveLaw (τ'' i) (ψ.st x))`
* `S`, `S'`, `S''`, `X`, `X'`, `X''`, `K`, `D`, `φ`, `ψ`, `G`, `G'`, `G''`, `w`, `w'`, `w''`, `q`,
  `ε₁`, `ε₂`, `h1`, `h2`, `h12`, `cont`, `hcont`, `x`: as in `gac_error_le_comp`
* `Γ`: the goal labels; `τ`, `τ'`, `τ''`: the policies of every goal in reality, at the level and
  in the model, with `h`, `h'`, `hn`, `hn'`: the hypotheses of `gac_error_le_comp` for every goal
* `tgt`: the target set of every goal; `ζ`: the exponent; `gs`: the list of goals

The result is a bound for the distance of the two power counts. -/
theorem capCount_error_le_comp {Γ : Type} {τ : Γ → StatePolicy S X K} {τ' : Γ → StatePolicy S' X' K}
    {τ'' : Γ → StatePolicy S'' X'' K} (h' : ∀ i, ψ.Comparable G' (τ' i) w' G'' (τ'' i) w'' q)
    (h : ∀ i, φ.Comparable G (τ i) w G' (τ' i) w' q) {ε₁ ε₂ : K} (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂)
    (h12 : ε₁ + ε₂ ≤ 1) (hn : ∀ i x, G.isTerminal x = false →
      FinDist.Near ε₁ ((G.moveLaw (τ i) x).map φ.move) (G'.moveLaw (τ' i) (φ.st x)))
    (hn' : ∀ i x, G'.isTerminal x = false →
      FinDist.Near ε₂ ((G'.moveLaw (τ' i) x).map ψ.move) (G''.moveLaw (τ'' i) (ψ.st x)))
    (tgt : Γ → X'' → Bool) {cont : X'' → K} (hcont : ∀ x, 0 ≤ cont x ∧ cont x ≤ 1) (ζ : ℕ)
    (gs : List Γ) (x : X) :
    |G''.capCount w'' τ'' tgt cont ζ gs ((ψ.comp φ).st x)
        - G.capCount w τ (fun i => tgt i ∘ (ψ.comp φ).st) (cont ∘ (ψ.comp φ).st) ζ gs x|
      ≤ gs.length * (1 - (1 - errBound q (ε₁ + ε₂) (G.rank x)) ^ ζ) :=
  capCount_error_le (fun i => (h' i).comp (h i)) (add_nonneg h1 h2) h12
    (fun i => (h i).near_comp (hn i) (hn' i)) tgt hcont ζ gs x

end Comparable
end InterpMap

/-! ### A lumped level is an interpretation map -/

/-- the interpretation map of a lumping: states go to their cells, event types and actions stay

* `S`, `X`, `Y`: the signature, the fine states and the cells
* `q`: the cell of each fine state

The result is an interpretation map. -/
def lumpMap (S : GameSig) {X Y : Type} (q : X → Y) : InterpMap S S X Y := ⟨q, id, id⟩

/-- **a lumped level is an interpretation map that commutes**, if a cell determines the draws and
the landings up to cells, the flags and the waiting times.  The macro models of the same file are
different: one move of theirs stands for several moves, which no interpretation map expresses.

* `S`, `X`, `Y`, `K`, `D`, `[Semiring K]`: the signature, the fine states, the cells, the scalars
  with their arithmetic, the laws of waiting times
* `G`: the fine model
* `q`, `rep`: the cell of each fine state, and a fine state for each cell
* `hpre`, `hland`: a state and the representative of its cell have the same draws and the same
  landings, up to cells
* `hterm`, `hwp`, `hhold`: the same for the terminal flags, the waypoint flags and waiting times

The result is `CommutesOpen` for `lumpMap S q`, `G` and `G.lumpForm q rep`. -/
theorem lumpMap_commutesOpen {S : GameSig} {X Y K D : Type} [Semiring K]
    (G : EventGameForm S X K D) (q : X → Y) (rep : Y → X)
    (hpre : ∀ x, Meas.map (fun p : S.E × X => (p.1, q p.2)) (G.pre x).toFinsupp
      = Meas.map (fun p : S.E × X => (p.1, q p.2)) (G.pre (rep (q x))).toFinsupp)
    (hland : ∀ e y a, Meas.map q (G.land e y a).toFinsupp
      = Meas.map q (G.land e (rep (q y)) a).toFinsupp)
    (hterm : ∀ x, G.isTerminal (rep (q x)) = G.isTerminal x)
    (hwp : ∀ e y, G.wp e (rep (q y)) = G.wp e y)
    (hhold : ∀ m : Move S X,
      G.hold ⟨rep (q m.src), m.e, rep (q m.y), m.a, rep (q m.dst)⟩ = G.hold m) :
    (lumpMap S q).CommutesOpen G (G.lumpForm q rep) where
  pre x := by
    refine (FinDist.toFinsupp_map _ _).trans ?_
    exact (hpre x).symm
  land e y a := by
    refine (FinDist.toFinsupp_map _ _).trans ?_
    exact (hland e y a).symm
  term x := by
    refine Eq.trans ?_ (hterm x)
    simp [EventGameForm.isTerminal, EventGameForm.lumpForm, FinDist.map, lumpMap]
  wp e y := hwp e y
  hold m := hhold m

end SafeAgents

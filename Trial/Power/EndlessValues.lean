import Trial.Power.EndlessCut

/-!
# Trial: the metric on cut plays, step by step

On the cut hierarchy of `EndlessCut.lean` the count and the count of powerlessness, from which
long-term power is read, are what one gets by applying the note's recursion as often as there are
steps left.

* `countStep`, `cutCount`: one step of the note's recursion for the count, and `n` steps of it from
  the value 1 on; `count_cut`: this is the count on the cut hierarchy, with the count 1 at the cut.
* `lowStep`, `cutLow`: the same for the count of powerlessness, from any value `b` on;
  `lowCount_cut`: this is its value on the cut hierarchy, with `b` at the cut.
* `countStep_hand`, `countStep_edge`, `countStep_move`, `lowStep_hand`, `lowStep_edge`,
  `lowStep_move`: the three cases of a step, as in the note: a hand-over takes the mean, the edge
  has its value, and a move adds up what follows.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {D H A Ar ι : Type} {St : ι → Type}

namespace Hierarchy

variable (Hy : Hierarchy ℝ D H A Ar ι St)

/-- **One step of the note's recursion for the count**: at a hand-over the mean, at the edge the
value there, and at a move `1 + ∑_y term(y) V(s after y)`.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `term`: the term of a waypoint, a function of its volume and its capability
* `p₀`: the yardstick of volumes
* `disc`: the discount factor of a time
* `Vbar`: the counts at the edge
* `h`: the player
* `V`: the counts after the step
* `s`: the situation

The result is a real. -/
noncomputable def countStep (term : ℝ → ℝ → ℝ) (p₀ : ℝ) (disc : D → ℝ) (Vbar : Sit ι St → ℝ) (h : H)
    (V : Sit ι St → ℝ) (s : Sit ι St) : ℝ :=
  linStep (Hy.countConst Vbar) (Hy.countKern term p₀ disc h) s V

/-- **The count of a play that is cut after `n` steps**, with the count 1 at the cut.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `term`: the term of a waypoint, a function of its volume and its capability
* `p₀`: the yardstick of volumes
* `disc`: the discount factor of a time
* `Vbar`: the counts at the edge
* `h`: the player
* `n`, `s`: the number of steps and the situation (they have no names in the definition)

The result is a real. -/
noncomputable def cutCount (term : ℝ → ℝ → ℝ) (p₀ : ℝ) (disc : D → ℝ) (Vbar : Sit ι St → ℝ)
    (h : H) :
    ℕ → Sit ι St → ℝ
  | 0, _ => 1
  | n + 1, s => Hy.countStep term p₀ disc Vbar h (cutCount term p₀ disc Vbar h n) s

/-- At a hand-over the step is the mean.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hμ`: `Hy.hand s = some μ`
* `Hy`: the hierarchy
* `term`: the term of a waypoint, a function of its volume and its capability
* `p₀`: the yardstick of volumes
* `disc`: the discount factor of a time
* `Vbar`: the counts at the edge
* `h`: the player
* `V`: the counts after the step
* `s`, `μ`: the situation and the law of the hand-over (implicit), with `hμ`

The result is the equation. -/
theorem countStep_hand (term : ℝ → ℝ → ℝ) (p₀ : ℝ) (disc : D → ℝ) (Vbar : Sit ι St → ℝ) (h : H)
    (V : Sit ι St → ℝ) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)} (hμ : Hy.hand s = some μ) :
    Hy.countStep term p₀ disc Vbar h V s = Meas.expect μ V := by
  have hc : Hy.countConst Vbar s = 0 := by simp [countConst, hμ]
  have hk : Hy.countKern term p₀ disc h s = μ := by simp [countKern, hμ]
  rw [countStep, linStep, hc, hk, zero_add]

/-- At the edge the step is the value there.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hs`, `he`: `Hy.hand s = none`; `Hy.atEdge s = true`
* `Hy`: the hierarchy
* `term`: the term of a waypoint, a function of its volume and its capability
* `p₀`: the yardstick of volumes
* `disc`: the discount factor of a time
* `Vbar`: the counts at the edge
* `h`: the player
* `V`: the counts after the step
* `s`: the situation (implicit), with `hs`: no hand-over, and `he`: it is at the edge

The result is the equation. -/
theorem countStep_edge (term : ℝ → ℝ → ℝ) (p₀ : ℝ) (disc : D → ℝ) (Vbar : Sit ι St → ℝ) (h : H)
    (V : Sit ι St → ℝ) {s : Sit ι St} (hs : Hy.hand s = none) (he : Hy.atEdge s = true) :
    Hy.countStep term p₀ disc Vbar h V s = Vbar s := by
  have hk : Hy.countKern term p₀ disc h s = 0 := by
    cases s with
    | nil => simp [countKern, hs, moveKern]
    | cons ix up =>
      have ht : (Hy.model ix.1).terminal ix.2 = true := he
      simp [countKern, hs, moveKern_cons, ht]
  have hc : Hy.countConst Vbar s = Vbar s := by simp [countConst, hs, he]
  rw [countStep, linStep, hc, hk, Meas.expect_zero, add_zero]

/-- At a move the step is 1 for the present situation and what each waypoint contributes.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hs`, `ht`: `Hy.hand (ix :: up) = none`; `(Hy.model ix.fst).terminal ix.snd = false`
* `Hy`: the hierarchy
* `term`: the term of a waypoint, a function of its volume and its capability
* `p₀`: the yardstick of volumes
* `disc`: the discount factor of a time
* `Vbar`: the counts at the edge
* `h`: the player
* `V`: the counts after the step
* `ix`, `up`: the finest model with its state, and the rest of the situation (implicit), with `hs`:
  no hand-over, and `ht`: the model goes on

The result is the equation. -/
theorem countStep_move (term : ℝ → ℝ → ℝ) (p₀ : ℝ) (disc : D → ℝ) (Vbar : Sit ι St → ℝ) (h : H)
    (V : Sit ι St → ℝ) {ix : Σ i, St i} {up : Sit ι St} (hs : Hy.hand (ix :: up) = none)
    (ht : (Hy.model ix.1).terminal ix.2 = false) :
    Hy.countStep term p₀ disc Vbar h V (ix :: up) = 1 + ∑ y ∈ (Hy.model ix.1).ways h ix.2,
      (Hy.model ix.1).wayTerm term p₀ disc h ix.2 y * V ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
  have hc : Hy.countConst Vbar (ix :: up) = 1 := by simp [countConst, hs, atEdge, ht]
  have hk : Hy.countKern term p₀ disc h (ix :: up) = ∑ y ∈ (Hy.model ix.1).ways h ix.2,
      (Hy.model ix.1).wayTerm term p₀ disc h ix.2 y •
        Meas.pure ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
    simp [countKern, hs, moveKern_cons, ht]
  rw [countStep, linStep, hc, hk, compound_expect_sum]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_)
  rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]

/-! ### On the hierarchy with a counter -/

/-- **At the cut a value is `b`**: a function on the situations of the cut hierarchy that is a mean
at hand-overs, and `b` at the edge where no steps are left, is `b` wherever no steps are left.

* `D`, `H`, `A`, `Ar`, `ι`: the durations of moves, the players, the players' actions, the robot's
  actions, the names of the models (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `s`: an element of `Sit ι fun i ↦ St i × ℕ`
* `Hy`: the hierarchy
* `St`: the states of each model, with at least one state in each
* `v`, `b`: the function and the value (implicit)
* `hand`, `edge`: the two conditions

The result is a value for every situation without steps left. -/
theorem cut_zero [∀ i, Nonempty (St i)] {v : Sit ι (fun i => St i × ℕ) → ℝ} {b : ℝ}
    (hand : ∀ s μ, Hy.cut.hand s = some μ → v s = Meas.expect μ v)
    (edge : ∀ s, Hy.cut.hand s = none → Hy.cut.atEdge s = true → cutLeft s = 0 → v s = b) :
    ∀ s, cutLeft s = 0 → v s = b := by
  have key : ∀ (up : Sit ι fun i => St i × ℕ) (i : ι) (x : St i),
      v ((⟨i, (x, 0)⟩ : Σ i, St i × ℕ) :: up) = b := by
    intro up
    induction up with
    | nil =>
      intro i x
      refine edge _ (cut_hand_zero_one Hy) ?_ rfl
      show ((Hy.model i).terminal x || 0 == 0) = true
      simp
    | cons jy up ih =>
      intro i x
      obtain ⟨y, hy⟩ := cut_hand_zero Hy (x := x) jy up
      rw [hand _ _ hy, Meas.expect_pure]
      exact ih _ _
  rintro (_ | ⟨⟨i, x, k⟩, up⟩) hs
  · exact absurd hs one_ne_zero
  · obtain rfl : k = 0 := hs
    exact key up i x

/-- **The count on the cut hierarchy** is the count after as many steps of the recursion as are
left.

* `D`, `H`, `A`, `Ar`, `ι`: the durations of moves, the players, the players' actions, the robot's
  actions, the names of the models (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `s`: an element of `Sit ι fun i ↦ St i × ℕ`
* `Hy`: the hierarchy
* `St`: the states of each model, with at least one state in each
* `term`: the term of a waypoint, a function of its volume and its capability
* `p₀`: the yardstick of volumes
* `disc`: the discount factor of a time
* `Vbar`: the counts at the edge
* `h`: the player

The result is the equation for every situation of the cut hierarchy. -/
theorem count_cut [∀ i, Nonempty (St i)] (term : ℝ → ℝ → ℝ) (p₀ : ℝ) (disc : D → ℝ)
    (Vbar : H → Sit ι St → ℝ) (h : H) : ∀ s : Sit ι fun i => St i × ℕ,
      Hy.cut.count term p₀ disc (fun h => cutEdge 1 (Vbar h)) h s =
        Hy.cutCount term p₀ disc (Vbar h) h (cutLeft s) (cutErase s) := by
  set v := Hy.cut.count term p₀ disc (fun h => cutEdge 1 (Vbar h)) h with hv
  have hh := cut_handLaw Hy
  have hw := cut_wayLaw Hy
  have hand : ∀ s μ, Hy.cut.hand s = some μ → v s = Meas.expect μ v := fun s μ hμ =>
    Hy.cut.count_hand hh hw term p₀ disc _ h hμ
  have edge : ∀ s, Hy.cut.hand s = none → Hy.cut.atEdge s = true →
      v s = cutEdge 1 (Vbar h) s := fun s h1 h2 =>
    Hy.cut.count_edge term p₀ disc _ h h1 h2
  suffices key : ∀ (n : ℕ) (s : Sit ι fun i => St i × ℕ), cutLeft s = n →
      v s = Hy.cutCount term p₀ disc (Vbar h) h n (cutErase s) from fun s => key _ s rfl
  intro n
  induction n with
  | zero =>
    exact cut_zero Hy hand fun s h1 h2 h3 => (edge s h1 h2).trans (ite_eq_left h3)
  | succ k ih =>
    intro s hs
    show v s = Hy.countStep term p₀ disc (Vbar h) h
      (Hy.cutCount term p₀ disc (Vbar h) h k) (cutErase s)
    cases hE : Hy.hand (cutErase s) with
    | some μ =>
      obtain ⟨μ', hμ', -, hf⟩ := cut_hand_some (V := ℝ) Hy hs hE
      rw [hand s μ' hμ', countStep_hand _ _ _ _ _ _ _ hE]
      exact hf _ _ fun t _ ht => ih t ht
    | none =>
      have hc : Hy.cut.hand s = none := cut_hand_none Hy (by omega) hE
      rcases s with _ | ⟨⟨i, x, k'⟩, up⟩
      · rw [countStep_edge _ _ _ _ _ _ _ hE rfl, edge _ hc rfl]
        rfl
      obtain rfl : k' = k + 1 := hs
      by_cases ht : (Hy.model i).terminal x = true
      · rw [countStep_edge _ _ _ _ _ _ _ hE ht,
          edge _ hc ((cut_terminal_succ Hy i x k).trans ht)]
        exact ite_eq_right (Nat.succ_ne_zero k)
      · have ht := Bool.eq_false_iff.2 ht
        have e1 := Hy.cut.count_move hh hw term p₀ disc (fun h => cutEdge 1 (Vbar h)) h hc
          ((cut_terminal_succ Hy i x k).trans ht)
        have e2 := Hy.countStep_move term p₀ disc (Vbar h) h
          (Hy.cutCount term p₀ disc (Vbar h) h k) (ix := ⟨i, x⟩) (up := cutErase up) hE ht
        refine e1.trans (Eq.trans ?_ e2.symm)
        refine congrArg (1 + ·) ((Finset.sum_map _ _ _).trans (Finset.sum_congr rfl fun y _ => ?_))
        exact congrArg _ (ih ((⟨i, (y.2, k)⟩ : Σ i, St i × ℕ) :: up) rfl)

/-! ### Long-term power -/

/-- **One step of the recursion for the count of powerlessness**: at a hand-over the mean, at the
edge the value there, and at a move the mean of `low · tw(D) + disc(D) · v(next situation)`.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `low`: the lack of power now, `2^(−η P)`
* `tw`: the weight of the present, a function of the time of the move
* `discR`: the discount factor of a time
* `VLbar`: the values at the edge
* `v`: the values after the step
* `s`: the situation

The result is a real. -/
noncomputable def lowStep (low : Sit ι St → ℝ) (tw discR : D → ℝ) (VLbar v : Sit ι St → ℝ)
    (s : Sit ι St) : ℝ :=
  linStep (Hy.lowConst low tw VLbar) (Hy.lowKern discR) s v

/-- **The count of powerlessness of a play that is cut after `n` steps**, with the value `b` at the
cut.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `low`: the lack of power now, for each number of steps that are left
* `tw`: the weight of the present, a function of the time of the move
* `discR`: the discount factor of a time
* `VLbar`: the values at the edge
* `b`: the value at the cut
* `n`, `s`: the number of steps and the situation (they have no names in the definition)

The result is a real. -/
noncomputable def cutLow (low : ℕ → Sit ι St → ℝ) (tw discR : D → ℝ) (VLbar : Sit ι St → ℝ)
    (b : ℝ) : ℕ → Sit ι St → ℝ
  | 0, _ => b
  | n + 1, s => Hy.lowStep (low (n + 1)) tw discR VLbar (cutLow low tw discR VLbar b n) s

/-- At a hand-over the step is the mean.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hμ`: `Hy.hand s = some μ`
* `Hy`: the hierarchy
* `low`, `tw`, `discR`: the lack of power now, the weight of the present and the discount factor
* `VLbar`, `v`: the values at the edge and after the step
* `s`, `μ`: the situation and the law of the hand-over (implicit), with `hμ`

The result is the equation. -/
theorem lowStep_hand (low : Sit ι St → ℝ) (tw discR : D → ℝ) (VLbar v : Sit ι St → ℝ)
    {s : Sit ι St} {μ : Meas ℝ (Sit ι St)} (hμ : Hy.hand s = some μ) :
    Hy.lowStep low tw discR VLbar v s = Meas.expect μ v := by
  have hc : Hy.lowConst low tw VLbar s = 0 := by simp [lowConst, hμ]
  have hk : Hy.lowKern discR s = μ := by simp [lowKern, hμ]
  rw [lowStep, linStep, hc, hk, zero_add]

/-- At the edge the step is the value there.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hs`, `he`: `Hy.hand s = none`; `Hy.atEdge s = true`
* `Hy`: the hierarchy
* `low`, `tw`, `discR`: the lack of power now, the weight of the present and the discount factor
* `VLbar`, `v`: the values at the edge and after the step
* `s`: the situation (implicit), with `hs`: no hand-over, and `he`: it is at the edge

The result is the equation. -/
theorem lowStep_edge (low : Sit ι St → ℝ) (tw discR : D → ℝ) (VLbar v : Sit ι St → ℝ)
    {s : Sit ι St} (hs : Hy.hand s = none) (he : Hy.atEdge s = true) :
    Hy.lowStep low tw discR VLbar v s = VLbar s := by
  have hk : Hy.lowKern discR s = 0 := by
    cases s with
    | nil => simp [lowKern, hs, flowKern]
    | cons ix up =>
      have ht : (Hy.model ix.1).terminal ix.2 = true := he
      simp [lowKern, hs, flowKern, ht]
  have hc : Hy.lowConst low tw VLbar s = VLbar s := by simp [lowConst, hs, he]
  rw [lowStep, linStep, hc, hk, Meas.expect_zero, add_zero]

/-- At a move the step is the mean of the present and of what follows, weighted by the time of the
move.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: the durations of moves, the players, the players' actions, the
  robot's actions, the names of the models, the states of each model (implicit)
* `hs`, `ht`: `Hy.hand (ix :: up) = none`; `(Hy.model ix.fst).terminal ix.snd = false`
* `Hy`: the hierarchy
* `low`, `tw`, `discR`: the lack of power now, the weight of the present and the discount factor
* `VLbar`, `v`: the values at the edge and after the step
* `ix`, `up`: the finest model with its state, and the rest of the situation (implicit), with `hs`:
  no hand-over, and `ht`: the model goes on

The result is the equation. -/
theorem lowStep_move (low : Sit ι St → ℝ) (tw discR : D → ℝ) (VLbar v : Sit ι St → ℝ)
    {ix : Σ i, St i} {up : Sit ι St} (hs : Hy.hand (ix :: up) = none)
    (ht : (Hy.model ix.1).terminal ix.2 = false) :
    Hy.lowStep low tw discR VLbar v (ix :: up) =
      Meas.expect ((Hy.model ix.1).moveLaw ix.2) fun m => low (ix :: up) * tw m.1 +
        discR m.1 * v ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by
  have hc : Hy.lowConst low tw VLbar (ix :: up) =
      Meas.expect ((Hy.model ix.1).moveLaw ix.2) fun m => low (ix :: up) * tw m.1 := by
    have e1 := Meas.expect_smul_fun (V := ℝ) ((Hy.model ix.1).moveLaw ix.2) (low (ix :: up))
      (fun m => tw m.1)
    simp only [smul_eq_mul] at e1
    rw [e1]
    simp [lowConst, hs, atEdge, ht, stayOf]
  have hk : Hy.lowKern discR (ix :: up) = Meas.bind ((Hy.model ix.1).moveLaw ix.2) fun m =>
      discR m.1 • Meas.pure ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by
    simp [lowKern, hs, flowKern, ht]
  rw [lowStep, linStep, hc, hk, Meas.expect_bind, Meas.expect_add_fun]
  refine congrArg (_ + ·) (Meas.expect_congr fun m _ => ?_)
  rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]

/-- **The count of powerlessness on the cut hierarchy** is its value after as many steps of the
recursion as are left.

* `D`, `H`, `A`, `Ar`, `ι`: the durations of moves, the players, the players' actions, the robot's
  actions, the names of the models (implicit)
* `[∀ (i : ι), Nonempty (St i)]`: each `St i` is not empty
* `s`: an element of `Sit ι fun i ↦ St i × ℕ`
* `hlow`: `∀ (s : Sit ι fun i ↦ St i × ℕ), low' s = low (cutLeft s) (cutErase s)`
* `Hy`: the hierarchy
* `St`: the states of each model, with at least one state in each
* `low'`, `low`: the lack of power now on the cut hierarchy, and for each number of steps left
  (implicit), with `hlow`: they agree
* `tw`, `discR`: the weight of the present and the discount factor
* `VLbar`, `b`: the values at the edge and at the cut

The result is the equation for every situation of the cut hierarchy. -/
theorem lowCount_cut [∀ i, Nonempty (St i)] {low' : Sit ι (fun i => St i × ℕ) → ℝ}
    {low : ℕ → Sit ι St → ℝ} (hlow : ∀ s, low' s = low (cutLeft s) (cutErase s))
    (tw discR : D → ℝ) (VLbar : Sit ι St → ℝ) (b : ℝ) : ∀ s : Sit ι fun i => St i × ℕ,
      Hy.cut.lowCount low' tw discR (cutEdge b VLbar) s =
        Hy.cutLow low tw discR VLbar b (cutLeft s) (cutErase s) := by
  set v := Hy.cut.lowCount low' tw discR (cutEdge b VLbar) with hv
  have hh := cut_handLaw Hy
  have hf := cut_flowLaw Hy
  have hand : ∀ s μ, Hy.cut.hand s = some μ → v s = Meas.expect μ v := fun s μ hμ =>
    Hy.cut.lowCount_hand hh hf low' tw discR _ hμ
  have edge : ∀ s, Hy.cut.hand s = none → Hy.cut.atEdge s = true → v s = cutEdge b VLbar s :=
    fun s h1 h2 => Hy.cut.lowCount_edge low' tw discR _ h1 h2
  suffices key : ∀ (n : ℕ) (s : Sit ι fun i => St i × ℕ), cutLeft s = n →
      v s = Hy.cutLow low tw discR VLbar b n (cutErase s) from fun s => key _ s rfl
  intro n
  induction n with
  | zero =>
    exact cut_zero Hy hand fun s h1 h2 h3 => (edge s h1 h2).trans (ite_eq_left h3)
  | succ k ih =>
    intro s hs
    show v s = Hy.lowStep (low (k + 1)) tw discR VLbar (Hy.cutLow low tw discR VLbar b k)
      (cutErase s)
    cases hE : Hy.hand (cutErase s) with
    | some μ =>
      obtain ⟨μ', hμ', -, hf'⟩ := cut_hand_some (V := ℝ) Hy hs hE
      rw [hand s μ' hμ', lowStep_hand _ _ _ _ _ _ hE]
      exact hf' _ _ fun t _ ht => ih t ht
    | none =>
      have hc : Hy.cut.hand s = none := cut_hand_none Hy (by omega) hE
      rcases s with _ | ⟨⟨i, x, k'⟩, up⟩
      · rw [lowStep_edge _ _ _ _ _ _ hE rfl, edge _ hc rfl]
        rfl
      obtain rfl : k' = k + 1 := hs
      by_cases ht : (Hy.model i).terminal x = true
      · rw [lowStep_edge _ _ _ _ _ _ hE ht,
          edge _ hc ((cut_terminal_succ Hy i x k).trans ht)]
        exact ite_eq_right (Nat.succ_ne_zero k)
      · have ht := Bool.eq_false_iff.2 ht
        have e1 := Hy.cut.lowCount_move hh hf low' tw discR (cutEdge b VLbar) hc
          ((cut_terminal_succ Hy i x k).trans ht)
        have e2 := Hy.lowStep_move (low (k + 1)) tw discR VLbar
          (Hy.cutLow low tw discR VLbar b k) (ix := ⟨i, x⟩) (up := cutErase up) hE ht
        refine e1.trans (Eq.trans ?_ e2.symm)
        refine (Meas.expect_map _ _ _).trans (Meas.expect_congr fun m _ => ?_)
        have e3 := ih ((⟨i, (m.2, k)⟩ : Σ i, St i × ℕ) :: up) rfl
        have e4 := hlow ((⟨i, (x, k + 1)⟩ : Σ i, St i × ℕ) :: up)
        exact congrArg₂ (· + ·) (congrArg (· * tw m.1) e4) (congrArg (discR m.1 * ·) e3)

end Hierarchy

end SafeAgents

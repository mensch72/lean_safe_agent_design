import Trial.Levels.UpdateStep

/-!
# Trial: replacing and accumulating the inputs of refined steps (task 6.5, question C21)

A bracket of a coarse model is a pair of readings, a lower and an upper one.  A refinement
(`StepUpdate`) brings a new lower and a new upper input for one step.

* Replaced inputs: `ReplaceNarrows` claims that the lower value never falls if the kept input of the
  step is replaced by the input of an optimal choice in the refinement; it is false
  (`not_ReplaceNarrows`, both in `UpdateDrop.lean`, by the example `ex:drop`).  The value does not
  fall if the new input is at least the old one at the current values (`optValue_replace_le`).
* Accumulated inputs (the maximum of the old and the new lower input, the minimum for the upper):
  every sequence of refinements, at any steps, gives nested brackets around the refined value
  (`accumulate_bracket`).
* `optValue_kept_number`: a number computed upstream before a refinement downstream stays a valid
  lower input for the same goal and metric.

Which of the two an analyst uses is not decided here.
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

/-! ## Accumulated refinements -/

/-- one refinement of a coarse model: a step and its new inputs, as functions of the continuation
values.

* `S`, `X`, `K`: the signature, the coarse states and the scalars, as in `StepReading`

The result is the type of refinements. -/
structure StepUpdate (S : GameSig) (X K : Type) where
  /-- the source state of the refined step -/
  src : X
  /-- its event type -/
  ev : S.E
  /-- its pre-event state -/
  pre : X
  /-- its action -/
  act : S.A
  /-- the new lower input -/
  lo : (X → K) → K
  /-- the new upper input -/
  hi : (X → K) → K

variable [DecidableEq X] [LinearOrder K]

/-- the lower reading after a refinement, accumulated: at the step the maximum of the old and the
new lower input.

* `S`, `X`, `K`, `[DecidableEq X]`, `[LinearOrder K]`: as in `StepReading.set`, with a linear order
* `R`: the lower reading so far
* `u`: the refinement

The result is a reading. -/
def StepUpdate.accLow (R : StepReading S X K) (u : StepUpdate S X K) : StepReading S X K :=
  R.set u.src u.ev u.pre u.act fun v => max (R u.src u.ev u.pre u.act v) (u.lo v)

/-- the upper reading after a refinement, accumulated: the minimum of the old and the new input.

* all arguments: as in `StepUpdate.accLow`, with `R` the upper reading so far

* `X`, `K`: the fine states, the scalars (implicit)
* `[DecidableEq X]`, `[LinearOrder K]`: equality in `X` can be decided; `K` is linearly ordered
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `R`: a reading of the steps
* `u`: the refinement

The result is a reading. -/
def StepUpdate.accHigh (R : StepReading S X K) (u : StepUpdate S X K) : StepReading S X K :=
  R.set u.src u.ev u.pre u.act fun v => min (R u.src u.ev u.pre u.act v) (u.hi v)

/-- a refinement is sound for the refined reading `R`: its inputs are monotone and lie on both sides
of `R` at the step, for every vector of continuation values.

* `S`, `X`, `K`, `[LinearOrder K]`: as in `StepUpdate.accLow`
* `u`: the refinement
* `R`: the reading of the finer model (for a sub-model, `subOpt` at the arrival terms)

The result is a proposition. -/
def StepUpdate.Sound (u : StepUpdate S X K) (R : StepReading S X K) : Prop :=
  (∀ v v' : X → K, (∀ z, v z ≤ v' z) → u.lo v ≤ u.lo v' ∧ u.hi v ≤ u.hi v')
    ∧ ∀ v, u.lo v ≤ R u.src u.ev u.pre u.act v ∧ R u.src u.ev u.pre u.act v ≤ u.hi v

omit [DecidableEq X] in
/-- the order of readings is transitive.

* `[LinearOrder K]`, `[Zero K]`: `K` is linearly ordered; the 0 of `K`
* `S`, `X`, `K`, `D`, `G`: as in `EventGameForm.ReadsLE`; `[Zero K]`: the weight 0
* `R`, `R'`, `R''`, `h`, `h'`: three readings, each below the next

The result is that `R` lies below `R''`. -/
theorem EventGameForm.ReadsLE.trans [Zero K] {G : EventGameForm S X K D}
    {R R' R'' : StepReading S X K} (h : G.ReadsLE R R') (h' : G.ReadsLE R' R'') :
    G.ReadsLE R R'' := fun x e y a hs v v' hv =>
  (h x e y a hs v v fun _ => le_rfl).trans (h' x e y a hs v v' hv)

/-- **accumulated readings stay between the start and the refined reading.**

* `[DecidableEq X]`, `[LinearOrder K]`: equality in `X` can be decided; `K` is linearly ordered
* `S`, `X`, `K`, `D`, `G`, `[Zero K]`: as in `EventGameForm.ReadsLE`
* `R`: the reading of the finer model
* `l`, `hs`: a list of refinements, each sound for `R`
* `Lo`, `Hi`: the first lower and upper reading
* `hL`, `hH`: both are monotone
* `hLR`, `hRH`: they lie below and above `R`

The result, for the lower and the upper reading after `l`: monotone; not below `Lo`, not above
`Hi`; on their side of `R`. -/
theorem foldl_acc_spec [Zero K] {G : EventGameForm S X K D} {R : StepReading S X K} :
    ∀ (l : List (StepUpdate S X K)), (∀ u ∈ l, u.Sound R) → ∀ Lo Hi : StepReading S X K,
      G.ReadsLE Lo Lo → G.ReadsLE Hi Hi → G.ReadsLE Lo R → G.ReadsLE R Hi →
      (G.ReadsLE (l.foldl StepUpdate.accLow Lo) (l.foldl StepUpdate.accLow Lo)
          ∧ G.ReadsLE Lo (l.foldl StepUpdate.accLow Lo)
          ∧ G.ReadsLE (l.foldl StepUpdate.accLow Lo) R)
        ∧ G.ReadsLE (l.foldl StepUpdate.accHigh Hi) (l.foldl StepUpdate.accHigh Hi)
          ∧ G.ReadsLE (l.foldl StepUpdate.accHigh Hi) Hi
          ∧ G.ReadsLE R (l.foldl StepUpdate.accHigh Hi)
  | [], _, _, _, hL, hH, hLR, hRH => ⟨⟨hL, hL, hLR⟩, hH, hH, hRH⟩
  | u :: l, hs, Lo, Hi, hL, hH, hLR, hRH => by
    obtain ⟨hm, hb⟩ := hs u (by simp)
    have h1 : G.ReadsLE (u.accLow Lo) (u.accLow Lo) := by
      intro x e y a h v v' hv
      simp only [StepUpdate.accLow, StepReading.set]
      split_ifs with hc
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
        exact max_le_max (hL _ _ _ _ h v v' hv) (hm v v' hv).1
      · exact hL x e y a h v v' hv
    have h2 : G.ReadsLE Lo (u.accLow Lo) := by
      intro x e y a h v v' hv
      simp only [StepUpdate.accLow, StepReading.set]
      split_ifs with hc
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
        exact (hL _ _ _ _ h v v' hv).trans (le_max_left _ _)
      · exact hL x e y a h v v' hv
    have h3 : G.ReadsLE (u.accLow Lo) R := by
      intro x e y a h v v' hv
      simp only [StepUpdate.accLow, StepReading.set]
      split_ifs with hc
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
        exact max_le (hLR _ _ _ _ h v v' hv) ((hm v v' hv).1.trans (hb v').1)
      · exact hLR x e y a h v v' hv
    have h4 : G.ReadsLE (u.accHigh Hi) (u.accHigh Hi) := by
      intro x e y a h v v' hv
      simp only [StepUpdate.accHigh, StepReading.set]
      split_ifs with hc
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
        exact min_le_min (hH _ _ _ _ h v v' hv) (hm v v' hv).2
      · exact hH x e y a h v v' hv
    have h5 : G.ReadsLE (u.accHigh Hi) Hi := by
      intro x e y a h v v' hv
      simp only [StepUpdate.accHigh, StepReading.set]
      split_ifs with hc
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
        exact (min_le_left _ _).trans (hH _ _ _ _ h v v' hv)
      · exact hH x e y a h v v' hv
    have h6 : G.ReadsLE R (u.accHigh Hi) := by
      intro x e y a h v v' hv
      simp only [StepUpdate.accHigh, StepReading.set]
      split_ifs with hc
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
        exact le_min (hRH _ _ _ _ h v v' hv) ((hb v).2.trans (hm v v' hv).2)
      · exact hRH x e y a h v v' hv
    obtain ⟨⟨i1, i2, i3⟩, i4, i5, i6⟩ := foldl_acc_spec l (fun w hw => hs w (by simp [hw]))
      (u.accLow Lo) (u.accHigh Hi) h1 h4 h3 h6
    exact ⟨⟨i1, h2.trans i2, i3⟩, i4, i5.trans h5, i6⟩

/-! ## The values -/

section Values

variable [Semiring K] [IsOrderedRing K] [WaitWF D] {G : EventGameForm S X K D}
  {σ : StatePolicy S X K} (bd : X → K) (lows highs : S.M → Bool)

/-- **with accumulation every sequence of refinements narrows the bracket**, and the bracket always
contains the refined value.

* `S`, `X`, `K`, `D`, `G`, `σ`, `bd`, `lows`, `highs`: as in `EventGameForm.optValue`
* `[DecidableEq X]`, `[LinearOrder K]`, `[Semiring K]`, `[IsOrderedRing K]`, `[WaitWF D]`: equality
  of states, an ordered semiring, the well-formedness of the laws
* `hG`, `hσ`: `G` is well formed and `σ` a policy at its draws
* `R`, `Lo`, `Hi`, `hL`, `hH`, `hLR`, `hRH`: the refined reading and the first bracket, as in
  `foldl_acc_spec`
* `l`, `l'`, `hs`: the refinements so far and further ones, at any steps, each sound for `R`; how
  they were found (for example from the values computed so far) does not matter
* `x`: the coarse state

The result is the chain, at `x`: lower value after `l` ≤ lower value after `l ++ l'` ≤ refined value
≤ upper value after `l ++ l'` ≤ upper value after `l`. -/
theorem accumulate_bracket (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {R Lo Hi : StepReading S X K}
    (hL : G.ReadsLE Lo Lo) (hH : G.ReadsLE Hi Hi) (hLR : G.ReadsLE Lo R) (hRH : G.ReadsLE R Hi)
    (l l' : List (StepUpdate S X K)) (hs : ∀ u ∈ l ++ l', u.Sound R) (x : X) :
    let V : StepReading S X K → K := fun R => G.optValue σ bd lows highs R x
    V (l.foldl StepUpdate.accLow Lo) ≤ V ((l ++ l').foldl StepUpdate.accLow Lo)
      ∧ V ((l ++ l').foldl StepUpdate.accLow Lo) ≤ V R
      ∧ V R ≤ V ((l ++ l').foldl StepUpdate.accHigh Hi)
      ∧ V ((l ++ l').foldl StepUpdate.accHigh Hi) ≤ V (l.foldl StepUpdate.accHigh Hi) := by
  intro V
  have hV : ∀ {R R' : StepReading S X K}, G.ReadsLE R R' → V R ≤ V R' := fun h =>
    EventGameForm.optValue_mono lows highs hG hσ (fun _ _ => le_rfl) h x
  obtain ⟨⟨i1, -, i3⟩, i4, -, i6⟩ := foldl_acc_spec l (fun u hu => hs u (by simp [hu])) Lo Hi
    hL hH hLR hRH
  obtain ⟨⟨-, j2, j3⟩, -, j5, j6⟩ := foldl_acc_spec l' (fun u hu => hs u (by simp [hu])) _ _
    i1 i4 i3 i6
  simp only [List.foldl_append]
  exact ⟨hV j2, hV j3, hV j6, hV j5⟩

/-- **a replaced lower input does not lower the value if it is at least the old one at the current
values.**  If the new input belongs to a choice that is optimal at the current values and is exact
there, this holds.

* `[DecidableEq X]`, `[LinearOrder K]`, `[Semiring K]`, `[IsOrderedRing K]`, `[WaitWF D]`: equality
  in `X` can be decided; `K` is linearly ordered; `K` is a semiring; sums and products in `K`
  respect the order; the laws of waits of `D`
* `S`, `X`, `K`, `D`, `G`, `σ`, `bd`, `lows`, `highs`, `hG`, `hσ`: as in `accumulate_bracket`
* `Lo`, `hL`, `hb`: the lower reading, monotone and reading states of lower rank only
* `x₀`, `e₀`, `y₀`, `a₀`: the step
* `F`, `hF`, `hFb`: the new input, monotone, which reads states of rank below that of `x₀` only
* `h`: at the values of `Lo`, the old input is at most the new one
* `x`: the coarse state

The result is `optValue … Lo x ≤ optValue … (Lo with F at the step) x`. -/
theorem optValue_replace_le (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {Lo : StepReading S X K}
    (hL : G.ReadsLE Lo Lo) (hb : G.StepsReadBelow Lo) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A)
    {F : (X → K) → K} (hF : ∀ v v' : X → K, (∀ z, v z ≤ v' z) → F v ≤ F v')
    (hFb : G.StepReadsBelow x₀ F)
    (h : Lo x₀ e₀ y₀ a₀ (G.optValue σ bd lows highs Lo) ≤ F (G.optValue σ bd lows highs Lo))
    (x : X) :
    G.optValue σ bd lows highs Lo x ≤ G.optValue σ bd lows highs (Lo.set x₀ e₀ y₀ a₀ F) x := by
  refine EventGameForm.le_optValue_of_at lows highs hG hσ (fun _ _ => le_rfl)
    (hL.set x₀ e₀ y₀ a₀ hF) (hb.set x₀ e₀ y₀ a₀ hFb) hb (fun x e y a _ => ?_) x
  unfold StepReading.set
  split_ifs with hc
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := hc; exact h
  · exact le_rfl

/-- **a kept number stays sound**: a number that was a lower input at some step for values computed
earlier may be accumulated later, for the same goal and metric.

* `[DecidableEq X]`, `[LinearOrder K]`, `[Semiring K]`, `[IsOrderedRing K]`, `[WaitWF D]`: equality
  in `X` can be decided; `K` is linearly ordered; `K` is a semiring; sums and products in `K`
  respect the order; the laws of waits of `D`
* `hstep`: `G.IsStep x₀ e₀ y₀ a₀`
* `S`, `X`, `K`, `D`, `G`, `σ`, `bd`, `lows`, `highs`, `hG`, `hσ`, `x₀`, `e₀`, `y₀`, `a₀`: as in
  `optValue_replace_le`; `hstep`: the step is one of the model
* `R`, `hR`, `hRb`: the refined reading, monotone and reading states of lower rank only
* `Lo`, `hL`, `hLR`, `hLb`: a lower reading, monotone, below `R`, reading below
* `v`, `hv`: the earlier values, which lie below the refined ones (so do all earlier lower values,
  by `accumulate_bracket`)
* `c`, `hc`: the kept number, at most the refined reading of the step at `v`
* `x`: the coarse state

The result is that the lower value with `c` accumulated at the step is at most the refined value. -/
theorem optValue_kept_number (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {R Lo : StepReading S X K}
    (hR : G.ReadsLE R R) (hRb : G.StepsReadBelow R) (hL : G.ReadsLE Lo Lo) (hLR : G.ReadsLE Lo R)
    (hLb : G.StepsReadBelow Lo) (x₀ : X) (e₀ : S.E) (y₀ : X) (a₀ : S.A)
    (hstep : G.IsStep x₀ e₀ y₀ a₀) (v : X → K) (hv : ∀ z, v z ≤ G.optValue σ bd lows highs R z)
    (c : K) (hc : c ≤ R x₀ e₀ y₀ a₀ v) (x : X) :
    G.optValue σ bd lows highs (Lo.set x₀ e₀ y₀ a₀ fun v => max (Lo x₀ e₀ y₀ a₀ v) c) x
      ≤ G.optValue σ bd lows highs R x := by
  refine EventGameForm.optValue_le_of_at lows highs hG hσ (fun _ _ => le_rfl)
    (hL.set x₀ e₀ y₀ a₀ fun v v' h => max_le_max (hL _ _ _ _ hstep v v' h) le_rfl)
    (hLb.set x₀ e₀ y₀ a₀ fun v v' h => ?_) hRb (fun x e y a hs => ?_) x
  · simp only [hLb _ _ _ _ hstep v v' h]
  · unfold StepReading.set
    split_ifs with he
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact max_le (hLR _ _ _ _ hs _ _ fun _ => le_rfl) (hc.trans (hR _ _ _ _ hs _ _ hv))
    · exact hLR x e y a hs _ _ fun _ => le_rfl

end Values

end SafeAgents

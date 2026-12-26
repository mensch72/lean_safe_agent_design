import SafeAgents.Power.WholeLowSat

/-!
# A weight of its own for the power at the end of a move

In the axioms on long-term power the present power counts until the move ends. In another version
the power of the situation where the move ends has a weight of its own, too, as in an average of
the power at the beginning and at the end. Then a rule reads three numbers besides the wait: the
present power, the power at the end, and the long-term power there (`EndRule`).

* **Cuts leave no such weight.** Suppose that in a move without a wait the present power plays no
  role, that a move may be cut in two where power is still the present one, and that a common shift
  of all powers shifts the value. Then the power at the end is not read at all
  (`endPower_unread`), whatever the form of the rule. With the other axioms the rules of the note
  remain, and nothing else (`endAxioms_iff`).
* **For weights in a sum** the cut alone suffices if no weight is negative: the weight of the power
  at the end is 0 (`endWeight_zero`).
* **With a negative weight** it does not. The rule `riseRule a w` counts a rise of power by itself,
  with the factor `w`. It meets cuts, common shift and steady state (`riseRule_cut`,
  `riseRule_shift`, `riseRule_steady`), but in a move without a wait it reads the present power
  (`not_noTime_riseRule`).
* **An average is possible if the power at the cut lies between the two.** If power is taken to
  change evenly from the beginning to the end, `lineEnd` is the weight of the power at the end. It
  is positive (`lineEnd_pos`), and a cut at the power on the line leaves the value alone
  (`line_cut`).
-/

namespace SafeAgents

namespace WholeLow

variable {D : Type}

/-! ### Rules that read the power at the end -/

/-- **A rule for one move that reads the power at the end, too**: a function of the present power
and of the joint law of the wait, the power where the move ends, and the long-term power there.

* `D`: the durations

The result is the type of such functions. -/
abbrev EndRule (D : Type) : Type := ℝ → Meas ℝ (D × ℝ × ℝ) → ℝ

/-- **The law of one move with the power at its end**: a probability without negative waits.

* `D`: the durations (implicit)
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `lam`: the law of the wait, the power at the end and the later value

The result is a proposition, the conjunction of the fields. -/
structure IsEndLaw [Zero D] [LE D] (lam : Meas ℝ (D × ℝ × ℝ)) : Prop where
  /-- the law is a probability -/
  prob : Meas.IsProb lam
  /-- no wait with positive probability is negative -/
  wait_nonneg : ∀ m ∈ lam.support, 0 ≤ m.1

/-- the law of a move without the power at its end.

* `D`: the durations (implicit)
* `lam`: the law of the wait, the power at the end and the later value

The result is the law of the wait and the later value. -/
noncomputable def dropEnd (lam : Meas ℝ (D × ℝ × ℝ)) : Meas ℝ (D × ℝ) :=
  Meas.map (fun m => (m.1, m.2.2)) lam

/-- **The rule on moves that end at unchanged power.**

* `D`: the durations (implicit)
* `R`: the rule

The result is a rule that reads the present power, the wait and the later value. -/
noncomputable def EndRule.unchanged (R : EndRule D) : MoveRule D :=
  fun p lam => R p (Meas.map (fun m => (m.1, p, m.2)) lam)

/-- **No time, no power**: in a move that takes no time the present power plays no role.

* `D`: the durations (implicit)
* `[Zero D]`: the wait 0
* `R`: the rule

The result is that proposition: `p`, `p'` are two present powers, `μ` is the law of the power at the
end and of the later value. -/
def AxiomEndNoTime [Zero D] (R : EndRule D) : Prop :=
  ∀ (p p' : ℝ) (μ : Meas ℝ (ℝ × ℝ)), Meas.IsProb μ →
    R p (Meas.map (fun y => (0, y)) μ) = R p' (Meas.map (fun y => (0, y)) μ)

/-- **Cuts at unchanged power**: a move may be cut in two where power is still the present power
`p`. On the right the first move ends in a situation with the power `p` and with the long-term power
that the second move gives.

* `D`: the durations (implicit)
* `[Add D]`, `[Zero D]`, `[LE D]`: the durations
* `R`: the rule

The result is that proposition: `M` is the law of the first wait and of the law of the second
move. -/
def AxiomEndCut [Add D] [Zero D] [LE D] (R : EndRule D) : Prop :=
  ∀ (p : ℝ) (M : Meas ℝ (D × Meas ℝ (D × ℝ × ℝ))), Meas.IsProb M →
    (∀ m ∈ M.support, 0 ≤ m.1 ∧ IsEndLaw m.2) →
      R p (Meas.bind M fun m => Meas.map (fun n => (m.1 + n.1, n.2)) m.2) =
        R p (Meas.map (fun m => (m.1, p, R p m.2)) M)

/-- a map of a point mass.

* `α`, `β`: the points before and after (implicit)
* `f`: the map
* `a`: the point

The result is the point mass at `f a`. -/
theorem map_point {α β : Type} (f : α → β) (a : α) :
    Meas.map f (Meas.pure a : Meas ℝ α) = Meas.pure (f a) := by
  rw [Meas.map_eq_bind, Meas.pure_bind]

section Unread

variable [AddCommMonoid D] [PartialOrder D] {R : EndRule D}

/-- a move without a wait has the value of its end.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h1`: no time, no power
* `h2`: cuts at unchanged power
* `h3`: common shift, on moves that end at unchanged power
* `p`, `q`, `y`: the present power, the power at the end, the later value

The result is the equation. -/
theorem end_sure (h1 : AxiomEndNoTime R) (h2 : AxiomEndCut R) (h3 : AxiomShift R.unchanged)
    (p q y : ℝ) : R p (Meas.pure (0, q, y)) = y := by
  have free : ∀ p p' q x : ℝ, R p (Meas.pure (0, q, x)) = R p' (Meas.pure (0, q, x)) :=
    fun p p' q x => by
      have h := h1 p p' (Meas.pure (q, x)) (Meas.isProb_pure _)
      rwa [map_point] at h
  have twice : ∀ p q x : ℝ,
      R p (Meas.pure (0, p, R p (Meas.pure (0, q, x)))) = R p (Meas.pure (0, q, x)) :=
    fun p q x => by
      have h := h2 p (Meas.pure (0, Meas.pure (0, q, x))) (Meas.isProb_pure _) fun m hm => by
        rw [eq_of_mem_support_pure hm]
        exact ⟨le_rfl, Meas.isProb_pure _, fun n hn => by rw [eq_of_mem_support_pure hn]⟩
      rw [Meas.pure_bind, map_point, map_point] at h
      simpa using h.symm
  -- by the shift every value is taken
  set c : ℝ := y - R 0 (Meas.pure (0, 0, 0)) with hc
  have hit : R q (Meas.pure (0, c, c)) = y := by
    have h := h3 0 c (Meas.pure (0, 0)) (isMoveLaw_pure le_rfl 0)
    rw [map_point] at h
    simp only [EndRule.unchanged, map_point, zero_add] at h
    rw [free q c, h, hc]
    ring
  have h := twice q c c
  rwa [hit, free q p] at h

/-- **The power at the end of a move is not read.** This follows from three axioms, for a rule of
any form: no time, no power; cuts at unchanged power; common shift.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule (implicit)
* `h1`: in a move without a wait the present power plays no role
* `h2`: a move may be cut in two where power is still the present one
* `h3`: common shift, on moves that end at unchanged power
* `p`: the present power
* `lam`: the law of the move (implicit)
* `h`: it is one

The result is that the value is the one of the same move with the present power at its end. -/
theorem endPower_unread (h1 : AxiomEndNoTime R) (h2 : AxiomEndCut R) (h3 : AxiomShift R.unchanged)
    (p : ℝ) {lam : Meas ℝ (D × ℝ × ℝ)} (h : IsEndLaw lam) :
    R p lam = R.unchanged p (dropEnd lam) := by
  set M : Meas ℝ (D × Meas ℝ (D × ℝ × ℝ)) := Meas.map (fun m => (m.1, Meas.pure (0, m.2))) lam
    with hM
  have e1 : (Meas.bind M fun m => Meas.map (fun n => (m.1 + n.1, n.2)) m.2) = lam := by
    rw [hM, Meas.bind_eq_expect, Meas.expect_map]
    refine (Meas.expect_congr fun m _ => ?_).trans (Meas.bind_pure lam)
    simp [map_point]
  have e2 := h2 p M (h.prob.map _) fun m hm => by
    obtain ⟨n, hn, rfl⟩ := exists_of_mem_support_map hm
    exact ⟨h.wait_nonneg n hn, Meas.isProb_pure _, fun k hk => by rw [eq_of_mem_support_pure hk]⟩
  rw [e1] at e2
  rw [e2, EndRule.unchanged, dropEnd, hM, Meas.map_map, Meas.map_map]
  congr 2
  funext m
  exact Prod.ext rfl (Prod.ext rfl (end_sure h1 h2 h3 p m.2.1 m.2.2))

/-- **The axioms on long-term power for rules that may read the power at the end**: on moves that
end at unchanged power all axioms (L1) to (L6) hold; no time, no power and the cuts are asked of all
moves.

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `R`: the rule

The result is a proposition, the conjunction of the fields. -/
structure EndAxioms (R : EndRule D) : Prop where
  /-- in a move that takes no time the present power plays no role -/
  noTime : AxiomEndNoTime R
  /-- a move may be cut in two where power is still the present one -/
  cut : AxiomEndCut R
  /-- on moves that end at unchanged power the rule meets (L1) to (L6) -/
  unchanged : LowAxioms R.unchanged

/-- **Reading the power at the end leaves the rules of the note, and nothing else.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`, `[IsOrderedAddMonoid D]`: the durations
* `hD`: some duration is positive
* `R`: the rule

The result is: `R` meets the axioms exactly if it is a rule of the note, which does not read the
power at the end. -/
theorem endAxioms_iff [IsOrderedAddMonoid D] (hD : ∃ d : D, 0 < d) (R : EndRule D) :
    EndAxioms R ↔ ∃ (η : ℝ) (a : D → ℝ), 0 < η ∧ IsDisc a ∧
      ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ × ℝ)), IsEndLaw lam →
        R p lam = lowRule η a p (dropEnd lam) := by
  have drop : ∀ {lam : Meas ℝ (D × ℝ × ℝ)}, IsEndLaw lam → IsMoveLaw (dropEnd lam) := fun h =>
    ⟨h.prob.map _, fun m hm => by
      obtain ⟨n, hn, rfl⟩ := exists_of_mem_support_map hm
      exact h.wait_nonneg n hn⟩
  constructor
  · intro h
    obtain ⟨η, a, hη, ha, hR⟩ := (lowAxioms_iff hD _).1 h.unchanged
    refine ⟨η, a, hη, ha, fun p lam hl => ?_⟩
    rw [endPower_unread h.noTime h.cut h.unchanged.shift p hl, hR p _ (drop hl)]
  · rintro ⟨η, a, hη, ha, hR⟩
    have hL : LowAxioms (lowRule η a) := lowRule_axioms hD hη ha fun _ _ _ => rfl
    refine ⟨fun p p' μ hμ => ?_, fun p M hM h => ?_, lowRule_axioms hD hη ha fun p lam hl => ?_⟩
    · have hl : IsEndLaw (Meas.map (fun y => ((0 : D), y)) μ) := ⟨hμ.map _, fun m hm => by
        obtain ⟨n, -, rfl⟩ := exists_of_mem_support_map hm
        exact le_rfl⟩
      have e : dropEnd (Meas.map (fun y => ((0 : D), y)) μ) =
          afterWait 0 (Meas.map Prod.snd μ) := by
        rw [dropEnd, afterWait, Meas.map_map, Meas.map_map]
        rfl
      rw [hR p _ hl, hR p' _ hl, e]
      exact hL.noTime p p' _ (hμ.map _)
    · have hN : Meas.IsProb (Meas.map (fun m => (m.1, dropEnd m.2)) M) := hM.map _
      have hN' : ∀ m ∈ (Meas.map (fun m => (m.1, dropEnd m.2)) M).support,
          0 ≤ m.1 ∧ IsMoveLaw m.2 := fun m hm => by
        obtain ⟨n, hn, rfl⟩ := exists_of_mem_support_map hm
        exact ⟨(h n hn).1, drop (h n hn).2⟩
      have hl : IsEndLaw (Meas.bind M fun m => Meas.map (fun n => (m.1 + n.1, n.2)) m.2) :=
        ⟨hM.bind fun m hm => (h m hm).2.prob.map _, fun n hn => by
          obtain ⟨m, hm, hn⟩ := exists_of_mem_support_bind hn
          obtain ⟨n', hn', rfl⟩ := exists_of_mem_support_map hn
          exact add_nonneg (h m hm).1 ((h m hm).2.wait_nonneg n' hn')⟩
      have hr : IsEndLaw (Meas.map (fun m => (m.1, p, R p m.2)) M) := ⟨hM.map _, fun n hn => by
        obtain ⟨m, hm, rfl⟩ := exists_of_mem_support_map hn
        exact (h m hm).1⟩
      have e1 : dropEnd (Meas.bind M fun m => Meas.map (fun n => (m.1 + n.1, n.2)) m.2) =
          twoMoves (Meas.map (fun m => (m.1, dropEnd m.2)) M) := by
        rw [dropEnd, twoMoves, Meas.map_eq_bind, Meas.bind_assoc, Meas.bind_eq_expect,
          Meas.bind_eq_expect, Meas.expect_map]
        refine Meas.expect_congr fun m _ => ?_
        rw [← Meas.map_eq_bind, Meas.map_map]
        change _ = Meas.map _ (Meas.map _ m.2)
        rw [Meas.map_map]
        rfl
      have e2 : dropEnd (Meas.map (fun m => (m.1, p, R p m.2)) M) = Meas.map
          (fun m => (m.1, lowRule η a p m.2)) (Meas.map (fun m => (m.1, dropEnd m.2)) M) := by
        rw [dropEnd, Meas.map_map, Meas.map_map]
        refine Finsupp.mapDomain_congr fun m hm => ?_
        exact Prod.ext rfl (hR p _ (h m hm).2)
      rw [hR p _ hl, hR p _ hr, e1, e2]
      exact hL.cut p _ hN hN'
    · have e : dropEnd (Meas.map (fun m => (m.1, p, m.2)) lam) = lam := by
        rw [dropEnd, Meas.map_map]
        exact Finsupp.mapDomain_id
      rw [EndRule.unchanged, hR p _ ⟨hl.prob.map _, fun n hn => by
        obtain ⟨m, hm, rfl⟩ := exists_of_mem_support_map hn
        exact hl.wait_nonneg m hm⟩, e]

end Unread

/-! ### Weights in a sum -/

/-- **With weights that are not negative the cut alone gives the weight 0.** The value of a sure
move is `w₀(d) A + w₁(d) B + a(d) C`, where `A`, `B`, `C` stand for the present power, the power at
the end and the later value, each on the scale of the rule.

* `D`, `[AddMonoid D]`, `[Preorder D]`: the durations
* `w₀`, `w₁`, `a`: the three weights of a wait (implicit)
* `h0`, `h1`: without a wait the first two are not negative
* `h`: a move may be cut in two where power is still the present one
* `d`: the wait (implicit)
* `hd`: it is not negative

The result is `w₁ d = 0`. -/
theorem endWeight_zero [AddMonoid D] [Preorder D] {w₀ w₁ a : D → ℝ} (h0 : 0 ≤ w₀ 0) (h1 : 0 ≤ w₁ 0)
    (h : ∀ d d' : D, 0 ≤ d → 0 ≤ d' → ∀ A B C : ℝ, 0 < A → 0 < B → 0 < C →
      w₀ (d + d') * A + w₁ (d + d') * B + a (d + d') * C =
        w₀ d * A + w₁ d * A + a d * (w₀ d' * A + w₁ d' * B + a d' * C)) {d : D} (hd : 0 ≤ d) :
    w₁ d = 0 := by
  have hb : ∀ d d' : D, 0 ≤ d → 0 ≤ d' → w₁ (d + d') = a d * w₁ d' := fun d d' hd hd' => by
    linear_combination h d d' hd hd' 1 2 1 one_pos two_pos one_pos -
      h d d' hd hd' 1 1 1 one_pos one_pos one_pos
  have e1 := h 0 0 le_rfl le_rfl 1 1 1 one_pos one_pos one_pos
  have e2 := h 0 0 le_rfl le_rfl 2 1 1 two_pos one_pos one_pos
  have e3 := hb 0 0 le_rfl le_rfl
  rw [add_zero] at e1 e2 e3
  have hz : w₁ 0 = 0 := by
    have e4 : w₁ 0 + a 0 * w₀ 0 = 0 := by linear_combination e1 - e2
    by_contra hne
    have : a 0 = 1 := mul_right_cancel₀ hne (e3.symm.trans (one_mul _).symm)
    rw [this, one_mul] at e4
    exact hne (by linarith)
  have := hb d 0 hd le_rfl
  rwa [add_zero, hz, mul_zero] at this

/-- **A rule that counts a rise of power by itself**: a discounted sum of power, plus `w` times the
rise of power, the power at the end being discounted: the mean of
`(1 − a(d) − w a(d)) p + w a(d) q + a(d) x`.

* `D`: the durations (implicit)
* `a`: the discount of a wait
* `w`: the factor of the rise

The result is a rule that reads the power `q` at the end. -/
noncomputable def riseRule (a : D → ℝ) (w : ℝ) : EndRule D := fun p lam =>
  Meas.expect lam fun m => (1 - a m.1 - w * a m.1) * p + w * a m.1 * m.2.1 + a m.1 * m.2.2

/-- the rule on a sure move.

* `D`: the durations (implicit)
* `a`, `w`: the discount and the factor of the rise
* `p`, `d`, `q`, `x`: the present power, the wait, the power at the end, the later value

The result is the equation. -/
theorem riseRule_sure (a : D → ℝ) (w p : ℝ) (d : D) (q x : ℝ) :
    riseRule a w p (Meas.pure (d, q, x)) =
      (1 - a d - w * a d) * p + w * a d * q + a d * x := by
  rw [riseRule, Meas.expect_pure]


/-- **The rule that counts a rise allows cuts at unchanged power.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `a`: the discount (implicit)
* `ha`: it is one
* `w`: the factor of the rise

The result is `AxiomEndCut`. -/
theorem riseRule_cut [AddCommMonoid D] [PartialOrder D] {a : D → ℝ} (ha : IsDisc a) (w : ℝ) :
    AxiomEndCut (riseRule a w) := by
  intro p M _ h
  change Meas.expect _ _ = Meas.expect (Meas.map _ M) _
  rw [Meas.expect_bind, Meas.expect_map]
  refine Meas.expect_congr fun m hm => ?_
  rw [Meas.expect_map]
  have e := expect_const_add (h m hm).2.prob (a m.1) ((1 - a m.1) * p) fun n : D × ℝ × ℝ =>
    (1 - a n.1 - w * a n.1) * p + w * a n.1 * n.2.1 + a n.1 * n.2.2
  refine Eq.trans (Meas.expect_congr fun n hn => ?_) (e.trans ?_)
  · show (1 - a (m.1 + n.1) - w * a (m.1 + n.1)) * p + w * a (m.1 + n.1) * n.2.1 +
      a (m.1 + n.1) * n.2.2 = _
    rw [ha.add _ _ (h m hm).1 ((h m hm).2.wait_nonneg n hn)]
    ring
  · show _ = (1 - a m.1 - w * a m.1) * p + w * a m.1 * p + a m.1 * riseRule a w p m.2
    rw [riseRule]
    ring

/-- the rule that counts a rise is shifted with all powers.

* `D`: the durations (implicit)
* `a`, `w`: the discount and the factor of the rise
* `p`, `c`: the present power and the shift
* `d`, `q`, `x`: the wait, the power at the end, the later value

The result is the equation, for a sure move. -/
theorem riseRule_shift (a : D → ℝ) (w p c : ℝ) (d : D) (q x : ℝ) :
    riseRule a w (p + c) (Meas.pure (d, q + c, x + c)) =
      riseRule a w p (Meas.pure (d, q, x)) + c := by
  rw [riseRule_sure, riseRule_sure]
  ring

/-- the rule that counts a rise gives `p` if power stays at `p` and is `p` later.

* `D`: the durations (implicit)
* `a`, `w`: the discount and the factor of the rise
* `p`, `d`: the power and the wait

The result is the equation. -/
theorem riseRule_steady (a : D → ℝ) (w p : ℝ) (d : D) :
    riseRule a w p (Meas.pure (d, p, p)) = p := by
  rw [riseRule_sure]
  ring

/-- **With `w ≠ 0` the present power is read in a move without a wait.**

* `D`, `[AddCommMonoid D]`, `[PartialOrder D]`: the durations
* `a`: the discount (implicit)
* `ha`: it is one
* `w`: the factor of the rise (implicit)
* `hw`: it is not 0

The result is that `AxiomEndNoTime` fails. -/
theorem not_noTime_riseRule [AddCommMonoid D] [PartialOrder D] {a : D → ℝ} (ha : IsDisc a)
    {w : ℝ} (hw : w ≠ 0) : ¬ AxiomEndNoTime (riseRule a w) := fun h => by
  have e := h 0 1 (Meas.pure (0, 0)) (Meas.isProb_pure _)
  rw [map_point, riseRule_sure, riseRule_sure, ha.zero] at e
  exact hw (by linarith)

/-! ### The power at the cut on the line between the two ends -/

/-- **The weight of the power at the end, if power changes evenly during the move**: with the rate
`r` it is `∫₀^d r e^(−r t) (t/d) dt = (1 − e^(−r d)(1 + r d))/(r d)`.

* `r`: the rate
* `d`: the wait

The result is a real; the present power has the weight `1 − e^(−r d)` minus this. -/
noncomputable def lineEnd (r d : ℝ) : ℝ := (1 - Real.exp (-(r * d)) * (1 + r * d)) / (r * d)

/-- the weight of the power at the end is positive if power changes evenly.

* `r`, `d`: the rate and the wait (implicit)
* `hr`, `hd`: they are positive

The result is `0 < lineEnd r d`. -/
theorem lineEnd_pos {r d : ℝ} (hr : 0 < r) (hd : 0 < d) : 0 < lineEnd r d := by
  have hx := mul_pos hr hd
  refine div_pos (sub_pos.2 ?_) hx
  have h := mul_lt_mul_of_pos_left (Real.add_one_lt_exp hx.ne') (Real.exp_pos (-(r * d)))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm (r * d)] at h

/-- **An average of the power at the beginning and at the end allows cuts, if the power at the cut
lies on the line between the two.**

* `r`: the rate (implicit)
* `hr`: it is positive
* `d`, `d'`: the waits before and after the cut (implicit)
* `hd`, `hd'`: they are positive
* `A`, `B`, `C`: the present power, the power at the end and the later value, on the scale of the
  rule

The result is the equation: on the left the whole move, on the right the two parts, with the power
`(d' A + d B)/(d + d')` at the cut. -/
theorem line_cut {r d d' : ℝ} (hr : 0 < r) (hd : 0 < d) (hd' : 0 < d') (A B C : ℝ) :
    let w₀ := fun t => 1 - Real.exp (-(r * t)) - lineEnd r t
    let P := (d' * A + d * B) / (d + d')
    w₀ (d + d') * A + lineEnd r (d + d') * B + Real.exp (-(r * (d + d'))) * C =
      w₀ d * A + lineEnd r d * P +
        Real.exp (-(r * d)) * (w₀ d' * P + lineEnd r d' * B + Real.exp (-(r * d')) * C) := by
  intro w₀ P
  have e : Real.exp (-(r * (d + d'))) = Real.exp (-(r * d)) * Real.exp (-(r * d')) := by
    rw [← Real.exp_add]
    ring_nf
  have hs : d + d' ≠ 0 := (add_pos hd hd').ne'
  simp only [w₀, P, lineEnd, e]
  generalize Real.exp (-(r * d)) = x
  generalize Real.exp (-(r * d')) = y
  field_simp
  ring

end WholeLow

end SafeAgents

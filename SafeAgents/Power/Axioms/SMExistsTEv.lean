import SafeAgents.Power.Axioms.SMFirstTEv

/-!
# An object of the level T per event that meets the hypotheses of the level T

The trajectory-specific object of the third form of Proposition 5 per event,
`T = −λ ld Σ_k γ^(t_k − t_0) [d_k] 2^(−η P_k)`, written on every world model: the durations of
the events are read from the holds of the moves that end them (`smEvPairsW`), and on a timed
history they are the differences of the times of the start states (`smEvPairsW_eq`). So T per
event is the function `smThirdΦ` of the event pairs (`TimedSit.tpv_smEvTP`, `smEvTP_tpAt`).

For every aggregate `P` and `λ > 0`, `γ ∈ (0, 1)`, `η > 0` this object meets (T1-w), (T0-w),
the merge, (T2-w), (T3-w), (T4a), (T5-w), (T6-w) and (T7-w) per event (`smEvTP_axioms`), and it
has the third form (`smEvTP_thirdForm`). The compositions (T8-S) and (T8-SC) are in
`SafeAgents/Power/Axioms/SMExistsTPar.lean`.
-/

namespace SafeAgents

/-! ### The durations from the world model -/

/-- **the duration of a piece of a wait, if it is fixed**: `d` for `fixed d`, 0 for the clocks.

* `p`: the piece

The result is a real number. -/
def smFixedDur : WaitPiece ℝ → ℝ
  | .fixed d => d
  | _ => 0

/-- **the duration of a wait law**: the expectation of the sum of its fixed pieces.

* `l`: the wait law

The result is a real number. -/
noncomputable def smWaitDur (l : WaitLaw ℝ) : ℝ :=
  l.expect fun ps => (ps.map smFixedDur).sum

/-- **the duration of a fixed wait** is the wait.

* `d`: the duration

The result is `smWaitDur (WaitLaw.fixed d) = d`. -/
theorem smWaitDur_fixed (d : ℝ) : smWaitDur (WaitLaw.fixed d) = d := by
  simp [smWaitDur, WaitLaw.fixed, smFixedDur]

/-- **the event pairs read from the world model**: along a history, from the start `s` of the
current event, the value at `s` and the duration of the hold of the move that ends the event;
the last start state counts one unit.

* `S`, `X`: the signature and the states (implicit)
* `W`: the world model over ℝ
* `v`: the value read at each state
* `s`: the start of the current event
* `hist`: the moves from there

The result is the list of pairs (value, duration). -/
noncomputable def smEvPairsW {S : GameSig} {X : Type} (W : WorldModel S X ℝ) (v : X → ℝ) :
    X → List (Move S X) → List (ℝ × ℝ)
  | s, [] => [(v s, 1)]
  | s, m :: l => if W.wp m.e m.y = true then (v s, smWaitDur (W.hold m)) :: smEvPairsW W v m.dst l
      else smEvPairsW W v s l

/-- **On a timed history the pairs read from the world model are the event pairs**: a move that
ends an event holds for the time from its source to its landing state, and a move inside an
event keeps the time.

* `S`, `X`: the signature and the states (implicit)
* `W`: the world model over ℝ (implicit)
* `t`, `τ`: the time and the event times (implicit)
* `hT`: `W` is timed with fixed waits
* `v`: the value read at each state
* `hist`: the history
* `y`: its start
* `s`: the start of the current event
* `hts`: `y` has the time of `s`
* `hh`: `hist` is a history from `y`

The result is `smEvPairsW W v s hist = eventPairs v t (s :: landing states of the events)`. -/
theorem smEvPairsW_eq {S : GameSig} {X : Type} {W : WorldModel S X ℝ} {t τ : X → ℝ}
    (hT : W.toEventGameForm.Timed WaitLaw.fixed t τ) (v : X → ℝ) :
    ∀ (hist : List (Move S X)) (y s : X), t y = t s → W.IsHistory y hist →
      smEvPairsW W v s hist
        = eventPairs v t (s :: (hist.filter fun m => W.wp m.e m.y).map Move.dst)
  | [], _, s, _, _ => by simp [smEvPairsW, eventPairs]
  | m :: l, y, s, hts, ⟨hsrc, hm, hl⟩ => by
    by_cases hw : W.wp m.e m.y = true
    · have hhold := (hT.time m hm).1 hw
      simp only [smEvPairsW, hw, ↓reduceIte, List.filter_cons, List.map_cons]
      rw [eventPairs, smEvPairsW_eq hT v l m.dst m.dst rfl hl]
      congr 2
      rw [hhold, smWaitDur_fixed, hsrc, hts]
    · have htt := (hT.time m hm).2 (by simpa using hw)
      simp only [smEvPairsW, hw, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      exact smEvPairsW_eq hT v l m.dst s (by rw [htt, hsrc, hts]) hl

/-! ### The function of the pairs -/

/-- **the sum per event of the third form**: `Σ_k γ^(t_k − t_0) [d_k] 2^(−η y_k)` for the pairs
`(y_k, d_k)`.

* `γ`: the discount factor
* `η`: the rate
* `ps`: the pairs (value, duration)

The result is that sum, a real number. -/
noncomputable def smEvE (γ η : ℝ) (ps : List (ℝ × ℝ)) : ℝ :=
  evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2))

/-- **the third form of Proposition 5 per event**: `−λ ld` of `smEvE`.

* `lam`: the factor `λ`
* `γ`: the discount factor
* `η`: the rate
* `ps`: the pairs (value, duration)

The result is `−λ ld Σ_k γ^(t_k − t_0) [d_k] 2^(−η y_k)`. -/
noncomputable def smThirdΦ (lam γ η : ℝ) (ps : List (ℝ × ℝ)) : ℝ :=
  -(lam * Real.logb 2 (smEvE γ η ps))

/-- **the trajectory-specific object of the third form per event**: `smThirdΦ` of the pairs read
from the world model with the values of `P`. The rule is that of `P`.

* `P`: the aggregate object (level P) over ℝ
* `lam`: the factor `λ`
* `γ`: the discount factor
* `η`: the rate

The result is a trajectory-specific object over ℝ. -/
noncomputable def smEvTP (P : PPObject ℝ) (lam γ η : ℝ) : TPObject ℝ where
  rule := P.rule
  val := fun {_ _ _ _} W H π who x hist => smThirdΦ lam γ η (smEvPairsW W (P.val W H π who) x hist)

/-- **T of the object along a timed history** is `smThirdΦ` of the event pairs.

* `P`: the aggregate object over ℝ
* `lam`, `γ`, `η`: the parameters of the form
* `σ`: the timed situation
* `hT`: `σ` is timed with fixed waits
* `x`: the start (implicit)
* `hist`: the history (implicit)
* `hh`: `hist` is a history from `x`

The result is `σ.tpv (smEvTP P λ γ η) x hist = smThirdΦ λ γ η (eventPairs (σ.ppv P) σ.t
(σ.W.startSeq x hist))`. -/
theorem TimedSit.tpv_smEvTP (P : PPObject ℝ) (lam γ η : ℝ) (σ : TimedSit ℝ)
    (hT : σ.W.toEventGameForm.Timed WaitLaw.fixed σ.t σ.τ) {x : σ.X}
    {hist : List (Move σ.S σ.X)} (hh : σ.W.IsHistory x hist) :
    σ.tpv (smEvTP P lam γ η) x hist
      = smThirdΦ lam γ η (eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist)) :=
  congrArg (smThirdΦ lam γ η) (smEvPairsW_eq hT _ hist x x rfl hh)

/-- **The realised pairs of the object**: the value is `smThirdΦ` of the pairs, and the pairs are
a list of a play.

* `P`: the aggregate object over ℝ (implicit)
* `lam`, `γ`, `η`: the parameters of the form (implicit)
* `ps`: the pairs (implicit)
* `v`: the value (implicit)
* `h`: `SMTPAtEv P (smEvTP P λ γ η) ps v`

The result is `v = smThirdΦ λ γ η ps ∧ EvValid ps`. -/
theorem smEvTP_tpAt {P : PPObject ℝ} {lam γ η : ℝ} {ps : List (ℝ × ℝ)} {v : ℝ}
    (h : SMTPAtEv P (smEvTP P lam γ η) ps v) : v = smThirdΦ lam γ η ps ∧ EvValid ps := by
  refine ⟨?_, smTPAtEv_valid h⟩
  obtain ⟨σ, x, hist, hA, -, -, hP, rfl, rfl⟩ := h
  exact σ.tpv_smEvTP P lam γ η hA.2 hP.2.1

/-! ### The sum per event -/

/-- **the sum per event of a concatenation**: the sum of the first part, then that of the second
discounted by the total duration of the first, for `γ > 0`.

* `γ`: the discount factor
* `hγ`: `0 < γ`
* `ps`, `qs`: the two parts

The result is `evDiscSum γ (ps ++ qs) = evDiscSum γ ps + γ^(Σ d(ps)) evDiscSum γ qs`. -/
theorem evDiscSum_append {γ : ℝ} (hγ : 0 < γ) (ps qs : List (ℝ × ℝ)) :
    evDiscSum γ (ps ++ qs) = evDiscSum γ ps + γ ^ (ps.map Prod.snd).sum * evDiscSum γ qs := by
  induction ps with
  | nil => simp [evDiscSum]
  | cons p ps ih =>
    rw [List.cons_append, evDiscSum, ih, evDiscSum, List.map_cons, List.sum_cons,
      Real.rpow_add hγ]
    ring

/-- **`smEvE` of a concatenation**, as `evDiscSum_append`.

* `γ`, `η`: the discount factor and the rate (implicit)
* `hγ`: `0 < γ`
* `ps`, `qs`: the two parts

The result is `smEvE γ η (ps ++ qs) = smEvE γ η ps + γ^(Σ d(ps)) smEvE γ η qs`. -/
theorem smEvE_append {γ η : ℝ} (hγ : 0 < γ) (ps qs : List (ℝ × ℝ)) :
    smEvE γ η (ps ++ qs) = smEvE γ η ps + γ ^ (ps.map Prod.snd).sum * smEvE γ η qs := by
  unfold smEvE
  rw [List.map_append, evDiscSum_append hγ, List.map_map]
  rfl

/-- **`smEvE` of a list with a first pair**.

* `γ`, `η`: the discount factor and the rate
* `z`, `d`: the first pair
* `ps`: the later pairs

The result is `smEvE γ η ((z, d) :: ps) = [d] 2^(−η z) + γ^d smEvE γ η ps`. -/
theorem smEvE_cons (γ η z d : ℝ) (ps : List (ℝ × ℝ)) :
    smEvE γ η ((z, d) :: ps)
      = (1 - γ ^ d) / (1 - γ) * (2 : ℝ) ^ (-(η * z)) + γ ^ d * smEvE γ η ps :=
  rfl

/-- **the weight `[d]` is not negative** for `d ≥ 0` and `γ ∈ (0, 1)`.

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `d`: the duration (implicit)
* `hd`: `0 ≤ d`

The result is `0 ≤ (1 − γ^d)/(1 − γ)`. -/
theorem smBracket_nonneg {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ (1 - γ ^ d) / (1 - γ) :=
  div_nonneg (sub_nonneg.2 (Real.rpow_le_one hγ.le hγ1.le hd)) (sub_pos.2 hγ1).le

/-- **the weight `[d]` is positive** for `d > 0` and `γ ∈ (0, 1)`.

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `d`: the duration (implicit)
* `hd`: `0 < d`

The result is `0 < (1 − γ^d)/(1 − γ)`. -/
theorem smBracket_pos {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) {d : ℝ} (hd : 0 < d) :
    0 < (1 - γ ^ d) / (1 - γ) :=
  div_pos (sub_pos.2 (Real.rpow_lt_one hγ.le hγ1 hd)) (sub_pos.2 hγ1)

/-- **`smEvE` is positive on a list of a play**.

* `γ`, `η`: the discount factor and the rate (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `ps`: the pairs (implicit)
* `h`: `EvValid ps`

The result is `0 < smEvE γ η ps`. -/
theorem smEvE_pos {γ η : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1) {ps : List (ℝ × ℝ)} (h : EvValid ps) :
    0 < smEvE γ η ps := by
  obtain ⟨qs, y, rfl, hq⟩ := h
  induction qs with
  | nil =>
    rw [List.nil_append, smEvE_cons, Real.rpow_one, div_self (sub_pos.2 hγ1).ne']
    simp only [smEvE, List.map_nil, evDiscSum, mul_zero, add_zero, one_mul]
    exact Real.rpow_pos_of_pos two_pos _
  | cons p qs ih =>
    obtain ⟨z, d⟩ := p
    have hd : 0 ≤ d := hq _ List.mem_cons_self
    rw [List.cons_append, smEvE_cons]
    have := ih fun p hp => hq p (List.mem_cons_of_mem _ hp)
    have h1 := mul_nonneg (smBracket_nonneg hγ hγ1 hd) (Real.rpow_pos_of_pos two_pos (-(η * z))).le
    have h2 := mul_pos (Real.rpow_pos_of_pos hγ d) this
    linarith

/-- **shifting every value by `δ` multiplies `smEvE` by `2^(−η δ)`**.

* `γ`, `η`: the discount factor and the rate
* `δ`: the shift
* `ps`: the pairs

The result is `smEvE γ η (ps shifted by δ) = 2^(−η δ) smEvE γ η ps`. -/
theorem smEvE_shift (γ η δ : ℝ) (ps : List (ℝ × ℝ)) :
    smEvE γ η (ps.map fun p => (p.1 + δ, p.2)) = (2 : ℝ) ^ (-(η * δ)) * smEvE γ η ps := by
  induction ps with
  | nil => simp [smEvE, evDiscSum]
  | cons p ps ih =>
    obtain ⟨z, d⟩ := p
    rw [List.map_cons, smEvE_cons, smEvE_cons, ih,
      show -(η * (z + δ)) = -(η * δ) + -(η * z) by ring, Real.rpow_add two_pos]
    ring

/-- **The order of the form is the reverse order of the sums**, for `λ > 0` and positive sums.

* `lam`, `γ`, `η`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `ps`, `qs`: the two lists (implicit)
* `hp`, `hq`: their sums are positive

The result is `smThirdΦ λ γ η ps < smThirdΦ λ γ η qs ↔ smEvE γ η qs < smEvE γ η ps`. -/
theorem smThirdΦ_lt_iff {lam γ η : ℝ} (hl : 0 < lam) {ps qs : List (ℝ × ℝ)}
    (hp : 0 < smEvE γ η ps) (hq : 0 < smEvE γ η qs) :
    smThirdΦ lam γ η ps < smThirdΦ lam γ η qs ↔ smEvE γ η qs < smEvE γ η ps := by
  unfold smThirdΦ
  rw [neg_lt_neg_iff, mul_lt_mul_iff_of_pos_left hl, Real.logb_lt_logb_iff one_lt_two hq hp]

/-- **`smEvE` is continuous in the values and the durations** (lists of the same length,
`NearList` entry by entry), for `γ > 0`.

* `γ`, `η`: the discount factor and the rate (implicit)
* `hγ`: `0 < γ`
* `ps`: the list
* `ε`: the tolerance
* `hε`: `0 < ε`

The result is a `δ > 0` such that every list `qs` whose values and durations are within `δ` of
those of `ps` has `|smEvE γ η qs − smEvE γ η ps| < ε`. -/
theorem smEvE_near {γ η : ℝ} (hγ : 0 < γ) (ps : List (ℝ × ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ qs : List (ℝ × ℝ),
      NearList δ (ps.map Prod.fst) (qs.map Prod.fst) →
      NearList δ (ps.map Prod.snd) (qs.map Prod.snd) →
      |smEvE γ η qs - smEvE γ η ps| < ε := by
  induction ps with
  | nil =>
    intro ε hε
    refine ⟨1, one_pos, fun qs h1 _ => ?_⟩
    rcases qs with _ | ⟨q, qs⟩
    · simpa [smEvE, evDiscSum] using hε
    · exact absurd h1.length_eq (by simp)
  | cons p ps ih =>
    intro ε hε
    obtain ⟨z, d⟩ := p
    set F : ℝ × ℝ × ℝ → ℝ := fun q =>
      (1 - γ ^ q.2.1) / (1 - γ) * (2 : ℝ) ^ (-(η * q.1)) + γ ^ q.2.1 * q.2.2 with hF
    have hg : Continuous fun q : ℝ × ℝ × ℝ => γ ^ q.2.1 :=
      continuous_const.rpow (continuous_fst.comp continuous_snd) fun _ => Or.inl hγ.ne'
    have he : Continuous fun q : ℝ × ℝ × ℝ => (2 : ℝ) ^ (-(η * q.1)) :=
      continuous_const.rpow (continuous_const.mul continuous_fst).neg fun _ =>
        Or.inl two_ne_zero
    have hc : Continuous F :=
      (((continuous_const.sub hg).div_const _).mul he).add
        (hg.mul (continuous_snd.comp continuous_snd))
    obtain ⟨ε₁, hε₁, h₁⟩ := Metric.continuousAt_iff.1
      (hc.continuousAt (x := (z, d, smEvE γ η ps))) ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ := ih ε₁ hε₁
    refine ⟨min ε₁ δ₂, lt_min hε₁ hδ₂, fun qs hn1 hn2 => ?_⟩
    rcases qs with _ | ⟨⟨z', d'⟩, qs⟩
    · exact absurd hn1.length_eq (by simp)
    · simp only [List.map_cons, NearList, List.forall₂_cons] at hn1 hn2
      have e3 := h₂ qs (hn1.2.imp fun _ _ h => lt_of_lt_of_le h (min_le_right _ _))
        (hn2.2.imp fun _ _ h => lt_of_lt_of_le h (min_le_right _ _))
      have hd : dist ((z', d', smEvE γ η qs) : ℝ × ℝ × ℝ) (z, d, smEvE γ η ps) < ε₁ := by
        rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
        refine max_lt ?_ (max_lt ?_ e3)
        · rw [abs_sub_comm]; exact lt_of_lt_of_le hn1.1 (min_le_left _ _)
        · rw [abs_sub_comm]; exact lt_of_lt_of_le hn2.1 (min_le_left _ _)
      have := h₁ hd
      rwa [Real.dist_eq] at this

/-! ### The axioms of the level T per event -/

section Axioms

variable {P : PPObject ℝ} {lam γ η : ℝ}

/-- **(T1-w) per event** for the object: its value is a function of the pairs.

* `P`: the aggregate object over ℝ (implicit)
* `lam`, `γ`, `η`: the parameters of the form (implicit)

The result is `AxiomT1wEv P (smEvTP P λ γ η)`. -/
theorem smEvTP_axiomT1w : AxiomT1wEv P (smEvTP P lam γ η) := fun _ _ _ h h' =>
  (smEvTP_tpAt h).1.trans (smEvTP_tpAt h').1.symm

/-- **(T0-w) per event** for the object: a pair of duration 0 adds nothing to the sum.

* `P`: the aggregate object over ℝ (implicit)
* `lam`, `γ`, `η`: the parameters of the form (implicit)
* `hγ`: `0 < γ`

The result is `AxiomT0wEv P (smEvTP P λ γ η)`. -/
theorem smEvTP_axiomT0w (hγ : 0 < γ) : AxiomT0wEv P (smEvTP P lam γ η) := by
  intro a b x v v' h h'
  rw [(smEvTP_tpAt h).1, (smEvTP_tpAt h').1]
  unfold smThirdΦ
  rw [smEvE_append hγ, smEvE_append hγ,
    show smEvE γ η ((x, 0) :: b) = smEvE γ η b from evDiscSum_zero_dur γ _ _]

/-- **the merge per event** for the object (`evDiscSum_merge`).

* `P`: the aggregate object over ℝ (implicit)
* `lam`, `γ`, `η`: the parameters of the form (implicit)
* `hγ`: `0 < γ`

The result is `AxiomTMergeEv P (smEvTP P λ γ η)`. -/
theorem smEvTP_axiomTMerge (hγ : 0 < γ) : AxiomTMergeEv P (smEvTP P lam γ η) := by
  intro a b x d d' v v' _ _ h h'
  rw [(smEvTP_tpAt h).1, (smEvTP_tpAt h').1]
  unfold smThirdΦ
  rw [smEvE_append hγ, smEvE_append hγ,
    show smEvE γ η ((x, d) :: (x, d') :: b) = smEvE γ η ((x, d + d') :: b) from
      evDiscSum_merge γ hγ _ d d' _]

/-- **(T2-w) per event** for the object: strictly increasing in the value of a pair of positive
duration (the sum falls, `η > 0`), and continuous (`smEvE_near` and the continuity of `ld` at a
positive sum).

* `P`: the aggregate object over ℝ (implicit)
* `lam`, `γ`, `η`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hη`: `0 < η`

The result is `AxiomT2wEv P (smEvTP P λ γ η)`. -/
theorem smEvTP_axiomT2w (hl : 0 < lam) (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) :
    AxiomT2wEv P (smEvTP P lam γ η) := by
  refine ⟨fun a b x y d v w hd hv hw hxy => ?_, fun ps v hv ε hε => ?_⟩
  · obtain ⟨rfl, hv'⟩ := smEvTP_tpAt hv
    obtain ⟨rfl, hw'⟩ := smEvTP_tpAt hw
    refine (smThirdΦ_lt_iff hl (smEvE_pos hγ hγ1 hv') (smEvE_pos hγ hγ1 hw')).2 ?_
    rw [smEvE_append hγ, smEvE_append hγ, smEvE_cons, smEvE_cons]
    have hX : (2 : ℝ) ^ (-(η * y)) < (2 : ℝ) ^ (-(η * x)) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
    have := mul_pos (Real.rpow_pos_of_pos hγ (a.map Prod.snd).sum)
      (mul_pos (smBracket_pos hγ hγ1 hd) (sub_pos.2 hX))
    nlinarith
  · obtain ⟨rfl, hv'⟩ := smEvTP_tpAt hv
    have hE := smEvE_pos (η := η) hγ hγ1 hv'
    obtain ⟨ε₁, hε₁, h₁⟩ := Metric.continuousAt_iff.1
      (Real.continuousAt_logb (b := 2) hE.ne') (ε / lam) (div_pos hε hl)
    obtain ⟨δ, hδ, h₂⟩ := smEvE_near (η := η) hγ ps ε₁ hε₁
    refine ⟨δ, hδ, fun qs v' hv'' hn1 hn2 => ?_⟩
    rw [(smEvTP_tpAt hv'').1]
    have := h₁ (x := smEvE γ η qs) (by rw [Real.dist_eq]; exact h₂ qs hn1 hn2)
    rw [Real.dist_eq, lt_div_iff₀ hl] at this
    unfold smThirdΦ
    rw [show -(lam * Real.logb 2 (smEvE γ η qs)) - -(lam * Real.logb 2 (smEvE γ η ps))
      = -(lam * (Real.logb 2 (smEvE γ η qs) - Real.logb 2 (smEvE γ η ps))) by ring, abs_neg,
      abs_mul, abs_of_pos hl]
    linarith

/-- **(T3-w) per event** for the object: the difference of the two sums does not depend on the
common value `z`.

* `P`: the aggregate object over ℝ (implicit)
* `lam`, `γ`, `η`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`

The result is `AxiomT3wEv P (smEvTP P λ γ η)`. -/
theorem smEvTP_axiomT3w (hl : 0 < lam) (hγ : 0 < γ) (hγ1 : γ < 1) :
    AxiomT3wEv P (smEvTP P lam γ η) := by
  intro a b a' b' z z' d v w v' w' hs h1 h2 h3 h4
  obtain ⟨rfl, k1⟩ := smEvTP_tpAt h1
  obtain ⟨rfl, k2⟩ := smEvTP_tpAt h2
  obtain ⟨rfl, k3⟩ := smEvTP_tpAt h3
  obtain ⟨rfl, k4⟩ := smEvTP_tpAt h4
  rw [smThirdΦ_lt_iff hl (smEvE_pos hγ hγ1 k1) (smEvE_pos hγ hγ1 k2),
    smThirdΦ_lt_iff hl (smEvE_pos hγ hγ1 k3) (smEvE_pos hγ hγ1 k4)]
  have e : smEvE γ η (a ++ (z, d) :: b) - smEvE γ η (a' ++ (z, d) :: b')
      = smEvE γ η (a ++ (z', d) :: b) - smEvE γ η (a' ++ (z', d) :: b') := by
    simp only [smEvE_append hγ, smEvE_cons, hs]
    ring
  constructor <;> intro h <;> linarith

/-- **(T4a) per event** for the object: a last pair `(y, 1)` adds `γ^D 2^(−η y)` to the sum,
which tends to 0 as `y` grows (`η > 0`).

* `P`: the aggregate object over ℝ (implicit)
* `lam`, `γ`, `η`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hη`: `0 < η`

The result is `AxiomT4aEv P (smEvTP P λ γ η)`. -/
theorem smEvTP_axiomT4a (hl : 0 < lam) (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) :
    AxiomT4aEv P (smEvTP P lam γ η) := by
  intro ps v hv ε hε
  obtain ⟨rfl, hv'⟩ := smEvTP_tpAt hv
  have hE := smEvE_pos (η := η) hγ hγ1 hv'
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.continuousAt_iff.1
    (Real.continuousAt_logb (b := 2) hE.ne') (ε / lam) (div_pos hε hl)
  set D := (ps.map Prod.snd).sum
  have hD := Real.rpow_pos_of_pos hγ D
  refine ⟨-Real.logb 2 (ε₁ / γ ^ D) / η, fun y v' hv'' hB => ?_⟩
  rw [(smEvTP_tpAt hv'').1]
  have hy : (2 : ℝ) ^ (-(η * y)) < ε₁ / γ ^ D := by
    rw [div_lt_iff₀ hη] at hB
    calc (2 : ℝ) ^ (-(η * y)) < (2 : ℝ) ^ (Real.logb 2 (ε₁ / γ ^ D)) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = ε₁ / γ ^ D := Real.rpow_logb two_pos (by norm_num) (div_pos hε₁ hD)
  have e : smEvE γ η (ps ++ [(y, 1)]) = smEvE γ η ps + γ ^ D * (2 : ℝ) ^ (-(η * y)) := by
    rw [smEvE_append hγ, smEvE_cons, Real.rpow_one, div_self (sub_pos.2 hγ1).ne',
      show smEvE γ η [] = 0 from rfl, mul_zero, add_zero, one_mul]
  have hsmall : |smEvE γ η (ps ++ [(y, 1)]) - smEvE γ η ps| < ε₁ := by
    rw [e, add_sub_cancel_left, abs_of_pos (mul_pos hD (Real.rpow_pos_of_pos two_pos _)),
      mul_comm]
    exact (lt_div_iff₀ hD).1 hy
  have := h₁ (x := smEvE γ η (ps ++ [(y, 1)])) (by rw [Real.dist_eq]; exact hsmall)
  rw [Real.dist_eq, lt_div_iff₀ hl] at this
  unfold smThirdΦ
  rw [show -(lam * Real.logb 2 (smEvE γ η (ps ++ [(y, 1)]))) - -(lam * Real.logb 2 (smEvE γ η ps))
    = -(lam * (Real.logb 2 (smEvE γ η (ps ++ [(y, 1)])) - Real.logb 2 (smEvE γ η ps))) by ring,
    abs_neg, abs_mul, abs_of_pos hl]
  linarith

/-- **(T5-w) per event** for the object: a common first pair multiplies the later sum by `γ^d`
and adds the same term.

* `P`: the aggregate object over ℝ (implicit)
* `lam`, `γ`, `η`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`

The result is `AxiomT5wEv P (smEvTP P λ γ η)`. -/
theorem smEvTP_axiomT5w (hl : 0 < lam) (hγ : 0 < γ) (hγ1 : γ < 1) :
    AxiomT5wEv P (smEvTP P lam γ η) := by
  intro ps qs z d a b a' b' ha hb ha' hb'
  obtain ⟨rfl, k1⟩ := smEvTP_tpAt ha
  obtain ⟨rfl, k2⟩ := smEvTP_tpAt hb
  obtain ⟨rfl, k3⟩ := smEvTP_tpAt ha'
  obtain ⟨rfl, k4⟩ := smEvTP_tpAt hb'
  rw [smThirdΦ_lt_iff hl (smEvE_pos hγ hγ1 k1) (smEvE_pos hγ hγ1 k2),
    smThirdΦ_lt_iff hl (smEvE_pos hγ hγ1 k3) (smEvE_pos hγ hγ1 k4), smEvE_cons, smEvE_cons,
    add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left (Real.rpow_pos_of_pos hγ d)]

/-- **(T6-w) per event** for the object: the two sums differ by `[d] (1 − γ^d)` times the gap of
`2^(−η ·)`, which is positive.

* `P`: the aggregate object over ℝ (implicit)
* `lam`, `γ`, `η`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hη`: `0 < η`

The result is `AxiomT6wEv P (smEvTP P λ γ η)`. -/
theorem smEvTP_axiomT6w (hl : 0 < lam) (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) :
    AxiomT6wEv P (smEvTP P lam γ η) := by
  intro zs x y d a b hxy hd ha hb
  obtain ⟨rfl, k1⟩ := smEvTP_tpAt ha
  obtain ⟨rfl, k2⟩ := smEvTP_tpAt hb
  refine (smThirdΦ_lt_iff hl (smEvE_pos hγ hγ1 k1) (smEvE_pos hγ hγ1 k2)).2 ?_
  rw [smEvE_cons, smEvE_cons, smEvE_cons, smEvE_cons]
  have hX : (2 : ℝ) ^ (-(η * y)) < (2 : ℝ) ^ (-(η * x)) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
  have := mul_pos (mul_pos (smBracket_pos hγ hγ1 hd) (sub_pos.2 hX))
    (sub_pos.2 (Real.rpow_lt_one hγ.le hγ1 hd))
  nlinarith

/-- **(T7-w) per event** for the object: lowering every value by `δ` adds `λ η δ` to T.

* `P`: the aggregate object over ℝ (implicit)
* `lam`, `γ`, `η`: the parameters of the form (implicit)
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`

The result is `AxiomT7wEv P (smEvTP P λ γ η)`. -/
theorem smEvTP_axiomT7w (hγ : 0 < γ) (hγ1 : γ < 1) : AxiomT7wEv P (smEvTP P lam γ η) := by
  have key : ∀ {ps : List (ℝ × ℝ)} {a a' δ : ℝ}, SMTPAtEv P (smEvTP P lam γ η) ps a →
      SMTPAtEv P (smEvTP P lam γ η) (ps.map fun p => (p.1 + δ, p.2)) a' →
      a' = a + lam * η * δ := by
    intro ps a a' δ h h'
    obtain ⟨rfl, k⟩ := smEvTP_tpAt h
    rw [(smEvTP_tpAt h').1]
    unfold smThirdΦ
    rw [smEvE_shift, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne'
      (smEvE_pos hγ hγ1 k).ne', Real.logb_rpow two_pos (by norm_num)]
    ring
  intro ps qs δ a b a' b' _ _ ha hb ha' hb' hab
  rw [key ha ha', key hb hb']
  linarith

/-- **The object has the third form of Proposition 5 per event**, for `λ > 0`, `γ ∈ (0, 1)` and
`η > 0`.

* `P`: the aggregate object over ℝ (implicit)
* `lam`, `γ`, `η`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hη`: `0 < η`

The result is `SMTPThirdFormEv P (smEvTP P λ γ η)`. -/
theorem smEvTP_thirdForm (hl : 0 < lam) (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) :
    SMTPThirdFormEv P (smEvTP P lam γ η) :=
  ⟨lam, γ, η, hl, hγ, hγ1, hη, fun _ _ h => (smEvTP_tpAt h).1⟩

/-- **The object meets the hypotheses of the level T per event except the compositions**: (T1-w),
(T0-w), the merge, (T2-w), (T3-w), (T5-w), (T6-w), (T7-w) and (T4a), for every aggregate `P`.

* `P`: the aggregate object over ℝ (implicit)
* `lam`, `γ`, `η`: the parameters of the form (implicit)
* `hl`: `0 < λ`
* `hγ`: `0 < γ`
* `hγ1`: `γ < 1`
* `hη`: `0 < η`

The result is the conjunction of those nine hypotheses for `smEvTP P λ γ η`. -/
theorem smEvTP_axioms (hl : 0 < lam) (hγ : 0 < γ) (hγ1 : γ < 1) (hη : 0 < η) :
    AxiomT1wEv P (smEvTP P lam γ η) ∧ AxiomT0wEv P (smEvTP P lam γ η) ∧
      AxiomTMergeEv P (smEvTP P lam γ η) ∧ AxiomT2wEv P (smEvTP P lam γ η) ∧
      AxiomT3wEv P (smEvTP P lam γ η) ∧ AxiomT5wEv P (smEvTP P lam γ η) ∧
      AxiomT6wEv P (smEvTP P lam γ η) ∧ AxiomT7wEv P (smEvTP P lam γ η) ∧
      AxiomT4aEv P (smEvTP P lam γ η) :=
  ⟨smEvTP_axiomT1w, smEvTP_axiomT0w hγ, smEvTP_axiomTMerge hγ, smEvTP_axiomT2w hl hγ hγ1 hη,
    smEvTP_axiomT3w hl hγ hγ1, smEvTP_axiomT5w hl hγ hγ1, smEvTP_axiomT6w hl hγ hγ1 hη,
    smEvTP_axiomT7w hγ hγ1, smEvTP_axiomT4a hl hγ hγ1 hη⟩

end Axioms

end SafeAgents

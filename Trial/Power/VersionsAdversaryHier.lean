import SafeAgents.Power.WholeLowMetric
import Trial.Power.VersionsAdversary

/-!
# The worst and the best that people may do for long-term power, on a hierarchy of models

`Trial/Power/VersionsAdversary.lean` finds the greatest value `V_L` over all that people may do.
Here this is read in three ways.

* **Long-term power** (`isLeast_worstLong`): `L = −(1/η) log₂ V_L` falls when `V_L` grows. So the
  same recursion gives the least long-term power that people can bring about.
* **People who steer towards keeping their power** (`isLeast_bestLow`, `bestLow_move`): the least
  value `V_L` is found in the same way, with the least instead of the greatest value of an act.
  Again a behaviour that reads only the present situation is enough.
* **A hierarchy of models** (`lowCount_eq_lowPlay`): long-term power as defined there is the value
  of one behaviour, the usual one. So for every usual behaviour from the lists it is between the
  best and the worst case (`metricVL_mem`), and it is the worst case if the usual behaviour is the
  worst rule (`exists_worst_usual`).
-/

namespace SafeAgents

open Responsibility

namespace WholeLow

variable {S C D : Type} {G : PeopleMay S C D} {N : LowRead S D}

/-! ### Long-term power -/

/-- **the value `V_L` is positive** if the values at the end are positive, nothing counts negatively
and every time leaves something of what comes after it.

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `hG`: the laws of the data
* `h0`: the values at the end are positive
* `h1`: in each move that is possible the stay does not count negatively, and the discount factor is
  positive
* `ν`: how people behave (implicit)
* `hν`: they behave only as they may
* `s`, `past`: the situation, and what has happened before

The result is the inequality for each situation and each course before it. -/
theorem lowPlay_pos (hG : G.Ok) (h0 : ∀ s, G.ends s → 0 < N.edge s)
    (h1 : ∀ s, ¬ G.ends s → ∀ c ∈ G.may s, ∀ m ∈ (G.law s c).support,
      0 ≤ N.low s * N.stay m.1 ∧ 0 < N.disc m.1)
    {ν : Conduct S C D} (hν : G.Allows ν) : ∀ s past, 0 < lowPlay G N ν s past := by
  intro s
  induction h : G.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro past
    by_cases hs : G.ends s
    · rw [lowPlay_end ν hs]
      exact h0 s hs
    · rw [lowPlay_move hG hν hs]
      obtain ⟨h2, h3⟩ := hν past s hs
      have h4 : ∀ {X : Type} {d : Meas ℝ X} {f : X → ℝ}, Meas.IsProb d →
          (∀ a ∈ d.support, 0 < f a) → 0 < Meas.expect d f := by
        intro X d f hd hf
        have h5 : d.support.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro h6
          have h7 : Meas.mass d = 0 := by simp [Meas.mass, Finsupp.sum, h6]
          exact one_ne_zero (hd.2.symm.trans h7)
        exact Finset.sum_pos (fun a ha => mul_pos (lt_of_le_of_ne ((Meas.nonNeg_iff d).1 hd.1 a)
          (Finsupp.mem_support_iff.1 ha).symm) (hf a ha)) h5
      refine h4 h2 fun c hc => h4 (hG.prob s hs c (h3 c hc)) fun m hm => ?_
      obtain ⟨h5, h6⟩ := h1 s hs c (h3 c hc) m hm
      exact add_pos_of_nonneg_of_pos h5
        (mul_pos h6 (ih _ (h ▸ hG.down s hs c (h3 c hc) m hm) m.2 rfl _))

/-- **the least long-term power that people can bring about.**

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `[Nonempty C]`: there is some act
* `hG`: the laws of the data
* `h0`: the values at the end are positive
* `h1`: in each move that is possible the stay does not count negatively, and the discount factor is
  positive
* `hd`: no discount factor is negative
* `η`: the exponent of long-term power (implicit)
* `hη`: it is positive
* `s`: the present situation
* `past`: the course before it

The result says that `−(1/η) log₂` of the value found backwards is the least element of the set of
the long-term powers for all behaviours that people may show. -/
theorem isLeast_worstLong [Nonempty C] (hG : G.Ok) (h0 : ∀ s, G.ends s → 0 < N.edge s)
    (h1 : ∀ s, ¬ G.ends s → ∀ c ∈ G.may s, ∀ m ∈ (G.law s c).support,
      0 ≤ N.low s * N.stay m.1 ∧ 0 < N.disc m.1)
    (hd : ∀ d, 0 ≤ N.disc d) {η : ℝ} (hη : 0 < η) (s : S) (past : List (S × C × D)) :
    IsLeast {l | ∃ ν, G.Allows ν ∧ l = levelL η (lowPlay G N ν s past)}
      (levelL η (worstLow G N s)) := by
  obtain ⟨⟨ν, hν, h2⟩, h3⟩ := isGreatest_worstLow hG hd s past
  refine ⟨⟨ν, hν, by rw [h2]⟩, ?_⟩
  rintro l ⟨ν', hν', rfl⟩
  have h4 := h3 ⟨ν', hν', rfl⟩
  have h5 := Real.logb_le_logb_of_le one_lt_two (lowPlay_pos hG h0 h1 hν' s past) h4
  unfold levelL
  have h6 : 0 < 1 / η := one_div_pos.2 hη
  nlinarith

/-! ### People who keep their power -/

/-- what is read from the play, with the opposite sign.

* `S`, `D`: the situations; the durations (implicit)
* `N`: what is read from the play

The result counts the present power and the value at the end with the opposite sign. -/
def LowRead.neg (N : LowRead S D) : LowRead S D where
  low := fun s => -N.low s
  stay := N.stay
  disc := N.disc
  edge := fun s => -N.edge s

/-- the value of an act with the opposite sign.

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `v`: the value of each later situation
* `s`: the present situation
* `c`: the act

The result is the equation. -/
theorem after_neg (v : D → S → ℝ) (s : S) (c : C) :
    G.after N.neg (fun d s' => -v d s') s c = -G.after N v s c := by
  have h : ∀ m : D × S, N.neg.low s * N.neg.stay m.1 + N.neg.disc m.1 * -v m.1 m.2
      = -1 * (N.low s * N.stay m.1 + N.disc m.1 * v m.1 m.2) := fun m => by
    show -N.low s * N.stay m.1 + N.disc m.1 * -v m.1 m.2 = _
    ring
  unfold PeopleMay.after
  simp only [h]
  rw [expect_mul_left, neg_one_mul]

/-- the value of a behaviour with the opposite sign.

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `hG`: the laws of the data
* `ν`: how people behave (implicit)
* `hν`: they behave only as they may
* `s`, `past`: the situation, and what has happened before

The result is the equation for each situation and each course before it. -/
theorem lowPlay_neg (hG : G.Ok) {ν : Conduct S C D} (hν : G.Allows ν) :
    ∀ s past, lowPlay G N.neg ν s past = -lowPlay G N ν s past := by
  intro s
  induction h : G.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro past
    by_cases hs : G.ends s
    · rw [lowPlay_end ν hs, lowPlay_end ν hs]
      rfl
    · rw [lowPlay_move hG hν hs, lowPlay_move hG hν hs]
      have h1 : ∀ c ∈ (ν past s).support,
          G.after N.neg (fun d s' => lowPlay G N.neg ν s' ((s, c, d) :: past)) s c
            = -1 * G.after N (fun d s' => lowPlay G N ν s' ((s, c, d) :: past)) s c := by
        intro c hc
        rw [neg_one_mul, ← after_neg]
        exact hG.after_congr hs ((hν past s hs).2 c hc) fun d s' h' => ih _ (h ▸ h') s' rfl _
      rw [Meas.expect_congr h1, expect_mul_left, neg_one_mul]

/-- **the least value `V_L`, found move by move backwards**: for people who keep their power as far
as they can.

* `S`, `C`, `D`: the situations, what people can do in one move, the durations (implicit)
* `G`: what people may do
* `N`: what is read from the play
* `s`: the situation

The result is a number; `bestLow_move` gives its recursion. -/
noncomputable def bestLow (G : PeopleMay S C D) (N : LowRead S D) (s : S) : ℝ :=
  -worstLow G N.neg s

/-- before the end it is the least value of an act.

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `hG`: the laws of the data
* `s`: the situation (implicit)
* `hs`: it is not an end

The result is the equation. -/
theorem bestLow_move (hG : G.Ok) {s : S} (hs : ¬ G.ends s) :
    bestLow G N s = lmin (G.after N (fun _ => bestLow G N) s) (G.may s) := by
  have e : ∀ c, G.after N.neg (fun _ => worstLow G N.neg) s c
      = -G.after N (fun _ => bestLow G N) s c := fun c => by
    rw [← after_neg]
    simp only [bestLow, neg_neg]
  unfold bestLow
  rw [worstLow_move hG hs]
  obtain ⟨c, hc, h1⟩ := exists_lmax_eq (G.after N.neg (fun _ => worstLow G N.neg) s)
    (hG.ne_nil s hs)
  refine le_antisymm (le_lmin _ (hG.ne_nil s hs) fun c' hc' => ?_) ?_
  · have h2 := le_lmax (G.after N.neg (fun _ => worstLow G N.neg) s) hc'
    rw [e] at h2
    exact neg_le.1 h2
  · rw [h1, e, neg_neg]
    exact lmin_le _ hc

/-- **the least value `V_L` over all that people may do** is the one that is found move by move
backwards.

* `S`, `C`, `D`, `G`, `N`: the situations, what people can do in one move, the durations, what
  people may do, what is read from the play (implicit)
* `[Nonempty C]`: there is some act
* `hG`: the laws of the data
* `hd`: no discount factor is negative
* `s`: the present situation
* `past`: the course before it

The result says that `bestLow` is the least element of the set of the values of all behaviours that
people may show. -/
theorem isLeast_bestLow [Nonempty C] (hG : G.Ok) (hd : ∀ d, 0 ≤ N.disc d) (s : S)
    (past : List (S × C × D)) :
    IsLeast {v | ∃ ν, G.Allows ν ∧ v = lowPlay G N ν s past} (bestLow G N s) := by
  obtain ⟨⟨ν, hν, h1⟩, h2⟩ := isGreatest_worstLow (N := N.neg) hG hd s past
  refine ⟨⟨ν, hν, ?_⟩, ?_⟩
  · unfold bestLow
    rw [h1, lowPlay_neg hG hν, neg_neg]
  · rintro v ⟨ν', hν', rfl⟩
    have h3 := h2 ⟨ν', hν', rfl⟩
    rw [lowPlay_neg hG hν'] at h3
    exact neg_le.1 h3

/-! ### A hierarchy of models -/

section Hier

variable {H A Ar ι : Type} {St : ι → Type} [Zero D] {Hy : Hierarchy ℝ D H A Ar ι St}
  {G : PeopleMay (Sit ι St) C D} {N : LowRead (Sit ι St) D}

/-- **the usual behaviour in the hierarchy follows a rule**: what people usually do there is what
the rule says.

* `C`, `D`: what people can do in one move; the durations (implicit)
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Zero D]`: the duration 0, which hand-overs between models take
* `Hy`: the hierarchy
* `G`: what people may do in each situation
* `x`: the rule

The structure has two fields. -/
structure UsualIs (Hy : Hierarchy ℝ D H A Ar ι St) (G : PeopleMay (Sit ι St) C D)
    (x : Sit ι St → C) : Prop where
  /-- the play ends at the edge of the hierarchy -/
  ends : ∀ s, G.ends s ↔ Hy.IsEdge s
  /-- before that the next situation has the law that follows the act of the rule -/
  law : ∀ s, ¬ G.ends s → G.law s (x s) = Hy.nextLaw s

/-- **long-term power on a hierarchy is the value of the usual behaviour.**

* `C`, `D`: what people can do in one move; the durations (implicit)
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Zero D]`: the duration 0, which hand-overs between models take
* `Hy`, `G`, `N`: the hierarchy, what people may do, what is read from the play (implicit)
* `hG`, `hh`, `hf`: the laws of the data; hand-overs and moves of the hierarchy lower its rank
* `h0`, `h1`: a stay of no length has the weight 0, and no time has the discount factor 1
* `x`: the usual behaviour (implicit)
* `hx`: before the end its acts are from the lists
* `h`: the hierarchy follows it
* `s`, `past`: the situation, and what has happened before

The result is the equation for each situation and each course before it. -/
theorem lowCount_eq_lowPlay (hG : G.Ok) (hh : Hy.HandLaw) (hf : Hy.FlowLaw) (h0 : N.stay 0 = 0)
    (h1 : N.disc 0 = 1) {x : Sit ι St → C} (hx : ∀ s, ¬ G.ends s → x s ∈ G.may s)
    (h : UsualIs Hy G x) :
    ∀ s past, lowPlay G N (always x) s past = Hy.lowCount N.low N.stay N.disc N.edge s := by
  intro s
  induction hr : G.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro past
    by_cases hs : G.ends s
    · have he := (h.ends s).1 hs
      rw [lowPlay_end _ hs, Hy.lowCount_edge _ _ _ _ he.1 he.2]
    · have e1 : G.after N (fun d s' => lowPlay G N (always x) s' ((s, x s, d) :: past)) s (x s)
          = G.after N (fun _ s' => Hy.lowCount N.low N.stay N.disc N.edge s') s (x s) :=
        hG.after_congr hs (hx s hs) fun d s' h' => ih _ (hr ▸ h') s' rfl _
      rw [lowPlay_always hG hx hs, e1,
        Hy.lowCount_next hh hf N.low h0 h1 N.edge (fun he => hs ((h.ends s).2 he)),
        ← h.law s hs]
      rfl

/-- **some usual behaviour from the lists is the worst case**: in every hierarchy in which people
usually follow this rule the value is the greatest one.

* `C`, `D`: what people can do in one move; the durations (implicit)
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model
* `[Zero D]`, `[Nonempty C]`: the duration 0, which hand-overs between models take; there is some
  act
* `G`, `N`: what people may do; what is read from the play (implicit)
* `hG`: the laws of the data
* `h0`, `h1`: a stay of no length has the weight 0, and no time has the discount factor 1

The result says: there is such a rule. -/
theorem exists_worst_usual [Nonempty C] (hG : G.Ok) (h0 : N.stay 0 = 0) (h1 : N.disc 0 = 1) :
    ∃ x : Sit ι St → C, (∀ s, ¬ G.ends s → x s ∈ G.may s) ∧
      ∀ Hy : Hierarchy ℝ D H A Ar ι St, Hy.HandLaw → Hy.FlowLaw → UsualIs Hy G x →
        ∀ s, Hy.lowCount N.low N.stay N.disc N.edge s = worstLow G N s := by
  obtain ⟨x, hx, h⟩ := exists_worst_conduct N hG
  exact ⟨x, hx, fun Hy hh hf hy s =>
    (lowCount_eq_lowPlay hG hh hf h0 h1 hx hy s []).symm.trans (h s [])⟩

end Hier

/-- **the metric of the note lies between the best and the worst case** for every usual behaviour
from the lists. The powers of all are those of the hierarchy.

* `C`: what people can do in one move (implicit)
* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy (implicit)
* `G`: what people may do (implicit)
* `hG`, `hh`, `hf`: the laws of the data; hand-overs and moves of the hierarchy lower its rank
* `m`: the numbers of the metric
* `Vbar`, `VLbar`: the count of goals of each player at the edge, and the value `V_L` there
* `x`: the usual behaviour (implicit)
* `hx`: before the end its acts are from the lists
* `h`: the hierarchy follows it
* `s`: the situation

The result is the pair of inequalities for `V_L`. -/
theorem metricVL_mem {H A Ar ι : Type} {St : ι → Type} [Fintype H] {Hy : Hierarchy ℝ ℝ H A Ar ι St}
    {G : PeopleMay (Sit ι St) C ℝ} (hG : G.Ok) (hh : Hy.HandLaw) (hf : Hy.FlowLaw) (m : MetricPar)
    (Vbar : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ) {x : Sit ι St → C}
    (hx : ∀ s, ¬ G.ends s → x s ∈ G.may s) (h : UsualIs Hy G x) (s : Sit ι St) :
    Hy.metricVL m Vbar VLbar s ∈ Set.Icc
      (bestLow G ⟨Hy.metricLow m Vbar, stayExp m.ωr, expFactor m.ωr, VLbar⟩ s)
      (worstLow G ⟨Hy.metricLow m Vbar, stayExp m.ωr, expFactor m.ωr, VLbar⟩ s) := by
  have : Nonempty C := ⟨x s⟩
  have h0 : stayExp m.ωr 0 = 0 := by simp [stayExp, expFactor]
  have h1 : expFactor m.ωr 0 = 1 := by simp [expFactor]
  have hd : ∀ d, 0 ≤ expFactor m.ωr d := fun d => (Real.exp_pos _).le
  have e := lowCount_eq_lowPlay (N := ⟨Hy.metricLow m Vbar, stayExp m.ωr, expFactor m.ωr, VLbar⟩)
    hG hh hf h0 h1 hx h s []
  have e' : Hy.metricVL m Vbar VLbar s = lowPlay G
      ⟨Hy.metricLow m Vbar, stayExp m.ωr, expFactor m.ωr, VLbar⟩ (always x) s [] := e.symm
  rw [e']
  exact ⟨(isLeast_bestLow hG hd s []).2 ⟨_, allows_always hx, rfl⟩,
    lowPlay_le_worst hG hd (allows_always hx) s []⟩

end WholeLow

end SafeAgents

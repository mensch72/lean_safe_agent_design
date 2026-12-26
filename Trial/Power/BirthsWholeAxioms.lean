import Trial.Power.BirthsWhole

/-!
# Births and deaths over time, whole lives: each axiom is a condition on the weights

The setting is that of `Trial/Power/BirthsWhole.lean`. For a metric with the weights `c(s, u, a)`,
where `s` is the situation of the evaluation, `u` the place of the sum and `a` the set of situations
in which a human lives, each axiom over time holds exactly for certain weights:

| Axiom | holds exactly if | theorem |
|---|---|---|
| only what can still come about matters | `c` reads only `a s` and `a u` | `whole_reach_iff` |
| who never lives from now on does not count | `c = 0` for `¬ a s`, `¬ a u` | `whole_absent_iff` |
| who is not yet born does not count | `c = 0` for `¬ a s`, `a ≠ ∅` | `whole_unborn_iff` |
| the death of who lives now changes nothing now | `c = 1` for `a s` | `whole_death_iff` |
| the metric's own later values suffice | `c(s,u,a) = c(u,u,a)` | `whole_own_iff` |

Here `a s` says that the human lives at `s`.

So the setting of `Trial/Power/BirthsSeen.lean`, in which a metric sees of a human only whether it
lives now and there, is what the first axiom leaves, except that the weights could still be others
for other pairs of situations.

In the direction from the axiom to the weights one course of events without chance suffices, with at
most two steps, and one human beside another one who always lives. In the other direction the axiom
holds for all courses of events and populations.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {p : LongPar} {c : WholeWeight} {Φ : WholePower}

/-! ### From the weights to the value -/

/-- long-term powerlessness is the same if the sum is the same wherever one can get.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the power has these weights
* `S`, `[Nontrivial S]`: the situations, at least two (implicit)
* `F`: the course of events (implicit)
* `m`, `m'`, `hm`, `hm'`: two populations (`m`, `m'` implicit)
* `s`: the situation of the evaluation
* `he`: the two sums agree where `s` can lead

The result is the equation. -/
theorem HasWholeWeights.at_congr (h : HasWholeWeights p.ξ c Φ) {S : Type} [Nontrivial S]
    {F : Flow S} {m m' : Population (Life S)} (hm : Populated m) (hm' : Populated m') (s : S)
    (he : ∀ u, F.Reach s u → kindLow p.ξ (c S s u) (wholeGroup m u) =
      kindLow p.ξ (c S s u) (wholeGroup m' u)) : wholeAt F p Φ m s = wholeAt F p Φ m' s :=
  longLow_congr p s fun u hu =>
    ((h S s u).low_eq_iff p.η_pos p.ξ_pos (hm.whole u) (hm'.whole u)).2 (he u hu)

/-- a further player whose weight is 0 wherever one can get changes nothing.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the power has these weights
* `S`, `[Nontrivial S]`: the situations, at least two (implicit)
* `F`: the course of events (implicit)
* `m`, `hm`: the population (`m` implicit)
* `ω`, `l`, `hω`, `hl`: the further player (`ω`, `l` implicit)
* `s`: the situation of the evaluation
* `h0`: its weight is 0 where `s` can lead

The result is the equation. -/
theorem HasWholeWeights.cons_zero (h : HasWholeWeights p.ξ c Φ) {S : Type} [Nontrivial S]
    {F : Flow S} {m : Population (Life S)} (hm : Populated m) {ω : ℝ} (hω : 0 < ω) {l : Life S}
    (hl : ∀ u, 0 ≤ l.power u) (s : S) (h0 : ∀ u, F.Reach s u → c S s u l.alive = 0) :
    wholeAt F p Φ ((ω, l) ::ₘ m) s = wholeAt F p Φ m s :=
  h.at_congr (hm.cons hω hl) hm s fun u hu => by
    rw [kindLow_whole_cons, h0 u hu, mul_zero, zero_mul, zero_add]

/-- two further players with the same powers and weights wherever one can get can be exchanged.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the power has these weights
* `S`, `[Nontrivial S]`: the situations, at least two (implicit)
* `F`: the course of events (implicit)
* `m`, `hm`: the population (`m` implicit)
* `ω`, `l`, `l'`, `hω`, `hl`, `hl'`: the two players, for the same number of humans (`ω`, `l`, `l'`
  implicit)
* `s`: the situation of the evaluation
* `he`: their powers and weights agree where `s` can lead

The result is the equation. -/
theorem HasWholeWeights.cons_congr (h : HasWholeWeights p.ξ c Φ) {S : Type} [Nontrivial S]
    {F : Flow S} {m : Population (Life S)} (hm : Populated m) {ω : ℝ} (hω : 0 < ω) {l l' : Life S}
    (hl : ∀ u, 0 ≤ l.power u) (hl' : ∀ u, 0 ≤ l'.power u) (s : S)
    (he : ∀ u, F.Reach s u → l.power u = l'.power u ∧ c S s u l.alive = c S s u l'.alive) :
    wholeAt F p Φ ((ω, l) ::ₘ m) s = wholeAt F p Φ ((ω, l') ::ₘ m) s :=
  h.at_congr (hm.cons hω hl) (hm.cons hω hl') s fun u hu => by
    rw [kindLow_whole_cons, kindLow_whole_cons, (he u hu).1, (he u hu).2]

/-! ### The five axioms -/

/-- **Only what can still come about matters**: exactly if the weights read of a life only whether
it is lived now and whether it is lived there.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the power has these weights

The result is the equivalence. -/
theorem whole_reach_iff (h : HasWholeWeights p.ξ c Φ) : AxiomWholeReach p Φ ↔
    ∀ (S : Type) [Nontrivial S] (s u : S) (a a' : S → Prop), (a s ↔ a' s) → (a u ↔ a' u) →
      c S s u a = c S s u a' := by
  constructor
  · intro hR S _ s u a a' hs hu
    have h1 : c S s s a = c S s s a' := stays_same h (hR S stays _ 1 (lived a) (lived a') s one_pos
      (populated_lone a).1 (fun _ => le_rfl) (fun _ => le_rfl) fun x hx => by
        obtain rfl := stays_reach hx
        exact ⟨rfl, hs⟩)
    by_cases hsu : s = u
    · subst hsu
      exact h1
    · refine oneStep_same h hsu h1 (hR S _ _ 1 (lived a) (lived a') s one_pos (populated_lone a).1
        (fun _ => le_rfl) (fun _ => le_rfl) fun x hx => ?_)
      rcases oneStep_reach hsu hx with rfl | rfl
      exacts [⟨rfl, hs⟩, ⟨rfl, hu⟩]
  · intro hc S _ F m ω l l' s hω hm hl hl' he
    exact h.cons_congr hm hω hl hl' s fun u hu =>
      ⟨(he u hu).1, hc S s u _ _ (he s .refl).2 (he u hu).2⟩

/-- **Who lives in no situation from now on changes nothing**: exactly if who lives neither now nor
there has the weight 0.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the power has these weights

The result is the equivalence. -/
theorem whole_absent_iff (h : HasWholeWeights p.ξ c Φ) : AxiomWholeAbsent p Φ ↔
    ∀ (S : Type) [Nontrivial S] (s u : S) (a : S → Prop), ¬ a s → ¬ a u → c S s u a = 0 := by
  constructor
  · intro hA S _ s u a hs hu
    by_cases hsu : s = u
    · subst hsu
      refine zero_of_same h (F := stays) .refl (Or.inl trivial) a (hA S stays _ 1 (lived a) s
        one_pos (populated_lone a).1 (fun _ => le_rfl) fun x hx => ?_)
      obtain rfl := stays_reach hx
      exact hs
    · refine zero_of_same h (F := oneStep hsu) (.single ((oneStep_moves hsu).2 ⟨rfl, rfl⟩))
        (path_lasts u) a (hA S _ _ 1 (lived a) s one_pos (populated_lone a).1 (fun _ => le_rfl)
          fun x hx => ?_)
      rcases oneStep_reach hsu hx with rfl | rfl
      exacts [hs, hu]
  · intro hc S _ F m ω l s hω hm hl hs
    exact h.cons_zero hm hω hl s fun u hu => hc S s u _ (hs s .refl) (hs u hu)

/-- **Who is not yet born changes nothing**: exactly if who does not live now, but in some
situation, has the weight 0.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the power has these weights

The result is the equivalence. -/
theorem whole_unborn_iff (h : HasWholeWeights p.ξ c Φ) : AxiomWholeUnborn p Φ ↔
    ∀ (S : Type) [Nontrivial S] (s u : S) (a : S → Prop), ¬ a s → (∃ x, a x) →
      c S s u a = 0 := by
  classical
  constructor
  · rintro hU S _ s u a hs ⟨x, hx⟩
    have hsx : s ≠ x := fun e => hs (e ▸ hx)
    -- from `s` a step to `x`, or first to `u` and then to `x`
    have key : ∀ F : Flow S, F.Reach s u → F.Reach s x → F.Lasts u → c S s u a = 0 :=
      fun F hu hr hl => zero_of_same h hu hl a (hU S F _ 1 (lived a) s one_pos (populated_lone a).1
        (fun _ => le_rfl) hs ⟨x, hr, hx⟩)
    have h1 : (oneStep hsx).Reach s x := .single ((oneStep_moves hsx).2 ⟨rfl, rfl⟩)
    by_cases hus : u = s
    · subst hus
      exact key (oneStep hsx) .refl h1 (path_lasts u)
    by_cases hux : u = x
    · subst hux
      exact key (oneStep hsx) h1 h1 (path_lasts u)
    let r : S → ℕ := fun y => if y = s then 2 else if y = u then 1 else 0
    let g : S → S := fun y => if y = s then u else x
    have hrs : r s = 2 := ite_eq_left rfl
    have hru : r u = 1 := (ite_eq_right hus).trans (ite_eq_left rfl)
    have hrx : r x = 0 := (ite_eq_right (Ne.symm hsx)).trans (ite_eq_right (Ne.symm hux))
    have hgs : g s = u := ite_eq_left rfl
    have hgu : g u = x := ite_eq_right hus
    have hg : ∀ y, r y ≠ 0 → r (g y) < r y := fun y hy => by
      by_cases h1 : y = s
      · rw [h1, hgs, hrs, hru]; exact Nat.one_lt_two
      · by_cases h2 : y = u
        · rw [h2, hgu, hrx, hru]; exact Nat.one_pos
        · exact absurd ((ite_eq_right h1).trans (ite_eq_right h2)) hy
    have e1 : (path r g hg).Moves s u := path_moves.2 ⟨by rw [hrs]; exact two_ne_zero, hgs.symm⟩
    have e2 : (path r g hg).Moves u x := path_moves.2 ⟨by rw [hru]; exact one_ne_zero, hgu.symm⟩
    exact key (path r g hg) (.single e1) (.tail (.single e1) e2) (path_lasts u)
  · intro hc S _ F m ω l s hω hm hl hs hu
    obtain ⟨x, -, hx⟩ := hu
    exact h.cons_zero hm hω hl s fun u _ => hc S s u _ hs ⟨x, hx⟩

/-- **An earlier death of somebody who lives now changes nothing now**: exactly if who lives now has
the weight 1 everywhere.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the power has these weights

The result is the equivalence. -/
theorem whole_death_iff (h : HasWholeWeights p.ξ c Φ) : AxiomWholeDeathNow p Φ ↔
    ∀ (S : Type) [Nontrivial S] (s u : S) (a : S → Prop), a s → c S s u a = 1 := by
  constructor
  · intro hD S _ s u a hs
    -- every such life has the weight of the life that is lived at `s` only
    have hsh : ∀ F : Flow S, (∀ x y, F.Moves x y → x = s) → ∀ b : S → Prop, b s →
        Shorter F (lived b) (lived fun x => x = s) (fun x => x ≠ s) s := fun F hF b hb =>
      ⟨fun x y hx hm => absurd (hF x y hm) hx, ⟨s, hb, not_not.2 rfl⟩, rfl, fun x =>
        ⟨fun hx => ⟨(show x = s from hx) ▸ hb, not_not.2 hx⟩, fun hx => not_not.1 hx.2⟩,
        not_not.2 rfl⟩
    have key : ∀ b : S → Prop, b s → c S s u b = c S s u fun x => x = s := fun b hb => by
      have h1 : c S s s b = c S s s fun x => x = s := stays_same h (hD S stays _ 1 _ _ _ s one_pos
        (populated_lone b).1 (fun _ => le_rfl) (hsh stays (fun _ _ hm => absurd trivial hm.1) b hb)
          hb).symm
      by_cases hsu : s = u
      · subst hsu
        exact h1
      · exact oneStep_same h hsu h1 (hD S (oneStep hsu) _ 1 _ _ _ s one_pos (populated_lone b).1
          (fun _ => le_rfl) (hsh _ (fun _ _ hm => ((oneStep_moves hsu).1 hm).1) b hb) hb).symm
    rw [key a hs, ← key (everywhere S) trivial, (h S s u).one]
  · intro hc S _ F m ω l l' D s hω hm hl hs hal
    exact h.cons_congr hm hω (fun u => hs.power ▸ hl u) hl s fun u _ =>
      ⟨congrFun hs.power u, (hc S s u _ ((hs.alive s).2 ⟨hal, hs.before⟩)).trans
        (hc S s u _ hal).symm⟩

/-- **The metric's own later values suffice** only if the weight does not depend on where the
evaluation takes place.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the power has these weights
* `hO`: the axiom
* `S`, `[Nontrivial S]`: the situations, at least two (implicit)
* `s`, `u`: the situation of the evaluation, and the place of the sum
* `a`: the situations in which a human lives

The result is that the weight is that of the evaluation at `u`. -/
theorem weight_of_own (h : HasWholeWeights p.ξ c Φ) (hO : AxiomWholeOwn p Φ) {S : Type}
    [Nontrivial S] (s u : S) (a : S → Prop) : c S s u a = c S u u a := by
  classical
  by_cases hsu : s = u
  · subst hsu
    rfl
  have hA0 := (h S s s).nonneg a
  have hB0 := (h S u u).nonneg a
  obtain ⟨N, hN⟩ : ∃ N, N = c S s s a + c S u u a + 1 := ⟨_, rfl⟩
  have hN0 : 0 < N := by linarith
  obtain ⟨z1, w1⟩ := level_of_sum p.ξ_pos (y := c S s s a + 1) (N := N) (by linarith) (by linarith)
  obtain ⟨z2, w2⟩ := level_of_sum p.ξ_pos (y := c S u u a + 1) (N := N) (by linarith) (by linarith)
  generalize levelL p.ξ ((c S s s a + 1) / N) = x1 at z1 w1
  generalize levelL p.ξ ((c S u u a + 1) / N) = x2 at z2 w2
  let z : S → ℝ := fun x => if x = s then x1 else x2
  have hzs : z s = x1 := ite_eq_left rfl
  have hzu : z u = x2 := ite_eq_right (Ne.symm hsu)
  have hz : ∀ x, 0 ≤ z x := fun x => by
    by_cases hx : x = s
    · rw [show z x = x1 from ite_eq_left hx]; exact z1
    · rw [show z x = x2 from ite_eq_right hx]; exact z2
  have hm := (populated_lone a).2
  have hm' := populated_always hN0 hz
  have hv := fun s u : S => (kindLow_lone h s u a).2
  have hv' : ∀ s u : S, kindLow p.ξ (c S s u) (wholeGroup
      ({(N, always z)} : Population (Life S)) u) = N * lowOf p.ξ (z u) := fun s u => by
    show kindLow p.ξ (c S s u) (wholeGroup ((N, always z) ::ₘ 0) u) = _
    rw [kindLow_whole_cons]
    show N * c S s u (everywhere S) * lowOf p.ξ (z u) + _ = _
    rw [(h S s u).one, wholeGroup, Multiset.map_zero, kindLow, Multiset.map_zero, Multiset.sum_zero,
      mul_one, add_zero]
  generalize ((1, lived a) ::ₘ lone S : Population (Life S)) = m at hm hv
  generalize ({(N, always z)} : Population (Life S)) = m' at hm' hv'
  have hnow : lowOf p.η (Φ S s s (wholeGroup m s)) = lowOf p.η (Φ S s s (wholeGroup m' s)) :=
    ((h S s s).low_eq_iff p.η_pos p.ξ_pos (hm.whole s) (hm'.whole s)).2 (by
      rw [hv, hv', hzs]; exact w1.symm)
  have hthere : lowOf p.η (Φ S u u (wholeGroup m u)) = lowOf p.η (Φ S u u (wholeGroup m' u)) :=
    ((h S u u).low_eq_iff p.η_pos p.ξ_pos (hm.whole u) (hm'.whole u)).2 (by
      rw [hv, hv', hzu]; exact w2.symm)
  have hmo : (oneStep hsu).Moves s u := (oneStep_moves hsu).2 ⟨rfl, rfl⟩
  have hue : (oneStep hsu).edge u := by
    by_contra hue
    exact Ne.symm hsu ((oneStep_moves hsu).1 (path_moves.2 ⟨hue, rfl⟩)).1
  have e := hO S (oneStep hsu) m m' s hm hm' hmo.1 (lowOf_inj p.η_pos.ne' hnow)
    fun x hx => by
      obtain rfl := ((oneStep_moves hsu).1 hx).2
      rw [wholeAt, wholeFrom, wholeAt, wholeFrom, longLow_edge hue, longLow_edge hue, hthere]
  rw [wholeAt, wholeFrom, wholeAt, wholeFrom, oneStep_value, oneStep_value, hnow, add_right_inj,
    mul_right_inj' (step_pos p).2.ne', (h S s u).low_eq_iff p.η_pos p.ξ_pos (hm.whole u)
      (hm'.whole u), hv, hv', hzu] at e
  have e2 : c S s u a + 1 = c S u u a + 1 := e.trans w2
  linarith

/-- **The metric's own later values suffice**: exactly if the weight does not depend on where the
evaluation takes place.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the power has these weights

The result is the equivalence. -/
theorem whole_own_iff (h : HasWholeWeights p.ξ c Φ) : AxiomWholeOwn p Φ ↔
    ∀ (S : Type) [Nontrivial S] (s u : S) (a : S → Prop), c S s u a = c S u u a := by
  refine ⟨fun hO S _ s u a => weight_of_own h hO s u a, fun hc S _ F m m' s hm hm' he h0 hn => ?_⟩
  have hf : ∀ {m : Population (Life S)}, Populated m → ∀ u : S,
      wholeFrom F p Φ m s u = wholeAt F p Φ m u := fun {m} hm u => by
    have hx : (fun x => lowOf p.η (Φ S s x (wholeGroup m x))) =
        fun x => lowOf p.η (Φ S u x (wholeGroup m x)) := funext fun x => by
      have hw : c S s x = c S u x := funext fun a => (hc S s x a).trans (hc S u x a).symm
      rw [(h S s x).eq _ (hm.whole x), (h S u x).eq _ (hm.whole x), hw]
    exact congrFun (congrArg (longLow F p) hx) u
  have hstep : ∀ m : Population (Life S), wholeAt F p Φ m s = Meas.expect (F.next s) fun a =>
      p.κ * (1 - expFactor p.r a.1) * lowOf p.η (Φ S s s (wholeGroup m s)) +
        expFactor p.r a.1 * wholeFrom F p Φ m s a.2 := fun m => longLow_step he
  rw [hstep, hstep, h0]
  refine Meas.expect_congr fun a ha => ?_
  rw [hf hm, hf hm', hn a.2 ⟨he, a.1, ha⟩]

end Births

end SafeAgents

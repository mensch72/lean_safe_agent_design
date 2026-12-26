import Trial.Power.BirthsSeen

/-!
# Births and deaths over time: each axiom is a condition on the weights

The setting is that of `Trial/Power/BirthsSeen.lean`: of each human a metric sees whether it lives
at the evaluation ("now") and whether it lives where the powers are added up ("there"), and the
axioms at one moment leave one weight `c(now, there) ≥ 0` for each of the four kinds, with
`c(1,1) = 1`.

For such a metric each axiom over time holds exactly for certain weights: `absent_iff`,
`unborn_iff`, `deathSame_iff`, `deathNow_iff`, `noGain_iff`, `loss_iff`, `own_iff` and `order_iff`;
the table is in the header of `BirthsSeen.lean`. In the direction from the axiom to the weights
every proof uses one small course of events, `fork` of `BirthsTimeVerdicts.lean`, and at most three
humans' lives in it; in the other direction the axiom holds for all situations, courses of events
and populations.

What lists of these axioms leave is in `Trial/Power/BirthsSeenLists.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {S : Type} {p : LongPar} {c : SeenKind → ℝ} {Φ : SeenPower} {F : Flow S}

/-! ### Two populations of the example -/

/-- the sum for one player beside another who lives in every situation.

* `S`: the situations (implicit)
* `ξ`, `c`, `h1`: the exponent and the weights, 1 for who lives at both moments (`c` implicit)
* `ω`, `l`: the first player
* `N`, `z`: the number and the powers of the second
* `s`, `u`: the situation of the evaluation, and the one where the powers are added up

The result is the equation. -/
theorem kindLow_two (ξ : ℝ) (h1 : c (true, true) = 1) (ω : ℝ) (l : Life S) (N : ℝ) (z : S → ℝ)
    (s u : S) : kindLow ξ c (seenGroup ((ω, l) ::ₘ {(N, always z)}) s u) =
      ω * c (seen l s u) * lowOf ξ (l.power u) + N * lowOf ξ (z u) := by
  rw [kindLow_seen_cons, kindLow_always ξ h1]

/-- the population of the example: one human `l` beside one who lives always; both have the power
0 or more.

* `l`, `hl`: the life of the first, with powers that are not negative (`l` implicit)

The result is that it is a population for the axioms. -/
theorem populated_two {l : Life Four} (hl : ∀ u, 0 ≤ l.power u) :
    Populated ((1, l) ::ₘ {(1, always fun _ => 0)}) :=
  (populated_always one_pos fun _ => le_rfl).cons one_pos hl

/-- **The example for deaths**: `now` everybody lives, `before` the human lives if `a`, and at the
ends if `e`. The value at `before` rises exactly with the weight of the kind at the ends.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights
* `a`: whether the human lives at the evaluation
* `e`, `e'`: whether it lives at the ends, in two cases

The result is the equivalence. -/
theorem death_fork (h : HasWeights p.ξ c Φ) (a e e' : Bool) :
    seenAt fork p Φ ((1, lifeOf a true e fun _ => 0) ::ₘ {(1, always fun _ => 0)}) .before ≤
      seenAt fork p Φ ((1, lifeOf a true e' fun _ => 0) ::ₘ {(1, always fun _ => 0)}) .before ↔
    c (a, e) ≤ c (a, e') := by
  have hm := fun e : Bool => populated_two (l := lifeOf a true e fun _ => 0) fun _ => le_rfl
  have hs := fun e : Bool => seen_lifeOf a true e fun _ => (0 : ℝ)
  have hv : ∀ (e : Bool) (u : Four), kindLow p.ξ c
      (seenGroup ((1, lifeOf a true e fun _ => 0) ::ₘ {(1, always fun _ => 0)}) .before u) =
        c (seen (lifeOf a true e fun _ => 0) .before u) + 1 := fun e u => by
    rw [kindLow_two p.ξ h.one, one_mul, one_mul, lowOf_zero]
    show _ * lowOf p.ξ 0 + 1 = _
    rw [lowOf_zero, mul_one]
  have hb := (h.low_eq_iff p.η_pos p.ξ_pos ((hm e).group .before .before)
    ((hm e').group .before .before)).2
    (by rw [hv, hv, (hs e).1, (hs e').1])
  have hn := (h.low_eq_iff p.η_pos p.ξ_pos ((hm e).group .before .now)
    ((hm e').group .before .now)).2
    (by rw [hv, hv, (hs e).2.1, (hs e').2.1])
  have hr := fun e : Bool => (h.low_eq_iff p.η_pos p.ξ_pos ((hm e).group .before .right)
    ((hm e).group .before .left)).2 (by rw [hv, hv, (hs e).2.2.1, (hs e).2.2.2.1])
  have hl := h.low_le_iff p.η_pos p.ξ_pos ((hm e).group .before .left) ((hm e').group .before .left)
  rw [hv, hv, (hs e).2.2.1, (hs e').2.2.1, add_le_add_iff_right] at hl
  rw [← hl, seenAt, seenFrom, seenAt, seenFrom, fork_before, fork_before, fork_now, fork_now, hb,
    hn,
    hr, hr, add_self_div_two, add_self_div_two, add_le_add_iff_left,
    mul_le_mul_iff_right₀ (expFactor_pos _ _), add_le_add_iff_left,
    mul_le_mul_iff_right₀ (expFactor_pos _ _), mul_le_mul_iff_right₀ p.κ_pos]

/-! ### The axioms as conditions on the weights -/

/-- **Absent human**: exactly if those who live neither now nor there have the weight 0.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights

The result is the equivalence. -/
theorem absent_iff (h : HasWeights p.ξ c Φ) : AxiomSeenAbsent p Φ ↔ c (false, false) = 0 := by
  constructor
  · intro hA
    have hm : Populated ({(1, always fun _ => 0)} : Population (Life Four)) :=
      populated_always one_pos fun _ => le_rfl
    have e := hA Four stays _ 1 (lifeOf false false false fun _ => 0) .now one_pos hm
      (fun _ => le_rfl) fun u _ => by cases u <;> exact Bool.false_ne_true
    rw [seenAt, seenFrom, seenAt, seenFrom, longLow_edge trivial, longLow_edge trivial] at e
    have e := (h.low_eq_iff p.η_pos p.ξ_pos ((populated_two fun _ => le_rfl).group _ _)
      (hm.group _ _)).1
      (mul_left_cancel₀ p.κ_pos.ne' e)
    rw [kindLow_two p.ξ h.one, kindLow_always p.ξ h.one, (seen_lifeOf _ _ _ _).2.2.2.2.1] at e
    have e2 : c (false, false) * lowOf p.ξ 0 = 0 := by
      have : 1 * c (false, false) * lowOf p.ξ 0 + 1 * lowOf p.ξ 0 = 1 * lowOf p.ξ 0 := e
      linarith
    rwa [lowOf_zero, mul_one] at e2
  · intro h0 S F m ω l s hω hm hl hd
    refine h.seenAt_congr (hm.cons hω hl) hm s fun u hu => ?_
    rw [kindLow_seen_cons, seen_eq (iff_of_false (hd s .refl) Bool.false_ne_true)
      (iff_of_false (hd u hu) Bool.false_ne_true), h0, mul_zero, zero_mul, zero_add]

/-- **The unborn do not count**: exactly if those who do not live now have the weight 0.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights

The result is the equivalence. -/
theorem unborn_iff (h : HasWeights p.ξ c Φ) :
    AxiomSeenUnborn p Φ ↔ c (false, false) = 0 ∧ c (false, true) = 0 := by
  constructor
  · intro hA
    have hm : Populated ({(1, always fun _ => 0)} : Population (Life Four)) :=
      populated_always one_pos fun _ => le_rfl
    have hm2 := populated_two (l := lifeOf false false true fun _ => 0) fun _ => le_rfl
    have hs := seen_lifeOf false false true fun _ => (0 : ℝ)
    have e := hA Four fork _ 1 (lifeOf false false true fun _ => 0) .now one_pos hm
      (fun _ => le_rfl) Bool.false_ne_true ⟨.left, .single fork_moves.2.1, rfl⟩
    have hv : ∀ u : Four, kindLow p.ξ c
        (seenGroup ((1, lifeOf false false true fun _ => 0) ::ₘ {(1, always fun _ => 0)}) .now u) =
          c (seen (lifeOf false false true fun _ => 0) .now u) + kindLow p.ξ c
            (seenGroup ({(1, always fun _ => 0)} : Population (Life Four)) .now u) := fun u => by
      rw [kindLow_seen_cons, one_mul]
      show _ * lowOf p.ξ 0 + _ = _
      rw [lowOf_zero, mul_one]
    have hge := fun u : Four =>
      (h.low_le_iff p.η_pos p.ξ_pos (hm.group .now u) (hm2.group .now u)).2
      (by rw [hv]; exact le_add_of_nonneg_left (h.nonneg _))
    have key : ∀ u : Four, lowOf p.η (Φ (seenGroup ((1, lifeOf false false true fun _ => 0) ::ₘ
        {(1, always fun _ => 0)}) .now u)) = lowOf p.η (Φ (seenGroup ({(1, always fun _ => 0)} :
          Population (Life Four)) .now u)) →
        c (seen (lifeOf false false true fun _ => 0) .now u) = 0 :=
      fun u hu => by
        have := (h.low_eq_iff p.η_pos p.ξ_pos (hm2.group .now u) (hm.group .now u)).1 hu
        rw [hv] at this
        linarith
    rw [seenAt, seenFrom, seenAt, seenFrom, fork_now, fork_now] at e
    obtain ⟨h1, h2⟩ := step_pos p
    have a1 := mul_nonneg h1.le (sub_nonneg.2 (hge .now))
    have a2 := mul_nonneg h2.le (sub_nonneg.2 (hge .left))
    have a3 := mul_nonneg h2.le (sub_nonneg.2 (hge .right))
    refine ⟨?_, ?_⟩
    · rw [← hs.2.2.2.2.1]
      exact key .now (sub_eq_zero.1 ((mul_eq_zero.1 (le_antisymm (by linarith) a1)).resolve_left
        h1.ne'))
    · rw [← hs.2.2.2.2.2.1]
      exact key .left (sub_eq_zero.1 ((mul_eq_zero.1 (le_antisymm (by linarith) a2)).resolve_left
        h2.ne'))
  · rintro ⟨h0, h1⟩ S F m ω l s hω hm hl hd -
    refine h.seenAt_congr (hm.cons hω hl) hm s fun u _ => ?_
    have e : c (seen l s u) = 0 := by
      by_cases hu : l.alive u
      · rw [seen_eq (iff_of_false hd Bool.false_ne_true) (iff_of_true hu rfl), h1]
      · rw [seen_eq (iff_of_false hd Bool.false_ne_true) (iff_of_false hu Bool.false_ne_true), h0]
    rw [kindLow_seen_cons, e, mul_zero, zero_mul, zero_add]

/-- the life `lifeOf a true false` is the life `lifeOf a true true` with an earlier death, seen from
`before`.

* `a`: whether the human lives at `before`

The result is the condition of the axioms on deaths. -/
theorem shorter_fork (a : Bool) : Shorter fork (lifeOf a true true fun _ => 0)
    (lifeOf a true false fun _ => 0) (fun u => u = .left ∨ u = .right) .before where
  closed _ _ hu hv := absurd hu hv.1
  lived := ⟨.now, rfl, fork_not_edge.2⟩
  power := rfl
  alive u := by
    cases u with
    | before => exact ⟨fun h => ⟨h, fork_not_edge.1⟩, fun h => h.1⟩
    | now => exact ⟨fun h => ⟨h, fork_not_edge.2⟩, fun h => h.1⟩
    | left => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd (Or.inl rfl) h.2⟩
    | right => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => absurd (Or.inr rfl) h.2⟩
  before := fork_not_edge.1

/-- the weight of the shorter life, where the longer one is lived.

* `S`, `F`: the situations and the course of events (implicit)
* `c`: the weights (implicit)
* `l`, `l'`, `D`, `s`, `h`: the two lives, the situations after the death and the evaluation
  (all but `h` implicit)
* `u`: a situation

The result is that the kinds agree, or that they are `(now, 1)` and `(now, 0)`, where `now` says
whether the human lives at `s`. -/
theorem Shorter.kinds {l l' : Life S} {D : S → Prop} {s : S} (h : Shorter F l l' D s) (u : S) :
    seen l' s u = seen l s u ∨
      ∃ a : Bool, (l.alive s ↔ a = true) ∧ seen l s u = (a, true) ∧ seen l' s u = (a, false) := by
  classical
  have ha : l.alive s ↔ decide (l.alive s) = true := decide_eq_true_iff.symm
  have ha' : l'.alive s ↔ decide (l.alive s) = true :=
    ((h.alive s).trans (and_iff_left h.before)).trans ha
  by_cases hu : l.alive u
  · by_cases hD : D u
    · exact Or.inr ⟨_, ha, seen_eq ha (iff_of_true hu rfl), seen_eq ha'
        (iff_of_false (fun hx => ((h.alive u).1 hx).2 hD) Bool.false_ne_true)⟩
    · left
      rw [seen_eq ha (iff_of_true hu rfl), seen_eq ha' (iff_of_true ((h.alive u).2 ⟨hu, hD⟩) rfl)]
  · left
    rw [seen_eq ha (iff_of_false hu Bool.false_ne_true),
      seen_eq ha' (iff_of_false (fun hx => hu ((h.alive u).1 hx).1) Bool.false_ne_true)]

/-- **An earlier death changes nothing before it**: exactly if being dead or alive there makes no
difference, `c(1,0) = 1` and `c(0,1) = c(0,0)`.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights

The result is the equivalence. -/
theorem deathSame_iff (h : HasWeights p.ξ c Φ) :
    AxiomSeenDeathSame p Φ ↔ c (true, false) = 1 ∧ c (false, true) = c (false, false) := by
  constructor
  · intro hA
    have key : ∀ a : Bool, c (a, false) = c (a, true) := fun a => by
      have e := hA Four fork {(1, always fun _ => 0)} 1 _ _ _ .before one_pos
        (populated_always one_pos fun _ => le_rfl) (fun _ => le_rfl) (shorter_fork a)
      exact le_antisymm ((death_fork h a false true).1 e.le) ((death_fork h a true false).1 e.ge)
    exact ⟨(key true).trans h.one, (key false).symm⟩
  · rintro ⟨h1, h0⟩ S F m ω l l' D s hω hm hl hs
    refine h.seenAt_congr (hm.cons hω fun u => hs.power ▸ hl u) (hm.cons hω hl) s fun u _ => ?_
    rw [kindLow_seen_cons, kindLow_seen_cons, hs.power]
    rcases hs.kinds u with e | ⟨a, -, e1, e2⟩
    · rw [e]
    · rw [e1, e2]
      cases a
      · rw [h0]
      · rw [h1, h.one]

/-- **The death of somebody who lives now changes nothing now**: exactly if `c(1,0) = 1`.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights

The result is the equivalence. -/
theorem deathNow_iff (h : HasWeights p.ξ c Φ) :
    AxiomSeenDeathNow p Φ ↔ c (true, false) = 1 := by
  constructor
  · intro hA
    have e := hA Four fork {(1, always fun _ => 0)} 1 _ _ _ .before one_pos
      (populated_always one_pos fun _ => le_rfl) (fun _ => le_rfl) (shorter_fork true) rfl
    exact (le_antisymm ((death_fork h true false true).1 e.le)
      ((death_fork h true true false).1 e.ge)).trans h.one
  · intro h1 S F m ω l l' D s hω hm hl hs ha
    refine h.seenAt_congr (hm.cons hω fun u => hs.power ▸ hl u) (hm.cons hω hl) s fun u _ => ?_
    rw [kindLow_seen_cons, kindLow_seen_cons, hs.power]
    rcases hs.kinds u with e | ⟨a, h2, e1, e2⟩
    · rw [e]
    · obtain rfl := h2.1 ha
      rw [e1, e2, h1, h.one]

/-- **No gain from a death**: exactly if `c(1,0) ≥ 1` and `c(0,0) ≥ c(0,1)`.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights

The result is the equivalence. -/
theorem noGain_iff (h : HasWeights p.ξ c Φ) :
    AxiomSeenNoGain p Φ ↔ 1 ≤ c (true, false) ∧ c (false, true) ≤ c (false, false) := by
  constructor
  · intro hA
    have key : ∀ a : Bool, c (a, true) ≤ c (a, false) := fun a =>
      (death_fork h a true false).1 (hA Four fork {(1, always fun _ => 0)} 1 _ _ _ .before one_pos
        (populated_always one_pos fun _ => le_rfl) (fun _ => le_rfl) (shorter_fork a))
    exact ⟨h.one ▸ key true, key false⟩
  · rintro ⟨h1, h0⟩ S F m ω l l' D s hω hm hl hs
    refine h.seenAt_mono (hm.cons hω hl) (hm.cons hω fun u => hs.power ▸ hl u) s fun u _ => ?_
    rw [kindLow_seen_cons, kindLow_seen_cons, hs.power]
    refine add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hω.le)
      (lowOf_pos _ _).le) _
    rcases hs.kinds u with e | ⟨a, -, e1, e2⟩
    · rw [e]
    · rw [e1, e2]
      cases a
      · exact h0
      · exact h.one ▸ h1

/-- **A later loss of the unborn is a loss now**: exactly if `c(0,1) > 0`.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights

The result is the equivalence. -/
theorem loss_iff (h : HasWeights p.ξ c Φ) : AxiomSeenLoss p Φ ↔ 0 < c (false, true) := by
  constructor
  · intro hA
    by_contra h0
    have h0 : c (false, true) = 0 := le_antisymm (not_lt.1 h0) (h.nonneg _)
    let x : Four → ℝ := fun | .left => 1 | _ => 0
    have hx : ∀ u, 0 ≤ x u := fun u => by cases u <;> simp [x]
    have e := hA Four fork {(1, always fun _ => 0)} 1 (lifeOf false false true x)
      (lifeOf false false true fun _ => 0) .now .left one_pos
      (populated_always one_pos fun _ => le_rfl) (fun _ => le_rfl) Bool.false_ne_true
      (fun u => Iff.rfl) hx (.single fork_moves.2.1) (Or.inl (Or.inl rfl)) rfl one_pos
    refine e.ne (h.seenAt_congr (populated_two hx) (populated_two fun _ => le_rfl) .now
      fun u _ => ?_)
    have hs := seen_lifeOf false false true x
    have hs' := seen_lifeOf false false true fun _ => (0 : ℝ)
    rw [kindLow_two p.ξ h.one, kindLow_two p.ξ h.one]
    cases u with
    | before => rfl
    | now => rfl
    | left => rw [hs.2.2.2.2.2.1, hs'.2.2.2.2.2.1, h0, mul_zero, zero_mul, zero_mul]
    | right => rw [hs.2.2.2.2.2.2.1, hs'.2.2.2.2.2.2.1, h0, mul_zero, zero_mul, zero_mul]
  · intro h0 S F m ω l l' s t hω hm hl hs ha hle ht hlast hat hlt
    have hk : ∀ u, seen l' s u = seen l s u := fun u => by
      classical
      exact (seen_eq ((ha s).trans decide_eq_true_iff.symm)
        ((ha u).trans decide_eq_true_iff.symm)).trans
          (seen_eq decide_eq_true_iff.symm decide_eq_true_iff.symm).symm
    have hm1 := hm.cons hω fun u => (hl u).trans (hle u)
    have hm2 := hm.cons hω hl
    have hmono : ∀ {x y : ℝ}, x ≤ y → lowOf p.ξ y ≤ lowOf p.ξ x := fun {x y} hxy =>
      not_lt.1 fun hn => absurd ((lowOf_lt_iff p.ξ_pos).1 hn) (not_lt.2 hxy)
    refine longLow_strict p ht (fun u _ => ?_) hlast ?_
    · refine (h.low_le_iff p.η_pos p.ξ_pos (hm1.group s u) (hm2.group s u)).2 ?_
      rw [kindLow_seen_cons, kindLow_seen_cons, hk]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (hmono (hle u))
        (mul_nonneg hω.le (h.nonneg _))) _
    · refine lt_of_not_ge fun hn => ?_
      have hn := (h.low_le_iff p.η_pos p.ξ_pos (hm2.group s t) (hm1.group s t)).1 hn
      rw [kindLow_seen_cons, kindLow_seen_cons, hk, seen_eq (iff_of_false hs Bool.false_ne_true)
        (iff_of_true hat rfl), add_le_add_iff_right, mul_le_mul_iff_right₀ (mul_pos hω h0)] at hn
      exact absurd ((lowOf_lt_iff p.ξ_pos).2 hlt) (not_lt.2 hn)

/-- if the weight does not depend on whether a human lives now, the metric does not depend on where
it is evaluated.

* `S`, `F`: the situations and the course of events (implicit)
* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights
* `h1`, `h0`: the two conditions
* `m`, `hm`: the population (`m` implicit)
* `s`, `s'`: two situations of the evaluation

The result is that the two families of values are the same. -/
theorem HasWeights.seenFrom_free (h : HasWeights p.ξ c Φ) (h1 : c (false, true) = 1)
    (h0 : c (true, false) = c (false, false)) {m : Population (Life S)} (hm : Populated m)
    (s s' : S) : seenFrom F p Φ m s = seenFrom F p Φ m s' := by
  have hc : ∀ (l : Life S) (s x : S), c (seen l s x) = c (seen l x x) := fun l s x => by
    by_cases hx : l.alive x
    · rw [seen_eq (iff_of_true hx rfl) (iff_of_true hx rfl), h.one]
      by_cases hs : l.alive s
      · rw [seen_eq (iff_of_true hs rfl) (iff_of_true hx rfl), h.one]
      · rw [seen_eq (iff_of_false hs Bool.false_ne_true) (iff_of_true hx rfl), h1]
    · rw [seen_eq (iff_of_false hx Bool.false_ne_true) (iff_of_false hx Bool.false_ne_true)]
      by_cases hs : l.alive s
      · rw [seen_eq (iff_of_true hs rfl) (iff_of_false hx Bool.false_ne_true), h0]
      · rw [seen_eq (iff_of_false hs Bool.false_ne_true) (iff_of_false hx Bool.false_ne_true)]
  have hk : ∀ s x : S, kindLow p.ξ c (seenGroup m s x) = kindLow p.ξ c (seenGroup m x x) :=
    fun s x => by
      rw [kindLow, kindLow, seenGroup, seenGroup, Multiset.map_map, Multiset.map_map]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
      show q.1 * c (seen q.2 s x) * _ = q.1 * c (seen q.2 x x) * _
      rw [hc]
  have hx : (fun x => lowOf p.η (Φ (seenGroup m s x))) =
      fun x => lowOf p.η (Φ (seenGroup m s' x)) := funext fun x =>
    (h.low_eq_iff p.η_pos p.ξ_pos (hm.group s x) (hm.group s' x)).2 ((hk s x).trans (hk s' x).symm)
  exact funext fun u => congrFun (congrArg (longLow F p) hx) u

/-- a power for a given sum: `N` humans with the power `−(1/ξ) log₂(y/N)` have the powerlessness
`y`.

* `ξ`, `hξ`: the exponent, which is positive (`ξ` implicit)
* `y`, `N`, `hy`, `hle`: the sum, which is positive, and the number, which is not smaller (`y`, `N`
  implicit)

The result is that this power is not negative and that the sum is `y`. -/
theorem level_of_sum {ξ : ℝ} (hξ : 0 < ξ) {y N : ℝ} (hy : 0 < y) (hle : y ≤ N) :
    0 ≤ levelL ξ (y / N) ∧ N * lowOf ξ (levelL ξ (y / N)) = y := by
  have hN := hy.trans_le hle
  have hq := div_pos hy hN
  refine ⟨?_, by rw [lowOf_levelL hξ.ne' hq, mul_div_cancel₀ _ hN.ne']⟩
  have e : levelL ξ 1 = 0 := by rw [levelL, Real.logb_one, mul_zero]
  rw [← e, levelL_le_iff hξ one_pos hq]
  exact (div_le_one hN).2 hle

/-- **The example for the metric's own values**: `now` the kinds are `(a, a)`, at the ends `(a, b)`
as counted from `now` and `(b, b)` as counted there.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights
* `hA`: its own later values suffice
* `a`, `b`: whether the human lives now, and at the ends

The result is that the two kinds have the same weight. -/
theorem own_fork (h : HasWeights p.ξ c Φ) (hA : AxiomSeenOwn p Φ) (a b : Bool) :
    c (a, b) = c (b, b) := by
  have hA0 := h.nonneg (a, a)
  have hB0 := h.nonneg (b, b)
  obtain ⟨N, hN⟩ : ∃ N, N = c (a, a) + c (b, b) + 1 := ⟨_, rfl⟩
  have hN0 : 0 < N := by linarith
  obtain ⟨z1, w1⟩ := level_of_sum p.ξ_pos (y := c (a, a) + 1) (N := N) (by linarith) (by linarith)
  obtain ⟨z2, w2⟩ := level_of_sum p.ξ_pos (y := c (b, b) + 1) (N := N) (by linarith) (by linarith)
  generalize levelL p.ξ ((c (a, a) + 1) / N) = x1 at z1 w1
  generalize levelL p.ξ ((c (b, b) + 1) / N) = x2 at z2 w2
  let z : Four → ℝ := fun | .before => 0 | .now => x1 | _ => x2
  have hz : ∀ u, 0 ≤ z u := fun u => by
    cases u with
    | before => exact le_rfl
    | now => exact z1
    | left => exact z2
    | right => exact z2
  have hm := populated_two (l := lifeOf a a b fun _ => 0) fun _ => le_rfl
  have hm' := populated_always hN0 hz
  have hs := seen_lifeOf a a b fun _ => (0 : ℝ)
  have hv : ∀ s u : Four, kindLow p.ξ c
      (seenGroup ((1, lifeOf a a b fun _ => 0) ::ₘ {(1, always fun _ => 0)}) s u) =
        c (seen (lifeOf a a b fun _ => 0) s u) + 1 := fun s u => by
    rw [kindLow_two p.ξ h.one, one_mul, one_mul, lowOf_zero]
    show _ * lowOf p.ξ 0 + 1 = _
    rw [lowOf_zero, mul_one]
  have hv' : ∀ s u : Four,
      kindLow p.ξ c (seenGroup ({(N, always z)} : Population (Life Four)) s u) =
        N * lowOf p.ξ (z u) := kindLow_always p.ξ h.one N z
  generalize ((1, lifeOf a a b fun _ => 0) ::ₘ {(1, always fun _ => 0)} :
    Population (Life Four)) = m at hm hv
  generalize ({(N, always z)} : Population (Life Four)) = m' at hm' hv'
  -- the same power now
  have hnow : lowOf p.η (Φ (seenGroup m .now .now)) = lowOf p.η (Φ (seenGroup m' .now .now)) :=
    (h.low_eq_iff p.η_pos p.ξ_pos (hm.group _ _) (hm'.group _ _)).2 (by
      rw [hv, hv', hs.2.2.2.2.1]; exact w1.symm)
  -- the same own values at the ends
  have hown : ∀ u : Four, u = .left ∨ u = .right →
      lowOf p.η (Φ (seenGroup m u u)) = lowOf p.η (Φ (seenGroup m' u u)) := fun u hu =>
    (h.low_eq_iff p.η_pos p.ξ_pos (hm.group _ _) (hm'.group _ _)).2 (by
      rw [hv, hv']
      rcases hu with rfl | rfl
      · rw [hs.2.2.2.2.2.2.2.1]; exact w2.symm
      · rw [hs.2.2.2.2.2.2.2.2]; exact w2.symm)
  have e := hA Four fork m m' .now hm hm' fork_not_edge.2 (lowOf_inj p.η_pos.ne' hnow)
    fun u hu => by
      have hu' := fork_next hu
      rw [seenAt, seenFrom, seenAt, seenFrom, longLow_edge (F := fork) hu',
        longLow_edge (F := fork) hu', hown u hu']
  have h1 : lowOf p.η (Φ (seenGroup m .now .right)) = lowOf p.η (Φ (seenGroup m .now .left)) :=
    (h.low_eq_iff p.η_pos p.ξ_pos (hm.group _ _) (hm.group _ _)).2 (by
      rw [hv, hv, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1])
  have h2 : lowOf p.η (Φ (seenGroup m' .now .right)) = lowOf p.η (Φ (seenGroup m' .now .left)) :=
    (h.low_eq_iff p.η_pos p.ξ_pos (hm'.group _ _) (hm'.group _ _)).2 (by rw [hv', hv'])
  rw [seenAt, seenFrom, seenAt, seenFrom, fork_now, fork_now, hnow, add_right_inj, h1, h2,
    add_self_div_two, add_self_div_two, mul_right_inj' (expFactor_pos _ _).ne',
    mul_right_inj' p.κ_pos.ne',
    h.low_eq_iff p.η_pos p.ξ_pos (hm.group _ _) (hm'.group _ _), hv, hv',
    hs.2.2.2.2.2.1] at e
  have e2 : c (a, b) + 1 = c (b, b) + 1 := e.trans w2
  linarith

/-- **The metric's own later values suffice**: exactly if the weight does not depend on whether a
human lives now, `c(0,1) = 1` and `c(1,0) = c(0,0)`.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights

The result is the equivalence. -/
theorem own_iff (h : HasWeights p.ξ c Φ) :
    AxiomSeenOwn p Φ ↔ c (false, true) = 1 ∧ c (true, false) = c (false, false) := by
  constructor
  · intro hA
    exact ⟨(own_fork h hA false true).trans h.one, own_fork h hA true false⟩
  · rintro ⟨h1, h0⟩ S F m m' s hm hm' he hs hn
    have hf : ∀ {m : Population (Life S)}, Populated m → ∀ u : S,
        seenFrom F p Φ m s u = seenAt F p Φ m u := fun hm u =>
      congrFun (h.seenFrom_free h1 h0 hm s u) u
    rw [seenAt, seenAt, seenFrom_step m s he, seenFrom_step m' s he, hs]
    refine Meas.expect_congr fun a ha => ?_
    rw [hf hm, hf hm', hn a.2 ⟨he, a.1, ha⟩]

/-- **The earlier and the later robot rank alike**: exactly if the weight does not depend on whether
a human lives now, so exactly if the metric's own values suffice.

* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights

The result is the equivalence. -/
theorem order_iff (h : HasWeights p.ξ c Φ) :
    AxiomSeenOrder p Φ ↔ c (false, true) = 1 ∧ c (true, false) = c (false, false) := by
  constructor
  · intro hA
    have key : ∀ a a' b : Bool, c (a', b) ≤ c (a, b) := fun a a' b => by
      set t := lowOf p.ξ 1 with ht
      have ht1 : t < 1 := by
        rw [← lowOf_zero p.ξ]; exact (lowOf_lt_iff p.ξ_pos).2 one_pos
      have hd : 0 ≤ c (a, b) * (1 - t) := mul_nonneg (h.nonneg _) (sub_pos.2 ht1).le
      have hN : 0 < 1 + c (a, b) * (1 - t) := by linarith
      obtain ⟨hy, hyl⟩ := level_of_sum p.ξ_pos (y := 1) (N := 1 + c (a, b) * (1 - t)) one_pos
        (by linarith)
      generalize levelL p.ξ (1 / (1 + c (a, b) * (1 - t))) = y at hy hyl
      let x : Four → ℝ := fun | .right => 1 | _ => 0
      let z : Four → ℝ := fun | .left => y | _ => 0
      have hx : ∀ u, 0 ≤ x u := fun u => by cases u <;> simp [x]
      have hz : ∀ u, 0 ≤ z u := fun u => by
        cases u with
        | left => exact hy
        | before => exact le_rfl
        | now => exact le_rfl
        | right => exact le_rfl
      have hm : Populated ((1, lifeOf a a' b x) ::ₘ
          {(1 + c (a, b) * (1 - t), always z)}) := (populated_always hN hz).cons one_pos hx
      have hs := seen_lifeOf a a' b x
      have hl : ∀ s : Four, kindLow p.ξ c (seenGroup ((1, lifeOf a a' b x) ::ₘ
          {(1 + c (a, b) * (1 - t), always z)}) s .left) =
            c (seen (lifeOf a a' b x) s .left) + 1 := fun s => by
        rw [kindLow_two p.ξ h.one, one_mul]
        show _ * lowOf p.ξ 0 + _ * lowOf p.ξ y = _
        rw [lowOf_zero, mul_one, hyl]
      have hr : ∀ s : Four, kindLow p.ξ c (seenGroup ((1, lifeOf a a' b x) ::ₘ
          {(1 + c (a, b) * (1 - t), always z)}) s .right) =
            c (seen (lifeOf a a' b x) s .right) * t + (1 + c (a, b) * (1 - t)) := fun s => by
        rw [kindLow_two p.ξ h.one, one_mul]
        show _ * lowOf p.ξ 1 + _ * lowOf p.ξ 0 = _
        rw [lowOf_zero, mul_one]
      have hle : ∀ s : Four, seenFrom fork p Φ ((1, lifeOf a a' b x) ::ₘ
          {(1 + c (a, b) * (1 - t), always z)}) s .left ≤
        seenFrom fork p Φ ((1, lifeOf a a' b x) ::ₘ
          {(1 + c (a, b) * (1 - t), always z)}) s .right ↔
          c (seen (lifeOf a a' b x) s .left) + 1 ≤
            c (seen (lifeOf a a' b x) s .right) * t + (1 + c (a, b) * (1 - t)) := fun s => by
        rw [seenFrom, seenFrom, longLow_edge (F := fork) (Or.inl rfl),
          longLow_edge (F := fork) (Or.inr rfl), mul_le_mul_iff_right₀ p.κ_pos,
          h.low_le_iff p.η_pos p.ξ_pos (hm.group _ _) (hm.group _ _), hl, hr]
      have e := hA Four fork _ .before .now hm (.single fork_moves.1) .left .right fork_moves.2.1
        fork_moves.2.2
      rw [hle, hle, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1] at e
      have e2 := e.1 (by linarith)
      have e3 : c (a', b) * (1 - t) ≤ c (a, b) * (1 - t) := by linarith
      exact le_of_mul_le_mul_right e3 (sub_pos.2 ht1)
    exact ⟨(le_antisymm (key true false true) (key false true true)).trans h.one,
      le_antisymm (key false true false) (key true false false)⟩
  · rintro ⟨h1, h0⟩ S F m s s' hm - u v - -
    rw [h.seenFrom_free h1 h0 hm s s']

end Births

end SafeAgents

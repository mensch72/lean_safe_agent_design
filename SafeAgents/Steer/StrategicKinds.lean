import SafeAgents.Steer.StrategicWeight

/-!
# The fleet axioms for robots of several kinds (plan task 4.5, part (A))

A fleet is here a list of pairs (kind, steerability), where the kind is what the aggregate may see
of a robot besides its steerability: its name, or its power as in Proposition 15 of the steerability
note (`StrategicPower.lean`).  Anonymity holds for robots of one kind.

* **The characterisation** (`kindForm_iff`): the axioms (`KindAxioms`) and the additivity of a
  single robot of a fixed kind up to a constant (`KindAddOff`) hold iff there is a requirement `ω_t`
  for each kind with `F = −(1/ξ) log₂ ∑_r 2^(−ξ (S_r − ω_(t_r)))` up to a positive factor.  This is
  the second form of the aggregate in Proposition 14 of the note.  The proof takes the anonymous
  characterisation for the robots of one kind and replaces the other robots one by one.
* **Finding on Proposition 14** (`kind_sP8_iff`): if a single robot of every kind is additive as
  (sP8) says, without the constant, then all requirements vanish.  So with (sP8) as stated and a
  weight that does not change in products, the aggregate is anonymous.

`Trial/Steer/StrategicWeightNec.lean` has the version in which the robot is the place in the list;
there each fleet of a given size has the same robots.  Status [proved in Lean, standard axioms
only].
-/

namespace SafeAgents

namespace Steerability

open Set

/-! ### The axioms for robots of several kinds -/

variable {T : Type*} {Φ : List (T × ℝ) → ℝ}

/-- all steerabilities of a fleet moved by `d`, the kinds kept.

* `T`: the type of the kinds (implicit)
* `d`: the shift
* `l`: the fleet, a list of pairs (kind, steerability)

The result is the fleet with the steerabilities `v + d`. -/
def kindShift (d : ℝ) (l : List (T × ℝ)) : List (T × ℝ) := l.map fun p => (p.1, p.2 + d)

/-- **The fleet axioms for robots of several kinds**: (sP1) to (sP5) for a functional on lists of
pairs (kind, steerability), where anonymity is conditional on the kind.  With the robot's power as
its kind, `anon` is the part of the note's (sP1′) that all robots of one power count alike.

* `T`: the type of the kinds (implicit)
* `Φ`: the fleet functional

The result is the conjunction of the fields. -/
structure KindAxioms (Φ : List (T × ℝ) → ℝ) : Prop where
  /-- (sP1), conditional on the kind: the aggregate does not depend on the order of the pairs. -/
  anon : ∀ l l' : List (T × ℝ), l.Perm l' → Φ l = Φ l'
  /-- (sP2), monotonicity: the aggregate is strictly increasing in the steerability of a robot of a
  fixed kind. -/
  incr : ∀ (l₁ l₂ : List (T × ℝ)) (t : T) (x y : ℝ), x < y →
    Φ (l₁ ++ (t, x) :: l₂) < Φ (l₁ ++ (t, y) :: l₂)
  /-- (sP3a): whether one fleet is worse than another of the same size, if both have a robot of the
  kind `t` at one place with the same steerability, does not depend on that steerability. -/
  indep : ∀ (l₁ l₂ m₁ m₂ : List (T × ℝ)) (t : T) (z z' : ℝ), l₁.length = m₁.length →
    l₂.length = m₂.length → (Φ (l₁ ++ (t, z) :: l₂) < Φ (m₁ ++ (t, z) :: m₂) ↔
      Φ (l₁ ++ (t, z') :: l₂) < Φ (m₁ ++ (t, z') :: m₂))
  /-- (sP4b): a further robot, of any kind, whose steerability tends to `∞` does not change the
  aggregate. -/
  large : ∀ l : List (T × ℝ), l ≠ [] → ∀ (t : T) (ε : ℝ), 0 < ε →
    ∃ B : ℝ, ∀ x : ℝ, B < x → |Φ (l ++ [(t, x)]) - Φ l| < ε
  /-- (sP5n): a common loss `d < 0` of steerability keeps the order of two fleets of the same
  size. -/
  delay : ∀ (l l' : List (T × ℝ)) (d : ℝ), d < 0 → l.length = l'.length → Φ l < Φ l' →
    Φ (kindShift d l) < Φ (kindShift d l')

/-- (sP8) for a single robot of a fixed kind, up to a constant (`AxiomSP8off` for every kind).

* `T`: the type of the kinds (implicit)
* `Φ`: the fleet functional

The result is that proposition: `Φ [(t, x + y)] + Φ [(t, 0)] = Φ [(t, x)] + Φ [(t, y)]`. -/
def KindAddOff (Φ : List (T × ℝ) → ℝ) : Prop :=
  ∀ (t : T) (x y : ℝ), Φ [(t, x + y)] + Φ [(t, 0)] = Φ [(t, x)] + Φ [(t, y)]

/-- **The aggregate with a requirement for each kind** (the second form of the note's Proposition
14): there are `κ, ξ > 0` and `ω_t` with `Φ l = −(κ/ξ) log₂ ∑_r 2^(−ξ (v_r − ω_(t_r)))` for every
non-empty fleet.  The weight of the kind `t` is `2^(ξ ω_t)`.

* `T`: the type of the kinds (implicit)
* `Φ`: the fleet functional

The result is that proposition. -/
def KindForm (Φ : List (T × ℝ) → ℝ) : Prop :=
  ∃ (κ ξ : ℝ) (ω : T → ℝ), 0 < κ ∧ 0 < ξ ∧
    ∀ l : List (T × ℝ), l ≠ [] → Φ l = κ * fleet ξ (l.map fun p => p.2 - ω p.1)

/-- a shift of all values moves F by the same amount.

* `ξ`: the rate (implicit)
* `hξ`: `ξ ≠ 0`
* `l`: the list (implicit)
* `hl`: it is not empty
* `d`: the shift

The result is `fleet ξ (l + d) = fleet ξ l + d`. -/
theorem fleet_add {ξ : ℝ} (hξ : ξ ≠ 0) {l : List ℝ} (hl : l ≠ []) (d : ℝ) :
    fleet ξ (l.map (· + d)) = fleet ξ l + d := by
  rw [← fleetW_one, ← fleetW_one]
  exact fleetW_shift hξ (fun _ => one_pos) hl d

/-- the shift of a fleet of robots of one kind.

* `T`: the type of the kinds (implicit)
* `t`: the kind
* `d`: the shift
* `l`: the steerabilities

The result is that the shift acts on the steerabilities. -/
theorem kindShift_map_mk (t : T) (d : ℝ) (l : List ℝ) :
    kindShift d (l.map (Prod.mk t)) = (l.map (· + d)).map (Prod.mk t) := by
  rw [kindShift, List.map_map, List.map_map]
  rfl

/-! ### The form satisfies the axioms -/

/-- **The form with requirements satisfies the axioms** (sufficiency in the sense of decision 15).

* `T`: the type of the kinds (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: it has the form with a requirement for each kind

The result is `KindAxioms Φ ∧ KindAddOff Φ`. -/
theorem kindAxioms_of_kindForm (h : KindForm Φ) : KindAxioms Φ ∧ KindAddOff Φ := by
  obtain ⟨κ, ξ, ω, hκ, hξ, h⟩ := h
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := axioms_of_fleetSumForm (D := univ)
    (Φ := fun u => κ * fleet ξ u) ⟨κ, ξ, hκ, hξ, fun _ _ _ => rfl⟩
  have hv := valuesIn_univ
  have hn : ∀ (l₁ l₂ : List (T × ℝ)) (p : T × ℝ), l₁ ++ p :: l₂ ≠ [] := by simp
  refine ⟨⟨fun l l' hp => ?_, fun l₁ l₂ t x y hxy => ?_, fun l₁ l₂ m₁ m₂ t z z' e₁ e₂ => ?_,
    fun l hl t ε hε => ?_, fun l l' d hd hlen hlt => ?_⟩, fun t x y => ?_⟩
  · rcases eq_or_ne l [] with rfl | hl
    · rw [hp.nil_eq]
    · have hl' : l' ≠ [] := fun e => hl (by rw [e] at hp; exact hp.eq_nil)
      rw [h l hl, h l' hl']
      exact h1 _ _ (hv _) (hp.map _)
  · rw [h _ (hn _ _ _), h _ (hn _ _ _)]
    simp only [List.map_append, List.map_cons]
    exact h2.1 _ _ _ _ (hv _) (hv _) (mem_univ _) (mem_univ _) (sub_lt_sub_right hxy _)
  · rw [h _ (hn _ _ _), h _ (hn _ _ _), h _ (hn _ _ _), h _ (hn _ _ _)]
    simp only [List.map_append, List.map_cons]
    exact h3 _ _ _ _ _ _ (by simpa using e₁) (by simpa using e₂) (hv _) (hv _) (hv _) (hv _)
      (mem_univ _) (mem_univ _)
  · obtain ⟨B, hB⟩ := h4 (l.map fun p => p.2 - ω p.1) (by simpa using hl) (hv _) ε hε
    refine ⟨B + ω t, fun x hx => ?_⟩
    rw [h _ (hn _ _ _), h l hl, List.map_append]
    exact hB (x - ω t) (mem_univ _) (by linarith)
  · have hs : ∀ m : List (T × ℝ), (kindShift d m).map (fun p => p.2 - ω p.1)
        = (m.map fun p => p.2 - ω p.1).map (· + d) := by
      intro m
      rw [kindShift, List.map_map, List.map_map]
      exact List.map_congr_left fun p _ => by simp only [Function.comp]; ring
    rcases eq_or_ne l [] with rfl | hl
    · rw [List.length_nil] at hlen
      rw [List.length_eq_zero_iff.1 hlen.symm] at hlt
      exact absurd hlt (lt_irrefl _)
    have hl' : l' ≠ [] := fun e => hl (List.length_eq_zero_iff.1 (by rw [hlen, e]; rfl))
    rw [h l hl, h l' hl'] at hlt
    rw [h _ (by simpa [kindShift] using hl), h _ (by simpa [kindShift] using hl'), hs, hs]
    exact h5 _ _ d hd (by simpa using hl) (by simpa using hl') (hv _) (hv _) (hv _) (hv _) hlt
  · have e : ∀ x : ℝ, Φ [(t, x)] = κ * (x - ω t) := fun x => by
      rw [h _ (List.cons_ne_nil _ _), List.map_singleton, fleet_singleton hξ.ne']
    rw [e, e, e, e]
    ring

/-! ### The axioms imply the form -/

namespace KindAxioms

/-- **Robots of one kind**: `fleetSumForm_of_axioms`, for the fleets of robots of the kind `t`.

* `T`: the type of the kinds (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: the axioms
* `h8`: (sP8) for a single robot of a fixed kind, up to a constant
* `t`: the kind

The result is the existence of `κ, ξ > 0` such that `Φ` is `κ · fleet ξ` plus a constant on these
fleets. -/
theorem one_kind (h : KindAxioms Φ) (h8 : KindAddOff Φ) (t : T) :
    ∃ κ ξ : ℝ, 0 < κ ∧ 0 < ξ ∧ ∀ l : List ℝ, l ≠ [] →
      Φ (l.map (Prod.mk t)) = κ * fleet ξ l + Φ [(t, 0)] := by
  obtain ⟨κ, ξ, hκ, hξ, hf⟩ := fleetSumForm_of_axioms
    (Φ := fun l => Φ (l.map (Prod.mk t)) - Φ [(t, 0)])
    (fun l l' _ hp => congrArg (· - Φ [(t, 0)]) (h.anon _ _ (hp.map (Prod.mk t))))
    (fun l₁ l₂ x y _ _ _ _ hxy => by
      simp only [List.map_append, List.map_cons]
      exact sub_lt_sub_right (h.incr _ _ t x y hxy) _)
    (fun l₁ l₂ m₁ m₂ z z' h₁ h₂ _ _ _ _ _ _ => by
      simp only [List.map_append, List.map_cons, sub_lt_sub_iff_right]
      exact h.indep _ _ _ _ t z z' (by simpa using h₁) (by simpa using h₂))
    (fun l hl _ ε hε => by
      obtain ⟨B, hB⟩ := h.large (l.map (Prod.mk t)) (by simpa using hl) t ε hε
      refine ⟨B, fun x _ hx => ?_⟩
      rw [sub_sub_sub_cancel_right, List.map_append]
      exact hB x hx)
    (fun l l' d hd hlen _ _ _ _ hlt => by
      beta_reduce
      rw [← kindShift_map_mk, ← kindShift_map_mk]
      exact sub_lt_sub_right (h.delay _ _ d hd (by simpa using hlen)
        ((sub_lt_sub_iff_right _).1 hlt)) _)
    (fun x _ y _ _ => by
      simp only [List.map_cons, List.map_nil]
      linarith [h8 t x y])
  exact ⟨κ, ξ, hκ, hξ, fun l hl => by linarith [hf l hl (valuesIn_univ _)]⟩

/-- **The shift law for mixed fleets**: a mixed fleet is compared with equal robots of one kind,
whose aggregate takes every value.

* `T`: the type of the kinds (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: the axioms
* `t`: a kind (implicit)
* `κ`, `ξ`: the parameters for the robots of this kind (implicit)
* `hκ`, `hξ`: they are positive
* `hb`: the form for the robots of this kind
* `l`: a fleet
* `hl`: it is not empty
* `d`: the shift

The result is `Φ (l + d) = Φ l + κ d`. -/
theorem shift (h : KindAxioms Φ) {t : T} {κ ξ : ℝ} (hκ : 0 < κ) (hξ : 0 < ξ)
    (hb : ∀ l : List ℝ, l ≠ [] → Φ (l.map (Prod.mk t)) = κ * fleet ξ l + Φ [(t, 0)])
    (l : List (T × ℝ)) (hl : l ≠ []) (d : ℝ) : Φ (kindShift d l) = Φ l + κ * d := by
  have neg : ∀ l : List (T × ℝ), l ≠ [] → ∀ d : ℝ, d < 0 →
      Φ (kindShift d l) = Φ l + κ * d := by
    intro l hl d hd
    set z := List.replicate l.length (0 : ℝ) with hz
    have hzne : z ≠ [] := by
      rw [hz]
      simpa using hl
    have hR : ∀ v : ℝ, ∃ w : List ℝ, w.length = l.length ∧ Φ (w.map (Prod.mk t)) = v ∧
        Φ (kindShift d (w.map (Prod.mk t))) = v + κ * d := by
      intro v
      have e : ∀ u : ℝ, Φ ((z.map (· + u)).map (Prod.mk t)) = Φ (z.map (Prod.mk t)) + κ * u := by
        intro u
        rw [hb _ (by simpa using hzne), fleet_add hξ.ne' hzne, hb _ hzne]
        ring
      set u := (v - Φ (z.map (Prod.mk t))) / κ with hu
      have hu' : κ * u = v - Φ (z.map (Prod.mk t)) := mul_div_cancel₀ _ hκ.ne'
      refine ⟨z.map (· + u), by simp [hz], by rw [e, hu']; ring, ?_⟩
      rw [kindShift_map_mk, List.map_map (f := (· + u)),
        show ((· + d) ∘ (· + u) : ℝ → ℝ) = (· + (u + d)) from funext fun x => add_assoc x u d, e,
        mul_add, hu']
      ring
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (le_of_forall_pos_le_add fun ε hε => ?_)
    · obtain ⟨w, hw, h₁, h₂⟩ := hR (Φ l + ε)
      have := h.delay l (w.map (Prod.mk t)) d hd (by simp [hw]) (by rw [h₁]; linarith)
      rw [h₂] at this
      linarith
    · obtain ⟨w, hw, h₁, h₂⟩ := hR (Φ l - ε)
      have := h.delay (w.map (Prod.mk t)) l d hd (by simp [hw]) (by rw [h₁]; linarith)
      rw [h₂] at this
      linarith
  have hinv : ∀ (e : ℝ), kindShift (-e) (kindShift e l) = l := by
    intro e
    rw [kindShift, kindShift, List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun p _ => by simp
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · exact neg l hl d hd
  · have : kindShift 0 l = l := by
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun p _ => by simp
    rw [this, mul_zero, add_zero]
  · have := neg (kindShift d l) (by simpa [kindShift] using hl) (-d) (neg_neg_of_pos hd)
    rw [hinv] at this
    linarith

/-- raising the steerabilities of a part of the fleet does not lower the aggregate.

* `T`: the type of the kinds (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: the axioms
* `δ`: the rise (implicit)
* `hδ`: `0 < δ`
* `l`: the part that rises
* `m`: the part before it

The result is `Φ (m ++ l) ≤ Φ (m ++ (l + δ))`. -/
theorem le_shift_part (h : KindAxioms Φ) {δ : ℝ} (hδ : 0 < δ) (l : List (T × ℝ)) :
    ∀ m : List (T × ℝ), Φ (m ++ l) ≤ Φ (m ++ kindShift δ l) := by
  induction l with
  | nil => exact fun _ => le_rfl
  | cons p l ih =>
    intro m
    have h₁ := (h.incr m l p.1 p.2 (p.2 + δ) (by linarith)).le
    have h₂ := ih (m ++ [(p.1, p.2 + δ)])
    simp only [List.append_assoc, List.singleton_append] at h₂
    exact h₁.trans h₂

/-- **Taking the common robots away**: if two fleets differ in one robot only, the worse fleet has
the robot that is not better alone.  The common robots are made very steerable, one after the other,
and drop out by (sP4b).

* `T`: the type of the kinds (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: the axioms
* `κ`: the factor of the shift law (implicit)
* `hκ`: `0 < κ`
* `hsh`: the shift law
* `l`: the common robots
* `a`, `b`: the two robots in which the fleets differ

The result is: `Φ (a :: l) < Φ (b :: l)` implies `Φ [a] ≤ Φ [b]`. -/
theorem le_of_common (h : KindAxioms Φ) {κ : ℝ} (hκ : 0 < κ)
    (hsh : ∀ l : List (T × ℝ), l ≠ [] → ∀ d : ℝ, Φ (kindShift d l) = Φ l + κ * d)
    (l : List (T × ℝ)) : ∀ a b : T × ℝ, Φ (a :: l) < Φ (b :: l) → Φ [a] ≤ Φ [b] := by
  induction l using List.reverseRecOn with
  | nil => exact fun _ _ => le_of_lt
  | append_singleton l s ih =>
    intro a b hab
    have hz : ∀ z : ℝ, Φ ((a :: l) ++ [(s.1, z)]) < Φ ((b :: l) ++ [(s.1, z)]) := fun z =>
      (h.indep (a :: l) [] (b :: l) [] s.1 s.2 z rfl rfl).1 hab
    have hle : Φ (a :: l) ≤ Φ (b :: l) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨B, hB⟩ := h.large (a :: l) (List.cons_ne_nil _ _) s.1 (ε / 2) (half_pos hε)
      obtain ⟨B', hB'⟩ := h.large (b :: l) (List.cons_ne_nil _ _) s.1 (ε / 2) (half_pos hε)
      have h₁ := (abs_lt.1 (hB (max B B' + 1) (by linarith [le_max_left B B']))).1
      have h₂ := (abs_lt.1 (hB' (max B B' + 1) (by linarith [le_max_right B B']))).2
      linarith [hz (max B B' + 1)]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h₁ := h.incr [] l b.1 b.2 (b.2 + ε / κ) (by linarith [div_pos hε hκ])
    have h₂ := ih a (b.1, b.2 + ε / κ) (hle.trans_lt h₁)
    have h₃ : Φ [(b.1, b.2 + ε / κ)] = Φ [b] + ε := by
      have := hsh [b] (List.cons_ne_nil _ _) (ε / κ)
      rwa [mul_div_cancel₀ _ hκ.ne'] at this
    rwa [h₃] at h₂

/-- **A robot can be replaced by an equivalent one of another kind**: if two robots have the same
aggregate alone, then they have it next to any other robots.

* `T`: the type of the kinds (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: the axioms
* `κ`: the factor of the shift law (implicit)
* `hκ`: `0 < κ`
* `hsh`: the shift law
* `a`, `b`: the two robots (implicit)
* `hab`: `Φ [a] ≤ Φ [b]`
* `l`: the other robots

The result is `Φ (a :: l) ≤ Φ (b :: l)`. -/
theorem le_of_single_le (h : KindAxioms Φ) {κ : ℝ} (hκ : 0 < κ)
    (hsh : ∀ l : List (T × ℝ), l ≠ [] → ∀ d : ℝ, Φ (kindShift d l) = Φ l + κ * d)
    {a b : T × ℝ} (hab : Φ [a] ≤ Φ [b]) (l : List (T × ℝ)) : Φ (a :: l) ≤ Φ (b :: l) := by
  by_contra hcon
  rw [not_le] at hcon
  set δ := (Φ (a :: l) - Φ (b :: l)) / (2 * κ) with hδ
  have hδ₀ : 0 < δ := div_pos (sub_pos.2 hcon) (by linarith)
  have hδκ : κ * δ = (Φ (a :: l) - Φ (b :: l)) / 2 := by
    rw [hδ]
    field_simp
  have h₁ : Φ ((b.1, b.2 + δ) :: l) ≤ Φ (b :: l) + κ * δ := by
    rw [← hsh (b :: l) (List.cons_ne_nil _ _) δ]
    exact h.le_shift_part hδ₀ l [(b.1, b.2 + δ)]
  have h₂ := h.le_of_common hκ hsh l (b.1, b.2 + δ) a (by linarith)
  have h₃ := h.incr [] [] b.1 b.2 (b.2 + δ) (by linarith)
  simp only [List.nil_append, Prod.mk.eta] at h₃
  linarith

/-- **All robots replaced by robots of one kind**.

* `T`: the type of the kinds (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: the axioms
* `κ`: the factor of the shift law (implicit)
* `hκ`: `0 < κ`
* `hsh`: the shift law
* `r`: the replacement (implicit)
* `hr`: a robot and its replacement have the same aggregate alone
* `l`: the robots that are replaced
* `m`: the other robots

The result is `Φ (l ++ m) = Φ (l.map r ++ m)`. -/
theorem replace_all (h : KindAxioms Φ) {κ : ℝ} (hκ : 0 < κ)
    (hsh : ∀ l : List (T × ℝ), l ≠ [] → ∀ d : ℝ, Φ (kindShift d l) = Φ l + κ * d)
    {r : T × ℝ → T × ℝ} (hr : ∀ p, Φ [r p] = Φ [p]) (l : List (T × ℝ)) :
    ∀ m : List (T × ℝ), Φ (l ++ m) = Φ (l.map r ++ m) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons p l ih =>
    intro m
    have h₁ : Φ (p :: (l ++ m)) = Φ (r p :: (l ++ m)) :=
      le_antisymm (h.le_of_single_le hκ hsh (hr p).ge _) (h.le_of_single_le hκ hsh (hr p).le _)
    have h₂ : Φ (r p :: (l ++ m)) = Φ (l ++ r p :: m) := h.anon _ _ List.perm_middle.symm
    have h₃ : Φ (l.map r ++ r p :: m) = Φ (r p :: (l.map r ++ m)) := h.anon _ _ List.perm_middle
    rw [List.cons_append, h₁, h₂, ih, h₃, List.map_cons, List.cons_append]

end KindAxioms

/-- **The axioms for robots of several kinds imply the form with requirements** (necessity in the
sense of decision 15).  Status [proved in Lean, standard axioms only].

* `T`: the type of the kinds (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: the axioms
* `h8`: (sP8) for a single robot of a fixed kind, up to a constant

The result is `KindForm Φ`. -/
theorem kindForm_of_axioms (h : KindAxioms Φ) (h8 : KindAddOff Φ) : KindForm Φ := by
  rcases isEmpty_or_nonempty T with hT | ⟨⟨t⟩⟩
  · refine ⟨1, 1, fun _ => 0, one_pos, one_pos, fun l hl => ?_⟩
    obtain ⟨p, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    exact isEmptyElim p.1
  obtain ⟨κ, ξ, hκ, hξ, hb⟩ := h.one_kind h8 t
  have hsh := h.shift hκ hξ hb
  have hone : ∀ (s : T) (x : ℝ), Φ [(s, x)] = Φ [(s, 0)] + κ * x := by
    intro s x
    have := hsh [(s, 0)] (List.cons_ne_nil _ _) x
    simpa [kindShift] using this
  set c := Φ [(t, 0)] with hc
  refine ⟨κ, ξ, fun s => -(Φ [(s, 0)] / κ), hκ, hξ, fun l hl => ?_⟩
  have h₁ := h.replace_all hκ hsh (r := fun p => (t, p.2 + (Φ [(p.1, 0)] - c) / κ))
    (fun p => by
      rw [hone, show p = (p.1, p.2) from rfl, hone p.1 p.2, mul_add, mul_div_cancel₀ _ hκ.ne']
      ring) l []
  rw [List.append_nil, List.append_nil] at h₁
  have h₂ : (l.map fun p => (t, p.2 + (Φ [(p.1, 0)] - c) / κ))
      = ((l.map fun p => p.2 - -(Φ [(p.1, 0)] / κ)).map (· + -(c / κ))).map (Prod.mk t) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp, Prod.mk.injEq, true_and]
    ring
  rw [h₁, h₂, hb _ (by simpa using hl), fleet_add hξ.ne' (by simpa using hl), mul_add]
  have : κ * -(c / κ) = -c := by
    rw [mul_neg, mul_div_cancel₀ _ hκ.ne']
  rw [this]
  ring

/-- **The characterisation for robots of several kinds**: a functional on fleets of robots with a
kind and a steerability has the form with one requirement for each kind iff it satisfies the axioms
and is, for a single robot of a fixed kind, additive up to a constant.  Status [proved in Lean,
standard axioms only].

* `T`: the type of the kinds (implicit)
* `Φ`: the fleet functional (implicit)

The result is that equivalence. -/
theorem kindForm_iff : KindForm Φ ↔ KindAxioms Φ ∧ KindAddOff Φ :=
  ⟨kindAxioms_of_kindForm, fun h => kindForm_of_axioms h.1 h.2⟩

/-- **(sP8) for a robot of every kind leaves no weights** (finding on Proposition 14 of the note):
if the aggregate of a single robot of any fixed kind is additive in its steerability, then the
aggregate is the anonymous F, up to a positive factor.  The note's requirement `ω_t` gives
`F = S − ω_t` for one robot, which is additive only for `ω_t = 0`.  Status [proved in Lean, standard
axioms only].

* `T`: the type of the kinds (implicit)
* `Φ`: the fleet functional (implicit)

The result is: `Φ` is a positive multiple of F of the steerabilities iff it satisfies the axioms
and `Φ [(t, x + y)] = Φ [(t, x)] + Φ [(t, y)]` for every kind `t`. -/
theorem kind_sP8_iff :
    (∃ κ ξ : ℝ, 0 < κ ∧ 0 < ξ ∧ ∀ l : List (T × ℝ), l ≠ [] → Φ l = κ * fleet ξ (l.map Prod.snd)) ↔
      KindAxioms Φ ∧ ∀ (t : T) (x y : ℝ), Φ [(t, x + y)] = Φ [(t, x)] + Φ [(t, y)] := by
  constructor
  · rintro ⟨κ, ξ, hκ, hξ, h⟩
    refine ⟨(kindAxioms_of_kindForm ⟨κ, ξ, fun _ => 0, hκ, hξ, fun l hl => ?_⟩).1, fun t x y => ?_⟩
    · rw [h l hl]
      simp only [sub_zero]
    · rw [h _ (List.cons_ne_nil _ _), h _ (List.cons_ne_nil _ _), h _ (List.cons_ne_nil _ _)]
      simp only [List.map_cons, List.map_nil, fleet_singleton hξ.ne']
      ring
  · rintro ⟨h, h8⟩
    have h₀ : ∀ t : T, Φ [(t, 0)] = 0 := fun t => by
      have := h8 t 0 0
      rw [add_zero] at this
      linarith
    obtain ⟨κ, ξ, ω, hκ, hξ, hf⟩ := kindForm_of_axioms h fun t x y => by
      rw [h₀, add_zero]
      exact h8 t x y
    have hω : ∀ t, ω t = 0 := fun t => by
      have := hf [(t, 0)] (List.cons_ne_nil _ _)
      rw [h₀, List.map_singleton, fleet_singleton hξ.ne', zero_sub, mul_neg] at this
      have : κ * ω t = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hκ.ne'
    refine ⟨κ, ξ, hκ, hξ, fun l hl => ?_⟩
    rw [hf l hl]
    simp only [hω, sub_zero]

end Steerability

end SafeAgents

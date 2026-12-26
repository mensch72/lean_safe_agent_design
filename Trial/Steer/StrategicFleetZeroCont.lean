import SafeAgents.Steer.StrategicForm

/-!
# Fleet aggregate for values at most 0: continuity follows from the other axioms

`fleetZeroOrAdd_iff` (`SafeAgents/Steer/StrategicFleetZeroNec.lean`) and `prevForm_iff`
(`StrategicForm.lean`) require continuity, as the steerability note does in (sP2) and (sI2).  This
file derives it from strict monotonicity and the other axioms, as on all reals, but by another
argument: with (sP4′) in place of (sP4) a delay does not shift the aggregate by a constant, it only
keeps the order of fleets of one size.

* **The argument** (`SPIncreasing.continuous_nonpos`): the values of single robots, filled up with
  robots of steerability 0, fill `(−∞, 0]`.  So where the aggregate jumps at a fleet, a whole
  interval of such fleets lies in the gap, and (sP5n) carries the gap to every fleet shifted by
  `d < 0`.  The gaps for different `d` are disjoint, and the line has no uncountable family of
  disjoint intervals (`not_increasing_intervals`).
* **Fleets** (`fleetZeroOrAdd_iff_increasing`): F⁰ or the plain sum iff (sP1a), strict monotonicity,
  (sP3a), (sP4′), (sP5n) and (sP8).
* **One robot** (`prev_continuous`): in Proposition 1(b) the continuity of (sI2) follows from the
  rest of `PrevAxioms`.

Status [proved in Lean, standard axioms only].
-/

namespace SafeAgents

namespace Steerability

open Set

variable {Φ S : List ℝ → ℝ}

/-- **No uncountable chain of disjoint intervals**: there are no functions `p < q` on the negative
reals with `q d' ≤ p d` for `d' < d`.

* `p`, `q`: the lower and upper ends of the intervals
* `hpq`: `p d < q d` for `d < 0`
* `hch`: `q d' ≤ p d` for `d' < d < 0`

The result is a contradiction. -/
theorem not_increasing_intervals (p q : ℝ → ℝ) (hpq : ∀ d : ℝ, d < 0 → p d < q d)
    (hch : ∀ d' d : ℝ, d' < d → d < 0 → q d' ≤ p d) : False := by
  choose! r hr using fun (d : ℝ) (hd : d < 0) => exists_rat_btwn (hpq d hd)
  have hneg : ∀ t : ℝ, -Real.exp t < 0 := fun t => neg_neg_of_pos (Real.exp_pos t)
  have hanti : StrictAnti fun t : ℝ => r (-Real.exp t) := fun s t hst => by
    have := ((hr _ (hneg t)).2.trans_le
      (hch _ _ (neg_lt_neg (Real.exp_lt_exp.2 hst)) (hneg s))).trans (hr _ (hneg s)).1
    exact_mod_cast this
  exact not_countable hanti.injective.countable

/-- a list of values at most 0 near another one is at most the other one raised, cut at 0.

* `δ`: the distance (implicit)
* `l`, `l'`: the two lists (implicit)
* `hn`: corresponding entries differ by less than `δ`
* `hl'`: the entries of `l'` are at most 0

The result is `l' ≤ min (l + δ) 0`, entry by entry. -/
theorem NearList.le_raised {δ : ℝ} {l l' : List ℝ} (hn : NearList δ l l')
    (hl' : ValuesIn (Iic 0) l') : List.Forall₂ (· ≤ ·) l' (l.map fun x => min (x + δ) 0) := by
  unfold NearList at hn
  induction hn with
  | nil => exact .nil
  | cons h _ ih =>
    refine .cons (le_min ?_ (hl' _ List.mem_cons_self))
      (ih fun x hx => hl' x (List.mem_cons_of_mem _ hx))
    linarith [(abs_lt.1 h).1]

/-- **Continuity is redundant for values at most 0**: strict monotonicity, (sP4′), (sP5n) and (sP8)
imply the continuity of (sP2a).  Status [proved in Lean, standard axioms only].

* `Φ`: the fleet functional (implicit)
* `h2`: strict monotonicity
* `h4`: (sP4′), a robot of steerability 0 is neutral
* `h5`: (sP5n), ordinal delay invariance for fleets of one size
* `h8`: (sP8), additivity for a single robot

The result is `SPContinuous (Iic 0) Φ`. -/
theorem SPIncreasing.continuous_nonpos (h2 : SPIncreasing (Iic 0) Φ) (h4 : AxiomSP4' (Iic 0) Φ)
    (h5 : AxiomSP5n (Iic 0) Φ) (h8 : AxiomSP8 (Iic 0) Φ) : SPContinuous (Iic 0) Φ := by
  -- a single robot
  obtain ⟨hκ, hone⟩ := halfline_additive_linear (fun x => -Φ [-x])
    (fun x hx y hy hxy => neg_lt_neg (h2 [] [] (-y) (-x)
      (fun z hz => absurd hz List.not_mem_nil) (fun z hz => absurd hz List.not_mem_nil)
      (mem_Iic.2 (neg_nonpos.2 (mem_Ici.1 hy))) (mem_Iic.2 (neg_nonpos.2 (mem_Ici.1 hx)))
      (neg_lt_neg hxy)))
    (fun x y hx hy => by
      have := h8 (-x) (mem_Iic.2 (neg_nonpos.2 hx)) (-y) (mem_Iic.2 (neg_nonpos.2 hy))
        (mem_Iic.2 (by linarith))
      change -Φ [-(x + y)] = -Φ [-x] + -Φ [-y]
      rw [neg_add, this, neg_add])
  set κ := -Φ [-1] with hκdef
  have hz : ∀ n : ℕ, ValuesIn (Iic 0) (List.replicate n (0 : ℝ)) := fun n x hx =>
    mem_Iic.2 (List.eq_of_mem_replicate hx).le
  have hcons : ∀ (w : ℝ) (v : List ℝ), w ≤ 0 → ValuesIn (Iic 0) v → ValuesIn (Iic 0) (w :: v) :=
    fun w v hw hv => List.forall_mem_cons.2 ⟨mem_Iic.2 hw, hv⟩
  have hsh : ∀ (v : List ℝ) (d : ℝ), d < 0 → ValuesIn (Iic 0) v →
      ValuesIn (Iic 0) (v.map (· + d)) := fun v d hd hv x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact mem_Iic.2 (add_nonpos (hv y hy) hd.le)
  have shift : ∀ (v v' : List ℝ) (d : ℝ), d < 0 → v.length = v'.length → ValuesIn (Iic 0) v →
      ValuesIn (Iic 0) v' → Φ v < Φ v' → Φ (v.map (· + d)) < Φ (v'.map (· + d)) :=
    fun v v' d hd hlen hv hv' h => h5 _ _ d hd hlen hv hv' (hsh v d hd hv) (hsh v' d hd hv') h
  have hpad : ∀ (n : ℕ) (t : ℝ), t ≤ 0 → Φ (t / κ :: List.replicate n 0) = t := by
    intro n t ht
    have ht' : t / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hκ.le
    induction n with
    | zero =>
      have := hone (-(t / κ)) (neg_nonneg.2 ht')
      simp only [neg_neg] at this
      rw [mul_neg, neg_inj] at this
      rw [List.replicate_zero, this, mul_div_cancel₀ _ hκ.ne']
    | succ n ih =>
      rw [List.replicate_succ', ← List.cons_append,
        h4 (mem_Iic.2 le_rfl) _ (List.cons_ne_nil _ _) (hcons _ _ ht' (hz n)), ih]
  intro l hl ε hε
  rcases eq_or_ne l [] with rfl | hne
  · refine ⟨1, one_pos, fun l' _ hn => ?_⟩
    cases hn
    simpa using hε
  -- the fleets with one robot of value `t`, filled up with zeros to the size of `l`
  set s : ℝ → List ℝ := fun t => t / κ :: List.replicate (l.length - 1) 0 with hs
  have hlen : ∀ t, (s t).length = l.length := fun t => by
    have := List.length_pos_iff.2 hne
    simp only [hs, List.length_cons, List.length_replicate]
    omega
  have hsv : ∀ t, t ≤ 0 → ValuesIn (Iic 0) (s t) := fun t ht =>
    hcons _ _ (div_nonpos_of_nonpos_of_nonneg ht hκ.le) (hz _)
  have hsval : ∀ t, t ≤ 0 → Φ (s t) = t := fun t ht => hpad _ t ht
  have hle₀ : ∀ v : List ℝ, v.length = l.length → ValuesIn (Iic 0) v → Φ v ≤ 0 := by
    intro v hv hvD
    rw [← hsval 0 le_rfl]
    refine h2.le_of_forall₂ hvD (hsv 0 le_rfl) ?_
    have e : s 0 = v.map fun _ => 0 := by
      rw [List.map_const', hv, ← hlen 0]
      simp only [hs, zero_div, List.length_cons, List.length_replicate, List.replicate_succ]
    rw [e, List.forall₂_map_right_iff, List.forall₂_same]
    exact hvD
  -- an interval of such fleets cannot lie in a gap that a delay carries on
  have gap : ∀ t₁ t₂ : ℝ, t₁ < t₂ → t₂ ≤ 0 → (∀ d' d : ℝ, d' < d → d < 0 →
      Φ ((s t₂).map (· + d')) ≤ Φ ((s t₁).map (· + d))) → False := by
    intro t₁ t₂ h₁₂ h₂ H
    have h₁ := h₁₂.le.trans h₂
    refine not_increasing_intervals (fun d => Φ ((s t₁).map (· + d)))
      (fun d => Φ ((s t₂).map (· + d))) (fun d hd => ?_) H
    exact shift _ _ d hd ((hlen _).trans (hlen _).symm) (hsv _ h₁) (hsv _ h₂)
      (by rw [hsval _ h₁, hsval _ h₂]; exact h₁₂)
  have hl₀ := hle₀ l rfl hl
  -- no jump from below
  obtain ⟨δ₁, hδ₁, H₁⟩ : ∃ δ : ℝ, 0 < δ ∧ Φ l - ε < Φ (l.map (· + -δ)) := by
    by_contra hcon
    have hcon : ∀ δ : ℝ, 0 < δ → Φ (l.map (· + -δ)) ≤ Φ l - ε := fun δ hδ =>
      not_lt.1 fun h => hcon ⟨δ, hδ, h⟩
    refine gap (Φ l - 2 * ε / 3) (Φ l - ε / 3) (by linarith) (by linarith) fun d' d hd' hd => ?_
    have hδ : 0 < d - d' := sub_pos.2 hd'
    have e : l.map (· + d') = (l.map (· + -(d - d'))).map (· + d) := by
      rw [List.map_map]
      exact List.map_congr_left fun x _ => by simp only [Function.comp]; ring
    have h₁ := shift (s (Φ l - ε / 3)) l d' (hd'.trans hd) (hlen _) (hsv _ (by linarith)) hl
      (by rw [hsval _ (by linarith)]; linarith)
    have h₂ := shift (l.map (· + -(d - d'))) (s (Φ l - 2 * ε / 3)) d hd
      (by rw [List.length_map, hlen]) (hsh l _ (neg_neg_of_pos hδ) hl) (hsv _ (by linarith))
      (by rw [hsval _ (by linarith)]; linarith [hcon _ hδ])
    rw [← e] at h₂
    exact (h₁.trans h₂).le
  -- no jump from above
  have hu : ∀ δ : ℝ, ValuesIn (Iic 0) (l.map fun x => min (x + δ) 0) := fun δ x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact mem_Iic.2 (min_le_right _ _)
  obtain ⟨δ₂, hδ₂, H₂⟩ : ∃ δ : ℝ, 0 < δ ∧ Φ (l.map fun x => min (x + δ) 0) < Φ l + ε := by
    by_contra hcon
    have hcon : ∀ δ : ℝ, 0 < δ → Φ l + ε ≤ Φ (l.map fun x => min (x + δ) 0) := fun δ hδ =>
      not_lt.1 fun h => hcon ⟨δ, hδ, h⟩
    have h₀ : Φ l + ε ≤ 0 := (hcon 1 one_pos).trans (hle₀ _ (List.length_map _) (hu 1))
    refine gap (Φ l + ε / 3) (Φ l + 2 * ε / 3) (by linarith) (by linarith) fun d' d hd' hd => ?_
    have hδ : 0 < d - d' := sub_pos.2 hd'
    have h₁ := shift (s (Φ l + 2 * ε / 3)) (l.map fun x => min (x + (d - d')) 0) d'
      (hd'.trans hd) (by rw [List.length_map, hlen]) (hsv _ (by linarith)) (hu _)
      (by rw [hsval _ (by linarith)]; linarith [hcon _ hδ])
    have h₂ := shift l (s (Φ l + ε / 3)) d hd (hlen _).symm hl (hsv _ (by linarith))
      (by rw [hsval _ (by linarith)]; linarith)
    have h₃ : Φ ((l.map fun x => min (x + (d - d')) 0).map (· + d')) ≤ Φ (l.map (· + d)) := by
      refine h2.le_of_forall₂ (hsh _ _ (hd'.trans hd) (hu _)) (hsh _ _ hd hl) ?_
      rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro x _
      simp only [Function.comp]
      linarith [min_le_left (x + (d - d')) 0]
    exact (h₁.trans_le (h₃.trans h₂.le)).le
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun l' hl' hn => ?_⟩
  have a₁ : Φ (l.map (· + -δ₁)) ≤ Φ l' := by
    refine h2.le_of_forall₂ (hsh _ _ (neg_neg_of_pos hδ₁) hl) hl' ?_
    rw [List.forall₂_map_left_iff]
    exact List.Forall₂.imp (fun x y h => by
      linarith [(abs_lt.1 h).2, min_le_left δ₁ δ₂]) hn
  have a₂ : Φ l' ≤ Φ (l.map fun x => min (x + δ₂) 0) := by
    refine h2.le_of_forall₂ hl' (hu _) (NearList.le_raised ?_ hl')
    exact List.Forall₂.imp (fun x y h => lt_of_lt_of_le h (min_le_right δ₁ δ₂)) hn
  rw [abs_lt]
  constructor <;> linarith

/-- **The form for values at most 0, without continuity**: F⁰ or the plain sum, up to a positive
factor, iff (sP1a), strict monotonicity, (sP3a), (sP4′), (sP5n) and (sP8).  Status [proved in Lean,
standard axioms only].

* `Φ`: the fleet functional (implicit)

The result is that equivalence. -/
theorem fleetZeroOrAdd_iff_increasing :
    (FleetZeroForm (Iic 0) Φ ∨ FleetAddForm (Iic 0) Φ) ↔
      AxiomSP1a (Iic 0) Φ ∧ SPIncreasing (Iic 0) Φ ∧ AxiomSP3a (Iic 0) Φ ∧
        AxiomSP4' (Iic 0) Φ ∧ AxiomSP5n (Iic 0) Φ ∧ AxiomSP8 (Iic 0) Φ := by
  rw [fleetZeroOrAdd_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h8⟩ => ⟨h1, h2.1, h3, h4, h5, h8⟩,
    fun ⟨h1, h2, h3, h4, h5, h8⟩ => ⟨h1, ⟨h2, h2.continuous_nonpos h4 h5 h8⟩, h3, h4, h5, h8⟩⟩

/-- **Continuity is redundant in Proposition 1(b)**: for the prevention steerability it follows from
strict monotonicity, (sI4′), (sI6) for profiles of one size and (sI7′) for single goals.  Status
[proved in Lean, standard axioms only].

* `S`: the steerability as a function of the list of capabilities (implicit)
* `h2`: strict monotonicity in each capability
* `h4`: (sI4′), a further goal of capability 1 does not change `S`
* `h6`: (sI6), a common factor in `(0, 1)` keeps the order of two profiles of one size
* `h7`: (sI7′) for single goals, `S [x * y] = S [x] + S [y]`

The result is the continuity in (sI2), `SPContinuous (Ioc 0 1) S`. -/
theorem prev_continuous (h2 : SPIncreasing (Ioc 0 1) S)
    (h4 : ∀ l : List ℝ, l ≠ [] → ValuesIn (Ioc 0 1) l → S (l ++ [1]) = S l)
    (h6 : ∀ (l l' : List ℝ) (γ : ℝ), 0 < γ → γ < 1 → l.length = l'.length →
      ValuesIn (Ioc 0 1) l → ValuesIn (Ioc 0 1) l' → S l < S l' →
      S (l.map (γ * ·)) < S (l'.map (γ * ·)))
    (h7 : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, S [x * y] = S [x] + S [y]) :
    SPContinuous (Ioc 0 1) S := by
  have hmem : ∀ x : ℝ, x ≤ 0 → (2 : ℝ) ^ x ∈ Ioc (0 : ℝ) 1 := fun x hx =>
    ⟨Real.rpow_pos_of_pos two_pos x, Real.rpow_le_one_of_one_le_of_nonpos one_le_two hx⟩
  have hback : ∀ l : List ℝ, ValuesIn (Ioc 0 1) l →
      (l.map (Real.logb 2)).map (fun x => (2 : ℝ) ^ x) = l := fun l hl =>
    map_two_rpow_logb fun x hx => (hl x hx).1
  have hc : SPContinuous (Iic 0) fun v => S (v.map fun x => (2 : ℝ) ^ x) := by
    refine SPIncreasing.continuous_nonpos (fun l₁ l₂ x y h₁ h₂ hx hy hxy => ?_)
      (fun _ l hne hl => ?_) (fun l l' d hd hlen hl hl' _ _ hlt => ?_) fun x hx y hy _ => ?_
    · simp only [List.map_append, List.map_cons]
      exact h2 _ _ _ _ (valuesIn_two_rpow h₁) (valuesIn_two_rpow h₂) (hmem x hx) (hmem y hy)
        (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hxy)
    · simp only [List.map_append, List.map_cons, List.map_nil, Real.rpow_zero]
      exact h4 _ (by simpa using hne) (valuesIn_two_rpow hl)
    · simp only [map_two_rpow_add]
      exact h6 _ _ _ (Real.rpow_pos_of_pos two_pos d)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hd) (by simpa using hlen)
        (valuesIn_two_rpow hl) (valuesIn_two_rpow hl') hlt
    · simp only [List.map_cons, List.map_nil]
      rw [Real.rpow_add two_pos]
      exact h7 _ (hmem x hx) _ (hmem y hy)
  intro l hl ε hε
  obtain ⟨η, hη, H⟩ := hc _ (valuesIn_logb hl) ε hε
  obtain ⟨δ, hδ, H'⟩ := exists_nearList_map (D := Ioc 0 1) (f := Real.logb 2)
    (Real.continuousOn_logb.mono fun x hx => hx.1.ne') l hl hη
  refine ⟨δ, hδ, fun l' hl' hn => ?_⟩
  have := H _ (valuesIn_logb hl') (H' l' hl' hn)
  simp only at this
  rwa [hback l hl, hback l' hl'] at this

end Steerability

end SafeAgents
